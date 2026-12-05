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
# Analytic Proof of the First $n$-Color Beck-Type Identity

Generating-function proof of the first $n$-color Beck-type identity via logarithmic differentiation
of the trivariate Euler products $\mathcal{O}_r(z, w, q)$ and $\mathcal{D}_r(z, w, q)$ under
standard Lean axioms, formalizing Section 3 (Analytic Proof) of Cristina Ballantine and Roberto
Tauraso, *Franklin's identity for $n$-color partitions and companion Beck-type identities*
(`arXiv:2607.27753v1`).

## Main declarations

- **Part-length generating series via $\left.\frac{\partial}{\partial z}\right|_{z=1}$**
  (`Papers.arxiv_2607_27753`):
  `evalDerivSeriesAt_one_nColorDivisibleTrivSeries`,
  `evalDerivSeriesAt_one_nColorRepeatedTrivSeries`,
  `evalDerivSeriesAt_one_sub_nColorTrivSeries`,
  `evalDerivSeriesAt_one_sub_nColorTrivSeries_eq_tsum`,
  `deriv_at_one_coeff_sub_nColorTrivSeries_real`.
- **Logarithmic differentiation of $\mathcal{O}_r(z, w, q)$ and $\mathcal{D}_r(z, w, q)$ at
  $z = 1$** (`Papers.arxiv_2607_27753`):
  `evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_formalSeriesSum`,
  `evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_tsum`,
  `evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_formalSeriesSum`,
  `evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_tsum`.
- **Subtracted logarithmic derivative and divided generating-series identity**
  (`Papers.arxiv_2607_27753`):
  `evalDerivSeriesAt_one_sub_eq_mul_formalSeriesSum`,
  `evalDerivSeriesAt_one_sub_eq_mul_tsum`,
  `div_sub_one_partLengthDiff_eq_mul_formalSeriesSum`,
  `div_sub_one_partLengthDiff_eq_mul_tsum`.
- **$w$-derivative of $\mathcal{O}_r(1, w, q)$** (`Papers.arxiv_2607_27753`):
  `evalDerivSeriesAt_w_nColorDivisibleTrivSeries`,
  `one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries`,
  `one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries_eq_tsum`,
  `one_sub_mul_deriv_coeff_nColorDivisibleTrivSeries_real`,
  `one_sub_mul_evalDerivSeriesAt_w_eq_mul_formalSeriesSum`,
  `one_sub_mul_evalDerivSeriesAt_w_eq_mul_tsum`.
- **Analytic proof of the first $n$-color Beck-type identity** (`Papers.arxiv_2607_27753`):
  `first_beck_identity_int_analytic`, `first_beck_identity_analytic`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 3, Theorem 3.1 and Equation (3) (lines 164--170, 210--211):
  `Papers.arxiv_2607_27753.first_beck_identity_int_analytic`,
  `Papers.arxiv_2607_27753.first_beck_identity_analytic`.
- Section 3, Analytic proof, $z$-derivative of $\mathcal{O}_r(z, w, q) - \mathcal{D}_r(z, w, q)$
  at $z = 1$ (lines 172--174):
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_nColorDivisibleTrivSeries`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_nColorRepeatedTrivSeries`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_sub_nColorTrivSeries`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_sub_nColorTrivSeries_eq_tsum`,
  `Papers.arxiv_2607_27753.deriv_at_one_coeff_sub_nColorTrivSeries_real`.
- Section 3, Analytic proof, logarithmic differentiation at $z = 1$ (lines 175--186):
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_tsum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_tsum`.
- Section 3, Analytic proof, subtracted identity and Equation (4) (lines 187--201):
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_sub_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_sub_eq_mul_tsum`,
  `Papers.arxiv_2607_27753.div_sub_one_partLengthDiff_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.div_sub_one_partLengthDiff_eq_mul_tsum`.
- Section 3, Analytic proof, $w$-derivative of $\mathcal{O}_r(1, w, q)$ and Equation (5)
  (lines 202--209):
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_w_nColorDivisibleTrivSeries`,
  `Papers.arxiv_2607_27753.one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries`,
  `Papers.arxiv_2607_27753.one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries_eq_tsum`,
  `Papers.arxiv_2607_27753.one_sub_mul_deriv_coeff_nColorDivisibleTrivSeries_real`,
  `Papers.arxiv_2607_27753.one_sub_mul_evalDerivSeriesAt_w_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.one_sub_mul_evalDerivSeriesAt_w_eq_mul_tsum`.
-/

public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-! ### Part-length generating series via differentiation at $z = 1$ -/

private lemma evalDerivAt_one_natCast_mul_X_pow_mul_C_pow {R : Type*} [CommRing R] (n k j : ℕ)
    (w : R) :
    evalDerivAt (1 : R)
        ((n : Polynomial R) * (Polynomial.X : Polynomial R) ^ k * (Polynomial.C w) ^ j) =
      ((k * n : ℕ) : R) * w ^ j := by
  have hpoly :
      (n : Polynomial R) * (Polynomial.X : Polynomial R) ^ k * (Polynomial.C w) ^ j =
        Polynomial.C ((n : R) * w ^ j) * (Polynomial.X : Polynomial R) ^ k := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul]
  rw [hpoly, evalDerivAt_apply, Polynomial.derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, ← evalDerivAt_apply, evalDerivAt_X_pow, one_pow, mul_one, Nat.cast_mul]
  ring

/-- Applying `evalDerivSeriesAt (1 : R)` with respect to $z$ (`Polynomial.X`) to
$\mathcal{O}_r(z, w, q)$ produces the bivariate generating series of total part counts across
`nColorDivisibleSet j r m`. -/
theorem evalDerivSeriesAt_one_nColorDivisibleTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1),
          ((∑ Λ ∈ nColorDivisibleSet j r m, Λ.parts.card : ℕ) : R) * w ^ j := by
  ext m
  rw [coeff_evalDerivSeriesAt, coeff_nColorDivisibleTrivSeries, PowerSeries.coeff_mk, map_sum]
  simp_rw [map_sum, evalDerivAt_one_natCast_mul_X_pow_mul_C_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_mul_card_nColorDivisibleByLength_eq]

/-- Applying `evalDerivSeriesAt (1 : R)` with respect to $z$ (`Polynomial.X`) to
$\mathcal{D}_r(z, w, q)$ produces the bivariate generating series of total part counts across
`nColorRepeatedSet j r m`. -/
theorem evalDerivSeriesAt_one_nColorRepeatedTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1),
          ((∑ Λ ∈ nColorRepeatedSet j r m, Λ.parts.card : ℕ) : R) * w ^ j := by
  ext m
  rw [coeff_evalDerivSeriesAt, coeff_nColorRepeatedTrivSeries, PowerSeries.coeff_mk, map_sum]
  simp_rw [map_sum, evalDerivAt_one_natCast_mul_X_pow_mul_C_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_mul_card_nColorRepeatedByLength_eq]

/-- Applying $\left.\frac{\partial}{\partial z}\right|_{z=1}$ to
$\mathcal{O}_r(z, w, q) - \mathcal{D}_r(z, w, q)$ yields the bivariate generating series of
$\sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda) -
\sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda)$ over any commutative ring `R`. -/
theorem evalDerivSeriesAt_one_sub_nColorTrivSeries {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w) -
          nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1),
          (((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
            ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) : ℤ) : R) * w ^ j := by
  rw [map_sub, evalDerivSeriesAt_one_nColorDivisibleTrivSeries,
    evalDerivSeriesAt_one_nColorRepeatedTrivSeries]
  ext m
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Double-`tsum` form of $\left.\frac{\partial}{\partial z}\right|_{z=1}
(\mathcal{O}_r(z, w, q) - \mathcal{D}_r(z, w, q))$ over any Hausdorff topological commutative
ring `R`. -/
theorem evalDerivSeriesAt_one_sub_nColorTrivSeries_eq_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (r : ℕ) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w) -
          nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      ∑' m : ℕ, PowerSeries.monomial m (∑' j : ℕ,
        (((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
          ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) : ℤ) : R) * w ^ j) := by
  rw [evalDerivSeriesAt_one_sub_nColorTrivSeries]
  exact bivSeries_eq_tsum _ (fun m j hmj ↦ by
    rw [nColorDivisibleSet_eq_empty_of_lt hmj, nColorRepeatedSet_eq_empty_of_lt hmj]
    simp) w

/-- Real calculus `deriv` form of the $z = 1$ derivative identity on the `m`-th $q$-coefficient of
$\mathcal{O}_r(z, w, q) - \mathcal{D}_r(z, w, q)$. -/
theorem deriv_at_one_coeff_sub_nColorTrivSeries_real (r : ℕ) (w : ℝ) (m : ℕ) :
    deriv (fun z : ℝ ↦
        PowerSeries.coeff m
          (nColorDivisibleTrivSeries r z w - nColorRepeatedTrivSeries r z w)) 1 =
      ∑ j ∈ Finset.range (m + 1),
        (((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
          ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) : ℤ) : ℝ) * w ^ j := by
  let F : (Polynomial ℝ)⟦X⟧ :=
    nColorDivisibleTrivSeries r (Polynomial.X : Polynomial ℝ) (Polynomial.C w) -
      nColorRepeatedTrivSeries r (Polynomial.X : Polynomial ℝ) (Polynomial.C w)
  have hfun :
      (fun z : ℝ ↦
          PowerSeries.coeff m
            (nColorDivisibleTrivSeries r z w - nColorRepeatedTrivSeries r z w)) =
        fun z : ℝ ↦ PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom z) F) := by
    ext z
    simp [F, Polynomial.coe_evalRingHom]
  rw [hfun, deriv_coeff_map_evalRingHom_real,
    show F = nColorDivisibleTrivSeries r (Polynomial.X : Polynomial ℝ) (Polynomial.C w) -
      nColorRepeatedTrivSeries r (Polynomial.X : Polynomial ℝ) (Polynomial.C w) from rfl,
    evalDerivSeriesAt_one_sub_nColorTrivSeries, PowerSeries.coeff_mk]

/-! ### Logarithmic differentiation of $\mathcal{O}_r(z, w, q)$ and $\mathcal{D}_r(z, w, q)$ -/

private noncomputable def eulerRatioUnit {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Polynomial R) (k : ℕ) : (Polynomial R)⟦X⟧ˣ :=
  (oneSubTermUnit p₁ (Nat.mul_pos hr (Nat.succ_pos k)) *
    (oneSubTermUnit p₂ (Nat.succ_pos k))⁻¹) ^ (k + 1)

private lemma val_eulerRatioUnit {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Polynomial R) (k : ℕ) :
    ((eulerRatioUnit hr p₁ p₂ k : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) =
      ((1 - PowerSeries.C p₁ * PowerSeries.X ^ (r * (k + 1))) *
        (((oneSubTermUnit p₂ (Nat.succ_pos k))⁻¹ : (Polynomial R)⟦X⟧ˣ) :
          (Polynomial R)⟦X⟧)) ^ (k + 1) := by
  rw [eulerRatioUnit, Units.val_pow_eq_pow_val, Units.val_mul, val_oneSubTermUnit]

private lemma X_pow_dvd_val_eulerRatioUnit_sub_one {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Polynomial R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((eulerRatioUnit hr p₁ p₂ k : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) - 1 := by
  rw [val_eulerRatioUnit]
  exact X_pow_dvd_sub_one_pow
    (X_pow_dvd_sub_one_mul
      (X_pow_dvd_one_sub_C_mul_X_pow_sub_one p₁ (Nat.le_mul_of_pos_left (k + 1) hr))
      (X_pow_dvd_val_inv_oneSubTermUnit_sub_one p₂ (Nat.succ_pos k))) (k + 1)

private lemma evalDerivSeriesAt_logDeriv_oneSubTermUnit {R : Type*} [CommRing R] (a : R)
    (p : Polynomial R) {m : ℕ} (hm : 1 ≤ m) :
    evalDerivSeriesAt a ((oneSubTermUnit p hm : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) (oneSubTermUnit p hm))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      -(PowerSeries.C (evalDerivAt a p) * PowerSeries.X ^ m *
        (((oneSubTermUnit (p.eval a) hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [val_oneSubTermUnit, evalDerivSeriesAt_one_sub_C_mul_X_pow, map_oneSubTermUnit,
    Polynomial.coe_evalRingHom, neg_mul]

private lemma evalDerivSeriesAt_logDeriv_eulerRatioUnit {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (a : R) (p₁ p₂ : Polynomial R) (k : ℕ) :
    evalDerivSeriesAt a
        ((eulerRatioUnit hr p₁ p₂ k : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) *
      (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) (eulerRatioUnit hr p₁ p₂ k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      ((k + 1 : ℕ) : R⟦X⟧) *
        (-(PowerSeries.C (evalDerivAt a p₁) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (p₁.eval a) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) :
              R⟦X⟧)) +
          PowerSeries.C (evalDerivAt a p₂) * PowerSeries.X ^ (k + 1) *
            (((oneSubTermUnit (p₂.eval a) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [eulerRatioUnit, evalDerivSeriesAt_logDeriv_pow, evalDerivSeriesAt_logDeriv_mul,
    evalDerivSeriesAt_logDeriv_inv, evalDerivSeriesAt_logDeriv_oneSubTermUnit,
    evalDerivSeriesAt_logDeriv_oneSubTermUnit, neg_neg]

private lemma X_pow_dvd_beckLogTerm {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (w : R)
    (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
        (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) hr)) _) _

private lemma X_pow_dvd_twoTermLogTerm {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (c w : R)
    (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((k + 1 : ℕ) : R⟦X⟧) *
        (-(PowerSeries.C c * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
          PowerSeries.X ^ (k + 1) *
            (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  refine dvd_mul_of_dvd_right (dvd_add ?_ ?_) _
  · rw [dvd_neg]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) hr)) _) _
  · exact dvd_mul_of_dvd_left dvd_rfl _

/-- **Logarithmic derivative of $\mathcal{O}_r(z, w, q)$ at $z = 1$ (`formalSeriesSum` form)**:
for `1 ≤ r` over any commutative ring `R`,
$$\left.\frac{\partial}{\partial z}\right|_{z=1} \mathcal{O}_r(z, w, q) =
  \mathcal{O}_r(1, w, q) \sum_{k=0}^\infty (k + 1)
    \left(-(1 - w) X^{r(k+1)} (1 - (1 - w) X^{r(k+1)})^{-1} + X^{k+1} (1 - X^{k+1})^{-1}\right).$$
-/
theorem evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_formalSeriesSum {R : Type*}
    [CommRing R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      nColorDivisibleTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            (-(PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) *
                (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
              PowerSeries.X ^ (k + 1) *
                (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) := by
  let p₁ : Polynomial R := Polynomial.C (1 - w) * Polynomial.X
  let p₂ : Polynomial R := Polynomial.X
  have hF : ∀ m N, m ≤ N →
      PowerSeries.coeff m
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.coeff m
        (∏ k ∈ Finset.range N,
          ((eulerRatioUnit hr p₁ p₂ k : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) := by
    intro m N hm
    rw [coeff_nColorDivisibleTrivSeries_eq_coeff_prod hr Polynomial.X (Polynomial.C w) hm]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [val_eulerRatioUnit]
    dsimp [p₁, p₂]
    rw [← map_one Polynomial.C, ← map_sub]
  rw [evalDerivSeriesAt_eq_mul_formalSeriesSum (1 : R)
    (X_pow_dvd_val_eulerRatioUnit_sub_one hr p₁ p₂) hF]
  have hmap :
      PowerSeries.map (Polynomial.evalRingHom (1 : R))
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      nColorDivisibleTrivSeries r 1 w := by
    simp [Polynomial.coe_evalRingHom]
  rw [hmap]
  congr 1
  ext m
  rw [coeff_formalSeriesSum, coeff_formalSeriesSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalDerivSeriesAt_logDeriv_eulerRatioUnit]
  have hp₁_eval : p₁.eval 1 = 1 - w := by simp [p₁]
  have hp₁_deriv : evalDerivAt (1 : R) p₁ = 1 - w := by simp [p₁, evalDerivAt_apply]
  have hp₂_eval : p₂.eval 1 = 1 := by simp [p₂]
  have hp₂_deriv : evalDerivAt (1 : R) p₂ = 1 := by simp [p₂]
  simp only [hp₁_eval, hp₁_deriv, hp₂_eval, hp₂_deriv, map_one, one_mul]

/-- **Logarithmic derivative of $\mathcal{O}_r(z, w, q)$ at $z = 1$ (`tsum` form)** over any
Hausdorff topological commutative ring `R` for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      nColorDivisibleTrivSeries r 1 w *
        ∑' k : ℕ,
          ((k + 1 : ℕ) : R⟦X⟧) *
            (-(PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) *
                (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
              PowerSeries.X ^ (k + 1) *
                (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (X_pow_dvd_twoTermLogTerm hr (1 - w) w)]

/-- **Logarithmic derivative of $\mathcal{D}_r(z, w, q)$ at $z = 1$ (`formalSeriesSum` form)**:
for `1 ≤ r` over any commutative ring `R`,
$$\left.\frac{\partial}{\partial z}\right|_{z=1} \mathcal{D}_r(z, w, q) =
  \mathcal{D}_r(1, w, q) \sum_{k=0}^\infty (k + 1)
    \left(-r (1 - w) X^{r(k+1)} (1 - (1 - w) X^{r(k+1)})^{-1} +
      X^{k+1} (1 - X^{k+1})^{-1}\right).$$ -/
theorem evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_formalSeriesSum {R : Type*}
    [CommRing R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      nColorRepeatedTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            (-(PowerSeries.C ((r : R) * (1 - w)) * PowerSeries.X ^ (r * (k + 1)) *
                (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
              PowerSeries.X ^ (k + 1) *
                (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) := by
  let p₁ : Polynomial R := Polynomial.C (1 - w) * Polynomial.X ^ r
  let p₂ : Polynomial R := Polynomial.X
  have hF : ∀ m N, m ≤ N →
      PowerSeries.coeff m
        (nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.coeff m
        (∏ k ∈ Finset.range N,
          ((eulerRatioUnit hr p₁ p₂ k : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) := by
    intro m N hm
    rw [coeff_nColorRepeatedTrivSeries_eq_coeff_prod hr Polynomial.X (Polynomial.C w) hm]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [val_eulerRatioUnit]
    dsimp [p₁, p₂]
    rw [← map_one Polynomial.C, ← map_sub]
  rw [evalDerivSeriesAt_eq_mul_formalSeriesSum (1 : R)
    (X_pow_dvd_val_eulerRatioUnit_sub_one hr p₁ p₂) hF]
  have hmap :
      PowerSeries.map (Polynomial.evalRingHom (1 : R))
        (nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      nColorRepeatedTrivSeries r 1 w := by
    simp [Polynomial.coe_evalRingHom]
  rw [hmap]
  congr 1
  ext m
  rw [coeff_formalSeriesSum, coeff_formalSeriesSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalDerivSeriesAt_logDeriv_eulerRatioUnit]
  have hp₁_eval : p₁.eval 1 = 1 - w := by simp [p₁]
  have hp₁_deriv : evalDerivAt (1 : R) p₁ = (r : R) * (1 - w) := by
    rw [evalDerivAt_apply]
    dsimp [p₁]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← evalDerivAt_apply,
      evalDerivAt_X_pow, one_pow, mul_one, mul_comm]
  have hp₂_eval : p₂.eval 1 = 1 := by simp [p₂]
  have hp₂_deriv : evalDerivAt (1 : R) p₂ = 1 := by simp [p₂]
  simp only [hp₁_eval, hp₁_deriv, hp₂_eval, hp₂_deriv, map_one, one_mul]

/-- **Logarithmic derivative of $\mathcal{D}_r(z, w, q)$ at $z = 1$ (`tsum` form)** over any
Hausdorff topological commutative ring `R` for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      nColorRepeatedTrivSeries r 1 w *
        ∑' k : ℕ,
          ((k + 1 : ℕ) : R⟦X⟧) *
            (-(PowerSeries.C ((r : R) * (1 - w)) * PowerSeries.X ^ (r * (k + 1)) *
                (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
              PowerSeries.X ^ (k + 1) *
                (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (X_pow_dvd_twoTermLogTerm hr ((r : R) * (1 - w)) w)]

/-! ### Subtracted logarithmic derivative and divided generating-series identity -/

/-- **Subtracted logarithmic derivative at $z = 1$ (`formalSeriesSum` form)**: using
$\mathcal{O}_r(1, w, q) = \mathcal{D}_r(1, w, q)$, for `1 ≤ r` over any commutative ring `R`,
$$\left.\frac{\partial}{\partial z}\right|_{z=1}
    \bigl(\mathcal{O}_r(z, w, q) - \mathcal{D}_r(z, w, q)\bigr)
  = (r - 1)(1 - w)\,\mathcal{O}_r(1, w, q)
    \sum_{k=0}^\infty (k + 1) X^{r(k+1)} (1 - (1 - w) X^{r(k+1)})^{-1}.$$ -/
theorem evalDerivSeriesAt_one_sub_eq_mul_formalSeriesSum {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w) -
          nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.C (((r : R) - 1) * (1 - w)) * nColorDivisibleTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [map_sub, evalDerivSeriesAt_one_nColorDivisibleTrivSeries_eq_mul_formalSeriesSum hr w,
    evalDerivSeriesAt_one_nColorRepeatedTrivSeries_eq_mul_formalSeriesSum hr w,
    ← nColorDivisibleTrivSeries_one_left_eq hr w, ← mul_sub, ← formalSeriesSum_sub,
    mul_comm (PowerSeries.C (((r : R) - 1) * (1 - w))) (nColorDivisibleTrivSeries r 1 w),
    mul_assoc,
    mul_formalSeriesSum_eq_formalSeriesSum_mul (PowerSeries.C (((r : R) - 1) * (1 - w)))
      (X_pow_dvd_beckLogTerm hr w)]
  congr 2
  funext k
  simp only [map_mul, map_sub, map_one]
  ring

/-- **Subtracted logarithmic derivative at $z = 1$ (`tsum` form)** over any Hausdorff topological
commutative ring `R` for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_sub_eq_mul_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w) -
          nColorRepeatedTrivSeries r (Polynomial.X : Polynomial R) (Polynomial.C w)) =
      PowerSeries.C (((r : R) - 1) * (1 - w)) * nColorDivisibleTrivSeries r 1 w *
        ∑' k : ℕ,
          ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [evalDerivSeriesAt_one_sub_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (X_pow_dvd_beckLogTerm hr w)]

/-- **Divided part-length difference generating-series identity (`formalSeriesSum` form)**: over any
characteristic-zero field `K` and `2 ≤ r`, multiplying the bivariate part-length difference series
by $1 / (r - 1)$ yields
$$(1 - w)\,\mathcal{O}_r(1, w, q)
  \sum_{k=0}^\infty (k + 1) X^{r(k+1)} (1 - (1 - w) X^{r(k+1)})^{-1}.$$ -/
theorem div_sub_one_partLengthDiff_eq_mul_formalSeriesSum {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 2 ≤ r) (w : K) :
    PowerSeries.C (1 / ((r : K) - 1)) *
        (PowerSeries.mk fun m ↦
          ∑ j ∈ Finset.range (m + 1),
            (((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
              ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) : ℤ) : K) * w ^ j) =
      PowerSeries.C (1 - w) * nColorDivisibleTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : K⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w)
              (Nat.mul_pos (by omega : 1 ≤ r) (Nat.succ_pos k)))⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)) := by
  have hr1 : (r : K) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  rw [← evalDerivSeriesAt_one_sub_nColorTrivSeries r w,
    evalDerivSeriesAt_one_sub_eq_mul_formalSeriesSum (by omega : 1 ≤ r) w]
  have hcancel :
      PowerSeries.C (1 / ((r : K) - 1)) * PowerSeries.C (((r : K) - 1) * (1 - w)) =
        PowerSeries.C (1 - w) := by
    rw [← map_mul, ← mul_assoc, one_div_mul_cancel hr1, one_mul]
  rw [← mul_assoc, ← mul_assoc, hcancel]

/-- **Divided part-length difference generating-series identity (`tsum` form)** over any Hausdorff
topological characteristic-zero field `K` for `2 ≤ r`. -/
theorem div_sub_one_partLengthDiff_eq_mul_tsum {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [T2Space K] {r : ℕ} (hr : 2 ≤ r) (w : K) :
    PowerSeries.C (1 / ((r : K) - 1)) *
        (∑' m : ℕ, PowerSeries.monomial m (∑' j : ℕ,
          (((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
            ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) : ℤ) : K) * w ^ j)) =
      PowerSeries.C (1 - w) * nColorDivisibleTrivSeries r 1 w *
        ∑' k : ℕ,
          ((k + 1 : ℕ) : K⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w)
              (Nat.mul_pos (by omega : 1 ≤ r) (Nat.succ_pos k)))⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) := by
  rw [← evalDerivSeriesAt_one_sub_nColorTrivSeries_eq_tsum r w,
    evalDerivSeriesAt_one_sub_nColorTrivSeries r w,
    div_sub_one_partLengthDiff_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (X_pow_dvd_beckLogTerm (by omega : 1 ≤ r) w)]

/-! ### $w$-derivative of $\mathcal{O}_r(1, w, q)$ -/

/-- Applying `evalDerivSeriesAt w` with respect to the second argument of $\mathcal{O}_r(1, w, q)$
produces $\sum_{m=0}^\infty (\sum_{j=0}^m (j + 1) |\mathcal{O}_{j+1,r}(m)| w^j) q^m$. -/
theorem evalDerivSeriesAt_w_nColorDivisibleTrivSeries {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    evalDerivSeriesAt w
        (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1),
          ((j : R) + 1) * ((nColorDivisibleSet (j + 1) r m).card : R) * w ^ j := by
  rw [nColorDivisibleTrivSeries_one_left]
  ext m
  rw [coeff_evalDerivSeriesAt, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
  have hterm : ∀ j : ℕ,
      evalDerivAt w (((nColorDivisibleSet j r m).card : Polynomial R) * Polynomial.X ^ j) =
        ((nColorDivisibleSet j r m).card : R) * ((j : R) * w ^ (j - 1)) := fun j ↦ by
    rw [← Polynomial.C_eq_natCast, evalDerivAt_apply, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C, ← evalDerivAt_apply, evalDerivAt_X_pow]
  simp_rw [hterm]
  have htop :
      ((m : R) + 1) * ((nColorDivisibleSet (m + 1) r m).card : R) * w ^ m = 0 := by
    rw [nColorDivisibleSet_eq_empty_of_lt (Nat.lt_succ_self m), Finset.card_empty, Nat.cast_zero,
      mul_zero, zero_mul]
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.sum_range_succ,
    htop, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel]
  push_cast
  ring

/-- **Coefficient expansion of $(1 - w) \frac{\partial}{\partial w} \mathcal{O}_r(1, w, q)$**:
multiplying `evalDerivSeriesAt w` of $\mathcal{O}_r(1, w, q)$ by `PowerSeries.C (1 - w)` gives the
bivariate generating series of $(j + 1) |\mathcal{O}_{j+1,r}(m)| - j |\mathcal{O}_{j,r}(m)|$. -/
theorem one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries {R : Type*} [CommRing R]
    (r : ℕ) (w : R) :
    PowerSeries.C (1 - w) *
        evalDerivSeriesAt w
          (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1),
          ((((j : ℤ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℤ) -
            (j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ) : ℤ) : R) * w ^ j := by
  rw [evalDerivSeriesAt_w_nColorDivisibleTrivSeries]
  ext m
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  let S : R := ∑ j ∈ Finset.range (m + 1),
    ((j : R) + 1) * ((nColorDivisibleSet (j + 1) r m).card : R) * w ^ j
  change (1 - w) * S = _
  have hwS :
      w * S =
        ∑ j ∈ Finset.range (m + 1),
          (j : R) * ((nColorDivisibleSet j r m).card : R) * w ^ j := by
    dsimp [S]
    rw [Finset.mul_sum]
    have hshift :
        (∑ j ∈ Finset.range (m + 1),
            w * (((j : R) + 1) * ((nColorDivisibleSet (j + 1) r m).card : R) * w ^ j)) =
          ∑ j ∈ Finset.range m,
            ((j : R) + 1) * ((nColorDivisibleSet (j + 1) r m).card : R) * w ^ (j + 1) := by
      rw [Finset.sum_range_succ]
      have htop :
          w * (((m : R) + 1) * ((nColorDivisibleSet (m + 1) r m).card : R) * w ^ m) = 0 := by
        rw [nColorDivisibleSet_eq_empty_of_lt (Nat.lt_succ_self m), Finset.card_empty,
          Nat.cast_zero, mul_zero, zero_mul, mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hshift, Finset.sum_range_succ' (fun j ↦
      (j : R) * ((nColorDivisibleSet j r m).card : R) * w ^ j) m]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  calc (1 - w) * S
      = S - w * S := sub_mul 1 w S |>.trans (by rw [one_mul])
    _ = (∑ j ∈ Finset.range (m + 1),
            ((j : R) + 1) * ((nColorDivisibleSet (j + 1) r m).card : R) * w ^ j) -
          ∑ j ∈ Finset.range (m + 1),
            (j : R) * ((nColorDivisibleSet j r m).card : R) * w ^ j := by rw [hwS]
    _ = ∑ j ∈ Finset.range (m + 1),
          ((((j : ℤ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℤ) -
            (j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ) : ℤ) : R) * w ^ j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring

/-- Double-`tsum` form of $(1 - w) \frac{\partial}{\partial w} \mathcal{O}_r(1, w, q)$ over any
Hausdorff topological commutative ring `R`. -/
theorem one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries_eq_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (r : ℕ) (w : R) :
    PowerSeries.C (1 - w) *
        evalDerivSeriesAt w
          (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      ∑' m : ℕ, PowerSeries.monomial m (∑' j : ℕ,
        ((((j : ℤ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℤ) -
          (j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ) : ℤ) : R) * w ^ j) := by
  rw [one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries]
  exact bivSeries_eq_tsum _ (fun m j hmj ↦ by
    rw [nColorDivisibleSet_eq_empty_of_lt (by omega : m < j + 1),
      nColorDivisibleSet_eq_empty_of_lt hmj]
    simp) w

/-- Real calculus `deriv` form of $(1 - w) \frac{\partial}{\partial w} \mathcal{O}_r(1, w, q)$ on
the `m`-th $q$-coefficient. -/
theorem one_sub_mul_deriv_coeff_nColorDivisibleTrivSeries_real (r : ℕ) (w : ℝ) (m : ℕ) :
    (1 - w) * deriv (fun w' : ℝ ↦ PowerSeries.coeff m (nColorDivisibleTrivSeries r 1 w')) w =
      ∑ j ∈ Finset.range (m + 1),
        ((((j : ℤ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℤ) -
          (j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ) : ℤ) : ℝ) * w ^ j := by
  let F : (Polynomial ℝ)⟦X⟧ :=
    nColorDivisibleTrivSeries r (1 : Polynomial ℝ) (Polynomial.X : Polynomial ℝ)
  have hfun :
      (fun w' : ℝ ↦ PowerSeries.coeff m (nColorDivisibleTrivSeries r 1 w')) =
        fun w' : ℝ ↦ PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom w') F) := by
    ext w'
    simp [F, Polynomial.coe_evalRingHom]
  rw [hfun, deriv_coeff_map_evalRingHom_real, ← PowerSeries.coeff_C_mul,
    show F = nColorDivisibleTrivSeries r (1 : Polynomial ℝ) (Polynomial.X : Polynomial ℝ) from rfl,
    one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries, PowerSeries.coeff_mk]

/-- **Logarithmic derivative of $\mathcal{O}_r(1, w, q)$ with respect to $w$ (`formalSeriesSum`
form)**: for `1 ≤ r` over any commutative ring `R`,
$$(1 - w) \frac{\partial}{\partial w} \mathcal{O}_r(1, w, q) =
  (1 - w)\,\mathcal{O}_r(1, w, q)
    \sum_{k=0}^\infty (k + 1) X^{r(k+1)} (1 - (1 - w) X^{r(k+1)})^{-1}.$$ -/
theorem one_sub_mul_evalDerivSeriesAt_w_eq_mul_formalSeriesSum {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    PowerSeries.C (1 - w) *
        evalDerivSeriesAt w
          (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      PowerSeries.C (1 - w) * nColorDivisibleTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let p₁ : Polynomial R := 1 - Polynomial.X
  let p₂ : Polynomial R := 1
  have hF : ∀ m N, m ≤ N →
      PowerSeries.coeff m
        (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      PowerSeries.coeff m
        (∏ k ∈ Finset.range N,
          ((eulerRatioUnit hr p₁ p₂ k : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) := by
    intro m N hm
    rw [coeff_nColorDivisibleTrivSeries_eq_coeff_prod hr 1 Polynomial.X hm]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [val_eulerRatioUnit]
    simp [p₁, p₂]
  rw [evalDerivSeriesAt_eq_mul_formalSeriesSum w
    (X_pow_dvd_val_eulerRatioUnit_sub_one hr p₁ p₂) hF]
  have hmap :
      PowerSeries.map (Polynomial.evalRingHom w)
        (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      nColorDivisibleTrivSeries r 1 w := by
    simp [Polynomial.coe_evalRingHom]
  rw [hmap, ← mul_assoc]
  congr 1
  ext m
  rw [coeff_formalSeriesSum, coeff_formalSeriesSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalDerivSeriesAt_logDeriv_eulerRatioUnit]
  have hp₁_eval : p₁.eval w = 1 - w := by simp [p₁]
  have hp₁_deriv : evalDerivAt w p₁ = -1 := by
    simp [p₁, evalDerivAt_apply]
  have hp₂_deriv : evalDerivAt w p₂ = 0 := by simp [p₂]
  simp only [hp₁_eval, hp₁_deriv, hp₂_deriv, map_neg, map_one, map_zero, zero_mul, add_zero,
    neg_mul, one_mul, neg_neg]
  ring

/-- **Logarithmic derivative of $\mathcal{O}_r(1, w, q)$ with respect to $w$ (`tsum` form)** over
any Hausdorff topological commutative ring `R` for `1 ≤ r`. -/
theorem one_sub_mul_evalDerivSeriesAt_w_eq_mul_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    PowerSeries.C (1 - w) *
        evalDerivSeriesAt w
          (nColorDivisibleTrivSeries r (1 : Polynomial R) (Polynomial.X : Polynomial R)) =
      PowerSeries.C (1 - w) * nColorDivisibleTrivSeries r 1 w *
        ∑' k : ℕ,
          ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr (Nat.succ_pos k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [one_sub_mul_evalDerivSeriesAt_w_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (X_pow_dvd_beckLogTerm hr w)]

/-! ### Analytic proof of the first $n$-color Beck-type identity -/

/-- **Analytic (generating-function) proof of the first $n$-color Beck-type identity
(cleared-denominator integer form)**: for all `2 ≤ r` and `m, j ≥ 0`,
$$(r - 1)\Bigl((j + 1)|\mathcal{O}_{j+1,r}(m)| - j|\mathcal{O}_{j,r}(m)|\Bigr)
  = \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda)
  - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda).$$ -/
theorem first_beck_identity_int_analytic {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    ((r : ℤ) - 1) *
        (((j : ℤ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℤ) -
          (j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ)) =
      (∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
        ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) := by
  by_cases hj : j ≤ m
  · let w₀ : Polynomial ℤ := Polynomial.X
    have hr1 : 1 ≤ r := by omega
    have hser :
        PowerSeries.C ((r : Polynomial ℤ) - 1) *
            (PowerSeries.C (1 - w₀) *
              evalDerivSeriesAt w₀
                (nColorDivisibleTrivSeries r (1 : Polynomial (Polynomial ℤ))
                  (Polynomial.X : Polynomial (Polynomial ℤ)))) =
          evalDerivSeriesAt (1 : Polynomial ℤ)
            (nColorDivisibleTrivSeries r
                (Polynomial.X : Polynomial (Polynomial ℤ)) (Polynomial.C w₀) -
              nColorRepeatedTrivSeries r
                (Polynomial.X : Polynomial (Polynomial ℤ)) (Polynomial.C w₀)) := by
      rw [one_sub_mul_evalDerivSeriesAt_w_eq_mul_formalSeriesSum hr1 w₀,
        evalDerivSeriesAt_one_sub_eq_mul_formalSeriesSum hr1 w₀, map_mul]
      ring
    rw [one_sub_mul_evalDerivSeriesAt_w_nColorDivisibleTrivSeries,
      evalDerivSeriesAt_one_sub_nColorTrivSeries] at hser
    have hm := congrArg (fun F : (Polynomial ℤ)⟦X⟧ ↦ (PowerSeries.coeff m F).coeff j) hser
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hm
    have hrC : ((r : Polynomial ℤ) - 1) = Polynomial.C ((r : ℤ) - 1) := by
      rw [← Polynomial.C_eq_natCast, ← map_one Polynomial.C, ← map_sub]
    rw [hrC, Finset.mul_sum] at hm
    simp_rw [← Polynomial.C_eq_intCast, ← mul_assoc, ← Polynomial.C_mul] at hm
    dsimp [w₀] at hm
    rw [coeff_single_sum_poly m j _ hj, coeff_single_sum_poly m j _ hj] at hm
    exact hm
  · rw [nColorDivisibleSet_eq_empty_of_lt (by omega : m < j + 1),
      nColorDivisibleSet_eq_empty_of_lt (by omega : m < j),
      nColorRepeatedSet_eq_empty_of_lt (by omega : m < j)]
    simp

/-- **Analytic (generating-function) proof of the first $n$-color Beck-type identity (rational
form)**: for all `2 ≤ r` and `m, j ≥ 0`,
$$(j + 1)|\mathcal{O}_{j+1,r}(m)| - j|\mathcal{O}_{j,r}(m)|
  = \frac{1}{r - 1}\Bigl(
      \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda)
      - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda)
    \Bigr).$$ -/
theorem first_beck_identity_analytic {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    ((j : ℚ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℚ) -
        (j : ℚ) * ((nColorDivisibleSet j r m).card : ℚ) =
      1 / ((r : ℚ) - 1) *
        ((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℚ)) -
          ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℚ)) := by
  have hz := congrArg (Int.cast (R := ℚ)) (first_beck_identity_int_analytic hr m j)
  push_cast at hz
  have hr1 : (r : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  rw [← hz]
  field_simp

end Papers.arxiv_2607_27753
