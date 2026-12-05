module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco, "Hypergeometric Bernoulli
   Polynomials Defined on Simplicial $d$-Polytopic Numbers", arXiv:2603.28940,
   https://arxiv.org/abs/2603.28940. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.HypergeometricBernoulli
public import Papers.arxiv_2603_28940.GeneratingSeries

/-!
# $\mathrm{S}_d$-Hypergeometric Bernoulli Numbers and Polynomials

This module formalizes under standard Lean axioms all remaining identities, differential
properties, explicit specializations, and inversion formulas for the $\mathrm{S}_d$-hypergeometric
Bernoulli numbers $B_{d, n}(m)$ and polynomials $B_{d, n}(m; x)$ in Section 4 of Ronald Orozco,
*"Hypergeometric Bernoulli Polynomials Defined on Simplicial $d$-Polytopic Numbers"*
(`arXiv:2603.28940v1`), together with the $d = 1$ bridge to Howard's classical hypergeometric
Bernoulli numbers and polynomials
(`PaperLib.NumberTheory.BernoulliPolynomial.HypergeometricBernoulli`):

1. **Jordan explicit formula**: tuple-composition representation of $B_{d, n}(m)$ for $n \ge 1$
   (with the $n = 0$ counterexample showing the omitted constant term $1$).
2. **Polynomial structure and Appell $\mathrm{S}_d$-derivative**: coefficient extraction, degree
   and monicity of `hypergeomBernoulliPoly d m n`, and the Appell property
   $\mathrm{D}_{\mathrm{S}_d} B_{d, n}(m; x) = \langle n \rangle_d B_{d, n - 1}(m; x)$
   ($d \ge 1$) together with its iterated generalization $\mathrm{D}_{\mathrm{S}_d}^k$.
3. **Translation formula**: $B_{d, n}(m; x \oplus_d y) =
   \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k}(m; x) y^{n - k}$,
   commutativity in $(x, y)$, and the counterexample to the printed index typo
   $B_{d, n}(m; x)$ in the summand.
4. **Difference / $x \oplus_d 1$ identity and evaluation at $x = 1$**: truncated-exponential
   generating-series factorization giving $B_{d, n}(m; x \oplus_d 1)$ for $n < m$ and
   $B_{d, n}(m; x \oplus_d 1) - \sum_{k=0}^{m-1} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d
   B_{d, n - k}(m; x) = \genfrac{\langle}{\rangle}{0pt}{}{n}{m}_d x^{n - m}$ for $m \le n$,
   the $x = 0$ specialization for $B_{d, n}(m; 1)$, and the explicit $m = 1, 2, 3$ cases with
   counterexamples at $n = m$ where $+ 1$ was omitted.
5. **Inversion formulas, concrete values, and $d = 1$ Howard bridge**: expansion of $x^n$ in
   terms of $B_{d, n - k}(m; x)$, the orthogonal relation for $B_{d, n - k}(m)$, counterexamples
   to the missing factorial on $\langle n - k \rangle_d$, hand-checked values for $n = 1, 2$
   and $d = 2, m \in \{1, 2\}$, and exact identifications at $d = 1$ with
   `Bernoulli.bernoulliHypergeom`, `Polynomial.bernoulliHypergeom`, and
   `Bernoulli.hypergeomBernoulliGenKernel`.

## Main declarations

* `Papers.arxiv_2603_28940.hypergeomBernoulliNum_eq_sum_tuple`,
  `hypergeomBernoulliNum_jordan_zero_counterexample`.
* `Papers.arxiv_2603_28940.natDegree_hypergeomBernoulliPoly`,
  `monic_hypergeomBernoulliPoly`, `simplicialDeriv_hypergeomBernoulliPolyEval`,
  `iterSimplicialDeriv_hypergeomBernoulliPolyEval`.
* `Papers.arxiv_2603_28940.hypergeomBernoulliOplus_eq_sum`,
  `hypergeomBernoulliOplus_source_typo_counterexample`.
* `Papers.arxiv_2603_28940.hypergeomBernoulliOplus_one_of_lt`,
  `hypergeomBernoulliOplus_one_sub_of_le`, `hypergeomBernoulliPolyEval_one_of_lt`,
  `hypergeomBernoulliPolyEval_one_self`, `hypergeomBernoulliPolyEval_one_of_gt`.
* `Papers.arxiv_2603_28940.pow_eq_sum_hypergeomBernoulliPolyEval`,
  `sum_hypergeomBernoulliNum_inversion`,
  `hypergeomBernoulliPoly_inversion_source_typo_counterexample`,
  `hypergeomBernoulliNum_inversion_source_typo_counterexample`.
* `Papers.arxiv_2603_28940.simplicialHypergeomOneSeries_one_left`,
  `hypergeomBernoulliNum_one_left`, `hypergeomBernoulliPoly_one_left`,
  `hypergeomBernoulliPolyEval_one_left`,
  `hasSum_complex_hypergeomBernoulliPoly_one_of_norm_lt_two_pi`,
  `hypergeomBernoulli_joint_nonvacuity`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.28940v1`):
* Section 4 (`main.tex:684-699`, Jordan formula): `hypergeomBernoulliNum_eq_sum_tuple`,
  `hypergeomBernoulliNum_eq_if_add_sum_tuple`, `hypergeomBernoulliNum_jordan_zero_counterexample`.
* Section 4 (`main.tex:710-724`, monomial expansion): `hypergeomBernoulliPoly_eq_sum_reflect`,
  `coeff_hypergeomBernoulliPoly`, `natDegree_hypergeomBernoulliPoly`,
  `monic_hypergeomBernoulliPoly`.
* Section 4 (`main.tex:726-741`, Appell $\mathrm{S}_d$-derivative):
  `simplicialDeriv_hypergeomBernoulliPolyEval`, `iterSimplicialDeriv_hypergeomBernoulliPolyEval`.
* Section 1 (`main.tex:144`) and Section 4 (`main.tex:743-757`, translation formula):
  `hypergeomBernoulliOplus_comm`, `hypergeomBernoulliOplus_eq_sum`,
  `hypergeomBernoulliOplus_eq_sum_sub`, `hypergeomBernoulliOplus_source_typo_counterexample`.
* Section 4 (`main.tex:759-789`, $x \oplus_d 1$ theorem): `hypergeomBernoulliOplus_one_of_lt`,
  `hypergeomBernoulliOplus_one_sub_of_le`.
* Section 4 (`main.tex:791-828`, $x = 1$ corollary and $m = 1, 2, 3$ cases):
  `hypergeomBernoulliPolyEval_one_of_lt`, `hypergeomBernoulliPolyEval_one_self`,
  `hypergeomBernoulliPolyEval_one_of_gt`, `hypergeomBernoulliPolyEval_one_*`,
  `hypergeomBernoulliPolyEval_two_*`, `hypergeomBernoulliPolyEval_three_*`, and the three
  `*_source_typo_counterexample` theorems.
* Section 4 (`main.tex:830-861`, inversion theorem and corollary):
  `pow_eq_sum_hypergeomBernoulliPolyEval`, `sum_hypergeomBernoulliNum_inversion`,
  `hypergeomBernoulliPoly_inversion_source_typo_counterexample`,
  `hypergeomBernoulliNum_inversion_source_typo_counterexample`.

## Formalization Notes

* `main.tex:685`: the Jordan formula omits $n \ge 1$; at $n = 0$ the outer sum over $1 \le i \le 0$
  is $0$ while $B_{d, 0}(m) = 1$ (`hypergeomBernoulliNum_jordan_zero_counterexample`).
* `main.tex:144, 746, 754`: the translation formula prints $B_{d, n}(m; x)$ inside the sum instead
  of $B_{d, k}(m; x)$; at $d = 2, m = 1, n = 1, x = 0, y = 1$, the printed sum equals $-2/3$
  while $B_{2, 1}(1; 0 \oplus_2 1) = 2/3$ (`hypergeomBernoulliOplus_source_typo_counterexample`).
* `main.tex:813, 819, 826`: the explicit formulas at $x = 1$ for $m = 1, 2, 3$ omit $+ 1$ at the
  diagonal index $n = m$ (`hypergeomBernoulliPolyEval_{one,two,three}_source_typo_counterexample`).
* `main.tex:833, 844, 852`: the inversion formulas print $\langle n - k \rangle_d$ instead of
  $\langle n - k \rangle_d!$ in the denominator; at $k = n$ the factor $\langle 0 \rangle_d = 0$
  vanishes for $d \ge 1$, and for $d = 2, m = 1, n = 3$ the $k = 0$ denominator uses
  $\langle 3 \rangle_2 = 6 \ne 18 = \langle 3 \rangle_2!$
  (`hypergeomBernoulliPoly_inversion_source_typo_counterexample`,
  `hypergeomBernoulliNum_inversion_source_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2603_28940

open Finset Polynomial
open scoped ContDiff

/-! ### 1. Jordan explicit formula for $B_{d, n}(m)$ -/

/-- Full Jordan geometric-series formula for $B_{d, n}(m)$ valid for all $n \in \mathbb{N}$:
$B_{d, n}(m) = \delta_{n, 0} + \sum_{i=1}^{n} \sum_{k_1 + \cdots + k_i = n,\, k_j \ge 1}
(-1)^i \frac{\langle n \rangle_d!}{\prod_{j=1}^i (m + 1)_{d, k_j}}$. -/
theorem hypergeomBernoulliNum_eq_if_add_sum_tuple (d m n : ℕ) :
    hypergeomBernoulliNum d m n =
      (if n = 0 then (1 : ℚ) else 0) +
        ∑ i ∈ Finset.Icc 1 n,
          ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 n) with ∑ j : Fin i, k j = n,
            (-1 : ℚ) ^ i *
              ((simplitorial d n : ℚ) /
                ∏ j : Fin i, simplicialPochhammer d ((m : ℚ) + 1) (k j)) := by
  rw [hypergeomBernoulliNum_def, hypergeomBernoulliNumSeries_def, Algebra.algebraMap_self,
    PowerSeries.map_id, id_eq,
    coeff_inv_eq_one_add_sum_tuple (constantCoeff_simplicialHypergeomOneSeries d m) n,
    mul_add, mul_ite, mul_one, mul_zero, Finset.mul_sum]
  congr 1
  · split_ifs with hn
    · subst hn; simp
    · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [coeff_simplicialHypergeomOneSeries, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    ring

/-- Jordan explicit formula for $B_{d, n}(m)$ ($n \ge 1$):
$B_{d, n}(m) = \sum_{i=1}^{n} \sum_{k_1 + \cdots + k_i = n,\, k_j \ge 1}
(-1)^i \frac{\langle n \rangle_d!}{\prod_{j=1}^i (m + 1)_{d, k_j}}$. -/
theorem hypergeomBernoulliNum_eq_sum_tuple (d m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    hypergeomBernoulliNum d m n =
      ∑ i ∈ Finset.Icc 1 n,
        ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 n) with ∑ j : Fin i, k j = n,
          (-1 : ℚ) ^ i *
            ((simplitorial d n : ℚ) /
              ∏ j : Fin i, simplicialPochhammer d ((m : ℚ) + 1) (k j)) := by
  rw [hypergeomBernoulliNum_eq_if_add_sum_tuple,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]

/-- Counterexample at $n = 0$ showing that the Jordan sum over $1 \le i \le n$ without the
$\delta_{n, 0}$ term equals $0$, whereas $B_{d, 0}(m) = 1$. -/
theorem hypergeomBernoulliNum_jordan_zero_counterexample (d m : ℕ) :
    hypergeomBernoulliNum d m 0 ≠
      ∑ i ∈ Finset.Icc 1 0,
        ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 0) with ∑ j : Fin i, k j = 0,
          (-1 : ℚ) ^ i *
            ((simplitorial d 0 : ℚ) /
              ∏ j : Fin i, simplicialPochhammer d ((m : ℚ) + 1) (k j)) := by
  simp

/-! ### 2. Polynomial structure and Appell $\mathrm{S}_d$-derivative -/

@[simp, grind =]
theorem hypergeomBernoulliPoly_zero (d m : ℕ) : hypergeomBernoulliPoly d m 0 = 1 := by
  simp [hypergeomBernoulliPoly_eq_sum]

/-- Reflected monomial expansion of `hypergeomBernoulliPoly`:
$B_{d, n}(m; X) = \sum_{j=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{j}_d B_{d, n - j}(m) X^j$.
-/
theorem hypergeomBernoulliPoly_eq_sum_reflect (d m n : ℕ) :
    hypergeomBernoulliPoly d m n =
      ∑ j ∈ Finset.range (n + 1),
        C (hoggattBinom d n j * hypergeomBernoulliNum d m (n - j)) * X ^ j := by
  rw [hypergeomBernoulliPoly_eq_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn, ← hoggattBinom_symm hjn]

/-- Reflected Cauchy-product expansion of `hypergeomBernoulliPolyEval`:
$B_{d, n}(m; x) = \sum_{j=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{j}_d B_{d, n - j}(m) x^j$.
-/
theorem hypergeomBernoulliPolyEval_eq_sum_reflect {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    hypergeomBernoulliPolyEval d m n x =
      ∑ j ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n j * hypergeomBernoulliNum d m (n - j)) * x ^ j := by
  rw [← aeval_hypergeomBernoulliPoly, hypergeomBernoulliPoly_eq_sum_reflect, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Explicit $X^j$-coefficient of `hypergeomBernoulliPoly d m n`. -/
theorem coeff_hypergeomBernoulliPoly (d m n j : ℕ) :
    (hypergeomBernoulliPoly d m n).coeff j =
      if j ≤ n then hoggattBinom d n j * hypergeomBernoulliNum d m (n - j) else 0 := by
  rw [hypergeomBernoulliPoly_eq_sum_reflect, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  split_ifs with hjn
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hj
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
    simp [hkj.symm]

@[simp, grind =]
theorem coeff_hypergeomBernoulliPoly_self (d m n : ℕ) :
    (hypergeomBernoulliPoly d m n).coeff n = 1 := by
  rw [coeff_hypergeomBernoulliPoly, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    Nat.sub_self, hoggattBinom_self, hypergeomBernoulliNum_zero, mul_one]

/-- Degree of the $\mathrm{S}_d$-hypergeometric Bernoulli polynomial $B_{d, n}(m; X)$. -/
@[simp, grind =]
theorem natDegree_hypergeomBernoulliPoly (d m n : ℕ) :
    (hypergeomBernoulliPoly d m n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [coeff_hypergeomBernoulliPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_lt hj)]
  · rw [coeff_hypergeomBernoulliPoly_self]; exact one_ne_zero

/-- Every $\mathrm{S}_d$-hypergeometric Bernoulli polynomial $B_{d, n}(m; X)$ is monic. -/
theorem monic_hypergeomBernoulliPoly (d m n : ℕ) :
    (hypergeomBernoulliPoly d m n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_hypergeomBernoulliPoly,
    coeff_hypergeomBernoulliPoly_self]

@[simp, grind =]
theorem leadingCoeff_hypergeomBernoulliPoly (d m n : ℕ) :
    (hypergeomBernoulliPoly d m n).leadingCoeff = 1 :=
  (monic_hypergeomBernoulliPoly d m n).leadingCoeff

section SimplicialDerivBernoulli

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Appell $\mathrm{S}_d$-derivative property ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d} B_{d, n}(m; x) = \langle n \rangle_d B_{d, n - 1}(m; x)$. -/
theorem simplicialDeriv_hypergeomBernoulliPolyEval {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) (x : 𝕜) :
    simplicialDeriv d (fun y : 𝕜 ↦ hypergeomBernoulliPolyEval d m n y) x =
      (simplicialNumber d n : 𝕜) * hypergeomBernoulliPolyEval d m (n - 1) x := by
  cases n with
  | zero =>
    simp [simplicialNumber_zero_right hd]
  | succ r =>
    have hfun : (fun y : 𝕜 ↦ hypergeomBernoulliPolyEval d m (r + 1) y) =
        fun y : 𝕜 ↦ ∑ k ∈ Finset.range (r + 2),
          algebraMap ℚ 𝕜 (hoggattBinom d (r + 1) k * hypergeomBernoulliNum d m k) *
            y ^ (r + 1 - k) := by
      ext y
      exact hypergeomBernoulliPolyEval_eq_sum d m (r + 1) y
    have hcd : ∀ k ∈ Finset.range (r + 2),
        ContDiff 𝕜 d (fun y : 𝕜 ↦
          algebraMap ℚ 𝕜 (hoggattBinom d (r + 1) k * hypergeomBernoulliNum d m k) *
            y ^ (r + 1 - k)) :=
      fun _ _ ↦ by fun_prop
    rw [hfun, simplicialDeriv_sum _ hcd x, Finset.sum_range_succ, Nat.sub_self,
      simplicialDeriv_const_mul, simplicialDeriv_pow hd 0 x, simplicialNumber_zero_right hd,
      Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
      hypergeomBernoulliPolyEval_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < r + 1 := Finset.mem_range.mp hk
    rw [simplicialDeriv_const_mul, simplicialDeriv_pow hd, show r + 1 - k - 1 = r - k by omega]
    have habs :
        algebraMap ℚ 𝕜 (hoggattBinom d (r + 1) k) * (simplicialNumber d (r + 1 - k) : 𝕜) =
          (simplicialNumber d (r + 1) : 𝕜) * algebraMap ℚ 𝕜 (hoggattBinom d r k) := by
      have hq := congrArg (algebraMap ℚ 𝕜) (hoggattBinom_mul_simplicialNumber (d := d) hkm)
      simpa only [map_mul, map_natCast, Nat.add_sub_cancel] using hq
    simp_rw [map_mul]
    linear_combination
      algebraMap ℚ 𝕜 (hypergeomBernoulliNum d m k) * x ^ (r - k) * habs

/-- Iterated Appell $\mathrm{S}_d$-derivative formula ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}^k B_{d, n}(m; x) =
\frac{\langle n \rangle_d!}{\langle n - k \rangle_d!} B_{d, n - k}(m; x)$ for $k \le n$,
and $0$ for $n < k$. -/
theorem iterSimplicialDeriv_hypergeomBernoulliPolyEval {d : ℕ} (hd : 1 ≤ d) (m k n : ℕ)
    (x : 𝕜) :
    iterSimplicialDeriv d k (fun y : 𝕜 ↦ hypergeomBernoulliPolyEval d m n y) x =
      if k ≤ n then
        ((simplitorial d n : 𝕜) / (simplitorial d (n - k) : 𝕜)) *
          hypergeomBernoulliPolyEval d m (n - k) x
      else 0 := by
  induction k generalizing x with
  | zero =>
    have hne : (simplitorial d n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
    simp [div_self hne]
  | succ r ih =>
    rw [iterSimplicialDeriv_succ, _root_.funext ih]
    rcases le_or_gt (r + 1) n with hrn | hnr
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hrn hc]
      have hr_le : r ≤ n := Nat.le_of_succ_le hrn
      have hfun :
          (fun x_1 : 𝕜 ↦
            if r ≤ n then
              ((simplitorial d n : 𝕜) / (simplitorial d (n - r) : 𝕜)) *
                hypergeomBernoulliPolyEval d m (n - r) x_1
            else 0) =
          fun y : 𝕜 ↦
            ((simplitorial d n : 𝕜) / (simplitorial d (n - r) : 𝕜)) *
              hypergeomBernoulliPolyEval d m (n - r) y := by
        ext y; exact ite_eq_left_iff.mpr fun hc ↦ absurd hr_le hc
      rw [hfun, simplicialDeriv_const_mul, simplicialDeriv_hypergeomBernoulliPolyEval hd,
        show n - r - 1 = n - (r + 1) by omega]
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      have hsimp : (simplitorial d (n - r) : 𝕜) =
          (simplitorial d (n - (r + 1)) : 𝕜) * (simplicialNumber d (n - r) : 𝕜) := by
        conv_lhs => rw [hsub, simplitorial_succ, ← hsub]
        exact Nat.cast_mul _ _
      have hsn_ne : (simplicialNumber d (n - r) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega : 1 ≤ n - r)).ne'
      have hst_ne : (simplitorial d (n - (r + 1)) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplitorial_pos d (n - (r + 1))).ne'
      rw [hsimp]
      field_simp [hsn_ne, hst_ne]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le_of_lt hnr)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hnr) with hreq | hlt
      · subst hreq
        have hconst :
            (fun x_1 : 𝕜 ↦
              if n ≤ n then
                ((simplitorial d n : 𝕜) / (simplitorial d (n - n) : 𝕜)) *
                  hypergeomBernoulliPolyEval d m (n - n) x_1
              else 0) =
            fun _ : 𝕜 ↦ (simplitorial d n : 𝕜) := by
          ext y; simp
        rw [hconst, simplicialDeriv_const]
      · have hzero :
            (fun x_1 : 𝕜 ↦
              if r ≤ n then
                ((simplitorial d n : 𝕜) / (simplitorial d (n - r) : 𝕜)) *
                  hypergeomBernoulliPolyEval d m (n - r) x_1
              else 0) =
            fun _ : 𝕜 ↦ 0 := by
          ext y; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le_of_lt hlt)
        rw [hzero, simplicialDeriv_const]

end SimplicialDerivBernoulli

/-! ### 3. Translation formula and erratum counterexample -/

/-- Symmetry of the deformed umbral evaluation $B_{d, n}(m; x \oplus_d y)$. -/
theorem hypergeomBernoulliOplus_comm {R : Type*} [CommRing R] [Algebra ℚ R] (d m n : ℕ)
    (x y : R) : hypergeomBernoulliOplus d m n x y = hypergeomBernoulliOplus d m n y x := by
  rw [hypergeomBernoulliOplus_def, hypergeomBernoulliOplus_def,
    mul_comm (PowerSeries.rescale x (simplicialExpSeries d))]

/-- Translation formula for `hypergeomBernoulliOplus`:
$B_{d, n}(m; x \oplus_d y) =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k}(m; x) y^{n - k}$. -/
theorem hypergeomBernoulliOplus_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (d m n : ℕ)
    (x y : R) :
    hypergeomBernoulliOplus d m n x y =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m k x * y ^ (n - k) := by
  rw [hypergeomBernoulliOplus_def, ← mul_assoc, ← hypergeomBernoulliPolySeries_def,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (hypergeomBernoulliPolySeries d m x) *
        PowerSeries.coeff l (PowerSeries.rescale y (simplicialExpSeries d))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
  have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
  have hrat : (simplitorial d n : ℚ) * ((simplitorial d k : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹) =
      hoggattBinom d n k := by
    rw [hoggattBinom_of_le hkn]
    field_simp [hsn, hsk, hsnk]
  rw [coeff_hypergeomBernoulliPolySeries, PowerSeries.coeff_rescale, coeff_simplicialExpSeries,
    show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
  calc algebraMap ℚ R (simplitorial d n : ℚ) *
        (hypergeomBernoulliPolyEval d m k x * algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) *
          (y ^ (n - k) * algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)))
      = algebraMap ℚ R ((simplitorial d n : ℚ) *
          ((simplitorial d k : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹)) *
          hypergeomBernoulliPolyEval d m k x * y ^ (n - k) := by
          rw [map_mul, map_mul]; ring
    _ = algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m k x *
          y ^ (n - k) := by
          rw [hrat]

/-- Reflected translation formula for `hypergeomBernoulliOplus`:
$B_{d, n}(m; x \oplus_d y) =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, n - k}(m; x) y^{k}$. -/
theorem hypergeomBernoulliOplus_eq_sum_sub {R : Type*} [CommRing R] [Algebra ℚ R] (d m n : ℕ)
    (x y : R) :
    hypergeomBernoulliOplus d m n x y =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x * y ^ k := by
  rw [hypergeomBernoulliOplus_eq_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, ← hoggattBinom_symm hkn]

/-! ### 4. Difference / $x \oplus_d 1$ formula -/

private lemma rescale_one_simplicialExpSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    PowerSeries.rescale (1 : R) (simplicialExpSeries d : PowerSeries R) =
      simplicialExpSeries d := by
  ext n; simp

private lemma simplicialExpSeries_eq_partialSum_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) :
    (simplicialExpSeries d : PowerSeries R) =
      (∑ k ∈ Finset.range m,
        PowerSeries.C (algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹)) * PowerSeries.X ^ k) +
      PowerSeries.X ^ m *
        PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
        (simplicialHypergeomOneSeries d m : PowerSeries R) := by
  ext n
  rw [map_add, coeff_simplicialExpSeries, map_sum]
  simp_rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C]
  rcases lt_or_ge n m with hnm | hmn
  · have hsum : (∑ k ∈ Finset.range m,
        if k ≤ n then
          if n - k = 0 then algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) else 0
        else 0) = algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn
        split_ifs with hk hnk
        · exfalso; omega
        · rfl
        · rfl
      · intro hn; exact absurd (Finset.mem_range.mpr hnm) hn
    have htail : PowerSeries.coeff n (PowerSeries.X ^ m *
        PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
        (simplicialHypergeomOneSeries d m : PowerSeries R)) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [hsum, htail, add_zero]
  · have hsum : (∑ k ∈ Finset.range m,
        if k ≤ n then
          if n - k = 0 then algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) else 0
        else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp hk
        have hkn : k ≤ n := hkm.le.trans hmn
        have hnk : n - k ≠ 0 := by omega
        simp [hkn, hnk]
    have htail : PowerSeries.coeff n (PowerSeries.X ^ m *
        PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
        (simplicialHypergeomOneSeries d m : PowerSeries R)) =
        algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := by
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hmn h,
        PowerSeries.coeff_C_mul, coeff_simplicialHypergeomOneSeries, ← map_mul]
      have hpoc := simplicialPochhammer_natCast_succ_mul_simplitorial (R := ℚ) d m (n - m)
      rw [Nat.add_sub_cancel' hmn] at hpoc
      rw [← hpoc, mul_inv, mul_comm (simplicialPochhammer d ((m : ℚ) + 1) (n - m))⁻¹]
    rw [hsum, zero_add, htail]

private lemma hypergeomBernoulliOplus_one_eq_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    hypergeomBernoulliOplus d m n x 1 =
      (simplitorial d n : R) *
        PowerSeries.coeff n
          (hypergeomBernoulliPolySeries d m x * (simplicialExpSeries d : PowerSeries R)) := by
  rw [hypergeomBernoulliOplus_def, ← mul_assoc, ← hypergeomBernoulliPolySeries_def,
    rescale_one_simplicialExpSeries]

private lemma coeff_polySeries_mul_partialSum {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n r : ℕ) (x : R) :
    (simplitorial d n : R) *
        PowerSeries.coeff n
          (hypergeomBernoulliPolySeries d m x *
            ∑ k ∈ Finset.range r,
              PowerSeries.C (algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹)) * PowerSeries.X ^ k) =
      ∑ k ∈ Finset.range r,
        if k ≤ n then
          algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x
        else 0 := by
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (hypergeomBernoulliPolySeries d m x) (PowerSeries.C _), mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs with hkn
  · have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
    have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
    have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
    have hrat : (simplitorial d n : ℚ) *
        ((simplitorial d k : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹) = hoggattBinom d n k := by
      rw [hoggattBinom_of_le hkn]; field_simp [hsn, hsk, hsnk]
    rw [coeff_hypergeomBernoulliPolySeries,
      show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
    calc algebraMap ℚ R (simplitorial d n : ℚ) *
          (algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) *
            (hypergeomBernoulliPolyEval d m (n - k) x *
              algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)))
        = algebraMap ℚ R ((simplitorial d n : ℚ) *
            ((simplitorial d k : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹)) *
            hypergeomBernoulliPolyEval d m (n - k) x := by
            rw [map_mul, map_mul]; ring
      _ = algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x := by
            rw [hrat]
  · simp

/-- Difference / $x \oplus_d 1$ identity in the regime $0 \le n < m$:
$B_{d, n}(m; x \oplus_d 1) =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, n - k}(m; x)$. -/
theorem hypergeomBernoulliOplus_one_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {d m n : ℕ} (hn : n < m) (x : R) :
    hypergeomBernoulliOplus d m n x 1 =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x := by
  rw [hypergeomBernoulliOplus_one_eq_coeff, simplicialExpSeries_eq_partialSum_add d m,
    mul_add, map_add, mul_add]
  have htail : (simplitorial d n : R) *
      PowerSeries.coeff n
        (hypergeomBernoulliPolySeries d m x *
          (PowerSeries.X ^ m *
            PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
            (simplicialHypergeomOneSeries d m : PowerSeries R))) = 0 := by
    have hassoc : hypergeomBernoulliPolySeries d m x *
          (PowerSeries.X ^ m *
            PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
            (simplicialHypergeomOneSeries d m : PowerSeries R)) =
        PowerSeries.X ^ m *
          (PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
            ((simplicialHypergeomOneSeries d m : PowerSeries R) *
              hypergeomBernoulliPolySeries d m x)) := by ring
    rw [hassoc, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      mul_zero]
  rw [htail, add_zero, coeff_polySeries_mul_partialSum, ← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (· ≤ n) = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

/-- Difference / $x \oplus_d 1$ identity in the regime $m \le n$:
$B_{d, n}(m; x \oplus_d 1) -
\sum_{k=0}^{m-1} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, n - k}(m; x) =
\genfrac{\langle}{\rangle}{0pt}{}{n}{m}_d x^{n - m}$. -/
theorem hypergeomBernoulliOplus_one_sub_of_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {d m n : ℕ} (hn : m ≤ n) (x : R) :
    hypergeomBernoulliOplus d m n x 1 -
        ∑ k ∈ Finset.range m,
          algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x =
      algebraMap ℚ R (hoggattBinom d n m) * x ^ (n - m) := by
  rw [hypergeomBernoulliOplus_one_eq_coeff, simplicialExpSeries_eq_partialSum_add d m,
    mul_add, map_add, mul_add, coeff_polySeries_mul_partialSum]
  have hsum : (∑ k ∈ Finset.range m,
      if k ≤ n then
        algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x
      else 0) =
      ∑ k ∈ Finset.range m,
        algebraMap ℚ R (hoggattBinom d n k) * hypergeomBernoulliPolyEval d m (n - k) x :=
    Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun hc ↦ absurd ((Finset.mem_range.mp hk).le.trans hn) hc
  have hassoc : hypergeomBernoulliPolySeries d m x *
        (PowerSeries.X ^ m *
          PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
          (simplicialHypergeomOneSeries d m : PowerSeries R)) =
      PowerSeries.X ^ m *
        (PowerSeries.C (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹)) *
          ((simplicialHypergeomOneSeries d m : PowerSeries R) *
            hypergeomBernoulliPolySeries d m x)) := by ring
  rw [hsum, add_sub_cancel_left, hassoc, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun hc ↦ absurd hn hc,
    simplicialHypergeomOneSeries_mul_hypergeomBernoulliPolySeries,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_simplicialExpSeries]
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hsm : (simplitorial d m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
  have hsnm : (simplitorial d (n - m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - m)).ne'
  have hrat : (simplitorial d n : ℚ) *
      ((simplitorial d m : ℚ)⁻¹ * (simplitorial d (n - m) : ℚ)⁻¹) = hoggattBinom d n m := by
    rw [hoggattBinom_of_le hn]; field_simp [hsn, hsm, hsnm]
  rw [show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
  calc algebraMap ℚ R (simplitorial d n : ℚ) *
        (algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹) *
          (x ^ (n - m) * algebraMap ℚ R ((simplitorial d (n - m) : ℚ)⁻¹)))
      = algebraMap ℚ R ((simplitorial d n : ℚ) *
          ((simplitorial d m : ℚ)⁻¹ * (simplitorial d (n - m) : ℚ)⁻¹)) * x ^ (n - m) := by
          rw [map_mul, map_mul]; ring
    _ = algebraMap ℚ R (hoggattBinom d n m) * x ^ (n - m) := by rw [hrat]

/-! ### 5. Evaluation at $x = 1$ and explicit $m = 1, 2, 3$ cases -/

/-- Value at $x = 1$ in the regime $n < m$:
$B_{d, n}(m; 1) =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, n - k}(m)$. -/
theorem hypergeomBernoulliPolyEval_one_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {d m n : ℕ} (hn : n < m) :
    hypergeomBernoulliPolyEval d m n (1 : R) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m (n - k)) := by
  have h := hypergeomBernoulliOplus_one_of_lt (R := R) (d := d) hn (0 : R)
  rw [hypergeomBernoulliOplus_zero_left] at h
  simpa [map_mul] using h

/-- Value at $x = 1$ on the diagonal $n = m$:
$B_{d, n}(n; 1) =
\sum_{k=0}^{n-1} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, n - k}(n) + 1$. -/
theorem hypergeomBernoulliPolyEval_one_self {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) :
    hypergeomBernoulliPolyEval d n n (1 : R) =
      (∑ k ∈ Finset.range n,
        algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d n (n - k))) + 1 := by
  have h := hypergeomBernoulliOplus_one_sub_of_le (R := R) (d := d) (m := n) (n := n) le_rfl (0 : R)
  rw [hypergeomBernoulliOplus_zero_left, Nat.sub_self, pow_zero, mul_one, hoggattBinom_self,
    map_one] at h
  simp only [hypergeomBernoulliPolyEval_zero_right, ← map_mul] at h
  exact (eq_add_of_sub_eq h).trans (add_comm _ _)

/-- Value at $x = 1$ above the diagonal $m < n$:
$B_{d, n}(m; 1) =
\sum_{k=0}^{m-1} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, n - k}(m)$. -/
theorem hypergeomBernoulliPolyEval_one_of_gt {R : Type*} [CommRing R] [Algebra ℚ R]
    {d m n : ℕ} (hm : m < n) :
    hypergeomBernoulliPolyEval d m n (1 : R) =
      ∑ k ∈ Finset.range m,
        algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m (n - k)) := by
  have h := hypergeomBernoulliOplus_one_sub_of_le (R := R) (d := d) hm.le (0 : R)
  rw [hypergeomBernoulliOplus_zero_left, zero_pow (by omega : n - m ≠ 0), mul_zero] at h
  simp only [hypergeomBernoulliPolyEval_zero_right, ← map_mul, sub_eq_zero] at h
  exact h

/-- Explicit $m = 1, n = 0$ evaluation $B_{d, 0}(1; 1) = B_{d, 0}(1)$. -/
theorem hypergeomBernoulliPolyEval_one_one_zero {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 1 0 (1 : R) = algebraMap ℚ R (hypergeomBernoulliNum d 1 0) := by
  simp [hypergeomBernoulliPolyEval_one_of_lt (R := R) (d := d) (m := 1) (n := 0) (by omega)]

/-- Explicit $m = 1, n = 1$ evaluation $B_{d, 1}(1; 1) = B_{d, 1}(1) + 1$. -/
theorem hypergeomBernoulliPolyEval_one_one_one {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 1 1 (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 1 1) + 1 := by
  simpa using hypergeomBernoulliPolyEval_one_self (R := R) d 1

/-- Explicit $m = 1, n \ge 2$ evaluation $B_{d, n}(1; 1) = B_{d, n}(1)$. -/
theorem hypergeomBernoulliPolyEval_one_one_of_two_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {d n : ℕ} (hn : 2 ≤ n) :
    hypergeomBernoulliPolyEval d 1 n (1 : R) = algebraMap ℚ R (hypergeomBernoulliNum d 1 n) := by
  simpa using hypergeomBernoulliPolyEval_one_of_gt (R := R) (d := d) (m := 1) (n := n) (by omega)

/-- Counterexample at $m = 1, n = 1$ showing that $B_{d, 1}(1; 1) = B_{d, 1}(1) + 1 \ne B_{d, 1}(1)$
contrary to the printed $n \ge 1$ formula. -/
theorem hypergeomBernoulliPolyEval_one_source_typo_counterexample (d : ℕ) :
    hypergeomBernoulliPolyEval d 1 1 (1 : ℚ) ≠ hypergeomBernoulliNum d 1 1 := by
  rw [hypergeomBernoulliPolyEval_one_one_one, Algebra.algebraMap_self, RingHom.id_apply]
  linarith

/-- Explicit $m = 2, n = 0$ evaluation $B_{d, 0}(2; 1) = B_{d, 0}(2)$. -/
theorem hypergeomBernoulliPolyEval_two_one_zero {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 2 0 (1 : R) = algebraMap ℚ R (hypergeomBernoulliNum d 2 0) := by
  simp [hypergeomBernoulliPolyEval_one_of_lt (R := R) (d := d) (m := 2) (n := 0) (by omega)]

/-- Explicit $m = 2, n = 1$ evaluation $B_{d, 1}(2; 1) = B_{d, 1}(2) + B_{d, 0}(2)$. -/
theorem hypergeomBernoulliPolyEval_two_one_one {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 2 1 (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 2 1) +
        algebraMap ℚ R (hypergeomBernoulliNum d 2 0) := by
  have h := hypergeomBernoulliPolyEval_one_of_lt (R := R) (d := d) (m := 2) (n := 1) (by omega)
  simpa [Finset.sum_range_succ] using h

/-- Explicit $m = 2, n = 2$ evaluation
$B_{d, 2}(2; 1) = B_{d, 2}(2) + \langle 2 \rangle_d B_{d, 1}(2) + 1$. -/
theorem hypergeomBernoulliPolyEval_two_one_two {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 2 2 (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 2 2) +
        (simplicialNumber d 2 : R) * algebraMap ℚ R (hypergeomBernoulliNum d 2 1) + 1 := by
  have h := hypergeomBernoulliPolyEval_one_self (R := R) d 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [hoggattBinom_one_right (by omega : 1 ≤ 2), map_mul] using h

/-- Explicit $m = 2, n \ge 3$ evaluation
$B_{d, n}(2; 1) = B_{d, n}(2) + \langle n \rangle_d B_{d, n - 1}(2)$. -/
theorem hypergeomBernoulliPolyEval_two_one_of_three_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {d n : ℕ} (hn : 3 ≤ n) :
    hypergeomBernoulliPolyEval d 2 n (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 2 n) +
        (simplicialNumber d n : R) * algebraMap ℚ R (hypergeomBernoulliNum d 2 (n - 1)) := by
  have h := hypergeomBernoulliPolyEval_one_of_gt (R := R) (d := d) (m := 2) (n := n) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [hoggattBinom_one_right (by omega : 1 ≤ n), map_mul] using h

/-- Counterexample at $m = 2, n = 2$ showing the missing $+ 1$ term in the printed $n \ge 2$
formula. -/
theorem hypergeomBernoulliPolyEval_two_source_typo_counterexample (d : ℕ) :
    hypergeomBernoulliPolyEval d 2 2 (1 : ℚ) ≠
      hypergeomBernoulliNum d 2 2 + (simplicialNumber d 2 : ℚ) * hypergeomBernoulliNum d 2 1 := by
  have h := hypergeomBernoulliPolyEval_two_one_two (R := ℚ) d
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  linarith

private lemma hoggattBinom_two_right (d : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    hoggattBinom d n 2 =
      ((simplicialNumber d (n - 1) : ℚ) * (simplicialNumber d n : ℚ)) /
        (simplicialNumber d 2 : ℚ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsn2 : (simplicialNumber d 2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega : 1 ≤ 2)).ne'
  have hsr : (simplitorial d r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d r).ne'
  rw [hoggattBinom_of_le (by omega), show r + 2 - 2 = r by omega,
    show r + 2 - 1 = r + 1 by omega, simplitorial_succ d (r + 1), simplitorial_succ d r,
    simplitorial_succ d 1, simplitorial_one_right, one_mul]
  push_cast
  field_simp [hsn2, hsr]

/-- Explicit $m = 3, n = 0$ evaluation $B_{d, 0}(3; 1) = B_{d, 0}(3)$. -/
theorem hypergeomBernoulliPolyEval_three_one_zero {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 3 0 (1 : R) = algebraMap ℚ R (hypergeomBernoulliNum d 3 0) := by
  simp [hypergeomBernoulliPolyEval_one_of_lt (R := R) (d := d) (m := 3) (n := 0) (by omega)]

/-- Explicit $m = 3, n = 1$ evaluation $B_{d, 1}(3; 1) = B_{d, 1}(3) + B_{d, 0}(3)$. -/
theorem hypergeomBernoulliPolyEval_three_one_one {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 3 1 (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 3 1) +
        algebraMap ℚ R (hypergeomBernoulliNum d 3 0) := by
  have h := hypergeomBernoulliPolyEval_one_of_lt (R := R) (d := d) (m := 3) (n := 1) (by omega)
  simpa [Finset.sum_range_succ] using h

/-- Explicit $m = 3, n = 2$ evaluation
$B_{d, 2}(3; 1) = B_{d, 2}(3) + \langle 2 \rangle_d B_{d, 1}(3) + B_{d, 0}(3)$. -/
theorem hypergeomBernoulliPolyEval_three_one_two {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 3 2 (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 3 2) +
        (simplicialNumber d 2 : R) * algebraMap ℚ R (hypergeomBernoulliNum d 3 1) +
        algebraMap ℚ R (hypergeomBernoulliNum d 3 0) := by
  have h := hypergeomBernoulliPolyEval_one_of_lt (R := R) (d := d) (m := 3) (n := 2) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [hoggattBinom_one_right (by omega : 1 ≤ 2), map_mul] using h

/-- Explicit $m = 3, n = 3$ evaluation
$B_{d, 3}(3; 1) = B_{d, 3}(3) + \langle 3 \rangle_d B_{d, 2}(3) +
\frac{\langle 2 \rangle_d \langle 3 \rangle_d}{\langle 2 \rangle_d} B_{d, 1}(3) + 1$. -/
theorem hypergeomBernoulliPolyEval_three_one_three {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    hypergeomBernoulliPolyEval d 3 3 (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 3 3) +
        (simplicialNumber d 3 : R) * algebraMap ℚ R (hypergeomBernoulliNum d 3 2) +
        algebraMap ℚ R (((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) /
          (simplicialNumber d 2 : ℚ)) * algebraMap ℚ R (hypergeomBernoulliNum d 3 1) + 1 := by
  have h := hypergeomBernoulliPolyEval_one_self (R := R) d 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [hoggattBinom_one_right (by omega : 1 ≤ 3),
    hoggattBinom_two_right d (by omega : 2 ≤ 3), map_mul] using h

/-- Explicit $m = 3, n \ge 4$ evaluation
$B_{d, n}(3; 1) = B_{d, n}(3) + \langle n \rangle_d B_{d, n - 1}(3) +
\frac{\langle n - 1 \rangle_d \langle n \rangle_d}{\langle 2 \rangle_d} B_{d, n - 2}(3)$. -/
theorem hypergeomBernoulliPolyEval_three_one_of_four_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {d n : ℕ} (hn : 4 ≤ n) :
    hypergeomBernoulliPolyEval d 3 n (1 : R) =
      algebraMap ℚ R (hypergeomBernoulliNum d 3 n) +
        (simplicialNumber d n : R) * algebraMap ℚ R (hypergeomBernoulliNum d 3 (n - 1)) +
        algebraMap ℚ R (((simplicialNumber d (n - 1) : ℚ) * (simplicialNumber d n : ℚ)) /
          (simplicialNumber d 2 : ℚ)) * algebraMap ℚ R (hypergeomBernoulliNum d 3 (n - 2)) := by
  have h := hypergeomBernoulliPolyEval_one_of_gt (R := R) (d := d) (m := 3) (n := n) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [hoggattBinom_one_right (by omega : 1 ≤ n),
    hoggattBinom_two_right d (by omega : 2 ≤ n), map_mul] using h

/-- Counterexample at $m = 3, n = 3$ showing the missing $+ 1$ term in the printed $n \ge 3$
formula. -/
theorem hypergeomBernoulliPolyEval_three_source_typo_counterexample (d : ℕ) :
    hypergeomBernoulliPolyEval d 3 3 (1 : ℚ) ≠
      hypergeomBernoulliNum d 3 3 + (simplicialNumber d 3 : ℚ) * hypergeomBernoulliNum d 3 2 +
        (((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) /
          (simplicialNumber d 2 : ℚ)) * hypergeomBernoulliNum d 3 1 := by
  have h := hypergeomBernoulliPolyEval_three_one_three (R := ℚ) d
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  linarith

/-! ### 6. Inversion formula, corollary, and errata -/

/-- Inversion formula expressing monomials in terms of $\mathrm{S}_d$-hypergeometric Bernoulli
polynomials:
$x^n = \sum_{k=0}^{n} \frac{\langle n \rangle_d!}{(m + 1)_{d, k} \langle n - k \rangle_d!}
B_{d, n - k}(m; x)$. -/
theorem pow_eq_sum_hypergeomBernoulliPolyEval {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R
          ((simplitorial d n : ℚ) /
            (simplicialPochhammer d ((m : ℚ) + 1) k * (simplitorial d (n - k) : ℚ))) *
          hypergeomBernoulliPolyEval d m (n - k) x := by
  have hid := congrArg (fun f : PowerSeries R ↦ (simplitorial d n : R) * PowerSeries.coeff n f)
    (simplicialHypergeomOneSeries_mul_hypergeomBernoulliPolySeries (R := R) d m x)
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hrhs : (simplitorial d n : R) *
      PowerSeries.coeff n (PowerSeries.rescale x (simplicialExpSeries d)) = x ^ n := by
    rw [PowerSeries.coeff_rescale, coeff_simplicialExpSeries,
      show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
    calc algebraMap ℚ R (simplitorial d n : ℚ) *
          (x ^ n * algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹))
        = algebraMap ℚ R ((simplitorial d n : ℚ) * (simplitorial d n : ℚ)⁻¹) * x ^ n := by
            rw [map_mul]; ring
      _ = x ^ n := by rw [mul_inv_cancel₀ hsn, map_one, one_mul]
  rw [hrhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ PowerSeries.coeff k (simplicialHypergeomOneSeries d m : PowerSeries R) *
      PowerSeries.coeff l (hypergeomBernoulliPolySeries d m x)),
    Finset.mul_sum] at hid
  rw [← hid]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_simplicialHypergeomOneSeries, coeff_hypergeomBernoulliPolySeries,
    show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
  have hrat :
      (simplitorial d n : ℚ) /
          (simplicialPochhammer d ((m : ℚ) + 1) k * (simplitorial d (n - k) : ℚ)) =
        (simplitorial d n : ℚ) *
          ((simplicialPochhammer d ((m : ℚ) + 1) k)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹) := by
    rw [← mul_inv, div_eq_mul_inv]
  rw [hrat, map_mul, map_mul]
  ring

/-- Orthogonal inversion relation for $\mathrm{S}_d$-hypergeometric Bernoulli numbers:
$\sum_{k=0}^{n} \frac{\langle n \rangle_d!}{(m + 1)_{d, k} \langle n - k \rangle_d!}
B_{d, n - k}(m) = \delta_{n, 0}$. -/
theorem sum_hypergeomBernoulliNum_inversion (d m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ((simplitorial d n : ℚ) /
        (simplicialPochhammer d ((m : ℚ) + 1) k * (simplitorial d (n - k) : ℚ))) *
        hypergeomBernoulliNum d m (n - k) =
      if n = 0 then 1 else 0 := by
  have h := (pow_eq_sum_hypergeomBernoulliPolyEval (R := ℚ) d m n 0).symm
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hypergeomBernoulliPolyEval_zero_right] at h
  rw [h]
  split_ifs with hn
  · subst hn; simp
  · exact zero_pow hn

/-! ### 7. Concrete exact values and non-vacuity checks -/

/-- Exact value $B_{d, 1}(m) = -\frac{1}{\langle m + 1 \rangle_d}$ for all $d, m \in \mathbb{N}$.
-/
theorem hypergeomBernoulliNum_one_index (d m : ℕ) :
    hypergeomBernoulliNum d m 1 = -(1 / (simplicialNumber d (m + 1) : ℚ)) := by
  have h := sum_hypergeomBernoulliNum_inversion d m 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hp1 : simplicialPochhammer d ((m : ℚ) + 1) 1 = (simplicialNumber d (m + 1) : ℚ) := by
    rw [simplicialPochhammer_succ, simplicialPochhammer_zero, one_mul, Nat.cast_zero, add_zero,
      show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; ring, simplicialPolyEval_natCast]
  simp only [Nat.sub_zero, Nat.sub_self, simplitorial_one_right, simplitorial_zero,
    simplicialPochhammer_zero, hypergeomBernoulliNum_zero, Nat.cast_one, one_mul, mul_one,
    div_one, hp1, one_ne_zero, ↓reduceIte] at h
  linarith

/-- Exact value
$B_{d, 2}(m) = \frac{\langle 2 \rangle_d}{\langle m + 1 \rangle_d^2} -
\frac{\langle 2 \rangle_d}{\langle m + 1 \rangle_d \langle m + 2 \rangle_d}$
for all $d, m \in \mathbb{N}$. -/
theorem hypergeomBernoulliNum_two_index (d m : ℕ) :
    hypergeomBernoulliNum d m 2 =
      (simplicialNumber d 2 : ℚ) / (simplicialNumber d (m + 1) : ℚ) ^ 2 -
        (simplicialNumber d 2 : ℚ) /
          ((simplicialNumber d (m + 1) : ℚ) * (simplicialNumber d (m + 2) : ℚ)) := by
  have h := sum_hypergeomBernoulliNum_inversion d m 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hp1 : simplicialPochhammer d ((m : ℚ) + 1) 1 = (simplicialNumber d (m + 1) : ℚ) := by
    rw [simplicialPochhammer_succ, simplicialPochhammer_zero, one_mul, Nat.cast_zero, add_zero,
      show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; ring, simplicialPolyEval_natCast]
  have hp2 : simplicialPochhammer d ((m : ℚ) + 1) 2 =
      (simplicialNumber d (m + 1) : ℚ) * (simplicialNumber d (m + 2) : ℚ) := by
    rw [simplicialPochhammer_succ, hp1, Nat.cast_one,
      show (m : ℚ) + 1 + 1 = ((m + 2 : ℕ) : ℚ) by push_cast; ring, simplicialPolyEval_natCast]
  have hs2 : simplitorial d 2 = simplicialNumber d 2 := by
    rw [simplitorial_succ, simplitorial_one_right, one_mul]
  have hsn2 : (simplicialNumber d 2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega : 1 ≤ 2)).ne'
  simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self, hs2, simplitorial_one_right,
    simplitorial_zero, simplicialPochhammer_zero, hypergeomBernoulliNum_zero,
    hypergeomBernoulliNum_one_index, Nat.cast_one, one_mul, mul_one, div_self hsn2,
    hp1, hp2, OfNat.ofNat_ne_zero, ↓reduceIte] at h
  have hs1 : (simplicialNumber d (m + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega)).ne'
  have hs2' : (simplicialNumber d (m + 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega)).ne'
  field_simp [hs1, hs2', hsn2] at h ⊢
  linarith

private lemma simplicialPochhammer_two_two (k : ℕ) :
    simplicialPochhammer 2 2 k = (simplitorial 2 (k + 1) : ℚ) := by
  have hp := simplicialPochhammer_natCast_succ_mul_simplitorial (R := ℚ) 2 1 k
  rw [simplitorial_one_right, Nat.cast_one, mul_one, one_add_one_eq_two, Nat.add_comm 1 k] at hp
  exact hp

theorem hypergeomBernoulliNum_two_one_one : hypergeomBernoulliNum 2 1 1 = -1 / 3 := by
  rw [hypergeomBernoulliNum_one_index, show simplicialNumber 2 2 = 3 by decide]; norm_num

theorem hypergeomBernoulliNum_two_one_two : hypergeomBernoulliNum 2 1 2 = 1 / 6 := by
  rw [hypergeomBernoulliNum_two_index, show simplicialNumber 2 2 = 3 by decide,
    show simplicialNumber 2 3 = 6 by decide]
  norm_num

theorem hypergeomBernoulliNum_two_one_three : hypergeomBernoulliNum 2 1 3 = -1 / 10 := by
  have h := sum_hypergeomBernoulliNum_inversion 2 1 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at h
  simp only [Nat.sub_zero, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
    Nat.cast_one, one_add_one_eq_two, simplicialPochhammer_two_two,
    show simplitorial 2 4 = 180 by decide, show simplitorial 2 3 = 18 by decide,
    show simplitorial 2 2 = 3 by decide, simplitorial_one_right, simplitorial_zero,
    hypergeomBernoulliNum_zero, hypergeomBernoulliNum_two_one_one,
    hypergeomBernoulliNum_two_one_two, OfNat.ofNat_ne_zero, ↓reduceIte] at h
  norm_num at h
  linarith

theorem hypergeomBernoulliNum_two_two_one : hypergeomBernoulliNum 2 2 1 = -1 / 6 := by
  rw [hypergeomBernoulliNum_one_index, show simplicialNumber 2 3 = 6 by decide]; norm_num

theorem hypergeomBernoulliNum_two_two_two : hypergeomBernoulliNum 2 2 2 = 1 / 30 := by
  rw [hypergeomBernoulliNum_two_index, show simplicialNumber 2 2 = 3 by decide,
    show simplicialNumber 2 3 = 6 by decide, show simplicialNumber 2 4 = 10 by decide]
  norm_num

theorem hypergeomBernoulliPoly_two_two_one :
    hypergeomBernoulliPoly 2 2 1 = X - C (1 / 6 : ℚ) := by
  rw [hypergeomBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one, hoggattBinom_zero_right,
    hoggattBinom_self, hypergeomBernoulliNum_zero, hypergeomBernoulliNum_two_two_one,
    map_one, one_mul]
  rw [sub_eq_add_neg, ← map_neg]
  congr 2
  norm_num

theorem hypergeomBernoulliPoly_two_two_two :
    hypergeomBernoulliPoly 2 2 2 = X ^ 2 - C (1 / 2 : ℚ) * X + C (1 / 30 : ℚ) := by
  rw [hypergeomBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self, pow_zero, pow_one, mul_one,
    hoggattBinom_zero_right, hoggattBinom_one_right (by omega : 1 ≤ 2), hoggattBinom_self,
    show simplicialNumber 2 2 = 3 by decide, hypergeomBernoulliNum_zero,
    hypergeomBernoulliNum_two_two_one, hypergeomBernoulliNum_two_two_two]
  norm_num
  ring

/-- Counterexample at $d = 2, m = 1, n = 1, x = 0, y = 1$ showing that the literally printed
translation formula with $B_{d, n}(m; x)$ inside the sum yields $-2/3$ whereas
$B_{2, 1}(1; 0 \oplus_2 1) = 2/3$. -/
theorem hypergeomBernoulliOplus_source_typo_counterexample :
    hypergeomBernoulliOplus 2 1 1 (0 : ℚ) 1 ≠
      ∑ k ∈ Finset.range (1 + 1),
        hoggattBinom 2 1 k * hypergeomBernoulliPolyEval 2 1 1 (0 : ℚ) * (1 : ℚ) ^ (1 - k) := by
  rw [hypergeomBernoulliOplus_zero_left, hypergeomBernoulliPolyEval_one_one_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [hypergeomBernoulliNum_two_one_one]
  norm_num

/-- Counterexample at $d = 2, m = 1, n = 3, x = 0$ showing that replacing $\langle n - k \rangle_d!$
by $\langle n - k \rangle_d$ in the inversion formula fails. -/
theorem hypergeomBernoulliPoly_inversion_source_typo_counterexample :
    (0 : ℚ) ^ 3 ≠
      ∑ k ∈ Finset.range (3 + 1),
        ((simplitorial 2 3 : ℚ) /
          (simplicialPochhammer 2 ((1 : ℚ) + 1) k * (simplicialNumber 2 (3 - k) : ℚ))) *
          hypergeomBernoulliPolyEval 2 1 (3 - k) (0 : ℚ) := by
  simp only [hypergeomBernoulliPolyEval_zero_right, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
    one_add_one_eq_two, simplicialPochhammer_two_two, show simplitorial 2 4 = 180 by decide,
    show simplitorial 2 3 = 18 by decide, show simplitorial 2 2 = 3 by decide,
    show simplicialNumber 2 3 = 6 by decide, show simplicialNumber 2 2 = 3 by decide,
    simplicialNumber_one_right, simplicialNumber_zero_right (by omega : 1 ≤ 2),
    hypergeomBernoulliNum_zero, hypergeomBernoulliNum_two_one_one,
    hypergeomBernoulliNum_two_one_two, hypergeomBernoulliNum_two_one_three]
  norm_num

/-- Counterexample at $d = 2, m = 1, n = 3$ showing that replacing $\langle n - k \rangle_d!$
by $\langle n - k \rangle_d$ in the $B_{d, n}(m)$ inversion corollary fails. -/
theorem hypergeomBernoulliNum_inversion_source_typo_counterexample :
    (∑ k ∈ Finset.range (3 + 1),
      ((simplitorial 2 3 : ℚ) /
        (simplicialPochhammer 2 ((1 : ℚ) + 1) k * (simplicialNumber 2 (3 - k) : ℚ))) *
        hypergeomBernoulliNum 2 1 (3 - k)) ≠ 0 := by
  have h := hypergeomBernoulliPoly_inversion_source_typo_counterexample
  simp only [hypergeomBernoulliPolyEval_zero_right, Algebra.algebraMap_self, RingHom.id_apply] at h
  norm_num at h ⊢
  exact Ne.symm h

/-- Non-zero-denominator refinement of the inversion erratum at $d = 2, m = 1, n = 3$:
every $k < 3$ term has strictly positive denominator $\langle 3 - k \rangle_2 > 0$, yet adding
the valid $k = 3$ term $\frac{\langle 3 \rangle_2!}{(2)_{2, 3} \langle 0 \rangle_2!}
B_{2, 0}(1) = \frac{1}{10}$ yields $-\frac{1}{5} \ne 0$ (and $\langle 3 - 3 \rangle_2 = 0$). -/
theorem hypergeomBernoulliNum_inversion_source_typo_pos_denom_counterexample :
    simplicialNumber 2 (3 - 3) = 0 ∧
      (∀ k ∈ Finset.range 3,
        0 < simplicialPochhammer 2 ((1 : ℚ) + 1) k * (simplicialNumber 2 (3 - k) : ℚ)) ∧
      (∑ k ∈ Finset.range 3,
        ((simplitorial 2 3 : ℚ) /
          (simplicialPochhammer 2 ((1 : ℚ) + 1) k * (simplicialNumber 2 (3 - k) : ℚ))) *
          hypergeomBernoulliNum 2 1 (3 - k)) +
        ((simplitorial 2 3 : ℚ) /
          (simplicialPochhammer 2 ((1 : ℚ) + 1) 3 * (simplitorial 2 0 : ℚ))) *
          hypergeomBernoulliNum 2 1 0 ≠ 0 := by
  refine ⟨by decide, fun k hk ↦ ?_, ?_⟩
  · have hk3 : k < 3 := Finset.mem_range.mp hk
    exact mul_pos (simplicialPochhammer_rat_pos (by positivity) k)
      (Nat.cast_pos.mpr (simplicialNumber_pos (by omega)))
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
      one_add_one_eq_two, simplicialPochhammer_two_two, show simplitorial 2 4 = 180 by decide,
      show simplitorial 2 3 = 18 by decide, show simplitorial 2 2 = 3 by decide,
      simplitorial_zero, show simplicialNumber 2 3 = 6 by decide,
      show simplicialNumber 2 2 = 3 by decide, simplicialNumber_one_right,
      hypergeomBernoulliNum_zero, hypergeomBernoulliNum_two_one_one,
      hypergeomBernoulliNum_two_one_two, hypergeomBernoulliNum_two_one_three]
    norm_num

/-! ### 8. Classical $d = 1$ bridge to Howard's hypergeometric Bernoulli numbers and polynomials -/

private lemma simplicialPochhammer_one_natCast_succ (m k : ℕ) :
    simplicialPochhammer 1 ((m : ℚ) + 1) k = ((m + k).factorial : ℚ) / (m.factorial : ℚ) := by
  have hp := simplicialPochhammer_natCast_succ_mul_simplitorial (R := ℚ) 1 m k
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [simplitorial_one_left, simplitorial_one_left] at hp
  field_simp [hmf]
  exact hp

/-- At dimension $d = 1$, `simplicialHypergeomOneSeries 1 m` coincides with Howard's
`PowerSeries.hypergeomExpTail`. -/
theorem simplicialHypergeomOneSeries_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    (simplicialHypergeomOneSeries 1 m : PowerSeries R) = PowerSeries.hypergeomExpTail R m := by
  ext k
  rw [coeff_simplicialHypergeomOneSeries, PowerSeries.coeff_hypergeomExpTail,
    simplicialPochhammer_one_natCast_succ, inv_div]

/-- At dimension $d = 1$, `hypergeomBernoulliNumSeries 1 m` coincides with
`PowerSeries.hypergeomBernoulli`. -/
theorem hypergeomBernoulliNumSeries_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    (hypergeomBernoulliNumSeries 1 m : PowerSeries R) = PowerSeries.hypergeomBernoulli R m := by
  have hq : (hypergeomBernoulliNumSeries 1 m : PowerSeries ℚ) =
      PowerSeries.hypergeomBernoulli ℚ m := by
    have hmul1 : (simplicialHypergeomOneSeries 1 m : PowerSeries ℚ) *
        (hypergeomBernoulliNumSeries 1 m : PowerSeries ℚ) = 1 :=
      simplicialHypergeomOneSeries_mul_hypergeomBernoulliNumSeries 1 m
    have hmul2 : (simplicialHypergeomOneSeries 1 m : PowerSeries ℚ) *
        PowerSeries.hypergeomBernoulli ℚ m = 1 := by
      rw [simplicialHypergeomOneSeries_one_left]
      exact PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli ℚ m
    have hunit : IsUnit (simplicialHypergeomOneSeries 1 m : PowerSeries ℚ) := by
      rw [simplicialHypergeomOneSeries_one_left]
      exact PowerSeries.isUnit_hypergeomExpTail ℚ m
    exact hunit.mul_left_cancel (hmul1.trans hmul2.symm)
  have hmap_r : PowerSeries.hypergeomBernoulli R m =
      PowerSeries.map (algebraMap ℚ R) (PowerSeries.hypergeomBernoulli ℚ m) :=
    (PowerSeries.map_hypergeomBernoulli (algebraMap ℚ R) m).symm
  rw [hypergeomBernoulliNumSeries_def, hmap_r, ← hq, hypergeomBernoulliNumSeries_def,
    Algebra.algebraMap_self, PowerSeries.map_id, id_eq]

/-- At dimension $d = 1$, the $\mathrm{S}_1$-hypergeometric Bernoulli numbers coincide with Howard's
hypergeometric Bernoulli numbers `Bernoulli.bernoulliHypergeom`:
$B_{1, n}(m) = B_n(m)$. -/
@[simp, grind =]
theorem hypergeomBernoulliNum_one_left (m n : ℕ) :
    hypergeomBernoulliNum 1 m n = Bernoulli.bernoulliHypergeom m n := by
  have hc := congrArg (PowerSeries.coeff n) (hypergeomBernoulliNumSeries_one_left (R := ℚ) m)
  simp only [coeff_hypergeomBernoulliNumSeries, PowerSeries.coeff_hypergeomBernoulli,
    simplitorial_one_left, Algebra.algebraMap_self, RingHom.id_apply] at hc
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hnf] at hc
  exact hc

/-- At dimension $d = 1$, `hypergeomBernoulliPolySeries 1 m x` coincides with
`PowerSeries.hypergeomBernoulliPoly m x`. -/
theorem hypergeomBernoulliPolySeries_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    (x : R) :
    hypergeomBernoulliPolySeries 1 m x = PowerSeries.hypergeomBernoulliPoly m x := by
  rw [hypergeomBernoulliPolySeries_def, hypergeomBernoulliNumSeries_one_left,
    simplicialExpSeries_one_left, PowerSeries.hypergeomBernoulliPoly_eq_mul_rescale_exp]

/-- At dimension $d = 1$, the $\mathrm{S}_1$-hypergeometric Bernoulli polynomials coincide with
Howard's `Polynomial.bernoulliHypergeom`: $B_{1, n}(m; X) = B_n(m, X)$. -/
@[simp, grind =]
theorem hypergeomBernoulliPoly_one_left (m n : ℕ) :
    hypergeomBernoulliPoly 1 m n = Polynomial.bernoulliHypergeom m n := by
  rw [hypergeomBernoulliPoly_eq_sum, Polynomial.bernoulliHypergeom_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hoggattBinom_one_left, hypergeomBernoulliNum_one_left,
    Polynomial.C_mul_X_pow_eq_monomial, mul_comm]

/-- At dimension $d = 1$, `hypergeomBernoulliPolyEval 1 m n x` evaluates
`Polynomial.bernoulliHypergeom m n` at `x`. -/
@[simp, grind =]
theorem hypergeomBernoulliPolyEval_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (m n : ℕ)
    (x : R) :
    hypergeomBernoulliPolyEval 1 m n x =
      Polynomial.aeval x (Polynomial.bernoulliHypergeom m n) := by
  rw [← aeval_hypergeomBernoulliPoly, hypergeomBernoulliPoly_one_left]

/-- At dimension $d = 1$ and $m \ge 1$, the complex generating series converges to
`Bernoulli.hypergeomBernoulliGenKernel m z t` on the full open disk $\|t\| < 2\pi$. -/
theorem hasSum_complex_hypergeomBernoulliPoly_one_of_norm_lt_two_pi {m : ℕ} (hm : 1 ≤ m)
    (z : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ hypergeomBernoulliPolyEval 1 m n z * t ^ n / (simplitorial 1 n : ℂ))
      (Bernoulli.hypergeomBernoulliGenKernel m z t) := by
  simpa [hypergeomBernoulliPolyEval_one_left, simplitorial_one_left] using
    Bernoulli.hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial hm z ht

/-- Joint non-vacuity witness for Section 4 (`hypergeomBernoulliNum`, `hypergeomBernoulliPoly`,
Appell differentiation, deformed $x \oplus_d 1$ difference, and the $d = 1$ bridge to Howard's
hypergeometric Bernoulli numbers, polynomials, and generating kernel). -/
theorem hypergeomBernoulli_joint_nonvacuity :
    (hypergeomBernoulliNum 1 2 3 = Bernoulli.bernoulliHypergeom 2 3 ∧
        hypergeomBernoulliPoly 1 2 3 = Polynomial.bernoulliHypergeom 2 3 ∧
        HasSum
          (fun n : ℕ ↦
            hypergeomBernoulliPolyEval 1 2 n (2 : ℂ) * (1 / 4 : ℂ) ^ n /
              (simplitorial 1 n : ℂ))
          (Bernoulli.hypergeomBernoulliGenKernel 2 2 (1 / 4 : ℂ))) ∧
      (simplicialDeriv 2 (fun y : ℝ ↦ hypergeomBernoulliPolyEval 2 2 3 y) 2 =
          (simplicialNumber 2 3 : ℝ) * hypergeomBernoulliPolyEval 2 2 2 2 ∧
        (simplicialNumber 2 3 : ℝ) * hypergeomBernoulliPolyEval 2 2 2 2 ≠ 0) ∧
      (hypergeomBernoulliOplus 2 2 3 (2 : ℝ) 1 -
          ∑ k ∈ Finset.range 2,
            algebraMap ℚ ℝ (hoggattBinom 2 3 k) *
              hypergeomBernoulliPolyEval 2 2 (3 - k) (2 : ℝ) =
          algebraMap ℚ ℝ (hoggattBinom 2 3 2) * (2 : ℝ) ^ (3 - 2) ∧
        algebraMap ℚ ℝ (hoggattBinom 2 3 2) * (2 : ℝ) ^ (3 - 2) ≠ 0) := by
  have hpi : ‖(1 / 4 : ℂ)‖ < 2 * Real.pi := by
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hn : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    linarith
  have hne1 : (simplicialNumber 2 3 : ℝ) * hypergeomBernoulliPolyEval 2 2 2 (2 : ℝ) ≠ 0 := by
    rw [← aeval_hypergeomBernoulliPoly, hypergeomBernoulliPoly_two_two_two,
      show simplicialNumber 2 3 = 6 by decide]
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast]
    norm_num
  have hne2 : algebraMap ℚ ℝ (hoggattBinom 2 3 2) * (2 : ℝ) ^ (3 - 2) ≠ 0 := by
    rw [hoggattBinom_symm (by omega : 2 ≤ 3), show (3 : ℕ) - 2 = 1 by rfl,
      hoggattBinom_one_right (by omega : 1 ≤ 3), show simplicialNumber 2 3 = 6 by decide]
    simp
  exact ⟨⟨hypergeomBernoulliNum_one_left 2 3, hypergeomBernoulliPoly_one_left 2 3,
      hasSum_complex_hypergeomBernoulliPoly_one_of_norm_lt_two_pi (by omega : 1 ≤ 2) 2 hpi⟩,
    ⟨simplicialDeriv_hypergeomBernoulliPolyEval (by omega : 1 ≤ 2) 2 3 2, hne1⟩,
    ⟨hypergeomBernoulliOplus_one_sub_of_le (by omega : 2 ≤ 3) (2 : ℝ), hne2⟩⟩

end Papers.arxiv_2603_28940
