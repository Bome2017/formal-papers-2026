module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Rigidity Property
   of the Deformed q-Exponential Function", arXiv:2609.14095, https://arxiv.org/abs/2609.14095.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14095.DeformedPolynomials
public import Papers.arxiv_2609_14095.DeformedQExp

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generating Functions and Multiplicative Inversion Rigidity for the Deformed $q$-Exponential

This module establishes the generating-function identities and multiplicative inversion rigidity
theorems from Sections 3–4 of Ronald Orozco López, *A Rigidity Property of the Deformed
$q$-Exponential Function* (`arXiv:2609.14095`).

Combining the algebraic theory of $(u, v)$-deformed homogeneous polynomials
`Papers.arxiv_2609_14095.deformedHomogPoly` and alternating coefficient polynomials
`Papers.arxiv_2609_14095.deformedCoeffPoly` with both the formal power series carrier
`Papers.arxiv_2609_14095.deformedQExpSeries` and the analytic series carrier
`Papers.arxiv_2609_14095.deformedQExp`, we prove:

1. The formal and analytic Cauchy-product generating functions
   $$e_q(x z, u) e_q(y z, v) = \sum_{n=0}^{\infty} R_n(x, y; u, v \mid q) \frac{z^n}{(q; q)_n}$$
   and their alternating specialization
   $$e_q(z, u) e_q(-z, v) = \sum_{n=0}^{\infty} P_n(u, v; q) \frac{z^n}{(q; q)_n}.$$
2. The equivalence between the formal multiplicative inversion identity $e_q(z, u) e_q(-z, v) = 1$
   and the simultaneous vanishing $P_n(u, v; q) = 0$ for all $n \ge 1$.
3. Symmetric parity along the diagonal $u = v$: odd-degree formal coefficients vanish, the product
   $e_q(X, u) e_q(-X, u)$ is invariant under $X \mapsto -X$, and analytically
   $$e_q(z, u) e_q(-z, u) = 1 + \sum_{n=1}^{\infty} P_{2n}(u, u; q) \frac{z^{2n}}{(q; q)_{2n}}$$
   for $0 < q < 1$, $\lVert u \rVert \le 1$, and $\lVert z \rVert < 1$.
4. Algebraic and analytic rigidity of multiplicative inversion: both as formal power series over
   $\mathbb{C}$ (and more generally over characteristic-zero fields with $q \notin \{-1, 1\}$ and
   nonvanishing $(q; q)_m$) and as convergent analytic series on the open unit disk
   $\lVert z \rVert < 1$, $e_q(z, u) e_q(-z, v) = 1$ holds if and only if
   $(u, v) \in \{(1, q), (q, 1)\}$.
5. Concrete non-vacuity and separation benchmarks at $q = 1 / 2$ confirming formal and analytic
   inversion at $(1, 1 / 2)$ and $(1 / 2, 1)$ while ruling out Exton's pair
   $(\sqrt{1 / 2}, \sqrt{1 / 2})$, the Rogers--Ramanujan pair $(1 / 4, 1 / 4)$, the affine-line
   midpoint $(3 / 4, 3 / 4)$, and $(1, 1)$.

## Main declarations

- `Papers.arxiv_2609_14095.coeff_rescale_mul_rescale_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.coeff_rescale_mul_rescale_deformedQExpSeries_of_forall`,
  `Papers.arxiv_2609_14095.rescale_mul_rescale_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.rescale_mul_rescale_deformedQExpSeries_complex`,
  `Papers.arxiv_2609_14095.hasSum_deformedQExp_mul`,
  `deformedQExp_mul_eq_tsum_deformedHomogPoly`: formal and analytic Cauchy-product
  generating functions of $R_n(x, y; u, v \mid q)$.
- `Papers.arxiv_2609_14095.coeff_deformedQExpSeries_mul_rescale_neg_one`,
  `Papers.arxiv_2609_14095.coeff_deformedQExpSeries_mul_rescale_neg_one_of_forall`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one_complex`,
  `Papers.arxiv_2609_14095.hasSum_deformedQExp_mul_neg`,
  `deformedQExp_mul_neg_eq_tsum_deformedCoeffPoly`: formal and analytic generating
  functions of $P_n(u, v; q)$ via $e_q(z, u) e_q(-z, v)$.
- `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one_eq_one_iff_forall`,
  `deformedQExpSeries_mul_neg_eq_one_iff_deformedCoeffPoly_eq_zero`: equivalence between
  $e_q(z, u) e_q(-z, v) = 1$ and $\forall n \ge 1, P_n(u, v; q) = 0$.
- `Papers.arxiv_2609_14095.coeff_odd_deformedQExpSeries_mul_neg_self`,
  `Papers.arxiv_2609_14095.rescale_neg_one_deformedQExpSeries_mul_neg_self`,
  `Papers.arxiv_2609_14095.deformedQExp_mul_neg_self_eq_one_add_tsum_even_of_norm_lt_one`,
  `deformedQExp_mul_neg_self_eq_one_add_tsum_even`: odd-coefficient vanishing, formal
  evenness, and even-index analytic series expansion of $e_q(z, u) e_q(-z, u)$.
- `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_of_ne`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_of_norm_lt_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_or`,
  `deformedQExp_mul_neg_eq_one_on_ball_iff`: formal and analytic rigidity theorems
  characterizing $(u, v) \in \{(1, q), (q, 1)\}$ as the sole solutions of
  $e_q(z, u) e_q(-z, v) = 1$.
- `Papers.arxiv_2609_14095.deformedQExp_inversion_one_half_jackson_witness`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_exton_one_half_ne_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_rogersRamanujan_one_half_ne_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_midpoint_one_half_ne_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_one_one_half_ne_one`,
  `deformedQExpSeries_one_half_separation_witness`: concrete non-vacuity and separation
  benchmarks at $q = 1 / 2$.

## Source correspondence

All references point to `main.tex`:
- Section 3.1, Eq. (3) (line 147):
  `Papers.arxiv_2609_14095.coeff_rescale_mul_rescale_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.coeff_rescale_mul_rescale_deformedQExpSeries_of_forall`,
  `Papers.arxiv_2609_14095.rescale_mul_rescale_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.rescale_mul_rescale_deformedQExpSeries_complex`,
  `Papers.arxiv_2609_14095.hasSum_deformedQExp_mul`,
  `Papers.arxiv_2609_14095.deformedQExp_mul_eq_tsum_deformedHomogPoly`.
- Section 3.3, Eq. (6) (line 168):
  `Papers.arxiv_2609_14095.coeff_deformedQExpSeries_mul_rescale_neg_one`,
  `Papers.arxiv_2609_14095.coeff_deformedQExpSeries_mul_rescale_neg_one_of_forall`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one_complex`,
  `Papers.arxiv_2609_14095.hasSum_deformedQExp_mul_neg`,
  `Papers.arxiv_2609_14095.deformedQExp_mul_neg_eq_tsum_deformedCoeffPoly`.
- Section 3.3, Proposition 1 (lines 171–175):
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one_eq_one_iff_forall`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_deformedCoeffPoly_eq_zero`.
- Section 4.1, symmetric even-series expansion (lines 253–261):
  `Papers.arxiv_2609_14095.coeff_odd_deformedQExpSeries_mul_neg_self`,
  `Papers.arxiv_2609_14095.rescale_neg_one_deformedQExpSeries_mul_neg_self`,
  `Papers.arxiv_2609_14095.deformedQExp_mul_neg_self_eq_one_add_tsum_even_of_norm_lt_one`,
  `Papers.arxiv_2609_14095.deformedQExp_mul_neg_self_eq_one_add_tsum_even`.
- Section 4.2, Theorem 1 (lines 316–339):
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_of_ne`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_of_norm_lt_one`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff`,
  `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_or`,
  `Papers.arxiv_2609_14095.deformedQExp_mul_neg_eq_one_on_ball_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2609_14095

open QCalculus

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  exact hq1

/-! ### Generating function of the $(u, v)$-deformed homogeneous polynomials -/

section HomogGeneratingFunction

private lemma sum_deformedQExpTerm_mul_eq {K : Type*} [Field K] {q : K} (x y u v z : K) {n : ℕ}
    (hq : ∀ m ≤ n, TauCeti.qPochhammer q q m ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        deformedQExpTerm q v (y * z) k * deformedQExpTerm q u (x * z) (n - k)) =
      deformedHomogPoly x y u v q n * z ^ n / TauCeti.qPochhammer q q n := by
  rw [deformedHomogPoly_def, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hk_ne : TauCeti.qPochhammer q q k ≠ 0 := hq k hkn
  have hnk_ne : TauCeti.qPochhammer q q (n - k) ≠ 0 := hq (n - k) (Nat.sub_le n k)
  have hn_ne : TauCeti.qPochhammer q q n ≠ 0 := hq n le_rfl
  have hzpow : z ^ (n - k) * z ^ k = z ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [deformedQExpTerm_def, deformedQExpTerm_def, qBinom_eq_qPochhammer_div hkn hk_ne hnk_ne,
    mul_pow x z, mul_pow y z, ← hzpow]
  field_simp [hk_ne, hnk_ne, hn_ne]

/-- Degree-$n$ formal Cauchy-product coefficient of $e_q(x X, u) e_q(y X, v)$ over a field `K`
assuming $(q; q)_m \ne 0$ for all $m \le n$. -/
theorem coeff_rescale_mul_rescale_deformedQExpSeries {K : Type*} [Field K] {q : K}
    (x y u v : K) {n : ℕ} (hq : ∀ m ≤ n, TauCeti.qPochhammer q q m ≠ 0) :
    PowerSeries.coeff n
        (PowerSeries.rescale x (deformedQExpSeries q u) *
          PowerSeries.rescale y (deformedQExpSeries q v)) =
      deformedHomogPoly x y u v q n / TauCeti.qPochhammer q q n := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum := sum_deformedQExpTerm_mul_eq x y u v 1 hq
  simp only [mul_one, one_pow] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Prod.swap_prod_mk, coeff_rescale_deformedQExpSeries_eq_deformedQExpTerm, mul_comm]

/-- Degree-$n$ formal Cauchy-product coefficient of $e_q(x X, u) e_q(y X, v)$ over a field `K`
assuming $(q; q)_m \ne 0$ for every $m \in \mathbb{N}$. -/
theorem coeff_rescale_mul_rescale_deformedQExpSeries_of_forall {K : Type*} [Field K] {q : K}
    (hq : ∀ m, TauCeti.qPochhammer q q m ≠ 0) (x y u v : K) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.rescale x (deformedQExpSeries q u) *
          PowerSeries.rescale y (deformedQExpSeries q v)) =
      deformedHomogPoly x y u v q n / TauCeti.qPochhammer q q n :=
  coeff_rescale_mul_rescale_deformedQExpSeries x y u v fun m _ ↦ hq m

/-- Formal power series generating-function identity
$e_q(x X, u) e_q(y X, v) = \sum_{n=0}^{\infty} R_n(x, y; u, v \mid q) \frac{X^n}{(q; q)_n}$
over a field `K` when $(q; q)_m \ne 0$ for all $m \in \mathbb{N}$. -/
theorem rescale_mul_rescale_deformedQExpSeries {K : Type*} [Field K] {q : K}
    (hq : ∀ m, TauCeti.qPochhammer q q m ≠ 0) (x y u v : K) :
    PowerSeries.rescale x (deformedQExpSeries q u) *
        PowerSeries.rescale y (deformedQExpSeries q v) =
      PowerSeries.mk fun n ↦ deformedHomogPoly x y u v q n / TauCeti.qPochhammer q q n := by
  ext n
  rw [coeff_rescale_mul_rescale_deformedQExpSeries_of_forall hq, PowerSeries.coeff_mk]

/-- Complex formal power series generating-function identity
$e_q(x X, u) e_q(y X, v) = \sum_{n=0}^{\infty} R_n(x, y; u, v \mid q) \frac{X^n}{(q; q)_n}$
for $0 < q < 1$ and $x, y, u, v \in \mathbb{C}$. -/
theorem rescale_mul_rescale_deformedQExpSeries_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x y u v : ℂ) :
    PowerSeries.rescale x (deformedQExpSeries (q : ℂ) u) *
        PowerSeries.rescale y (deformedQExpSeries (q : ℂ) v) =
      PowerSeries.mk fun n ↦
        deformedHomogPoly x y u v (q : ℂ) n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n :=
  rescale_mul_rescale_deformedQExpSeries
    (qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)) x y u v

private lemma summable_norm_deformedHomogPoly_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜]
    {q x y u v z : 𝕜} (hq : ‖q‖ < 1)
    (hu : Summable fun n : ℕ ↦ ‖deformedQExpTerm q u (x * z) n‖)
    (hv : Summable fun n : ℕ ↦ ‖deformedQExpTerm q v (y * z) n‖) :
    Summable fun n : ℕ ↦ ‖deformedHomogPoly x y u v q n * z ^ n / TauCeti.qPochhammer q q n‖ := by
  refine (summable_norm_sum_mul_range_of_summable_norm hv hu).congr fun n ↦ ?_
  rw [sum_deformedQExpTerm_mul_eq x y u v z
    (fun m _ ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq m)]

/-- Analytic Cauchy-product generating-function identity (`HasSum` form) for
$e_q(x z, u) e_q(y z, v)$ over a complete normed field when $\lVert q \rVert < 1$ and both factor
series are absolutely summable. -/
theorem hasSum_deformedQExp_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x y u v z : 𝕜} (hq : ‖q‖ < 1)
    (hu : Summable fun n : ℕ ↦ ‖deformedQExpTerm q u (x * z) n‖)
    (hv : Summable fun n : ℕ ↦ ‖deformedQExpTerm q v (y * z) n‖) :
    HasSum
      (fun n : ℕ ↦ deformedHomogPoly x y u v q n * z ^ n / TauCeti.qPochhammer q q n)
      (deformedQExp q u (x * z) * deformedQExp q v (y * z)) := by
  rw [deformedQExp_def, deformedQExp_def, mul_comm]
  refine (hasSum_sum_range_mul_of_summable_norm hv hu).congr_fun fun n ↦ ?_
  exact (sum_deformedQExpTerm_mul_eq x y u v z
    (fun m _ ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq m)).symm

/-- Analytic Cauchy-product generating-function identity
$e_q(x z, u) e_q(y z, v) = \sum_{n=0}^{\infty} R_n(x, y; u, v \mid q) \frac{z^n}{(q; q)_n}$
over a complete normed field when $\lVert q \rVert < 1$ and both factor series are absolutely
summable. -/
theorem deformedQExp_mul_eq_tsum_deformedHomogPoly {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x y u v z : 𝕜} (hq : ‖q‖ < 1)
    (hu : Summable fun n : ℕ ↦ ‖deformedQExpTerm q u (x * z) n‖)
    (hv : Summable fun n : ℕ ↦ ‖deformedQExpTerm q v (y * z) n‖) :
    deformedQExp q u (x * z) * deformedQExp q v (y * z) =
      ∑' n : ℕ, deformedHomogPoly x y u v q n * z ^ n / TauCeti.qPochhammer q q n :=
  (hasSum_deformedQExp_mul hq hu hv).tsum_eq.symm

end HomogGeneratingFunction

/-! ### Generating function of the alternating coefficient polynomials $P_n(u, v; q)$ -/

section CoeffGeneratingFunction

/-- Degree-$n$ formal coefficient of $e_q(X, u) e_q(-X, v)$ over a field `K` assuming
$(q; q)_m \ne 0$ for all $m \le n$. -/
theorem coeff_deformedQExpSeries_mul_rescale_neg_one {K : Type*} [Field K] {q : K}
    (u v : K) {n : ℕ} (hq : ∀ m ≤ n, TauCeti.qPochhammer q q m ≠ 0) :
    PowerSeries.coeff n
        (deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q v)) =
      deformedCoeffPoly u v q n / TauCeti.qPochhammer q q n := by
  have h1 : PowerSeries.rescale (1 : K) (deformedQExpSeries q u) = deformedQExpSeries q u := by
    simp [PowerSeries.rescale_one]
  rw [← h1, coeff_rescale_mul_rescale_deformedQExpSeries 1 (-1) u v hq, ← deformedCoeffPoly_def]

/-- Degree-$n$ formal coefficient of $e_q(X, u) e_q(-X, v)$ over a field `K` assuming
$(q; q)_m \ne 0$ for all $m \in \mathbb{N}$. -/
theorem coeff_deformedQExpSeries_mul_rescale_neg_one_of_forall {K : Type*} [Field K] {q : K}
    (hq : ∀ m, TauCeti.qPochhammer q q m ≠ 0) (u v : K) (n : ℕ) :
    PowerSeries.coeff n
        (deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q v)) =
      deformedCoeffPoly u v q n / TauCeti.qPochhammer q q n :=
  coeff_deformedQExpSeries_mul_rescale_neg_one u v fun m _ ↦ hq m

/-- Formal power series generating-function identity
$e_q(X, u) e_q(-X, v) = \sum_{n=0}^{\infty} P_n(u, v; q) \frac{X^n}{(q; q)_n}$
over a field `K` when $(q; q)_m \ne 0$ for all $m \in \mathbb{N}$. -/
theorem deformedQExpSeries_mul_rescale_neg_one {K : Type*} [Field K] {q : K}
    (hq : ∀ m, TauCeti.qPochhammer q q m ≠ 0) (u v : K) :
    deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q v) =
      PowerSeries.mk fun n ↦ deformedCoeffPoly u v q n / TauCeti.qPochhammer q q n := by
  ext n
  rw [coeff_deformedQExpSeries_mul_rescale_neg_one_of_forall hq, PowerSeries.coeff_mk]

/-- Complex formal power series generating-function identity
$e_q(X, u) e_q(-X, v) = \sum_{n=0}^{\infty} P_n(u, v; q) \frac{X^n}{(q; q)_n}$
for $0 < q < 1$ and $u, v \in \mathbb{C}$. -/
theorem deformedQExpSeries_mul_rescale_neg_one_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u v : ℂ) :
    deformedQExpSeries (q : ℂ) u * PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries (q : ℂ) v) =
      PowerSeries.mk fun n ↦
        deformedCoeffPoly u v (q : ℂ) n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n :=
  deformedQExpSeries_mul_rescale_neg_one
    (qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)) u v

private lemma summable_norm_deformedCoeffPoly_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q u v z : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖deformedCoeffPoly u v q n * z ^ n / TauCeti.qPochhammer q q n‖ := by
  have hnz : ‖(-1 : 𝕜) * z‖ < 1 := by simpa using hz
  have hs := summable_norm_deformedHomogPoly_div_qPochhammer (x := 1) (y := -1) hq
    (summable_norm_deformedQExpTerm_of_norm_le_one hq hu (by simpa using hz))
    (summable_norm_deformedQExpTerm_of_norm_le_one hq hv hnz)
  exact hs.congr fun n ↦ by rw [← deformedCoeffPoly_def]

/-- Analytic generating-function identity (`HasSum` form) for $e_q(z, u) e_q(-z, v)$ over a
complete normed field when $\lVert q \rVert < 1$, $\lVert u \rVert \le 1$,
$\lVert v \rVert \le 1$, and $\lVert z \rVert < 1$. -/
theorem hasSum_deformedQExp_mul_neg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v z : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ < 1) :
    HasSum
      (fun n : ℕ ↦ deformedCoeffPoly u v q n * z ^ n / TauCeti.qPochhammer q q n)
      (deformedQExp q u z * deformedQExp q v (-z)) := by
  have hnz : ‖(-1 : 𝕜) * z‖ < 1 := by simpa using hz
  have hs := hasSum_deformedQExp_mul (x := 1) (y := -1) hq
    (summable_norm_deformedQExpTerm_of_norm_le_one hq hu (by simpa using hz))
    (summable_norm_deformedQExpTerm_of_norm_le_one hq hv hnz)
  rw [one_mul, neg_one_mul] at hs
  exact hs.congr_fun fun n ↦ by rw [← deformedCoeffPoly_def]

/-- Analytic generating-function identity
$e_q(z, u) e_q(-z, v) = \sum_{n=0}^{\infty} P_n(u, v; q) \frac{z^n}{(q; q)_n}$
over a complete normed field when $\lVert q \rVert < 1$, $\lVert u \rVert \le 1$,
$\lVert v \rVert \le 1$, and $\lVert z \rVert < 1$. -/
theorem deformedQExp_mul_neg_eq_tsum_deformedCoeffPoly {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q u v z : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hz : ‖z‖ < 1) :
    deformedQExp q u z * deformedQExp q v (-z) =
      ∑' n : ℕ, deformedCoeffPoly u v q n * z ^ n / TauCeti.qPochhammer q q n :=
  (hasSum_deformedQExp_mul_neg hq hu hv hz).tsum_eq.symm

end CoeffGeneratingFunction

/-! ### Equivalence of multiplicative inversion and coefficient vanishing -/

section InversionCoeffEquivalence

/-- Over any field `K` with $(q; q)_m \ne 0$ for all $m \in \mathbb{N}$, the formal multiplicative
inversion identity $e_q(X, u) e_q(-X, v) = 1$ holds if and only if $P_n(u, v; q) = 0$ for every
$n \ge 1$. -/
theorem deformedQExpSeries_mul_rescale_neg_one_eq_one_iff_forall {K : Type*} [Field K] {q : K}
    (hq : ∀ m, TauCeti.qPochhammer q q m ≠ 0) (u v : K) :
    deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q v) = 1 ↔
      ∀ n ≥ 1, deformedCoeffPoly u v q n = 0 := by
  rw [deformedQExpSeries_mul_rescale_neg_one hq u v, PowerSeries.ext_iff]
  constructor
  · intro h n hn
    have hcoeff := h n
    have hn0 : n ≠ 0 := by omega
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, hn0, ↓reduceIte,
      div_eq_zero_iff] at hcoeff
    exact hcoeff.resolve_right (hq n)
  · intro h n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, h n (Nat.pos_of_ne_zero hn), zero_div]

/-- For $0 < q < 1$ and $u, v \in \mathbb{C}$, the formal multiplicative inversion identity
$e_q(X, u) e_q(-X, v) = 1$ holds if and only if $P_n(u, v; q) = 0$ for every $n \ge 1$. -/
theorem deformedQExpSeries_mul_neg_eq_one_iff_deformedCoeffPoly_eq_zero {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (u v : ℂ) :
    deformedQExpSeries (q : ℂ) u *
        PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries (q : ℂ) v) = 1 ↔
      ∀ n ≥ 1, deformedCoeffPoly u v (q : ℂ) n = 0 :=
  deformedQExpSeries_mul_rescale_neg_one_eq_one_iff_forall
    (qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)) u v

end InversionCoeffEquivalence

/-! ### Symmetric parity and even series expansion along $u = v$ -/

section SymmetricEvenExpansion

private lemma neg_one_pow_odd_sub_field {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ 2 * n + 1) :
    (-1 : K) ^ (2 * n + 1 - k) = -((-1 : K) ^ k) := by
  have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : K) ^ (2 * n + 1 - k)
      = (-1 : K) ^ (2 * n + 1 - k) * ((-1 : K) ^ k * (-1 : K) ^ k) := by rw [hsq, mul_one]
    _ = ((-1 : K) ^ (2 * n + 1 - k) * (-1 : K) ^ k) * (-1 : K) ^ k := by ring
    _ = (-1 : K) ^ (2 * n + 1) * (-1 : K) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    _ = -((-1 : K) ^ k) := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

/-- Every odd-degree formal coefficient of the symmetric product $e_q(X, u) e_q(-X, u)$ vanishes
over any field `K`. -/
@[simp, grind =]
theorem coeff_odd_deformedQExpSeries_mul_neg_self {K : Type*} [Field K] (q u : K) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1)
        (deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q u)) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hpair :
      (∑ k ∈ Finset.range (2 * n + 2),
          PowerSeries.coeff k (deformedQExpSeries q u) *
            PowerSeries.coeff (2 * n + 1 - k)
              (PowerSeries.rescale (-1) (deformedQExpSeries q u))) =
        ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (deformedQExpSeries q u) *
              PowerSeries.coeff (2 * n + 1 - k)
                (PowerSeries.rescale (-1) (deformedQExpSeries q u)) +
            PowerSeries.coeff (2 * n + 1 - k) (deformedQExpSeries q u) *
              PowerSeries.coeff (2 * n + 1 - (2 * n + 1 - k))
                (PowerSeries.rescale (-1) (deformedQExpSeries q u))) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show n + 1 + (n + 1 - 1 - k) = 2 * n + 1 - k by omega]
  rw [hpair]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k ≤ 2 * n + 1 := by
    have := Finset.mem_range.mp hk
    omega
  have hsub : 2 * n + 1 - (2 * n + 1 - k) = k := by omega
  rw [hsub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, neg_one_pow_odd_sub_field hk']
  ring

/-- Formal evenness of the symmetric product $e_q(X, u) e_q(-X, u)$ under $X \mapsto -X$ over any
field `K`. -/
@[simp, grind =]
theorem rescale_neg_one_deformedQExpSeries_mul_neg_self {K : Type*} [Field K] (q u : K) :
    PowerSeries.rescale (-1)
        (deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q u)) =
      deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q u) := by
  rw [map_mul, PowerSeries.rescale_rescale, neg_one_mul, neg_neg, PowerSeries.rescale_one,
    RingHom.id_apply, mul_comm]

/-- Even-index analytic expansion
$e_q(z, u) e_q(-z, u) = 1 + \sum_{n=0}^{\infty} P_{2(n+1)}(u, u; q)
\frac{z^{2(n+1)}}{(q; q)_{2(n+1)}}$ over a complete normed field when $\lVert q \rVert < 1$,
$\lVert u \rVert \le 1$, and $\lVert z \rVert < 1$. -/
theorem deformedQExp_mul_neg_self_eq_one_add_tsum_even_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q u z : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ < 1) :
    deformedQExp q u z * deformedQExp q u (-z) =
      1 + ∑' n : ℕ,
        deformedCoeffPoly u u q (2 * (n + 1)) * z ^ (2 * (n + 1)) /
          TauCeti.qPochhammer q q (2 * (n + 1)) := by
  set f : ℕ → 𝕜 := fun n ↦ deformedCoeffPoly u u q n * z ^ n / TauCeti.qPochhammer q q n
  have hs : Summable f := (summable_norm_deformedCoeffPoly_div_qPochhammer hq hu hu hz).of_norm
  have hs_even : Summable fun k : ℕ ↦ f (2 * k) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hs_odd : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hodd_zero : (∑' k : ℕ, f (2 * k + 1)) = 0 := by
    have h0 : ∀ k : ℕ, f (2 * k + 1) = 0 := fun k ↦ by
      simp [f, deformedCoeffPoly_odd_diag]
    simp [h0]
  have hf0 : f 0 = 1 := by simp [f]
  rw [deformedQExp_mul_neg_eq_tsum_deformedCoeffPoly hq hu hu hz,
    show (∑' n : ℕ, deformedCoeffPoly u u q n * z ^ n / TauCeti.qPochhammer q q n) = ∑' n : ℕ, f n
      from rfl,
    ← tsum_even_add_odd hs_even hs_odd, hodd_zero, add_zero, hs_even.tsum_eq_zero_add,
    Nat.mul_zero, hf0]

/-- Complex analytic even-series expansion
$e_q(z, u) e_q(-z, u) = 1 + \sum_{n=0}^{\infty} P_{2(n+1)}(u, u; q)
\frac{z^{2(n+1)}}{(q; q)_{2(n+1)}}$ for $0 < q < 1$, $\lVert u \rVert \le 1$, and
$\lVert z \rVert < 1$. -/
theorem deformedQExp_mul_neg_self_eq_one_add_tsum_even {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {u z : ℂ} (hu : ‖u‖ ≤ 1) (hz : ‖z‖ < 1) :
    deformedQExp (q : ℂ) u z * deformedQExp (q : ℂ) u (-z) =
      1 + ∑' n : ℕ,
        deformedCoeffPoly u u (q : ℂ) (2 * (n + 1)) * z ^ (2 * (n + 1)) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (2 * (n + 1)) :=
  deformedQExp_mul_neg_self_eq_one_add_tsum_even_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) hu hz

end SymmetricEvenExpansion

/-! ### Multiplicative inversion rigidity theorems -/

section Rigidity

/-- Algebraic rigidity of formal multiplicative inversion over any characteristic-zero field `K`
with $q \ne 1$, $q \ne -1$, and $(q; q)_m \ne 0$ for all $m \in \mathbb{N}$:
$e_q(X, u) e_q(-X, v) = 1$ holds if and only if $(u, v) = (1, q)$ or $(u, v) = (q, 1)$. -/
theorem deformedQExpSeries_mul_neg_eq_one_iff_of_ne {K : Type*} [Field K] [CharZero K]
    {q : K} (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1)
    (hq : ∀ m, TauCeti.qPochhammer q q m ≠ 0) (u v : K) :
    deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q v) = 1 ↔
      (u, v) = (1, q) ∨ (u, v) = (q, 1) := by
  rw [deformedQExpSeries_mul_rescale_neg_one_eq_one_iff_forall hq u v]
  constructor
  · intro hall
    have h2 : deformedCoeffPoly u v q 2 = 0 := hall 2 (by omega)
    have h3 : deformedCoeffPoly u v q 3 = 0 := hall 3 (by omega)
    have h4 : deformedCoeffPoly u v q 4 = 0 := hall 4 (by omega)
    have huv : u ≠ v := by
      rintro rfl
      exact not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero_of_ne hq1 hq_neg1 ⟨u, h2, h4⟩
    exact eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero h2 h3 huv
  · rintro (h | h) <;> obtain ⟨hu, hv⟩ := Prod.mk.inj h <;> rw [hu, hv]
    · exact fun n hn ↦ deformedCoeffPoly_one_self_of_pos q hn
    · exact fun n hn ↦ deformedCoeffPoly_self_one_of_pos q hn

/-- Rigidity of formal multiplicative inversion over any characteristic-zero normed field `𝕜`
with $\lVert q \rVert < 1$: $e_q(X, u) e_q(-X, v) = 1$ holds if and only if $(u, v) = (1, q)$ or
$(u, v) = (q, 1)$. -/
theorem deformedQExpSeries_mul_neg_eq_one_iff_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (u v : 𝕜) :
    deformedQExpSeries q u * PowerSeries.rescale (-1) (deformedQExpSeries q v) = 1 ↔
      (u, v) = (1, q) ∨ (u, v) = (q, 1) := by
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  have hq_neg1 : q ≠ -1 := by rintro rfl; simp at hq
  exact deformedQExpSeries_mul_neg_eq_one_iff_of_ne hq1 hq_neg1
    (qPochhammer_self_ne_zero_of_norm_lt_one hq) u v

/-- Disjunctive complex formal rigidity characterization for $0 < q < 1$:
$e_q(X, u) e_q(-X, v) = 1$ holds if and only if $(u, v) = (1, q)$ or $(u, v) = (q, 1)$. -/
theorem deformedQExpSeries_mul_neg_eq_one_iff_or {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u v : ℂ) :
    deformedQExpSeries (q : ℂ) u *
        PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries (q : ℂ) v) = 1 ↔
      (u, v) = (1, (q : ℂ)) ∨ (u, v) = ((q : ℂ), 1) :=
  deformedQExpSeries_mul_neg_eq_one_iff_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) u v

/-- Complex formal rigidity characterization for $0 < q < 1$:
$e_q(X, u) e_q(-X, v) = 1$ holds if and only if $(u, v) \in \{(1, q), (q, 1)\}$. -/
theorem deformedQExpSeries_mul_neg_eq_one_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u v : ℂ) :
    deformedQExpSeries (q : ℂ) u *
        PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries (q : ℂ) v) = 1 ↔
      (u, v) ∈ ({(1, (q : ℂ)), ((q : ℂ), 1)} : Set (ℂ × ℂ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact deformedQExpSeries_mul_neg_eq_one_iff_or hq0 hq1 u v

private lemma eq_zero_of_tsum_pow_eq_const {c : ℕ → ℂ}
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * (1 / 2 : ℝ) ^ n)
    (hsum : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (∑' n : ℕ, c n * (r : ℂ) ^ n) = c 0) :
    ∀ m ≥ 1, c m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_contra hcm
    have hcm_pos : 0 < ‖c m‖ := norm_pos_iff.mpr hcm
    have hs_shift : Summable fun n : ℕ ↦ ‖c (n + (m + 1))‖ * (1 / 2 : ℝ) ^ (n + (m + 1)) :=
      (summable_nat_add_iff (m + 1)).mpr hs
    have hs_tail : Summable fun n : ℕ ↦ ‖c (n + (m + 1))‖ * (1 / 2 : ℝ) ^ n := by
      refine (hs_shift.mul_left ((2 : ℝ) ^ (m + 1))).congr fun n ↦ ?_
      rw [pow_add (1 / 2 : ℝ) n (m + 1)]
      calc (2 : ℝ) ^ (m + 1) * (‖c (n + (m + 1))‖ * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (m + 1)))
          = ‖c (n + (m + 1))‖ * (1 / 2 : ℝ) ^ n * ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m + 1) := by
              rw [mul_pow]; ring
        _ = ‖c (n + (m + 1))‖ * (1 / 2 : ℝ) ^ n := by norm_num
    set M : ℝ := ∑' n : ℕ, ‖c (n + (m + 1))‖ * (1 / 2 : ℝ) ^ n
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
    set r : ℝ := min (1 / 2) (‖c m‖ / (2 * (M + 1)))
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hr_bound : r ≤ ‖c m‖ / (2 * (M + 1)) := min_le_right _ _
    set z : ℂ := (r : ℂ)
    have hnorm_z : ‖z‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hsz : Summable fun n : ℕ ↦ c n * z ^ n := by
      refine Summable.of_norm_bounded hs fun n ↦ ?_
      rw [norm_mul, norm_pow, hnorm_z]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_half n) (norm_nonneg _)
    have hsplit := hsz.sum_add_tsum_nat_add (m + 1)
    rw [hsum r hr0 hr_half, Finset.sum_range_succ] at hsplit
    have hinit : (∑ j ∈ Finset.range m, c j * z ^ j) = c 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [ih j (Finset.mem_range.mp hj) (Nat.pos_of_ne_zero hj0), zero_mul]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr hm))
    rw [hinit] at hsplit
    have htail_eq :
        (∑' n : ℕ, c (n + (m + 1)) * z ^ (n + (m + 1))) =
          z ^ (m + 1) * ∑' n : ℕ, c (n + (m + 1)) * z ^ n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_add]
      ring
    have hcm_z : c m * z ^ m = -(z ^ (m + 1) * ∑' n : ℕ, c (n + (m + 1)) * z ^ n) := by
      rw [← htail_eq]
      linear_combination hsplit
    have hnorm_eq :
        ‖c m‖ * r ^ m = r ^ m * (r * ‖∑' n : ℕ, c (n + (m + 1)) * z ^ n‖) := by
      have hn := congrArg norm hcm_z
      rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_pow, hnorm_z, pow_succ] at hn
      linarith
    have hcm_norm_eq : ‖c m‖ = r * ‖∑' n : ℕ, c (n + (m + 1)) * z ^ n‖ :=
      mul_right_cancel₀ (pow_ne_zero m hr0.ne') (by linarith)
    have hsz_tail_norm : Summable fun n : ℕ ↦ ‖c (n + (m + 1)) * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs_tail
      rw [norm_mul, norm_pow, hnorm_z]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_half n) (norm_nonneg _)
    have htail_le : ‖∑' n : ℕ, c (n + (m + 1)) * z ^ n‖ ≤ M := by
      refine (norm_tsum_le_tsum_norm hsz_tail_norm).trans ?_
      refine hsz_tail_norm.tsum_le_tsum (fun n ↦ ?_) hs_tail
      rw [norm_mul, norm_pow, hnorm_z]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_half n) (norm_nonneg _)
    have hle1 : ‖c m‖ ≤ r * M := by
      rw [hcm_norm_eq]
      exact mul_le_mul_of_nonneg_left htail_le hr0.le
    have hle2 : r * M ≤ r * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hr0.le
    have hle3 : r * (M + 1) ≤ ‖c m‖ / 2 := by
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      calc r * (M + 1)
          ≤ (‖c m‖ / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_right hr_bound hM1.le
        _ = ‖c m‖ / 2 := by field_simp [hM1.ne']
    linarith

/-- Analytic functional rigidity on the open unit disk for $0 < q < 1$ and $u, v \in \mathbb{C}$:
both deformed $q$-exponential series $e_q(z, u)$ and $e_q(-z, v)$ converge and satisfy
$e_q(z, u) e_q(-z, v) = 1$ throughout $\lVert z \rVert < 1$ if and only if
$(u, v) \in \{(1, q), (q, 1)\}$. -/
theorem deformedQExp_mul_neg_eq_one_on_ball_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u v : ℂ) :
    (∀ z : ℂ, ‖z‖ < 1 →
        Summable (deformedQExpTerm (q : ℂ) u z) ∧
          Summable (deformedQExpTerm (q : ℂ) v (-z)) ∧
          deformedQExp (q : ℂ) u z * deformedQExp (q : ℂ) v (-z) = 1) ↔
      (u, v) ∈ ({(1, (q : ℂ)), ((q : ℂ), 1)} : Set (ℂ × ℂ)) := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  constructor
  · intro hball
    have hhalf_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    obtain ⟨hsu, hsv, _⟩ := hball (1 / 2) hhalf_lt
    have hu : ‖u‖ ≤ 1 := by
      by_contra hu_gt
      exact not_summable_deformedQExpTerm_of_one_lt_norm hq (lt_of_not_ge hu_gt)
        (by norm_num : (1 / 2 : ℂ) ≠ 0) hsu
    have hv : ‖v‖ ≤ 1 := by
      by_contra hv_gt
      exact not_summable_deformedQExpTerm_of_one_lt_norm hq (lt_of_not_ge hv_gt)
        (by norm_num : -(1 / 2 : ℂ) ≠ 0) hsv
    set c : ℕ → ℂ := fun n ↦
      deformedCoeffPoly u v (q : ℂ) n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n
    have hs_c : Summable fun n : ℕ ↦ ‖c n‖ * (1 / 2 : ℝ) ^ n := by
      refine (summable_norm_deformedCoeffPoly_div_qPochhammer hq hu hv hhalf_lt).congr fun n ↦ ?_
      dsimp only [c]
      rw [mul_div_right_comm, norm_mul, norm_pow]
      norm_num
    have hc0 : c 0 = 1 := by simp [c]
    have hsum_c : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (∑' n : ℕ, c n * (r : ℂ) ^ n) = c 0 := by
      intro r hr0 hr_half
      have hr_lt : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        linarith
      have hprod := (hball (r : ℂ) hr_lt).2.2
      rw [deformedQExp_mul_neg_eq_tsum_deformedCoeffPoly hq hu hv hr_lt] at hprod
      rw [hc0, ← hprod]
      refine tsum_congr fun n ↦ ?_
      dsimp only [c]
      ring
    have hc_zero := eq_zero_of_tsum_pow_eq_const hs_c hsum_c
    have hpoly_zero : ∀ n ≥ 1, deformedCoeffPoly u v (q : ℂ) n = 0 := by
      intro n hn
      have hcn : c n = 0 := hc_zero n hn
      dsimp only [c] at hcn
      exact (div_eq_zero_iff.mp hcn).resolve_right (qPochhammer_self_ne_zero_of_norm_lt_one hq n)
    exact (deformedQExpSeries_mul_neg_eq_one_iff hq0 hq1 u v).mp
      ((deformedQExpSeries_mul_neg_eq_one_iff_deformedCoeffPoly_eq_zero hq0 hq1 u v).mpr hpoly_zero)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) z hz <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · refine ⟨summable_deformedQExpTerm_of_norm_le_one hq (by simp) hz,
        summable_deformedQExpTerm_of_norm_lt_one hq hq (-z),
        deformedQExp_one_mul_self_neg_complex hq0 hq1 hz⟩
    · have hnz : ‖-z‖ < 1 := by rwa [norm_neg]
      refine ⟨summable_deformedQExpTerm_of_norm_lt_one hq hq z,
        summable_deformedQExpTerm_of_norm_le_one hq (by simp) hnz,
        deformedQExp_self_mul_one_neg_complex hq0 hq1 hz⟩

end Rigidity

/-! ### Non-vacuity and parameter-separation benchmarks at $q = 1 / 2$ -/

section OneHalfBenchmarks

/-- Concrete positive witness at $q = 1 / 2 \in (0, 1)$ confirming that both classical Jackson
pairs $(1, 1 / 2)$ and $(1 / 2, 1)$ satisfy the formal power series inversion identity and the
analytic unit-disk inversion identity. -/
theorem deformedQExp_inversion_one_half_jackson_witness :
    deformedQExpSeries ((1 / 2 : ℝ) : ℂ) 1 *
        PowerSeries.rescale (-1 : ℂ)
          (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)) = 1 ∧
      deformedQExpSeries ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) *
          PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) 1) = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ) 1 z) ∧
          Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (-z)) ∧
          deformedQExp ((1 / 2 : ℝ) : ℂ) 1 z *
            deformedQExp ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (-z) = 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) z) ∧
          Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ) 1 (-z)) ∧
          deformedQExp ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) z *
            deformedQExp ((1 / 2 : ℝ) : ℂ) 1 (-z) = 1) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (deformedQExpSeries_mul_neg_eq_one_iff_or hq0 hq1 1 ((1 / 2 : ℝ) : ℂ)).mpr (Or.inl rfl)
  · exact (deformedQExpSeries_mul_neg_eq_one_iff_or hq0 hq1 ((1 / 2 : ℝ) : ℂ) 1).mpr (Or.inr rfl)
  · exact (deformedQExp_mul_neg_eq_one_on_ball_iff hq0 hq1 1 ((1 / 2 : ℝ) : ℂ)).mpr (by simp)
  · exact (deformedQExp_mul_neg_eq_one_on_ball_iff hq0 hq1 ((1 / 2 : ℝ) : ℂ) 1).mpr (by simp)

private lemma deformedQExpSeries_diag_one_half_ne_one (u : ℂ) :
    deformedQExpSeries ((1 / 2 : ℝ) : ℂ) u *
        PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) u) ≠ 1 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  intro h
  rcases (deformedQExpSeries_mul_neg_eq_one_iff_or hq0 hq1 u u).mp h with heq | heq <;>
    obtain ⟨hu1, hu2⟩ := Prod.mk.inj heq
  · rw [hu1] at hu2
    norm_num at hu2
  · rw [hu1] at hu2
    norm_num at hu2

/-- At $q = 1 / 2$, Exton's deformation parameter $u = v = \sqrt{1 / 2}$ fails formal
multiplicative inversion. -/
theorem deformedQExpSeries_exton_one_half_ne_one :
    deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (Real.sqrt (1 / 2) : ℂ) *
        PowerSeries.rescale (-1 : ℂ)
          (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (Real.sqrt (1 / 2) : ℂ)) ≠ 1 :=
  deformedQExpSeries_diag_one_half_ne_one _

/-- At $q = 1 / 2$, the Rogers--Ramanujan deformation parameter $u = v = q^2 = 1 / 4$ fails formal
multiplicative inversion. -/
theorem deformedQExpSeries_rogersRamanujan_one_half_ne_one :
    deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (1 / 4 : ℂ) *
        PowerSeries.rescale (-1 : ℂ)
          (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (1 / 4 : ℂ)) ≠ 1 :=
  deformedQExpSeries_diag_one_half_ne_one _

/-- At $q = 1 / 2$, the symmetric affine-line midpoint $u = v = (1 + q) / 2 = 3 / 4$ satisfies
$P_2(3 / 4, 3 / 4; 1 / 2) = 0$ and $P_3(3 / 4, 3 / 4; 1 / 2) = 0$ yet fails formal multiplicative
inversion. -/
theorem deformedQExpSeries_midpoint_one_half_ne_one :
    deformedCoeffPoly (3 / 4 : ℂ) (3 / 4 : ℂ) ((1 / 2 : ℝ) : ℂ) 2 = 0 ∧
      deformedCoeffPoly (3 / 4 : ℂ) (3 / 4 : ℂ) ((1 / 2 : ℝ) : ℂ) 3 = 0 ∧
      deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (3 / 4 : ℂ) *
          PowerSeries.rescale (-1 : ℂ)
            (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (3 / 4 : ℂ)) ≠ 1 := by
  refine ⟨?_, deformedCoeffPoly_odd_diag (3 / 4 : ℂ) ((1 / 2 : ℝ) : ℂ) 1,
    deformedQExpSeries_diag_one_half_ne_one _⟩
  rw [deformedCoeffPoly_two]
  norm_num

/-- At $q = 1 / 2$, Euler's first $q$-exponential self-pair $(u, v) = (1, 1)$ fails formal
multiplicative inversion. -/
theorem deformedQExpSeries_one_one_half_ne_one :
    deformedQExpSeries ((1 / 2 : ℝ) : ℂ) 1 *
        PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) 1) ≠ 1 :=
  deformedQExpSeries_diag_one_half_ne_one _

/-- Combined separation benchmark at $q = 1 / 2$: formal multiplicative inversion fails at Exton's
pair $(\sqrt{1 / 2}, \sqrt{1 / 2})$, the Rogers--Ramanujan pair $(1 / 4, 1 / 4)$, the midpoint
$(3 / 4, 3 / 4)$, and $(1, 1)$. -/
theorem deformedQExpSeries_one_half_separation_witness :
    deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (Real.sqrt (1 / 2) : ℂ) *
        PowerSeries.rescale (-1 : ℂ)
          (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (Real.sqrt (1 / 2) : ℂ)) ≠ 1 ∧
      deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (1 / 4 : ℂ) *
          PowerSeries.rescale (-1 : ℂ)
            (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (1 / 4 : ℂ)) ≠ 1 ∧
      deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (3 / 4 : ℂ) *
          PowerSeries.rescale (-1 : ℂ)
            (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) (3 / 4 : ℂ)) ≠ 1 ∧
      deformedQExpSeries ((1 / 2 : ℝ) : ℂ) 1 *
          PowerSeries.rescale (-1 : ℂ) (deformedQExpSeries ((1 / 2 : ℝ) : ℂ) 1) ≠ 1 :=
  ⟨deformedQExpSeries_exton_one_half_ne_one,
    deformedQExpSeries_rogersRamanujan_one_half_ne_one,
    deformedQExpSeries_midpoint_one_half_ne_one.2.2,
    deformedQExpSeries_one_one_half_ne_one⟩

end OneHalfBenchmarks

end Papers.arxiv_2609_14095
