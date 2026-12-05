module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2606_22001.ExponentialSurvivorship
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Truncated Geometric Distributions, Natural Extensions, and Differential Identities

This module formalizes the first part of Section 4.3 ("The geometric reproductive regime") of
Buescu, Elaydi, and Oliveira (`arXiv:2606.22001v1`): the discrete truncated geometric reproductive
distribution $q_k^{(n)} = q^k / Z(n)$ and its closed-form mean and entropies (Lemmas 4.6 and 4.7),
exact bridges to the Leslie interval entropy functional of Section 2 and the finite geometric
formula of Section 3, the continuous natural extensions $Z(x)$, $m(x)$, $T(x)$, $H(x)$, $F(x)$,
$\Phi(x)$, and $G(x) = \Phi(x) - F(x)$ on $(0, \infty)$, the differential identity
$F'(x) = (T'(x)/T(x))(\Phi(x) - F(x))$ (Lemma 4.8), and the derivative sign laws $T'(x) > 0$ and
$\Phi'(x) < 0$ (Lemma 4.9).

## Main declarations

* `Papers.arxiv_2606_22001.geomPartFun`, `Papers.arxiv_2606_22001.truncGeomDist`,
  `Papers.arxiv_2606_22001.truncGeomMean`, `Papers.arxiv_2606_22001.truncGeomGenTime`,
  `Papers.arxiv_2606_22001.truncGeomShannon`, `Papers.arxiv_2606_22001.truncGeomEntropy`:
  discrete truncated geometric distribution and its mean, generation time, and entropies.
* `Papers.arxiv_2606_22001.sum_range_mul_geom`, `Papers.arxiv_2606_22001.truncGeomMean_eq`,
  `Papers.arxiv_2606_22001.truncGeomShannon_eq`, `Papers.arxiv_2606_22001.truncGeomEntropy_eq`,
  `Papers.arxiv_2606_22001.truncGeomEntropy_eq_finiteGeomEntropyFormula`: closed-form mean and
  entropies and bridge to `finiteGeomEntropyFormula`.
* `Papers.arxiv_2606_22001.geomZExt`, `Papers.arxiv_2606_22001.geomMeanExt`,
  `Papers.arxiv_2606_22001.geomGenTimeExt`, `Papers.arxiv_2606_22001.geomEntropyExt`,
  `Papers.arxiv_2606_22001.geomAuxF`, `Papers.arxiv_2606_22001.geomAuxPhi`,
  `Papers.arxiv_2606_22001.geomAuxG`,
  `Papers.arxiv_2606_22001.intervalEvolEntropy_eq_geomEntropyExt_of_geom`: continuous natural
  extensions and exact agreement with discrete `intervalEvolEntropy`.
* `Papers.arxiv_2606_22001.hasDerivAt_geomAuxF`, `Papers.arxiv_2606_22001.deriv_geomAuxF`,
  `Papers.arxiv_2606_22001.deriv_geomGenTimeExt_pos`,
  `Papers.arxiv_2606_22001.deriv_geomAuxPhi_neg`,
  `Papers.arxiv_2606_22001.deriv_geomEntropyExt`: differential identities and derivative signs.

## Source correspondence

* Section 4.3 (`\label{eq:typeII_survivorshipA}`, Lemma 4.6 `\label{eq:typeII_mean}`, Lemma 4.7
  `\label{lemma_truncated}`): `geomPartFun` through
  `truncGeomEntropy_eq_finiteGeomEntropyFormula`.
* Section 4.3 (`\label{eq:typeII_Zxi}`,
  Lemma 4.8 `\label{lem_derivative_F}`, Lemma 4.9 `\label{lem_positivity}`): `geomZExt` through
  `deriv_geomEntropyExt_eq_deriv_geomAuxF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22001

open Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Discrete truncated geometric distribution -/

/-- Partition function $Z(n) = \sum_{k=0}^{n-1} q^k$ of the truncated geometric distribution. -/
def geomPartFun (q : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, q ^ k

theorem geomPartFun_def (q : ℝ) (n : ℕ) : geomPartFun q n = ∑ k ∈ Finset.range n, q ^ k := by rfl

@[simp, grind =] theorem geomPartFun_zero (q : ℝ) : geomPartFun q 0 = 0 := by simp [geomPartFun]

@[simp, grind =] theorem geomPartFun_one (q : ℝ) : geomPartFun q 1 = 1 := by simp [geomPartFun]

/-- Closed-form geometric series $Z(n) = \frac{1 - q^n}{1 - q}$ for $q \ne 1$. -/
theorem geomPartFun_eq {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    geomPartFun q n = (1 - q ^ n) / (1 - q) := by
  rw [geomPartFun, geom_sum_eq hq]
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  field_simp [h1, h2]; ring

/-- The partition function $Z(n)$ is strictly positive for $q > 0$ and $n \ge 1$. -/
theorem geomPartFun_pos {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hn : 1 ≤ n) : 0 < geomPartFun q n :=
  Finset.sum_pos (fun k _ ↦ pow_pos hq0 k) ⟨0, Finset.mem_range.mpr hn⟩

/-- Truncated geometric reproductive distribution $q_k^{(n)} = q^k / Z(n)$ for $0 \le k < n$,
extended by $0$ for $k \ge n$. -/
def truncGeomDist (q : ℝ) (n k : ℕ) : ℝ := if k < n then q ^ k / geomPartFun q n else 0

theorem truncGeomDist_def (q : ℝ) (n k : ℕ) :
    truncGeomDist q n k = if k < n then q ^ k / geomPartFun q n else 0 := by rfl

@[simp, grind =] theorem truncGeomDist_of_lt {q : ℝ} {n k : ℕ} (hk : k < n) :
    truncGeomDist q n k = q ^ k / geomPartFun q n := by simp [truncGeomDist, hk]

@[simp, grind =] theorem truncGeomDist_of_le {q : ℝ} {n k : ℕ} (hk : n ≤ k) :
    truncGeomDist q n k = 0 := by simp [truncGeomDist, not_lt.mpr hk]

/-- Each truncated geometric probability mass is nonnegative when $q > 0$. -/
theorem truncGeomDist_nonneg {q : ℝ} (hq0 : 0 < q) (n k : ℕ) : 0 ≤ truncGeomDist q n k := by
  by_cases hk : k < n
  · rw [truncGeomDist_of_lt hk]
    exact div_nonneg (pow_nonneg hq0.le k) (geomPartFun_pos hq0 (by omega)).le
  · rw [truncGeomDist_of_le (not_lt.mp hk)]

/-- Each truncated geometric probability mass on $\{0, \dots, n - 1\}$ is strictly positive when
$q > 0$. -/
theorem truncGeomDist_pos {q : ℝ} {n k : ℕ} (hq0 : 0 < q) (hk : k < n) :
    0 < truncGeomDist q n k := by
  rw [truncGeomDist_of_lt hk]; exact div_pos (pow_pos hq0 k) (geomPartFun_pos hq0 (by omega))

/-- The truncated geometric reproductive distribution sums to $1$ over $\{0, \dots, n - 1\}$. -/
@[simp, grind =] theorem sum_truncGeomDist {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, truncGeomDist q n k = 1 := by
  have hcongr : ∑ k ∈ Finset.range n, truncGeomDist q n k =
      (∑ k ∈ Finset.range n, q ^ k) / geomPartFun q n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk ↦ truncGeomDist_of_lt (Finset.mem_range.mp hk)
  rw [hcongr, ← geomPartFun_def, div_self (geomPartFun_pos hq0 hn).ne']

/-- Mean reproductive displacement $m(n) = \sum_{k=0}^{n-1} k \, q_k^{(n)}$. -/
def truncGeomMean (q : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, (k : ℝ) * truncGeomDist q n k

theorem truncGeomMean_def (q : ℝ) (n : ℕ) :
    truncGeomMean q n = ∑ k ∈ Finset.range n, (k : ℝ) * truncGeomDist q n k := by rfl

@[simp, grind =] theorem truncGeomMean_one (q : ℝ) : truncGeomMean q 1 = 0 := by
  simp [truncGeomMean]

/-- Discrete generation time $T(n) = A + m(n)$ of the truncated geometric distribution. -/
def truncGeomGenTime (A q : ℝ) (n : ℕ) : ℝ := A + truncGeomMean q n

@[simp, grind =] theorem truncGeomGenTime_def (A q : ℝ) (n : ℕ) :
    truncGeomGenTime A q n = A + truncGeomMean q n := by rfl

/-- Finite weighted geometric sum
$\sum_{k=0}^{n-1} k q^k = \frac{q - n q^n + (n - 1) q^{n+1}}{(1 - q)^2}$ for $q \ne 1$. -/
theorem sum_range_mul_geom {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * q ^ k =
      (q - (n : ℝ) * q ^ n + ((n : ℝ) - 1) * q ^ (n + 1)) / (1 - q) ^ 2 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, div_add' _ _ _ (pow_ne_zero 2 h1q)]
    congr 1; ring

/-- Mean of the truncated geometric distribution: for $0 < q < 1$ and $n \ge 1$,
$m(n) = \frac{q}{1 - q} - \frac{n q^n}{1 - q^n}$. -/
theorem truncGeomMean_eq {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) :
    truncGeomMean q n = q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have h1qn : 1 - q ^ n ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
  have hsum : truncGeomMean q n = (∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) / geomPartFun q n := by
    rw [truncGeomMean, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [truncGeomDist_of_lt (Finset.mem_range.mp hk), mul_div_assoc]
  rw [hsum, sum_range_mul_geom hq1.ne n, geomPartFun_eq hq1.ne n]
  field_simp [h1q, h1qn]; ring

/-- Auxiliary decay rate parameter $\beta = -\log q$. -/
def geomBeta (q : ℝ) : ℝ := -Real.log q

theorem geomBeta_def (q : ℝ) : geomBeta q = -Real.log q := by rfl

/-- For $0 < q < 1$, $\beta = -\log q > 0$. -/
theorem geomBeta_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < geomBeta q :=
  neg_pos.mpr (Real.log_neg hq0 hq1)

@[grind =] theorem exp_neg_geomBeta_mul {q : ℝ} (hq0 : 0 < q) (x : ℝ) :
    Real.exp (-geomBeta q * x) = q ^ x := by rw [geomBeta, neg_neg, ← Real.rpow_def_of_pos hq0]

@[simp, grind =] theorem exp_neg_geomBeta {q : ℝ} (hq0 : 0 < q) : Real.exp (-geomBeta q) = q := by
  simpa using exp_neg_geomBeta_mul hq0 1

@[grind =] theorem exp_neg_geomBeta_natCast {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    Real.exp (-geomBeta q * (n : ℝ)) = q ^ n := by rw [exp_neg_geomBeta_mul hq0, Real.rpow_natCast]

/-- Shannon entropy $\Psi(n) = -\sum_{k=0}^{n-1} q_k^{(n)} \log q_k^{(n)}$ of the truncated
geometric reproductive distribution. -/
def truncGeomShannon (q : ℝ) (n : ℕ) : ℝ :=
  -∑ k ∈ Finset.range n, truncGeomDist q n k * Real.log (truncGeomDist q n k)

theorem truncGeomShannon_def (q : ℝ) (n : ℕ) :
    truncGeomShannon q n =
      -∑ k ∈ Finset.range n, truncGeomDist q n k * Real.log (truncGeomDist q n k) := by rfl

/-- Discrete evolutionary entropy $H(n) = \Psi(n) / T(n)$ of the truncated geometric
distribution. -/
def truncGeomEntropy (A q : ℝ) (n : ℕ) : ℝ := truncGeomShannon q n / truncGeomGenTime A q n

theorem truncGeomEntropy_def (A q : ℝ) (n : ℕ) :
    truncGeomEntropy A q n = truncGeomShannon q n / truncGeomGenTime A q n := by rfl

/-- Closed-form Shannon entropy of the truncated geometric distribution: for $q > 0$ and $n \ge 1$,
$\Psi(n) = \beta m(n) + \log Z(n)$. -/
theorem truncGeomShannon_eq {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hn : 1 ≤ n) :
    truncGeomShannon q n = geomBeta q * truncGeomMean q n + Real.log (geomPartFun q n) := by
  have hZ : 0 < geomPartFun q n := geomPartFun_pos hq0 hn
  have hcongr :
      ∑ k ∈ Finset.range n, truncGeomDist q n k * Real.log (truncGeomDist q n k) =
        ∑ k ∈ Finset.range n,
          (Real.log q * ((k : ℝ) * truncGeomDist q n k) -
            Real.log (geomPartFun q n) * truncGeomDist q n k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < n := Finset.mem_range.mp hk
    rw [truncGeomDist_of_lt hlt, Real.log_div (pow_pos hq0 k).ne' hZ.ne', Real.log_pow,
      ← truncGeomDist_of_lt hlt]; ring
  rw [truncGeomShannon, hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← truncGeomMean_def, sum_truncGeomDist hq0 hn, mul_one, geomBeta]; ring

/-- Closed-form discrete evolutionary entropy of the truncated geometric distribution:
$H(n) = \frac{\beta m(n) + \log Z(n)}{A + m(n)}$ for $q > 0$ and $n \ge 1$. -/
theorem truncGeomEntropy_eq (A : ℝ) {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hn : 1 ≤ n) :
    truncGeomEntropy A q n =
      (geomBeta q * truncGeomMean q n + Real.log (geomPartFun q n)) /
        (A + truncGeomMean q n) := by
  rw [truncGeomEntropy, truncGeomShannon_eq hq0 hn, truncGeomGenTime_def]

/-- For $0 < q < 1$ and $n \ge 1$, `truncGeomEntropy (A : ℝ) q n` agrees with
`finiteGeomEntropyFormula A n q`. -/
theorem truncGeomEntropy_eq_finiteGeomEntropyFormula (A : ℕ) {q : ℝ} {n : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) :
    truncGeomEntropy (A : ℝ) q n = finiteGeomEntropyFormula A n q := by
  rw [truncGeomEntropy_eq (A : ℝ) hq0 hn, truncGeomMean_eq hq0 hq1 hn,
    geomPartFun_eq hq1.ne n, finiteGeomEntropyFormula_def, geomBeta_def, add_sub_assoc]

/-! ### Continuous natural extension -/

/-- Continuous natural extension $Z(x) = \frac{1 - e^{-\beta x}}{1 - q}$. -/
def geomZExt (q x : ℝ) : ℝ := (1 - Real.exp (-geomBeta q * x)) / (1 - q)

theorem geomZExt_def (q x : ℝ) :
    geomZExt q x = (1 - Real.exp (-geomBeta q * x)) / (1 - q) := by rfl

/-- Continuous natural extension
$m(x) = \frac{q}{1 - q} - \frac{x e^{-\beta x}}{1 - e^{-\beta x}}$. -/
def geomMeanExt (q x : ℝ) : ℝ :=
  q / (1 - q) - x * Real.exp (-geomBeta q * x) / (1 - Real.exp (-geomBeta q * x))

theorem geomMeanExt_def (q x : ℝ) :
    geomMeanExt q x =
      q / (1 - q) - x * Real.exp (-geomBeta q * x) / (1 - Real.exp (-geomBeta q * x)) := by rfl

/-- Continuous generation time $T(x) = A + m(x)$. -/
def geomGenTimeExt (A q x : ℝ) : ℝ := A + geomMeanExt q x

@[simp, grind =] theorem geomGenTimeExt_def (A q x : ℝ) :
    geomGenTimeExt A q x = A + geomMeanExt q x := by rfl

/-- Continuous evolutionary entropy $H(x) = \frac{\beta m(x) + \log Z(x)}{T(x)}$. -/
def geomEntropyExt (A q x : ℝ) : ℝ :=
  (geomBeta q * geomMeanExt q x + Real.log (geomZExt q x)) / geomGenTimeExt A q x

theorem geomEntropyExt_def (A q x : ℝ) :
    geomEntropyExt A q x =
      (geomBeta q * geomMeanExt q x + Real.log (geomZExt q x)) / geomGenTimeExt A q x := by rfl

/-- First auxiliary function $F(x) = \frac{\log Z(x) - \beta A}{T(x)}$. -/
def geomAuxF (A q x : ℝ) : ℝ :=
  (Real.log (geomZExt q x) - geomBeta q * A) / geomGenTimeExt A q x

theorem geomAuxF_def (A q x : ℝ) :
    geomAuxF A q x = (Real.log (geomZExt q x) - geomBeta q * A) / geomGenTimeExt A q x := by rfl

/-- Second auxiliary function
$\Phi(x) = \frac{\beta(1 - e^{-\beta x})}{\beta x - 1 + e^{-\beta x}}$. -/
def geomAuxPhi (q x : ℝ) : ℝ :=
  geomBeta q * (1 - Real.exp (-geomBeta q * x)) /
    (geomBeta q * x - 1 + Real.exp (-geomBeta q * x))

theorem geomAuxPhi_def (q x : ℝ) :
    geomAuxPhi q x =
      geomBeta q * (1 - Real.exp (-geomBeta q * x)) /
        (geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) := by rfl

/-- Auxiliary difference function $G(x) = \Phi(x) - F(x)$ governing the sign of $H'(x)$. -/
def geomAuxG (A q x : ℝ) : ℝ := geomAuxPhi q x - geomAuxF A q x

@[simp, grind =] theorem geomAuxG_def (A q x : ℝ) :
    geomAuxG A q x = geomAuxPhi q x - geomAuxF A q x := by rfl

/-- Agreement of $Z(x)$ with $Z(n)$ at integer arguments $x = n$. -/
@[simp, grind =] theorem geomZExt_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    geomZExt q (n : ℝ) = geomPartFun q n := by
  rw [geomZExt, exp_neg_geomBeta_natCast hq0, geomPartFun_eq hq1.ne]

/-- Agreement of $m(x)$ with $m(n)$ at integers $n \ge 1$. -/
@[simp, grind =]
theorem geomMeanExt_natCast {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) :
    geomMeanExt q (n : ℝ) = truncGeomMean q n := by
  rw [geomMeanExt, exp_neg_geomBeta_natCast hq0, truncGeomMean_eq hq0 hq1 hn]

/-- Agreement of $T(x)$ with $T(n)$ at integers $n \ge 1$. -/
@[grind =]
theorem geomGenTimeExt_natCast (A : ℝ) {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) :
    geomGenTimeExt A q (n : ℝ) = truncGeomGenTime A q n := by
  rw [geomGenTimeExt, geomMeanExt_natCast hq0 hq1 hn, truncGeomGenTime]

/-- Agreement of $H(x)$ with $H(n)$ at integers $n \ge 1$. -/
@[simp, grind =]
theorem geomEntropyExt_natCast (A : ℝ) {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) :
    geomEntropyExt A q (n : ℝ) = truncGeomEntropy A q n := by
  rw [geomEntropyExt, geomMeanExt_natCast hq0 hq1 hn, geomZExt_natCast hq0 hq1,
    geomGenTimeExt_natCast A hq0 hq1 hn, truncGeomEntropy_eq A hq0 hn, truncGeomGenTime_def]

/-- For geometric Euler--Lotka survivorship weights $\ell_{A + k} = c q^k$ ($c > 0$, $0 < q < 1$)
on $[A, D]$ ($A \le D$), the discrete Leslie evolutionary entropy `intervalEvolEntropy ell A D`
equals the continuous natural extension `geomEntropyExt (A : ℝ) q (windowLen A D : ℝ)`. -/
theorem intervalEvolEntropy_eq_geomEntropyExt_of_geom {ell : ℕ → ℝ} {A D : ℕ} {c q : ℝ}
    (hAD : A ≤ D) (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hgeom : ∀ k < windowLen A D, ell (A + k) = c * q ^ k) :
    intervalEvolEntropy ell A D = geomEntropyExt (A : ℝ) q (windowLen A D : ℝ) := by
  have hn : 1 ≤ windowLen A D := windowLen_pos A D
  rw [intervalEvolEntropy_of_geom hAD hc hq0 hq1 hgeom,
    ← truncGeomEntropy_eq_finiteGeomEntropyFormula A hq0 hq1 hn,
    ← geomEntropyExt_natCast (A : ℝ) hq0 hq1 hn]

/-! ### Differential identities and sign of derivatives -/

/-- Positivity of $1 - e^{-\beta x}$ for $0 < q < 1$ and $x > 0$. -/
theorem one_sub_exp_neg_geomBeta_mul_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < 1 - Real.exp (-geomBeta q * x) := by
  have hbx : -geomBeta q * x < 0 := by nlinarith [geomBeta_pos hq0 hq1]
  linarith [Real.exp_lt_one_iff.mpr hbx]

/-- For $0 < q < 1$ and $x > 0$, $Z(x) > 0$. -/
theorem geomZExt_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) : 0 < geomZExt q x :=
  div_pos (one_sub_exp_neg_geomBeta_mul_pos hq0 hq1 hx) (sub_pos.mpr hq1)

/-- For $q < 1$ and any $x$, $Z(x) < \frac{1}{1 - q}$. -/
theorem geomZExt_lt_one_div_one_sub {q x : ℝ} (hq1 : q < 1) : geomZExt q x < 1 / (1 - q) := by
  rw [geomZExt]
  exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-geomBeta q * x)]) (sub_pos.mpr hq1)

/-- Positivity of $\beta x - 1 + e^{-\beta x}$ for $0 < q < 1$ and $x > 0$. -/
theorem geomBeta_mul_sub_one_add_exp_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < geomBeta q * x - 1 + Real.exp (-geomBeta q * x) := by
  have hbx : 0 < geomBeta q * x := mul_pos (geomBeta_pos hq0 hq1) hx
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hbx.ne')
  rw [← neg_mul] at h; linarith

/-- For $0 < q < 1$ and $x > 0$, $\Phi(x) > 0$. -/
theorem geomAuxPhi_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) : 0 < geomAuxPhi q x :=
  div_pos (mul_pos (geomBeta_pos hq0 hq1) (one_sub_exp_neg_geomBeta_mul_pos hq0 hq1 hx))
    (geomBeta_mul_sub_one_add_exp_pos hq0 hq1 hx)

private lemma hasDerivAt_exp_neg_geomBeta_mul (q x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-geomBeta q * t))
      (-geomBeta q * Real.exp (-geomBeta q * x)) x := by
  have h1 : HasDerivAt (fun t ↦ -geomBeta q * t) (-geomBeta q) x := by
    simpa using (hasDerivAt_id' x).const_mul (-geomBeta q)
  convert h1.exp using 1; ring

private lemma hasDerivAt_one_sub_exp_neg_geomBeta_mul (q x : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.exp (-geomBeta q * t))
      (geomBeta q * Real.exp (-geomBeta q * x)) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_exp_neg_geomBeta_mul q x) using 1; ring

/-- Derivative of $Z(x)$ with respect to $x$. -/
theorem hasDerivAt_geomZExt (q x : ℝ) :
    HasDerivAt (geomZExt q) (geomBeta q * Real.exp (-geomBeta q * x) / (1 - q)) x :=
  (hasDerivAt_one_sub_exp_neg_geomBeta_mul q x).div_const (1 - q)

/-- Logarithmic derivative $(\log Z(x))' = \frac{\beta e^{-\beta x}}{1 - e^{-\beta x}}$
for $0 < q < 1$ and $x > 0$. -/
theorem hasDerivAt_log_geomZExt {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (geomZExt q t))
      (geomBeta q * Real.exp (-geomBeta q * x) / (1 - Real.exp (-geomBeta q * x))) x := by
  convert (hasDerivAt_geomZExt q x).log (geomZExt_pos hq0 hq1 hx).ne' using 1
  rw [geomZExt, div_div_div_cancel_right₀ (sub_ne_zero.mpr hq1.ne')]

/-- Derivative $T'(x) = \frac{e^{-\beta x}(\beta x - 1 + e^{-\beta x})}{(1 - e^{-\beta x})^2}$
for $0 < q < 1$ and $x > 0$. -/
theorem hasDerivAt_geomGenTimeExt (A : ℝ) {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (geomGenTimeExt A q)
      (Real.exp (-geomBeta q * x) * (geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) /
        (1 - Real.exp (-geomBeta q * x)) ^ 2) x := by
  have hxE : HasDerivAt (fun t ↦ t * Real.exp (-geomBeta q * t))
      (Real.exp (-geomBeta q * x) - geomBeta q * x * Real.exp (-geomBeta q * x)) x := by
    convert (hasDerivAt_id' x).mul (hasDerivAt_exp_neg_geomBeta_mul q x) using 1; ring
  have h1E_ne := (one_sub_exp_neg_geomBeta_mul_pos hq0 hq1 hx).ne'
  have hquot := hxE.div (hasDerivAt_one_sub_exp_neg_geomBeta_mul q x) h1E_ne
  have hmean : HasDerivAt (geomMeanExt q)
      (Real.exp (-geomBeta q * x) * (geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) /
        (1 - Real.exp (-geomBeta q * x)) ^ 2) x := by
    unfold geomMeanExt; convert (hasDerivAt_const x (q / (1 - q))).sub hquot using 1; ring
  exact hmean.const_add A

/-- Value of `deriv (geomGenTimeExt A q) x` for $0 < q < 1$ and $x > 0$. -/
theorem deriv_geomGenTimeExt (A : ℝ) {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    deriv (geomGenTimeExt A q) x =
      Real.exp (-geomBeta q * x) * (geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) /
        (1 - Real.exp (-geomBeta q * x)) ^ 2 :=
  (hasDerivAt_geomGenTimeExt A hq0 hq1 hx).deriv

/-- Strict positivity of $T'(x)$ for $0 < q < 1$ and $x > 0$. -/
theorem deriv_geomGenTimeExt_pos (A : ℝ) {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < deriv (geomGenTimeExt A q) x := by
  rw [deriv_geomGenTimeExt A hq0 hq1 hx]
  exact div_pos (mul_pos (Real.exp_pos _) (geomBeta_mul_sub_one_add_exp_pos hq0 hq1 hx))
    (sq_pos_of_pos (one_sub_exp_neg_geomBeta_mul_pos hq0 hq1 hx))

/-- The continuous generation time $T(x)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_geomGenTimeExt (A : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (geomGenTimeExt A q) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_geomGenTimeExt A hq0 hq1 hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; exact deriv_geomGenTimeExt_pos A hq0 hq1 hx

@[simp, grind =] theorem geomZExt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : geomZExt q 1 = 1 := by
  simpa using geomZExt_natCast hq0 hq1 1

@[simp, grind =] theorem geomMeanExt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    geomMeanExt q 1 = 0 := by simpa using geomMeanExt_natCast hq0 hq1 le_rfl

@[grind =] theorem geomGenTimeExt_one (A : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    geomGenTimeExt A q 1 = A := by rw [geomGenTimeExt, geomMeanExt_one hq0 hq1, add_zero]

/-- For $0 < q < 1$ and $x \ge 1$, $m(x) \ge 0$. -/
theorem geomMeanExt_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    0 ≤ geomMeanExt q x := by
  have h1 := (strictMonoOn_geomGenTimeExt 0 hq0 hq1).monotoneOn
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx)) hx
  simpa [geomGenTimeExt, geomMeanExt_one hq0 hq1] using h1

/-- For $0 < A$, $0 < q < 1$, and $x \ge 1$, $T(x) \ge A > 0$. -/
theorem geomGenTimeExt_pos {A q x : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    0 < geomGenTimeExt A q x := by
  rw [geomGenTimeExt]; linarith [geomMeanExt_nonneg hq0 hq1 hx]

/-- Decomposition $H(x) = \beta + F(x)$ whenever $T(x) \ne 0$. -/
theorem geomEntropyExt_eq_add_geomAuxF_of_ne_zero {A q x : ℝ} (hT : geomGenTimeExt A q x ≠ 0) :
    geomEntropyExt A q x = geomBeta q + geomAuxF A q x := by
  rw [geomEntropyExt, geomAuxF, add_div' _ _ _ hT]; congr 1; rw [geomGenTimeExt]; ring

/-- Decomposition $H(x) = \beta + F(x)$ for $A > 0$, $0 < q < 1$, and $x \ge 1$. -/
theorem geomEntropyExt_eq_add_geomAuxF {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    geomEntropyExt A q x = geomBeta q + geomAuxF A q x :=
  geomEntropyExt_eq_add_geomAuxF_of_ne_zero (geomGenTimeExt_pos hA hq0 hq1 hx).ne'

/-- Derivative $\Phi'(x) = \frac{\beta^2[e^{-\beta x}(\beta x + 1) - 1]}
{(\beta x - 1 + e^{-\beta x})^2}$ for $0 < q < 1$ and $x > 0$. -/
theorem hasDerivAt_geomAuxPhi {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (geomAuxPhi q)
      ((geomBeta q) ^ 2 * (Real.exp (-geomBeta q * x) * (geomBeta q * x + 1) - 1) /
        (geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) ^ 2) x := by
  have hN : HasDerivAt (fun t ↦ geomBeta q * (1 - Real.exp (-geomBeta q * t)))
      ((geomBeta q) ^ 2 * Real.exp (-geomBeta q * x)) x := by
    convert (hasDerivAt_one_sub_exp_neg_geomBeta_mul q x).const_mul (geomBeta q) using 1; ring
  have hD : HasDerivAt (fun t ↦ geomBeta q * t - 1 + Real.exp (-geomBeta q * t))
      (geomBeta q * (1 - Real.exp (-geomBeta q * x))) x := by
    have hlin : HasDerivAt (fun t ↦ geomBeta q * t - 1) (geomBeta q) x := by
      simpa using ((hasDerivAt_id' x).const_mul (geomBeta q)).sub_const 1
    convert hlin.add (hasDerivAt_exp_neg_geomBeta_mul q x) using 1; ring
  unfold geomAuxPhi
  convert hN.div hD (geomBeta_mul_sub_one_add_exp_pos hq0 hq1 hx).ne' using 1; ring

/-- Value of `deriv (geomAuxPhi q) x` for $0 < q < 1$ and $x > 0$. -/
theorem deriv_geomAuxPhi {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    deriv (geomAuxPhi q) x =
      (geomBeta q) ^ 2 * (Real.exp (-geomBeta q * x) * (geomBeta q * x + 1) - 1) /
        (geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) ^ 2 :=
  (hasDerivAt_geomAuxPhi hq0 hq1 hx).deriv

/-- Strict negativity of $\Phi'(x)$ for $0 < q < 1$ and $x > 0$. -/
theorem deriv_geomAuxPhi_neg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    deriv (geomAuxPhi q) x < 0 := by
  rw [deriv_geomAuxPhi hq0 hq1 hx]
  have hbx : 0 < geomBeta q * x := mul_pos (geomBeta_pos hq0 hq1) hx
  have h2 : Real.exp (-(geomBeta q * x)) * (geomBeta q * x + 1) <
      Real.exp (-(geomBeta q * x)) * Real.exp (geomBeta q * x) :=
    mul_lt_mul_of_pos_left (Real.add_one_lt_exp hbx.ne') (Real.exp_pos _)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← neg_mul] at h2
  have h1 : Real.exp (-geomBeta q * x) * (geomBeta q * x + 1) - 1 < 0 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos (geomBeta_pos hq0 hq1)) h1)
    (sq_pos_of_pos (geomBeta_mul_sub_one_add_exp_pos hq0 hq1 hx))

/-- Factorization $(\log Z(x))' = T'(x) \Phi(x)$ for $0 < q < 1$ and $x > 0$. -/
theorem deriv_geomGenTimeExt_mul_geomAuxPhi (A : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    deriv (geomGenTimeExt A q) x * geomAuxPhi q x =
      geomBeta q * Real.exp (-geomBeta q * x) / (1 - Real.exp (-geomBeta q * x)) := by
  rw [deriv_geomGenTimeExt A hq0 hq1 hx, geomAuxPhi]
  have h1E := (one_sub_exp_neg_geomBeta_mul_pos hq0 hq1 hx).ne'
  have hD := (geomBeta_mul_sub_one_add_exp_pos hq0 hq1 hx).ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1E) hD) h1E]; ring

/-- Differential identity $F'(x) = \frac{T'(x)}{T(x)}[\Phi(x) - F(x)]$ whenever $x > 0$ and
$T(x) \ne 0$. -/
theorem hasDerivAt_geomAuxF_of_ne_zero (A : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hT : geomGenTimeExt A q x ≠ 0) :
    HasDerivAt (geomAuxF A q)
      ((deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) *
        (geomAuxPhi q x - geomAuxF A q x)) x := by
  have hnum : HasDerivAt (fun t ↦ Real.log (geomZExt q t) - geomBeta q * A)
      (deriv (geomGenTimeExt A q) x * geomAuxPhi q x) x := by
    rw [deriv_geomGenTimeExt_mul_geomAuxPhi A hq0 hq1 hx]
    simpa using (hasDerivAt_log_geomZExt hq0 hq1 hx).sub_const (geomBeta q * A)
  have hden : HasDerivAt (geomGenTimeExt A q) (deriv (geomGenTimeExt A q) x) x := by
    rw [deriv_geomGenTimeExt A hq0 hq1 hx]; exact hasDerivAt_geomGenTimeExt A hq0 hq1 hx
  unfold geomAuxF; convert hnum.div hden hT using 1; field_simp [hT]

/-- Differential identity $F'(x) = \frac{T'(x)}{T(x)}[\Phi(x) - F(x)]$ for $A > 0$, $0 < q < 1$,
and $x \ge 1$. -/
theorem hasDerivAt_geomAuxF {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    HasDerivAt (geomAuxF A q)
      ((deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) *
        (geomAuxPhi q x - geomAuxF A q x)) x :=
  hasDerivAt_geomAuxF_of_ne_zero A hq0 hq1 (lt_of_lt_of_le zero_lt_one hx)
    (geomGenTimeExt_pos hA hq0 hq1 hx).ne'

/-- Value of `deriv (geomAuxF A q) x` for $A > 0$, $0 < q < 1$, and $x \ge 1$. -/
theorem deriv_geomAuxF {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    deriv (geomAuxF A q) x =
      (deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) * (geomAuxPhi q x - geomAuxF A q x) :=
  (hasDerivAt_geomAuxF hA hq0 hq1 hx).deriv

/-- Derivative of the continuous evolutionary entropy $H(x)$:
$H'(x) = \frac{T'(x)}{T(x)}[\Phi(x) - F(x)] = \frac{T'(x)}{T(x)} G(x)$. -/
theorem hasDerivAt_geomEntropyExt {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    HasDerivAt (geomEntropyExt A q)
      ((deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) *
        (geomAuxPhi q x - geomAuxF A q x)) x := by
  have hT_pos : 0 < geomGenTimeExt A q x := geomGenTimeExt_pos hA hq0 hq1 hx
  have hT_cont : ContinuousAt (geomGenTimeExt A q) x :=
    (hasDerivAt_geomGenTimeExt A hq0 hq1 (lt_of_lt_of_le zero_lt_one hx)).continuousAt
  have hev : geomEntropyExt A q =ᶠ[𝓝 x] fun t ↦ geomBeta q + geomAuxF A q t := by
    filter_upwards [hT_cont.eventually_ne hT_pos.ne'] with t ht
    exact geomEntropyExt_eq_add_geomAuxF_of_ne_zero ht
  exact ((hasDerivAt_geomAuxF hA hq0 hq1 hx).const_add (geomBeta q)).congr_of_eventuallyEq hev

/-- Value of `deriv (geomEntropyExt A q) x` in terms of `geomAuxG`. -/
theorem deriv_geomEntropyExt {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    deriv (geomEntropyExt A q) x =
      (deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) * geomAuxG A q x :=
  (hasDerivAt_geomEntropyExt hA hq0 hq1 hx).deriv

/-- Equality $H'(x) = F'(x)$ for $A > 0$, $0 < q < 1$, and $x \ge 1$. -/
theorem deriv_geomEntropyExt_eq_deriv_geomAuxF {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    deriv (geomEntropyExt A q) x = deriv (geomAuxF A q) x := by
  rw [deriv_geomEntropyExt hA hq0 hq1 hx, deriv_geomAuxF hA hq0 hq1 hx, geomAuxG_def]

end

end Papers.arxiv_2606_22001
