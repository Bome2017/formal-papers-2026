module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials", arXiv:2606.28400 (v1),
   https://arxiv.org/abs/2606.28400, DOI: https://doi.org/10.1051/ita/2026017. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28400.ApostolMersenne

/-!
# Mixed Addition Formulas and $M$-Derivative Lowering Identities

Mixed addition theorems relating Apostol-Mersenne-Bernoulli and Apostol-Mersenne-Euler
polynomials at $x +_M y$, together with polynomial and pointwise $M$-derivative lowering formulas.

## Main declarations

- `Papers.arxiv_2606_28400.apostolMersenneBernoulli_mixed_add`: mixed addition formula for
  $\mathbb{B}_{n,M}^{(\alpha)}(x +_M y;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_mixed_add`: general mixed addition formula for
  $\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;\lambda)$ for all $\lambda \ne -1$.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_mixed_add_one`: $\lambda = 1$ specialization of
  the mixed Euler addition formula.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulliPoly_mersenneDeriv`: polynomial $M$-derivative
  lowering formula for $\mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneEulerPoly_mersenneDeriv`: polynomial $M$-derivative
  lowering formula for $\mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulli_qDeriv`: pointwise `QCalculus.qDeriv 2`
  lowering formula over normed fields of characteristic zero.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_qDeriv`: pointwise `QCalculus.qDeriv 2`
  lowering formula over normed fields of characteristic zero.

## Source correspondence

- `main.tex` (`arXiv:2606.28400v1`), Section 3 (lines 279–388):
  Theorem 3.7 (`thm:mixed-bernoulli`), Theorem 3.8 (`thm:mixed-euler`), and Theorem 3.9
  (`thm:m-derivative`).
- In Theorem 3.8 (`main.tex:328-333`), dividing $G_{\alpha-1}(t) - G_\alpha(t)$ by $t$ omitted the
  $t^{-1}$ singular term $\frac{2}{t}[\mathbb{E}_{0,M}^{(\alpha-1)}(y;\lambda) -
  \mathbb{E}_{0,M}^{(\alpha)}(y;\lambda)]$, which contributes $\frac{2}{M_{n+1}}
  [\mathbb{E}_{0,M}^{(\alpha-1)}(y;\lambda) - \mathbb{E}_{0,M}^{(\alpha)}(y;\lambda)]
  \mathbb{B}_{n+1,M}^{(1)}(x;\lambda)$ for $\lambda \ne 1$ and vanishes when $\lambda = 1$ (and at
  $\alpha = 0$, $\mathbb{E}_{k+1,M}^{(-1)}(y;\lambda) = \frac{1}{2}(\lambda(y+_M 1)^{k+1} +
  y^{k+1})$ from the generating function rather than $0$). `apostolMersenneEuler_mixed_add`
  states the general identity and `apostolMersenneEuler_mixed_add_one` gives the $\lambda = 1$ case.
-/

@[expose] public section

namespace Papers.arxiv_2606_28400

open Finset Polynomial PowerSeries QAnalogue

section MixedAddition

variable {K : Type*} [Field K] [CharZero K]

/-- Commutativity of umbral $M$-binomial addition powers: $(x +_M y)^n = (y +_M x)^n$. -/
theorem mersenneAddPow_comm {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    mersenneAddPow x y n = mersenneAddPow y x n := by
  rw [mersenneAddPow_def, mersenneAddPow_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  rw [qBinom_sub_self (2 : R) hkn, Nat.sub_sub_self hkn]
  ring

/-- Commutativity of umbral polynomial evaluation: $P(x +_M y) = P(y +_M x)$. -/
theorem mersenneAddEval_comm {R : Type*} [CommSemiring R] (P : R[X]) (x y : R) :
    mersenneAddEval P x y = mersenneAddEval P y x := by
  simp only [mersenneAddEval_def, mersenneAddPow_comm]

/-- Mixed addition formula expressing Apostol-Mersenne-Bernoulli polynomials at $x +_M y$ in terms
of Apostol-Mersenne-Bernoulli polynomials at $y$ and order-$1$ Apostol-Mersenne-Euler
polynomials at $x$:
$\mathbb{B}_{n,M}^{(\alpha)}(x +_M y;\lambda) = \sum_{k=0}^n \binom{n}{k}_M
\bigl[\mathbb{B}_{k,M}^{(\alpha)}(y;\lambda) + \frac{M_k}{2}
\mathbb{B}_{k-1,M}^{(\alpha-1)}(y;\lambda)\bigr]\mathbb{E}_{n-k,M}^{(1)}(x;\lambda)$,
with the convention that the $k = 0$ second term vanishes. -/
theorem apostolMersenneBernoulli_mixed_add (n : ℕ) {alpha : ℤ} {lam : K}
    (hadm : lam = 1 ∨ 1 ≤ alpha) (hlam : lam ≠ -1) (x y : K) :
    mersenneAddEval (apostolMersenneBernoulliPoly n alpha lam) x y =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k *
          (apostolMersenneBernoulli k alpha lam y +
            if k = 0 then 0
            else (qInt (2 : K) k / 2) * apostolMersenneBernoulli (k - 1) (alpha - 1) lam y) *
          apostolMersenneEuler (n - k) 1 lam x := by
  let H : PowerSeries K :=
    apostolMersenneBernoulliSeries alpha lam y +
      PowerSeries.C (1 / 2 : K) * PowerSeries.X *
        apostolMersenneBernoulliSeries (alpha - 1) lam y
  have hprod : H * apostolMersenneEulerSeries 1 lam x =
      apostolMersenneBernoulliSeries alpha lam y * mersenneExp x := by
    have hH : H = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y *
        PowerSeries.C (1 / 2 : K) * (PowerSeries.C lam * mersenneExp 1 + 1) := by
      dsimp only [H]
      rw [apostolMersenneBernoulliSeries_def, apostolMersenneBernoulliSeries_def]
      have hmul := apostolMersenneBernoulliBaseSeries_mul_denom hadm
      have hhalf : PowerSeries.C (1 / 2 : K) * PowerSeries.C (2 : K) = 1 := by
        rw [← map_mul]
        norm_num
      have h2 : (PowerSeries.C (2 : K) : PowerSeries K) = 1 + 1 := by
        rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]
      calc
        apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y +
            PowerSeries.C (1 / 2 : K) * PowerSeries.X *
              (apostolMersenneBernoulliBaseSeries (alpha - 1) lam * mersenneExp y)
          = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y +
              PowerSeries.C (1 / 2 : K) *
                (PowerSeries.X * apostolMersenneBernoulliBaseSeries (alpha - 1) lam) *
                mersenneExp y := by ring
        _ = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y +
              PowerSeries.C (1 / 2 : K) *
                (apostolMersenneBernoulliBaseSeries alpha lam *
                  (PowerSeries.C lam * mersenneExp 1 - 1)) * mersenneExp y := by rw [hmul]
        _ = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y *
              (PowerSeries.C (1 / 2 : K) * PowerSeries.C (2 : K) +
                PowerSeries.C (1 / 2 : K) * (PowerSeries.C lam * mersenneExp 1 - 1)) := by
              rw [hhalf]; ring
        _ = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y *
              PowerSeries.C (1 / 2 : K) * (PowerSeries.C lam * mersenneExp 1 + 1) := by
              rw [h2]; ring
    rw [hH, apostolMersenneEulerSeries_def, apostolMersenneBernoulliSeries_def]
    have heul := apostolMersenneEulerBaseSeries_one_mul hlam
    have hhalf : PowerSeries.C (1 / 2 : K) * PowerSeries.C (2 : K) = 1 := by
      rw [← map_mul]
      norm_num
    calc
      apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y *
          PowerSeries.C (1 / 2 : K) * (PowerSeries.C lam * mersenneExp 1 + 1) *
          (apostolMersenneEulerBaseSeries 1 lam * mersenneExp x)
        = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y *
            (PowerSeries.C (1 / 2 : K) *
              (apostolMersenneEulerBaseSeries 1 lam *
                (PowerSeries.C lam * mersenneExp 1 + 1))) * mersenneExp x := by ring
      _ = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y *
            (PowerSeries.C (1 / 2 : K) * PowerSeries.C 2) * mersenneExp x := by rw [heul]
      _ = apostolMersenneBernoulliBaseSeries alpha lam * mersenneExp y * mersenneExp x := by
            rw [hhalf, mul_one]
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) n * PowerSeries.coeff n F) hprod
  have hleft : qFactorial (2 : K) n * PowerSeries.coeff n (H * apostolMersenneEulerSeries 1 lam x) =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k *
          (apostolMersenneBernoulli k alpha lam y +
            if k = 0 then 0
            else (qInt (2 : K) k / 2) * apostolMersenneBernoulli (k - 1) (alpha - 1) lam y) *
          apostolMersenneEuler (n - k) 1 lam x := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [qBinom_two_eq_div hkn, coeff_apostolMersenneEulerSeries]
    have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
    have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
    have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
    have hHk : PowerSeries.coeff k H * qFactorial (2 : K) k =
        apostolMersenneBernoulli k alpha lam y +
          if k = 0 then 0
          else (qInt (2 : K) k / 2) * apostolMersenneBernoulli (k - 1) (alpha - 1) lam y := by
      dsimp only [H]
      rw [map_add, mul_assoc, PowerSeries.coeff_C_mul]
      cases k with
      | zero =>
        simp [coeff_apostolMersenneBernoulliSeries]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, PowerSeries.coeff_succ_X_mul,
          coeff_apostolMersenneBernoulliSeries, qFactorial_succ]
        have hfm : qFactorial (2 : K) m ≠ 0 := qFactorial_two_ne_zero m
        have hqm : qInt (2 : K) (m + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos m)
        field_simp [hfm, hqm]
    rw [← hHk]
    field_simp [hfk, hfnk, hfn]
  have hright : qFactorial (2 : K) n *
      PowerSeries.coeff n (apostolMersenneBernoulliSeries alpha lam y * mersenneExp x) =
      mersenneAddEval (apostolMersenneBernoulliPoly n alpha lam) x y := by
    rw [coeff_mul_mersenneExp, mul_div_cancel₀ _ (qFactorial_two_ne_zero n),
      mersenneAddEval_comm, apostolMersenneBernoulli_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_apostolMersenneBernoulliSeries, div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]
  rw [hleft, hright] at hcoeff
  exact hcoeff.symm

/-- General mixed addition formula expressing Apostol-Mersenne-Euler polynomials at $x +_M y$ in
terms of Apostol-Mersenne-Euler polynomials at $y$ and order-$1$ Apostol-Mersenne-Bernoulli
polynomials at $x$ (including the $k = 0$ boundary term for $\lambda \ne 1$):
$\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;\lambda) =
\frac{2}{M_{n+1}}\bigl[\mathbb{E}_{0,M}^{(\alpha-1)}(y;\lambda) -
\mathbb{E}_{0,M}^{(\alpha)}(y;\lambda)\bigr]\mathbb{B}_{n+1,M}^{(1)}(x;\lambda) +
\sum_{k=0}^n \frac{2}{M_{k+1}}\binom{n}{k}_M\bigl[\mathbb{E}_{k+1,M}^{(\alpha-1)}(y;\lambda) -
\mathbb{E}_{k+1,M}^{(\alpha)}(y;\lambda)\bigr]\mathbb{B}_{n-k,M}^{(1)}(x;\lambda)$. -/
theorem apostolMersenneEuler_mixed_add (n : ℕ) (alpha : ℤ) {lam : K} (hlam : lam ≠ -1) (x y : K) :
    mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x y =
      (2 / qInt (2 : K) (n + 1)) *
        (apostolMersenneEuler 0 (alpha - 1) lam y - apostolMersenneEuler 0 alpha lam y) *
        apostolMersenneBernoulli (n + 1) 1 lam x +
      ∑ k ∈ range (n + 1),
        (2 / qInt (2 : K) (k + 1)) * qBinom (2 : K) n k *
          (apostolMersenneEuler (k + 1) (alpha - 1) lam y -
            apostolMersenneEuler (k + 1) alpha lam y) *
          apostolMersenneBernoulli (n - k) 1 lam x := by
  have hser : PowerSeries.C (2 : K) *
      (apostolMersenneEulerSeries (alpha - 1) lam y - apostolMersenneEulerSeries alpha lam y) *
      apostolMersenneBernoulliSeries 1 lam x =
      PowerSeries.X * (apostolMersenneEulerSeries alpha lam y * mersenneExp x) := by
    have hdiff : PowerSeries.C (2 : K) *
        (apostolMersenneEulerSeries (alpha - 1) lam y - apostolMersenneEulerSeries alpha lam y) =
        apostolMersenneEulerBaseSeries alpha lam *
          (PowerSeries.C lam * mersenneExp 1 - 1) * mersenneExp y := by
      rw [apostolMersenneEulerSeries_def, apostolMersenneEulerSeries_def]
      have hmul := apostolMersenneEulerBaseSeries_mul_denom alpha hlam
      have h2 : (PowerSeries.C (2 : K) : PowerSeries K) = 1 + 1 := by
        rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]
      calc
        PowerSeries.C (2 : K) *
            (apostolMersenneEulerBaseSeries (alpha - 1) lam * mersenneExp y -
              apostolMersenneEulerBaseSeries alpha lam * mersenneExp y)
          = (PowerSeries.C (2 : K) * apostolMersenneEulerBaseSeries (alpha - 1) lam -
              PowerSeries.C (2 : K) * apostolMersenneEulerBaseSeries alpha lam) *
              mersenneExp y := by ring
        _ = (apostolMersenneEulerBaseSeries alpha lam * (PowerSeries.C lam * mersenneExp 1 + 1) -
              PowerSeries.C (2 : K) * apostolMersenneEulerBaseSeries alpha lam) *
              mersenneExp y := by rw [← hmul]
        _ = apostolMersenneEulerBaseSeries alpha lam *
              (PowerSeries.C lam * mersenneExp 1 - 1) * mersenneExp y := by
              rw [h2]; ring
    rw [hdiff, apostolMersenneBernoulliSeries_def, apostolMersenneEulerSeries_def]
    calc
      apostolMersenneEulerBaseSeries alpha lam *
          (PowerSeries.C lam * mersenneExp 1 - 1) * mersenneExp y *
          (apostolMersenneBernoulliBaseSeries 1 lam * mersenneExp x)
        = apostolMersenneEulerBaseSeries alpha lam *
            (apostolMersenneBernoulliBaseSeries 1 lam *
              (PowerSeries.C lam * mersenneExp 1 - 1)) * mersenneExp y * mersenneExp x := by ring
      _ = PowerSeries.X * (apostolMersenneEulerBaseSeries alpha lam * mersenneExp y *
            mersenneExp x) := by
            rw [apostolMersenneBernoulliBaseSeries_one_mul]
            ring
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) (n + 1) * PowerSeries.coeff (n + 1) F) hser
  have hrhs : qInt (2 : K) (n + 1) *
      mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x y =
      qFactorial (2 : K) (n + 1) *
        PowerSeries.coeff (n + 1)
          (PowerSeries.X * (apostolMersenneEulerSeries alpha lam y * mersenneExp x)) := by
    rw [PowerSeries.coeff_succ_X_mul, coeff_mul_mersenneExp, mersenneAddEval_comm,
      apostolMersenneEuler_add, qFactorial_succ]
    have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
    rw [mul_comm (qFactorial (2 : K) n), mul_assoc, mul_div_cancel₀ _ hfn]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_apostolMersenneEulerSeries, div_mul_cancel₀ _ (qFactorial_two_ne_zero k)]
  have hlhs : qFactorial (2 : K) (n + 1) *
      PowerSeries.coeff (n + 1)
        (PowerSeries.C (2 : K) *
          (apostolMersenneEulerSeries (alpha - 1) lam y - apostolMersenneEulerSeries alpha lam y) *
          apostolMersenneBernoulliSeries 1 lam x) =
      2 * (apostolMersenneEuler 0 (alpha - 1) lam y - apostolMersenneEuler 0 alpha lam y) *
        apostolMersenneBernoulli (n + 1) 1 lam x +
      qInt (2 : K) (n + 1) *
        (∑ k ∈ range (n + 1),
          (2 / qInt (2 : K) (k + 1)) * qBinom (2 : K) n k *
            (apostolMersenneEuler (k + 1) (alpha - 1) lam y -
              apostolMersenneEuler (k + 1) alpha lam y) *
            apostolMersenneBernoulli (n - k) 1 lam x) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.sub_zero, PowerSeries.coeff_C_mul, map_sub,
      coeff_apostolMersenneEulerSeries, coeff_apostolMersenneBernoulliSeries]
    have h0 : qFactorial (2 : K) (n + 1) *
        (2 * (apostolMersenneEuler 0 (alpha - 1) lam y / qFactorial (2 : K) 0 -
            apostolMersenneEuler 0 alpha lam y / qFactorial (2 : K) 0) *
          (apostolMersenneBernoulli (n + 1) 1 lam x / qFactorial (2 : K) (n + 1))) =
        2 * (apostolMersenneEuler 0 (alpha - 1) lam y - apostolMersenneEuler 0 alpha lam y) *
          apostolMersenneBernoulli (n + 1) 1 lam x := by
      have hfn1 := qFactorial_two_ne_zero (K := K) (n + 1)
      simp only [qFactorial_zero, div_one]
      field_simp [hfn1]
    rw [h0, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [hsub, qBinom_two_eq_div hkn, qFactorial_succ, qFactorial_succ]
    have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
    have hfk1 : qFactorial (2 : K) (k + 1) ≠ 0 := qFactorial_two_ne_zero (k + 1)
    have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
    have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
    have hfn1 : qFactorial (2 : K) (n + 1) ≠ 0 := qFactorial_two_ne_zero (n + 1)
    have hqk1 : qInt (2 : K) (k + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos k)
    have hqn1 : qInt (2 : K) (n + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos n)
    field_simp [hfk, hfk1, hfnk, hfn, hfn1, hqk1, hqn1]
  have hqn1 : qInt (2 : K) (n + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos n)
  have heq := hrhs.trans (hcoeff.symm.trans hlhs)
  have hstep : qInt (2 : K) (n + 1) *
      mersenneAddEval (apostolMersenneEulerPoly n alpha lam) x y =
      qInt (2 : K) (n + 1) *
        ((2 / qInt (2 : K) (n + 1)) *
          (apostolMersenneEuler 0 (alpha - 1) lam y - apostolMersenneEuler 0 alpha lam y) *
          apostolMersenneBernoulli (n + 1) 1 lam x +
        (∑ k ∈ range (n + 1),
          (2 / qInt (2 : K) (k + 1)) * qBinom (2 : K) n k *
            (apostolMersenneEuler (k + 1) (alpha - 1) lam y -
              apostolMersenneEuler (k + 1) alpha lam y) *
            apostolMersenneBernoulli (n - k) 1 lam x)) := by
    rw [heq, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ (2 : K) hqn1]
  exact mul_left_cancel₀ hqn1 hstep

/-- Specialization of the mixed Euler addition formula to $\lambda = 1$, where
$\mathbb{E}_{0,M}^{(\alpha-1)}(y;1) = 1 = \mathbb{E}_{0,M}^{(\alpha)}(y;1)$ causes the
$k = 0$ boundary term to vanish:
$\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;1) = \sum_{k=0}^n \frac{2}{M_{k+1}}\binom{n}{k}_M
\bigl[\mathbb{E}_{k+1,M}^{(\alpha-1)}(y;1) - \mathbb{E}_{k+1,M}^{(\alpha)}(y;1)\bigr]
\mathbb{B}_{n-k,M}^{(1)}(x;1)$. -/
theorem apostolMersenneEuler_mixed_add_one (n : ℕ) (alpha : ℤ) (x y : K) :
    mersenneAddEval (apostolMersenneEulerPoly n alpha 1) x y =
      ∑ k ∈ range (n + 1),
        (2 / qInt (2 : K) (k + 1)) * qBinom (2 : K) n k *
          (apostolMersenneEuler (k + 1) (alpha - 1) 1 y -
            apostolMersenneEuler (k + 1) alpha 1 y) *
          apostolMersenneBernoulli (n - k) 1 1 x := by
  have h1 : (1 : K) ≠ -1 := by norm_num
  have h := apostolMersenneEuler_mixed_add n alpha h1 x y
  have he0 : ∀ m : ℤ, apostolMersenneEuler 0 m (1 : K) y = 1 := by
    intro m
    rw [apostolMersenneEuler_def, apostolMersenneEulerSeries_def,
      apostolMersenneEulerBaseSeries_def]
    simp only [qFactorial_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_mersenneExp, mul_one, constantCoeff_zpowPS, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_inv, map_add, map_one]
    norm_num
  rw [he0 (alpha - 1), he0 alpha, sub_self, mul_zero, zero_mul, zero_add] at h
  exact h

end MixedAddition

section Derivatives

variable {K : Type*} [Field K]

/-- Polynomial $M$-derivative lowering formula for Apostol-Mersenne-Bernoulli polynomials:
$\mathcal{D}^x\bigl(\mathbb{B}_{n+1,M}^{(\alpha)}(x;\lambda)\bigr) =
M_{n+1} \mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$. -/
theorem apostolMersenneBernoulliPoly_mersenneDeriv (n : ℕ) (alpha : ℤ) (lam : K) :
    mersenneDerivPoly (apostolMersenneBernoulliPoly (n + 1) alpha lam) =
      qInt (2 : K) (n + 1) • apostolMersenneBernoulliPoly n alpha lam := by
  rw [apostolMersenneBernoulliPoly_def, apostolMersenneBernoulliPoly_def, Finset.sum_range_succ,
    Finset.smul_sum]
  simp only [Nat.sub_self, Polynomial.monomial_zero_left, mersenneDerivPoly_add,
    mersenneDerivPoly_C, add_zero]
  have hderiv_sum : ∀ s : Finset ℕ,
      mersenneDerivPoly (∑ k ∈ s,
        Polynomial.monomial (n + 1 - k)
          (qBinom (2 : K) (n + 1) k * apostolMersenneBernoulliNumber k alpha lam)) =
      ∑ k ∈ s, mersenneDerivPoly
        (Polynomial.monomial (n + 1 - k)
          (qBinom (2 : K) (n + 1) k * apostolMersenneBernoulliNumber k alpha lam)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mersenneDerivPoly_def]
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hderiv_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - k = (n - k) + 1 := Nat.succ_sub hkn
  rw [hsub, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', mersenneDerivPoly_smul,
    mersenneDerivPoly_X_pow, Nat.succ_sub_one]
  ext m
  by_cases h : m = n - k
  · subst h
    simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_monomial_same, smul_eq_mul, mul_one]
    have hbin : qBinom (2 : K) (n + 1) k * qInt (2 : K) (n + 1 - k) =
        qInt (2 : K) (n + 1) * qBinom (2 : K) n k :=
      qBinom_mul_qInt_sub (2 : K) n k
    rw [hsub] at hbin
    calc
      qBinom (2 : K) (n + 1) k * apostolMersenneBernoulliNumber k alpha lam *
          qInt (2 : K) (n - k + 1)
        = (qBinom (2 : K) (n + 1) k * qInt (2 : K) (n - k + 1)) *
            apostolMersenneBernoulliNumber k alpha lam := by ring
      _ = (qInt (2 : K) (n + 1) * qBinom (2 : K) n k) *
            apostolMersenneBernoulliNumber k alpha lam := by rw [hbin]
      _ = qInt (2 : K) (n + 1) *
            (qBinom (2 : K) n k * apostolMersenneBernoulliNumber k alpha lam) := by ring
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_monomial, h]

/-- Polynomial $M$-derivative lowering formula for Apostol-Mersenne-Euler polynomials:
$\mathcal{D}^x\bigl(\mathbb{E}_{n+1,M}^{(\alpha)}(x;\lambda)\bigr) =
M_{n+1} \mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$. -/
theorem apostolMersenneEulerPoly_mersenneDeriv (n : ℕ) (alpha : ℤ) (lam : K) :
    mersenneDerivPoly (apostolMersenneEulerPoly (n + 1) alpha lam) =
      qInt (2 : K) (n + 1) • apostolMersenneEulerPoly n alpha lam := by
  rw [apostolMersenneEulerPoly_def, apostolMersenneEulerPoly_def, Finset.sum_range_succ,
    Finset.smul_sum]
  simp only [Nat.sub_self, Polynomial.monomial_zero_left, mersenneDerivPoly_add,
    mersenneDerivPoly_C, add_zero]
  have hderiv_sum : ∀ s : Finset ℕ,
      mersenneDerivPoly (∑ k ∈ s,
        Polynomial.monomial (n + 1 - k)
          (qBinom (2 : K) (n + 1) k * apostolMersenneEulerNumber k alpha lam)) =
      ∑ k ∈ s, mersenneDerivPoly
        (Polynomial.monomial (n + 1 - k)
          (qBinom (2 : K) (n + 1) k * apostolMersenneEulerNumber k alpha lam)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mersenneDerivPoly_def]
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hderiv_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - k = (n - k) + 1 := Nat.succ_sub hkn
  rw [hsub, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', mersenneDerivPoly_smul,
    mersenneDerivPoly_X_pow, Nat.succ_sub_one]
  ext m
  by_cases h : m = n - k
  · subst h
    simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_monomial_same, smul_eq_mul, mul_one]
    have hbin : qBinom (2 : K) (n + 1) k * qInt (2 : K) (n + 1 - k) =
        qInt (2 : K) (n + 1) * qBinom (2 : K) n k :=
      qBinom_mul_qInt_sub (2 : K) n k
    rw [hsub] at hbin
    calc
      qBinom (2 : K) (n + 1) k * apostolMersenneEulerNumber k alpha lam *
          qInt (2 : K) (n - k + 1)
        = (qBinom (2 : K) (n + 1) k * qInt (2 : K) (n - k + 1)) *
            apostolMersenneEulerNumber k alpha lam := by ring
      _ = (qInt (2 : K) (n + 1) * qBinom (2 : K) n k) *
            apostolMersenneEulerNumber k alpha lam := by rw [hbin]
      _ = qInt (2 : K) (n + 1) *
            (qBinom (2 : K) n k * apostolMersenneEulerNumber k alpha lam) := by ring
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_monomial, h]

/-- Pointwise $M$-derivative lowering formula via `QCalculus.qDeriv 2` over any normed field of
characteristic zero:
$\mathcal{D}^x\bigl(\mathbb{B}_{n+1,M}^{(\alpha)}(x;\lambda)\bigr) =
M_{n+1} \mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$. -/
theorem apostolMersenneBernoulli_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (n : ℕ) (alpha : ℤ) (lam x : 𝕜) :
    QCalculus.qDeriv (2 : 𝕜) (fun t ↦ apostolMersenneBernoulli (n + 1) alpha lam t) x =
      qInt (2 : 𝕜) (n + 1) * apostolMersenneBernoulli n alpha lam x := by
  have hfn : (fun t ↦ apostolMersenneBernoulli (n + 1) alpha lam t) =
      fun t ↦ (apostolMersenneBernoulliPoly (n + 1) alpha lam).eval t :=
    funext fun t ↦ (eval_apostolMersenneBernoulliPoly (n + 1) alpha lam t).symm
  rw [hfn, ← eval_mersenneDerivPoly_eq_qDeriv, apostolMersenneBernoulliPoly_mersenneDeriv,
    Polynomial.eval_smul, smul_eq_mul, eval_apostolMersenneBernoulliPoly]

/-- Pointwise $M$-derivative lowering formula via `QCalculus.qDeriv 2` over any normed field of
characteristic zero:
$\mathcal{D}^x\bigl(\mathbb{E}_{n+1,M}^{(\alpha)}(x;\lambda)\bigr) =
M_{n+1} \mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$. -/
theorem apostolMersenneEuler_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (n : ℕ) (alpha : ℤ) (lam x : 𝕜) :
    QCalculus.qDeriv (2 : 𝕜) (fun t ↦ apostolMersenneEuler (n + 1) alpha lam t) x =
      qInt (2 : 𝕜) (n + 1) * apostolMersenneEuler n alpha lam x := by
  have hfn : (fun t ↦ apostolMersenneEuler (n + 1) alpha lam t) =
      fun t ↦ (apostolMersenneEulerPoly (n + 1) alpha lam).eval t :=
    funext fun t ↦ (eval_apostolMersenneEulerPoly (n + 1) alpha lam t).symm
  rw [hfn, ← eval_mersenneDerivPoly_eq_qDeriv, apostolMersenneEulerPoly_mersenneDeriv,
    Polynomial.eval_smul, smul_eq_mul, eval_apostolMersenneEulerPoly]

end Derivatives

end Papers.arxiv_2606_28400
