module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, "Asymptotics of the d'Arcais
   Numbers at Small $k$", arXiv:2601.18599, https://arxiv.org/abs/2601.18599. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2601_18599.DArcaisNumbers
public import Papers.arxiv_2601_18599.DivisorConvolution

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Asymptotics of the Normalized d'Arcais Coefficients and Divisor Ratios

This module formalizes under standard Lean axioms the fixed-$k$, large-$n$ asymptotics of the
normalized d'Arcais numbers $\alpha(n, k) = k! \, A(2, n, k) / n!$ together with the prime
factorization, Euler-product lower bounds, and limit inferior evaluations for the associated
negative-index divisor-sum ratios.

Specifically, we establish:

1. Properties of the leading asymptotic model
   $$\beta(n, k) = \frac{n^{k-1} (\zeta(2))^k \sigma_{-2k+1}(n)}{\Gamma(k) \zeta(2k)}
     = \frac{(\zeta(2))^k \sigma_{2k-1}(n)}{\Gamma(k) \zeta(2k) n^k}$$
   for $n, k \ge 1$, the exact base identity $\alpha(n, 1) = \beta(n, 1)$, and the $k = 2$
   evaluation $\beta(n, 2) = \frac{5}{2} \sigma_3(n) / n^2$.
2. The inductive convolution step proving $\alpha(n, k) \sim \beta(n, k)$ as $n \to \infty$ for
   every fixed $k \ge 1$, together with the specializations to $k \ge 2$ in both positive-index
   and negative-index divisor-sum forms, the d'Arcais ratio form $k! \, A(2, n, k) / n!$, and
   the $k = 2$ benchmark $\alpha(n, 2) \sim \frac{5}{2} \sigma_3(n) / n^2$.
3. The asymptotic equivalence for adjacent ratios
   $$\frac{\alpha(n, k)^2}{\alpha(n, k - 1) \alpha(n, k + 1)} \sim
     \frac{k}{k - 1} \cdot \frac{\zeta(2k + 2) \zeta(2k - 2)}{\zeta(2k)^2} \cdot
     \frac{\sigma_{-2k+1}(n)^2}{\sigma_{-2k+3}(n) \sigma_{-2k-1}(n)}$$
   as $n \to \infty$ for every $k \ge 2$.
4. The prime-power factorization $\mathrm{divisorRatio}(k, n) = A_k(n) B_k(n)$ for $n \ge 1$ and
   $k \ge 2$, the strict inequalities $0 < A_k(n) \le 1 \le B_k(n)$ (with $1 < B_k(n)$ for
   $n \ge 2$), and the strict Euler-product lower bound
   $$\frac{\zeta(2k - 1)^2}{\zeta(2k - 3) \zeta(2k + 1)} <
     \frac{\sigma_{-2k+1}(n)^2}{\sigma_{-2k+3}(n) \sigma_{-2k-1}(n)}$$
   for all $k \ge 3$ and $n \ge 1$.
5. Boundedness and coboundedness guards on $\mathrm{divisorRatio}(k, \cdot)$ for $k \ge 2$, and
   the exact limit inferior evaluations along primorial powers for $k \ge 3$ and factorials for
   $k = 2$:
   $$\liminf_{n \to \infty} \mathrm{divisorRatio}(k, n) =
     \frac{\zeta(2k - 1)^2}{\zeta(2k - 3) \zeta(2k + 1)} \quad (k \ge 3), \qquad
     \liminf_{n \to \infty} \mathrm{divisorRatio}(2, n) = 0.$$

## Main declarations

- `Papers.arxiv_2601_18599.beta`, `Papers.arxiv_2601_18599.beta_pos`,
  `Papers.arxiv_2601_18599.beta_eq_sigma_pos`, `Papers.arxiv_2601_18599.alpha_one_eq_beta_one`:
  leading asymptotic sequence $\beta(n, k)$, positivity, positive-index rewrite, and $k = 1$
  identity.
- `Papers.arxiv_2601_18599.isEquivalent_alpha_beta`,
  `Papers.arxiv_2601_18599.isEquivalent_alpha`,
  `Papers.arxiv_2601_18599.isEquivalent_alpha_negSigma`,
  `Papers.arxiv_2601_18599.isEquivalent_dArcais_ratio`,
  `Papers.arxiv_2601_18599.isEquivalent_alpha_two`: inductive asymptotic equivalence for
  $\alpha(n, k)$ and $k! \, A(2, n, k) / n!$ as $n \to \infty$.
- `Papers.arxiv_2601_18599.divisorRatio`,
  `Papers.arxiv_2601_18599.isEquivalent_alpha_sq_div`: negative-index divisor-sum ratio and
  adjacent $\alpha$-ratio asymptotic equivalence for $k \ge 2$.
- `Papers.arxiv_2601_18599.divisorFactorA`, `Papers.arxiv_2601_18599.divisorFactorB`,
  `Papers.arxiv_2601_18599.divisorRatio_eq_mul_factors`,
  `Papers.arxiv_2601_18599.one_le_divisorFactorB`,
  `Papers.arxiv_2601_18599.one_lt_divisorFactorB`: prime-factorization decomposition of
  `divisorRatio`.
- `Papers.arxiv_2601_18599.zetaRatio_lt_divisorRatio`,
  `Papers.arxiv_2601_18599.liminf_divisorRatio`,
  `Papers.arxiv_2601_18599.liminf_divisorRatio_two`: strict Euler-product lower bound and exact
  `Filter.liminf` evaluations for $k \ge 3$ and $k = 2$.

## Source correspondence

Source file: `dArcaisSmall.tex`:

- Section 2, `\label{cor:alphaAsymp}` and `\label{eq:alphaAsymptotics}` (lines 320–341): asymptotic
  formula for $\alpha(n, k) = k! \, A(2, n, k) / n!$ as $n \to \infty$.
- Section 2, proof of `\label{cor:alpha}` (lines 369–384): adjacent $\alpha$-ratio asymptotic step,
  Euler-product lower bound, and divisor-ratio $\liminf$ formulas at $k \ge 3$ and $k = 2$.
- Appendix A, `\label{sec:Induction}` (lines 670–771): definition of $\beta(n, k)$, base identity
  $\alpha(n, 1) = \beta(n, 1)$, weighted divisor-convolution digression, and inductive proof of
  $\alpha(n, k) \sim \beta(n, k)$.
- Appendix B, `\label{sec:divisor}` (lines 772–815): prime-power product formula for $\sigma_d(n)$,
  factorization into $A$ and $B$, strict Euler-product comparison, and primorial-power saturation
  of the limit inferior.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2601_18599

/-! ### Leading asymptotic model $\beta(n, k)$ and base identities -/

/-- The leading asymptotic approximation to $\alpha(n, k)$ as $n \to \infty$:
$\beta(n, k) = n^{k-1} (\zeta(2))^k \sigma_{-2k+1}(n) / (\Gamma(k) \zeta(2k))$. -/
noncomputable def beta (n k : ℕ) : ℝ :=
  (n : ℝ) ^ (k - 1) * (realZeta 2) ^ k * realSigma (-(2 * (k : ℝ)) + 1) n /
    (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)))

/-- Definitional unfolding of `beta`. -/
theorem beta_def (n k : ℕ) :
    beta n k =
      (n : ℝ) ^ (k - 1) * (realZeta 2) ^ k * realSigma (-(2 * (k : ℝ)) + 1) n /
        (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ))) := by rfl

/-- Vanishing of `beta 0 k` at $n = 0$. -/
@[simp, grind =]
theorem beta_zero_left (k : ℕ) : beta 0 k = 0 := by
  rw [beta_def, realSigma_zero, mul_zero, zero_div]

/-- At $k = 1$, $\beta(n, 1) = \sigma_{-1}(n)$ for all $n \in \mathbb{N}$. -/
theorem beta_one_eq_realSigma_neg_one (n : ℕ) : beta n 1 = realSigma (-1) n := by
  have hz2 : realZeta 2 ≠ 0 := realZeta_ne_zero (by norm_num)
  rw [beta_def]
  simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, mul_one, Real.Gamma_one, one_mul]
  rw [show -(2 : ℝ) + 1 = -1 by ring, mul_comm (realZeta 2), mul_div_cancel_right₀ _ hz2]

/-- Base identity $\alpha(n, 1) = \beta(n, 1)$ for all $n \ge 1$. -/
theorem alpha_one_eq_beta_one {n : ℕ} (hn : 1 ≤ n) : alpha n 1 = beta n 1 := by
  rw [beta_one_eq_realSigma_neg_one, realSigma_neg_one hn, alpha_one hn]

/-- Strict positivity $0 < \beta(n, k)$ for $n \ge 1$ and $k \ge 1$. -/
theorem beta_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 0 < beta n k := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hk_pos : 0 < (k : ℝ) := by positivity
  have h2k : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hz2 : 0 < realZeta 2 := realZeta_pos (by norm_num)
  have hz2k : 0 < realZeta (2 * (k : ℝ)) := realZeta_pos h2k
  have hgam : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
  have hsig : 0 < realSigma (-(2 * (k : ℝ)) + 1) n := realSigma_pos hn _
  rw [beta_def]
  positivity

/-- Non-vanishing $\beta(n, k) \ne 0$ for $n \ge 1$ and $k \ge 1$. -/
theorem beta_ne_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : beta n k ≠ 0 :=
  (beta_pos hn hk).ne'

/-- Nonnegativity $0 \le \beta(n, k)$ for all $n \in \mathbb{N}$ and $k \ge 1$. -/
theorem beta_nonneg (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ beta n k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (beta_pos (Nat.one_le_iff_ne_zero.mpr hn0) hk).le

/-- Positive-index divisor-sum representation of $\beta(n, k)$ for $n \ge 1$ and $k \ge 1$:
$\beta(n, k) = (\zeta(2))^k \sigma_{2k-1}(n) / (\Gamma(k) \zeta(2k) n^k)$. -/
theorem beta_eq_sigma_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    beta n k =
      (realZeta 2) ^ k * (ArithmeticFunction.sigma (2 * k - 1) n : ℝ) /
        (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)) * (n : ℝ) ^ k) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
  have hexp : -(2 * (k : ℝ)) + 1 = -(((2 * k - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hpow_split : (n : ℝ) ^ (2 * k - 1) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ k := by
    rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]
  rw [beta_def, hexp, realSigma_neg hn, realSigma_natCast, Real.rpow_natCast, hpow_split]
  calc (n : ℝ) ^ (k - 1) * (realZeta 2) ^ k *
          ((ArithmeticFunction.sigma (2 * k - 1) n : ℝ) / ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ k)) /
          (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)))
      = ((n : ℝ) ^ (k - 1) * ((realZeta 2) ^ k * (ArithmeticFunction.sigma (2 * k - 1) n : ℝ))) /
          ((n : ℝ) ^ (k - 1) * (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)) * (n : ℝ) ^ k)) := by
        rw [mul_div_assoc', div_div]
        ring_nf
    _ = (realZeta 2) ^ k * (ArithmeticFunction.sigma (2 * k - 1) n : ℝ) /
          (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)) * (n : ℝ) ^ k) :=
        mul_div_mul_left _ _ hpow_ne

/-- Polynomial lower bound on $\beta(n, k)$ for $n \ge 1$ and $k \ge 1$, obtained from
$\sigma_{-2k+1}(n) \ge 1$. -/
theorem pow_mul_le_beta {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((realZeta 2) ^ k / (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)))) * (n : ℝ) ^ (k - 1) ≤
      beta n k := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have h2k : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden_pos : 0 < Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)) :=
    mul_pos (Real.Gamma_pos_of_pos hk_pos) (realZeta_pos h2k)
  have hnum_pos : 0 ≤ (n : ℝ) ^ (k - 1) * (realZeta 2) ^ k :=
    mul_nonneg (by positivity) (pow_nonneg (realZeta_pos (by norm_num)).le k)
  have hsig : 1 ≤ realSigma (-(2 * (k : ℝ)) + 1) n := one_le_realSigma hn _
  rw [beta_def]
  calc ((realZeta 2) ^ k / (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)))) * (n : ℝ) ^ (k - 1)
      = ((n : ℝ) ^ (k - 1) * (realZeta 2) ^ k * 1) /
          (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ))) := by ring
    _ ≤ ((n : ℝ) ^ (k - 1) * (realZeta 2) ^ k * realSigma (-(2 * (k : ℝ)) + 1) n) /
          (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ))) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsig hnum_pos) hden_pos.le

/-- Concrete evaluation at $k = 2$: $\beta(n, 2) = \frac{5}{2} \sigma_3(n) / n^2$ for $n \ge 1$. -/
theorem beta_two_eq {n : ℕ} (hn : 1 ≤ n) :
    beta n 2 = (5 : ℝ) / 2 * (ArithmeticFunction.sigma 3 n : ℝ) / (n : ℝ) ^ 2 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [beta_eq_sigma_pos hn (by decide : 1 ≤ 2)]
  norm_num [realZeta_two, realZeta_four, Real.Gamma_two]
  field_simp [hpi_ne]
  ring

/-! ### Inductive proof of $\alpha(n, k) \sim \beta(n, k)$ as $n \to \infty$ -/

private theorem sum_beta_mul_beta_one_eq (K n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (n - 1), beta m K * beta (n - m) 1) =
      ((realZeta 2) ^ K / (Real.Gamma (K : ℝ) * realZeta (2 * (K : ℝ)))) *
        divisorConv ((K - 1 : ℕ) : ℝ) 0 (-(2 * (K : ℝ) - 1)) (-1) n := by
  rw [divisorConv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [beta_def, beta_one_eq_realSigma_neg_one, weightedSigma_def, weightedSigma_zero_exp,
    Real.rpow_natCast, show -(2 * (K : ℝ) - 1) = -(2 * (K : ℝ)) + 1 by ring]
  ring

private theorem isEquivalent_sum_beta_mul_beta_one {K : ℕ} (hK : 1 ≤ K) :
    (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 (n - 1), beta m K * beta (n - m) 1) ~[Filter.atTop]
      fun n : ℕ ↦ beta n (K + 1) := by
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have ha : 0 ≤ ((K - 1 : ℕ) : ℝ) := by positivity
  have hr : 1 ≤ 2 * (K : ℝ) - 1 := by linarith
  let cK : ℝ := (realZeta 2) ^ K / (Real.Gamma (K : ℝ) * realZeta (2 * (K : ℝ)))
  have hgamK : Real.Gamma (K : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hz2K : realZeta (2 * (K : ℝ)) ≠ 0 := realZeta_ne_zero (by linarith)
  have hconv := (IsEquivalent.refl (u := fun _ : ℕ ↦ cK)).mul
    (isEquivalent_divisorConv (a := ((K - 1 : ℕ) : ℝ)) (b := 0) (r := 2 * (K : ℝ) - 1) (s := 1)
      ha le_rfl hr le_rfl)
  refine (hconv.congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun n ↦ (sum_beta_mul_beta_one_eq K n).symm
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [Pi.mul_apply, cK]
    have ha1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
      rw [Nat.cast_sub hK, Nat.cast_one, sub_add_cancel]
    have ha2 : ((K - 1 : ℕ) + 0 + 2 : ℝ) = ((K + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hK, Nat.cast_add, Nat.cast_one]; ring
    have ha01 : ((K - 1 : ℕ) + 0 + 1 : ℝ) = (K : ℝ) := by
      rw [Nat.cast_sub hK, Nat.cast_one]; ring
    have hr1 : 2 * (K : ℝ) - 1 + 1 = 2 * (K : ℝ) := by ring
    have hr3 : 2 * (K : ℝ) + 2 = 2 * ((K + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    have hrs : -(2 * (K : ℝ) - 1) - 1 - 1 = -(2 * ((K + 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    rw [ha1, ha2, ha01, hr1, hr3, hrs, show (0 : ℝ) + 1 = 1 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one, mul_one,
      weightedSigma_def, Real.rpow_natCast, beta_def, Nat.add_sub_cancel]
    have hgamK1 : Real.Gamma ((K + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hz2K1 : realZeta (2 * ((K + 1 : ℕ) : ℝ)) ≠ 0 :=
      realZeta_ne_zero (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    rw [pow_succ (realZeta 2) K]
    field_simp [hgamK, hz2K, hgamK1, hz2K1]

private theorem tendsto_one_add_log_div_atTop :
    Tendsto (fun n : ℕ ↦ (1 + Real.log (n : ℝ)) / (n : ℝ)) Filter.atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x) Filter.atTop (𝓝 0) := by
    simpa [add_div] using h1.add h2
  exact hsum.comp tendsto_natCast_atTop_atTop

/-- Inductive asymptotic equivalence $\alpha(n, k) \sim \beta(n, k)$ as $n \to \infty$ for every
fixed $k \ge 1$. -/
theorem isEquivalent_alpha_beta {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ alpha n k) ~[Filter.atTop] (fun n : ℕ ↦ beta n k) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction K with
  | zero =>
    refine IsEquivalent.refl.congr_left ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (alpha_one_eq_beta_one hn).symm
  | succ K ih =>
    let k₀ : ℕ := K + 1
    have hk₀ : 1 ≤ k₀ := Nat.succ_pos K
    have hk₁ : 1 ≤ k₀ + 1 := Nat.succ_pos k₀
    let Sβ : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.Icc 1 (n - 1), beta m k₀ * beta (n - m) 1
    have hSβ : Sβ ~[Filter.atTop] (fun n : ℕ ↦ beta n (k₀ + 1)) :=
      isEquivalent_sum_beta_mul_beta_one hk₀
    suffices hdiff : (fun n : ℕ ↦ alpha n (k₀ + 1) - Sβ n) =o[Filter.atTop]
        (fun n : ℕ ↦ beta n (k₀ + 1)) by
      have hsum := hdiff.add_isEquivalent hSβ
      refine hsum.congr_left ?_
      exact Eventually.of_forall fun n ↦ sub_add_cancel (alpha n (k₀ + 1)) (Sβ n)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hSβ_le : ∀ᶠ n : ℕ in Filter.atTop, Sβ n ≤ 2 * beta n (k₀ + 1) := by
      have ho := (Asymptotics.isLittleO_iff.mp hSβ.isLittleO) one_pos
      filter_upwards [ho, Filter.eventually_ge_atTop 1] with n hn hn1
      have hb_pos : 0 < beta n (k₀ + 1) := beta_pos hn1 hk₁
      simp only [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hb_pos.le, one_mul] at hn
      linarith [(abs_le.mp hn).2]
    have hε : 0 < c / 4 := by linarith
    have hih_o := (Asymptotics.isLittleO_iff.mp ih.isLittleO) hε
    rw [Filter.eventually_atTop] at hih_o
    rcases hih_o with ⟨N₀, hN₀⟩
    let N : ℕ := max N₀ 1
    have hN_ge1 : 1 ≤ N := le_max_right _ _
    have htail_est : ∀ m : ℕ, N ≤ m → |alpha m k₀ - beta m k₀| ≤ (c / 4) * beta m k₀ := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hN_ge1 hm
      have hbm : 0 ≤ beta m (K + 1) := (beta_pos hm1 hk₀).le
      have hspec := hN₀ m (le_trans (le_max_left _ _) hm)
      simp only [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hbm] at hspec
      exact hspec
    let M₀ : ℝ := ∑ m ∈ Finset.Icc 1 (N - 1), |alpha m k₀ - beta m k₀|
    let C₁ : ℝ := (realZeta 2) ^ (k₀ + 1) /
      (Real.Gamma ((k₀ + 1 : ℕ) : ℝ) * realZeta (2 * ((k₀ + 1 : ℕ) : ℝ)))
    have hC₁_pos : 0 < C₁ := by
      have hz2 : 0 < realZeta 2 := realZeta_pos (by norm_num)
      have hgam : 0 < Real.Gamma ((k₀ + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
      have hz2k : 0 < realZeta (2 * ((k₀ + 1 : ℕ) : ℝ)) := by
        refine realZeta_pos ?_
        have hnn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact div_pos (pow_pos hz2 _) (mul_pos hgam hz2k)
    have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
        M₀ * (1 + Real.log (n : ℝ)) ≤ (c / 2) * (C₁ * (n : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ ↦ M₀ * ((1 + Real.log (n : ℝ)) / (n : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa using tendsto_one_add_log_div_atTop.const_mul M₀
      have hev := hlim.eventually (gt_mem_nhds (mul_pos (by linarith : 0 < c / 2) hC₁_pos))
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hn.le hn_pos.le
      have hleft : M₀ * ((1 + Real.log (n : ℝ)) / (n : ℝ)) * (n : ℝ) =
          M₀ * (1 + Real.log (n : ℝ)) := by field_simp
      linarith
    filter_upwards [hSβ_le, hlog_ev, Filter.eventually_ge_atTop (N + 1)] with n hn_Sβ hn_log hn_N
    have hn1 : 1 ≤ n := by omega
    have hb_pos : 0 < beta n (k₀ + 1) := beta_pos hn1 hk₁
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hb_pos.le]
    have hrew : alpha n (k₀ + 1) - Sβ n =
        ∑ m ∈ Finset.Icc 1 (n - 1), (alpha m k₀ - beta m k₀) * beta (n - m) 1 := by
      rw [alpha_succ_eq_sum hk₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [alpha_one_eq_beta_one (by omega : 1 ≤ n - m), sub_mul]
    rw [hrew]
    have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 (N - 1) ∪ Finset.Icc N (n - 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N - 1)) (Finset.Icc N (n - 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    have habs_le :
        |∑ m ∈ Finset.Icc 1 (n - 1), (alpha m k₀ - beta m k₀) * beta (n - m) 1| ≤
          (∑ m ∈ Finset.Icc 1 (N - 1), |alpha m k₀ - beta m k₀| * beta (n - m) 1) +
            (∑ m ∈ Finset.Icc N (n - 1), |alpha m k₀ - beta m k₀| * beta (n - m) 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      rw [hsplit, Finset.sum_union hdisj]
      congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦ ?_ <;>
        (rw [Finset.mem_Icc] at hm;
         rw [abs_mul, abs_of_nonneg (beta_pos (by omega) le_rfl).le])
    have hpart1 :
        ∑ m ∈ Finset.Icc 1 (N - 1), |alpha m k₀ - beta m k₀| * beta (n - m) 1 ≤
          M₀ * (1 + Real.log (n : ℝ)) := by
      rw [show M₀ * (1 + Real.log (n : ℝ)) =
          ∑ m ∈ Finset.Icc 1 (N - 1), |alpha m k₀ - beta m k₀| * (1 + Real.log (n : ℝ)) by
        rw [← Finset.sum_mul]]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hnm1 : 1 ≤ n - m := by omega
      have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
      have hb_le : beta (n - m) 1 ≤ 1 + Real.log (n : ℝ) := by
        calc beta (n - m) 1 = realSigma (-1) (n - m) := beta_one_eq_realSigma_neg_one _
          _ ≤ 1 + Real.log ((n - m : ℕ) : ℝ) := realSigma_neg_one_le hnm1
          _ ≤ 1 + Real.log (n : ℝ) :=
              add_le_add_right (Real.log_le_log (by positivity) hnm_le) 1
      exact mul_le_mul_of_nonneg_left hb_le (abs_nonneg _)
    have hpart2 :
        ∑ m ∈ Finset.Icc N (n - 1), |alpha m k₀ - beta m k₀| * beta (n - m) 1 ≤
          (c / 4) * Sβ n := by
      calc ∑ m ∈ Finset.Icc N (n - 1), |alpha m k₀ - beta m k₀| * beta (n - m) 1
          ≤ ∑ m ∈ Finset.Icc N (n - 1), ((c / 4) * beta m k₀) * beta (n - m) 1 :=
            Finset.sum_le_sum fun m hm ↦ by
              rw [Finset.mem_Icc] at hm
              exact mul_le_mul_of_nonneg_right (htail_est m hm.1)
                (beta_pos (by omega) le_rfl).le
        _ = (c / 4) * ∑ m ∈ Finset.Icc N (n - 1), beta m k₀ * beta (n - m) 1 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        _ ≤ (c / 4) * Sβ n := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; exact ⟨le_trans hN_ge1 hm.1, hm.2⟩)
              (fun m hm _ ↦ by
                rw [Finset.mem_Icc] at hm
                exact mul_nonneg (beta_pos hm.1 hk₀).le (beta_pos (by omega) le_rfl).le)
    have hC₁_n_le : C₁ * (n : ℝ) ≤ beta n (k₀ + 1) := by
      have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ k₀ := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        simpa using pow_le_pow_right₀ hn_ge1 hk₀
      calc C₁ * (n : ℝ) ≤ C₁ * (n : ℝ) ^ k₀ := mul_le_mul_of_nonneg_left hpow_ge hC₁_pos.le
        _ = C₁ * (n : ℝ) ^ ((k₀ + 1) - 1) := by rw [Nat.add_sub_cancel]
        _ ≤ beta n (k₀ + 1) := pow_mul_le_beta hn1 hk₁
    linarith [mul_le_mul_of_nonneg_left hC₁_n_le (by linarith : 0 ≤ c / 2),
      mul_le_mul_of_nonneg_left hn_Sβ (by linarith : 0 ≤ c / 4)]

/-- Asymptotic formula for the normalized d'Arcais coefficients in positive-index divisor-sum form:
for each fixed $k \ge 2$,
$\alpha(n, k) \sim (\zeta(2))^k \sigma_{2k-1}(n) / (\Gamma(k) \zeta(2k) n^k)$ as $n \to \infty$. -/
theorem isEquivalent_alpha {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ alpha n k) ~[Filter.atTop] fun n : ℕ ↦
      (realZeta 2) ^ k * (ArithmeticFunction.sigma (2 * k - 1) n : ℝ) /
        (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)) * (n : ℝ) ^ k) := by
  have hk1 : 1 ≤ k := by omega
  refine (isEquivalent_alpha_beta hk1).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact beta_eq_sigma_pos hn hk1

/-- Asymptotic formula for the normalized d'Arcais coefficients in negative-index divisor-sum form:
for each fixed $k \ge 2$,
$\alpha(n, k) \sim n^{k-1} (\zeta(2))^k \sigma_{-2k+1}(n) / (\Gamma(k) \zeta(2k))$
as $n \to \infty$. -/
theorem isEquivalent_alpha_negSigma {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ alpha n k) ~[Filter.atTop] fun n : ℕ ↦
      (n : ℝ) ^ (k - 1) * (realZeta 2) ^ k * realSigma (-(2 * (k : ℝ)) + 1) n /
        (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ))) :=
  isEquivalent_alpha_beta (by omega : 1 ≤ k)

/-- Asymptotic formula for the scaled d'Arcais numbers $k! \, A(2, n, k) / n!$ as $n \to \infty$
for each fixed $k \ge 2$. -/
theorem isEquivalent_dArcais_ratio {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (k.factorial : ℝ) * (dArcais n k : ℝ) / (n.factorial : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦
        (realZeta 2) ^ k * (ArithmeticFunction.sigma (2 * k - 1) n : ℝ) /
          (Real.Gamma (k : ℝ) * realZeta (2 * (k : ℝ)) * (n : ℝ) ^ k) :=
  (isEquivalent_alpha hk).congr_left (Eventually.of_forall fun n ↦ alpha_def n k)

/-- Benchmark specialization at $k = 2$:
$\alpha(n, 2) \sim \frac{5}{2} \sigma_3(n) / n^2$ as $n \to \infty$. -/
theorem isEquivalent_alpha_two :
    (fun n : ℕ ↦ alpha n 2) ~[Filter.atTop] fun n : ℕ ↦
      (5 : ℝ) / 2 * (ArithmeticFunction.sigma 3 n : ℝ) / (n : ℝ) ^ 2 := by
  refine (isEquivalent_alpha_beta (by decide : 1 ≤ 2)).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact beta_two_eq hn

/-! ### Negative-index divisor-sum ratio and adjacent $\alpha$-ratio asymptotics -/

/-- The second-difference ratio of negative-index divisor sums
$\mathrm{divisorRatio}(k, n) = \sigma_{-2k+1}(n)^2 / (\sigma_{-2k+3}(n) \, \sigma_{-2k-1}(n))$. -/
noncomputable def divisorRatio (k n : ℕ) : ℝ :=
  (realSigma (-(2 * (k : ℝ)) + 1) n) ^ 2 /
    (realSigma (-(2 * (k : ℝ)) + 3) n * realSigma (-(2 * (k : ℝ)) - 1) n)

/-- Definitional unfolding of `divisorRatio`. -/
theorem divisorRatio_def (k n : ℕ) :
    divisorRatio k n =
      (realSigma (-(2 * (k : ℝ)) + 1) n) ^ 2 /
        (realSigma (-(2 * (k : ℝ)) + 3) n * realSigma (-(2 * (k : ℝ)) - 1) n) := by rfl

/-- Vanishing of `divisorRatio k 0` at $n = 0$. -/
@[simp, grind =]
theorem divisorRatio_zero_right (k : ℕ) : divisorRatio k 0 = 0 := by
  simp [divisorRatio_def]

/-- Evaluation `divisorRatio k 1 = 1` at $n = 1$. -/
@[simp, grind =]
theorem divisorRatio_one_right (k : ℕ) : divisorRatio k 1 = 1 := by
  simp [divisorRatio_def]

/-- Strict positivity $0 < \mathrm{divisorRatio}(k, n)$ for $n \ge 1$. -/
theorem divisorRatio_pos {k n : ℕ} (hn : 1 ≤ n) : 0 < divisorRatio k n := by
  rw [divisorRatio_def]
  exact div_pos (pow_pos (realSigma_pos hn _) 2)
    (mul_pos (realSigma_pos hn _) (realSigma_pos hn _))

/-- Nonnegativity $0 \le \mathrm{divisorRatio}(k, n)$ for all $k, n \in \mathbb{N}$. -/
theorem divisorRatio_nonneg (k n : ℕ) : 0 ≤ divisorRatio k n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (divisorRatio_pos (Nat.one_le_iff_ne_zero.mpr hn0)).le

/-- Exact algebraic identity expressing $\beta(n, k)^2 / (\beta(n, k - 1) \beta(n, k + 1))$ in
terms of `divisorRatio k n` for $n \ge 1$ and $k \ge 2$. -/
theorem beta_sq_div_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (beta n k) ^ 2 / (beta n (k - 1) * beta n (k + 1)) =
      ((k : ℝ) / ((k : ℝ) - 1)) *
        (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) /
          (realZeta (2 * (k : ℝ))) ^ 2) *
        divisorRatio k n := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hgam_km1_pos : 0 < Real.Gamma ((k : ℝ) - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgam_km1 : Real.Gamma ((k : ℝ) - 1) ≠ 0 := hgam_km1_pos.ne'
  have hgam_k_eq : Real.Gamma (k : ℝ) = ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) := by
    conv_lhs => rw [show (k : ℝ) = ((k : ℝ) - 1) + 1 by ring]
    exact Real.Gamma_add_one hkm1_ne
  have hgam_kp1_eq : Real.Gamma ((k : ℝ) + 1) = (k : ℝ) * Real.Gamma (k : ℝ) :=
    Real.Gamma_add_one (by linarith : (k : ℝ) ≠ 0)
  have hcast_km1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hcast_kp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have hz2_ne : realZeta 2 ≠ 0 := realZeta_ne_zero (by norm_num)
  have hz2k_ne : realZeta (2 * (k : ℝ)) ≠ 0 := realZeta_ne_zero (by linarith)
  have hz2km2_ne : realZeta (2 * (k : ℝ) - 2) ≠ 0 := realZeta_ne_zero (by linarith)
  have hz2kp2_ne : realZeta (2 * (k : ℝ) + 2) ≠ 0 := realZeta_ne_zero (by linarith)
  have hsig_p3_ne : realSigma (-(2 * (k : ℝ)) + 3) n ≠ 0 := (realSigma_pos hn _).ne'
  have hsig_m1_ne : realSigma (-(2 * (k : ℝ)) - 1) n ≠ 0 := (realSigma_pos hn _).ne'
  have hpow_n_eq : ((n : ℝ) ^ (k - 1)) ^ 2 = (n : ℝ) ^ (k - 1 - 1) * (n : ℝ) ^ k := by
    rw [← pow_mul, ← pow_add, show (k - 1) * 2 = k - 1 - 1 + k by omega]
  have hpow_z_eq : ((realZeta 2) ^ k) ^ 2 = (realZeta 2) ^ (k - 1) * (realZeta 2) ^ (k + 1) := by
    rw [← pow_mul, ← pow_add, show k * 2 = k - 1 + (k + 1) by omega]
  have hpow_n_ne : (n : ℝ) ^ (k - 1 - 1) * (n : ℝ) ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hn_pos.ne') (pow_ne_zero _ hn_pos.ne')
  have hpow_z_ne : (realZeta 2) ^ (k - 1) * (realZeta 2) ^ (k + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hz2_ne) (pow_ne_zero _ hz2_ne)
  rw [beta_def n k, beta_def n (k - 1), beta_def n (k + 1), divisorRatio_def]
  rw [Nat.add_sub_cancel, hcast_km1, hcast_kp1,
    show 2 * ((k : ℝ) - 1) = 2 * (k : ℝ) - 2 by ring,
    show 2 * ((k : ℝ) + 1) = 2 * (k : ℝ) + 2 by ring,
    show -(2 * (k : ℝ) - 2) + 1 = -(2 * (k : ℝ)) + 3 by ring,
    show -(2 * (k : ℝ) + 2) + 1 = -(2 * (k : ℝ)) - 1 by ring,
    hgam_kp1_eq, hgam_k_eq]
  rw [div_pow, mul_pow, mul_pow, hpow_n_eq, hpow_z_eq]
  field_simp [hkm1_ne, hgam_km1, hz2k_ne, hz2km2_ne, hz2kp2_ne, hsig_p3_ne, hsig_m1_ne,
    hpow_n_ne, hpow_z_ne]

/-- Asymptotic equivalence for the log-concavity ratio
$\alpha(n, k)^2 / (\alpha(n, k-1) \alpha(n, k+1))$ as $n \to \infty$ for each fixed $k \ge 2$. -/
theorem isEquivalent_alpha_sq_div {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) ~[Filter.atTop]
      fun n : ℕ ↦
        ((k : ℝ) / ((k : ℝ) - 1)) *
          (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) /
            (realZeta (2 * (k : ℝ))) ^ 2) *
          divisorRatio k n := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have hkp1 : 1 ≤ k + 1 := by omega
  have hcomb : (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) ~[Filter.atTop]
      fun n : ℕ ↦ (beta n k) ^ 2 / (beta n (k - 1) * beta n (k + 1)) :=
    ((isEquivalent_alpha_beta hk1).pow 2).div
      ((isEquivalent_alpha_beta hkm1).mul (isEquivalent_alpha_beta hkp1))
  refine hcomb.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact beta_sq_div_eq hk hn

/-! ### Prime-factorization decomposition of `divisorRatio` -/

private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs_le := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))
    have hs0 : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hag hs_le hs0 (le_trans ha0 hag)

private lemma prod_le_one_of_nonneg {s : Finset ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hf1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 :=
  (prod_le_prod_of_nonneg hf0 hf1).trans_eq Finset.prod_const_one

private lemma one_le_prod_of_one_le {s : Finset ℕ} {f : ℕ → ℝ}
    (hf1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  simpa using prod_le_prod_of_nonneg (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hf1

private theorem realSigma_prod_prime_pow (d : ℝ) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (e : ℕ → ℕ) :
    realSigma d (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, realSigma d (p ^ e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq ↦
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp_prime (hs_prime q hq)).mpr
          fun heq ↦ hp (heq ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, realSigma_mul_of_coprime hcop d, ih hs_prime]

/-- Prime-power product formula for $\sigma_d(n)$ at $n \ge 1$ and $d \ne 0$:
$\sigma_d(n) = \prod_{p \mid n} (1 - p^{d(a_p + 1)}) / (1 - p^d)$. -/
theorem realSigma_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : d ≠ 0) :
    realSigma d n =
      ∏ p ∈ n.primeFactors,
        (1 - (p : ℝ) ^ (d * ((n.factorization p : ℝ) + 1))) / (1 - (p : ℝ) ^ d) := by
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
  rw [realSigma_prod_prime_pow d (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) n.factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [realSigma_prime_pow (Nat.prime_of_mem_primeFactors hp) (n.factorization p) hd,
    ← neg_div_neg_eq]
  congr 1 <;> ring

/-- The exponent-independent prime Euler-factor product $A_k(n)$ of `divisorRatio k n`:
$A_k(n) = \prod_{p \mid n} \frac{(1 - p^{-(2k+1)})(1 - p^{-(2k-3)})}{(1 - p^{-(2k-1)})^2}$. -/
noncomputable def divisorFactorA (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors,
    (1 - (p : ℝ) ^ (-(2 * (k : ℝ) + 1))) * (1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 3))) /
      (1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 1))) ^ 2

/-- Definitional unfolding of `divisorFactorA`. -/
theorem divisorFactorA_def (k n : ℕ) :
    divisorFactorA k n =
      ∏ p ∈ n.primeFactors,
        (1 - (p : ℝ) ^ (-(2 * (k : ℝ) + 1))) * (1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 3))) /
          (1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 1))) ^ 2 := by rfl

/-- The valuation-dependent prime-power factor $B_k(n)$ of `divisorRatio k n`:
$B_k(n) = \prod_{p \mid n}
  \frac{(1 - p^{(-2k+1)(a_p+1)})^2}{(1 - p^{(-2k-1)(a_p+1)})(1 - p^{(-2k+3)(a_p+1)})}$. -/
noncomputable def divisorFactorB (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors,
    (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((n.factorization p : ℝ) + 1))) ^ 2 /
      ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((n.factorization p : ℝ) + 1))) *
        (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((n.factorization p : ℝ) + 1))))

/-- Definitional unfolding of `divisorFactorB`. -/
theorem divisorFactorB_def (k n : ℕ) :
    divisorFactorB k n =
      ∏ p ∈ n.primeFactors,
        (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((n.factorization p : ℝ) + 1))) ^ 2 /
          ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((n.factorization p : ℝ) + 1))) *
            (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((n.factorization p : ℝ) + 1)))) := by rfl

private lemma rpow_neg_lt_one_of_prime {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : s < 0) :
    (p : ℝ) ^ s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) hs

private lemma one_sub_rpow_pos_of_prime {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : s < 0) :
    0 < 1 - (p : ℝ) ^ s :=
  sub_pos.mpr (rpow_neg_lt_one_of_prime hp hs)

private lemma one_sub_mul_lt_sq {w v : ℝ} (hw : 0 < w) (hv : 1 < v) :
    (1 - w / v) * (1 - w * v) < (1 - w) ^ 2 := by
  have hv0 : 0 < v := by linarith
  have hdiff : (1 - w) ^ 2 - (1 - w / v) * (1 - w * v) = w * (v - 1) ^ 2 / v := by
    field_simp; ring
  have hv1 : 0 < v - 1 := by linarith
  have hpos : 0 < w * (v - 1) ^ 2 / v := by positivity
  linarith

/-- Prime-factorization decomposition $\mathrm{divisorRatio}(k, n) = A_k(n) B_k(n)$ for $k \ge 2$
and $n \ge 1$. -/
theorem divisorRatio_eq_mul_factors {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    divisorRatio k n = divisorFactorA k n * divisorFactorB k n := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd0 : -(2 * (k : ℝ)) + 1 ≠ 0 := by linarith
  have hd_p3 : -(2 * (k : ℝ)) + 3 ≠ 0 := by linarith
  have hd_m1 : -(2 * (k : ℝ)) - 1 ≠ 0 := by linarith
  rw [divisorRatio_def, realSigma_eq_prod_primeFactors hn hd0,
    realSigma_eq_prod_primeFactors hn hd_p3, realSigma_eq_prod_primeFactors hn hd_m1,
    divisorFactorA_def, divisorFactorB_def, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have ha_pos : 0 < (n.factorization p : ℝ) + 1 := by positivity
  have he4 : (-(2 * (k : ℝ)) + 3) * ((n.factorization p : ℝ) + 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) ha_pos
  have he5 : (-(2 * (k : ℝ)) - 1) * ((n.factorization p : ℝ) + 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) ha_pos
  have h1 : 1 - (p : ℝ) ^ (-(2 * (k : ℝ)) + 1) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime (by linarith)).ne'
  have h2 : 1 - (p : ℝ) ^ (-(2 * (k : ℝ)) + 3) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime (by linarith)).ne'
  have h3 : 1 - (p : ℝ) ^ (-(2 * (k : ℝ)) - 1) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime (by linarith)).ne'
  have h4 : 1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((n.factorization p : ℝ) + 1)) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime he4).ne'
  have h5 : 1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((n.factorization p : ℝ) + 1)) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime he5).ne'
  rw [show -(2 * (k : ℝ) + 1) = -(2 * (k : ℝ)) - 1 by ring,
    show -(2 * (k : ℝ) - 3) = -(2 * (k : ℝ)) + 3 by ring,
    show -(2 * (k : ℝ) - 1) = -(2 * (k : ℝ)) + 1 by ring]
  field_simp [h1, h2, h3, h4, h5]

private lemma one_lt_factorB_term {k p a : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    1 < (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((a : ℝ) + 1))) ^ 2 /
      ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((a : ℝ) + 1))) *
        (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((a : ℝ) + 1)))) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have ha_pos : 0 < (a : ℝ) + 1 := by positivity
  let w : ℝ := (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((a : ℝ) + 1))
  let v : ℝ := (p : ℝ) ^ (2 * ((a : ℝ) + 1))
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hp_pos _
  have hv_gt1 : 1 < v := Real.one_lt_rpow hp_gt1 (by positivity)
  have hw_div : (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((a : ℝ) + 1)) = w / v := by
    dsimp only [w, v]
    rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1; ring
  have hw_mul : (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((a : ℝ) + 1)) = w * v := by
    dsimp only [w, v]; rw [← Real.rpow_add hp_pos]; congr 1; ring
  have he_m1 : (-(2 * (k : ℝ)) - 1) * ((a : ℝ) + 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) ha_pos
  have he_p3 : (-(2 * (k : ℝ)) + 3) * ((a : ℝ) + 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) ha_pos
  have hden_pos : 0 < (1 - w / v) * (1 - w * v) := by
    rw [← hw_div, ← hw_mul]
    exact mul_pos (one_sub_rpow_pos_of_prime hp he_m1) (one_sub_rpow_pos_of_prime hp he_p3)
  rw [hw_div, hw_mul, one_lt_div hden_pos]
  exact one_sub_mul_lt_sq hw_pos hv_gt1

/-- Strict lower bound $1 < B_k(n)$ for $k \ge 2$ and $n \ge 2$. -/
theorem one_lt_divisorFactorB {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    1 < divisorFactorB k n := by
  rw [divisorFactorB_def]
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hn
  rw [← Finset.mul_prod_erase n.primeFactors _ hp₀]
  have hp₀_lt := one_lt_factorB_term (a := n.factorization p₀) hk
    (Nat.prime_of_mem_primeFactors hp₀)
  have hrest : 1 ≤ ∏ p ∈ n.primeFactors.erase p₀,
      (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((n.factorization p : ℝ) + 1))) ^ 2 /
        ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((n.factorization p : ℝ) + 1))) *
          (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((n.factorization p : ℝ) + 1)))) :=
    one_le_prod_of_one_le fun p hp ↦
      (one_lt_factorB_term hk
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).le
  nlinarith

/-- Lower bound $1 \le B_k(n)$ for $k \ge 2$ and $n \ge 1$. -/
theorem one_le_divisorFactorB {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    1 ≤ divisorFactorB k n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [divisorFactorB_def]
  · exact (one_lt_divisorFactorB hk hn2).le

/-! ### Euler-product lower bound for `divisorRatio` ($k \ge 3$) -/

private noncomputable def eulerFactor (k p : ℕ) : ℝ :=
  (1 - (p : ℝ) ^ (-(2 * (k : ℝ) + 1))) * (1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 3))) /
    (1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 1))) ^ 2

private lemma eulerFactor_pos {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    0 < eulerFactor k p := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [eulerFactor]
  exact div_pos
    (mul_pos (one_sub_rpow_pos_of_prime hp (by linarith))
      (one_sub_rpow_pos_of_prime hp (by linarith)))
    (pow_pos (one_sub_rpow_pos_of_prime hp (by linarith)) 2)

private lemma eulerFactor_lt_one {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    eulerFactor k p < 1 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  let w : ℝ := (p : ℝ) ^ (-(2 * (k : ℝ) - 1))
  let v : ℝ := (p : ℝ) ^ (2 : ℝ)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hp_pos _
  have hv_gt1 : 1 < v := Real.one_lt_rpow hp_gt1 (by norm_num)
  have hw_div : (p : ℝ) ^ (-(2 * (k : ℝ) + 1)) = w / v := by
    dsimp only [w, v]
    rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1; ring
  have hw_mul : (p : ℝ) ^ (-(2 * (k : ℝ) - 3)) = w * v := by
    dsimp only [w, v]; rw [← Real.rpow_add hp_pos]; congr 1; ring
  have hden_pos : 0 < (1 - w) ^ 2 :=
    pow_pos (one_sub_rpow_pos_of_prime hp (by linarith)) 2
  rw [eulerFactor, hw_div, hw_mul, div_lt_one hden_pos]
  exact one_sub_mul_lt_sq hw_pos hv_gt1

/-- Real Euler-product convergence along `Nat.primesBelow`: for $1 < s$,
$\prod_{p < m} (1 - p^{-s})^{-1} \to \zeta(s)$ as $m \to \infty$. -/
theorem tendsto_prod_primesBelow_realZeta {s : ℝ} (hs : 1 < s) :
    Tendsto (fun m : ℕ ↦ ∏ p ∈ Nat.primesBelow m, (1 - (p : ℝ) ^ (-s))⁻¹)
      Filter.atTop (𝓝 (realZeta s)) := by
  have hs_re : 1 < ((s : ℂ)).re := by simpa using hs
  have hc := riemannZeta_eulerProduct hs_re
  rw [← ofReal_realZeta hs] at hc
  have hcast : (fun m : ℕ ↦ ∏ p ∈ Nat.primesBelow m, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) =
      fun m : ℕ ↦ ((∏ p ∈ Nat.primesBelow m, (1 - (p : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
    ext m
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp_nn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.ofReal_neg, Complex.ofReal_cpow hp_nn, Complex.ofReal_natCast]
  rw [hcast] at hc
  have hre := (Complex.continuous_re.tendsto (realZeta s : ℂ)).comp hc
  rw [Complex.ofReal_re] at hre
  exact hre.congr fun _ ↦ Complex.ofReal_re _

private lemma tendsto_prod_primesBelow_eulerFactor {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun m : ℕ ↦ ∏ p ∈ Nat.primesBelow m, eulerFactor k p) Filter.atTop
      (𝓝 ((realZeta (2 * (k : ℝ) - 1)) ^ 2 /
        (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1)))) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1 : 1 < 2 * (k : ℝ) - 1 := by linarith
  have hs3 : 1 < 2 * (k : ℝ) - 3 := by linarith
  have hsp1 : 1 < 2 * (k : ℝ) + 1 := by linarith
  have hlim1 := tendsto_prod_primesBelow_realZeta hs1
  have hlim3 := tendsto_prod_primesBelow_realZeta hs3
  have hlimp1 := tendsto_prod_primesBelow_realZeta hsp1
  have hden_ne : realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (realZeta_ne_zero hs3) (realZeta_ne_zero hsp1)
  have hcomb := (hlim1.pow 2).div (hlim3.mul hlimp1) hden_ne
  refine hcomb.congr fun m ↦ ?_
  simp only [Pi.div_apply]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
  have h1 : 1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 1)) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime (by linarith)).ne'
  have h3 : 1 - (p : ℝ) ^ (-(2 * (k : ℝ) - 3)) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime (by linarith)).ne'
  have hp1 : 1 - (p : ℝ) ^ (-(2 * (k : ℝ) + 1)) ≠ 0 :=
    (one_sub_rpow_pos_of_prime hp_prime (by linarith)).ne'
  rw [eulerFactor]
  field_simp [h1, h3, hp1]

private lemma prod_le_of_subset_of_le_one {s t : Finset ℕ} {f : ℕ → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ x ∈ t \ s, 0 ≤ f x) (hf1 : ∀ x ∈ t \ s, f x ≤ 1)
    (hs0 : 0 ≤ ∏ x ∈ s, f x) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  classical
  rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
  calc (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x)
      ≤ 1 * (∏ x ∈ s, f x) := mul_le_mul_of_nonneg_right (prod_le_one_of_nonneg hf0 hf1) hs0
    _ = ∏ x ∈ s, f x := one_mul _

/-- Strict Euler-product lower bound for `divisorRatio k n`: for every $k \ge 3$ and $n \ge 1$,
$\zeta(2k - 1)^2 / (\zeta(2k - 3) \zeta(2k + 1)) < \mathrm{divisorRatio}(k, n)$. -/
theorem zetaRatio_lt_divisorRatio {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (realZeta (2 * (k : ℝ) - 1)) ^ 2 /
      (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1)) <
      divisorRatio k n := by
  classical
  have hk2 : 2 ≤ k := by omega
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (n + 1)
  have hsub_n : n.primeFactors ⊆ Nat.primesBelow (q + 1) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.mem_primesBelow.mpr ⟨by omega, hp_prime⟩
  have hq_mem : q ∈ Nat.primesBelow (q + 1) \ n.primeFactors := by
    rw [Finset.mem_sdiff]
    refine ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_self q, hq_prime⟩, fun hq_pf ↦ ?_⟩
    have := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hq_pf)
    omega
  have hs_pos : 0 < ∏ p ∈ n.primeFactors, eulerFactor k p :=
    Finset.prod_pos fun p hp ↦ eulerFactor_pos hk2 (Nat.prime_of_mem_primeFactors hp)
  have hstrict_sub :
      ∏ p ∈ Nat.primesBelow (q + 1), eulerFactor k p < divisorFactorA k n := by
    change ∏ p ∈ Nat.primesBelow (q + 1), eulerFactor k p <
      ∏ p ∈ n.primeFactors, eulerFactor k p
    rw [← Finset.sdiff_union_of_subset hsub_n, Finset.prod_union Finset.sdiff_disjoint,
      ← Finset.mul_prod_erase (Nat.primesBelow (q + 1) \ n.primeFactors) _ hq_mem]
    have herase_le : ∏ p ∈ (Nat.primesBelow (q + 1) \ n.primeFactors).erase q, eulerFactor k p ≤
        1 :=
      prod_le_one_of_nonneg
        (fun p hp ↦ (eulerFactor_pos hk2
          (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1)).le)
        (fun p hp ↦ (eulerFactor_lt_one hk2
          (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1)).le)
    have hq_pos : 0 < eulerFactor k q := eulerFactor_pos hk2 hq_prime
    have hq_lt1 : eulerFactor k q < 1 := eulerFactor_lt_one hk2 hq_prime
    have hdiff_lt1 : eulerFactor k q *
        (∏ p ∈ (Nat.primesBelow (q + 1) \ n.primeFactors).erase q, eulerFactor k p) < 1 :=
      calc eulerFactor k q * _ ≤ eulerFactor k q * 1 :=
            mul_le_mul_of_nonneg_left herase_le hq_pos.le
        _ = eulerFactor k q := mul_one _
        _ < 1 := hq_lt1
    calc (eulerFactor k q *
            ∏ p ∈ (Nat.primesBelow (q + 1) \ n.primeFactors).erase q, eulerFactor k p) *
            ∏ p ∈ n.primeFactors, eulerFactor k p
        < 1 * ∏ p ∈ n.primeFactors, eulerFactor k p :=
          mul_lt_mul_of_pos_right hdiff_lt1 hs_pos
      _ = ∏ p ∈ n.primeFactors, eulerFactor k p := one_mul _
  have hlim_le :
      (realZeta (2 * (k : ℝ) - 1)) ^ 2 /
        (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1)) ≤
        ∏ p ∈ Nat.primesBelow (q + 1), eulerFactor k p := by
    refine le_of_tendsto (tendsto_prod_primesBelow_eulerFactor hk) ?_
    filter_upwards [Filter.eventually_ge_atTop (q + 1)] with m hm
    have hsub_m : Nat.primesBelow (q + 1) ⊆ Nat.primesBelow m := fun p hp ↦ by
      rw [Nat.mem_primesBelow] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 hm, hp.2⟩
    exact prod_le_of_subset_of_le_one hsub_m
      (fun p hp ↦ (eulerFactor_pos hk2
        (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)).le)
      (fun p hp ↦ (eulerFactor_lt_one hk2
        (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)).le)
      (Finset.prod_nonneg fun p hp ↦
        (eulerFactor_pos hk2 (Nat.prime_of_mem_primesBelow hp)).le)
  have hfacA_pos : 0 < divisorFactorA k n := hs_pos
  calc (realZeta (2 * (k : ℝ) - 1)) ^ 2 /
          (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1))
      ≤ ∏ p ∈ Nat.primesBelow (q + 1), eulerFactor k p := hlim_le
    _ < divisorFactorA k n := hstrict_sub
    _ = divisorFactorA k n * 1 := (mul_one _).symm
    _ ≤ divisorFactorA k n * divisorFactorB k n :=
        mul_le_mul_of_nonneg_left (one_le_divisorFactorB hk2 hn) hfacA_pos.le
    _ = divisorRatio k n := (divisorRatio_eq_mul_factors hk2 hn).symm

/-! ### Boundedness, coboundedness, and `Filter.liminf` evaluations for `divisorRatio` -/

/-- Uniform upper bound $\mathrm{divisorRatio}(k, n) \le \zeta(2k - 1)^2$ for $k \ge 2$ and
$n \ge 1$. -/
theorem divisorRatio_le_realZeta_sq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    divisorRatio k n ≤ (realZeta (2 * (k : ℝ) - 1)) ^ 2 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 1 < 2 * (k : ℝ) - 1 := by linarith
  have hnum_le : realSigma (-(2 * (k : ℝ)) + 1) n ≤ realZeta (2 * (k : ℝ) - 1) := by
    rw [show -(2 * (k : ℝ)) + 1 = -(2 * (k : ℝ) - 1) by ring]
    exact realSigma_le_realZeta hs hn
  have hden_ge : 1 ≤ realSigma (-(2 * (k : ℝ)) + 3) n * realSigma (-(2 * (k : ℝ)) - 1) n := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (one_le_realSigma hn _) (one_le_realSigma hn _) zero_le_one
          (realSigma_nonneg _ _)
  rw [divisorRatio_def]
  calc (realSigma (-(2 * (k : ℝ)) + 1) n) ^ 2 /
          (realSigma (-(2 * (k : ℝ)) + 3) n * realSigma (-(2 * (k : ℝ)) - 1) n)
      ≤ (realSigma (-(2 * (k : ℝ)) + 1) n) ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden_ge
    _ = (realSigma (-(2 * (k : ℝ)) + 1) n) ^ 2 := div_one _
    _ ≤ (realZeta (2 * (k : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ (realSigma_nonneg _ _) hnum_le 2

/-- Eventual lower boundedness of `divisorRatio k` along `Filter.atTop`. -/
theorem isBoundedUnder_ge_divisorRatio {k : ℕ} :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (divisorRatio k) :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ divisorRatio_nonneg k n)⟩

/-- Eventual upper boundedness of `divisorRatio k` along `Filter.atTop` for $k \ge 2$. -/
theorem isBoundedUnder_le_divisorRatio {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (divisorRatio k) := by
  refine ⟨(realZeta (2 * (k : ℝ) - 1)) ^ 2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact divisorRatio_le_realZeta_sq hk hn

/-- Coboundedness of `divisorRatio k` with respect to `(· ≥ ·)` along `Filter.atTop` for
$k \ge 2$. -/
theorem isCoboundedUnder_ge_divisorRatio {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (divisorRatio k) :=
  (isBoundedUnder_le_divisorRatio hk).isCobounded_flip

private def primorialPow (m : ℕ) : ℕ := (∏ p ∈ Nat.primesBelow m, p) ^ m

private lemma one_le_primorialPow (m : ℕ) : 1 ≤ primorialPow m := by
  rw [primorialPow]
  exact Nat.one_le_pow m _ (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesBelow hp).pos)

private lemma le_primorialPow {m : ℕ} (hm : 3 ≤ m) : m ≤ primorialPow m := by
  rw [primorialPow]
  have h2_mem : 2 ∈ Nat.primesBelow m := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have h2_le_prod : 2 ≤ ∏ p ∈ Nat.primesBelow m, p := by
    rw [← Finset.mul_prod_erase (Nat.primesBelow m) _ h2_mem]
    have hpos : 1 ≤ ∏ p ∈ (Nat.primesBelow m).erase 2, p :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesBelow (Finset.mem_of_mem_erase hp)).pos
    omega
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2_le_prod m)

private lemma tendsto_primorialPow_atTop :
    Tendsto primorialPow Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_id
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  exact le_primorialPow hm

private lemma factorization_prod_primes_apply {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (q : ℕ) :
    (∏ p ∈ s, p).factorization q = if q ∈ s then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ s, r) ≠ 0 :=
      (Finset.prod_pos fun r hr ↦ (hs_prime r hr).pos).ne'
    rw [Finset.prod_insert hp, Nat.factorization_mul hp_prime.ne_zero hprod_ne,
      Finsupp.add_apply, hp_prime.factorization, Finsupp.single_apply, ih hs_prime]
    by_cases hqp : q = p
    · subst hqp; simp [hp]
    · have hpq : p ≠ q := Ne.symm hqp
      simp [hqp, hpq]

private lemma factorization_primorialPow_apply {m p : ℕ} (hp : p ∈ Nat.primesBelow m) :
    (primorialPow m).factorization p = m := by
  rw [primorialPow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_prod_primes_apply (fun _ hq ↦ Nat.prime_of_mem_primesBelow hq)]
  simp [hp]

private lemma primeFactors_primorialPow {m : ℕ} (hm : 1 ≤ m) :
    (primorialPow m).primeFactors = Nat.primesBelow m := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, primorialPow, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul,
    factorization_prod_primes_apply (fun _ hr ↦ Nat.prime_of_mem_primesBelow hr)]
  by_cases hq : q ∈ Nat.primesBelow m
  · simp [hq]; omega
  · simp [hq]

private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hstep : (1 - (N : ℝ) * x) * (1 - x) ≤ (1 - x) ^ N * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (N : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg x)
    nlinarith

private lemma nat_sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h2m _
      _ = 2 * m ^ 2 := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma tendsto_nat_div_two_pow :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m) Filter.atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))
    (Eventually.of_forall fun m ↦ by positivity)
    ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 4] with m hm
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hpow : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_sq_le_two_pow hm
  calc (m : ℝ) / (2 : ℝ) ^ m ≤ (m : ℝ) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hm_pos.le (by positivity) hpow
    _ = (1 : ℝ) / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma tendsto_divisorFactorB_primorialPow {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ ↦ divisorFactorB k (primorialPow m)) Filter.atTop (𝓝 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  suffices hinv : Tendsto (fun m : ℕ ↦ (divisorFactorB k (primorialPow m))⁻¹)
      Filter.atTop (𝓝 1) by
    simpa using hinv.inv₀ one_ne_zero
  have hlow_lim : Tendsto (fun m : ℕ ↦ 1 - (m : ℝ) / (2 : ℝ) ^ m) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_nat_div_two_pow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [divisorFactorB_def, primeFactors_primorialPow hm, ← Finset.prod_inv_distrib]
    let x : ℝ := ((2 : ℝ) ^ (m + 1))⁻¹
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      dsimp only [x]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        have : 1 ≤ m + 1 := by omega
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
      rw [one_div]
      exact inv_anti₀ (by norm_num) hpow
    have h1x_nn : 0 ≤ 1 - x := by linarith
    have h1x_le1 : 1 - x ≤ 1 := by linarith
    have hterm_ge : ∀ p ∈ Nat.primesBelow m,
        (1 - x) ^ 2 ≤
          (((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) *
              (((primorialPow m).factorization p : ℝ) + 1))) ^ 2) /
            ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) *
                (((primorialPow m).factorization p : ℝ) + 1))) *
              (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) *
                (((primorialPow m).factorization p : ℝ) + 1)))))⁻¹ := by
      intro p hp
      rw [factorization_primorialPow_apply hp, inv_div]
      have hp_prime := Nat.prime_of_mem_primesBelow hp
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_prime.two_le
      have hp_pos : 0 < (p : ℝ) := by linarith
      have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
      have hexp_num : (-(2 * (k : ℝ)) + 1) * ((m : ℝ) + 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hm1_pos
      have hbase_pos : 0 < 1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((m : ℝ) + 1)) :=
        one_sub_rpow_pos_of_prime hp_prime hexp_num
      have hnum_le1 : (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((m : ℝ) + 1))) ^ 2 ≤ 1 := by
        have hlt1 : 1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((m : ℝ) + 1)) ≤ 1 := by
          linarith [Real.rpow_pos_of_pos hp_pos ((-(2 * (k : ℝ)) + 1) * ((m : ℝ) + 1))]
        nlinarith
      have hnum_pos : 0 < (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) * ((m : ℝ) + 1))) ^ 2 :=
        pow_pos hbase_pos 2
      have hrpow_le_x : ∀ c : ℝ, c ≤ -1 → (p : ℝ) ^ (c * ((m : ℝ) + 1)) ≤ x := by
        intro c hc
        have hexp_le : c * ((m : ℝ) + 1) ≤ -((m : ℝ) + 1) := by nlinarith
        calc (p : ℝ) ^ (c * ((m : ℝ) + 1))
            ≤ (p : ℝ) ^ (-((m : ℝ) + 1)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
          _ = ((p : ℝ) ^ ((m : ℝ) + 1))⁻¹ := Real.rpow_neg hp_pos.le _
          _ ≤ ((2 : ℝ) ^ ((m : ℝ) + 1))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hp_ge2 hm1_pos.le)
          _ = x := by
              dsimp only [x]
              congr 1
              rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      have hf1 : 1 - x ≤ 1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((m : ℝ) + 1)) :=
        sub_le_sub_left (hrpow_le_x _ (by linarith)) 1
      have hf2 : 1 - x ≤ 1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((m : ℝ) + 1)) :=
        sub_le_sub_left (hrpow_le_x _ (by linarith)) 1
      have hmul_ge : (1 - x) ^ 2 ≤
          (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((m : ℝ) + 1))) *
            (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((m : ℝ) + 1))) := by
        rw [sq]
        exact mul_le_mul hf1 hf2 h1x_nn (by linarith)
      calc (1 - x) ^ 2 ≤ (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((m : ℝ) + 1))) *
              (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((m : ℝ) + 1))) := hmul_ge
        _ = ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) * ((m : ℝ) + 1))) *
              (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) * ((m : ℝ) + 1)))) / 1 := (div_one _).symm
        _ ≤ _ := div_le_div_of_nonneg_left (by linarith [sq_nonneg (1 - x)]) hnum_pos hnum_le1
    have hcard_le : (Nat.primesBelow m).card ≤ m := by
      calc (Nat.primesBelow m).card ≤ (Finset.range m).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := Finset.card_range m
    have hprod_ge : ((1 - x) ^ 2) ^ (Nat.primesBelow m).card ≤
        ∏ p ∈ Nat.primesBelow m,
          (((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 1) *
              (((primorialPow m).factorization p : ℝ) + 1))) ^ 2) /
            ((1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) - 1) *
                (((primorialPow m).factorization p : ℝ) + 1))) *
              (1 - (p : ℝ) ^ ((-(2 * (k : ℝ)) + 3) *
                (((primorialPow m).factorization p : ℝ) + 1)))))⁻¹ := by
      rw [← Finset.prod_const]
      exact prod_le_prod_of_nonneg (fun _ _ ↦ sq_nonneg _) hterm_ge
    have hpow_ge : (1 - x) ^ (2 * m) ≤ ((1 - x) ^ 2) ^ (Nat.primesBelow m).card := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one h1x_nn h1x_le1 (by omega)
    have hbern : 1 - (m : ℝ) / (2 : ℝ) ^ m ≤ (1 - x) ^ (2 * m) := by
      have hb := one_sub_mul_le_pow (by linarith : x ≤ 1) (2 * m)
      have hmx : ((2 * m : ℕ) : ℝ) * x = (m : ℝ) / (2 : ℝ) ^ m := by
        dsimp only [x]
        rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ (2 : ℝ) m]
        field_simp
      rwa [hmx] at hb
    exact hbern.trans (hpow_ge.trans hprod_ge)
  · exact Eventually.of_forall fun m ↦
      inv_le_one_of_one_le₀ (one_le_divisorFactorB hk (one_le_primorialPow m))

private lemma liminf_eq_of_eventually_ge_of_subseq {u : ℕ → ℝ} {L : ℝ}
    (hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u)
    (hc : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u)
    (hge : ∀ᶠ n : ℕ in Filter.atTop, L ≤ u n)
    {φ : ℕ → ℕ} (hφ_top : Tendsto φ Filter.atTop Filter.atTop)
    (hφ_lim : Tendsto (fun m : ℕ ↦ u (φ m)) Filter.atTop (𝓝 L)) :
    Filter.liminf u Filter.atTop = L := by
  refine le_antisymm ?_ (le_liminf_of_le hc hge)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine liminf_le_of_frequently_le ?_ hb
  rw [Filter.frequently_atTop]
  intro N
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop, N ≤ φ m :=
    hφ_top.eventually (Filter.eventually_ge_atTop N)
  have hev2 : ∀ᶠ m : ℕ in Filter.atTop, u (φ m) < L + ε :=
    hφ_lim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  exact ⟨φ m, hm1, hm2.le⟩

/-- Exact limit inferior evaluation of `divisorRatio k` for $k \ge 3$:
$\liminf_{n \to \infty} \mathrm{divisorRatio}(k, n) =
  \zeta(2k - 1)^2 / (\zeta(2k - 3) \zeta(2k + 1))$. -/
theorem liminf_divisorRatio {k : ℕ} (hk : 3 ≤ k) :
    Filter.liminf (divisorRatio k) Filter.atTop =
      (realZeta (2 * (k : ℝ) - 1)) ^ 2 /
        (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1)) := by
  have hk2 : 2 ≤ k := by omega
  let L : ℝ := (realZeta (2 * (k : ℝ) - 1)) ^ 2 /
    (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1))
  refine liminf_eq_of_eventually_ge_of_subseq
    isBoundedUnder_ge_divisorRatio
    (isCoboundedUnder_ge_divisorRatio hk2)
    ?_
    tendsto_primorialPow_atTop
    ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (zetaRatio_lt_divisorRatio hk hn).le
  · have hA : Tendsto (fun m : ℕ ↦ divisorFactorA k (primorialPow m)) Filter.atTop (𝓝 L) := by
      refine (tendsto_prod_primesBelow_eulerFactor hk).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      rw [divisorFactorA_def, primeFactors_primorialPow hm]
      rfl
    have hB := tendsto_divisorFactorB_primorialPow hk2
    have hmul : Tendsto (fun m : ℕ ↦ divisorFactorA k (primorialPow m) *
        divisorFactorB k (primorialPow m)) Filter.atTop (𝓝 L) := by
      simpa using hA.mul hB
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m _
    exact (divisorRatio_eq_mul_factors hk2 (one_le_primorialPow m)).symm

/-- Exact limit inferior evaluation of `divisorRatio 2`:
$\liminf_{n \to \infty} \mathrm{divisorRatio}(2, n) = 0$. -/
theorem liminf_divisorRatio_two :
    Filter.liminf (divisorRatio 2) Filter.atTop = 0 := by
  have hfac_top : Tendsto (fun m : ℕ ↦ (m + 1).factorial) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun m ↦ ?_) (tendsto_add_atTop_nat 1)
    exact Nat.self_le_factorial (m + 1)
  refine liminf_eq_of_eventually_ge_of_subseq
    isBoundedUnder_ge_divisorRatio
    (isCoboundedUnder_ge_divisorRatio (by decide : 2 ≤ 2))
    (Eventually.of_forall fun n ↦ divisorRatio_nonneg 2 n)
    hfac_top
    ?_
  have hlog_inv : Tendsto (fun m : ℕ ↦ (realZeta 3) ^ 2 / Real.log ((m + 2 : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun m : ℕ ↦ Real.log ((m + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    exact tendsto_const_nhds.div_atTop hlog_top
  refine squeeze_zero'
    (Eventually.of_forall fun m ↦ divisorRatio_nonneg 2 (m + 1).factorial)
    ?_
    hlog_inv
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  have hn1 : 1 ≤ (m + 1).factorial := Nat.factorial_pos (m + 1)
  have hsub_div : Finset.Icc 1 (m + 1) ⊆ ((m + 1).factorial).divisors := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd.1 hd.2, (Nat.factorial_pos _).ne'⟩
  have hsig1_ge : Real.log ((m + 2 : ℕ) : ℝ) ≤ realSigma (-1) (m + 1).factorial := by
    have hlog_h : Real.log ((m + 2 : ℕ) : ℝ) ≤ (harmonic (m + 1) : ℝ) := by
      simpa only [Nat.add_assoc] using log_add_one_le_harmonic (m + 1)
    have hh_sum : (harmonic (m + 1) : ℝ) = ∑ d ∈ Finset.Icc 1 (m + 1), (d : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [Rat.cast_inv, Rat.cast_natCast]
    calc Real.log ((m + 2 : ℕ) : ℝ)
        ≤ (harmonic (m + 1) : ℝ) := hlog_h
      _ = ∑ d ∈ Finset.Icc 1 (m + 1), (d : ℝ)⁻¹ := hh_sum
      _ ≤ ∑ d ∈ ((m + 1).factorial).divisors, (d : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ ↦ by positivity
      _ = realSigma (-1) (m + 1).factorial := by
          simp_rw [realSigma_neg_one_eq_sum_inv, one_div]
  have hlog_pos : 0 < Real.log ((m + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m + 2 by omega))
  have hnum_le : (realSigma (-3) (m + 1).factorial) ^ 2 ≤ (realZeta 3) ^ 2 :=
    pow_le_pow_left₀ (realSigma_nonneg _ _)
      (realSigma_le_realZeta (by norm_num : (1 : ℝ) < 3) hn1) 2
  have hden_ge : Real.log ((m + 2 : ℕ) : ℝ) ≤
      realSigma (-1) (m + 1).factorial * realSigma (-5) (m + 1).factorial := by
    calc Real.log ((m + 2 : ℕ) : ℝ) = Real.log ((m + 2 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hsig1_ge (one_le_realSigma hn1 (-5)) zero_le_one
          (realSigma_nonneg _ _)
  rw [divisorRatio_def,
    show -(2 * ((2 : ℕ) : ℝ)) + 1 = (-3 : ℝ) by norm_num,
    show -(2 * ((2 : ℕ) : ℝ)) + 3 = (-1 : ℝ) by norm_num,
    show -(2 * ((2 : ℕ) : ℝ)) - 1 = (-5 : ℝ) by norm_num]
  calc (realSigma (-3) (m + 1).factorial) ^ 2 /
          (realSigma (-1) (m + 1).factorial * realSigma (-5) (m + 1).factorial)
      ≤ (realZeta 3) ^ 2 /
          (realSigma (-1) (m + 1).factorial * realSigma (-5) (m + 1).factorial) :=
        div_le_div_of_nonneg_right hnum_le
          (mul_nonneg (realSigma_nonneg _ _) (realSigma_nonneg _ _))
    _ ≤ (realZeta 3) ^ 2 / Real.log ((m + 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hlog_pos hden_ge

end Papers.arxiv_2601_18599
