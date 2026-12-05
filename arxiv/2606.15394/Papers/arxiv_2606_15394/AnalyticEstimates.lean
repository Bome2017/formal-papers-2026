module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, with an
   appendix by Ken Ono, "Dominant Zeros of Nekrasov--Okounkov Polynomials", arXiv:2606.15394,
   https://arxiv.org/abs/2606.15394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15394.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Analytic Estimates for the Alternating Divisor-Sum Generating Function

This module establishes the convergence, holomorphic extension, tail estimates
(`lem:tail-estimates`), derivative bounds (`lem:derivative-bounds`), and circle lower bound
(`lem:boundary`) for the alternating divisor-sum series
$S(t) = \sum_{m \ge 0} \sigma(m + 1)(-t)^m$ from Appendix A (`a:positiv`) of Heim, Neuhauser,
and Ono, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_15394.divisorAltComplex`, `divisorAltReal`, `divisorAltTrunc`:
  the complex series $S(t)$, its real restriction, and its $K$-th truncation $S_K(t)$.
* `Papers.arxiv_2606_15394.tailMajorant`, `tailMajorantDeriv`: closed-form majorants
  $\Psi_K(\vartheta)$ and $\Psi_K'(\vartheta)$ and Lemma `lem:tail-estimates`.
* `Papers.arxiv_2606_15394.norm_deriv_divisorAltTrunc_le`,
  `norm_deriv_divisorAltComplex_le`, `norm_iteratedDeriv_two_divisorAltTrunc_le`,
  `norm_iteratedDeriv_two_divisorAltComplex_le`: Lemma `lem:derivative-bounds`.
* `Papers.arxiv_2606_15394.precondW`, `norm_divisorAltComplex_gt_on_sphere`:
  exact rational degree-7 preconditioner $W_8(t)$ and Lemma `lem:boundary`
  ($|S(t)| > 2 / 55$ on $|t| = 1 / 2$).

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Appendix A `a:positiv`, Lemmas `lem:tail-estimates`,
  `lem:derivative-bounds`, `lem:boundary`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open Complex Filter Metric Set Topology
open scoped ArithmeticFunction ENNReal NNReal

/-! ### Series, truncations, divisor bound, and tail majorants -/

/-- The alternating divisor-sum generating function
$S(t) = \sum_{m=0}^{\infty} \sigma(m + 1) (-t)^m$ on $\mathbb{C}$. -/
noncomputable def divisorAltComplex (t : ℂ) : ℂ :=
  ∑' m : ℕ, (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m

theorem divisorAltComplex_def :
    divisorAltComplex = fun t : ℂ ↦
      ∑' m : ℕ, (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m := by
  rfl

theorem divisorAltComplex_apply (t : ℂ) :
    divisorAltComplex t =
      ∑' m : ℕ, (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m := by
  rfl

@[simp]
theorem divisorAltComplex_zero : divisorAltComplex 0 = 1 := by
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  rw [divisorAltComplex_apply, tsum_eq_single 0]
  · simp [hsig1]
  · intro m hm
    simp [hm]

/-- Real restriction $t \mapsto \mathrm{Re}\, S(t)$ on $\mathbb{R}$. -/
noncomputable def divisorAltReal (t : ℝ) : ℝ :=
  (divisorAltComplex (t : ℂ)).re

theorem divisorAltReal_def :
    divisorAltReal = fun t : ℝ ↦ (divisorAltComplex (t : ℂ)).re := by
  rfl

@[simp]
theorem divisorAltReal_apply (t : ℝ) :
    divisorAltReal t = (divisorAltComplex (t : ℂ)).re := by
  rfl

theorem divisorAltComplex_im_ofReal (t : ℝ) : (divisorAltComplex (t : ℂ)).im = 0 := by
  rw [divisorAltComplex_apply]
  by_cases hs : Summable fun m : ℕ ↦
      (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * (t : ℂ) ^ m
  · have him := Complex.imCLM.map_tsum hs
    have hzero : ∀ m : ℕ,
        Complex.imCLM ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * (t : ℂ) ^ m) =
          0 := by
      intro m
      have hcast : (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * (t : ℂ) ^ m =
          (((-1 : ℝ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℝ) * t ^ m : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [Complex.imCLM_apply, hcast, Complex.ofReal_im]
    simpa [hzero] using him
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

theorem divisorAltComplex_ofReal (t : ℝ) :
    divisorAltComplex (t : ℂ) = (divisorAltReal t : ℂ) := by
  apply Complex.ext
  · simp [divisorAltReal_apply]
  · simp [divisorAltComplex_im_ofReal]

/-- The $K$-th partial truncation $S_K(t) = \sum_{m=0}^{K-1} \sigma(m + 1) (-t)^m$. -/
noncomputable def divisorAltTrunc (K : ℕ) (t : ℂ) : ℂ :=
  ∑ m ∈ Finset.range K, (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m

theorem divisorAltTrunc_def (K : ℕ) :
    divisorAltTrunc K = fun t : ℂ ↦
      ∑ m ∈ Finset.range K, (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m := by
  rfl

theorem divisorAltTrunc_apply (K : ℕ) (t : ℂ) :
    divisorAltTrunc K t =
      ∑ m ∈ Finset.range K, (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m := by
  rfl

@[simp]
theorem divisorAltTrunc_zero_nat (t : ℂ) : divisorAltTrunc 0 t = 0 := by
  simp [divisorAltTrunc_apply]

/-- Elementary divisor-sum bound $\sigma(m + 1) \le (m + 1)(m + 2)$. -/
theorem sigma_one_succ_le (m : ℕ) : ArithmeticFunction.sigma 1 (m + 1) ≤ (m + 1) * (m + 2) := by
  rw [ArithmeticFunction.sigma_apply]
  have hle : ∑ d ∈ (m + 1).divisors, d ^ 1 ≤ ∑ _d ∈ (m + 1).divisors, (m + 1) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    simpa using Nat.le_of_dvd (Nat.succ_pos m) (Nat.dvd_of_mem_divisors hd)
  have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := by
    intro d hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (Nat.succ_pos m) (Nat.dvd_of_mem_divisors hd)⟩
  have hcard : (m + 1).divisors.card ≤ m + 1 := by
    simpa using Finset.card_le_card hsub
  calc
    ∑ d ∈ (m + 1).divisors, d ^ 1 ≤ ∑ _d ∈ (m + 1).divisors, (m + 1) := hle
    _ = (m + 1).divisors.card * (m + 1) := by simp
    _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ hcard
    _ ≤ (m + 1) * (m + 2) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Closed-form tail majorant $\Psi_K(\vartheta)$ for
$\sum_{m=K}^{\infty} (m+1)(m+2)\vartheta^m$. -/
noncomputable def tailMajorant (K : ℕ) (ϑ : ℝ) : ℝ :=
  (((K + 2 : ℝ) * (K + 1)) * ϑ ^ K - 2 * (K + 2) * K * ϑ ^ (K + 1) +
    (K + 1) * K * ϑ ^ (K + 2)) / (1 - ϑ) ^ 3

theorem tailMajorant_def (K : ℕ) (ϑ : ℝ) :
    tailMajorant K ϑ =
      (((K + 2 : ℝ) * (K + 1)) * ϑ ^ K - 2 * (K + 2) * K * ϑ ^ (K + 1) +
        (K + 1) * K * ϑ ^ (K + 2)) / (1 - ϑ) ^ 3 := by
  rfl

/-- Closed-form derivative tail majorant $\Psi_K'(\vartheta)$ for
$\sum_{m=K}^{\infty} m(m+1)(m+2)\vartheta^{m-1}$. -/
noncomputable def tailMajorantDeriv : ℕ → ℝ → ℝ
  | 0, ϑ => 6 / (1 - ϑ) ^ 4
  | k + 1, ϑ =>
      (((k + 1 : ℝ) * (k + 2) * (k + 3)) * ϑ ^ k -
        3 * k * (k + 2) * (k + 3) * ϑ ^ (k + 1) +
        3 * k * (k + 1) * (k + 3) * ϑ ^ (k + 2) -
        k * (k + 1) * (k + 2) * ϑ ^ (k + 3)) / (1 - ϑ) ^ 4

@[simp]
theorem tailMajorantDeriv_zero (ϑ : ℝ) : tailMajorantDeriv 0 ϑ = 6 / (1 - ϑ) ^ 4 := by
  rfl

theorem tailMajorantDeriv_succ (k : ℕ) (ϑ : ℝ) :
    tailMajorantDeriv (k + 1) ϑ =
      (((k + 1 : ℝ) * (k + 2) * (k + 3)) * ϑ ^ k -
        3 * k * (k + 2) * (k + 3) * ϑ ^ (k + 1) +
        3 * k * (k + 1) * (k + 3) * ϑ ^ (k + 2) -
        k * (k + 1) * (k + 2) * ϑ ^ (k + 3)) / (1 - ϑ) ^ 4 := by
  rfl

@[simp]
theorem tailMajorantDeriv_one (ϑ : ℝ) : tailMajorantDeriv 1 ϑ = 6 / (1 - ϑ) ^ 4 := by
  rw [tailMajorantDeriv_succ]
  simp
  ring

theorem tailMajorant_nineteen_half : tailMajorant 19 (1 / 2) = 29 / 16384 := by
  rw [tailMajorant_def]
  norm_num

theorem tailMajorantDeriv_nineteen_half : tailMajorantDeriv 19 (1 / 2) = 2343 / 32768 := by
  rw [show (19 : ℕ) = 18 + 1 by rfl, tailMajorantDeriv_succ]
  norm_num

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      have hs0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa using ha0.add hs0

private lemma tendsto_add_const_pow_mul_pow_zero (d s : ℕ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) :
    Tendsto (fun N : ℕ ↦ ((N + s : ℕ) : ℝ) ^ d * ϑ ^ N) atTop (𝓝 0) := by
  have hsum : (fun N : ℕ ↦ ((N + s : ℕ) : ℝ) ^ d * ϑ ^ N) = fun N : ℕ ↦
      ∑ i ∈ Finset.range (d + 1),
        ((d.choose i : ℝ) * (s : ℝ) ^ (d - i)) * ((N : ℝ) ^ i * ϑ ^ N) := by
    funext N
    rw [Nat.cast_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  refine tendsto_finset_sum_zero (Finset.range (d + 1)) _ fun i _ ↦ ?_
  simpa using (tendsto_pow_const_mul_const_pow_of_lt_one i hϑ0 hϑ1).const_mul _

private lemma tendsto_mul2_pow_zero (c : ℝ) (k a b j : ℕ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) :
    Tendsto (fun N : ℕ ↦ c * ((k + N : ℝ) + a) * ((k + N : ℝ) + b) * ϑ ^ (k + N + j))
      atTop (𝓝 0) := by
  let S : ℕ := k + max a b
  refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using
    (tendsto_add_const_pow_mul_pow_zero 2 S hϑ0 hϑ1).const_mul (|c| * ϑ ^ (k + j)))
  have ha : (k + N : ℝ) + a ≤ (N : ℝ) + S := by
    have : k + N + a ≤ N + S := by dsimp [S]; have := le_max_left a b; omega
    exact_mod_cast this
  have hb : (k + N : ℝ) + b ≤ (N : ℝ) + S := by
    have : k + N + b ≤ N + S := by dsimp [S]; have := le_max_right a b; omega
    exact_mod_cast this
  have hpow : ϑ ^ (k + N + j) = ϑ ^ (k + j) * ϑ ^ N := by rw [← pow_add]; congr 1; omega
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (k + N : ℝ) + a),
    abs_of_nonneg (by positivity : 0 ≤ (k + N : ℝ) + b),
    abs_of_nonneg (by positivity : 0 ≤ ϑ ^ (k + N + j)), hpow]
  calc
    |c| * ((k + N : ℝ) + a) * ((k + N : ℝ) + b) * (ϑ ^ (k + j) * ϑ ^ N)
        ≤ |c| * ((N : ℝ) + S) * ((N : ℝ) + S) * (ϑ ^ (k + j) * ϑ ^ N) := by gcongr
    _ = |c| * ϑ ^ (k + j) * (((N : ℝ) + S) ^ 2 * ϑ ^ N) := by ring

private lemma tendsto_mul3_pow_zero (c : ℝ) (k a b e j : ℕ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) :
    Tendsto (fun N : ℕ ↦
        c * ((k + N : ℝ) + a) * ((k + N : ℝ) + b) * ((k + N : ℝ) + e) * ϑ ^ (k + N + j))
      atTop (𝓝 0) := by
  let S : ℕ := k + max a (max b e)
  refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using
    (tendsto_add_const_pow_mul_pow_zero 3 S hϑ0 hϑ1).const_mul (|c| * ϑ ^ (k + j)))
  have ha : (k + N : ℝ) + a ≤ (N : ℝ) + S := by
    have : k + N + a ≤ N + S := by dsimp [S]; have := le_max_left a (max b e); omega
    exact_mod_cast this
  have hb : (k + N : ℝ) + b ≤ (N : ℝ) + S := by
    have : k + N + b ≤ N + S := by
      dsimp [S]; have := (le_max_left b e).trans (le_max_right a _); omega
    exact_mod_cast this
  have he : (k + N : ℝ) + e ≤ (N : ℝ) + S := by
    have : k + N + e ≤ N + S := by
      dsimp [S]; have := (le_max_right b e).trans (le_max_right a _); omega
    exact_mod_cast this
  have hpow : ϑ ^ (k + N + j) = ϑ ^ (k + j) * ϑ ^ N := by rw [← pow_add]; congr 1; omega
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (k + N : ℝ) + a),
    abs_of_nonneg (by positivity : 0 ≤ (k + N : ℝ) + b),
    abs_of_nonneg (by positivity : 0 ≤ (k + N : ℝ) + e),
    abs_of_nonneg (by positivity : 0 ≤ ϑ ^ (k + N + j)), hpow]
  calc
    |c| * ((k + N : ℝ) + a) * ((k + N : ℝ) + b) * ((k + N : ℝ) + e) *
          (ϑ ^ (k + j) * ϑ ^ N)
        ≤ |c| * ((N : ℝ) + S) * ((N : ℝ) + S) * ((N : ℝ) + S) * (ϑ ^ (k + j) * ϑ ^ N) := by
            gcongr
    _ = |c| * ϑ ^ (k + j) * (((N : ℝ) + S) ^ 3 * ϑ ^ N) := by ring

private lemma tendsto_mul4_pow_zero (c : ℝ) (a b e f j : ℕ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) :
    Tendsto (fun N : ℕ ↦
        c * ((N : ℝ) + a) * ((N : ℝ) + b) * ((N : ℝ) + e) * ((N : ℝ) + f) * ϑ ^ (N + j))
      atTop (𝓝 0) := by
  let S : ℕ := max (max a b) (max e f)
  refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using
    (tendsto_add_const_pow_mul_pow_zero 4 S hϑ0 hϑ1).const_mul (|c| * ϑ ^ j))
  have ha : (N : ℝ) + a ≤ (N : ℝ) + S := by
    have : N + a ≤ N + S := by
      dsimp [S]; have := le_max_left a b; have := le_max_left (max a b) (max e f); omega
    exact_mod_cast this
  have hb : (N : ℝ) + b ≤ (N : ℝ) + S := by
    have : N + b ≤ N + S := by
      dsimp [S]; have := le_max_right a b; have := le_max_left (max a b) (max e f); omega
    exact_mod_cast this
  have he : (N : ℝ) + e ≤ (N : ℝ) + S := by
    have : N + e ≤ N + S := by
      dsimp [S]; have := le_max_left e f; have := le_max_right (max a b) (max e f); omega
    exact_mod_cast this
  have hf : (N : ℝ) + f ≤ (N : ℝ) + S := by
    have : N + f ≤ N + S := by
      dsimp [S]; have := le_max_right e f; have := le_max_right (max a b) (max e f); omega
    exact_mod_cast this
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) + a),
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) + b),
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) + e),
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) + f),
    abs_of_nonneg (by positivity : 0 ≤ ϑ ^ (N + j)), pow_add]
  calc
    |c| * ((N : ℝ) + a) * ((N : ℝ) + b) * ((N : ℝ) + e) * ((N : ℝ) + f) * (ϑ ^ N * ϑ ^ j)
        ≤ |c| * ((N : ℝ) + S) * ((N : ℝ) + S) * ((N : ℝ) + S) * ((N : ℝ) + S) *
            (ϑ ^ N * ϑ ^ j) := by gcongr
    _ = |c| * ϑ ^ j * (((N : ℝ) + S) ^ 4 * ϑ ^ N) := by ring

private noncomputable def tailPoly1 (ϑ : ℝ) (m : ℕ) : ℝ :=
  ((m + 2 : ℝ) * (m + 1)) * ϑ ^ m - 2 * (m + 2) * m * ϑ ^ (m + 1) +
    (m + 1) * m * ϑ ^ (m + 2)

private lemma tailPoly1_sub (ϑ : ℝ) (m : ℕ) :
    tailPoly1 ϑ m - tailPoly1 ϑ (m + 1) = (m + 1 : ℝ) * (m + 2) * ϑ ^ m * (1 - ϑ) ^ 3 := by
  simp only [tailPoly1, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem hasSum_tailMajorant (K : ℕ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    HasSum (fun m : ℕ ↦ ((m + K + 1 : ℝ) * (m + K + 2)) * ϑ ^ (m + K)) (tailMajorant K ϑ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by positivity)]
  have h1 : 1 - ϑ ≠ 0 := sub_ne_zero.mpr hϑ1.ne'
  have hsum : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((m + K + 1 : ℝ) * (m + K + 2)) * ϑ ^ (m + K) =
      (tailPoly1 ϑ K - tailPoly1 ϑ (K + N)) / (1 - ϑ) ^ 3 := by
    intro N
    have htele := Finset.sum_range_sub' (fun j ↦ tailPoly1 ϑ (K + j)) N
    have hsub : ∑ j ∈ Finset.range N, (tailPoly1 ϑ (K + j) - tailPoly1 ϑ (K + (j + 1))) =
        (∑ m ∈ Finset.range N, ((m + K + 1 : ℝ) * (m + K + 2)) * ϑ ^ (m + K)) * (1 - ϑ) ^ 3 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_assoc K j 1, tailPoly1_sub]
      simp only [Nat.cast_add]
      ring
    rw [htele, add_zero] at hsub
    rw [hsub, mul_div_cancel_right₀ _ (pow_ne_zero _ h1)]
  simp_rw [hsum]
  have hp : Tendsto (fun N : ℕ ↦ tailPoly1 ϑ (K + N)) atTop (𝓝 0) := by
    have h0 := tendsto_mul2_pow_zero 1 K 2 1 0 hϑ0 hϑ1
    have h1' := tendsto_mul2_pow_zero 2 K 2 0 1 hϑ0 hϑ1
    have h2 := tendsto_mul2_pow_zero 1 K 1 0 2 hϑ0 hϑ1
    have hcomb : Tendsto (fun N : ℕ ↦
        (1 * ((K + N : ℝ) + 2) * ((K + N : ℝ) + 1) * ϑ ^ (K + N + 0)) -
        (2 * ((K + N : ℝ) + 2) * ((K + N : ℝ) + 0) * ϑ ^ (K + N + 1)) +
        (1 * ((K + N : ℝ) + 1) * ((K + N : ℝ) + 0) * ϑ ^ (K + N + 2))) atTop (𝓝 0) := by
      simpa using (h0.sub h1').add h2
    refine hcomb.congr fun N ↦ ?_
    simp [tailPoly1, Nat.cast_add]
  have ht := ((tendsto_const_nhds (x := tailPoly1 ϑ K)).sub hp).div_const ((1 - ϑ) ^ 3)
  simpa [tailMajorant_def, tailPoly1] using ht

private noncomputable def tailPoly2 (ϑ : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) * (k + 2) * (k + 3)) * ϑ ^ k -
    3 * k * (k + 2) * (k + 3) * ϑ ^ (k + 1) +
    3 * k * (k + 1) * (k + 3) * ϑ ^ (k + 2) -
    k * (k + 1) * (k + 2) * ϑ ^ (k + 3)

private lemma tailPoly2_sub (ϑ : ℝ) (k : ℕ) :
    tailPoly2 ϑ k - tailPoly2 ϑ (k + 1) =
      (k + 1 : ℝ) * (k + 2) * (k + 3) * ϑ ^ k * (1 - ϑ) ^ 4 := by
  simp only [tailPoly2, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem hasSum_tailMajorantDeriv_succ (k : ℕ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    HasSum (fun m : ℕ ↦ ((m + k + 1 : ℝ) * (m + k + 2) * (m + k + 3)) * ϑ ^ (m + k))
      (tailMajorantDeriv (k + 1) ϑ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by positivity)]
  have h1 : 1 - ϑ ≠ 0 := sub_ne_zero.mpr hϑ1.ne'
  have hsum : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((m + k + 1 : ℝ) * (m + k + 2) * (m + k + 3)) * ϑ ^ (m + k) =
        (tailPoly2 ϑ k - tailPoly2 ϑ (k + N)) / (1 - ϑ) ^ 4 := by
    intro N
    have htele := Finset.sum_range_sub' (fun j ↦ tailPoly2 ϑ (k + j)) N
    have hsub : ∑ j ∈ Finset.range N, (tailPoly2 ϑ (k + j) - tailPoly2 ϑ (k + (j + 1))) =
        (∑ m ∈ Finset.range N,
          ((m + k + 1 : ℝ) * (m + k + 2) * (m + k + 3)) * ϑ ^ (m + k)) * (1 - ϑ) ^ 4 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_assoc k j 1, tailPoly2_sub]
      simp only [Nat.cast_add]
      ring
    rw [htele, add_zero] at hsub
    rw [hsub, mul_div_cancel_right₀ _ (pow_ne_zero _ h1)]
  simp_rw [hsum]
  have hp : Tendsto (fun N : ℕ ↦ tailPoly2 ϑ (k + N)) atTop (𝓝 0) := by
    have h0 := tendsto_mul3_pow_zero 1 k 1 2 3 0 hϑ0 hϑ1
    have h1' := tendsto_mul3_pow_zero 3 k 0 2 3 1 hϑ0 hϑ1
    have h2 := tendsto_mul3_pow_zero 3 k 0 1 3 2 hϑ0 hϑ1
    have h3 := tendsto_mul3_pow_zero 1 k 0 1 2 3 hϑ0 hϑ1
    have hcomb : Tendsto (fun N : ℕ ↦
        (1 * ((k + N : ℝ) + 1) * ((k + N : ℝ) + 2) * ((k + N : ℝ) + 3) * ϑ ^ (k + N + 0)) -
        (3 * ((k + N : ℝ) + 0) * ((k + N : ℝ) + 2) * ((k + N : ℝ) + 3) * ϑ ^ (k + N + 1)) +
        (3 * ((k + N : ℝ) + 0) * ((k + N : ℝ) + 1) * ((k + N : ℝ) + 3) * ϑ ^ (k + N + 2)) -
        (1 * ((k + N : ℝ) + 0) * ((k + N : ℝ) + 1) * ((k + N : ℝ) + 2) * ϑ ^ (k + N + 3)))
        atTop (𝓝 0) := by
      simpa using ((h0.sub h1').add h2).sub h3
    refine hcomb.congr fun N ↦ ?_
    simp [tailPoly2, Nat.cast_add]
  have ht := ((tendsto_const_nhds (x := tailPoly2 ϑ k)).sub hp).div_const ((1 - ϑ) ^ 4)
  simpa [tailMajorantDeriv_succ, tailPoly2] using ht

private lemma hasSum_tailMajorantDeriv_one {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℝ) * (m + 2) * (m + 3)) * ϑ ^ m) (6 / (1 - ϑ) ^ 4) := by
  simpa [tailMajorantDeriv_one] using hasSum_tailMajorantDeriv_succ 0 hϑ0 hϑ1

private noncomputable def tailPoly3 (ϑ : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) * (k + 2) * (k + 3) * (k + 4)) * ϑ ^ k -
    4 * k * (k + 2) * (k + 3) * (k + 4) * ϑ ^ (k + 1) +
    6 * k * (k + 1) * (k + 3) * (k + 4) * ϑ ^ (k + 2) -
    4 * k * (k + 1) * (k + 2) * (k + 4) * ϑ ^ (k + 3) +
    k * (k + 1) * (k + 2) * (k + 3) * ϑ ^ (k + 4)

private lemma tailPoly3_sub (ϑ : ℝ) (k : ℕ) :
    tailPoly3 ϑ k - tailPoly3 ϑ (k + 1) =
      (k + 1 : ℝ) * (k + 2) * (k + 3) * (k + 4) * ϑ ^ k * (1 - ϑ) ^ 5 := by
  simp only [tailPoly3, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem hasSum_secondDeriv_majorant {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * ϑ ^ m)
      (24 / (1 - ϑ) ^ 5) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by positivity)]
  have h1 : 1 - ϑ ≠ 0 := sub_ne_zero.mpr hϑ1.ne'
  have hpoly0 : tailPoly3 ϑ 0 = 24 := by
    simp [tailPoly3]
    norm_num
  have hsum : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * ϑ ^ m =
        (24 - tailPoly3 ϑ N) / (1 - ϑ) ^ 5 := by
    intro N
    have htele := Finset.sum_range_sub' (fun j ↦ tailPoly3 ϑ j) N
    have hsub : ∑ j ∈ Finset.range N, (tailPoly3 ϑ j - tailPoly3 ϑ (j + 1)) =
        (∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * ϑ ^ m) *
          (1 - ϑ) ^ 5 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tailPoly3_sub]
    rw [htele, hpoly0] at hsub
    rw [hsub, mul_div_cancel_right₀ _ (pow_ne_zero _ h1)]
  simp_rw [hsum]
  have hp : Tendsto (fun N : ℕ ↦ tailPoly3 ϑ N) atTop (𝓝 0) := by
    have h0 := tendsto_mul4_pow_zero 1 1 2 3 4 0 hϑ0 hϑ1
    have h1' := tendsto_mul4_pow_zero 4 0 2 3 4 1 hϑ0 hϑ1
    have h2 := tendsto_mul4_pow_zero 6 0 1 3 4 2 hϑ0 hϑ1
    have h3 := tendsto_mul4_pow_zero 4 0 1 2 4 3 hϑ0 hϑ1
    have h4 := tendsto_mul4_pow_zero 1 0 1 2 3 4 hϑ0 hϑ1
    have hcomb : Tendsto (fun N : ℕ ↦
        (1 * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * ((N : ℝ) + 4) * ϑ ^ (N + 0)) -
        (4 * ((N : ℝ) + 0) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * ((N : ℝ) + 4) * ϑ ^ (N + 1)) +
        (6 * ((N : ℝ) + 0) * ((N : ℝ) + 1) * ((N : ℝ) + 3) * ((N : ℝ) + 4) * ϑ ^ (N + 2)) -
        (4 * ((N : ℝ) + 0) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 4) * ϑ ^ (N + 3)) +
        (1 * ((N : ℝ) + 0) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * ϑ ^ (N + 4)))
        atTop (𝓝 0) := by
      simpa using (((h0.sub h1').add h2).sub h3).add h4
    refine hcomb.congr fun N ↦ ?_
    simp [tailPoly3]
  simpa using ((tendsto_const_nhds (x := (24 : ℝ))).sub hp).div_const ((1 - ϑ) ^ 5)

/-! ### Analyticity, termwise derivatives, tail estimates, and derivative bounds -/

private noncomputable def sSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦
    (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)

private lemma one_le_sSeries_radius : (1 : ℝ≥0∞) ≤ sSeries.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
  have hs := hasSum_tailMajorant 0 r.coe_nonneg hr_lt
  refine sSeries.le_radius_of_bound (tailMajorant 0 r) fun n ↦ ?_
  have hnorm : ‖sSeries n‖ = (ArithmeticFunction.sigma 1 (n + 1) : ℝ) := by
    rw [sSeries, FormalMultilinearSeries.ofScalars_norm]
    simp [norm_pow]
  rw [hnorm]
  have hterm : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * (r : ℝ) ^ n ≤
      ((n + (0 : ℕ) + 1 : ℝ) * (n + (0 : ℕ) + 2)) * (r : ℝ) ^ (n + 0) := by
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ (n + 1 : ℝ) * (n + 2) := by
      exact_mod_cast sigma_one_succ_le n
    simpa [add_zero] using mul_le_mul_of_nonneg_right hsig (pow_nonneg r.coe_nonneg n)
  have hbound : ((n + (0 : ℕ) + 1 : ℝ) * (n + (0 : ℕ) + 2)) * (r : ℝ) ^ (n + 0) ≤
      tailMajorant 0 r := by
    have hle := hs.summable.le_tsum n fun m _ ↦ by positivity
    rwa [hs.tsum_eq] at hle
  exact hterm.trans hbound

/-- Power-series representation of $S(t)$ on the unit disk $|t| < 1$. -/
theorem hasFPowerSeriesOnBall_divisorAltComplex :
    HasFPowerSeriesOnBall divisorAltComplex
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦
        (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) 0 1 := by
  have hpos : 0 < sSeries.radius := zero_lt_one.trans_le one_le_sSeries_radius
  have hfps := (sSeries.hasFPowerSeriesOnBall hpos).mono zero_lt_one one_le_sSeries_radius
  have hsum : sSeries.sum = divisorAltComplex := by
    funext t
    simp only [FormalMultilinearSeries.sum, sSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, divisorAltComplex_apply]
  rwa [hsum] at hfps

/-- $S(t)$ is holomorphic on the open unit disk $|t| < 1$. -/
theorem analyticOnNhd_divisorAltComplex :
    AnalyticOnNhd ℂ divisorAltComplex (ball 0 1) := by
  have h := hasFPowerSeriesOnBall_divisorAltComplex.analyticOnNhd
  rwa [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, Metric.eball_coe] at h

theorem hasSum_divisorAltComplex {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ) * t ^ m)
      (divisorAltComplex t) := by
  have he : t ∈ Metric.eball (0 : ℂ) 1 := by
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, Metric.eball_coe]
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hs := hasFPowerSeriesOnBall_divisorAltComplex.hasSum he
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hs
  exact hs.congr_fun fun m ↦ by ring

theorem hasSum_deriv_divisorAltComplex {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ (m : ℂ) * ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) *
        t ^ (m - 1))
      (deriv divisorAltComplex t) := by
  have he : ‖t‖ₑ < (1 : ℝ≥0∞) := by
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, eNorm_lt_coe]
    exact ht
  have hts := hasFPowerSeriesOnBall_divisorAltComplex.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    he 1
  simp only [iteratedDeriv_one, Nat.descFactorial_one] at hts
  rw [hts]
  have hsMaj := hasSum_tailMajorantDeriv_one (norm_nonneg t) ht
  have hs_sum : Summable fun m : ℕ ↦ (m : ℂ) *
      ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * t ^ (m - 1) := by
    rw [← summable_nat_add_iff 1]
    refine .of_norm_bounded hsMaj.summable fun m ↦ ?_
    have hsig : (ArithmeticFunction.sigma 1 (m + 1 + 1) : ℝ) ≤ (m + 2 : ℝ) * (m + 3) := by
      exact_mod_cast sigma_one_succ_le (m + 1)
    simp only [Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    push_cast
    calc
      ((m : ℝ) + 1) * (ArithmeticFunction.sigma 1 (m + 1 + 1) : ℝ) * ‖t‖ ^ m
          ≤ ((m : ℝ) + 1) * ((m + 2 : ℝ) * (m + 3)) * ‖t‖ ^ m := by gcongr
      _ = ((m + 1 : ℝ) * (m + 2) * (m + 3)) * ‖t‖ ^ m := by ring
  exact hs_sum.hasSum

private lemma hasSum_deriv_divisorAltComplex_shift {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) *
        ((-1 : ℂ) ^ (m + 1) * (ArithmeticFunction.sigma 1 (m + 2) : ℂ)) * t ^ m)
      (deriv divisorAltComplex t) := by
  have hs := hasSum_deriv_divisorAltComplex ht
  have h1 := (hasSum_nat_add_iff' 1).mpr hs
  simpa using h1

private lemma hasSum_iteratedDeriv_two_divisorAltComplex {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
        ((-1 : ℂ) ^ (m + 2) * (ArithmeticFunction.sigma 1 (m + 3) : ℂ)) * t ^ m)
      (iteratedDeriv 2 divisorAltComplex t) := by
  have he : ‖t‖ₑ < (1 : ℝ≥0∞) := by
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, eNorm_lt_coe]
    exact ht
  have hts := hasFPowerSeriesOnBall_divisorAltComplex.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    he 2
  rw [hts]
  have hsMaj := hasSum_secondDeriv_majorant (norm_nonneg t) ht
  have hdesc : ∀ m : ℕ, (m + 2).descFactorial 2 = (m + 2) * (m + 1) := by
    intro m; simp [Nat.descFactorial_succ, mul_comm]
  have hs_orig : Summable fun m : ℕ ↦ (m.descFactorial 2 : ℂ) *
      ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * t ^ (m - 2) := by
    rw [← summable_nat_add_iff 2]
    refine .of_norm_bounded hsMaj.summable fun m ↦ ?_
    have hsig : (ArithmeticFunction.sigma 1 (m + 2 + 1) : ℝ) ≤ (m + 3 : ℝ) * (m + 4) := by
      exact_mod_cast sigma_one_succ_le (m + 2)
    simp only [Nat.add_sub_cancel, hdesc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    push_cast
    calc
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (ArithmeticFunction.sigma 1 (m + 2 + 1) : ℝ) * ‖t‖ ^ m
          ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) * ((m + 3 : ℝ) * (m + 4)) * ‖t‖ ^ m := by gcongr
      _ = ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * ‖t‖ ^ m := by ring
  have hshift := (hasSum_nat_add_iff' 2).mpr hs_orig.hasSum
  have hsum0 : ∑ i ∈ Finset.range 2, (i.descFactorial 2 : ℂ) *
      ((-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ)) * t ^ (i - 2) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hsum0, sub_zero, hs_orig.hasSum.tsum_eq] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  simp only [hdesc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

theorem deriv_divisorAltTrunc (K : ℕ) (t : ℂ) :
    deriv (divisorAltTrunc K) t =
      ∑ m ∈ Finset.range K,
        (m : ℂ) * ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * t ^ (m - 1) := by
  have hd : HasDerivAt (divisorAltTrunc K)
      (∑ m ∈ Finset.range K,
        ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * ((m : ℂ) * t ^ (m - 1))) t := by
    rw [divisorAltTrunc_def]
    exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_pow m t).const_mul _
  rw [hd.deriv]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma iteratedDeriv_two_divisorAltTrunc (K : ℕ) (t : ℂ) :
    iteratedDeriv 2 (divisorAltTrunc K) t =
      ∑ m ∈ Finset.range K,
        ((m * (m - 1) : ℕ) : ℂ) *
          ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * t ^ (m - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (divisorAltTrunc K) = fun w : ℂ ↦ ∑ m ∈ Finset.range K,
      (m : ℂ) * ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * w ^ (m - 1) :=
    funext (deriv_divisorAltTrunc K)
  rw [hfn]
  have hd : HasDerivAt (fun w : ℂ ↦ ∑ m ∈ Finset.range K,
      (m : ℂ) * ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * w ^ (m - 1))
      (∑ m ∈ Finset.range K,
        ((m : ℂ) * ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ))) *
          (((m - 1 : ℕ) : ℂ) * t ^ (m - 1 - 1))) t :=
    HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_pow (m - 1) t).const_mul _
  rw [hd.deriv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_mul]
  ring

/-- Lemma `lem:tail-estimates` (part 1): $|S(t) - S_K(t)| \le \Psi_K(\vartheta)$ for
$|t| \le \vartheta < 1$. -/
theorem norm_divisorAltComplex_sub_trunc_le (K : ℕ) {ϑ : ℝ} (hϑ1 : ϑ < 1) {t : ℂ}
    (ht : ‖t‖ ≤ ϑ) :
    ‖divisorAltComplex t - divisorAltTrunc K t‖ ≤ tailMajorant K ϑ := by
  have hϑ0 : 0 ≤ ϑ := (norm_nonneg t).trans ht
  have ht1 : ‖t‖ < 1 := ht.trans_lt hϑ1
  have hs := hasSum_divisorAltComplex ht1
  have htail := (hasSum_nat_add_iff' K).mpr hs
  rw [show ∑ i ∈ Finset.range K,
      (-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ) * t ^ i =
      divisorAltTrunc K t from rfl] at htail
  have hMaj := hasSum_tailMajorant K hϑ0 hϑ1
  have hbound : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ (m + K) * (ArithmeticFunction.sigma 1 (m + K + 1) : ℂ) * t ^ (m + K)‖ ≤
        ((m + K + 1 : ℝ) * (m + K + 2)) * ϑ ^ (m + K) := by
    intro m
    have hsig : (ArithmeticFunction.sigma 1 (m + K + 1) : ℝ) ≤ (m + K + 1 : ℝ) * (m + K + 2) := by
      exact_mod_cast sigma_one_succ_le (m + K)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    gcongr
  have hnorm : Summable fun m : ℕ ↦
      ‖(-1 : ℂ) ^ (m + K) * (ArithmeticFunction.sigma 1 (m + K + 1) : ℂ) * t ^ (m + K)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hMaj.summable
  rw [← htail.tsum_eq, ← hMaj.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum hbound hnorm hMaj.summable)

/-- Lemma `lem:tail-estimates` (part 2): $|S'(t) - S_K'(t)| \le \Psi_K'(\vartheta)$ for
$|t| \le \vartheta < 1$. -/
theorem norm_deriv_divisorAltComplex_sub_trunc_le (K : ℕ) {ϑ : ℝ} (hϑ1 : ϑ < 1) {t : ℂ}
    (ht : ‖t‖ ≤ ϑ) :
    ‖deriv divisorAltComplex t - deriv (divisorAltTrunc K) t‖ ≤ tailMajorantDeriv K ϑ := by
  have hϑ0 : 0 ≤ ϑ := (norm_nonneg t).trans ht
  have ht1 : ‖t‖ < 1 := ht.trans_lt hϑ1
  cases K with
  | zero =>
      have hz : deriv (divisorAltTrunc 0) t = 0 := by rw [divisorAltTrunc_def]; simp
      rw [hz, sub_zero, tailMajorantDeriv_zero]
      have hs := hasSum_deriv_divisorAltComplex_shift ht1
      have hMaj := hasSum_tailMajorantDeriv_one hϑ0 hϑ1
      have hbound : ∀ m : ℕ, ‖((m + 1 : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (m + 1) * (ArithmeticFunction.sigma 1 (m + 2) : ℂ)) * t ^ m‖ ≤
            ((m + 1 : ℝ) * (m + 2) * (m + 3)) * ϑ ^ m := by
        intro m
        have hsig : (ArithmeticFunction.sigma 1 (m + 2) : ℝ) ≤ (m + 2 : ℝ) * (m + 3) := by
          exact_mod_cast sigma_one_succ_le (m + 1)
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
        push_cast
        calc
          ((m : ℝ) + 1) * (ArithmeticFunction.sigma 1 (m + 2) : ℝ) * ‖t‖ ^ m
              ≤ ((m : ℝ) + 1) * ((m + 2 : ℝ) * (m + 3)) * ϑ ^ m := by gcongr
          _ = ((m + 1 : ℝ) * (m + 2) * (m + 3)) * ϑ ^ m := by ring
      have hnorm : Summable fun m : ℕ ↦ ‖((m + 1 : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (m + 1) * (ArithmeticFunction.sigma 1 (m + 2) : ℂ)) * t ^ m‖ :=
        .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hMaj.summable
      rw [← hs.tsum_eq, ← hMaj.tsum_eq]
      exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum hbound hnorm hMaj.summable)
  | succ k =>
      have hs := hasSum_deriv_divisorAltComplex ht1
      have htail := (hasSum_nat_add_iff' (k + 1)).mpr hs
      rw [← deriv_divisorAltTrunc (k + 1) t] at htail
      have hMaj := hasSum_tailMajorantDeriv_succ k hϑ0 hϑ1
      have hbound : ∀ m : ℕ, ‖((m + (k + 1) : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (m + (k + 1)) * (ArithmeticFunction.sigma 1 (m + (k + 1) + 1) : ℂ)) *
          t ^ (m + (k + 1) - 1)‖ ≤
            ((m + k + 1 : ℝ) * (m + k + 2) * (m + k + 3)) * ϑ ^ (m + k) := by
        intro m
        have hsig : (ArithmeticFunction.sigma 1 (m + (k + 1) + 1) : ℝ) ≤
            (m + k + 2 : ℝ) * (m + k + 3) := by
          have h' : (ArithmeticFunction.sigma 1 (m + (k + 1) + 1) : ℝ) ≤
              ((m + (k + 1) + 1 : ℕ) : ℝ) * ((m + (k + 1) + 2 : ℕ) : ℝ) := by
            exact_mod_cast sigma_one_succ_le (m + (k + 1))
          push_cast at h'
          linarith
        rw [show m + (k + 1) - 1 = m + k by omega]
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
        push_cast
        calc
          ((m : ℝ) + (k + 1)) * (ArithmeticFunction.sigma 1 (m + (k + 1) + 1) : ℝ) * ‖t‖ ^ (m + k)
              ≤ ((m : ℝ) + (k + 1)) * ((m + k + 2 : ℝ) * (m + k + 3)) * ϑ ^ (m + k) := by gcongr
          _ = ((m + k + 1 : ℝ) * (m + k + 2) * (m + k + 3)) * ϑ ^ (m + k) := by ring
      have hnorm : Summable fun m : ℕ ↦ ‖((m + (k + 1) : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (m + (k + 1)) * (ArithmeticFunction.sigma 1 (m + (k + 1) + 1) : ℂ)) *
          t ^ (m + (k + 1) - 1)‖ :=
        .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hMaj.summable
      rw [← htail.tsum_eq, ← hMaj.tsum_eq]
      exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum hbound hnorm hMaj.summable)

theorem norm_divisorAltComplex_sub_trunc_nineteen_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖divisorAltComplex t - divisorAltTrunc 19 t‖ ≤ 29 / 16384 :=
  (norm_divisorAltComplex_sub_trunc_le 19 (by norm_num) ht).trans_eq tailMajorant_nineteen_half

theorem norm_deriv_divisorAltComplex_sub_trunc_nineteen_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖deriv divisorAltComplex t - deriv (divisorAltTrunc 19) t‖ ≤ 2343 / 32768 :=
  (norm_deriv_divisorAltComplex_sub_trunc_le 19 (by norm_num) ht).trans_eq
    tailMajorantDeriv_nineteen_half

/-- Lemma `lem:derivative-bounds` (first derivative of $S_K$): $|S_K'(t)| \le 96$ for
$|t| \le 1/2$. -/
theorem norm_deriv_divisorAltTrunc_le (K : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖deriv (divisorAltTrunc K) t‖ ≤ 96 := by
  cases K with
  | zero =>
      have hz : deriv (divisorAltTrunc 0) t = 0 := by rw [divisorAltTrunc_def]; simp
      rw [hz, norm_zero]
      norm_num
  | succ k =>
      rw [deriv_divisorAltTrunc, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hMaj := hasSum_tailMajorantDeriv_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h96 : (6 : ℝ) / (1 - 1 / 2) ^ 4 = 96 := by norm_num
      rw [h96] at hMaj
      refine (norm_sum_le _ _).trans ?_
      have hle : ∑ m ∈ Finset.range k, ‖((m + 1 : ℕ) : ℂ) *
            ((-1 : ℂ) ^ (m + 1) * (ArithmeticFunction.sigma 1 (m + 1 + 1) : ℂ)) *
            t ^ (m + 1 - 1)‖ ≤
          ∑ m ∈ Finset.range k, ((m + 1 : ℝ) * (m + 2) * (m + 3)) * (1 / 2 : ℝ) ^ m := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hsig : (ArithmeticFunction.sigma 1 (m + 1 + 1) : ℝ) ≤ (m + 2 : ℝ) * (m + 3) := by
          exact_mod_cast sigma_one_succ_le (m + 1)
        simp only [Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        push_cast
        calc
          ((m : ℝ) + 1) * (ArithmeticFunction.sigma 1 (m + 1 + 1) : ℝ) * ‖t‖ ^ m
              ≤ ((m : ℝ) + 1) * ((m + 2 : ℝ) * (m + 3)) * (1 / 2 : ℝ) ^ m := by gcongr
          _ = ((m + 1 : ℝ) * (m + 2) * (m + 3)) * (1 / 2 : ℝ) ^ m := by ring
      exact hle.trans ((hMaj.summable.sum_le_tsum (Finset.range k)
        (fun _ _ ↦ by positivity)).trans_eq hMaj.tsum_eq)

/-- Lemma `lem:derivative-bounds` (first derivative of $S$): $|S'(t)| \le 96$ for
$|t| \le 1/2$. -/
theorem norm_deriv_divisorAltComplex_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖deriv divisorAltComplex t‖ ≤ 96 := by
  have h := norm_deriv_divisorAltComplex_sub_trunc_le 0 (by norm_num) ht
  have hz : deriv (divisorAltTrunc 0) t = 0 := by rw [divisorAltTrunc_def]; simp
  rw [hz, sub_zero, tailMajorantDeriv_zero] at h
  exact h.trans_eq (by norm_num)

/-- Lemma `lem:derivative-bounds` (second derivative of $S_K$): $|S_K''(t)| \le 768$ for
$|t| \le 1/2$. -/
theorem norm_iteratedDeriv_two_divisorAltTrunc_le (K : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖iteratedDeriv 2 (divisorAltTrunc K) t‖ ≤ 768 := by
  rcases Nat.lt_or_ge K 2 with hK | hK
  · have hz : iteratedDeriv 2 (divisorAltTrunc K) t = 0 := by
      rw [iteratedDeriv_two_divisorAltTrunc]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm2 : m < 2 := (Finset.mem_range.mp hm).trans hK
      rcases m with _ | _ | m
      · simp
      · simp
      · omega
    rw [hz, norm_zero]
    norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
    rw [iteratedDeriv_two_divisorAltTrunc, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Nat.sub_self, mul_zero, add_zero]
    have hMaj := hasSum_secondDeriv_majorant (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h768 : (24 : ℝ) / (1 - 1 / 2) ^ 5 = 768 := by norm_num
    rw [h768] at hMaj
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ m ∈ Finset.range k, ‖(((m + 2) * (m + 2 - 1) : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (m + 2) * (ArithmeticFunction.sigma 1 (m + 2 + 1) : ℂ)) *
          t ^ (m + 2 - 2)‖ ≤
        ∑ m ∈ Finset.range k, ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hsig : (ArithmeticFunction.sigma 1 (m + 2 + 1) : ℝ) ≤ (m + 3 : ℝ) * (m + 4) := by
        exact_mod_cast sigma_one_succ_le (m + 2)
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      push_cast
      calc
        ((m : ℝ) + 2) * ((m : ℝ) + 1) * (ArithmeticFunction.sigma 1 (m + 2 + 1) : ℝ) * ‖t‖ ^ m
            ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) * ((m + 3 : ℝ) * (m + 4)) * (1 / 2 : ℝ) ^ m := by
                gcongr
        _ = ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * (1 / 2 : ℝ) ^ m := by ring
    exact hle.trans ((hMaj.summable.sum_le_tsum (Finset.range k)
      (fun _ _ ↦ by positivity)).trans_eq hMaj.tsum_eq)

/-- Lemma `lem:derivative-bounds` (second derivative of $S$): $|S''(t)| \le 768$ for
$|t| \le 1/2$. -/
theorem norm_iteratedDeriv_two_divisorAltComplex_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖iteratedDeriv 2 divisorAltComplex t‖ ≤ 768 := by
  have hs := hasSum_iteratedDeriv_two_divisorAltComplex (ht.trans_lt (by norm_num))
  have hMaj := hasSum_secondDeriv_majorant (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h768 : (24 : ℝ) / (1 - 1 / 2) ^ 5 = 768 := by norm_num
  rw [h768] at hMaj
  have hbound : ∀ m : ℕ, ‖((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
      ((-1 : ℂ) ^ (m + 2) * (ArithmeticFunction.sigma 1 (m + 3) : ℂ)) * t ^ m‖ ≤
        ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * (1 / 2 : ℝ) ^ m := by
    intro m
    have hsig : (ArithmeticFunction.sigma 1 (m + 3) : ℝ) ≤ (m + 3 : ℝ) * (m + 4) := by
      exact_mod_cast sigma_one_succ_le (m + 2)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    push_cast
    calc
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (ArithmeticFunction.sigma 1 (m + 3) : ℝ) * ‖t‖ ^ m
          ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) * ((m + 3 : ℝ) * (m + 4)) * (1 / 2 : ℝ) ^ m := by gcongr
      _ = ((m + 1 : ℝ) * (m + 2) * (m + 3) * (m + 4)) * (1 / 2 : ℝ) ^ m := by ring
  have hnorm : Summable fun m : ℕ ↦ ‖((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
      ((-1 : ℂ) ^ (m + 2) * (ArithmeticFunction.sigma 1 (m + 3) : ℂ)) * t ^ m‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hMaj.summable
  rw [← hs.tsum_eq, ← hMaj.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum hbound hnorm hMaj.summable)

/-! ### Exact rational boundary preconditioner (`lem:boundary`) -/

private def sigma1Table : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 6 | 6 => 12 | 7 => 8 | 8 => 15
  | 9 => 13 | 10 => 18 | 11 => 12 | 12 => 28 | 13 => 14 | 14 => 24 | 15 => 24
  | 16 => 31 | 17 => 18 | 18 => 39 | 19 => 20 | 20 => 42 | 21 => 32 | _ => 0

private lemma sigma_one_eq_table_fin (k : Fin 22) (hk : 1 ≤ k.1) :
    ArithmeticFunction.sigma 1 k.1 = sigma1Table k.1 := by
  fin_cases k <;> first | omega | decide

private lemma sigma_one_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn21 : n ≤ 21) :
    ArithmeticFunction.sigma 1 n = sigma1Table n :=
  sigma_one_eq_table_fin ⟨n, by omega⟩ hn1

private def wNum : ℕ → ℤ
  | 0 => 7 | 1 => 4 | 2 => -16 | 3 => -15 | 4 => 5 | 5 => 23 | 6 => 32 | 7 => 10 | _ => 0

private def sNum (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * (sigma1Table (m + 1) : ℤ)

private def wsCoeff (k : ℕ) : ℤ :=
  (∑ i ∈ Finset.range 8, if i ≤ k ∧ k - i < 19 then wNum i * sNum (k - i) else 0) -
    (if k = 0 then 7 else if k = 1 then -17 else 0)

private lemma wsCoeff_weighted_sum :
    (∑ k ∈ Finset.range 26, (wsCoeff k).natAbs * 2 ^ (25 - k)) = 19541860 := by
  decide

private lemma wNum_weighted_sum :
    (∑ j ∈ Finset.range 8, (wNum j).natAbs * 2 ^ (7 - j)) = 2110 := by
  decide

/-- Degree-7 rational polynomial preconditioner $W_8(t)$ used to certify $\min_{|t|=1/2} |S(t)|$
and the Rouch\'e bound on $|t| = 1/2$. -/
noncomputable def precondW (t : ℂ) : ℂ :=
  1 + (4 / 7 : ℂ) * t - (16 / 7 : ℂ) * t ^ 2 - (15 / 7 : ℂ) * t ^ 3 +
    (5 / 7 : ℂ) * t ^ 4 + (23 / 7 : ℂ) * t ^ 5 + (32 / 7 : ℂ) * t ^ 6 +
    (10 / 7 : ℂ) * t ^ 7

theorem precondW_def :
    precondW = fun t : ℂ ↦
      1 + (4 / 7 : ℂ) * t - (16 / 7 : ℂ) * t ^ 2 - (15 / 7 : ℂ) * t ^ 3 +
        (5 / 7 : ℂ) * t ^ 4 + (23 / 7 : ℂ) * t ^ 5 + (32 / 7 : ℂ) * t ^ 6 +
        (10 / 7 : ℂ) * t ^ 7 := by
  rfl

@[simp]
theorem precondW_zero : precondW 0 = 1 := by
  simp [precondW_def]

private lemma precondW_eq_wNum (t : ℂ) :
    precondW t = (7 : ℂ)⁻¹ * ∑ j ∈ Finset.range 8, (wNum j : ℂ) * t ^ j := by
  rw [precondW_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [wNum]
  ring

theorem analyticOnNhd_precondW : AnalyticOnNhd ℂ precondW univ := by
  intro t _
  rw [precondW_def]
  fun_prop

private lemma norm_intCast_eq_natAbs (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
    Int.abs_eq_natAbs]
  rfl

private lemma one_half_pow_eq (n k : ℕ) (hk : k ≤ n) :
    (1 / 2 : ℝ) ^ k = (2 ^ (n - k) : ℕ) / (2 : ℝ) ^ n := by
  rw [one_div, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
  norm_cast
  rw [← pow_add, Nat.sub_add_cancel hk]

private lemma norm_precondW_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖precondW t‖ ≤ 1055 / 448 := by
  rw [precondW_eq_wNum, norm_mul, norm_inv]
  have h7 : ‖(7 : ℂ)‖ = 7 := by norm_num
  rw [h7]
  have hsum : ‖∑ j ∈ Finset.range 8, (wNum j : ℂ) * t ^ j‖ ≤ 2110 / 2 ^ 7 := by
    refine (norm_sum_le _ _).trans ?_
    have hpow : ∀ j ∈ Finset.range 8,
        ‖(wNum j : ℂ) * t ^ j‖ ≤ ((wNum j).natAbs * 2 ^ (7 - j) : ℕ) / (2 : ℝ) ^ 7 := by
      intro j hj
      have hj7 : j ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, norm_intCast_eq_natAbs]
      calc
        ((wNum j).natAbs : ℝ) * ‖t‖ ^ j ≤ ((wNum j).natAbs : ℝ) * (1 / 2 : ℝ) ^ j := by gcongr
        _ = ((wNum j).natAbs * 2 ^ (7 - j) : ℕ) / (2 : ℝ) ^ 7 := by
          rw [one_half_pow_eq 7 j hj7]
          push_cast
          ring
    calc
      ∑ j ∈ Finset.range 8, ‖(wNum j : ℂ) * t ^ j‖
          ≤ ∑ j ∈ Finset.range 8, (((wNum j).natAbs * 2 ^ (7 - j) : ℕ) : ℝ) / 2 ^ 7 :=
            Finset.sum_le_sum hpow
      _ = ((∑ j ∈ Finset.range 8, (wNum j).natAbs * 2 ^ (7 - j) : ℕ) : ℝ) / 2 ^ 7 := by
            rw [← Finset.sum_div]
            push_cast
            rfl
      _ = 2110 / 2 ^ 7 := by rw [wNum_weighted_sum]; norm_num
  calc
    (7 : ℝ)⁻¹ * ‖∑ j ∈ Finset.range 8, (wNum j : ℂ) * t ^ j‖
        ≤ (7 : ℝ)⁻¹ * (2110 / 2 ^ 7) := by gcongr
    _ = 1055 / 448 := by norm_num

private lemma precondW_mul_trunc19_sub_eq (t : ℂ) :
    7 * precondW t * divisorAltTrunc 19 t - (7 - 17 * t) =
      ∑ k ∈ Finset.range 26, (wsCoeff k : ℂ) * t ^ k := by
  have hW : 7 * precondW t = ∑ i ∈ Finset.range 8, (wNum i : ℂ) * t ^ i := by
    rw [precondW_eq_wNum, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  have hS : divisorAltTrunc 19 t = ∑ j ∈ Finset.range 19, (sNum j : ℂ) * t ^ j := by
    rw [divisorAltTrunc_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj19 : j < 19 := Finset.mem_range.mp hj
    rw [sNum, sigma_one_eq_table (by omega) (by omega)]
    push_cast
    ring
  have hmul : (∑ i ∈ Finset.range 8, (wNum i : ℂ) * t ^ i) *
        (∑ j ∈ Finset.range 19, (sNum j : ℂ) * t ^ j) =
      ∑ k ∈ Finset.range 26, (∑ i ∈ Finset.range 8,
        if i ≤ k ∧ k - i < 19 then (wNum i * sNum (k - i) : ℂ) else 0) * t ^ k := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hcomm : ∑ k ∈ Finset.range 26, (∑ i ∈ Finset.range 8,
        if i ≤ k ∧ k - i < 19 then ((wNum i : ℂ) * sNum (k - i)) else 0) * t ^ k =
        ∑ i ∈ Finset.range 8, ∑ k ∈ Finset.range 26,
          (if i ≤ k ∧ k - i < 19 then ((wNum i : ℂ) * sNum (k - i)) * t ^ k else 0) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hcomm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi8 : i < 8 := Finset.mem_range.mp hi
    conv_rhs =>
      rw [show (26 : ℕ) = i + (26 - i) by omega, Finset.sum_range_add]
    have hzero1 : ∑ k ∈ Finset.range i,
        (if i ≤ k ∧ k - i < 19 then ((wNum i : ℂ) * sNum (k - i)) * t ^ k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : ¬ i ≤ k := by have := Finset.mem_range.mp hk; omega
      simp [hki]
    rw [hzero1, zero_add, show 26 - i = 19 + (26 - i - 19) by omega, Finset.sum_range_add]
    have hzero2 : ∑ j ∈ Finset.range (26 - i - 19),
        (if i ≤ i + (19 + j) ∧ i + (19 + j) - i < 19 then
          ((wNum i : ℂ) * sNum (i + (19 + j) - i)) * t ^ (i + (19 + j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ i + (19 + j) - i < 19 := by omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot
    rw [hzero2, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj19 : j < 19 := Finset.mem_range.mp hj
    have hcond : i ≤ i + j ∧ i + j - i < 19 := ⟨by omega, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Nat.add_sub_cancel_left, pow_add]
    ring
  have hlin : (7 : ℂ) - 17 * t = ∑ k ∈ Finset.range 26,
      (if k = 0 then (7 : ℂ) else if k = 1 then -17 else 0) * t ^ k := by
    rw [show (26 : ℕ) = 2 + 24 by rfl, Finset.sum_range_add]
    have h0 : ∑ k ∈ Finset.range 24,
        (if 2 + k = 0 then (7 : ℂ) else if 2 + k = 1 then -17 else 0) * t ^ (2 + k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show 2 + k ≠ 1 by omega]
    rw [h0, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    ring
  rw [hW, hS, hmul, hlin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wsCoeff]
  push_cast
  ring

private lemma norm_precondW_mul_trunc19_sub_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖precondW t * divisorAltTrunc 19 t - (1 - (17 / 7 : ℂ) * t)‖ ≤ 4885465 / 58720256 := by
  have heq : precondW t * divisorAltTrunc 19 t - (1 - (17 / 7 : ℂ) * t) =
      (7 : ℂ)⁻¹ * ∑ k ∈ Finset.range 26, (wsCoeff k : ℂ) * t ^ k := by
    rw [← precondW_mul_trunc19_sub_eq]
    ring
  rw [heq, norm_mul, norm_inv]
  have h7 : ‖(7 : ℂ)‖ = 7 := by norm_num
  rw [h7]
  have hsum : ‖∑ k ∈ Finset.range 26, (wsCoeff k : ℂ) * t ^ k‖ ≤ 19541860 / 2 ^ 25 := by
    refine (norm_sum_le _ _).trans ?_
    have hpow : ∀ k ∈ Finset.range 26,
        ‖(wsCoeff k : ℂ) * t ^ k‖ ≤ ((wsCoeff k).natAbs * 2 ^ (25 - k) : ℕ) / (2 : ℝ) ^ 25 := by
      intro k hk
      have hk25 : k ≤ 25 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, norm_pow, norm_intCast_eq_natAbs]
      calc
        ((wsCoeff k).natAbs : ℝ) * ‖t‖ ^ k ≤ ((wsCoeff k).natAbs : ℝ) * (1 / 2 : ℝ) ^ k := by
          gcongr
        _ = ((wsCoeff k).natAbs * 2 ^ (25 - k) : ℕ) / (2 : ℝ) ^ 25 := by
          rw [one_half_pow_eq 25 k hk25]
          push_cast
          ring
    calc
      ∑ k ∈ Finset.range 26, ‖(wsCoeff k : ℂ) * t ^ k‖
          ≤ ∑ k ∈ Finset.range 26, (((wsCoeff k).natAbs * 2 ^ (25 - k) : ℕ) : ℝ) / 2 ^ 25 :=
            Finset.sum_le_sum hpow
      _ = ((∑ k ∈ Finset.range 26, (wsCoeff k).natAbs * 2 ^ (25 - k) : ℕ) : ℝ) / 2 ^ 25 := by
            rw [← Finset.sum_div]
            push_cast
            rfl
      _ = 19541860 / 2 ^ 25 := by rw [wsCoeff_weighted_sum]; norm_num
  calc
    (7 : ℝ)⁻¹ * ‖∑ k ∈ Finset.range 26, (wsCoeff k : ℂ) * t ^ k‖
        ≤ (7 : ℝ)⁻¹ * (19541860 / 2 ^ 25) := by gcongr
    _ = 4885465 / 58720256 := by norm_num

private lemma norm_one_sub_seventeen_sevenths_ge {t : ℂ} (ht : ‖t‖ = 1 / 2) :
    (3 / 14 : ℝ) ≤ ‖1 - (17 / 7 : ℂ) * t‖ := by
  have hlin : ‖(17 / 7 : ℂ) * t‖ = 17 / 14 := by
    rw [norm_mul, ht]
    norm_num
  have hsub := norm_sub_norm_le ((17 / 7 : ℂ) * t) 1
  rw [norm_one, hlin, norm_sub_rev] at hsub
  linarith

private lemma norm_precondW_mul_sub_lin_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖precondW t * divisorAltComplex t - (1 - (17 / 7 : ℂ) * t)‖ ≤ 5130225 / 58720256 := by
  have heq : precondW t * divisorAltComplex t - (1 - (17 / 7 : ℂ) * t) =
      precondW t * (divisorAltComplex t - divisorAltTrunc 19 t) +
        (precondW t * divisorAltTrunc 19 t - (1 - (17 / 7 : ℂ) * t)) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h1 := mul_le_mul (norm_precondW_le ht) (norm_divisorAltComplex_sub_trunc_nineteen_le ht)
    (norm_nonneg _) (by positivity)
  have h2 := norm_precondW_mul_trunc19_sub_le ht
  linarith

theorem norm_lin_sub_precondW_mul_lt_on_sphere {t : ℂ} (ht : t ∈ sphere (0 : ℂ) (1 / 2)) :
    ‖(1 - (17 / 7 : ℂ) * t) - precondW t * divisorAltComplex t‖ <
      ‖1 - (17 / 7 : ℂ) * t‖ := by
  have ht_norm : ‖t‖ = 1 / 2 := by simpa [mem_sphere_iff_norm] using ht
  rw [norm_sub_rev]
  have h1 := norm_precondW_mul_sub_lin_le ht_norm.le
  have h2 := norm_one_sub_seventeen_sevenths_ge ht_norm
  linarith

/-- Lemma `lem:boundary`: on the circle $|t| = 1/2$, one has $|S(t)| > 2 / 55$. -/
theorem norm_divisorAltComplex_gt_on_sphere {t : ℂ} (ht : ‖t‖ = 1 / 2) :
    (2 / 55 : ℝ) < ‖divisorAltComplex t‖ := by
  have ht_le : ‖t‖ ≤ 1 / 2 := ht.le
  have herr := norm_precondW_mul_sub_lin_le ht_le
  have hlin := norm_one_sub_seventeen_sevenths_ge ht
  have htri : ‖(1 - (17 / 7 : ℂ) * t)‖ - ‖precondW t * divisorAltComplex t‖ ≤
      ‖(1 - (17 / 7 : ℂ) * t) - precondW t * divisorAltComplex t‖ :=
    norm_sub_norm_le _ _
  rw [norm_sub_rev (1 - (17 / 7 : ℂ) * t)] at htri
  have hprod : 7452687 / 58720256 ≤ ‖precondW t‖ * ‖divisorAltComplex t‖ := by
    rw [← norm_mul]
    linarith
  have hw := norm_precondW_le ht_le
  have hmul : 7452687 / 58720256 ≤ (1055 / 448) * ‖divisorAltComplex t‖ :=
    hprod.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  linarith

end Papers.arxiv_2606_15394

end
