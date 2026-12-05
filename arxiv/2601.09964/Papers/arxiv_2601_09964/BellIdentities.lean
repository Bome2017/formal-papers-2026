module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim,
"Probabilistic heterogeneous Stirling numbers and Bell polynomials", arXiv:2601.09964 (v1),
https://arxiv.org/abs/2601.09964. Original paper copyright (c) 2026 Taekyun Kim and Dae San Kim,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Papers.arxiv_2601_09964.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Probabilistic Heterogeneous Bell Polynomial Identities and Derivatives

Partial and complete exponential Bell polynomial representations, binomial argument-addition
formulas, falling-factorial and generalized binomial expansions in terms of probabilistic
heterogeneous Bell numbers, shifted generating-power partial Bell identities, and higher and first
derivatives for the probabilistic heterogeneous Bell polynomials $H_{n, \lambda}^Y(x)$ from
Section 2 of *Probabilistic heterogeneous Stirling numbers and Bell polynomials* by Taekyun Kim and
Dae San Kim (`arXiv:2601.09964v1`, `TK_Kim_143.tex`).

## Main declarations

- **Partial & complete Bell expansions**: `probHetBell_eq_sum_partialBellPoly_degAscMoment`,
  `probHetBell_eq_completeBellPoly_mul_degAscMoment`,
  `probHetBellNumber_eq_completeBellPoly_degAscMoment`,
  `probBell_eq_sum_partialBellPoly_moment`, `probLahBell_eq_sum_partialBellPoly_degAscMoment`.
- **Binomial argument-addition identities**: `probHetBell_add_arg`, `probHetBellPoly_comp_add`,
  `probHetBellPoly_taylor`, `probBell_add_arg`, `probLahBell_add_arg`.
- **Generalized binomial & falling-factorial Bell-number expansions**:
  `probHetBell_eq_sum_choose_mul_partialBellPoly`,
  `probHetBell_eq_sum_descPochhammer_mul_partialBellPoly`,
  `probHetBellPoly_eq_sum_descPochhammer_mul_partialBellPoly`,
  `probHetBell_natCast_eq_sum_choose_mul_partialBellPoly`.
- **Shifted generating-power & partial Bell identities**:
  `choose_mul_probHetBell_mul_arg_eq_partialBellPoly`,
  `sum_choose_pow_mul_probHetStirlingSecond_eq_partialBellPoly`,
  `partialBellPoly_probHetBell_eq_sum_stirlingSecond`,
  `partialBellPoly_probHetBellNumber_eq_sum_stirlingSecond`,
  `partialBellPoly_probBell_eq_sum_stirlingSecond`,
  `partialBellPoly_probLahBell_eq_sum_stirlingSecond`.
- **Smooth differentiability, Hasse derivatives & iterated derivatives**:
  `differentiable_probHetBell`, `hasDerivAt_probHetBell`,
  `deriv_probHetBell_eq_eval_derivative`, `iterated_deriv_probHetBell_eq_eval_iterate_derivative`,
  `hasseDeriv_probHetBellPoly`, `iterate_derivative_probHetBellPoly`, `iterated_deriv_probHetBell`,
  `derivative_probHetBellPoly`, `deriv_probHetBell`, `iterated_deriv_probBell`, `deriv_probBell`,
  `iterated_deriv_probLahBell`.

## Source correspondence

Source file: `TK_Kim_143.tex`:
- Section 2, Eq. `\label{38}` & Theorem 2.9 (lines 417--429):
  `probHetBell_eq_sum_partialBellPoly_degAscMoment`,
  `probHetBell_eq_completeBellPoly_mul_degAscMoment`,
  `probHetBellNumber_eq_completeBellPoly_degAscMoment`,
  `probBell_eq_sum_partialBellPoly_moment`, `probLahBell_eq_sum_partialBellPoly_degAscMoment`.
- Section 2, Eq. `\label{39}` & Theorem 2.10 (lines 430--442): `probHetBell_add_arg`,
  `probHetBellPoly_comp_add`, `probHetBellPoly_taylor`, `probBell_add_arg`, `probLahBell_add_arg`.
- Section 2, Eq. `\label{40}` & Theorem 2.11 (lines 443--456):
  `probHetBell_eq_sum_choose_mul_partialBellPoly`,
  `probHetBell_eq_sum_descPochhammer_mul_partialBellPoly`,
  `probHetBellPoly_eq_sum_descPochhammer_mul_partialBellPoly`,
  `probHetBell_natCast_eq_sum_choose_mul_partialBellPoly`.
- Section 2, Eqs. `\label{41}`--`\label{43}` & Theorem 2.12 (lines 457--482):
  `choose_mul_probHetBell_mul_arg_eq_partialBellPoly`,
  `sum_choose_pow_mul_probHetStirlingSecond_eq_partialBellPoly`.
- Section 2, Eq. `\label{44}` & Theorem 2.13 (lines 483--496):
  `partialBellPoly_probHetBell_eq_sum_stirlingSecond`,
  `partialBellPoly_probHetBellNumber_eq_sum_stirlingSecond`,
  `partialBellPoly_probBell_eq_sum_stirlingSecond`,
  `partialBellPoly_probLahBell_eq_sum_stirlingSecond`.
- Section 2, Eqs. `\label{45}`--`\label{46}` & Theorem 2.14 (lines 497--519):
  `differentiable_probHetBell`, `hasDerivAt_probHetBell`,
  `deriv_probHetBell_eq_eval_derivative`, `iterated_deriv_probHetBell_eq_eval_iterate_derivative`,
  `hasseDeriv_probHetBellPoly`, `iterate_derivative_probHetBellPoly`, `iterated_deriv_probHetBell`,
  `derivative_probHetBellPoly`, `deriv_probHetBell`, `iterated_deriv_probBell`, `deriv_probBell`,
  `iterated_deriv_probLahBell`.
-/

@[expose] public section

open Combinatorics Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2601_09964

/-! ### Formal power-series helpers for exponential substitutions -/

section PowerSeriesHelpers

private lemma exp_subst_C_mul_eq_rescale_subst (u : ℝ) {f : PowerSeries ℝ}
    (hf : PowerSeries.HasSubst f) :
    (PowerSeries.exp ℝ).subst (PowerSeries.C u * f) =
      (PowerSeries.rescale u (PowerSeries.exp ℝ)).subst f := by
  rw [PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' u) hf,
    PowerSeries.subst_smul hf, PowerSeries.subst_X hf, PowerSeries.smul_eq_C_mul]

private lemma exp_subst_C_add_mul (x y : ℝ) {f : PowerSeries ℝ} (hf : PowerSeries.HasSubst f) :
    (PowerSeries.exp ℝ).subst (PowerSeries.C (x + y) * f) =
      (PowerSeries.exp ℝ).subst (PowerSeries.C x * f) *
        (PowerSeries.exp ℝ).subst (PowerSeries.C y * f) := by
  rw [exp_subst_C_mul_eq_rescale_subst (x + y) hf, exp_subst_C_mul_eq_rescale_subst x hf,
    exp_subst_C_mul_eq_rescale_subst y hf, ← PowerSeries.subst_mul hf,
    PowerSeries.exp_mul_exp_eq_exp_add]

private lemma exp_subst_C_mul_pow (x : ℝ) (k : ℕ) {f : PowerSeries ℝ}
    (hf : PowerSeries.HasSubst f) :
    ((PowerSeries.exp ℝ).subst (PowerSeries.C x * f)) ^ k =
      (PowerSeries.exp ℝ).subst (PowerSeries.C ((k : ℝ) * x) * f) := by
  have hxf : PowerSeries.HasSubst (PowerSeries.C x * f) := hf.mul_right
  rw [← PowerSeries.subst_pow hxf, PowerSeries.exp_pow_eq_rescale_exp,
    ← exp_subst_C_mul_eq_rescale_subst (k : ℝ) hxf, ← mul_assoc, ← map_mul]

private lemma factorial_mul_coeff_probDegAscReducedEGF {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) * PowerSeries.coeff m (probDegAscReducedEGF Y μ lam) =
      degAscMoment Y μ lam m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hr_ne : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
  rw [coeff_probDegAscReducedEGF_succ, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]

end PowerSeriesHelpers

/-! ### Partial and complete exponential Bell polynomial expansions -/

section PartialBellExpansions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Partial exponential Bell polynomial expansion
$H_{n, \lambda}^Y(x) = \sum_{k=0}^{n} x^k
B_{n, k}\!\bigl(\mathbb{E}[\langle Y \rangle_{1, \lambda}], \dots,
\mathbb{E}[\langle Y \rangle_{n - k + 1, \lambda}]\bigr)$. -/
theorem probHetBell_eq_sum_partialBellPoly_degAscMoment (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x =
      ∑ k ∈ Finset.range (n + 1),
        x ^ k * incompleteBellPoly n k (fun m ↦ degAscMoment Y μ lam m) := by
  rw [probHetBell_eq_sum_probHetStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probHetStirlingSecond_eq_partialBellPoly, mul_comm]

/-- Complete exponential Bell polynomial representation
$H_{n, \lambda}^Y(x) = B_n\!\bigl(x\,\mathbb{E}[\langle Y \rangle_{1, \lambda}], \dots,
x\,\mathbb{E}[\langle Y \rangle_{n, \lambda}]\bigr)$. -/
theorem probHetBell_eq_completeBellPoly_mul_degAscMoment (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x = completeBellPoly n (fun m ↦ x * degAscMoment Y μ lam m) := by
  rw [probHetBell_eq_sum_partialBellPoly_degAscMoment, completeBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ (incompleteBellPoly_smul n k x _).symm

/-- Complete exponential Bell polynomial representation
$H_{n, \lambda}^Y = B_n\!\bigl(\mathbb{E}[\langle Y \rangle_{1, \lambda}], \dots,
\mathbb{E}[\langle Y \rangle_{n, \lambda}]\bigr)$ for probabilistic heterogeneous Bell numbers. -/
theorem probHetBellNumber_eq_completeBellPoly_degAscMoment (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) :
    probHetBellNumber Y μ lam n = completeBellPoly n (fun m ↦ degAscMoment Y μ lam m) := by
  simpa only [probHetBellNumber_def, one_mul] using
    probHetBell_eq_completeBellPoly_mul_degAscMoment Y μ lam n 1

/-- Classical $\lambda = 0$ specialization
$\phi_n^Y(x) = \sum_{k=0}^{n} x^k B_{n, k}\!\bigl(\mathbb{E}[Y], \mathbb{E}[Y^2], \dots\bigr)$
for probabilistic Bell polynomials. -/
theorem probBell_eq_sum_partialBellPoly_moment (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probBell Y μ n x =
      ∑ k ∈ Finset.range (n + 1), x ^ k * incompleteBellPoly n k (fun m ↦ moment Y m μ) := by
  simpa only [probHetBell_zero_lam, degAscMoment_zero_lam] using
    probHetBell_eq_sum_partialBellPoly_degAscMoment Y μ 0 n x

/-- Classical $\lambda = 1$ specialization
$\mathrm{LB}_n^Y(x) = \sum_{k=0}^{n} x^k
B_{n, k}\!\bigl(\mathbb{E}[\langle Y \rangle_{1, 1}], \dots\bigr)$
for probabilistic Lah--Bell polynomials. -/
theorem probLahBell_eq_sum_partialBellPoly_degAscMoment (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ)
    (x : ℝ) :
    probLahBell Y μ n x =
      ∑ k ∈ Finset.range (n + 1),
        x ^ k * incompleteBellPoly n k (fun m ↦ degAscMoment Y μ 1 m) := by
  simpa only [probHetBell_one_lam] using
    probHetBell_eq_sum_partialBellPoly_degAscMoment Y μ 1 n x

end PartialBellExpansions

/-! ### Binomial argument-addition identities -/

section BinomialAddition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Binomial argument-addition identity
$H_{n, \lambda}^Y(x + y) = \sum_{k=0}^{n} \binom{n}{k} H_{k, \lambda}^Y(x)
H_{n - k, \lambda}^Y(y)$ for probabilistic heterogeneous Bell polynomials. -/
theorem probHetBell_add_arg (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x y : ℝ) :
    probHetBell Y μ lam n (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probHetBell Y μ lam k x * probHetBell Y μ lam (n - k) y := by
  let f : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
  have hf : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_probDegAscReducedEGF Y μ lam)
  rw [probHetBell_def, exp_subst_C_add_mul x y hf, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.factorial : ℝ) =
      (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  rw [hch, probHetBell_def, probHetBell_def]
  ring

/-- Polynomial composition addition identity
$H_{n, \lambda}^Y(p + q) = \sum_{k=0}^{n} \binom{n}{k} H_{k, \lambda}^Y(p)
H_{n - k, \lambda}^Y(q)$ in $\mathbb{R}[X]$. -/
theorem probHetBellPoly_comp_add (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (p q : ℝ[X]) :
    (probHetBellPoly Y μ lam n).comp (p + q) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.choose k : ℝ) * (probHetBellPoly Y μ lam k).comp p *
          (probHetBellPoly Y μ lam (n - k)).comp q := by
  refine Polynomial.funext fun r ↦ ?_
  simp only [Polynomial.eval_comp, Polynomial.eval_add, eval_probHetBellPoly,
    probHetBell_add_arg, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

/-- Taylor-shift expansion
$H_{n, \lambda}^Y(X + x) = \sum_{k=0}^{n} \binom{n}{k} H_{k, \lambda}^Y(x)\,
H_{n - k, \lambda}^Y(X)$ in $\mathbb{R}[X]$. -/
theorem probHetBellPoly_taylor (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x : ℝ) :
    Polynomial.taylor x (probHetBellPoly Y μ lam n) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℝ) * probHetBell Y μ lam k x) *
          probHetBellPoly Y μ lam (n - k) := by
  rw [Polynomial.taylor_apply, add_comm Polynomial.X (Polynomial.C x),
    probHetBellPoly_comp_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.comp_C, eval_probHetBellPoly, Polynomial.comp_X, map_mul, mul_assoc]

/-- Classical $\lambda = 0$ binomial argument-addition identity
$\phi_n^Y(x + y) = \sum_{k=0}^{n} \binom{n}{k} \phi_k^Y(x) \phi_{n - k}^Y(y)$ for probabilistic
Bell polynomials. -/
theorem probBell_add_arg (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x y : ℝ) :
    probBell Y μ n (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probBell Y μ k x * probBell Y μ (n - k) y := by
  simpa only [probHetBell_zero_lam] using probHetBell_add_arg Y μ 0 n x y

/-- Classical $\lambda = 1$ binomial argument-addition identity
$\mathrm{LB}_n^Y(x + y) = \sum_{k=0}^{n} \binom{n}{k} \mathrm{LB}_k^Y(x) \mathrm{LB}_{n - k}^Y(y)$
for probabilistic Lah--Bell polynomials. -/
theorem probLahBell_add_arg (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x y : ℝ) :
    probLahBell Y μ n (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probLahBell Y μ k x * probLahBell Y μ (n - k) y := by
  simpa only [probHetBell_one_lam] using probHetBell_add_arg Y μ 1 n x y

end BinomialAddition

/-! ### Generalized binomial and falling-factorial Bell-number expansions -/

section BinomialBellNumberExpansion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Generalized binomial expansion
$H_{n, \lambda}^Y(x) = \sum_{k=0}^{n} \binom{x}{k} k!\,
B_{n, k}\!\bigl(H_{1, \lambda}^Y, H_{2, \lambda}^Y, \dots, H_{n - k + 1, \lambda}^Y\bigr)$
expressing `probHetBell` in terms of `Ring.choose` and `probHetBellNumber`. -/
theorem probHetBell_eq_sum_choose_mul_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose x k * (k.factorial : ℝ) *
          incompleteBellPoly n k (fun m ↦ probHetBellNumber Y μ lam m) := by
  let f : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
  have hf0 : PowerSeries.constantCoeff f = 0 := constantCoeff_probDegAscReducedEGF Y μ lam
  have hf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  let g : PowerSeries ℝ := (PowerSeries.exp ℝ - 1).subst f
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero hf0 _ (by simp)]
  have hsubst : (PowerSeries.exp ℝ).subst (PowerSeries.C x * f) =
      (PowerSeries.binomialSeries ℝ x).subst g := by
    rw [exp_subst_C_mul_eq_rescale_subst x hf, ← PowerSeries.subst_binomialSeries_exp_sub_one x,
      PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hf]
  rw [probHetBell_def, hsubst,
    factorial_mul_coeff_subst_eq_sum_incompleteBellPoly _ hg0 n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, mul_comm (k.factorial : ℝ)]
  congr 1
  refine incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
  have hg_eq : g = (PowerSeries.exp ℝ).subst f - 1 := by
    dsimp only [g]
    rw [PowerSeries.subst_sub hf, ← PowerSeries.coe_substAlgHom hf, map_one]
  rw [hg_eq, map_sub, PowerSeries.coeff_one, ite_eq_right hm0, sub_zero, probHetBellNumber_def,
    probHetBell_def, map_one, one_mul]

/-- Falling-factorial expansion
$H_{n, \lambda}^Y(x) = \sum_{k=0}^{n} x^{\underline{k}}\,
B_{n, k}\!\bigl(H_{1, \lambda}^Y, H_{2, \lambda}^Y, \dots, H_{n - k + 1, \lambda}^Y\bigr)$. -/
theorem probHetBell_eq_sum_descPochhammer_mul_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x =
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ k).eval x *
          incompleteBellPoly n k (fun m ↦ probHetBellNumber Y μ lam m) := by
  rw [probHetBell_eq_sum_choose_mul_partialBellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpoch := PowerSeries.factorial_mul_coeff_binomialSeries x k
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, mul_comm] at hpoch
  rw [hpoch]

/-- Falling-Pochhammer basis expansion
$H_{n, \lambda}^Y(X) = \sum_{k=0}^{n}
B_{n, k}\!\bigl(H_{1, \lambda}^Y, \dots, H_{n - k + 1, \lambda}^Y\bigr)\, X^{\underline{k}}$
in $\mathbb{R}[X]$. -/
theorem probHetBellPoly_eq_sum_descPochhammer_mul_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (n : ℕ) :
    probHetBellPoly Y μ lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (incompleteBellPoly n k (fun m ↦ probHetBellNumber Y μ lam m)) *
          descPochhammer ℝ k := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_probHetBellPoly, probHetBell_eq_sum_descPochhammer_mul_partialBellPoly,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- Natural-number argument specialization
$H_{n, \lambda}^Y(m) = \sum_{k=0}^{n} \binom{m}{k} k!\,
B_{n, k}\!\bigl(H_{1, \lambda}^Y, \dots, H_{n - k + 1, \lambda}^Y\bigr)$ for $m \in \mathbb{N}$. -/
theorem probHetBell_natCast_eq_sum_choose_mul_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (n m : ℕ) :
    probHetBell Y μ lam n (m : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (m.choose k : ℝ) * (k.factorial : ℝ) *
          incompleteBellPoly n k (fun j ↦ probHetBellNumber Y μ lam j) := by
  rw [probHetBell_eq_sum_choose_mul_partialBellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.choose_natCast]

end BinomialBellNumberExpansion

/-! ### Shifted generating-power and partial Bell polynomial identities -/

section ShiftedPowerAndPartialBell

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rescaled Bell polynomial evaluation
$\binom{n}{k} H_{n - k, \lambda}^Y(k x) =
B_{n, k}\!\bigl(H_{0, \lambda}^Y(x), 2 H_{1, \lambda}^Y(x), \dots,
(n - k + 1) H_{n - k, \lambda}^Y(x)\bigr)$ for $0 \le k \le n$. -/
theorem choose_mul_probHetBell_mul_arg_eq_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    {n k : ℕ} (x : ℝ) (hkn : k ≤ n) :
    (n.choose k : ℝ) * probHetBell Y μ lam (n - k) ((k : ℝ) * x) =
      incompleteBellPoly n k (fun m ↦ (m : ℝ) * probHetBell Y μ lam (m - 1) x) := by
  let f : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
  have hf : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_probDegAscReducedEGF Y μ lam)
  let h : PowerSeries ℝ := PowerSeries.X * (PowerSeries.exp ℝ).subst (PowerSeries.C x * f)
  have hh0 : PowerSeries.constantCoeff h = 0 := by simp [h]
  have hpow : h ^ k =
      PowerSeries.X ^ k * (PowerSeries.exp ℝ).subst (PowerSeries.C ((k : ℝ) * x) * f) := by
    rw [mul_pow, exp_subst_C_mul_pow x k hf]
  have hlhs : (n.factorial : ℝ) * PowerSeries.coeff n (h ^ k) =
      (k.factorial : ℝ) * ((n.choose k : ℝ) * probHetBell Y μ lam (n - k) ((k : ℝ) * x)) := by
    have hcoeff : PowerSeries.coeff n (h ^ k) =
        PowerSeries.coeff (n - k)
          ((PowerSeries.exp ℝ).subst (PowerSeries.C ((k : ℝ) * x) * f)) := by
      conv_lhs => rw [hpow, ← Nat.sub_add_cancel hkn, PowerSeries.coeff_X_pow_mul]
    have hch : (n.factorial : ℝ) =
        (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
    rw [hcoeff, hch, probHetBell_def]
    ring
  have hrhs : (n.factorial : ℝ) * PowerSeries.coeff n (h ^ k) =
      (k.factorial : ℝ) *
        incompleteBellPoly n k (fun m ↦ (m : ℝ) * probHetBell Y μ lam (m - 1) x) := by
    have hcongr :
        incompleteBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m h) =
          incompleteBellPoly n k (fun m ↦ (m : ℝ) * probHetBell Y μ lam (m - 1) x) := by
      refine incompleteBellPoly_congr fun m hm1 _ ↦ ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, probHetBell_def]
      have hc : PowerSeries.coeff (r + 1) h =
          PowerSeries.coeff r ((PowerSeries.exp ℝ).subst (PowerSeries.C x * f)) := by
        dsimp only [h]
        exact PowerSeries.coeff_succ_X_mul r _
      rw [hc, mul_assoc]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← hcongr, ← factorial_mul_coeff_pow_eq_incompleteBellPoly hh0 n k, PowerSeries.coeff_smul,
      smul_eq_mul, map_inv₀, map_natCast]
    field_simp [hk_ne]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (hlhs.symm.trans hrhs)

/-- Shifted generating-power identity
$\sum_{j=0}^{n - k} \binom{n}{k} k^j x^j H_\lambda^Y(n - k, j) =
B_{n, k}\!\bigl(H_{0, \lambda}^Y(x), 2 H_{1, \lambda}^Y(x), \dots,
(n - k + 1) H_{n - k, \lambda}^Y(x)\bigr)$ for $0 \le k \le n$. -/
theorem sum_choose_pow_mul_probHetStirlingSecond_eq_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) {n k : ℕ} (x : ℝ) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * (k : ℝ) ^ j * x ^ j * probHetStirlingSecond Y μ lam (n - k) j =
      incompleteBellPoly n k (fun m ↦ (m : ℝ) * probHetBell Y μ lam (m - 1) x) := by
  rw [← choose_mul_probHetBell_mul_arg_eq_partialBellPoly Y μ lam x hkn,
    probHetBell_eq_sum_probHetStirlingSecond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

/-- Partial Bell polynomial composition identity
$B_{n, k}\!\bigl(H_{1, \lambda}^Y(x), H_{2, \lambda}^Y(x), \dots, H_{n - k + 1, \lambda}^Y(x)\bigr)
= \sum_{j=k}^{n} \genfrac{\{}{\}}{0pt}{}{j}{k} H_\lambda^Y(n, j) x^j$. -/
theorem partialBellPoly_probHetBell_eq_sum_stirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n k : ℕ) (x : ℝ) :
    incompleteBellPoly n k (fun m ↦ probHetBell Y μ lam m x) =
      ∑ j ∈ Finset.Icc k n,
        (Nat.stirlingSecond j k : ℝ) * probHetStirlingSecond Y μ lam n j * x ^ j := by
  let f : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
  have hf0 : PowerSeries.constantCoeff f = 0 := constantCoeff_probDegAscReducedEGF Y μ lam
  let u : PowerSeries ℝ := PowerSeries.C x * f
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, hf0]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  let g : PowerSeries ℝ := (PowerSeries.exp ℝ - 1).subst u
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero hu0 _ (by simp)]
  have hlhs : incompleteBellPoly n k (fun m ↦ probHetBell Y μ lam m x) =
      (n.factorial : ℝ) *
        PowerSeries.coeff n (algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ • g ^ k) := by
    rw [factorial_mul_coeff_pow_eq_incompleteBellPoly hg0 n k]
    refine incompleteBellPoly_congr fun m hm1 _ ↦ ?_
    have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
    have hg_eq : g = (PowerSeries.exp ℝ).subst u - 1 := by
      dsimp only [g]
      rw [PowerSeries.subst_sub hu, ← PowerSeries.coe_substAlgHom hu, map_one]
    rw [hg_eq, map_sub, PowerSeries.coeff_one, ite_eq_right hm0, sub_zero, probHetBell_def]
  have hsmul : algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ • g ^ k =
      (PowerSeries.stirlingSecondPow ℝ k).subst u := by
    rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, one_div,
      PowerSeries.subst_smul hu, PowerSeries.subst_pow hu]
  have hsum_range : (n.factorial : ℝ) *
        PowerSeries.coeff n ((PowerSeries.stirlingSecondPow ℝ k).subst u) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond j k : ℝ) * probHetStirlingSecond Y μ lam n j * x ^ j := by
    rw [factorial_mul_coeff_subst_eq_sum_incompleteBellPoly _ hu0 n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hst : (j.factorial : ℝ) * PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ k) =
        (Nat.stirlingSecond j k : ℝ) := by
      rw [PowerSeries.coeff_stirlingSecondPow, map_div₀, map_natCast, map_natCast,
        mul_div_cancel₀ _ hj_ne]
    have hbell : incompleteBellPoly n j (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m u) =
        x ^ j * probHetStirlingSecond Y μ lam n j := by
      have hcongr : incompleteBellPoly n j (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m u) =
          incompleteBellPoly n j (fun m ↦ x * degAscMoment Y μ lam m) :=
        incompleteBellPoly_congr fun m hm1 _ ↦ by
          rw [PowerSeries.coeff_C_mul, mul_left_comm,
            factorial_mul_coeff_probDegAscReducedEGF Y μ lam hm1]
      rw [hcongr, incompleteBellPoly_smul, ← probHetStirlingSecond_eq_partialBellPoly]
    rw [hst, hbell]
    ring
  rw [hlhs, hsmul, hsum_range]
  by_cases hkn : k ≤ n
  · symm
    refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hj).2; omega)) fun j hj hnot ↦ ?_
    have hjk : j < k := by simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hj hnot; omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hjk]
  · rw [Finset.Icc_eq_empty hkn, Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := by have := Finset.mem_range.mp hj; omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hjk]

/-- Partial Bell polynomial identity
$B_{n, k}\!\bigl(H_{1, \lambda}^Y, H_{2, \lambda}^Y, \dots, H_{n - k + 1, \lambda}^Y\bigr) =
\sum_{j=k}^{n} \genfrac{\{}{\}}{0pt}{}{j}{k} H_\lambda^Y(n, j)$ for probabilistic heterogeneous
Bell numbers. -/
theorem partialBellPoly_probHetBellNumber_eq_sum_stirlingSecond (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (n k : ℕ) :
    incompleteBellPoly n k (fun m ↦ probHetBellNumber Y μ lam m) =
      ∑ j ∈ Finset.Icc k n, (Nat.stirlingSecond j k : ℝ) * probHetStirlingSecond Y μ lam n j := by
  simpa only [probHetBellNumber_def, one_pow, mul_one] using
    partialBellPoly_probHetBell_eq_sum_stirlingSecond Y μ lam n k 1

/-- Classical $\lambda = 0$ specialization
$B_{n, k}\!\bigl(\phi_1^Y(x), \dots, \phi_{n - k + 1}^Y(x)\bigr) =
\sum_{j=k}^{n} \genfrac{\{}{\}}{0pt}{}{j}{k} \genfrac{\{}{\}}{0pt}{}{n}{j}_Y x^j$ for
probabilistic Bell polynomials. -/
theorem partialBellPoly_probBell_eq_sum_stirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ)
    (x : ℝ) :
    incompleteBellPoly n k (fun m ↦ probBell Y μ m x) =
      ∑ j ∈ Finset.Icc k n, (Nat.stirlingSecond j k : ℝ) * probStirlingSecond Y μ n j * x ^ j := by
  simpa only [probHetBell_zero_lam, probHetStirlingSecond_zero_lam] using
    partialBellPoly_probHetBell_eq_sum_stirlingSecond Y μ 0 n k x

/-- Classical $\lambda = 1$ specialization
$B_{n, k}\!\bigl(\mathrm{LB}_1^Y(x), \dots, \mathrm{LB}_{n - k + 1}^Y(x)\bigr) =
\sum_{j=k}^{n} \genfrac{\{}{\}}{0pt}{}{j}{k} L^Y(n, j) x^j$ for probabilistic Lah--Bell
polynomials. -/
theorem partialBellPoly_probLahBell_eq_sum_stirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ)
    (x : ℝ) :
    incompleteBellPoly n k (fun m ↦ probLahBell Y μ m x) =
      ∑ j ∈ Finset.Icc k n, (Nat.stirlingSecond j k : ℝ) * probLahNumber Y μ n j * x ^ j := by
  simpa only [probHetBell_one_lam, probHetStirlingSecond_one_lam] using
    partialBellPoly_probHetBell_eq_sum_stirlingSecond Y μ 1 n k x

end ShiftedPowerAndPartialBell

/-! ### Higher and first derivatives of probabilistic heterogeneous Bell polynomials -/

section Derivatives

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma iter_deriv_eval_eq_eval_iter_derivative (p : ℝ[X]) (k : ℕ) :
    (deriv^[k] fun y ↦ p.eval y) = fun y ↦ (Polynomial.derivative^[k] p).eval y := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, show (deriv fun y ↦ p.eval y) = fun y ↦ p.derivative.eval y
      from _root_.funext fun _ ↦ p.deriv, ih p.derivative, ← Function.iterate_succ_apply]

/-- Smooth differentiability of $y \mapsto H_{n, \lambda}^Y(y)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_probHetBell (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    Differentiable ℝ fun y ↦ probHetBell Y μ lam n y := by
  simp_rw [← eval_probHetBellPoly]
  exact (probHetBellPoly Y μ lam n).differentiable

/-- Exact point derivative `HasDerivAt` of $y \mapsto H_{n, \lambda}^Y(y)$ via the formal
polynomial derivative of `probHetBellPoly`. -/
theorem hasDerivAt_probHetBell (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ probHetBell Y μ lam n y)
      ((Polynomial.derivative (probHetBellPoly Y μ lam n)).eval x) x := by
  simp_rw [← eval_probHetBellPoly]
  exact (probHetBellPoly Y μ lam n).hasDerivAt x

/-- Analytic--algebraic first-derivative bridge
$\frac{\mathrm{d}}{\mathrm{d}x} H_{n, \lambda}^Y(x) =
\bigl(\frac{\mathrm{d}}{\mathrm{d}X} H_{n, \lambda}^Y(X)\bigr)(x)$. -/
theorem deriv_probHetBell_eq_eval_derivative (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ)
    (x : ℝ) :
    deriv (fun y ↦ probHetBell Y μ lam n y) x =
      (Polynomial.derivative (probHetBellPoly Y μ lam n)).eval x :=
  (hasDerivAt_probHetBell Y μ lam n x).deriv

/-- Analytic--algebraic iterated-derivative bridge
$\bigl(\frac{\mathrm{d}}{\mathrm{d}x}\bigr)^k H_{n, \lambda}^Y(x) =
\bigl(\bigl(\frac{\mathrm{d}}{\mathrm{d}X}\bigr)^k H_{n, \lambda}^Y(X)\bigr)(x)$. -/
theorem iterated_deriv_probHetBell_eq_eval_iterate_derivative (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (n k : ℕ) (x : ℝ) :
    (deriv^[k] fun y ↦ probHetBell Y μ lam n y) x =
      (Polynomial.derivative^[k] (probHetBellPoly Y μ lam n)).eval x := by
  simp_rw [← eval_probHetBellPoly]
  exact congrFun (iter_deriv_eval_eq_eval_iter_derivative (probHetBellPoly Y μ lam n) k) x

/-- Algebraic $k$-th Hasse derivative identity
$\mathcal{D}^{(k)} H_{n, \lambda}^Y(X) = \sum_{j=0}^{n - k} \binom{n}{j} H_{j, \lambda}^Y(X)
H_\lambda^Y(n - j, k)$ in $\mathbb{R}[X]$ for $0 \le k \le n$. -/
theorem hasseDeriv_probHetBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) {n k : ℕ}
    (hkn : k ≤ n) :
    Polynomial.hasseDeriv k (probHetBellPoly Y μ lam n) =
      ∑ j ∈ Finset.range (n - k + 1),
        Polynomial.C (n.choose j : ℝ) * probHetBellPoly Y μ lam j *
          Polynomial.C (probHetStirlingSecond Y μ lam (n - j) k) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [← Polynomial.taylor_coeff, probHetBellPoly_taylor, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, coeff_probHetBellPoly]
  have hsplit : n + 1 = (n - k + 1) + k := by
    rw [add_right_comm, Nat.sub_add_cancel hkn]
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ i ∈ Finset.range k,
      (n.choose (n - k + 1 + i) : ℝ) * probHetBell Y μ lam (n - k + 1 + i) x *
        probHetStirlingSecond Y μ lam (n - (n - k + 1 + i)) k = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      rw [probHetStirlingSecond_eq_zero_of_lt Y μ lam (by omega), mul_zero]
  rw [htail, add_zero, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_probHetBellPoly]

/-- Algebraic $k$-th formal derivative identity
$\bigl(\frac{\mathrm{d}}{\mathrm{d}X}\bigr)^k H_{n, \lambda}^Y(X) =
k! \sum_{j=0}^{n - k} \binom{n}{j} H_{j, \lambda}^Y(X) H_\lambda^Y(n - j, k)$
in $\mathbb{R}[X]$ for $0 \le k \le n$. -/
theorem iterate_derivative_probHetBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) {n k : ℕ}
    (hkn : k ≤ n) :
    Polynomial.derivative^[k] (probHetBellPoly Y μ lam n) =
      Polynomial.C (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          Polynomial.C (n.choose j : ℝ) * probHetBellPoly Y μ lam j *
            Polynomial.C (probHetStirlingSecond Y μ lam (n - j) k) := by
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    hasseDeriv_probHetBellPoly Y μ lam hkn, ← Nat.cast_smul_eq_nsmul ℝ, Polynomial.smul_eq_C_mul]

/-- Higher-derivative identity
$\bigl(\frac{\mathrm{d}}{\mathrm{d}x}\bigr)^k H_{n, \lambda}^Y(x) =
k! \sum_{j=0}^{n - k} \binom{n}{j} H_{j, \lambda}^Y(x) H_\lambda^Y(n - j, k)$
for $0 \le k \le n$. -/
theorem iterated_deriv_probHetBell (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) {n k : ℕ} (x : ℝ)
    (hkn : k ≤ n) :
    (deriv^[k] fun y ↦ probHetBell Y μ lam n y) x =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probHetBell Y μ lam j x *
            probHetStirlingSecond Y μ lam (n - j) k := by
  rw [iterated_deriv_probHetBell_eq_eval_iterate_derivative,
    iterate_derivative_probHetBellPoly Y μ lam hkn]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    eval_probHetBellPoly]

/-- Algebraic first-derivative identity
$\frac{\mathrm{d}}{\mathrm{d}X} H_{n, \lambda}^Y(X) =
\sum_{j=0}^{n - 1} \binom{n}{j} \mathbb{E}[\langle Y \rangle_{n - j, \lambda}]\,
H_{j, \lambda}^Y(X)$ in $\mathbb{R}[X]$ for all $n \ge 0$. -/
theorem derivative_probHetBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    Polynomial.derivative (probHetBellPoly Y μ lam n) =
      ∑ j ∈ Finset.range n,
        Polynomial.C (n.choose j : ℝ) * Polynomial.C (degAscMoment Y μ lam (n - j)) *
          probHetBellPoly Y μ lam j := by
  rcases n with _ | m
  · have h0 : probHetBellPoly Y μ lam 0 = 1 := by simp [probHetBellPoly_def]
    simp [h0]
  · have h1 := iterate_derivative_probHetBellPoly Y μ lam (Nat.succ_pos m)
    simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, map_one, one_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    rw [probHetStirlingSecond_one_right Y μ lam (by omega : 1 ≤ m + 1 - j)]
    ring

/-- First-derivative identity
$\frac{\mathrm{d}}{\mathrm{d}x} H_{n, \lambda}^Y(x) =
\sum_{j=0}^{n - 1} \binom{n}{j} \mathbb{E}[\langle Y \rangle_{n - j, \lambda}]\,
H_{j, \lambda}^Y(x)$ for all $n \ge 0$. -/
theorem deriv_probHetBell (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x : ℝ) :
    deriv (fun y ↦ probHetBell Y μ lam n y) x =
      ∑ j ∈ Finset.range n,
        (n.choose j : ℝ) * degAscMoment Y μ lam (n - j) * probHetBell Y μ lam j x := by
  rw [deriv_probHetBell_eq_eval_derivative, derivative_probHetBellPoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_probHetBellPoly]

/-- Classical $\lambda = 0$ higher-derivative identity
$\bigl(\frac{\mathrm{d}}{\mathrm{d}x}\bigr)^k \phi_n^Y(x) =
k! \sum_{j=0}^{n - k} \binom{n}{j} \phi_j^Y(x) \genfrac{\{}{\}}{0pt}{}{n - j}{k}_Y$
for $0 \le k \le n$. -/
theorem iterated_deriv_probBell (Y : Ω → ℝ) (μ : Measure Ω) {n k : ℕ} (x : ℝ) (hkn : k ≤ n) :
    (deriv^[k] fun y ↦ probBell Y μ n y) x =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probBell Y μ j x * probStirlingSecond Y μ (n - j) k := by
  simpa only [probHetBell_zero_lam, probHetStirlingSecond_zero_lam] using
    iterated_deriv_probHetBell Y μ 0 x hkn

/-- Classical $\lambda = 0$ first-derivative identity
$\frac{\mathrm{d}}{\mathrm{d}x} \phi_n^Y(x) =
\sum_{j=0}^{n - 1} \binom{n}{j} \mathbb{E}[Y^{n - j}]\, \phi_j^Y(x)$ for all $n \ge 0$. -/
theorem deriv_probBell (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    deriv (fun y ↦ probBell Y μ n y) x =
      ∑ j ∈ Finset.range n, (n.choose j : ℝ) * moment Y (n - j) μ * probBell Y μ j x := by
  simpa only [probHetBell_zero_lam, degAscMoment_zero_lam] using deriv_probHetBell Y μ 0 n x

/-- Classical $\lambda = 1$ higher-derivative identity
$\bigl(\frac{\mathrm{d}}{\mathrm{d}x}\bigr)^k \mathrm{LB}_n^Y(x) =
k! \sum_{j=0}^{n - k} \binom{n}{j} \mathrm{LB}_j^Y(x) L^Y(n - j, k)$ for $0 \le k \le n$. -/
theorem iterated_deriv_probLahBell (Y : Ω → ℝ) (μ : Measure Ω) {n k : ℕ} (x : ℝ) (hkn : k ≤ n) :
    (deriv^[k] fun y ↦ probLahBell Y μ n y) x =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probLahBell Y μ j x * probLahNumber Y μ (n - j) k := by
  simpa only [probHetBell_one_lam, probHetStirlingSecond_one_lam] using
    iterated_deriv_probHetBell Y μ 1 x hkn

end Derivatives

end Papers.arxiv_2601_09964
