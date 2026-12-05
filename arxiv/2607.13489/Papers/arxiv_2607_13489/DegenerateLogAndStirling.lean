module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Study on
   Morgan-Voyce type polynomials with Euler-Seidel algorithm", arXiv:2607.13489,
   https://arxiv.org/abs/2607.13489v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13489/README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.HeterogeneousStirling
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Algebra.Module.Rat

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Generating Functions, Degenerate Logarithms, and Stirling/Bell Bridges

This module formalizes the exponential generating function, degenerate logarithm, degenerate
Stirling, and Bell polynomial preliminaries from Section 2 (lines 98–141) of Taekyun Kim and
Dae San Kim, *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm*
(`arXiv:2607.13489v1`), under standard Lean axioms, building directly on canonical `PaperLib`
carriers (`PowerSeries.egf`, `PowerSeries.degExp`, `Real.degenerateExp`,
`PowerSeries.negDegLogSub`, `Combinatorics.degUnsignedStirlingFirst`, `degenerateStirlingSecond`,
`Combinatorics.touchardBellPoly`, and `Polynomial.degenerateBell`).

## Main declarations

- `Papers.arxiv_2607_13489.degExp_eq_egf`: representation of `PowerSeries.degExp` via canonical
  `PowerSeries.egf`.
- `Papers.arxiv_2607_13489.degLogOneAdd`,
  `Papers.arxiv_2607_13489.degLogOneAdd_eq_neg_rescale_negDegLogSub`,
  `Papers.arxiv_2607_13489.C_mul_degLogOneAdd_eq_binomialSeries_sub_one`,
  `Papers.arxiv_2607_13489.subst_degExp_degLogOneAdd`,
  `Papers.arxiv_2607_13489.subst_degExp_one_degLogOneAdd`,
  `Papers.arxiv_2607_13489.subst_degLogOneAdd_degExp_sub_one`,
  `Papers.arxiv_2607_13489.subst_degExp_one_negDegLogSub`: compositional-inverse formal
  degenerate logarithm $\log_\lambda(1 + X) = \frac{1}{\lambda}((1 + X)^\lambda - 1)$, its link
  to `PowerSeries.negDegLogSub`, and its two-sided formal inversions with `PowerSeries.degExp`.
- `Papers.arxiv_2607_13489.degenerateLog`,
  `Papers.arxiv_2607_13489.degenerateLog_degenerateExp`,
  `Papers.arxiv_2607_13489.degenerateExp_degenerateLog`,
  `Papers.arxiv_2607_13489.tendsto_degenerateLog_zero`,
  `Papers.arxiv_2607_13489.hasSum_degenerateLog_one_add`,
  `Papers.arxiv_2607_13489.degenerateLog_eq2_printed_zero_term_disproof`: real degenerate
  logarithm $\log_\lambda(t)$, real compositional inversions with `Real.degenerateExp`, classical
  limit $\lambda \to 0$, convergent Taylor series over $k \ge 1$, and disproof of the $k = 0$
  lower summation bound printed in the source formula.
- `Papers.arxiv_2607_13489.egf_degUnsignedStirlingFirst`,
  `Papers.arxiv_2607_13489.egf_degenerateStirlingSecond`,
  `Papers.arxiv_2607_13489.tendsto_degUnsignedStirlingFirst_zero`,
  `Papers.arxiv_2607_13489.tendsto_neg_degenerateLog_pow_div_factorial_zero`,
  `Papers.arxiv_2607_13489.tendsto_degenerateExp_sub_one_pow_div_factorial_zero`,
  `Papers.arxiv_2607_13489.eval_degenerateBell_zero`,
  `Papers.arxiv_2607_13489.egf_touchardBellPoly`: generating series and $\lambda \to 0$ limit
  bridges for `Combinatorics.degUnsignedStirlingFirst`, `degenerateStirlingSecond`, and
  `Combinatorics.touchardBellPoly`.

## Source correspondence

Source file: `TK_Kim.tex`, Section 2 (lines 98–141):

- Eq. (1) & $\lambda \to 0$ limit (lines 100–111): imported from `PowerSeries.degExp`,
  `Real.degenerateExp`, `Real.hasSum_degenerateExp`, and `Real.tendsto_degenerateExp_zero`;
  bridged to canonical `PowerSeries.egf` via `degExp_eq_egf`.
- Eq. (2) & compositional inversion (lines 112–119): `degLogOneAdd`,
  `degLogOneAdd_eq_neg_rescale_negDegLogSub`, `C_mul_degLogOneAdd_eq_binomialSeries_sub_one`,
  `degLogOneAdd_eq_inv_mul_binomialSeries_sub_one`,
  `coeff_degLogOneAdd_eq_pow_mul_degenerateDescFactorial`, `subst_degExp_degLogOneAdd`,
  `subst_degExp_one_degLogOneAdd`, `subst_degLogOneAdd_degExp_sub_one`,
  `subst_degExp_neg_degLogOneAdd_neg`, `subst_degExp_one_negDegLogSub`, `degenerateLog`,
  `degenerateLog_degenerateExp`, `degenerateExp_degenerateLog`, `tendsto_degenerateLog_zero`,
  `hasSum_degenerateLog_one_add`.
- Eqs. (3)–(6) & $\lambda \to 0$ limits (lines 120–141): uses canonical
  `Combinatorics.degUnsignedStirlingFirst` and `degenerateStirlingSecond`; bridges via
  `sum_degenerateDescFactorial_one_mul_degUnsignedStirlingFirst_neg`,
  `egf_degUnsignedStirlingFirst`, `egf_degenerateStirlingSecond`,
  `tendsto_degUnsignedStirlingFirst_zero`, `Real.tendsto_degenerateStirlingSecond_zero`,
  `tendsto_neg_degenerateLog_pow_div_factorial_zero`,
  `tendsto_degenerateExp_sub_one_pow_div_factorial_zero`, `eval_degenerateBell_zero`,
  `egf_degenerateBellPoly`, `egf_touchardBellPoly`.

## Formalization Notes

- Section 2, Eq. (2) (`arXiv:2607.13489v1`, line 118): the Taylor expansion of
  $\log_\lambda(1 + t) = \frac{1}{\lambda}((1 + t)^\lambda - 1)$ is written with lower summation
  index $k = 0$, $\sum_{k=0}^{\infty} \frac{\lambda^{k-1}(1)_{k, 1/\lambda}}{k!} t^k$. Because
  $(1)_{0, 1/\lambda} = 1$, the $k = 0$ summand equals $\lambda^{-1} \neq 0$, whereas
  $\log_\lambda(1 + 0) = 0$. This discrepancy at $t = 0$ for every nonzero $\lambda \in \mathbb{R}$
  is recorded in `degenerateLog_eq2_printed_zero_term_disproof`, and the series starting at $k = 1$
  ($k = m + 1$ for $m \in \mathbb{N}$) is proved in `hasSum_degenerateLog_one_add`.
-/

public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Formal exponential generating function bridge -/

private lemma inv_factorial_succ_mul_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * ((n : R) + 1) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
  have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [hn1, ← map_mul, Nat.factorial_succ]; congr 1
  have hn0 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

/-- Representation of `PowerSeries.degExp` via canonical `PowerSeries.egf`. -/
theorem degExp_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    PowerSeries.degExp lam x = PowerSeries.egf (fun n ↦ degenerateDescFactorial lam x n) := by
  ext n; simp [Algebra.smul_def, one_div]

/-! ### Compositional-inverse degenerate logarithm -/

section DegLogOneAdd

private lemma eval_descPochhammer_succ_eq_mul_prod_Icc {A : Type*} [CommRing A]
    (lam : A) (m : ℕ) :
    (descPochhammer A (m + 1)).eval lam = lam * ∏ j ∈ Finset.Icc 1 m, (lam - (j : A)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, mul_assoc]; congr 1
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one]

private lemma eval_descPochhammer_sub_one_eq_prod_Icc {A : Type*} [CommRing A]
    (lam : A) (n : ℕ) :
    (descPochhammer A n).eval (lam - 1) = ∏ j ∈ Finset.Icc 1 n, (lam - (j : A)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    congr 1; push_cast; ring

private lemma prod_Icc_neg_cast_rat (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (-(j : ℚ)) = (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, pow_succ]
    push_cast; ring

private lemma prod_Icc_sub_eq_neg_one_pow_mul_degAsc {A : Type*} [CommRing A]
    (lam : A) (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (lam - (j : A)) =
      (-1 : A) ^ m * Combinatorics.degenerateAscFactorial 1 (1 - lam) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
      Combinatorics.degenerateAscFactorial_succ, pow_succ]; push_cast; ring

section AlgebraQ

attribute [local instance] TauCeti.moduleNNRat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal compositional-inverse degenerate logarithm
$\log_\lambda(1 + X) = \sum_{m=0}^{\infty} \frac{\prod_{j=1}^{m} (\lambda - j)}{(m + 1)!} X^{m + 1}
\in R\llbracket X \rrbracket$, representing $\frac{1}{\lambda}((1 + X)^\lambda - 1)$. -/
@[expose] def degLogOneAdd (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun
    | 0 => 0
    | m + 1 =>
        algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * ∏ j ∈ Finset.Icc 1 m, (lam - (j : R))

/-- Definitional unfolding of `degLogOneAdd`. -/
theorem degLogOneAdd_def (lam : R) :
    degLogOneAdd lam =
      PowerSeries.mk fun
        | 0 => 0
        | m + 1 =>
            algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              ∏ j ∈ Finset.Icc 1 m, (lam - (j : R)) := rfl

/-- Constant-degree coefficient of `degLogOneAdd` vanishes. -/
@[simp, grind =]
theorem coeff_degLogOneAdd_zero (lam : R) :
    PowerSeries.coeff 0 (degLogOneAdd lam) = 0 := PowerSeries.coeff_mk _ _

/-- Successor-degree coefficient of `degLogOneAdd`. -/
@[simp, grind =]
theorem coeff_degLogOneAdd_succ (lam : R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (degLogOneAdd lam) =
      algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * ∏ j ∈ Finset.Icc 1 m, (lam - (j : R)) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degLogOneAdd` equals `0`. -/
@[simp]
theorem constantCoeff_degLogOneAdd (lam : R) :
    PowerSeries.constantCoeff (degLogOneAdd lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degLogOneAdd_zero]

/-- `degLogOneAdd lam` has zero constant term and is therefore substitutable. -/
theorem hasSubst_degLogOneAdd (lam : R) : PowerSeries.HasSubst (degLogOneAdd lam) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_degLogOneAdd lam)

/-- Bridge relating `degLogOneAdd` to canonical `PowerSeries.negDegLogSub`:
$\log_\lambda(1 + X) = -(-\log_\lambda(1 - (-X)))$. -/
theorem degLogOneAdd_eq_neg_rescale_negDegLogSub (lam : R) :
    degLogOneAdd lam = -PowerSeries.rescale (-1 : R) (PowerSeries.negDegLogSub lam) := by
  ext k; cases k with
  | zero =>
    rw [coeff_degLogOneAdd_zero, map_neg, PowerSeries.coeff_rescale,
      PowerSeries.coeff_negDegLogSub_zero]; simp
  | succ m =>
    rw [coeff_degLogOneAdd_succ, map_neg, PowerSeries.coeff_rescale,
      PowerSeries.coeff_negDegLogSub_succ, prod_Icc_sub_eq_neg_one_pow_mul_degAsc, pow_succ']
    ring

/-- Substitution identity $-(\log_\lambda(1 + (-X))) = -\log_\lambda(1 - X)$ linking
`degLogOneAdd` to `PowerSeries.negDegLogSub`. -/
theorem neg_subst_degLogOneAdd_neg_X (lam : R) :
    -((degLogOneAdd lam).subst (-PowerSeries.X)) = PowerSeries.negDegLogSub lam := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [degLogOneAdd_eq_neg_rescale_negDegLogSub, ← PowerSeries.coe_substAlgHom hnegX, map_neg,
    PowerSeries.coe_substAlgHom hnegX, neg_neg,
    show (-PowerSeries.X : R⟦X⟧) = (-1 : R) • PowerSeries.X from (neg_one_smul R _).symm,
    ← PowerSeries.rescale_eq_subst, PowerSeries.rescale_rescale, neg_mul, one_mul, neg_neg,
    PowerSeries.rescale_one, RingHom.id_apply]

/-- At $\lambda = 0$, `degLogOneAdd` specializes to `PowerSeries.log R`. -/
@[simp]
theorem degLogOneAdd_zero : degLogOneAdd (0 : R) = PowerSeries.log R := by
  ext k; cases k with
  | zero => simp
  | succ m =>
    simp only [coeff_degLogOneAdd_succ, zero_sub, PowerSeries.coeff_log, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    have hprod : ∏ j ∈ Finset.Icc 1 m, (-(j : R)) =
        algebraMap ℚ R ((-1 : ℚ) ^ m * (m.factorial : ℚ)) := by
      rw [← prod_Icc_neg_cast_rat m, map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hprod, ← map_mul]; congr 1
    have hpow : (-1 : ℚ) ^ (m + 1 + 1) = (-1 : ℚ) ^ m := by rw [add_assoc, pow_add]; norm_num
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hpow, Nat.factorial_succ]; push_cast; field_simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degLogOneAdd`. -/
@[simp]
theorem map_degLogOneAdd {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (degLogOneAdd lam) = degLogOneAdd (f lam) := by
  ext k; cases k <;> simp [RingHom.map_rat_algebraMap]

/-- Division-free binomial representation $\lambda \log_\lambda(1 + X) = (1 + X)^\lambda - 1$ in
$R\llbracket X \rrbracket$. -/
theorem C_mul_degLogOneAdd_eq_binomialSeries_sub_one (lam : R) :
    PowerSeries.C lam * degLogOneAdd lam = PowerSeries.binomialSeries R lam - 1 := by
  ext k; cases k with
  | zero =>
    rw [PowerSeries.coeff_C_mul, coeff_degLogOneAdd_zero, mul_zero, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff,
      PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
  | succ m =>
    rw [PowerSeries.coeff_C_mul, coeff_degLogOneAdd_succ, map_sub,
      PowerSeries.coeff_binomialSeries_eq_descPochhammer, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero, eval_descPochhammer_succ_eq_mul_prod_Icc,
      one_div]
    ring

/-- Over a $\mathbb{Q}$-algebra field $K$, for $\lambda \neq 0$,
$\log_\lambda(1 + X) = \lambda^{-1} ((1 + X)^\lambda - 1)$. -/
theorem degLogOneAdd_eq_inv_mul_binomialSeries_sub_one {K : Type*} [Field K] [Algebra ℚ K]
    {lam : K} (hlam : lam ≠ 0) :
    degLogOneAdd lam = PowerSeries.C lam⁻¹ * (PowerSeries.binomialSeries K lam - 1) := by
  have hbin : (PowerSeries.binomialSeries K lam : K⟦X⟧) =
      @PowerSeries.binomialSeries K _ (@instBinomialRingOfModuleNNRat K _ TauCeti.moduleNNRat _)
        K _ _ lam := by
    ext n; simp only [PowerSeries.binomialSeries_coeff]
  rw [hbin, ← C_mul_degLogOneAdd_eq_binomialSeries_sub_one, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hlam, map_one, one_mul]

/-- Formal differential equation
$(1 + \lambda X)\, \frac{\mathrm{d}}{\mathrm{d}X} e_\lambda^x(X) = x\, e_\lambda^x(X)$. -/
theorem one_add_C_mul_X_mul_derivative_degExp (lam x : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
        PowerSeries.derivative (R := R) (PowerSeries.degExp lam x) =
      PowerSeries.C x * PowerSeries.degExp lam x := by
  ext n
  have hX : PowerSeries.coeff n (PowerSeries.C lam * PowerSeries.X *
      PowerSeries.derivative (R := R) (PowerSeries.degExp lam x)) =
      (n : R) * lam * PowerSeries.coeff n (PowerSeries.degExp lam x) := by
    cases n with
    | zero => rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]; simp
    | succ m =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]; push_cast; ring
  rw [add_mul, one_mul, map_add, hX, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_degExp, PowerSeries.coeff_degExp, degenerateDescFactorial_succ,
    Algebra.smul_def, Algebra.smul_def]
  linear_combination degenerateDescFactorial lam x n * (x - (n : R) * lam) *
    inv_factorial_succ_mul_succ (R := R) n

/-- Formal derivative $\frac{\mathrm{d}}{\mathrm{d}X} \log_\lambda(1 + X) = (1 + X)^{\lambda - 1}$
in $R\llbracket X \rrbracket$. -/
theorem derivative_degLogOneAdd (lam : R) :
    PowerSeries.derivative (R := R) (degLogOneAdd lam) =
      PowerSeries.binomialSeries R (lam - 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_degLogOneAdd_succ,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer, eval_descPochhammer_sub_one_eq_prod_Icc,
    one_div]
  linear_combination (∏ j ∈ Finset.Icc 1 n, (lam - (j : R))) *
    inv_factorial_succ_mul_succ (R := R) n

/-- Differential equation
$(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} \log_\lambda(1 + X) = 1 + \lambda \log_\lambda(1 + X)$. -/
theorem one_add_X_mul_derivative_degLogOneAdd (lam : R) :
    (1 + PowerSeries.X) * PowerSeries.derivative (R := R) (degLogOneAdd lam) =
      1 + PowerSeries.C lam * degLogOneAdd lam := by
  have h1 : (1 + PowerSeries.X : R⟦X⟧) = PowerSeries.binomialSeries R (1 : R) := by
    simpa using (PowerSeries.binomialSeries_nat (A := R) (R := R) 1).symm
  rw [derivative_degLogOneAdd, h1, ← PowerSeries.binomialSeries_add, add_sub_cancel,
    C_mul_degLogOneAdd_eq_binomialSeries_sub_one, add_sub_cancel]

/-- Formal exponential-logarithmic composition
$e_\lambda^x(\log_\lambda(1 + X)) = (1 + X)^x$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_degExp_degLogOneAdd (lam x : R) :
    (PowerSeries.degExp lam x).subst (degLogOneAdd lam) = PowerSeries.binomialSeries R x := by
  have : HasUniqueDiv R := .of_module_rat R
  let f : R⟦X⟧ := (PowerSeries.degExp lam x).subst (degLogOneAdd lam)
  let b : R⟦X⟧ := PowerSeries.binomialSeries R (-x)
  have hsub : PowerSeries.HasSubst (degLogOneAdd lam) := hasSubst_degLogOneAdd lam
  have hf_deriv : (1 + PowerSeries.X) * d⁄dX f = PowerSeries.C x * f := by
    dsimp [f]; rw [PowerSeries.derivative_subst hsub]
    calc
      (1 + PowerSeries.X) * ((d⁄dX (PowerSeries.degExp lam x)).subst (degLogOneAdd lam) *
          d⁄dX (degLogOneAdd lam))
        = (d⁄dX (PowerSeries.degExp lam x)).subst (degLogOneAdd lam) *
            ((1 + PowerSeries.X) * d⁄dX (degLogOneAdd lam)) := by ring
      _ = (d⁄dX (PowerSeries.degExp lam x)).subst (degLogOneAdd lam) *
            (1 + PowerSeries.C lam * degLogOneAdd lam) := by
          rw [one_add_X_mul_derivative_degLogOneAdd]
      _ = ((1 + PowerSeries.C lam * PowerSeries.X) *
            d⁄dX (PowerSeries.degExp lam x)).subst (degLogOneAdd lam) := by
          rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub, PowerSeries.subst_one,
            PowerSeries.subst_mul hsub, PowerSeries.subst_C, ← PowerSeries.C_apply,
            PowerSeries.subst_X hsub]; ring
      _ = PowerSeries.C x * (PowerSeries.degExp lam x).subst (degLogOneAdd lam) := by
          rw [one_add_C_mul_X_mul_derivative_degExp, PowerSeries.subst_mul hsub,
            PowerSeries.subst_C, ← PowerSeries.C_apply]
  have hb_deriv : (1 + PowerSeries.X) * d⁄dX b = PowerSeries.C (-x) * b :=
    PowerSeries.derivative_binomialSeries (-x)
  have hprod_deriv : d⁄dX (f * b) = 0 := by
    have hmul : d⁄dX (f * b) * (1 + PowerSeries.X) = 0 := by
      calc
        d⁄dX (f * b) * (1 + PowerSeries.X)
          = (f * d⁄dX b + b * d⁄dX f) * (1 + PowerSeries.X) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
        _ = f * ((1 + PowerSeries.X) * d⁄dX b) + b * ((1 + PowerSeries.X) * d⁄dX f) := by ring
        _ = f * (PowerSeries.C (-x) * b) + b * (PowerSeries.C x * f) := by rw [hb_deriv, hf_deriv]
        _ = 0 := by rw [map_neg]; ring
    calc
      d⁄dX (f * b) = d⁄dX (f * b) * (1 + PowerSeries.X) * d⁄dX (PowerSeries.log R) := by
        rw [mul_assoc, mul_comm (1 + PowerSeries.X), PowerSeries.derivative_log_mul_one_add_X,
          mul_one]
      _ = 0 := by rw [hmul, zero_mul]
  have hprod_one : f * b = 1 := by
    refine PowerSeries.derivative.ext (by simp [hprod_deriv]) ?_
    have hf0 : PowerSeries.constantCoeff f = 1 := by
      have h0 : MvPowerSeries.constantCoeff (degLogOneAdd lam) = 0 := by
        rw [← PowerSeries.constantCoeff_eq, constantCoeff_degLogOneAdd]
      dsimp [f]
      rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
        PowerSeries.constantCoeff_degExp, map_one]
    simp [map_mul, hf0, b]
  calc
    f = f * (b * PowerSeries.binomialSeries R x) := by
      rw [← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero,
        mul_one]
    _ = (f * b) * PowerSeries.binomialSeries R x := by rw [mul_assoc]
    _ = PowerSeries.binomialSeries R x := by rw [hprod_one, one_mul]

/-- Right compositional inversion $e_\lambda(\log_\lambda(1 + X)) = 1 + X$ in
$R\llbracket X \rrbracket$. -/
theorem subst_degExp_one_degLogOneAdd (lam : R) :
    (PowerSeries.degExp lam 1).subst (degLogOneAdd lam) = 1 + PowerSeries.X := by
  have h1 : (PowerSeries.binomialSeries R (1 : R)) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (A := R) (R := R) 1
  rw [subst_degExp_degLogOneAdd, h1]

/-- Left compositional inversion $\log_\lambda(1 + (e_\lambda(X) - 1)) = X$ in
$R\llbracket X \rrbracket$. -/
theorem subst_degLogOneAdd_degExp_sub_one (lam : R) :
    (degLogOneAdd lam).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  apply PowerSeries.subst_eq_X_of_subst_eq_X (P := PowerSeries.degExp lam 1 - 1)
  · simp [PowerSeries.constantCoeff_degExp]
  · simp [PowerSeries.coeff_degExp]
  · exact hasSubst_degLogOneAdd lam
  · rw [PowerSeries.subst_sub (hasSubst_degLogOneAdd lam), subst_degExp_one_degLogOneAdd,
      PowerSeries.subst_one, add_sub_cancel_left]

private lemma degExp_subst_neg_X (lam x : R) :
    (PowerSeries.degExp lam x).subst (-PowerSeries.X) = PowerSeries.degExp (-lam) (-x) := by
  have hneg : (-PowerSeries.X : R⟦X⟧) = (-1 : R) • PowerSeries.X := (neg_one_smul R _).symm
  rw [hneg, ← PowerSeries.rescale_eq_subst]; ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
    Algebra.smul_def, Algebra.smul_def, mul_left_comm, pow_mul_degenerateDescFactorial]; simp

/-- Dual-sign composition identity
$e_\lambda^x(-\log_{-\lambda}(1 - X)) = (1 - X)^{-x}$ in $R\llbracket X \rrbracket$. -/
theorem subst_degExp_neg_degLogOneAdd_neg (lam x : R) :
    (PowerSeries.degExp lam x).subst (-((degLogOneAdd (-lam)).subst (-PowerSeries.X))) =
      PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R (-x)) := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog : PowerSeries.HasSubst (degLogOneAdd (-lam)) := hasSubst_degLogOneAdd (-lam)
  let v : R⟦X⟧ := (degLogOneAdd (-lam)).subst (-PowerSeries.X)
  have hv : PowerSeries.HasSubst v := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    have h0 : MvPowerSeries.constantCoeff (-PowerSeries.X : R⟦X⟧) = 0 := by
      rw [← PowerSeries.constantCoeff_eq]; simp
    dsimp [v]
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_degLogOneAdd,
      map_zero]
  have hneg_v : -v = (-PowerSeries.X : R⟦X⟧).subst v := by
    rw [← PowerSeries.coe_substAlgHom hv, map_neg, PowerSeries.coe_substAlgHom hv,
      PowerSeries.subst_X hv]
  change (PowerSeries.degExp lam x).subst (-v) = _
  rw [hneg_v, ← PowerSeries.subst_comp_subst_apply hnegX hv, degExp_subst_neg_X]
  dsimp [v]
  rw [← PowerSeries.subst_comp_subst_apply hlog hnegX, subst_degExp_degLogOneAdd,
    PowerSeries.rescale_eq_subst, neg_one_smul]

/-- Specialization $e_\lambda(-\log_{-\lambda}(1 - X)) = (1 - X)^{-1}$ expressed directly in terms
of canonical `PowerSeries.negDegLogSub`. -/
theorem subst_degExp_one_negDegLogSub (lam : R) :
    (PowerSeries.degExp lam 1).subst (PowerSeries.negDegLogSub (-lam)) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
  rw [← neg_subst_degLogOneAdd_neg_X (-lam), subst_degExp_neg_degLogOneAdd_neg,
    show (-1 : R) = -((1 : ℕ) : R) by simp, PowerSeries.binomialSeries_neg_natCast 1,
    PowerSeries.rescale_rescale]; simp

end AlgebraQ

/-- Coefficient formula $[X^k] \log_\lambda(1 + X) = \frac{\lambda^{k - 1} (1)_{k, 1/\lambda}}{k!}$
for all $k \ge 1$ and $\lambda \neq 0$ over a $\mathbb{Q}$-algebra field $K$. -/
theorem coeff_degLogOneAdd_eq_pow_mul_degenerateDescFactorial {K : Type*} [Field K] [Algebra ℚ K]
    {lam : K} (hlam : lam ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (degLogOneAdd lam) =
      algebraMap ℚ K ((k.factorial : ℚ)⁻¹) *
        (lam ^ (k - 1) * degenerateDescFactorial lam⁻¹ 1 k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [coeff_degLogOneAdd_succ, Nat.add_sub_cancel]; congr 1
  apply mul_left_cancel₀ hlam
  calc
    lam * ∏ j ∈ Finset.Icc 1 m, (lam - (j : K))
      = (descPochhammer K (m + 1)).eval lam :=
        (eval_descPochhammer_succ_eq_mul_prod_Icc lam m).symm
    _ = degenerateDescFactorial 1 lam (m + 1) := (degenerateDescFactorial_one_left lam (m + 1)).symm
    _ = degenerateDescFactorial (lam * lam⁻¹) (lam * 1) (m + 1) := by
        rw [mul_inv_cancel₀ hlam, mul_one]
    _ = lam ^ (m + 1) * degenerateDescFactorial lam⁻¹ 1 (m + 1) :=
        (pow_mul_degenerateDescFactorial lam lam⁻¹ 1 (m + 1)).symm
    _ = lam * (lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1)) := by rw [pow_succ']; ring

/-! ### Real degenerate logarithm and Taylor expansion -/

/-- The real degenerate logarithm $\log_\lambda(t) = \frac{t^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$, extended continuously at $\lambda = 0$ by $\log_0(t) = \log t$. -/
@[expose] noncomputable def degenerateLog (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log t else (t ^ lam - 1) / lam

/-- Definitional unfolding of `degenerateLog`. -/
theorem degenerateLog_def (lam t : ℝ) :
    degenerateLog lam t = if lam = 0 then Real.log t else (t ^ lam - 1) / lam := rfl

/-- Specialization $\log_0(t) = \log t$ at $\lambda = 0$. -/
@[simp, grind =]
theorem degenerateLog_zero_left (t : ℝ) : degenerateLog 0 t = Real.log t := by
  simp [degenerateLog_def]

/-- Evaluation formula $\log_\lambda(t) = \frac{t^\lambda - 1}{\lambda}$ for $\lambda \neq 0$. -/
theorem degenerateLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degenerateLog lam t = (t ^ lam - 1) / lam := by simp [degenerateLog_def, hlam]

/-- Evaluation $\log_\lambda(1) = 0$ for every $\lambda \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateLog_one (lam : ℝ) : degenerateLog lam 1 = 0 := by
  by_cases h : lam = 0 <;> simp [degenerateLog_def, h]

/-- Real left compositional inversion $\log_\lambda(e_\lambda(t)) = t$ whenever
$1 + \lambda t > 0$. -/
theorem degenerateLog_degenerateExp {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    degenerateLog lam (Real.degenerateExp lam 1 t) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · rw [degenerateLog_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam, ← Real.rpow_mul hpos.le,
      one_div_mul_cancel hlam, Real.rpow_one, add_sub_cancel_left, mul_div_cancel_left₀ t hlam]

/-- Real right compositional inversion $e_\lambda(\log_\lambda(t)) = t$ whenever $t > 0$. -/
theorem degenerateExp_degenerateLog {lam t : ℝ} (ht : 0 < t) :
    Real.degenerateExp lam 1 (degenerateLog lam t) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp [Real.exp_log ht]
  · rw [degenerateLog_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      mul_div_cancel₀ _ hlam, add_sub_cancel, ← Real.rpow_mul ht.le,
      mul_one_div_cancel hlam, Real.rpow_one]

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(t) = \log t$ for all $t > 0$. -/
theorem tendsto_degenerateLog_zero {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun lam ↦ degenerateLog lam t) (𝓝 0) (𝓝 (Real.log t)) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ t ^ lam) (Real.log t) 0 := by
    have hexp : HasDerivAt (fun lam : ℝ ↦ Real.exp (Real.log t * lam)) (Real.log t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log t)).exp
    exact hexp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun lam ↦ Real.rpow_def_of_pos ht lam)
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ (t ^ lam - 1) / lam) (𝓝[≠] 0) (𝓝 (Real.log t)) := by
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hwithin : Filter.Tendsto (fun lam ↦ degenerateLog lam t) (𝓝[≠] 0) (𝓝 (Real.log t)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    exact (degenerateLog_of_ne_zero hne t).symm
  rw [← nhdsNE_sup_pure (0 : ℝ)]; refine hwithin.sup ?_
  simpa [degenerateLog_zero_left] using tendsto_pure_nhds (fun lam : ℝ ↦ degenerateLog lam t) 0

/-- Convergent real Taylor expansion
$\sum_{m=0}^{\infty} \frac{\lambda^m (1)_{m + 1, 1/\lambda}}{(m + 1)!} t^{m + 1}
= \log_\lambda(1 + t)$ (summing over $k = m + 1 \ge 1$) for all $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_degenerateLog_one_add {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦
        lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1) / ((m + 1).factorial : ℝ) *
          t ^ (m + 1))
      (degenerateLog lam (1 + t)) := by
  have hshift :
      HasSum (fun m : ℕ ↦ Ring.choose lam (m + 1) * t ^ (m + 1)) ((1 + t) ^ lam - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_choose_mul_pow lam ht)
  rw [degenerateLog_of_ne_zero hlam]
  refine (hshift.div_const lam).congr_fun fun m ↦ ?_
  have hch : (((m + 1).factorial : ℝ) * Ring.choose lam (m + 1)) =
      lam ^ (m + 1) * degenerateDescFactorial lam⁻¹ 1 (m + 1) := by
    have hsm : ((m + 1).factorial : ℝ) * Ring.choose lam (m + 1) =
        (descPochhammer ℝ (m + 1)).eval lam := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      induction (m + 1) with
      | zero => simp
      | succ d ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast]; simp
    rw [hsm, ← degenerateDescFactorial_one_left, pow_mul_degenerateDescFactorial,
      mul_inv_cancel₀ hlam, mul_one]
  have hm0 : ((m + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  symm
  calc
    Ring.choose lam (m + 1) * t ^ (m + 1) / lam
      = (((m + 1).factorial : ℝ) * Ring.choose lam (m + 1)) /
          (((m + 1).factorial : ℝ) * lam) * t ^ (m + 1) := by field_simp [hm0, hlam]
    _ = lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1) / ((m + 1).factorial : ℝ) *
          t ^ (m + 1) := by rw [hch, pow_succ]; field_simp [hm0, hlam]

/-- Counterexample to the $k = 0$ lower summation bound in the printed series for
$\log_\lambda(1 + t)$: for every nonzero $\lambda \in \mathbb{R}$, evaluating at $t = 0$ yields
$\lambda^{-1} \neq 0$ on the left-hand side while $\log_\lambda(1 + 0) = 0$ on the right-hand
side. -/
theorem degenerateLog_eq2_printed_zero_term_disproof {lam : ℝ} (hlam : lam ≠ 0) :
    (∑' k : ℕ, lam ^ ((k : ℤ) - 1) * degenerateDescFactorial lam⁻¹ 1 k / (k.factorial : ℝ) *
      (0 : ℝ) ^ k) ≠ degenerateLog lam (1 + 0) := by
  have htsum :
      (∑' k : ℕ, lam ^ ((k : ℤ) - 1) * degenerateDescFactorial lam⁻¹ 1 k / (k.factorial : ℝ) *
        (0 : ℝ) ^ k) = lam⁻¹ := by
    rw [tsum_eq_single 0]; · simp
    · intro k hk; simp [zero_pow hk]
  rw [htsum, add_zero, degenerateLog_one]; exact inv_ne_zero hlam

end DegLogOneAdd

/-! ### Degenerate Stirling and Bell polynomial generating-function bridges -/

section DegStirlingAndBell

/-- Dual-sign factorial summation identity
$\sum_{k=0}^{m} (1)_{k, \lambda} {m \brack k}_{-\lambda} = m!$ over any commutative ring $R$,
using canonical `Combinatorics.degUnsignedStirlingFirst`. -/
theorem sum_degenerateDescFactorial_one_mul_degUnsignedStirlingFirst_neg {R : Type*} [CommRing R]
    (lam : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        degenerateDescFactorial lam 1 k * Combinatorics.degUnsignedStirlingFirst (-lam) m k =
      (m.factorial : R) := by
  have heval : (ascPochhammer R m).eval (1 : R) = (m.factorial : R) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ]
      push_cast; ring
  rw [← heval, Combinatorics.ascPochhammer_eval_eq_sum_degUnsignedStirlingFirst (-lam) 1 m]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Combinatorics.degenerateAscFactorial_eq_degenerateDescFactorial_neg, neg_neg, mul_comm]

/-- Formal exponential generating series
$\frac{1}{k!} \bigl(-\log_\lambda(1 - X)\bigr)^k =
\sum_{n=0}^{\infty} {n \brack k}_\lambda \frac{X^n}{n!}$ via canonical
`PowerSeries.negDegLogSub` and `Combinatorics.degUnsignedStirlingFirst`. -/
theorem egf_degUnsignedStirlingFirst {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (PowerSeries.negDegLogSub lam) ^ k =
      PowerSeries.egf (fun n ↦ Combinatorics.degUnsignedStirlingFirst lam n k) := by
  ext n
  have hst := PowerSeries.factorial_mul_coeff_negDegLogSub_pow lam n k
  have hcancel : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hn, map_one]
  rw [PowerSeries.coeff_egf, one_div, ← hst, ← mul_assoc,
    mul_comm (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)), hcancel, one_mul]

/-- Formal exponential generating series
$\frac{1}{k!} \bigl(-(\log_\lambda(1 + (-X)))\bigr)^k =
\sum_{n=0}^{\infty} {n \brack k}_\lambda \frac{X^n}{n!}$ expressed via `degLogOneAdd`. -/
theorem egf_degUnsignedStirlingFirst_degLogOneAdd {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (-((degLogOneAdd lam).subst (-PowerSeries.X))) ^ k =
      PowerSeries.egf (fun n ↦ Combinatorics.degUnsignedStirlingFirst lam n k) := by
  rw [neg_subst_degLogOneAdd_neg_X, egf_degUnsignedStirlingFirst]

/-- Formal exponential generating series
$\frac{1}{k!} (e_\lambda(X) - 1)^k = \sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!}$. -/
theorem egf_degenerateStirlingSecond {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (PowerSeries.degExp lam 1 - 1) ^ k =
      PowerSeries.egf (fun n ↦ degenerateStirlingSecond lam n k) := by
  have h := (PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul (R := R) lam k).symm
  rw [one_div] at h; rw [h]; ext n; simp [one_div]

/-- Classical $\lambda \to 0$ limit for `Combinatorics.degUnsignedStirlingFirst`. -/
theorem tendsto_degUnsignedStirlingFirst_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Combinatorics.degUnsignedStirlingFirst lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingFirst n k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ Combinatorics.degUnsignedStirlingFirst lam n k) := by
    induction n generalizing k with
    | zero =>
      cases k <;> simp only [Combinatorics.degUnsignedStirlingFirst_zero_zero,
        Combinatorics.degUnsignedStirlingFirst_zero_succ] <;> exact continuous_const
    | succ n ih =>
      cases k with
      | zero => simp only [Combinatorics.degUnsignedStirlingFirst_succ_zero]; exact continuous_const
      | succ k =>
        simp only [Combinatorics.degUnsignedStirlingFirst_succ_succ]
        have hc1 : Continuous (fun lam : ℝ ↦ (n : ℝ) - ((k + 1 : ℕ) : ℝ) * lam) := by fun_prop
        exact (ih k).add (hc1.mul (ih (k + 1)))
  simpa using hcont.tendsto 0

/-- Classical $\lambda \to 0$ analytic limit
$\lim_{\lambda \to 0} \frac{1}{k!}(-\log_\lambda(1 - t))^k =
\frac{1}{k!} \log^k\bigl(\frac{1}{1 - t}\bigr)$ for all $t < 1$. -/
theorem tendsto_neg_degenerateLog_pow_div_factorial_zero (k : ℕ) {t : ℝ} (ht : t < 1) :
    Filter.Tendsto (fun lam : ℝ ↦ (-degenerateLog lam (1 - t)) ^ k / (k.factorial : ℝ)) (𝓝 0)
      (𝓝 ((Real.log ((1 - t)⁻¹)) ^ k / (k.factorial : ℝ))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hlim : (-Real.log (1 - t)) ^ k / (k.factorial : ℝ) =
      (Real.log ((1 - t)⁻¹)) ^ k / (k.factorial : ℝ) := by
    rw [Real.log_inv]
  rw [← hlim]
  exact (((tendsto_degenerateLog_zero h1t).neg).pow k).div_const (k.factorial : ℝ)

/-- Classical $\lambda \to 0$ analytic limit
$\lim_{\lambda \to 0} \frac{1}{k!}(e_\lambda(t) - 1)^k = \frac{1}{k!}(e^t - 1)^k$
for all $t \in \mathbb{R}$. -/
theorem tendsto_degenerateExp_sub_one_pow_div_factorial_zero (k : ℕ) (t : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) (𝓝 0)
      (𝓝 ((Real.exp t - 1) ^ k / (k.factorial : ℝ))) := by
  simpa using
    ((((Real.tendsto_degenerateExp_zero 1 t).sub tendsto_const_nhds).pow k).div_const
      (k.factorial : ℝ))

/-- At $\lambda = 0$, evaluating `Polynomial.degenerateBell` recovers
`Combinatorics.touchardBellPoly`. -/
theorem eval_degenerateBell_zero {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.degenerateBell R 0 n).eval x = Combinatorics.touchardBellPoly n x := by
  rw [Polynomial.eval_degenerateBell, degenerateBellPoly_zero_left,
    Combinatorics.touchardBellPoly_def]

/-- Formal exponential generating series $\exp(x (e_\lambda(X) - 1))$ of `degenerateBellPoly`
via `PowerSeries.egf`. -/
theorem egf_degenerateBellPoly {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.egf (fun n ↦ degenerateBellPoly lam x n) := by
  rw [PowerSeries.exp_C_mul_degExp_sub_one]; ext n; simp

/-- Formal exponential generating series $\exp(x (e^X - 1)) = \sum_{n=0}^{\infty} \phi_n(x)
\frac{X^n}{n!}$ for classical Bell polynomials. -/
theorem egf_touchardBellPoly {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.egf (fun n ↦ Combinatorics.touchardBellPoly n x) := by
  have h := egf_degenerateBellPoly (0 : R) x
  rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply] at h
  rw [h]; ext n
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf, degenerateBellPoly_zero_left,
    Combinatorics.touchardBellPoly_def]

end DegStirlingAndBell

end Papers.arxiv_2607_13489
