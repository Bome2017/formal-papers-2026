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

public import Papers.arxiv_2607_13489.BellMorganVoyce

import PaperLib.Combinatorics.Analytic.CompositionalEgf
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Interrelations and Bell-Polynomial Convolutions for $K_n(x)$, $J_n(x)$, and $L_n(x)$

This module formalizes the structural interrelations (Theorems 3.5 and 3.8) and Bell-polynomial
convolution identities (Theorems 3.4, 3.6, and repaired Theorem 3.7, together with counterexamples
to the printed sign omission in Theorem 3.7) from Section 3, Part B (lines 349–494) of Taekyun Kim
and Dae San Kim, *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm*
(`arXiv:2607.13489v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_13489.polyK_eq_factorial_mul_sum_polyJ`,
  `Papers.arxiv_2607_13489.eval_polyK_eq_factorial_mul_sum_polyJ`,
  `Papers.arxiv_2607_13489.eval_polyK_eq_factorial_mul_sum_div_polyJ`,
  `Papers.arxiv_2607_13489.eval_polyJ_eq_sum_choose_polyL_stirlingFirst`,
  `Papers.arxiv_2607_13489.polyJ_eq_sum_choose_polyL_stirlingFirst`: interrelations among
  $K_n(x)$, $J_n(x)$, and $L_n(x)$ via factorials and unsigned Stirling numbers of the first kind.
- `Papers.arxiv_2607_13489.subst_egf_one_sub_exp_neg`,
  `Papers.arxiv_2607_13489.subst_invOneSubPow_one_one_sub_exp_neg`,
  `Papers.arxiv_2607_13489.subst_invOneSubPow_two_one_sub_exp_neg`,
  `Papers.arxiv_2607_13489.subst_X_mul_invOneSubPow_two_one_sub_exp_neg`: formal substitutions at
  $w = 1 - e^{-X}$.
- `Papers.arxiv_2607_13489.mul_sum_stirlingSecond_polyK_eq`,
  `Papers.arxiv_2607_13489.X_mul_sum_stirlingSecond_polyK_eq`,
  `Papers.arxiv_2607_13489.mul_sum_stirlingSecond_polyJ_eq`,
  `Papers.arxiv_2607_13489.mul_sum_stirlingSecond_polyJ_units_eq`,
  `Papers.arxiv_2607_13489.mul_sum_stirlingSecond_polyJ_zpow_eq`,
  `Papers.arxiv_2607_13489.X_mul_sum_stirlingSecond_polyJ_eq`,
  `Papers.arxiv_2607_13489.X_mul_sum_stirlingSecond_polyJ_units_eq`,
  `Papers.arxiv_2607_13489.sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL`,
  `Papers.arxiv_2607_13489.sum_choose_degenerateBell_eq_sum_stirlingSecond_polyL`,
  `Papers.arxiv_2607_13489.thm3_7_printed_disproof_real`,
  `Papers.arxiv_2607_13489.thm3_7_printed_disproof_poly`: Bell-polynomial convolution identities
  for $K_n$, $J_n$, and repaired $L_n$, together with counterexamples to the un-negated second
  argument printed in Theorem 3.7.

## Source correspondence

Source file: `TK_Kim.tex`, Section 3 (lines 349–494):

- Theorem 3.4 (lines 349–368): `subst_egf_one_sub_exp_neg`,
  `subst_invOneSubPow_one_one_sub_exp_neg`, `subst_invOneSubPow_two_one_sub_exp_neg`,
  `subst_X_mul_invOneSubPow_two_one_sub_exp_neg`, `mul_sum_stirlingSecond_polyK_eq`,
  `X_mul_sum_stirlingSecond_polyK_eq`.
- Eq. (28) and Theorem 3.5 (lines 389–402): `polyK_eq_factorial_mul_sum_polyJ`,
  `eval_polyK_eq_factorial_mul_sum_polyJ`, `eval_polyK_eq_factorial_mul_sum_div_polyJ`.
- Theorem 3.6 (lines 413–430): `mul_sum_stirlingSecond_polyJ_eq`,
  `mul_sum_stirlingSecond_polyJ_units_eq`, `mul_sum_stirlingSecond_polyJ_zpow_eq`,
  `X_mul_sum_stirlingSecond_polyJ_eq`, `X_mul_sum_stirlingSecond_polyJ_units_eq`.
- Theorem 3.7 (repaired) & Erratum (lines 465–480):
  `sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL`,
  `sum_choose_degenerateBell_eq_sum_stirlingSecond_polyL`,
  `thm3_7_printed_disproof_real`, `thm3_7_printed_disproof_poly`.
- Eq. (38) and Theorem 3.8 (lines 481–494): `polyJ_eq_sum_choose_polyL_stirlingFirst`,
  `eval_polyJ_eq_sum_choose_polyL_stirlingFirst`.

## Formalization Notes

- Section 3, Theorem 3.7 (`arXiv:2607.13489v1`, lines 468 and 478): the printed identity writes
  $\sum_{k=0}^{n} \binom{n}{k} 2^k \phi_k(x) \phi_{n-k}(x) =
  \sum_{k=0}^{n} (-1)^{n-k} {n \brace k} L_k(x)$, omitting the minus sign in the second Bell
  polynomial factor $\phi_{n-k}(-x)$ arising from $e^{-x(e^t - 1)}$. At $n = 1$, the printed
  left-hand side equals $3x$ while the right-hand side equals $x$, so equality fails for every
  nonzero $x \in \mathbb{R}$ (`thm3_7_printed_disproof_real`) and in $\mathbb{R}[X]$
  (`thm3_7_printed_disproof_poly`). The repaired identity with $\phi_{n-k}(-x)$ is proved in
  `sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL` and
  `sum_choose_degenerateBell_eq_sum_stirlingSecond_polyL`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Private algebraic and power-series helpers -/

private lemma rat_inv_factorial_mul_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R) = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hn, map_one]

private lemma natCast_mul_rat_inv_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
  rw [mul_comm, rat_inv_factorial_mul_natCast]

private lemma eval_map_C_X {R : Type*} [CommRing R] (p : R[X]) :
    (p.map Polynomial.C).eval Polynomial.X = p := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_C_X

private lemma touchardBellPoly_X_eq_degenerateBell {R : Type*} [CommRing R] (k : ℕ) :
    Combinatorics.touchardBellPoly k (Polynomial.X : R[X]) = Polynomial.degenerateBell R 0 k := by
  rw [Combinatorics.touchardBellPoly_def, Polynomial.degenerateBell_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [degenerateStirlingSecond_zero_left, Polynomial.C_eq_natCast]

private lemma touchardBellPoly_neg_X_eq_degenerateBell_comp {R : Type*} [CommRing R] (k : ℕ) :
    Combinatorics.touchardBellPoly k (-Polynomial.X : R[X]) =
      (Polynomial.degenerateBell R 0 k).comp (-Polynomial.X) := by
  rw [Combinatorics.touchardBellPoly_def, Polynomial.degenerateBell_def, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      degenerateStirlingSecond_zero_left, Polynomial.C_eq_natCast]

private lemma rescale_C {R : Type*} [CommRing R] (a r : R) :
    PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n; cases n <;> simp

private lemma constantCoeff_rescale {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul]

private lemma hasSubst_one_sub_exp_neg (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.HasSubst (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [map_sub, PowerSeries.constantCoeff_one, constantCoeff_rescale,
      PowerSeries.constantCoeff_exp, sub_self])

private lemma derivative_rescale {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    d⁄dX (PowerSeries.rescale a f) = PowerSeries.C a * PowerSeries.rescale a (d⁄dX f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']
  ring

private lemma subst_exp_neg_mul_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    {a : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst (-a) = 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  have haS : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hnaS : PowerSeries.HasSubst (-a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_neg, ha, neg_zero])
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_subst haS,
      PowerSeries.derivative_subst hnaS, PowerSeries.derivative_exp, map_neg,
      PowerSeries.derivative_one]
    ring
  · have h0a : MvPowerSeries.constantCoeff a = 0 := by rw [← PowerSeries.constantCoeff_eq, ha]
    have h0na : MvPowerSeries.constantCoeff (-a) = 0 := by
      rw [← PowerSeries.constantCoeff_eq, map_neg, ha, neg_zero]
    rw [map_mul]
    simp_rw [PowerSeries.constantCoeff_eq]
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0a,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0na, ← PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_exp, Algebra.algebraMap_self_apply, mul_one,
      PowerSeries.constantCoeff_one]

private lemma subst_exp_add_of_constantCoeff_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp R).subst (a + b) =
      (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by
  have : HasUniqueDiv R := .of_module_rat R
  have hnaS : PowerSeries.HasSubst (-a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_neg, ha, neg_zero])
  have hnbS : PowerSeries.HasSubst (-b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_neg, hb, neg_zero])
  have habS : PowerSeries.HasSubst (a + b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_add, ha, hb, add_zero])
  let Q : R⟦X⟧ := (PowerSeries.exp R).subst (a + b) *
    ((PowerSeries.exp R).subst (-a) * (PowerSeries.exp R).subst (-b))
  have hQ : Q = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · dsimp [Q]
      simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_subst habS,
        PowerSeries.derivative_subst hnaS, PowerSeries.derivative_subst hnbS,
        PowerSeries.derivative_exp, map_add, map_neg, PowerSeries.derivative_one]
      ring
    · dsimp [Q]; rw [map_mul, map_mul]; simp_rw [PowerSeries.constantCoeff_eq]
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rw [← PowerSeries.constantCoeff_eq, map_add, ha, hb, add_zero]),
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rw [← PowerSeries.constantCoeff_eq, map_neg, ha, neg_zero]),
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rw [← PowerSeries.constantCoeff_eq, map_neg, hb, neg_zero]),
        PowerSeries.constantCoeff_exp, Algebra.algebraMap_self_apply, mul_one, mul_one]
  have h1 : (PowerSeries.exp R).subst (-a) * (PowerSeries.exp R).subst a = 1 := by
    rw [mul_comm]; exact subst_exp_neg_mul_subst_exp ha
  have h2 : (PowerSeries.exp R).subst (-b) * (PowerSeries.exp R).subst b = 1 := by
    rw [mul_comm]; exact subst_exp_neg_mul_subst_exp hb
  calc
    (PowerSeries.exp R).subst (a + b)
      = (PowerSeries.exp R).subst (a + b) *
          (((PowerSeries.exp R).subst (-a) * (PowerSeries.exp R).subst a) *
            ((PowerSeries.exp R).subst (-b) * (PowerSeries.exp R).subst b)) := by
        rw [h1, h2, mul_one, mul_one]
    _ = Q * ((PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b) := by dsimp [Q]; ring
    _ = (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by rw [hQ, one_mul]

/-! ### Interrelations among $K_n(x)$, $J_n(x)$, and $L_n(x)$ -/

section Interrelations

/-- Polynomial relation $K_n(X) = n! \sum_{k=0}^{n} \frac{J_k(X)}{k!}$ in $R[X]$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyK_eq_factorial_mul_sum_polyJ (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyK R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * polyJ R k := by
  induction n with
  | zero =>
    rw [polyK_zero, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, inv_one, map_one, polyJ_zero]
  | succ n ih =>
    have hcancel : ((n + 1).factorial : R[X]) *
        Polynomial.C (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹)) = 1 := by
      rw [← Polynomial.C_eq_natCast, ← map_mul, natCast_mul_rat_inv_factorial, map_one]
    rw [Finset.sum_range_succ, mul_add, ← mul_assoc, hcancel, one_mul, Nat.factorial_succ,
      Nat.cast_mul, mul_assoc, ← ih, polyJ_succ]
    ring

/-- Pointwise relation $K_n(x) = n! \sum_{k=0}^{n} \frac{J_k(x)}{k!}$ on $R$. -/
theorem eval_polyK_eq_factorial_mul_sum_polyJ {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    (polyK R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (polyJ R k).eval x := by
  have h := congrArg (Polynomial.eval x) (polyK_eq_factorial_mul_sum_polyJ R n)
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum] at h
  exact h.trans (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C]))

/-- Pointwise relation $K_n(x) = n! \sum_{k=0}^{n} \frac{J_k(x)}{k!}$ over a field $K$ of
characteristic zero. -/
theorem eval_polyK_eq_factorial_mul_sum_div_polyJ {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (x : K) :
    (polyK K n).eval x =
      (n.factorial : K) * ∑ k ∈ Finset.range (n + 1), (polyJ K k).eval x / (k.factorial : K) := by
  rw [eval_polyK_eq_factorial_mul_sum_polyJ]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- Pointwise relation
$J_n(x) = \sum_{j=0}^{n} \binom{n}{j} L_{n - j}(x) \sum_{m=0}^{j} {j \brack m}$
on any commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_polyJ_eq_sum_choose_polyL_stirlingFirst {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    (polyJ R n).eval x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (polyL R (n - j)).eval x *
          ∑ m ∈ Finset.range (j + 1), (Nat.stirlingFirst j m : R) := by
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) =
      PowerSeries.egf (fun j ↦ (j.factorial : R)) := by
    ext j
    rw [PowerSeries.invOneSubPow_val_one_eq_invUnitSub_one, PowerSeries.coeff_invUnitsSub,
      one_divp, one_pow, inv_one, Units.val_one, PowerSeries.coeff_egf, one_div,
      rat_inv_factorial_mul_natCast]
  have hegf := egf_polyJ x
  rw [egf_polyL, hinv, PowerSeries.egf_mul, PowerSeries.egf_eq_iff, funext_iff] at hegf
  have hn := (hegf n).symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
  refine hn.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show (∑ m ∈ Finset.range (j + 1), (Nat.stirlingFirst j m : R)) = (j.factorial : R) by
    rw [← Nat.cast_sum, Nat.sum_stirlingFirst j]]
  ring

/-- Polynomial relation
$J_n(X) = \sum_{j=0}^{n} \binom{n}{j} L_{n - j}(X) \sum_{m=0}^{j} {j \brack m}$
in $R[X]$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyJ_eq_sum_choose_polyL_stirlingFirst (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyJ R n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R[X]) * polyL R (n - j) *
          ∑ m ∈ Finset.range (j + 1), (Nat.stirlingFirst j m : R[X]) := by
  have h := eval_polyJ_eq_sum_choose_polyL_stirlingFirst (R := R[X]) n Polynomial.X
  rw [← map_polyJ (Polynomial.C (R := R)) n, eval_map_C_X] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by
    rw [← map_polyL (Polynomial.C (R := R)), eval_map_C_X])

end Interrelations

/-! ### Bell-polynomial convolution identities and erratum verification -/

section BellConvolutions

/-- Formal power-series substitution by $w = 1 - e^{-X}$ on any exponential generating function:
$(\sum_{l \ge 0} a_l \frac{X^l}{l!})(1 - e^{-X}) =
\sum_{n \ge 0} \bigl(\sum_{l=0}^n {n \brace l} (-1)^{n-l} a_l\bigr) \frac{X^n}{n!}$. -/
theorem subst_egf_one_sub_exp_neg {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    (PowerSeries.egf a).subst (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      PowerSeries.egf fun n ↦
        ∑ l ∈ Finset.range (n + 1),
          (n.stirlingSecond l : R) * (-1 : R) ^ (n - l) * a l := by
  let w : R⟦X⟧ := 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_one, constantCoeff_rescale,
      PowerSeries.constantCoeff_exp, sub_self]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range _ hw0 n, PowerSeries.coeff_egf, one_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hwpow : w ^ l =
      PowerSeries.C ((-1 : R) ^ l) *
        PowerSeries.rescale (-1 : R) ((l.factorial : R) • PowerSeries.stirlingSecondPow R l) := by
    have hw_eq : w = (-1 : R⟦X⟧) * PowerSeries.rescale (-1 : R) (PowerSeries.exp R - 1) := by
      dsimp [w]; rw [map_sub, map_one]; ring
    rw [hw_eq, mul_pow, ← map_pow,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
    simp
  have hresc :
      PowerSeries.rescale (-1 : R)
          ((l.factorial : R) • PowerSeries.stirlingSecondPow R l) =
        PowerSeries.C (l.factorial : R) *
          PowerSeries.rescale (-1 : R) (PowerSeries.stirlingSecondPow R l) := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, rescale_C]
  rw [PowerSeries.coeff_egf, one_div, smul_eq_mul, hwpow, hresc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingSecondPow]
  have hsign : (-1 : R) ^ l * (-1 : R) ^ n = (-1 : R) ^ (n - l) := by
    have h1 : (-1 : R) ^ n = (-1 : R) ^ l * (-1 : R) ^ (n - l) := by
      rw [← pow_add, Nat.add_sub_cancel' hln]
    rw [h1, ← mul_assoc, ← mul_pow]; simp
  rw [div_eq_mul_inv, mul_comm _ (n.factorial : ℚ)⁻¹, map_mul, map_natCast]
  calc
    _ = (algebraMap ℚ R ((l.factorial : ℚ)⁻¹) * (l.factorial : R)) *
          ((-1 : R) ^ l * (-1 : R) ^ n) *
          (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.stirlingSecond l : R) * a l) := by ring
    _ = _ := by rw [rat_inv_factorial_mul_natCast, hsign]; ring

/-- Substitution of $w = 1 - e^{-X}$ into $(1 - X)^{-1}$ yields $e^X$. -/
theorem subst_invOneSubPow_one_one_sub_exp_neg (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧).subst
        (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      PowerSeries.exp R := by
  let w : R⟦X⟧ := 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)
  have hwS := hasSubst_one_sub_exp_neg R
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have hsub := congrArg (PowerSeries.subst w) hinv
  rw [PowerSeries.subst_mul hwS, PowerSeries.subst_sub hwS, PowerSeries.subst_one,
    PowerSeries.subst_X hwS] at hsub
  have hexp_mul : PowerSeries.rescale (-1 : R) (PowerSeries.exp R) * PowerSeries.exp R = 1 := by
    simpa using PowerSeries.exp_mul_exp_eq_exp_add (-1 : R) 1
  calc
    PowerSeries.subst w (PowerSeries.invOneSubPow R 1 : R⟦X⟧)
      = (PowerSeries.subst w (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - w)) *
          PowerSeries.exp R := by
        rw [mul_assoc, show 1 - w = PowerSeries.rescale (-1 : R) (PowerSeries.exp R) by
          dsimp [w]; ring, hexp_mul, mul_one]
    _ = PowerSeries.exp R := by rw [hsub, one_mul]

/-- Substitution of $w = 1 - e^{-X}$ into $(1 - X)^{-2}$ yields $e^{2X}$. -/
theorem subst_invOneSubPow_two_one_sub_exp_neg (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.invOneSubPow R 2 : R⟦X⟧).subst
        (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      PowerSeries.rescale (2 : R) (PowerSeries.exp R) := by
  have hwS := hasSubst_one_sub_exp_neg R
  have h2 : (PowerSeries.invOneSubPow R 2 : R⟦X⟧) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  rw [h2, PowerSeries.subst_mul hwS, subst_invOneSubPow_one_one_sub_exp_neg]
  have h1 : PowerSeries.rescale (1 : R) (PowerSeries.exp R) = PowerSeries.exp R := by
    rw [PowerSeries.rescale_one, RingHom.id_apply]
  nth_rw 1 [← h1]; nth_rw 2 [← h1]
  rw [PowerSeries.exp_mul_exp_eq_exp_add, one_add_one_eq_two]

/-- Substitution of $w = 1 - e^{-X}$ into $\frac{X}{(1 - X)^2}$ yields
$(e^{2X} - 1) - (e^X - 1)$. -/
theorem subst_X_mul_invOneSubPow_two_one_sub_exp_neg (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)).subst
        (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1) - (PowerSeries.exp R - 1) := by
  have hwS := hasSubst_one_sub_exp_neg R
  rw [PowerSeries.subst_mul hwS, PowerSeries.subst_X hwS, subst_invOneSubPow_two_one_sub_exp_neg]
  have hmul : PowerSeries.rescale (-1 : R) (PowerSeries.exp R) *
      PowerSeries.rescale (2 : R) (PowerSeries.exp R) = PowerSeries.exp R := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, show (-1 : R) + 2 = 1 by ring,
      PowerSeries.rescale_one, RingHom.id_apply]
  rw [sub_mul, one_mul, hmul]; ring

private lemma subst_exp_C_mul_rescale_two_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    (PowerSeries.exp R).subst
        (PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)) =
      PowerSeries.egf fun l ↦ (2 : R) ^ l * Combinatorics.touchardBellPoly l x := by
  have h2X := PowerSeries.HasSubst.smul_X' (R := R) (2 : R)
  have hce := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
    PowerSeries.constantCoeff (PowerSeries.C x * (PowerSeries.exp R - 1)) = 0)
  have harg : PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1) =
      (PowerSeries.C x * (PowerSeries.exp R - 1)).subst ((2 : R) • PowerSeries.X : R⟦X⟧) := by
    rw [← PowerSeries.rescale_eq_subst, map_mul, rescale_C, map_sub, map_one]
  rw [harg, ← PowerSeries.subst_comp_subst_apply hce h2X, egf_touchardBellPoly,
    ← PowerSeries.rescale_eq_subst]
  ext l; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_egf, PowerSeries.coeff_egf]; ring

private lemma subst_exp_C_mul_u_one_sub_exp_neg {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.subst (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R))
        (PowerSeries.subst
          (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)))
          (PowerSeries.exp R)) =
      (PowerSeries.exp R).subst
          (PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)) *
        (PowerSeries.exp R).subst (PowerSeries.C (-x) * (PowerSeries.exp R - 1)) := by
  let u : R⟦X⟧ := PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)
  let w : R⟦X⟧ := 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)
  have hcxu := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u] :
    PowerSeries.constantCoeff (PowerSeries.C x * u) = 0)
  have hwS := hasSubst_one_sub_exp_neg R
  have hC : PowerSeries.subst w (PowerSeries.C x) = PowerSeries.C x := by
    simpa [PowerSeries.C_apply] using PowerSeries.subst_C (a := w) x
  have harg : PowerSeries.subst w (PowerSeries.C x * u) =
      PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1) +
        PowerSeries.C (-x) * (PowerSeries.exp R - 1) := by
    rw [PowerSeries.subst_mul hwS, hC, subst_X_mul_invOneSubPow_two_one_sub_exp_neg, map_neg]
    ring
  have ha0 : PowerSeries.constantCoeff
      (PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, map_sub, constantCoeff_rescale,
      PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_one, sub_self, mul_zero]
  have hb0 : PowerSeries.constantCoeff (PowerSeries.C (-x) * (PowerSeries.exp R - 1)) = 0 := by
    simp
  rw [PowerSeries.subst_comp_subst_apply hcxu hwS, harg,
    subst_exp_add_of_constantCoeff_zero ha0 hb0]

/-- Repaired Bell-polynomial convolution identity for $L_n(x)$:
$\sum_{k=0}^{n} \binom{n}{k} 2^k \phi_k(x) \phi_{n - k}(-x) =
\sum_{k=0}^{n} (-1)^{n - k} {n \brace k} L_k(x)$
for every $x$ in a commutative $\mathbb{Q}$-algebra $R$. -/
theorem sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL {R : Type*}
    [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (2 : R) ^ k *
          Combinatorics.touchardBellPoly k x * Combinatorics.touchardBellPoly (n - k) (-x) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * (n.stirlingSecond k : R) * (polyL R k).eval x := by
  let w : R⟦X⟧ := 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)
  have h := congrArg (PowerSeries.subst w) (egf_polyL x)
  rw [subst_exp_C_mul_u_one_sub_exp_neg, subst_exp_C_mul_rescale_two_exp_sub_one,
    egf_touchardBellPoly, PowerSeries.egf_mul, subst_egf_one_sub_exp_neg,
    PowerSeries.egf_eq_iff, funext_iff] at h
  have hn := h n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
  simp_rw [← mul_assoc] at hn ⊢
  exact hn.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Polynomial form of the repaired Bell-polynomial convolution identity for $L_n(X)$ in $R[X]$. -/
theorem sum_choose_degenerateBell_eq_sum_stirlingSecond_polyL
    (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R[X]) * (2 : R[X]) ^ k * Polynomial.degenerateBell R 0 k *
          (Polynomial.degenerateBell R 0 (n - k)).comp (-Polynomial.X) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R[X]) ^ (n - k) * (n.stirlingSecond k : R[X]) * polyL R k := by
  have h := sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL (R := R[X]) n Polynomial.X
  refine (Finset.sum_congr rfl fun _ _ ↦ ?_).symm.trans
    (h.trans (Finset.sum_congr rfl fun _ _ ↦ ?_))
  · rw [touchardBellPoly_X_eq_degenerateBell, touchardBellPoly_neg_X_eq_degenerateBell_comp]
  · rw [← map_polyL (Polynomial.C (R := R)), eval_map_C_X]

/-- Bell-polynomial convolution identity for $K_n(x)$:
$x \sum_{l=0}^{n} {n \brace l} K_l(x) (-1)^{n - l} =
\sum_{l=0}^{n} \binom{n}{l} 2^l \phi_{l + 1}(x) \phi_{n - l}(-x)$
for all $x$ in a commutative $\mathbb{Q}$-algebra $R$. -/
theorem mul_sum_stirlingSecond_polyK_eq {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    x * ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (polyK R l).eval x * (-1 : R) ^ (n - l) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * (2 : R) ^ l *
          Combinatorics.touchardBellPoly (l + 1) x *
          Combinatorics.touchardBellPoly (n - l) (-x) := by
  let w : R⟦X⟧ := 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)
  have hwS := hasSubst_one_sub_exp_neg R
  have h := congrArg (fun f : R⟦X⟧ ↦ PowerSeries.C (2 * x) * PowerSeries.subst w f) (egf_polyK x)
  rw [PowerSeries.subst_mul hwS, subst_invOneSubPow_two_one_sub_exp_neg,
    subst_exp_C_mul_u_one_sub_exp_neg, subst_egf_one_sub_exp_neg] at h
  let F : R⟦X⟧ := (PowerSeries.exp R).subst
    (PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1))
  let G : R⟦X⟧ := (PowerSeries.exp R).subst (PowerSeries.C (-x) * (PowerSeries.exp R - 1))
  have harg0 : PowerSeries.constantCoeff
      (PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, map_sub, constantCoeff_rescale,
      PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_one, sub_self, mul_zero]
  have hF_deriv : d⁄dX F =
      PowerSeries.C (2 * x) * PowerSeries.rescale (2 : R) (PowerSeries.exp R) * F := by
    dsimp [F]
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' harg0),
      PowerSeries.derivative_exp, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
      add_zero, smul_eq_mul, map_sub, PowerSeries.derivative_one, sub_zero, derivative_rescale,
      PowerSeries.derivative_exp, show PowerSeries.C (2 * x) = PowerSeries.C x * PowerSeries.C 2
        by rw [← map_mul, mul_comm]]
    ring
  have hF_deriv2 : d⁄dX F =
      PowerSeries.egf fun l ↦ (2 : R) ^ (l + 1) * Combinatorics.touchardBellPoly (l + 1) x := by
    dsimp [F]; rw [subst_exp_C_mul_rescale_two_exp_sub_one, PowerSeries.derivative_egf]
  have hLHS : PowerSeries.C (2 * x) * PowerSeries.egf (fun n ↦ ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (-1 : R) ^ (n - l) * (polyK R l).eval x) =
      PowerSeries.egf fun n ↦ ((2 : ℕ) : R) * (x * ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (polyK R l).eval x * (-1 : R) ^ (n - l)) := by
    rw [PowerSeries.C_mul_egf]; congr 1; ext m
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
  have hRHS : PowerSeries.C (2 * x) * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) * (F * G)) =
      PowerSeries.egf fun n ↦ ((2 : ℕ) : R) * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) *
        (2 : R) ^ l * Combinatorics.touchardBellPoly (l + 1) x *
        Combinatorics.touchardBellPoly (n - l) (-x) := by
    rw [show PowerSeries.C (2 * x) * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) * (F * G)) =
        d⁄dX F * G by rw [hF_deriv]; ring, hF_deriv2]
    dsimp [G]; rw [egf_touchardBellPoly, PowerSeries.egf_mul]; congr 1; ext m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
  change PowerSeries.C (2 * x) * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) * (F * G)) =
      _ at h
  rw [hLHS, hRHS, PowerSeries.egf_eq_iff, funext_iff] at h
  have h2 := congrArg (fun z : R ↦ ((2 : ℕ) : ℚ)⁻¹ • z) (h n)
  rw [TauCeti.inv_natCast_smul_natCast_mul (by decide : (2 : ℕ) ≠ 0),
    TauCeti.inv_natCast_smul_natCast_mul (by decide : (2 : ℕ) ≠ 0)] at h2
  exact h2.symm

/-- Polynomial form of the Bell-polynomial convolution identity for $K_n(X)$ in $R[X]$. -/
theorem X_mul_sum_stirlingSecond_polyK_eq (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Polynomial.X *
        ∑ l ∈ Finset.range (n + 1),
          (n.stirlingSecond l : R[X]) * polyK R l * (-1 : R[X]) ^ (n - l) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R[X]) * (2 : R[X]) ^ l *
          Polynomial.degenerateBell R 0 (l + 1) *
          (Polynomial.degenerateBell R 0 (n - l)).comp (-Polynomial.X) := by
  have h := mul_sum_stirlingSecond_polyK_eq (R := R[X]) n Polynomial.X
  refine (congrArg (Polynomial.X * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)).symm.trans
    (h.trans (Finset.sum_congr rfl fun _ _ ↦ ?_))
  · rw [← map_polyK (Polynomial.C (R := R)), eval_map_C_X]
  · rw [touchardBellPoly_X_eq_degenerateBell, touchardBellPoly_neg_X_eq_degenerateBell_comp]

/-- Bell-polynomial convolution identity for $J_n(x)$ with cleared sign $(-1)^{n - l + 1}$ over
any commutative $\mathbb{Q}$-algebra $R$:
$x \sum_{l=0}^{n} {n \brace l} J_l(x) (-1)^{n - l + 1} =
\sum_{l=0}^{n} \binom{n}{l} 2^l \phi_l(x) \phi_{n + 1 - l}(-x)$. -/
theorem mul_sum_stirlingSecond_polyJ_eq {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    x * ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (polyJ R l).eval x * (-1 : R) ^ (n - l + 1) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * (2 : R) ^ l *
          Combinatorics.touchardBellPoly l x * Combinatorics.touchardBellPoly (n + 1 - l) (-x) := by
  let w : R⟦X⟧ := 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)
  have hwS := hasSubst_one_sub_exp_neg R
  have h := congrArg (fun f : R⟦X⟧ ↦ PowerSeries.C (-x) * PowerSeries.subst w f) (egf_polyJ x)
  rw [PowerSeries.subst_mul hwS, subst_invOneSubPow_one_one_sub_exp_neg,
    subst_exp_C_mul_u_one_sub_exp_neg, subst_egf_one_sub_exp_neg] at h
  let F : R⟦X⟧ := (PowerSeries.exp R).subst
    (PowerSeries.C x * (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1))
  let G : R⟦X⟧ := (PowerSeries.exp R).subst (PowerSeries.C (-x) * (PowerSeries.exp R - 1))
  have hG_deriv : d⁄dX G = PowerSeries.C (-x) * PowerSeries.exp R * G := by
    have hargS := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
      PowerSeries.constantCoeff (PowerSeries.C (-x) * (PowerSeries.exp R - 1)) = 0)
    dsimp [G]
    rw [PowerSeries.derivative_subst hargS, PowerSeries.derivative_exp, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, map_sub,
      PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_exp]; ring
  have hG_deriv2 : d⁄dX G =
      PowerSeries.egf fun m ↦ Combinatorics.touchardBellPoly (m + 1) (-x) := by
    dsimp [G]; rw [egf_touchardBellPoly, PowerSeries.derivative_egf]
  have hLHS : PowerSeries.C (-x) * PowerSeries.egf (fun n ↦ ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (-1 : R) ^ (n - l) * (polyJ R l).eval x) =
      PowerSeries.egf fun n ↦ x * ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (polyJ R l).eval x * (-1 : R) ^ (n - l + 1) := by
    rw [PowerSeries.C_mul_egf]; congr 1; ext m; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
  have hRHS : PowerSeries.C (-x) * (PowerSeries.exp R * (F * G)) =
      PowerSeries.egf fun n ↦ ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * (2 : R) ^ l *
        Combinatorics.touchardBellPoly l x * Combinatorics.touchardBellPoly (n + 1 - l) (-x) := by
    rw [show PowerSeries.C (-x) * (PowerSeries.exp R * (F * G)) = F * d⁄dX G by
        rw [hG_deriv]; ring, hG_deriv2]
    dsimp [F]; rw [subst_exp_C_mul_rescale_two_exp_sub_one, PowerSeries.egf_mul]
    congr 1; ext m; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show m - l + 1 = m + 1 - l by omega]; ring
  change PowerSeries.C (-x) * (PowerSeries.exp R * (F * G)) = _ at h
  rw [hLHS, hRHS, PowerSeries.egf_eq_iff, funext_iff] at h
  exact (h n).symm

private lemma units_neg_one_zpow_sub_one {R : Type*} [Ring R] {n l : ℕ} (hln : l ≤ n) :
    (((-1 : Rˣ) ^ ((n : ℤ) - (l : ℤ) - 1) : Rˣ) : R) = (-1 : R) ^ (n - l + 1) := by
  have hexp : (n : ℤ) - (l : ℤ) - 1 = ((n - l + 1 : ℕ) : ℤ) - 2 := by omega
  have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by simp
  rw [hexp, zpow_sub, hsq, inv_one, mul_one, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- Bell-polynomial convolution identity for $J_n(x)$ with integer exponent via unit powers
`↑((-1 : Rˣ) ^ ((n : ℤ) - (l : ℤ) - 1))` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem mul_sum_stirlingSecond_polyJ_units_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    x * ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : R) * (polyJ R l).eval x *
          (((-1 : Rˣ) ^ ((n : ℤ) - (l : ℤ) - 1) : Rˣ) : R) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * (2 : R) ^ l *
          Combinatorics.touchardBellPoly l x * Combinatorics.touchardBellPoly (n + 1 - l) (-x) := by
  refine (congrArg (x * ·) (Finset.sum_congr rfl fun l hl ↦ ?_)).trans
    (mul_sum_stirlingSecond_polyJ_eq n x)
  rw [units_neg_one_zpow_sub_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

/-- Bell-polynomial convolution identity for $J_n(x)$ with literal integer exponent
`(-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1)` over a field $K$ of characteristic zero. -/
theorem mul_sum_stirlingSecond_polyJ_zpow_eq {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (x : K) :
    x * ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : K) * (polyJ K l).eval x * (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : K) * (2 : K) ^ l *
          Combinatorics.touchardBellPoly l x * Combinatorics.touchardBellPoly (n + 1 - l) (-x) := by
  refine (congrArg (x * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)).trans
    (mul_sum_stirlingSecond_polyJ_units_eq n x)
  have hneg : (-1 : K) = ((-1 : Kˣ) : K) := by simp
  rw [hneg, ← Units.val_zpow_eq_zpow_val]

/-- Polynomial form of the Bell-polynomial convolution identity for $J_n(X)$ in $R[X]$ with
cleared sign $(-1)^{n - l + 1}$. -/
theorem X_mul_sum_stirlingSecond_polyJ_eq (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Polynomial.X *
        ∑ l ∈ Finset.range (n + 1),
          (n.stirlingSecond l : R[X]) * polyJ R l * (-1 : R[X]) ^ (n - l + 1) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R[X]) * (2 : R[X]) ^ l *
          Polynomial.degenerateBell R 0 l *
          (Polynomial.degenerateBell R 0 (n + 1 - l)).comp (-Polynomial.X) := by
  have h := mul_sum_stirlingSecond_polyJ_eq (R := R[X]) n Polynomial.X
  refine (congrArg (Polynomial.X * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)).symm.trans
    (h.trans (Finset.sum_congr rfl fun _ _ ↦ ?_))
  · rw [← map_polyJ (Polynomial.C (R := R)), eval_map_C_X]
  · rw [touchardBellPoly_X_eq_degenerateBell, touchardBellPoly_neg_X_eq_degenerateBell_comp]

/-- Polynomial form of the Bell-polynomial convolution identity for $J_n(X)$ in $R[X]$ using unit
integer powers `↑((-1 : R[X]ˣ) ^ ((n : ℤ) - (l : ℤ) - 1))`. -/
theorem X_mul_sum_stirlingSecond_polyJ_units_eq (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Polynomial.X *
        ∑ l ∈ Finset.range (n + 1),
          (n.stirlingSecond l : R[X]) * polyJ R l *
            (((-1 : R[X]ˣ) ^ ((n : ℤ) - (l : ℤ) - 1) : R[X]ˣ) : R[X]) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R[X]) * (2 : R[X]) ^ l *
          Polynomial.degenerateBell R 0 l *
          (Polynomial.degenerateBell R 0 (n + 1 - l)).comp (-Polynomial.X) := by
  refine (congrArg (Polynomial.X * ·) (Finset.sum_congr rfl fun l hl ↦ ?_)).trans
    (X_mul_sum_stirlingSecond_polyJ_eq R n)
  rw [units_neg_one_zpow_sub_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

/-- Counterexample over $\mathbb{R}$ showing that the un-negated Bell-polynomial sum printed in the
source identity for $L_n(x)$ disagrees with the right-hand side at $n = 1$ for every nonzero
$x \in \mathbb{R}$ (yielding $3x \ne x$). -/
theorem thm3_7_printed_disproof_real {x : ℝ} (hx : x ≠ 0) :
    (∑ k ∈ Finset.range 2,
        ((1 : ℕ).choose k : ℝ) * (2 : ℝ) ^ k *
          Combinatorics.touchardBellPoly k x * Combinatorics.touchardBellPoly (1 - k) x) ≠
      ∑ k ∈ Finset.range 2,
        (-1 : ℝ) ^ (1 - k) * ((1 : ℕ).stirlingSecond k : ℝ) * (polyL ℝ k).eval x := by
  have hT1 : Combinatorics.touchardBellPoly 1 x = x := by
    rw [Combinatorics.touchardBellPoly_def, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    simp [Nat.stirlingSecond]
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, polyL_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    pow_zero, pow_one, one_mul, mul_one, Combinatorics.touchardBellPoly_zero, hT1,
    Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self, Nat.cast_zero, Polynomial.eval_X]
  intro heq; apply hx; linarith

/-- Counterexample in $\mathbb{R}[X]$ showing that the un-negated Bell-polynomial identity printed
for $L_n(X)$ fails at $n = 1$. -/
theorem thm3_7_printed_disproof_poly :
    (∑ k ∈ Finset.range 2,
        ((1 : ℕ).choose k : ℝ[X]) * (2 : ℝ[X]) ^ k *
          Polynomial.degenerateBell ℝ 0 k * Polynomial.degenerateBell ℝ 0 (1 - k)) ≠
      ∑ k ∈ Finset.range 2,
        (-1 : ℝ[X]) ^ (1 - k) * ((1 : ℕ).stirlingSecond k : ℝ[X]) * polyL ℝ k := by
  intro heq
  have h1 := congrArg (Polynomial.eval (1 : ℝ)) heq
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_neg, Polynomial.eval_one,
    eval_degenerateBell_zero] at h1
  exact thm3_7_printed_disproof_real (one_ne_zero : (1 : ℝ) ≠ 0) h1

end BellConvolutions

end Papers.arxiv_2607_13489
