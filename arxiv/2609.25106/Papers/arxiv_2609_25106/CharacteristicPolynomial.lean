module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, Kalyan Barman, Soumon
   Roy, Ritam Sinha, "An Integral Representation of the Generalized Fibonacci Numbers",
   arXiv:2609.25106, https://arxiv.org/abs/2609.25106, DOI:
   https://doi.org/10.1080/00150517.2025.2540644. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.GeomSumRoot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Characteristic Polynomial of $k$-Generalized Fibonacci Numbers

This module develops the complex characteristic polynomial
$f_k(z) = z^k - \sum_{j=0}^{k-1} z^j$ ($k \ge 2$) of the $k$-generalized Fibonacci sequence
and proves Miles's and Miller's root localization and simplicity theorem:
1. $f_k$ has a unique simple positive real root
   $\phi_k = (\mathrm{Real.geomSumRoot}\ k)^{-1} \in (1, 2)$;
2. all remaining $k - 1$ complex roots satisfy $\|z\| < 1$;
3. all complex roots of $f_k$ are simple (`(charPoly k).Separable` and `(charPoly k).roots.Nodup`),
   so $f_k$ factors into $k$ distinct linear factors in $\mathbb{C}[X]$.

## Main declarations

- `Papers.arxiv_2609_25106.charPoly`, `Papers.arxiv_2609_25106.eval_charPoly`,
  `Papers.arxiv_2609_25106.X_sub_one_mul_charPoly`: the characteristic polynomial $f_k(X)$ and
  its closed-form identity $(X - 1) f_k(X) = X^{k+1} - 2 X^k + 1$.
- `Papers.arxiv_2609_25106.dominantRoot`, `Papers.arxiv_2609_25106.one_lt_dominantRoot`,
  `Papers.arxiv_2609_25106.dominantRoot_lt_two`,
  `Papers.arxiv_2609_25106.isRoot_charPoly_dominantRoot`,
  `Papers.arxiv_2609_25106.eq_dominantRoot_of_isRoot`: existence, location in $(1, 2)$, and
  uniqueness of the positive real root $\phi_k$.
- `Papers.arxiv_2609_25106.eval_derivative_charPoly_ne_zero`,
  `Papers.arxiv_2609_25106.separable_charPoly`,
  `Papers.arxiv_2609_25106.nodup_roots_charPoly`: simplicity of all complex roots of $f_k$.
- `Papers.arxiv_2609_25106.norm_lt_one_of_isRoot_ne`,
  `Papers.arxiv_2609_25106.norm_lt_dominantRoot_of_isRoot`: open unit-disk localization of all
  subdominant complex roots via Rouché's theorem.
- `Papers.arxiv_2609_25106.rootEnum`,
  `Papers.arxiv_2609_25106.eval_charPoly_eq_prod_of_enum`,
  `Papers.arxiv_2609_25106.eval_derivative_charPoly_eq_prod_of_enum`: root enumeration and
  linear factorization identities.

## Source correspondence

- `Chakraborty.tex` (`arXiv:2609.25106v1`), Section 2, Theorem 2.1 (lines 110–118):
  - Part (a) ($1 < z_0 < 2$): `Papers.arxiv_2609_25106.dominantRoot`,
    `Papers.arxiv_2609_25106.one_lt_dominantRoot`,
    `Papers.arxiv_2609_25106.dominantRoot_lt_two`,
    `Papers.arxiv_2609_25106.isRoot_charPoly_dominantRoot`,
    `Papers.arxiv_2609_25106.eq_dominantRoot_of_isRoot`.
  - Part (b) (remaining $k - 1$ zeros inside the open unit disk):
    `Papers.arxiv_2609_25106.norm_lt_one_of_isRoot_ne`,
    `Papers.arxiv_2609_25106.card_roots_charPoly`.
  - Part (c) (simplicity of all zeros):
    `Papers.arxiv_2609_25106.eval_derivative_charPoly_ne_zero`,
    `Papers.arxiv_2609_25106.separable_charPoly`,
    `Papers.arxiv_2609_25106.nodup_roots_charPoly`.
-/

@[expose] public section

open Complex Metric Polynomial
open scoped BigOperators

namespace Papers.arxiv_2609_25106

/-- The $k$-generalized Fibonacci characteristic polynomial
$f_k(X) = X^k - \sum_{j=0}^{k-1} X^j \in \mathbb{C}[X]$. -/
noncomputable def charPoly (k : ℕ) : ℂ[X] :=
  X ^ k - ∑ j ∈ Finset.range k, X ^ j

/-- Definitional unfolding of `charPoly`. -/
theorem charPoly_def (k : ℕ) :
    charPoly k = X ^ k - ∑ j ∈ Finset.range k, X ^ j :=
  rfl

/-- Evaluation of `charPoly k` at `z : ℂ`. -/
@[simp, grind =]
theorem eval_charPoly (k : ℕ) (z : ℂ) :
    (charPoly k).eval z = z ^ k - ∑ j ∈ Finset.range k, z ^ j := by
  simp [charPoly_def, eval_finsetSum]

/-- For `k = 2`, `charPoly 2 = X ^ 2 - X - 1`. -/
theorem charPoly_two : charPoly 2 = X ^ 2 - X - 1 := by
  rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Polynomial identity `(X - 1) * charPoly k = X ^ (k + 1) - 2 * X ^ k + 1`. -/
theorem X_sub_one_mul_charPoly (k : ℕ) :
    (X - 1) * charPoly k = X ^ (k + 1) - 2 * X ^ k + 1 := by
  rw [charPoly_def, mul_sub]
  have hgeom : (X - 1) * ∑ j ∈ Finset.range k, (X : ℂ[X]) ^ j = (X : ℂ[X]) ^ k - 1 := by
    rw [mul_comm, geom_sum_mul (X : ℂ[X]) k]
  rw [hgeom]
  ring

/-- Scalar evaluation identity `(z - 1) * (charPoly k).eval z = z ^ (k + 1) - 2 * z ^ k + 1`. -/
theorem sub_one_mul_eval_charPoly (k : ℕ) (z : ℂ) :
    (z - 1) * (charPoly k).eval z = z ^ (k + 1) - 2 * z ^ k + 1 := by
  have h := congrArg (eval z) (X_sub_one_mul_charPoly k)
  simpa using h

/-- For `z ≠ 1`, `(charPoly k).eval z = (z ^ (k + 1) - 2 * z ^ k + 1) / (z - 1)`. -/
theorem eval_charPoly_eq_div {k : ℕ} {z : ℂ} (hz : z ≠ 1) :
    (charPoly k).eval z = (z ^ (k + 1) - 2 * z ^ k + 1) / (z - 1) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hz)
    (by rw [mul_comm]; exact sub_one_mul_eval_charPoly k z)

private lemma natDegree_sum_range_lt {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, (X : ℂ[X]) ^ j).natDegree < k := by
  refine (natDegree_sum_le (Finset.range k) (fun j ↦ (X : ℂ[X]) ^ j)).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hk, fun j hj ↦ ?_⟩
  simp only [Function.comp_apply, natDegree_X_pow]
  exact Finset.mem_range.mp hj

/-- Leading-degree bound: `charPoly k` is monic for `k ≥ 1`. -/
theorem monic_charPoly {k : ℕ} (hk : 1 ≤ k) : (charPoly k).Monic := by
  rw [charPoly_def]
  refine (monic_X_pow k).sub_of_left ?_
  exact degree_lt_degree (by rw [natDegree_X_pow]; exact natDegree_sum_range_lt hk)

/-- The degree of `charPoly k` is `k` for `k ≥ 1`. -/
theorem natDegree_charPoly {k : ℕ} (hk : 1 ≤ k) : (charPoly k).natDegree = k := by
  rw [charPoly_def]
  have hdeg := natDegree_sum_range_lt hk
  have hX : ((X : ℂ[X]) ^ k).natDegree = k := natDegree_X_pow k
  rw [natDegree_sub_eq_left_of_natDegree_lt (hX.symm ▸ hdeg), hX]

/-- `charPoly k` is nonzero for `k ≥ 1`. -/
theorem charPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) : charPoly k ≠ 0 :=
  (monic_charPoly hk).ne_zero

/-- Evaluation of `charPoly k` at `1` is `1 - k`. -/
theorem eval_charPoly_one (k : ℕ) : (charPoly k).eval 1 = 1 - k := by
  simp

/-- `1` is not a root of `charPoly k` for `k ≥ 2`. -/
theorem eval_charPoly_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : (charPoly k).eval 1 ≠ 0 := by
  rw [eval_charPoly_one, sub_ne_zero]
  intro h
  have h' : (1 : ℂ) = ((k : ℕ) : ℂ) := h
  have hnat : 1 = k := by exact_mod_cast h'
  omega

/-- `0` is not a root of `charPoly k` for `k ≥ 1`. -/
theorem eval_charPoly_zero_ne_zero {k : ℕ} (hk : 1 ≤ k) : (charPoly k).eval 0 ≠ 0 := by
  rw [eval_charPoly, zero_pow (by omega), zero_sub, neg_ne_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    exact zero_pow hj0
  · intro h0
    exact (h0 (Finset.mem_range.mpr (by omega))).elim

/-- The dominant positive real root $\phi_k = (\mathrm{Real.geomSumRoot}\ k)^{-1} \in (1, 2)$ of
`charPoly k` for `k ≥ 2`. -/
noncomputable def dominantRoot (k : ℕ) : ℝ :=
  (Real.geomSumRoot k)⁻¹

/-- Definitional unfolding of `dominantRoot`. -/
theorem dominantRoot_def (k : ℕ) : dominantRoot k = (Real.geomSumRoot k)⁻¹ := rfl

/-- For `k ≥ 2`, `1 < dominantRoot k`. -/
theorem one_lt_dominantRoot {k : ℕ} (hk : 2 ≤ k) : 1 < dominantRoot k :=
  Real.one_lt_inv_geomSumRoot hk

/-- For `k ≥ 1`, `dominantRoot k < 2`. -/
theorem dominantRoot_lt_two {k : ℕ} (hk : 1 ≤ k) : dominantRoot k < 2 :=
  Real.inv_geomSumRoot_lt_two hk

/-- For `k ≥ 2`, `dominantRoot k` is a complex root of `charPoly k`. -/
theorem isRoot_charPoly_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    (charPoly k).IsRoot (dominantRoot k : ℂ) := by
  rw [IsRoot.def, eval_charPoly, sub_eq_zero]
  have heq : (dominantRoot k) ^ k = ∑ j ∈ Finset.range k, (dominantRoot k) ^ j :=
    Real.inv_geomSumRoot_pow_eq_sum (by omega)
  have hcoe := congrArg (Complex.ofReal) heq
  push_cast at hcoe
  exact hcoe

/-- Uniqueness of the positive real root of `charPoly k` in `(0, ∞)` for `k ≥ 2`. -/
theorem eq_dominantRoot_of_isRoot {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (hroot : (charPoly k).IsRoot (x : ℂ)) : x = dominantRoot k := by
  rw [IsRoot.def, eval_charPoly, sub_eq_zero] at hroot
  have hre := congrArg Complex.re hroot
  simp only [Complex.re_sum] at hre
  have hpow : ∀ j : ℕ, ((x : ℂ) ^ j).re = x ^ j := fun j ↦ by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hreal : x ^ k = ∑ j ∈ Finset.range k, x ^ j := by
    simpa [hpow] using hre
  exact (Real.eq_inv_geomSumRoot_iff (by omega) hx).mpr hreal

/-- For `k ≥ 2` and `z ∈ ℂ` with `‖z‖ = 1`, `(charPoly k).eval z ≠ 0`. -/
theorem eval_charPoly_ne_zero_of_norm_eq_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ = 1) : (charPoly k).eval z ≠ 0 := by
  intro hev
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hev
    exact eval_charPoly_one_ne_zero hk hev
  have hmul : z ^ (k + 1) - 2 * z ^ k + 1 = 0 := by
    rw [← sub_one_mul_eval_charPoly, hev, mul_zero]
  have h2z : 2 * z ^ k = z ^ (k + 1) + 1 := by linear_combination -hmul
  have hzk_norm : ‖z ^ k‖ = 1 := by simp [hz]
  have hzk1_norm : ‖z ^ (k + 1)‖ = 1 := by simp [hz]
  have hnorm_sum : ‖z ^ (k + 1) + 1‖ = 2 := by
    rw [← h2z, norm_mul, Complex.norm_ofNat, hzk_norm, mul_one]
  have hnorm_sq : ((z ^ (k + 1)).re + 1) ^ 2 + (z ^ (k + 1)).im ^ 2 = 4 := by
    have hsq : ‖z ^ (k + 1) + 1‖ ^ 2 = 4 := by rw [hnorm_sum]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simpa [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sq] using hsq
  have hnorm_sq1 : (z ^ (k + 1)).re ^ 2 + (z ^ (k + 1)).im ^ 2 = 1 := by
    have hsq : ‖z ^ (k + 1)‖ ^ 2 = 1 := by rw [hzk1_norm, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simpa [sq] using hsq
  have hre1 : (z ^ (k + 1)).re = 1 := by linarith
  have him0 : (z ^ (k + 1)).im = 0 := by nlinarith
  have hzk1_eq : z ^ (k + 1) = 1 := Complex.ext hre1 him0
  have hzk_eq : z ^ k = 1 := by
    have : 2 * z ^ k = 2 := by rw [h2z, hzk1_eq]; norm_num
    linear_combination this / 2
  have hz_eq_one : z = 1 := by
    have hpow : z ^ (k + 1) = z ^ k * z := by ring
    rw [hzk1_eq, hzk_eq, one_mul] at hpow
    exact hpow.symm
  exact hz1 hz_eq_one

/-- All complex roots of `charPoly k` are simple: if `(charPoly k).eval z = 0`, then
`(charPoly k).derivative.eval z ≠ 0`. -/
theorem eval_derivative_charPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (charPoly k).eval z = 0) : (charPoly k).derivative.eval z ≠ 0 := by
  intro hderiv
  set P : ℂ[X] := X ^ (k + 1) - 2 * X ^ k + 1
  have hP_eq : (X - 1) * charPoly k = P := X_sub_one_mul_charPoly k
  have hP_deriv : P.derivative = charPoly k + (X - 1) * (charPoly k).derivative := by
    rw [← hP_eq, derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul]
  have hP_deriv_eval : P.derivative.eval z = 0 := by
    rw [hP_deriv]
    simp [hz, hderiv]
  have hP_deriv_z : ((k + 1 : ℂ) * z - 2 * k) * z ^ (k - 1) = 0 := by
    have h1 := hP_deriv_eval
    simp only [P, derivative_add, derivative_sub, derivative_pow, derivative_X, mul_one,
      derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_one, add_zero,
      eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat] at h1
    rw [show k + 1 - 1 = k by omega] at h1
    simp only [Nat.cast_add, Nat.cast_one] at h1
    have hpow : z ^ k = z * z ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow] at h1
    linear_combination h1
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    exact eval_charPoly_zero_ne_zero (by omega) hz
  have hpow_ne : z ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hz0
  have hlin : (k + 1 : ℂ) * z - 2 * k = 0 := (mul_eq_zero.mp hP_deriv_z).resolve_right hpow_ne
  have hk1_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hz_eq : z = (2 * k : ℂ) / (k + 1 : ℂ) :=
    eq_div_of_mul_eq hk1_ne (by linear_combination hlin)
  have hP_eval : P.eval z = 0 := by
    have := congrArg (eval z) hP_eq
    simp only [eval_mul, eval_sub, eval_X, eval_one, hz, mul_zero] at this
    exact this.symm
  let r : ℝ := (2 * k : ℝ) / (k + 1 : ℝ)
  have hz_coe : z = (r : ℂ) := by
    rw [hz_eq]
    push_cast [r]
    rfl
  rw [hz_coe] at hP_eval
  have hPreal : r ^ (k + 1) - 2 * r ^ k + 1 = 0 := by
    have hre := congrArg Complex.re hP_eval
    simp only [P, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_one,
      Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hr_eq : r = 1 + ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
    dsimp [r]
    field_simp
    ring
  have hx_nonneg : (0 : ℝ) ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
    have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    exact div_nonneg (sub_nonneg.mpr hk2) hk_pos.le
  have hbern : 1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ≤ r ^ k := by
    rw [hr_eq]
    exact one_add_mul_le_pow (by linarith) k
  have hbern_strict : (k : ℝ) + 1 < 2 * r ^ k := by
    have hcalc : (k : ℝ) + 1 < 2 * (1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1))) := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [← sub_pos]
      have hdiff : 2 * (1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1))) - ((k : ℝ) + 1)
          = ((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1) := by
        field_simp
        ring
      rw [hdiff]
      exact div_pos (sq_pos_of_pos (by linarith)) hk_pos
    linarith
  have hP_neg : r ^ (k + 1) - 2 * r ^ k + 1 < 0 := by
    have hfac : r ^ (k + 1) - 2 * r ^ k = r ^ k * (r - 2) := by ring
    have hr_sub : r - 2 = -2 / ((k : ℝ) + 1) := by
      dsimp [r]
      field_simp
      ring
    rw [hfac, hr_sub]
    have hmul : r ^ k * (-2 / ((k : ℝ) + 1)) + 1 = (-(2 * r ^ k) + (k + 1)) / ((k : ℝ) + 1) := by
      field_simp
    rw [hmul]
    exact div_neg_of_neg_of_pos (by linarith) hk_pos
  linarith

/-- Every root of `charPoly k` is simple (`charPoly k` is separable). -/
theorem separable_charPoly {k : ℕ} (hk : 2 ≤ k) : (charPoly k).Separable := by
  rw [← nodup_roots_iff_of_splits (charPoly_ne_zero (by omega)) (IsAlgClosed.splits _)]
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [count_roots]
  by_cases hz : (charPoly k).IsRoot z
  · have hnd : (charPoly k).derivative.eval z ≠ 0 := eval_derivative_charPoly_ne_zero hk hz.eq_zero
    by_contra hgt
    have hlt : 1 < (charPoly k).rootMultiplicity z := Nat.lt_of_not_ge hgt
    have hdv := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    exact hnd hdv
  · rw [rootMultiplicity_eq_zero hz]
    exact zero_le_one

/-- `charPoly k` has no repeated complex roots (`(charPoly k).roots.Nodup`). -/
theorem nodup_roots_charPoly {k : ℕ} (hk : 2 ≤ k) : (charPoly k).roots.Nodup :=
  Polynomial.nodup_roots (separable_charPoly hk)

/-- Total number of complex roots of `charPoly k` is `k`. -/
theorem card_roots_charPoly {k : ℕ} (hk : 1 ≤ k) : (charPoly k).roots.card = k := by
  have hsp : (charPoly k).Splits := IsAlgClosed.splits _
  rw [hsp.natDegree_eq_card_roots.symm, natDegree_charPoly hk]

/-- For any nonzero polynomial `p : ℂ[X]` and `z : ℂ`, the analytic order `analyticOrderNatAt`
of `fun w ↦ p.eval w` at `z` equals `p.rootMultiplicity z`. -/
private lemma analyticOrderNatAt_eval_poly {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w ↦ p.eval w) z = p.rootMultiplicity z := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp z, ENat.toNat_natCast]

/-- For `1 < r < dominantRoot k`, we have `r ^ (k + 1) + 1 < 2 * r ^ k`. -/
private lemma pow_add_one_lt_two_mul_pow {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr1 : 1 < r)
    (hr2 : r < dominantRoot k) : r ^ (k + 1) + 1 < 2 * r ^ k := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hgt_root : Real.geomSumRoot k < r⁻¹ := by
    rw [dominantRoot_def] at hr2
    exact (lt_inv_comm₀ (Real.geomSumRoot_pos (by omega)) hr_pos).mpr hr2
  have hgs : 1 < Real.geomSum k r⁻¹ :=
    (Real.one_lt_geomSum_iff (by omega) hinv_pos.le).mpr hgt_root
  have hmul : 0 < (Real.geomSum k r⁻¹ - 1) * (1 - r⁻¹) :=
    mul_pos (sub_pos.mpr hgs) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1))
  have hid : (Real.geomSum k r⁻¹ - 1) * (1 - r⁻¹) = -(r⁻¹ ^ (k + 1) - 2 * r⁻¹ + 1) := by
    have := Real.geomSum_sub_one_mul k r⁻¹
    linarith
  rw [hid] at hmul
  have hneg : r⁻¹ ^ (k + 1) - 2 * r⁻¹ + 1 < 0 := by linarith
  have hpow_pos : 0 < r ^ (k + 1) := pow_pos hr_pos (k + 1)
  have hprod := mul_lt_mul_of_pos_left hneg hpow_pos
  rw [mul_zero] at hprod
  have hexp : r ^ (k + 1) * (r⁻¹ ^ (k + 1) - 2 * r⁻¹ + 1) = 1 - 2 * r ^ k + r ^ (k + 1) := by
    rw [mul_add, mul_sub, mul_one, inv_pow, mul_inv_cancel₀ hpow_pos.ne']
    have hpow_split : r ^ (k + 1) * r⁻¹ = r ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
    linarith
  rw [hexp] at hprod
  linarith

/-- For any `r ∈ (1, dominantRoot k)`, `charPoly k` has exactly `k - 1` roots (counted with
multiplicity) inside `ball 0 r`. -/
private lemma card_roots_in_ball_eq_pred {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr1 : 1 < r)
    (hr2 : r < dominantRoot k) :
    (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (fun w ↦ (charPoly k).eval w) z) = k - 1 := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hcp_ne : charPoly k ≠ 0 := charPoly_ne_zero (by omega)
  set F : ℂ → ℂ := fun w ↦ (w - 1) * (charPoly k).eval w
  set G : ℂ → ℂ := fun w ↦ -2 * w ^ k
  have hF_eq : F = fun w ↦ w ^ (k + 1) - 2 * w ^ k + 1 := by
    ext w
    exact sub_one_mul_eval_charPoly k w
  have hF_an : AnalyticOnNhd ℂ F (closedBall 0 r) := by
    rw [hF_eq]
    intro w _
    fun_prop
  have hG_an : AnalyticOnNhd ℂ G (closedBall 0 r) := by
    intro w _
    fun_prop
  have hs : ∀ w ∈ sphere (0 : ℂ) r, ‖G w - F w‖ < ‖G w‖ := by
    intro w hw
    have hwn : ‖w‖ = r := by simpa [mem_sphere_iff_norm] using hw
    have hGF : G w - F w = -(w ^ (k + 1) + 1) := by
      rw [hF_eq]
      dsimp [G]
      ring
    rw [hGF, norm_neg]
    calc
      ‖w ^ (k + 1) + 1‖ ≤ ‖w ^ (k + 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = r ^ (k + 1) + 1 := by simp [hwn]
      _ < 2 * r ^ k := pow_add_one_lt_two_mul_pow hk hr1 hr2
      _ = ‖G w‖ := by
        dsimp [G]
        rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, hwn]
  have hrouche := TauCeti.rouche hG_an hF_an hs
  have hG_poly : G = fun w ↦ ((-2 : ℂ[X]) * X ^ k).eval w := by
    ext w
    simp [G]
  have hG_count : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt G z) = k := by
    have hfin : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt G z) =
        ∑ z ∈ ({0} : Finset ℂ), analyticOrderNatAt G z := by
      refine finsum_mem_eq_sum_of_subset _ ?_ ?_
      · intro z hz
        have hsup : analyticOrderNatAt G z ≠ 0 := hz.2
        by_contra h0
        have hz0 : z ≠ 0 := Finset.notMem_singleton.mp (by simpa using h0)
        have hGz : G z ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero k hz0)
        have hAz : AnalyticAt ℂ G z := by fun_prop
        have hord_zero : analyticOrderAt G z = 0 := hAz.analyticOrderAt_eq_zero.2 hGz
        exact hsup (by rw [analyticOrderNatAt, hord_zero]; rfl)
      · intro z hz
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        subst hz
        exact mem_ball_self hr_pos
    rw [hfin, Finset.sum_singleton, hG_poly]
    have hne : (-2 : ℂ[X]) * X ^ k ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero k X_ne_zero)
    rw [analyticOrderNatAt_eval_poly hne 0]
    have hX0 : (X : ℂ[X]) ^ k = (X - C (0 : ℂ)) ^ k := by simp
    have h2ne : (-2 : ℂ[X]) ≠ 0 := by norm_num
    rw [hX0, rootMultiplicity_mul_X_sub_C_pow h2ne]
    have h00 : (-2 : ℂ[X]).rootMultiplicity 0 = 0 := by
      rw [rootMultiplicity_eq_zero]
      simp [IsRoot]
    omega
  have hF_poly : F = fun w ↦ ((X - C (1 : ℂ)) * charPoly k).eval w := by
    ext w
    simp [F]
  have hF_ne : (X - C (1 : ℂ)) * charPoly k ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero 1) hcp_ne
  set S_in : Finset ℂ := (charPoly k).roots.toFinset.filter (fun w ↦ w ∈ ball (0 : ℂ) r)
  have h1_not_in : (1 : ℂ) ∉ S_in := by
    intro h
    have hm : (1 : ℂ) ∈ (charPoly k).roots :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1
    exact eval_charPoly_one_ne_zero hk ((mem_roots hcp_ne).mp hm).eq_zero
  have hF_sum : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt F z) =
      ∑ z ∈ insert (1 : ℂ) S_in, ((X - C (1 : ℂ)) * charPoly k).rootMultiplicity z := by
    have hfin : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt F z) =
        ∑ z ∈ insert (1 : ℂ) S_in, analyticOrderNatAt F z := by
      refine finsum_mem_eq_sum_of_subset _ ?_ ?_
      · intro z hz
        have hzb : z ∈ ball (0 : ℂ) r := hz.1
        have hsup : analyticOrderNatAt F z ≠ 0 := hz.2
        rw [hF_poly, analyticOrderNatAt_eval_poly hF_ne z] at hsup
        have hrootF : ((X - C (1 : ℂ)) * charPoly k).IsRoot z :=
          (rootMultiplicity_pos hF_ne).mp (Nat.pos_of_ne_zero hsup)
        rw [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hrootF
        rcases hrootF with hz1 | hzcp
        · rw [sub_eq_zero.mp hz1]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · have hmem : z ∈ S_in :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hcp_ne).mpr hzcp), hzb⟩
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)
      · intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
        · simpa [mem_ball_zero_iff] using hr1
        · exact (Finset.mem_filter.mp hz).2
    rw [hfin]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hF_poly, analyticOrderNatAt_eval_poly hF_ne z]
  have hcp_sum :
      (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (fun w ↦ (charPoly k).eval w) z) =
        ∑ z ∈ S_in, (charPoly k).rootMultiplicity z := by
    have hfin :
        (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (fun w ↦ (charPoly k).eval w) z) =
          ∑ z ∈ S_in, analyticOrderNatAt (fun w ↦ (charPoly k).eval w) z := by
      refine finsum_mem_eq_sum_of_subset _ ?_ ?_
      · intro z hz
        have hzb : z ∈ ball (0 : ℂ) r := hz.1
        have hsup : analyticOrderNatAt (fun w ↦ (charPoly k).eval w) z ≠ 0 := hz.2
        rw [analyticOrderNatAt_eval_poly hcp_ne z] at hsup
        have hzcp : (charPoly k).IsRoot z :=
          (rootMultiplicity_pos hcp_ne).mp (Nat.pos_of_ne_zero hsup)
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hcp_ne).mpr hzcp), hzb⟩)
      · intro z hz
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    rw [hfin]
    refine Finset.sum_congr rfl fun z _ ↦ analyticOrderNatAt_eval_poly hcp_ne z
  rw [Finset.sum_insert h1_not_in] at hF_sum
  have hrm1 : ((X - C (1 : ℂ)) * charPoly k).rootMultiplicity 1 = 1 := by
    rw [rootMultiplicity_mul hF_ne, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero (eval_charPoly_one_ne_zero hk)]
  have hrm_in : ∀ z ∈ S_in,
      ((X - C (1 : ℂ)) * charPoly k).rootMultiplicity z = (charPoly k).rootMultiplicity z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ h1_not_in (h ▸ hz)
    have hnot : ¬ (X - C (1 : ℂ)).IsRoot z := by
      simp [IsRoot.def, sub_eq_zero, hz1]
    rw [rootMultiplicity_mul hF_ne, rootMultiplicity_eq_zero hnot, zero_add]
  rw [hrm1, Finset.sum_congr rfl hrm_in, ← hcp_sum] at hF_sum
  omega

/-- Every complex root of `charPoly k` (`k ≥ 2`) distinct from `dominantRoot k` lies strictly
inside the open unit disk (`‖z‖ < 1`). -/
theorem norm_lt_one_of_isRoot_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hroot : (charPoly k).IsRoot z) (hne : z ≠ (dominantRoot k : ℂ)) : ‖z‖ < 1 := by
  classical
  have hcp_ne : charPoly k ≠ 0 := charPoly_ne_zero (by omega)
  by_contra hge
  push Not at hge
  have hne1 : ‖z‖ ≠ 1 := by
    intro heq
    exact eval_charPoly_ne_zero_of_norm_eq_one hk heq hroot.eq_zero
  have hgt1 : 1 < ‖z‖ := lt_of_le_of_ne hge hne1.symm
  let r : ℝ := (1 + min ‖z‖ (dominantRoot k)) / 2
  have hmin_gt : 1 < min ‖z‖ (dominantRoot k) := lt_min hgt1 (one_lt_dominantRoot hk)
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2 : r < dominantRoot k := by
    dsimp [r]
    linarith [min_le_right ‖z‖ (dominantRoot k)]
  have hrz : r < ‖z‖ := by
    dsimp [r]
    linarith [min_le_left ‖z‖ (dominantRoot k)]
  have hcount := card_roots_in_ball_eq_pred hk hr1 hr2
  set S_in : Finset ℂ := (charPoly k).roots.toFinset.filter (fun w ↦ w ∈ ball (0 : ℂ) r)
  have hroots_eq :
      (∑ᶠ w ∈ ball (0 : ℂ) r, analyticOrderNatAt (fun t ↦ (charPoly k).eval t) w) =
        ∑ w ∈ S_in, (charPoly k).rootMultiplicity w := by
    have hfin : (∑ᶠ w ∈ ball (0 : ℂ) r, analyticOrderNatAt (fun t ↦ (charPoly k).eval t) w) =
        ∑ w ∈ S_in, analyticOrderNatAt (fun t ↦ (charPoly k).eval t) w := by
      refine finsum_mem_eq_sum_of_subset _ ?_ ?_
      · intro w hw
        have hwb : w ∈ ball (0 : ℂ) r := hw.1
        have hsup : analyticOrderNatAt (fun t ↦ (charPoly k).eval t) w ≠ 0 := hw.2
        rw [analyticOrderNatAt_eval_poly hcp_ne w] at hsup
        have hw_root : w ∈ (charPoly k).roots :=
          (mem_roots hcp_ne).mpr ((rootMultiplicity_pos hcp_ne).mp (Nat.pos_of_ne_zero hsup))
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hw_root, hwb⟩)
      · intro w hw
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    rw [hfin]
    exact Finset.sum_congr rfl fun w _ ↦ analyticOrderNatAt_eval_poly hcp_ne w
  rw [hroots_eq] at hcount
  have hsum_in : ∑ w ∈ S_in, (charPoly k).rootMultiplicity w = S_in.card := by
    have hterm : ∀ w ∈ S_in, (charPoly k).rootMultiplicity w = 1 := by
      intro w hw
      have hmem : w ∈ (charPoly k).roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1
      have hle1 : (charPoly k).rootMultiplicity w ≤ 1 := by
        rw [← count_roots]
        exact Multiset.nodup_iff_count_le_one.mp (nodup_roots_charPoly hk) w
      have hpos : 0 < (charPoly k).rootMultiplicity w :=
        (rootMultiplicity_pos hcp_ne).mpr (isRoot_of_mem_roots hmem)
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_in] at hcount
  have hz_mem : z ∈ (charPoly k).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hcp_ne).mpr hroot)
  have hphi_mem : (dominantRoot k : ℂ) ∈ (charPoly k).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hcp_ne).mpr (isRoot_charPoly_dominantRoot hk))
  have hz_not_in : z ∉ S_in := by
    intro h
    have hball : z ∈ ball (0 : ℂ) r := (Finset.mem_filter.mp h).2
    rw [mem_ball_zero_iff] at hball
    linarith
  have hphi_not_in : (dominantRoot k : ℂ) ∉ S_in := by
    intro h
    have hball : (dominantRoot k : ℂ) ∈ ball (0 : ℂ) r := (Finset.mem_filter.mp h).2
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans (one_lt_dominantRoot hk))] at hball
    linarith
  have hsub : insert z (insert (dominantRoot k : ℂ) S_in) ⊆ (charPoly k).roots.toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hz_mem
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hphi_mem
      · exact (Finset.mem_filter.mp hw).1
  have hcard_ge : k + 1 ≤ (charPoly k).roots.toFinset.card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne, hz_not_in⟩), Finset.card_insert_of_notMem hphi_not_in, hcount] at hle
    omega
  have hcard_tot : (charPoly k).roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots_charPoly hk), card_roots_charPoly (by omega)]
  omega

/-- Every complex root `z` of `charPoly k` satisfies `‖z‖ ≤ dominantRoot k`, with strict inequality
when `z ≠ dominantRoot k`. -/
theorem norm_lt_dominantRoot_of_isRoot {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hroot : (charPoly k).IsRoot z) {R : ℝ} (hR : dominantRoot k < R) : ‖z‖ < R := by
  by_cases hne : z = (dominantRoot k : ℂ)
  · rw [hne, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans (one_lt_dominantRoot hk))]
    exact hR
  · exact (norm_lt_one_of_isRoot_ne hk hroot hne).trans ((one_lt_dominantRoot hk).trans hR)

/-- Factorization of `charPoly k` over its distinct roots in `ℂ`:
`charPoly k = ((charPoly k).roots.map fun α ↦ X - C α).prod`. -/
theorem charPoly_eq_prod_roots {k : ℕ} (hk : 1 ≤ k) :
    charPoly k = ((charPoly k).roots.map fun α ↦ X - C α).prod := by
  have hcard : (charPoly k).roots.card = (charPoly k).natDegree := by
    rw [card_roots_charPoly hk, natDegree_charPoly hk]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_charPoly hk) hcard).symm

/-- Canonical `Fin k`-indexed enumeration of the distinct complex roots of `charPoly k`
for `k ≥ 2`. -/
noncomputable def rootEnum {k : ℕ} (hk : 2 ≤ k) : Fin k ≃ {α : ℂ // α ∈ (charPoly k).roots} := by
  classical
  let s : Finset ℂ := (charPoly k).roots.toFinset
  have hs_card : s.card = k := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots_charPoly hk), card_roots_charPoly (by omega)]
  have heq : (Fin k ≃ s) := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  exact heq.trans
    { toFun := fun ⟨α, hα⟩ ↦ ⟨α, Multiset.mem_toFinset.mp hα⟩
      invFun := fun ⟨α, hα⟩ ↦ ⟨α, Multiset.mem_toFinset.mpr hα⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Product factorization of `charPoly k` over any injective enumeration `α : Fin k → ℂ` of its
roots: `(charPoly k).eval z = ∏ j : Fin k, (z - α j)`. -/
theorem eval_charPoly_eq_prod_of_enum {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ℂ)
    (hinj : Function.Injective α) (hroot : ∀ j : Fin k, (charPoly k).IsRoot (α j)) (z : ℂ) :
    (charPoly k).eval z = ∏ j : Fin k, (z - α j) := by
  classical
  have hmem : ∀ j : Fin k, α j ∈ (charPoly k).roots.toFinset := fun j ↦
    Multiset.mem_toFinset.mpr ((mem_roots (charPoly_ne_zero (by omega))).mpr (hroot j))
  have himg_eq : Finset.univ.image α = (charPoly k).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hmem j
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Multiset.toFinset_card_of_nodup (nodup_roots_charPoly hk), card_roots_charPoly (by omega)]
  have hprod : charPoly k = ∏ j : Fin k, (X - C (α j)) := by
    have hms : (charPoly k).roots = (charPoly k).roots.toFinset.val :=
      ((Multiset.toFinset_val (charPoly k).roots).trans
        (Multiset.dedup_eq_self.mpr (nodup_roots_charPoly hk))).symm
    have heq_mult :
        ((charPoly k).roots.map fun a ↦ X - C a).prod =
          ((Finset.univ.image α).val.map fun a ↦ X - C a).prod := by
      rw [hms, himg_eq]
    rw [charPoly_eq_prod_roots (by omega), heq_mult]
    change _ = (∏ j ∈ (Finset.univ : Finset (Fin k)), (X - C (α j)))
    rw [← Finset.prod_eq_multiset_prod (Finset.univ.image α) (fun a ↦ X - C a),
      Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
  rw [hprod]
  simp [eval_prod]

/-- Derivative evaluation of `charPoly k` at a root `α j` under any injective enumeration
`α : Fin k → ℂ`: `(charPoly k).derivative.eval (α j) = ∏ i ∈ Finset.univ.erase j, (α j - α i)`. -/
theorem eval_derivative_charPoly_eq_prod_of_enum {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ℂ)
    (hinj : Function.Injective α) (hroot : ∀ i : Fin k, (charPoly k).IsRoot (α i)) (j : Fin k) :
    (charPoly k).derivative.eval (α j) = ∏ i ∈ Finset.univ.erase j, (α j - α i) := by
  classical
  have hmem : ∀ i : Fin k, α i ∈ (charPoly k).roots.toFinset := fun i ↦
    Multiset.mem_toFinset.mpr ((mem_roots (charPoly_ne_zero (by omega))).mpr (hroot i))
  have himg_eq : Finset.univ.image α = (charPoly k).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hmem i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Multiset.toFinset_card_of_nodup (nodup_roots_charPoly hk), card_roots_charPoly (by omega)]
  have hprod : charPoly k = ∏ i : Fin k, (X - C (α i)) := by
    have hms : (charPoly k).roots = (charPoly k).roots.toFinset.val :=
      ((Multiset.toFinset_val (charPoly k).roots).trans
        (Multiset.dedup_eq_self.mpr (nodup_roots_charPoly hk))).symm
    have heq_mult :
        ((charPoly k).roots.map fun a ↦ X - C a).prod =
          ((Finset.univ.image α).val.map fun a ↦ X - C a).prod := by
      rw [hms, himg_eq]
    rw [charPoly_eq_prod_roots (by omega), heq_mult]
    change _ = (∏ i ∈ (Finset.univ : Finset (Fin k)), (X - C (α i)))
    rw [← Finset.prod_eq_multiset_prod (Finset.univ.image α) (fun a ↦ X - C a),
      Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
  rw [hprod, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single j]
  · simp [eval_prod]
  · intro b _ hbj
    rw [eval_mul, eval_prod]
    have hzero : ∏ x ∈ Finset.univ.erase b, (α j - α x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbj.symm, Finset.mem_univ j⟩) (sub_self _)
    simp [hzero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end Papers.arxiv_2609_25106
