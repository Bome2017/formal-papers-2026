module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenming Tang and Hao Zhong,
   "Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products",
   arXiv:2607.11113 (dated 2026-07-13), https://arxiv.org/abs/2607.11113.
   Original paper copyright (c) 2026 Zhenming Tang and Hao Zhong, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_11113.Defs

import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Lehmer-Type Product Expansions via Bell Polynomials

This module establishes the generating-function identities, truncated logarithmic-exponential
expansions, Möbius inversions, and recursive evaluations for generalized Lehmer-type products from
Section 3 and Theorem 1.4 of Zhenming Tang and Hao Zhong, *Higher-Order Congruence for Reciprocal
Power Sums and Generalized Lehmer-Type Products* (`arXiv:2607.11113`, dated `2026-07-13`).

## Main declarations

- `Papers.arxiv_2607_11113.expGenSeries`, `subst_exp_expGenSeries`: formal exponential
  generating function identity $\exp(\sum_{j\ge 1} a_j x^j/j!) = \sum_{m\ge 0} \bar{B}_m(a)
  x^m/m!$, together with the differential recurrence `completeExpBellPoly_succ`.
- `Papers.arxiv_2607_11113.lehmerBellSeq`, `lehmerProdPoly`,
  `coeff_lehmerProdPoly_eq_bell`, `coeff_lehmerProdPoly_eq_lehmerRecurrenceCoeff`: exact polynomial
  identification of $\prod_{(r, n)=1} (1 - \frac{k}{r} X)$ with the Bell-polynomial and
  recursive expansions.
- `Papers.arxiv_2607_11113.exp_neg_sum_recipPowerSum_modEq_bell`,
  `lehmerTruncProd_modEq_bell`, `lehmerTruncProd_modEq_recurrence`: truncated exponential and
  product congruences modulo $n^{K+1}$. Because the direct
  polynomial power-series identity shows that $\bar{B}_m(a) / m!$ is unconditionally $n$-integral,
  `lehmerTruncProd_modEq_bell` and the downstream product congruences generalize the stated
  coprimality assumption $(n, K!) = 1$ (which remains genuinely required in
  `exp_neg_sum_recipPowerSum_modEq_bell`).
- `Papers.arxiv_2607_11113.genLehmerBinom_eq_prod_divisors_lehmerTruncProd`,
  `lehmerTruncProd_eq_prod_moebius_genLehmerBinom`: divisor-product factorization
  and multiplicative Möbius inversion (`\label{eq:51}`, requiring `(k, e) ≠ (1, 1)`).
- `Papers.arxiv_2607_11113.genLehmerBinom_moebius_prod_modEq_bell`,
  `genLehmerBinom_moebius_prod_modEq_two`, `genLehmerBinom_moebius_prod_modEq_three`,
  `genLehmerBinom_moebius_prod_modEq_recurrence`: Theorem 1.4, the low-order
  cases $K = 2$ and $K = 3$, and the recursive congruence.

## Source correspondence

- Section 1: `genLehmerBinom_moebius_prod_modEq_bell`.
- Section 3 (`\label{eq:47}`–`\label{eq:54}`): `subst_exp_expGenSeries`,
  `exp_neg_sum_recipPowerSum_modEq_bell`, `lehmerTruncProd_modEq_bell`,
  `genLehmerBinom_eq_prod_divisors_lehmerTruncProd`,
  `lehmerTruncProd_eq_prod_moebius_genLehmerBinom`, `genLehmerBinom_moebius_prod_modEq_two`,
  `genLehmerBinom_moebius_prod_modEq_three`, `genLehmerBinom_moebius_prod_modEq_recurrence`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) for the missing `(k, e) ≠ (1, 1)` guard in
Eq. (51), Theorem 1.4 (`eq:6`), the $K = 2$ case, Eq. (52), and Eq. (54).
-/

@[expose] public section

namespace Papers.arxiv_2607_11113

open Finset PowerSeries

/-! ### 1. Exponential Generating Function and Recurrence for Complete Bell Polynomials -/

/-- Formal exponential generating series $\sum_{j=1}^{\infty} a_j \frac{X^j}{j!}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def expGenSeries (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun j ↦ if j = 0 then 0 else a j / (j.factorial : ℚ)

/-- Definitional unfolding of `expGenSeries`. -/
theorem expGenSeries_def (a : ℕ → ℚ) :
    expGenSeries a = PowerSeries.mk fun j ↦ if j = 0 then 0 else a j / (j.factorial : ℚ) :=
  rfl

/-- Coefficient extraction for `expGenSeries`. -/
@[simp, grind =]
theorem coeff_expGenSeries (a : ℕ → ℚ) (j : ℕ) :
    PowerSeries.coeff j (expGenSeries a) = if j = 0 then 0 else a j / (j.factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- The constant coefficient of `expGenSeries a` is $0$. -/
@[simp, grind =]
theorem constantCoeff_expGenSeries (a : ℕ → ℚ) :
    PowerSeries.constantCoeff (expGenSeries a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expGenSeries, ite_eq_left rfl]

/-- Substitution admissibility for `expGenSeries a`. -/
theorem hasSubst_expGenSeries (a : ℕ → ℚ) : PowerSeries.HasSubst (expGenSeries a) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_expGenSeries a)

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) {d m : ℕ} (hm : m < d) :
    PowerSeries.coeff m (f ^ d) = 0 := by
  have hf1 : (1 : ℕ∞) ≤ f.order := by
    refine PowerSeries.nat_le_order f 1 fun i hi ↦ ?_
    rw [Nat.lt_one_iff.mp hi, PowerSeries.coeff_zero_eq_constantCoeff, hf]
  have hord : (d : ℕ∞) ≤ (f ^ d).order := by
    calc (d : ℕ∞) = d • (1 : ℕ∞) := by simp
      _ ≤ d • f.order := nsmul_le_nsmul_right hf1 d
      _ ≤ (f ^ d).order := PowerSeries.le_order_pow f d
  exact PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (Nat.cast_lt.mpr hm) hord)

/-- Formal generating-function identity:
$\exp\!\left(\sum_{j=1}^{\infty} a_j \frac{X^j}{j!}\right)
= \sum_{m=0}^{\infty} \frac{\bar{B}_m(a_1, \dots, a_m)}{m!} X^m$. -/
theorem subst_exp_expGenSeries (a : ℕ → ℚ) :
    (PowerSeries.exp ℚ).subst (expGenSeries a) =
      PowerSeries.mk fun m ↦ completeExpBellPoly m a / (m.factorial : ℚ) := by
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst' (hasSubst_expGenSeries a)]
  have hsupp : Function.support
      (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.exp ℚ) •
        PowerSeries.coeff m (expGenSeries a ^ d)) ⊆ ↑(Finset.range (m + 1)) := by
    intro d hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hd
    dsimp only
    rw [coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_expGenSeries a)
      (show m < d by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, completeExpBellPoly_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_expGenSeries a),
    PaperLib.Combinatorics.expBellPoly_def]
  have hord : ordBellPoly m d (fun j ↦ PowerSeries.coeff j (expGenSeries a)) =
      ordBellPoly m d (fun j ↦ a j / (j.factorial : ℚ)) := by
    refine ordBellPoly_congr fun j hj1 _ ↦ ?_
    rw [coeff_expGenSeries, ite_eq_right (by omega)]
  rw [hord]
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hd0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp [hm0, hd0]

/-- Coefficient extraction from `subst_exp_expGenSeries`. -/
theorem coeff_subst_exp_expGenSeries (a : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.exp ℚ).subst (expGenSeries a)) =
      completeExpBellPoly m a / (m.factorial : ℚ) := by
  rw [subst_exp_expGenSeries, PowerSeries.coeff_mk]

/-- Step recurrence for complete exponential Bell polynomials:
$\bar{B}_{m+1}(a) = \sum_{j=0}^{m} \binom{m}{j} a_{j+1} \bar{B}_{m-j}(a)$. -/
theorem completeExpBellPoly_succ (m : ℕ) (a : ℕ → ℚ) :
    completeExpBellPoly (m + 1) a =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℚ) * a (j + 1) * completeExpBellPoly (m - j) a := by
  have hderiv : d⁄dX ((PowerSeries.exp ℚ).subst (expGenSeries a)) =
      d⁄dX (expGenSeries a) * (PowerSeries.exp ℚ).subst (expGenSeries a) := by
    rw [PowerSeries.derivative_subst (hasSubst_expGenSeries a), PowerSeries.derivative_exp,
      mul_comm]
  have hcoeff := congrArg (PowerSeries.coeff m) hderiv
  rw [PowerSeries.coeff_derivative, coeff_subst_exp_expGenSeries,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [← Nat.cast_add_one] at hcoeff
  have hderiv_gen : ∀ j : ℕ, PowerSeries.coeff j (d⁄dX (expGenSeries a)) =
      a (j + 1) / (j.factorial : ℚ) := by
    intro j
    rw [PowerSeries.coeff_derivative, coeff_expGenSeries, ite_eq_right (Nat.succ_ne_zero j),
      Nat.factorial_succ]
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    push_cast
    field_simp [hj0, hj1]
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac_lhs : completeExpBellPoly (m + 1) a =
      (m.factorial : ℚ) *
        (completeExpBellPoly (m + 1) a / ((m + 1).factorial : ℚ) * ((m + 1 : ℕ) : ℚ)) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hm0, hm1]
  rw [hfac_lhs, hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hderiv_gen j, coeff_subst_exp_expGenSeries, Nat.cast_choose ℚ hjm]
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmj0 : ((m - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
  field_simp [hj0, hmj0]

/-- If $a_1, \dots, a_m$ are $M$-integral, then $\bar{B}_m(a_1, \dots, a_m)$ is $M$-integral. -/
theorem isModIntegral_completeExpBellPoly {M : ℕ} (m : ℕ) {a : ℕ → ℚ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → Rat.IsModIntegral M (a j)) :
    Rat.IsModIntegral M (completeExpBellPoly m a) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [completeExpBellPoly_zero]
      exact Rat.isModIntegral_one M
    | succ m =>
      rw [completeExpBellPoly_succ]
      refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine ((Rat.isModIntegral_natCast M (m.choose j)).mul
        (ha (j + 1) (Nat.succ_pos j) (by omega))).mul ?_
      exact ih (m - j) (by omega) fun r hr1 hr2 ↦ ha r hr1 (by omega)

/-! ### 2. Exact Log-Derivative Identification for Lehmer Product Polynomials -/

/-- Bell-polynomial input sequence $a_j = -k^j (j - 1)! S_j(n)$ for the higher-order Lehmer
product expansion. -/
def lehmerBellSeq (k e n j : ℕ) : ℚ :=
  -(k : ℚ) ^ j * ((j - 1).factorial : ℚ) * recipPowerSum e j n

/-- Definitional unfolding of `lehmerBellSeq`. -/
theorem lehmerBellSeq_def (k e n j : ℕ) :
    lehmerBellSeq k e n j = -(k : ℚ) ^ j * ((j - 1).factorial : ℚ) * recipPowerSum e j n :=
  rfl

/-- Normalized product polynomial
$P_{k, e, n}(X) = \prod_{\substack{1 \le r \le \lfloor n / e \rfloor \\ (r, n) = 1}}
\left(1 - \frac{k}{r} X\right) \in \mathbb{Q}[X]$. -/
noncomputable def lehmerProdPoly (k e n : ℕ) : Polynomial ℚ :=
  ∏ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n),
    (Polynomial.C 1 - Polynomial.C ((k : ℚ) / (r : ℚ)) * Polynomial.X)

/-- Definitional unfolding of `lehmerProdPoly`. -/
theorem lehmerProdPoly_def (k e n : ℕ) :
    lehmerProdPoly k e n =
      ∏ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n),
        (Polynomial.C 1 - Polynomial.C ((k : ℚ) / (r : ℚ)) * Polynomial.X) :=
  rfl

/-- Evaluating `lehmerProdPoly k e n` at $n$ recovers $(-1)^{\varphi_e(n)} T_n$. -/
theorem eval_lehmerProdPoly_eq (k e n : ℕ) :
    (lehmerProdPoly k e n).eval (n : ℚ) =
      (-1 : ℚ) ^ truncCoprimeCount e n * lehmerTruncProd k e n := by
  rw [lehmerProdPoly_def, lehmerTruncProd_eq_neg_one_pow_mul, ← mul_assoc, ← pow_add,
    show truncCoprimeCount e n + truncCoprimeCount e n = 2 * truncCoprimeCount e n by omega,
    pow_mul, neg_one_sq, one_pow, one_mul, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    map_one, Polynomial.eval_one]
  ring

/-- Every coefficient of `lehmerProdPoly k e n` is $n$-integral. -/
theorem isModIntegral_coeff_lehmerProdPoly (k e n m : ℕ) :
    Rat.IsModIntegral n ((lehmerProdPoly k e n).coeff m) := by
  have hpoly : ∀ s : Finset ℕ,
      (∀ r ∈ s, r ≠ 0 ∧ r.Coprime n) →
      ∀ m : ℕ, Rat.IsModIntegral n
        ((∏ r ∈ s,
          (Polynomial.C 1 - Polynomial.C ((k : ℚ) / (r : ℚ)) * Polynomial.X)).coeff m) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs
      · exact Rat.isModIntegral_one n
      · exact Rat.isModIntegral_zero n
    | @insert a t ha ih =>
      intro m
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine Rat.isModIntegral_sum _ _ fun x _ ↦ ?_
      refine Rat.IsModIntegral.mul ?_ (ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)) x.2)
      have ha_info := hs a (Finset.mem_insert_self a t)
      rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      refine Rat.IsModIntegral.sub ?_ ?_
      · split_ifs
        · exact Rat.isModIntegral_one n
        · exact Rat.isModIntegral_zero n
      · split_ifs
        · simpa using (Rat.isModIntegral_natCast n k).div_natCast ha_info.1 ha_info.2
        · rw [mul_zero]; exact Rat.isModIntegral_zero n
  rw [lehmerProdPoly_def]
  refine hpoly _ (fun r hr ↦ ?_) m
  rw [Finset.mem_filter, Finset.mem_Icc] at hr
  exact ⟨Nat.pos_iff_ne_zero.mp hr.1.1, hr.2⟩

private lemma derivative_prod_eq_prod_mul_sum {ι : Type*} (s : Finset ι)
    (f g : ι → PowerSeries ℚ) (hfg : ∀ r ∈ s, f r * g r = 1) :
    d⁄dX (∏ r ∈ s, f r) = (∏ r ∈ s, f r) * ∑ r ∈ s, d⁄dX (f r) * g r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      ih (fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr)), smul_eq_mul, smul_eq_mul]
    have hfa : f a * g a = 1 := hfg a (Finset.mem_insert_self a t)
    calc f a * ((∏ r ∈ t, f r) * ∑ r ∈ t, d⁄dX (f r) * g r) + (∏ r ∈ t, f r) * d⁄dX (f a)
        = f a * ((∏ r ∈ t, f r) * ∑ r ∈ t, d⁄dX (f r) * g r) +
            (f a * g a) * ((∏ r ∈ t, f r) * d⁄dX (f a)) := by rw [hfa, one_mul]
      _ = f a * (∏ r ∈ t, f r) * (d⁄dX (f a) * g a + ∑ r ∈ t, d⁄dX (f r) * g r) := by ring

private lemma subst_exp_mul_subst_exp_neg (L : PowerSeries ℚ) (hL : PowerSeries.HasSubst L) :
    (PowerSeries.exp ℚ).subst L * (PowerSeries.exp ℚ).subst (-L) = 1 := by
  have hneg : PowerSeries.HasSubst (-L) := by
    rw [PowerSeries.HasSubst, map_neg]
    exact hL.neg
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, PowerSeries.derivative_subst hL, PowerSeries.derivative_subst hneg,
      PowerSeries.derivative_exp, PowerSeries.derivative_one, map_neg, smul_eq_mul, smul_eq_mul]
    ring
  · have hcL : MvPowerSeries.constantCoeff L = 0 := hL.eq_zero
    have hcneg : MvPowerSeries.constantCoeff (-L) = 0 := by
      rw [map_neg, hcL, neg_zero]
    rw [map_mul, map_one, PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hcL,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hcneg,
      PowerSeries.constantCoeff_exp, map_one, mul_one]

private lemma coe_polynomial_prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℚ) :
    (((∏ r ∈ s, p r : Polynomial ℚ) : PowerSeries ℚ)) =
      ∏ r ∈ s, ((p r : Polynomial ℚ) : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

/-- Exact power-series identification of `lehmerProdPoly k e n` with the Bell-polynomial
generating series `subst (exp ℚ) (expGenSeries (lehmerBellSeq k e n))`. -/
theorem coe_lehmerProdPoly_eq_subst_exp (k e n : ℕ) :
    ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) =
      (PowerSeries.exp ℚ).subst (expGenSeries (lehmerBellSeq k e n)) := by
  set S := (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n)
  set L := expGenSeries (lehmerBellSeq k e n)
  have hL : PowerSeries.HasSubst L := hasSubst_expGenSeries (lehmerBellSeq k e n)
  have hnegL : PowerSeries.HasSubst (-L) := by
    rw [PowerSeries.HasSubst, map_neg]
    exact hL.neg
  let f : ℕ → PowerSeries ℚ := fun r ↦ 1 - PowerSeries.C ((k : ℚ) / (r : ℚ)) * PowerSeries.X
  let g : ℕ → PowerSeries ℚ := fun r ↦ PowerSeries.mk fun j ↦ ((k : ℚ) / (r : ℚ)) ^ j
  have hfg : ∀ r ∈ S, f r * g r = 1 := by
    intro r _
    ext m
    cases m with
    | zero =>
      simp [f, g, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), pow_succ', sub_self]
  have hP_coe : ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) = ∏ r ∈ S, f r := by
    rw [lehmerProdPoly_def, coe_polynomial_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [f]
  have hL_deriv : d⁄dX L = ∑ r ∈ S, d⁄dX (f r) * g r := by
    ext j
    have hLHS : PowerSeries.coeff j (d⁄dX L) = -(k : ℚ) ^ (j + 1) * recipPowerSum e (j + 1) n := by
      rw [PowerSeries.coeff_derivative, coeff_expGenSeries, ite_eq_right (Nat.succ_ne_zero j),
        lehmerBellSeq_def, Nat.add_sub_cancel, Nat.factorial_succ]
      have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      push_cast
      field_simp [hj0, hj1]
    have hRHS_term : ∀ r ∈ S, PowerSeries.coeff j (d⁄dX (f r) * g r) =
        -((k : ℚ) ^ (j + 1) * (((r : ℚ) ^ ((j + 1 : ℕ) : ℤ))⁻¹)) := by
      intro r _
      have hdf : d⁄dX (f r) = -PowerSeries.C ((k : ℚ) / (r : ℚ)) := by
        simp [f, PowerSeries.derivative_X, Derivation.leibniz]
      rw [hdf, neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        zpow_natCast, div_pow]
      ring
    rw [hLHS, map_sum, Finset.sum_congr rfl hRHS_term, recipPowerSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    ring
  have hderiv_P : d⁄dX ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) =
      ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) * d⁄dX L := by
    rw [hP_coe, derivative_prod_eq_prod_mul_sum S f g hfg, hL_deriv]
  have hQ_one : ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) *
      (PowerSeries.exp ℚ).subst (-L) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, hderiv_P, PowerSeries.derivative_subst hnegL,
        PowerSeries.derivative_exp, PowerSeries.derivative_one, map_neg, smul_eq_mul, smul_eq_mul]
      ring
    · have hcP : PowerSeries.constantCoeff ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) =
          1 := by
        rw [hP_coe, map_prod]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        simp [f]
      have hcneg : MvPowerSeries.constantCoeff (-L) = 0 := by
        rw [map_neg, ← PowerSeries.constantCoeff_eq, constantCoeff_expGenSeries, neg_zero]
      rw [map_mul, map_one, hcP, one_mul, PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero hcneg, PowerSeries.constantCoeff_exp,
        map_one]
  calc ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ)
      = ((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) *
          ((PowerSeries.exp ℚ).subst (-L) * (PowerSeries.exp ℚ).subst L) := by
          rw [mul_comm ((PowerSeries.exp ℚ).subst (-L)), subst_exp_mul_subst_exp_neg L hL, mul_one]
    _ = (((lehmerProdPoly k e n : Polynomial ℚ) : PowerSeries ℚ) *
          (PowerSeries.exp ℚ).subst (-L)) * (PowerSeries.exp ℚ).subst L := by ring
    _ = (PowerSeries.exp ℚ).subst L := by rw [hQ_one, one_mul]

/-- Exact Bell-polynomial coefficient formula for `lehmerProdPoly k e n`. -/
theorem coeff_lehmerProdPoly_eq_bell (k e n m : ℕ) :
    (lehmerProdPoly k e n).coeff m =
      completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ) := by
  rw [← Polynomial.coeff_coe, coe_lehmerProdPoly_eq_subst_exp, coeff_subst_exp_expGenSeries]

/-- Exact recursive coefficient formula for `lehmerProdPoly k e n`:
`(lehmerProdPoly k e n).coeff m = lehmerRecurrenceCoeff k e n m`. -/
theorem coeff_lehmerProdPoly_eq_lehmerRecurrenceCoeff (k e n m : ℕ) :
    (lehmerProdPoly k e n).coeff m = lehmerRecurrenceCoeff k e n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [coeff_lehmerProdPoly_eq_bell, completeExpBellPoly_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, lehmerRecurrenceCoeff_zero]
    | succ m =>
      rw [coeff_lehmerProdPoly_eq_bell, completeExpBellPoly_succ, lehmerRecurrenceCoeff_succ]
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [Finset.sum_div]
      have hshift :
          ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℚ) * lehmerBellSeq k e n (j + 1) *
                completeExpBellPoly (m - j) (lehmerBellSeq k e n) / ((m + 1).factorial : ℚ) =
            -(1 / ((m + 1 : ℕ) : ℚ)) *
              ∑ i ∈ Finset.Icc 1 (m + 1),
                (k : ℚ) ^ i * recipPowerSum e i n *
                  (completeExpBellPoly (m + 1 - i) (lehmerBellSeq k e n) /
                    ((m + 1 - i).factorial : ℚ)) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_)
        · intro j hj
          rw [Finset.mem_range] at hj
          exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩
        · intro a _ b _ hab
          exact Nat.succ.inj hab
        · intro i hi
          rw [Finset.mem_Icc] at hi
          exact ⟨i - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hi.1⟩
        · intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Nat.succ_sub_succ_eq_sub, Nat.cast_choose ℚ hjm, lehmerBellSeq_def,
            Nat.add_sub_cancel, Nat.factorial_succ m]
          have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hmj0 : ((m - j).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
          push_cast
          field_simp [hm0, hm1, hj0, hmj0]
      rw [hshift]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [← coeff_lehmerProdPoly_eq_bell, ih (m + 1 - i) (by omega)]

/-- The Bell-polynomial coefficient `completeExpBellPoly m (lehmerBellSeq k e n) / m!` is always
$n$-integral. -/
theorem isModIntegral_completeExpBellPoly_div_factorial (k e n m : ℕ) :
    Rat.IsModIntegral n (completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ)) := by
  rw [← coeff_lehmerProdPoly_eq_bell]
  exact isModIntegral_coeff_lehmerProdPoly k e n m

/-- Every recursive coefficient `lehmerRecurrenceCoeff k e n m` is $n$-integral. -/
theorem isModIntegral_lehmerRecurrenceCoeff (k e n m : ℕ) :
    Rat.IsModIntegral n (lehmerRecurrenceCoeff k e n m) := by
  rw [← coeff_lehmerProdPoly_eq_lehmerRecurrenceCoeff]
  exact isModIntegral_coeff_lehmerProdPoly k e n m

/-! ### 3. Truncated Logarithmic-Exponential Expansions (`eq:48`, `eq:49`, `eq:54`) -/

private lemma qModEq_poly_eval_trunc_tail {n K N : ℕ} (P : Polynomial ℚ)
    (hcoeff : ∀ m : ℕ, Rat.IsModIntegral n (P.coeff m)) :
    Rat.QModEq (n ^ (K + 1))
      (∑ m ∈ Finset.Ico (K + 1) (N + 1), P.coeff m * (n : ℚ) ^ m) 0 := by
  rw [← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have hmK : K + 1 ≤ m := hm.1
  have hpow_eq : P.coeff m * (n : ℚ) ^ m =
      ((n ^ (K + 1) : ℕ) : ℚ) * (P.coeff m * (n : ℚ) ^ (m - (K + 1))) := by
    rw [Nat.cast_pow, ← mul_assoc, mul_comm ((n : ℚ) ^ (K + 1)) (P.coeff m), mul_assoc,
      ← pow_add, Nat.add_sub_of_le hmK]
  have hcoeff_int : Rat.IsModIntegral (n ^ (K + 1)) (P.coeff m * (n : ℚ) ^ (m - (K + 1))) :=
    Rat.IsModIntegral.mul (Nat.Coprime.pow_right (K + 1) (hcoeff m))
      (Rat.IsModIntegral.pow (Rat.isModIntegral_natCast _ n) _)
  have h0 : Rat.QModEq (n ^ (K + 1)) ((n ^ (K + 1) : ℕ) : ℚ) 0 := by
    simp [Rat.qModEq_iff]
  rw [hpow_eq]
  exact (h0.mul_right hcoeff_int).congr rfl (by ring)

/-- Higher-order Bell-polynomial expansion for the truncated product `lehmerTruncProd` modulo
$n^{K+1}$ (generalizing the $(n, K!) = 1$ hypothesis). -/
theorem lehmerTruncProd_modEq_bell (k e n K : ℕ) :
    Rat.QModEq (n ^ (K + 1)) (lehmerTruncProd k e n)
      ((-1 : ℚ) ^ truncCoprimeCount e n *
        ∑ m ∈ Finset.range (K + 1),
          completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ) * (n : ℚ) ^ m) := by
  set P := lehmerProdPoly k e n
  set N := max K P.natDegree
  have hP_eval : P.eval (n : ℚ) =
      ∑ m ∈ Finset.range (N + 1), P.coeff m * (n : ℚ) ^ m :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right K P.natDegree)) (n : ℚ)
  have hsplit : ∑ m ∈ Finset.range (N + 1), P.coeff m * (n : ℚ) ^ m =
      (∑ m ∈ Finset.range (K + 1), P.coeff m * (n : ℚ) ^ m) +
        ∑ m ∈ Finset.Ico (K + 1) (N + 1), P.coeff m * (n : ℚ) ^ m := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (K + 1))
      (Nat.succ_le_succ (le_max_left K P.natDegree))).symm
  have htail := qModEq_poly_eval_trunc_tail (K := K) (N := N) P
    (isModIntegral_coeff_lehmerProdPoly k e n)
  have hP_mod : Rat.QModEq (n ^ (K + 1)) (P.eval (n : ℚ))
      (∑ m ∈ Finset.range (K + 1),
        completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ) * (n : ℚ) ^ m) := by
    rw [hP_eval, hsplit]
    refine ((Rat.QModEq.refl _ _).add htail).congr rfl ?_
    rw [add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_lehmerProdPoly_eq_bell]
  have hsign : Rat.IsModIntegral (n ^ (K + 1)) ((-1 : ℚ) ^ truncCoprimeCount e n) :=
    (Rat.isModIntegral_intCast _ (-1)).pow _
  have hmul := hP_mod.mul_left hsign
  have hlhs : (-1 : ℚ) ^ truncCoprimeCount e n * P.eval (n : ℚ) = lehmerTruncProd k e n := by
    rw [eval_lehmerProdPoly_eq, ← mul_assoc, ← pow_add,
      show truncCoprimeCount e n + truncCoprimeCount e n = 2 * truncCoprimeCount e n by omega,
      pow_mul, neg_one_sq, one_pow, one_mul]
  exact hmul.congr hlhs rfl

/-- Truncated logarithmic-exponential identity modulo $n^{K+1}$ for $(n, K!) = 1$:
$$\sum_{j=0}^{K} \frac{1}{j!} \left(-\sum_{m=1}^{K} \frac{(kn)^m}{m} S_m(n)\right)^j
\equiv \sum_{m=0}^{K} \frac{\bar{B}_m(-k S_1(n), \dots, -(m-1)! k^m S_m(n))}{m!} n^m
\pmod{n^{K+1}}.$$ -/
theorem exp_neg_sum_recipPowerSum_modEq_bell {k e n K : ℕ} (hnK : n.Coprime K.factorial) :
    Rat.QModEq (n ^ (K + 1))
      (∑ j ∈ Finset.range (K + 1),
        (1 / (j.factorial : ℚ)) *
          (-(∑ m ∈ Finset.Icc 1 K,
              ((k * n : ℕ) : ℚ) ^ m / (m : ℚ) * recipPowerSum e m n)) ^ j)
      (∑ m ∈ Finset.range (K + 1),
        completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ) * (n : ℚ) ^ m) := by
  let L_K : Polynomial ℚ := ∑ m ∈ Finset.Icc 1 K,
    Polynomial.C (lehmerBellSeq k e n m / (m.factorial : ℚ)) * Polynomial.X ^ m
  have hLK_eval : L_K.eval (n : ℚ) =
      -(∑ m ∈ Finset.Icc 1 K, ((k * n : ℕ) : ℚ) ^ m / (m : ℚ) * recipPowerSum e m n) := by
    simp only [L_K, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [lehmerBellSeq_def, show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    have hm1 : ((m - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (m - 1) + 1 = m by omega]
    push_cast
    rw [mul_pow]
    field_simp [hm1, hm0]
  let Q : Polynomial ℚ := ∑ j ∈ Finset.range (K + 1),
    Polynomial.C (1 / (j.factorial : ℚ)) * L_K ^ j
  have hQ_eval : Q.eval (n : ℚ) =
      ∑ j ∈ Finset.range (K + 1),
        (1 / (j.factorial : ℚ)) *
          (-(∑ m ∈ Finset.Icc 1 K,
              ((k * n : ℕ) : ℚ) ^ m / (m : ℚ) * recipPowerSum e m n)) ^ j := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, hLK_eval]
  have hcoeff_LK_int : ∀ m : ℕ, Rat.IsModIntegral n (L_K.coeff m) := by
    intro m
    simp only [L_K, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Rat.isModIntegral_sum _ _ fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    split_ifs
    · rw [lehmerBellSeq_def, show r = (r - 1) + 1 by omega, Nat.factorial_succ,
        show (r - 1) + 1 = r by omega]
      have hrcop : r.Coprime n := (hnK.coprime_dvd_right (Nat.dvd_factorial hr.1 hr.2)).symm
      have hm_eq : (-(k : ℚ) ^ r * ((r - 1).factorial : ℚ) * recipPowerSum e r n) /
          (((r * (r - 1).factorial : ℕ) : ℚ)) =
          (-(k : ℚ) ^ r * recipPowerSum e r n) / (r : ℚ) := by
        have hr1 : ((r - 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
        push_cast
        field_simp [hr1]
      rw [hm_eq]
      exact (((Rat.isModIntegral_natCast n k).pow r).neg.mul
        (isModIntegral_recipPowerSum e r dvd_rfl)).div_natCast (by omega) hrcop
    · exact Rat.isModIntegral_zero n
  have hcoeff_poly_int : ∀ (f : Polynomial ℚ),
      (∀ m : ℕ, Rat.IsModIntegral n (f.coeff m)) →
      ∀ (d m : ℕ), Rat.IsModIntegral n ((f ^ d).coeff m) := by
    intro f hf d
    induction d with
    | zero =>
      intro m
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact Rat.isModIntegral_one n
      · exact Rat.isModIntegral_zero n
    | succ d ih =>
      intro m
      rw [pow_succ, Polynomial.coeff_mul]
      exact Rat.isModIntegral_sum _ _ fun x _ ↦ (ih x.1).mul (hf x.2)
  have hcoeff_Q_int : ∀ m : ℕ, Rat.IsModIntegral n (Q.coeff m) := by
    intro m
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjcop : j.factorial.Coprime n :=
      (hnK.coprime_dvd_right (Nat.factorial_dvd_factorial hjK)).symm
    exact ((Rat.isModIntegral_one n).div_natCast (Nat.factorial_ne_zero j) hjcop).mul
      (hcoeff_poly_int L_K hcoeff_LK_int j m)
  have hcoeff_Q_eq : ∀ m ≤ K, Q.coeff m =
      completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ) := by
    intro m hmK
    rw [← coeff_lehmerProdPoly_eq_bell]
    have hP : (lehmerProdPoly k e n).coeff m =
        PowerSeries.coeff m ((PowerSeries.exp ℚ).subst (expGenSeries (lehmerBellSeq k e n))) := by
      rw [← Polynomial.coeff_coe, coe_lehmerProdPoly_eq_subst_exp]
    rw [hP, PowerSeries.coeff_subst' (hasSubst_expGenSeries (lehmerBellSeq k e n))]
    have hsupp : Function.support
        (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.exp ℚ) •
          PowerSeries.coeff m (expGenSeries (lehmerBellSeq k e n) ^ d)) ⊆
        ↑(Finset.range (K + 1)) := by
      intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      apply hd
      dsimp only
      rw [coeff_pow_eq_zero_of_constantCoeff_zero
        (constantCoeff_expGenSeries (lehmerBellSeq k e n)) (by omega), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    have hcLK : PowerSeries.constantCoeff (L_K : PowerSeries ℚ) = 0 := by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
      simp only [L_K, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hr1 := (Finset.mem_Icc.mp hr).1
        rw [zero_pow (by omega), mul_zero]
    rw [← Polynomial.coeff_coe (φ := L_K ^ j), Polynomial.coe_pow,
      PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_expGenSeries _) m j,
      PowerSeries.coeff_pow_of_constantCoeff_eq_zero hcLK m j]
    refine ordBellPoly_congr fun r hr1 hrm ↦ ?_
    rw [coeff_expGenSeries, ite_eq_right (by omega), Polynomial.coeff_coe]
    simp only [L_K, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left rfl]
    · intro s _ hsr
      rw [ite_eq_right (Ne.symm hsr)]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hr1, hrm.trans hmK⟩) hnot
  set N := max K Q.natDegree
  have hQ_sum : Q.eval (n : ℚ) = ∑ m ∈ Finset.range (N + 1), Q.coeff m * (n : ℚ) ^ m :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right K Q.natDegree)) (n : ℚ)
  have hsplit : ∑ m ∈ Finset.range (N + 1), Q.coeff m * (n : ℚ) ^ m =
      (∑ m ∈ Finset.range (K + 1), Q.coeff m * (n : ℚ) ^ m) +
        ∑ m ∈ Finset.Ico (K + 1) (N + 1), Q.coeff m * (n : ℚ) ^ m := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (K + 1))
      (Nat.succ_le_succ (le_max_left K Q.natDegree))).symm
  have htail := qModEq_poly_eval_trunc_tail (K := K) (N := N) Q hcoeff_Q_int
  rw [← hQ_eval, hQ_sum, hsplit]
  refine ((Rat.QModEq.refl _ _).add htail).congr rfl ?_
  rw [add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hcoeff_Q_eq m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- Recursive expansion for `lehmerTruncProd k e n` modulo $n^{K+1}$. -/
theorem lehmerTruncProd_modEq_recurrence (k e n K : ℕ) :
    Rat.QModEq (n ^ (K + 1)) (lehmerTruncProd k e n)
      ((-1 : ℚ) ^ truncCoprimeCount e n *
        ∑ t ∈ Finset.range (K + 1), lehmerRecurrenceCoeff k e n t * (n : ℚ) ^ t) := by
  refine (lehmerTruncProd_modEq_bell k e n K).congr rfl ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← coeff_lehmerProdPoly_eq_bell, coeff_lehmerProdPoly_eq_lehmerRecurrenceCoeff]

/-! ### 4. Divisor-Product Factorization, Möbius Inversion, and Product Congruences -/

/-- Divisor-product identity: for all $k, n \ge 1$ and $e \in \mathbb{N}$,
$G_e(n) = \prod_{d \mid n} T_d$. -/
theorem genLehmerBinom_eq_prod_divisors_lehmerTruncProd {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (e : ℕ) :
    genLehmerBinom k e n = ∏ d ∈ n.divisors, lehmerTruncProd k e d := by
  rw [genLehmerBinom_eq_prod hk hn e, ← Nat.prod_div_divisors n (lehmerTruncProd k e)]
  simp only [lehmerTruncProd_def]
  have hpart := Finset.prod_fiberwise_of_maps_to
    (s := Finset.Icc 1 (n / e)) (t := n.divisors) (g := fun r ↦ r.gcd n)
    (f := fun r ↦ (((k : ℚ) * (n : ℚ) - (r : ℚ)) / (r : ℚ)))
    (fun r _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r n, Nat.pos_iff_ne_zero.mp hn⟩)
  rw [← hpart]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  refine (Finset.prod_bij (fun r _ ↦ r / d) ?_ ?_ ?_ ?_)
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hdr : d ∣ r := hr.2 ▸ Nat.gcd_dvd_left r n
    have hu_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr.1.1 hdr) hd_pos
    have hu_le : r / d ≤ (n / d) / e := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm d e, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right hr.1.2
    have hu_cop : (r / d).Coprime (n / d) := by
      have hgcd : r.gcd n = d := hr.2
      obtain ⟨r', hr'⟩ := hdr
      obtain ⟨n', hn'⟩ := hdvd
      rw [hr', hn', Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos]
      rw [hr', hn', Nat.gcd_mul_left] at hgcd
      have hcancel : d * r'.gcd n' = d * 1 := hgcd.trans (mul_one d).symm
      exact Nat.eq_of_mul_eq_mul_left hd_pos hcancel
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_cop⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    have hda : d ∣ a := ha.2 ▸ Nat.gcd_dvd_left a n
    have hdb : d ∣ b := hb.2 ▸ Nat.gcd_dvd_left b n
    rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    refine ⟨d * u, ?_, Nat.mul_div_right u hd_pos⟩
    have hdu_pos : 1 ≤ d * u := Nat.mul_pos hd_pos hu.1.1
    have hdu_le : d * u ≤ n / e := by
      have h1 : d * u ≤ d * ((n / d) / e) := Nat.mul_le_mul_left d hu.1.2
      have h2 : d * ((n / d) / e) ≤ n / e := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm d e, ← Nat.div_div_eq_div_mul]
        exact Nat.mul_div_le (n / e) d
      exact h1.trans h2
    have hgcd : (d * u).gcd n = d := by
      conv_rhs => rw [← Nat.mul_one d]
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd, Nat.gcd_mul_left, hu.2.gcd_eq_one]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdu_pos, hdu_le⟩, hgcd⟩
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hdr : d ∣ r := hr.2 ▸ Nat.gcd_dvd_left r n
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hnd0 : ((n / d : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos).ne'
    have hrd0 : ((r / d : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hr.1.1 hdr) hd_pos).ne'
    rw [Nat.cast_div hdvd hd0, Nat.cast_div hdr hd0]
    field_simp [hr0, hd0, hnd0, hrd0]

/-- Nonvanishing of `lehmerTruncProd k e n` for $k, e, n \ge 1$ with $(k, e) \ne (1, 1)$. -/
theorem lehmerTruncProd_ne_zero {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hke : (k, e) ≠ (1, 1)) : lehmerTruncProd k e n ≠ 0 := by
  rw [lehmerTruncProd_def, Finset.prod_ne_zero_iff]
  intro r hr
  rw [Finset.mem_filter, Finset.mem_Icc] at hr
  have hr_lt : r < k * n := by
    by_cases hk2 : 2 ≤ k
    · have h1 : n / e ≤ n := Nat.div_le_self n e
      have h2 : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk2
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      have he2 : 2 ≤ e := by
        rcases eq_or_ne e 1 with rfl | hene
        · exact absurd rfl hke
        · omega
      have hdiv : n / e ≤ n / 2 := Nat.div_le_div_left he2 (by decide)
      omega
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum0 : (k : ℚ) * (n : ℚ) - (r : ℚ) ≠ 0 := by
    intro h0
    have hkn : k * n = r := by exact_mod_cast sub_eq_zero.mp h0
    omega
  exact div_ne_zero hnum0 hr0

/-- Multiplicative Möbius inversion for generalized Lehmer products: for $k, e, n \ge 1$ with
$(k, e) \ne (1, 1)$,
$T_n = \prod_{d \mid n} \binom{kd - 1}{\lfloor d / e \rfloor}^{\mu(n / d)}$. -/
theorem lehmerTruncProd_eq_prod_moebius_genLehmerBinom {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e)
    (hn : 1 ≤ n) (hke : (k, e) ≠ (1, 1)) :
    lehmerTruncProd k e n =
      ∏ d ∈ n.divisors, (genLehmerBinom k e d) ^ (ArithmeticFunction.moebius (n / d)) := by
  have hiff := ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := lehmerTruncProd k e) (g := genLehmerBinom k e)
    (fun m hm ↦ lehmerTruncProd_ne_zero hk he hm hke)
    (fun m hm ↦ genLehmerBinom_ne_zero hk he hm hke)
  have hfwd : ∀ m > 0, ∏ i ∈ m.divisors, lehmerTruncProd k e i = genLehmerBinom k e m :=
    fun m hm ↦ (genLehmerBinom_eq_prod_divisors_lehmerTruncProd hk hm e).symm
  have hanti := hiff.mp hfwd n hn
  rw [← hanti, Nat.prod_divisorsAntidiagonal' (fun a b ↦ (genLehmerBinom k e b) ^
    (ArithmeticFunction.moebius a))]

/-- Higher-order Bell-polynomial congruence for generalized Lehmer-type products: for positive
integers $k, e, n$ with $(k, e) \ne (1, 1)$ and any $K \in \mathbb{N}$ (generalizing the
$(n, K!) = 1$ and $K \ge 1$ hypotheses),
$$\prod_{d \mid n} \binom{kd - 1}{\lfloor d / e \rfloor}^{\mu(n / d)}
\equiv (-1)^{\varphi_e(n)} \sum_{m=0}^{K} \frac{\bar{B}_m(-k S_1(n), \dots, -(m-1)! k^m
S_m(n))}{m!} n^m \pmod{n^{K+1}}.$$ -/
theorem genLehmerBinom_moebius_prod_modEq_bell {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e)
    (hn : 1 ≤ n) (hke : (k, e) ≠ (1, 1)) (K : ℕ) :
    Rat.QModEq (n ^ (K + 1))
      (∏ d ∈ n.divisors, (genLehmerBinom k e d) ^ (ArithmeticFunction.moebius (n / d)))
      ((-1 : ℚ) ^ truncCoprimeCount e n *
        ∑ m ∈ Finset.range (K + 1),
          completeExpBellPoly m (lehmerBellSeq k e n) / (m.factorial : ℚ) * (n : ℚ) ^ m) := by
  rw [← lehmerTruncProd_eq_prod_moebius_genLehmerBinom hk he hn hke]
  exact lehmerTruncProd_modEq_bell k e n K

/-- Order-$2$ Bell-polynomial product congruence for $k, e, n \ge 1$ with $(k, e) \ne (1, 1)$:
$$\prod_{d \mid n} \binom{kd - 1}{\lfloor d / e \rfloor}^{\mu(n / d)}
\equiv (-1)^{\varphi_e(n)} \left(1 - k n S_1(n) + \frac{k^2 n^2}{2}\bigl(S_1(n)^2 - S_2(n)\bigr)
\right) \pmod{n^3}.$$ -/
theorem genLehmerBinom_moebius_prod_modEq_two {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e)
    (hn : 1 ≤ n) (hke : (k, e) ≠ (1, 1)) :
    Rat.QModEq (n ^ 3)
      (∏ d ∈ n.divisors, (genLehmerBinom k e d) ^ (ArithmeticFunction.moebius (n / d)))
      ((-1 : ℚ) ^ truncCoprimeCount e n *
        (1 - (k : ℚ) * (n : ℚ) * recipPowerSum e 1 n +
          (k : ℚ) ^ 2 * (n : ℚ) ^ 2 / 2 *
            (recipPowerSum e 1 n ^ 2 - recipPowerSum e 2 n))) := by
  have h := genLehmerBinom_moebius_prod_modEq_bell hk he hn hke 2
  refine h.congr rfl ?_
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [completeExpBellPoly_zero, completeExpBellPoly_one, completeExpBellPoly_two,
    lehmerBellSeq_def, Nat.factorial_zero, Nat.factorial_one, Nat.reduceSub, Nat.cast_one,
    pow_zero, pow_one, mul_one, div_one]
  norm_num [Nat.factorial]
  ring

/-- Order-$3$ Bell-polynomial product congruence for $k, e, n \ge 1$ with $(k, e) \ne (1, 1)$:
$$\prod_{d \mid n} \binom{kd - 1}{\lfloor d / e \rfloor}^{\mu(n / d)}
\equiv (-1)^{\varphi_e(n)} \left(1 - k n S_1(n) + \frac{k^2 n^2}{2}\bigl(S_1(n)^2 - S_2(n)\bigr)
- \frac{k^3 n^3}{6}\bigl(S_1(n)^3 - 3 S_1(n) S_2(n) + 2 S_3(n)\bigr)\right) \pmod{n^4}.$$ -/
theorem genLehmerBinom_moebius_prod_modEq_three {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e)
    (hn : 1 ≤ n) (hke : (k, e) ≠ (1, 1)) :
    Rat.QModEq (n ^ 4)
      (∏ d ∈ n.divisors, (genLehmerBinom k e d) ^ (ArithmeticFunction.moebius (n / d)))
      ((-1 : ℚ) ^ truncCoprimeCount e n *
        (1 - (k : ℚ) * (n : ℚ) * recipPowerSum e 1 n +
          (k : ℚ) ^ 2 * (n : ℚ) ^ 2 / 2 *
            (recipPowerSum e 1 n ^ 2 - recipPowerSum e 2 n) -
          (k : ℚ) ^ 3 * (n : ℚ) ^ 3 / 6 *
            (recipPowerSum e 1 n ^ 3 - 3 * recipPowerSum e 1 n * recipPowerSum e 2 n +
              2 * recipPowerSum e 3 n))) := by
  have h := genLehmerBinom_moebius_prod_modEq_bell hk he hn hke 3
  refine h.congr rfl ?_
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [completeExpBellPoly_zero, completeExpBellPoly_one, completeExpBellPoly_two,
    completeExpBellPoly_three, lehmerBellSeq_def, Nat.factorial_zero, Nat.factorial_one,
    Nat.reduceSub, Nat.cast_one, pow_zero, pow_one, mul_one, div_one]
  norm_num [Nat.factorial]
  ring

/-- Recursive product congruence for $k, e, n \ge 1$ with $(k, e) \ne (1, 1)$ and any
$K \in \mathbb{N}$:
$$\prod_{d \mid n} \binom{kd - 1}{\lfloor d / e \rfloor}^{\mu(n / d)}
\equiv (-1)^{\varphi_e(n)} \sum_{t=0}^{K} C_t n^t \pmod{n^{K+1}}.$$ -/
theorem genLehmerBinom_moebius_prod_modEq_recurrence {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e)
    (hn : 1 ≤ n) (hke : (k, e) ≠ (1, 1)) (K : ℕ) :
    Rat.QModEq (n ^ (K + 1))
      (∏ d ∈ n.divisors, (genLehmerBinom k e d) ^ (ArithmeticFunction.moebius (n / d)))
      ((-1 : ℚ) ^ truncCoprimeCount e n *
        ∑ t ∈ Finset.range (K + 1), lehmerRecurrenceCoeff k e n t * (n : ℚ) ^ t) := by
  rw [← lehmerTruncProd_eq_prod_moebius_genLehmerBinom hk he hn hke]
  exact lehmerTruncProd_modEq_recurrence k e n K

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness verifying that the Bell-polynomial product congruences and the
truncated logarithmic-exponential expansion are non-vacuously inhabited on $k = 2, e = 3, n = 5,
K = 3$ with nontrivial product evaluation. -/
theorem bellProducts_intended_domain_witness :
    1 ≤ 2 ∧ 1 ≤ 3 ∧ 1 ≤ 5 ∧ (2, 3) ≠ (1, 1) ∧ Nat.Coprime 5 (Nat.factorial 3) ∧
      genLehmerBinom 2 3 5 = 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [genLehmerBinom_def]
  norm_num

end Papers.arxiv_2607_11113
