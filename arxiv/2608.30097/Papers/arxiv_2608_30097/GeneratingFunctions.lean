module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi, Madjid Mirzavaziri, "Prime
   and Touchard Congruences of Mixed-Type Bell Numbers", arXiv:2608.30097,
   https://arxiv.org/abs/2608.30097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.Combinatorics.Enumerative.RBell
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Papers.arxiv_2608_30097.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Generating Functions, Analytic Series, and Recurrences

This file formalizes the formal `PowerSeries` exponential generating functions (EGFs),
real- and complex-analytic `HasSum` EGFs, binomial convolution identities, and recurrence
systems for mixed-type Stirling, Bell, and Fubini sequences from Daniel Yaqubi and Madjid
Mirzavaziri, *Prime and Touchard Congruences of Mixed-Type Bell Numbers* (`arXiv:2608.30097v1`).

## Main declarations

- Polynomial families: `extMixedBellPoly`, `totalMixedBellPoly`, `mixedFubiniPoly`, and the
  literal preprint expression `mixedFubiniPaperPoly`.
- Formal `PowerSeries` EGFs: `powerSeries_mixedStirlingVec`, `powerSeries_mixedStirlingSecond`,
  `powerSeries_touchardBellPoly`, `powerSeries_generalMixedBell`, `powerSeries_extMixedBellOrder`,
  `powerSeries_mixedBellOrder`, `powerSeries_totalMixedBellPoly_mul`,
  `powerSeries_one_sub_mul_totalMixedBellPoly`, `powerSeries_totalMixedBell`,
  `powerSeries_mixedFubiniPoly_mul`, `powerSeries_one_sub_mul_mixedFubiniPoly`,
  `powerSeries_mixedFubini`, `powerSeries_totalMixedFubini`, and separation/erratum results
  `powerSeries_totalMixedFubini_ne_inv_three_sub_two_exp` and
  `mixedFubiniPaperPoly_one_three_one_ne`.
- Convergent analytic EGFs over `ℂ` and `ℝ`: `complex_hasSum_*` and `real_hasSum_*` for
  mixed Stirling, general mixed Bell, extended/order-`k` mixed Bell, total mixed Bell,
  mixed Fubini, and total mixed Fubini sequences.
- Binomial convolutions and recurrences: `sum_choose_mul_stirlingSecond`,
  `mixedBellOrder_eq_sum_Ico`, `distinguishedPartitionCount_eq_sum_Icc`,
  `extMixedBellOrder_one_right`, `mixedBellOrder_one_right`,
  `totalMixedBell_eq_sum_Ico_orderedBell_mul_bell`, `generalMixedBell_succ`,
  `mixedBellOrder_succ`, `extMixedBellOrder_succ`, `totalMixedBell_succ`,
  `mixedFubini_eq_sum_choose_stirlingSecond_orderedBell`, `powerSeries_derivative_mixedFubini`,
  `mixedFubini_succ_add`, `mixedFubini_succ_sub`, `sum_choose_mul_mixedFubini`,
  `two_mul_mixedFubini_sub_eq_stirlingSecond`, `two_mul_orderedBell_eq_sum_choose`, and
  `totalMixedFubini_eq_sum_bell_mul_orderedBell`.

## Source correspondence

Source: `Mixed_bellModularv1.tex` (`arXiv:2608.30097v1`):
- §1 (`eq:general-mixed-bell-egf`, `eq:MB-order-egf`, `eq:TMB-egf`): formal & analytic EGFs.
- §2 (`sec:combinatorial-connections`, Eqs. (104), (106), (110), Thm 2.1): convolution
  identities and mixed Bell recurrences.
- §2.1 (`thm:MF-EGF-symbolic`, `thm:fubini_system`, `cor:MF-Stirling`, `cor:MF-binomial`,
  `cor:fubini-reduction`, `eq:MF-global`, `rem:MF-global`, `cor:MF-combinatorial-convolution`):
  mixed Fubini EGFs, differential/algebraic recurrences, and global convolutions.
- `thm:master_mixed_egf` (`eq:master_mixed_stirling_egf`, `eq:master_MB_egf`,
  `eq:master_MB_order_egf`, `eq:master_TB_egf`, `eq:master_MF_egf`): univariate/bivariate EGFs,
  together with the Case-1 correction to `eq:master_MF_egf`.

## Formalization Notes

- In `thm:master_mixed_egf`(4) (`eq:master_MF_egf`, `Mixed_bellModularv1.tex:531-535`), the
  definition writes $\mathcal{MF}_{n,m}(x) = \sum_{k \ge 0} k! x^k \mathcal{S}(n; (m, 1^k))$
  with an extra factor $k!$ already absorbed into $\mathcal{S}(n; (m, 1^k))$. At
  $m = 1, n = 3, x = 1$ this gives $19 \neq 13 = \mathcal{MF}_{3,1}$
  (`mixedFubiniPaperPoly_one_three_one_ne`); omitting $k!$ gives the sharp polynomial family
  `mixedFubiniPoly` satisfying `(1 - x (e^z - 1)) G_{MF,m}(z, x) = (e^z - 1)^m / m!`.
-/

public section

namespace Papers.arxiv_2608_30097

open Finset
open scoped PowerSeries

/-! ### 1. Polynomial families and Case-1 erratum definitions -/

/-- Extended order-`k` mixed Bell polynomial
$\sum_{m=0}^{n} \mathcal{S}(n; (m, 1^k)) y^m$. -/
@[expose] def extMixedBellPoly {R : Type*} [Semiring R] (n k : ℕ) (y : R) : R :=
  ∑ m ∈ Finset.range (n + 1), (mixedStirlingSecond n m k : R) * y ^ m

/-- Definitional unfolding of `extMixedBellPoly`. -/
theorem extMixedBellPoly_def {R : Type*} [Semiring R] (n k : ℕ) (y : R) :
    extMixedBellPoly n k y =
      ∑ m ∈ Finset.range (n + 1), (mixedStirlingSecond n m k : R) * y ^ m :=
  rfl

@[simp]
theorem extMixedBellPoly_one {R : Type*} [Semiring R] (n k : ℕ) :
    extMixedBellPoly n k (1 : R) = (extMixedBellOrder n k : R) := by
  simp [extMixedBellPoly_def, extMixedBellOrder_def]

@[simp]
theorem map_extMixedBellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n k : ℕ) (y : R) :
    f (extMixedBellPoly n k y) = extMixedBellPoly n k (f y) := by
  simp [extMixedBellPoly_def]

/-- Total mixed Bell polynomial
$\mathcal{TB}_n(y) = \sum_{m=1}^{n} \sum_{k=1}^{n} \mathcal{S}(n; (m, 1^k)) y^k$. -/
@[expose] def totalMixedBellPoly {R : Type*} [Semiring R] (n : ℕ) (y : R) : R :=
  ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (mixedStirlingSecond n m k : R) * y ^ k

/-- Definitional unfolding of `totalMixedBellPoly`. -/
theorem totalMixedBellPoly_def {R : Type*} [Semiring R] (n : ℕ) (y : R) :
    totalMixedBellPoly n y =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (mixedStirlingSecond n m k : R) * y ^ k :=
  rfl

theorem totalMixedBellPoly_eq_sum_mixedBellOrder {R : Type*} [Semiring R] (n : ℕ) (y : R) :
    totalMixedBellPoly n y = ∑ k ∈ Finset.Icc 1 n, (mixedBellOrder n k : R) * y ^ k := by
  rw [totalMixedBellPoly_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mixedBellOrder_def, Nat.cast_sum, Finset.sum_mul]

@[simp]
theorem totalMixedBellPoly_one {R : Type*} [Semiring R] (n : ℕ) :
    totalMixedBellPoly n (1 : R) = (totalMixedBell n : R) := by
  simp [totalMixedBellPoly_eq_sum_mixedBellOrder, totalMixedBell_def]

@[simp]
theorem map_totalMixedBellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) (y : R) :
    f (totalMixedBellPoly n y) = totalMixedBellPoly n (f y) := by
  simp [totalMixedBellPoly_def]

/-- Literal bivariate mixed Fubini expression $\sum_{k=0}^{n-m} k! x^k \mathcal{S}(n; (m, 1^k))$
containing an extraneous $k!$ factor. -/
@[expose] def mixedFubiniPaperPoly {R : Type*} [Semiring R] (n m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n - m + 1), (k.factorial : R) * x ^ k * (mixedStirlingSecond n m k : R)

/-- Definitional unfolding of `mixedFubiniPaperPoly`. -/
theorem mixedFubiniPaperPoly_def {R : Type*} [Semiring R] (n m : ℕ) (x : R) :
    mixedFubiniPaperPoly n m x =
      ∑ k ∈ Finset.range (n - m + 1),
        (k.factorial : R) * x ^ k * (mixedStirlingSecond n m k : R) :=
  rfl

/-- Repaired bivariate mixed Fubini polynomial
$\sum_{k=0}^{n-m} x^k \mathcal{S}(n; (m, 1^k))$. -/
@[expose] def mixedFubiniPoly {R : Type*} [Semiring R] (n m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n - m + 1), x ^ k * (mixedStirlingSecond n m k : R)

/-- Definitional unfolding of `mixedFubiniPoly`. -/
theorem mixedFubiniPoly_def {R : Type*} [Semiring R] (n m : ℕ) (x : R) :
    mixedFubiniPoly n m x =
      ∑ k ∈ Finset.range (n - m + 1), x ^ k * (mixedStirlingSecond n m k : R) :=
  rfl

@[simp]
theorem mixedFubiniPoly_one {R : Type*} [Semiring R] (n m : ℕ) :
    mixedFubiniPoly n m (1 : R) = (mixedFubini n m : R) := by
  simp [mixedFubiniPoly_def, mixedFubini_def]

@[simp]
theorem map_mixedFubiniPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n m : ℕ) (x : R) :
    f (mixedFubiniPoly n m x) = mixedFubiniPoly n m (f x) := by
  simp [mixedFubiniPoly_def]

/-! ### 2. Formal `PowerSeries` exponential generating functions -/

section FormalPowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma coeff_mul_subst_eq_sum_range (A f u : R⟦X⟧)
    (hu : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    PowerSeries.coeff n (A * f.subst u) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (A * u ^ k) := by
  rw [PowerSeries.coeff_mul]
  have hsubst : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.2 (f.subst u) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff p.2 (u ^ k) := by
    intro p hp
    have hp2 : p.2 ≤ n := (Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_left p.2 p.1
    rw [PowerSeries.coeff_subst_eq_sum_range f hu p.2]
    simp_rw [smul_eq_mul]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2)) fun k hk hkn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hkn
    have hlt : (p.2 : ℕ∞) < (u ^ k).order :=
      (Nat.cast_lt.mpr hkn).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hu)
    rw [PowerSeries.coeff_of_lt_order p.2 hlt, mul_zero]
  calc
    ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (f.subst u)
      = ∑ p ∈ Finset.antidiagonal n, ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k f * (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (u ^ k)) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hsubst p hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (A * u ^ k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, ← PowerSeries.coeff_mul]

/-- Mixed (multiset) Stirling EGF for a fixed cell-multiplicity vector `c : Fin k → ℕ`. -/
theorem powerSeries_mixedStirlingVec {k : ℕ} (c : Fin k → ℕ) :
    ∏ i : Fin k, PowerSeries.stirlingSecondPow R (c i) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedStirlingVec n c : R) := by
  have hprod : ∏ i : Fin k, PowerSeries.stirlingSecondPow R (c i) =
      (∏ i : Fin k, algebraMap ℚ R (1 / ((c i).factorial : ℚ))) •
        (PowerSeries.exp R - 1) ^ (∑ i : Fin k, c i) := by
    simp_rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      PowerSeries.smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, smul_smul]
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_mk,
    smul_eq_mul, mixedStirlingVec_def, Nat.cast_mul]
  have hfac : (∏ i : Fin k, ((c i).factorial : ℚ)) ≠ 0 := by
    rw [← Nat.cast_prod, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ Nat.factorial_ne_zero (c i)
  have hspec : (∏ i : Fin k, ((c i).factorial : ℚ)) *
      (Nat.multinomial Finset.univ c : ℚ) = ((∑ i : Fin k, c i).factorial : ℚ) := by
    exact_mod_cast Nat.multinomial_spec (Finset.univ : Finset (Fin k)) c
  have hq :
      (∏ i : Fin k, (1 / ((c i).factorial : ℚ))) * ((∑ i : Fin k, c i).factorial : ℚ) *
          ((n.stirlingSecond (∑ i : Fin k, c i) : ℚ) / (n.factorial : ℚ)) =
        (1 / (n.factorial : ℚ)) *
          ((Nat.multinomial Finset.univ c : ℚ) * (n.stirlingSecond (∑ i : Fin k, c i) : ℚ)) := by
    calc
      (∏ i : Fin k, (1 / ((c i).factorial : ℚ))) * ((∑ i : Fin k, c i).factorial : ℚ) *
          ((n.stirlingSecond (∑ i : Fin k, c i) : ℚ) / (n.factorial : ℚ))
        = (1 / ∏ i : Fin k, ((c i).factorial : ℚ)) *
            ((∏ i : Fin k, ((c i).factorial : ℚ)) * (Nat.multinomial Finset.univ c : ℚ)) *
            ((n.stirlingSecond (∑ i : Fin k, c i) : ℚ) / (n.factorial : ℚ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one, hspec]
      _ = (1 / (n.factorial : ℚ)) *
            ((Nat.multinomial Finset.univ c : ℚ) * (n.stirlingSecond (∑ i : Fin k, c i) : ℚ)) := by
          field_simp [hfac]
  have hmap := congrArg (algebraMap ℚ R) hq
  simp only [map_mul, map_prod, map_natCast, mul_assoc] at hmap
  simpa only [mul_assoc] using hmap

/-- Fundamental EGF for mixed Stirling numbers $\mathcal{S}(n; (m, 1^k))$. -/
theorem powerSeries_mixedStirlingSecond (m k : ℕ) :
    algebraMap ℚ R (1 / (m.factorial : ℚ)) • (PowerSeries.exp R - 1) ^ (m + k) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedStirlingSecond n m k : R) := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, smul_smul]
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_mk,
    smul_eq_mul]
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac : (m.factorial : ℚ) * (mixedStirlingSecond n m k : ℚ) =
      ((m + k).factorial : ℚ) * (n.stirlingSecond (m + k) : ℚ) := by
    exact_mod_cast factorial_mul_mixedStirlingSecond n m k
  have hq :
      (1 / (m.factorial : ℚ)) * ((m + k).factorial : ℚ) *
          ((n.stirlingSecond (m + k) : ℚ) / (n.factorial : ℚ)) =
        (1 / (n.factorial : ℚ)) * (mixedStirlingSecond n m k : ℚ) := by
    field_simp [hm0]; linear_combination -hfac
  simpa [map_mul, map_natCast, mul_assoc] using congrArg (algebraMap ℚ R) hq

/-- Formal EGF for Touchard polynomials $\exp(y (e^X - 1))$. -/
theorem powerSeries_touchardBellPoly (y : R) :
    (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * Combinatorics.touchardBellPoly n y := by
  rw [PowerSeries.subst_exp_C_mul_exp_sub_one_eq_rBellSeries_zero]
  ext n
  rw [PowerSeries.coeff_rBellSeries, PowerSeries.coeff_mk, Combinatorics.rBellPoly_zero_left,
    one_div]

/-- Formal EGF for general mixed Bell numbers $\mathcal{GB}_n^{(k)}$. -/
theorem powerSeries_generalMixedBell (k : ℕ) :
    (PowerSeries.exp R).subst (PowerSeries.C (k : R) * (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (generalMixedBell n k : R) := by
  simpa [generalMixedBell_eq_touchardBellPoly] using powerSeries_touchardBellPoly (R := R) (k : R)

private lemma powerSeries_bell :
    (PowerSeries.exp R).subst (PowerSeries.exp R - 1) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.bell : R) := by
  simpa [Combinatorics.touchardBellPoly_one] using powerSeries_touchardBellPoly (R := R) 1

private lemma powerSeries_orderedBell :
    (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Nat.orderedBell n : R) := by
  simpa [fubiniPoly_one_right] using PowerSeries.invOneSubPow_one_subst_exp (1 : R)

private lemma two_sub_exp_eq_one_sub :
    (2 - PowerSeries.exp R : R⟦X⟧) = 1 - PowerSeries.C (1 : R) * (PowerSeries.exp R - 1) := by
  simp; ring

/-- Formal bivariate EGF for extended order-`k` mixed Bell polynomials. -/
theorem powerSeries_extMixedBellOrder (k : ℕ) (y : R) :
    (PowerSeries.exp R - 1) ^ k *
        (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * extMixedBellPoly n k y := by
  have hu : PowerSeries.constantCoeff (PowerSeries.C y * (PowerSeries.exp R - 1)) = 0 := by simp
  ext n
  rw [coeff_mul_subst_eq_sum_range _ _ _ hu n, PowerSeries.coeff_mk, extMixedBellPoly_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul : (PowerSeries.exp R - 1) ^ k * (PowerSeries.C y * (PowerSeries.exp R - 1)) ^ m =
      PowerSeries.C (y ^ m) * (PowerSeries.exp R - 1) ^ (m + k) := by
    rw [mul_pow, ← map_pow]; ring
  have hsm := congrArg (PowerSeries.coeff n) (powerSeries_mixedStirlingSecond (R := R) m k)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hsm
  rw [hmul, PowerSeries.coeff_exp, PowerSeries.coeff_C_mul, mul_left_comm, hsm]
  ring

/-- Formal EGF for order-`k` mixed Bell numbers $\mathcal{MB}_{n,k}$ (valid for all `k : ℕ`). -/
theorem powerSeries_mixedBellOrder (k : ℕ) :
    (PowerSeries.exp R - 1) ^ k * ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedBellOrder n k : R) := by
  have h1 : (PowerSeries.exp R - 1) ^ k * (PowerSeries.exp R).subst (PowerSeries.exp R - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (extMixedBellOrder n k : R) := by
    simpa [extMixedBellPoly_one] using powerSeries_extMixedBellOrder (R := R) k 1
  have h0 : (PowerSeries.exp R - 1) ^ k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((k.factorial * n.stirlingSecond k : ℕ) : R) := by
    simpa [mixedStirlingSecond_zero_middle] using powerSeries_mixedStirlingSecond (R := R) 0 k
  rw [mul_sub, mul_one, h1, h0]
  ext n
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_sub]
  congr 1
  rw [← mixedBellOrder_add_factorial_mul_stirlingSecond n k, Nat.cast_add, add_sub_cancel_right]

/-- Product EGF for the bivariate total mixed Bell polynomials $\mathcal{TB}_n(y)$. -/
theorem powerSeries_totalMixedBellPoly_mul (y : R) :
    ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1) *
        ((PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.C y * (PowerSeries.exp R - 1)) - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * totalMixedBellPoly n y := by
  let u : R⟦X⟧ := PowerSeries.C y * (PowerSeries.exp R - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  rw [show (PowerSeries.invOneSubPow R 1).val.subst u - 1 =
      ((PowerSeries.invOneSubPow R 1).val - 1).subst u by
    rw [PowerSeries.subst_sub hu, PowerSeries.subst_one]]
  ext n
  rw [coeff_mul_subst_eq_sum_range _ _ _ hu0 n, PowerSeries.coeff_mk,
    totalMixedBellPoly_eq_sum_mixedBellOrder]
  have hcoeff_f : ∀ k : ℕ, PowerSeries.coeff k ((PowerSeries.invOneSubPow R 1).val - 1) =
      if k = 0 then 0 else (1 : R) := fun k ↦ by
    rw [map_sub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    cases k <;> simp
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hcoeff_f 0, ite_eq_left_iff.mpr (by simp), zero_mul,
    zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [hcoeff_f k, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), one_mul, mul_pow, ← map_pow,
    ← mul_assoc, mul_comm _ (PowerSeries.C (y ^ k)), mul_assoc, PowerSeries.coeff_C_mul,
    mul_comm ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1),
    powerSeries_mixedBellOrder, PowerSeries.coeff_mk]
  ring

/-- Cleared bivariate EGF for $\mathcal{TB}_n(y)$. -/
theorem powerSeries_one_sub_mul_totalMixedBellPoly (y : R) :
    (1 - PowerSeries.C y * (PowerSeries.exp R - 1)) *
        (PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * totalMixedBellPoly n y) =
      ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1) *
        (PowerSeries.C y * (PowerSeries.exp R - 1)) := by
  let u : R⟦X⟧ := PowerSeries.C y * (PowerSeries.exp R - 1)
  have hinv : (1 - u) * (PowerSeries.invOneSubPow R 1).val.subst u = 1 := by
    rw [PowerSeries.invOneSubPow_one_subst_exp]
    exact PowerSeries.one_sub_exp_mul_fubini y
  rw [← powerSeries_totalMixedBellPoly_mul, ← mul_assoc,
    mul_comm (1 - u) ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1), mul_assoc,
    mul_sub, hinv, mul_one, show (1 : R⟦X⟧) - (1 - u) = u by ring]

/-- Formal EGF for total mixed Bell numbers $\mathcal{TB}_n$ (difference-by-$1$ form). -/
theorem powerSeries_totalMixedBell_eq_sub_one :
    ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1) *
        ((PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (totalMixedBell n : R) := by
  simpa [totalMixedBellPoly_one] using powerSeries_totalMixedBellPoly_mul (R := R) 1

/-- Formal EGF for total mixed Bell numbers $\mathcal{TB}_n$. -/
theorem powerSeries_totalMixedBell :
    ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1) *
        ((PowerSeries.exp R - 1) *
          (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (totalMixedBell n : R) := by
  have hinv : (2 - PowerSeries.exp R) *
      (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) = 1 := by
    have h1 : (PowerSeries.exp R - 1 : R⟦X⟧) = PowerSeries.C (1 : R) * (PowerSeries.exp R - 1) :=
      by simp
    rw [two_sub_exp_eq_one_sub]
    conv_lhs => rhs; rw [h1, PowerSeries.invOneSubPow_one_subst_exp]
    exact PowerSeries.one_sub_exp_mul_fubini (1 : R)
  have hsub : (PowerSeries.exp R - 1) *
      (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) =
      (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) - 1 := by
    linear_combination -hinv
  rw [hsub, powerSeries_totalMixedBell_eq_sub_one]

/-- Cleared EGF for total mixed Bell numbers $\mathcal{TB}_n$. -/
theorem powerSeries_two_sub_exp_mul_totalMixedBell :
    (2 - PowerSeries.exp R) *
        (PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * (totalMixedBell n : R)) =
      ((PowerSeries.exp R).subst (PowerSeries.exp R - 1) - 1) * (PowerSeries.exp R - 1) := by
  rw [two_sub_exp_eq_one_sub]
  simpa [totalMixedBellPoly_one] using powerSeries_one_sub_mul_totalMixedBellPoly (R := R) 1

/-- Formal bivariate EGF for the repaired mixed Fubini polynomials `mixedFubiniPoly`. -/
theorem powerSeries_mixedFubiniPoly_mul (m : ℕ) (x : R) :
    PowerSeries.stirlingSecondPow R m *
        (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * mixedFubiniPoly n m x := by
  let u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.exp R - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  ext n
  rw [coeff_mul_subst_eq_sum_range _ _ _ hu0 n, PowerSeries.coeff_mk, mixedFubiniPoly_def,
    Finset.mul_sum]
  have hterm : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.invOneSubPow R 1).val *
          PowerSeries.coeff n (PowerSeries.stirlingSecondPow R m * u ^ k) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          (x ^ k * (mixedStirlingSecond n m k : R)) := fun k ↦ by
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hmul : PowerSeries.stirlingSecondPow R m * u ^ k =
        PowerSeries.C (x ^ k) *
          (algebraMap ℚ R (1 / (m.factorial : ℚ)) • (PowerSeries.exp R - 1) ^ (m + k)) := by
      rw [mul_pow, ← map_pow, PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
        PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
      ring
    rw [hmul, PowerSeries.coeff_C_mul, powerSeries_mixedStirlingSecond, PowerSeries.coeff_mk]
    ring
  simp_rw [hterm]
  by_cases hmn : m ≤ n
  · have hsplit : Finset.range (n + 1) =
        Finset.range (n - m + 1) ∪ Finset.Ico (n - m + 1) (n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n - m + 1)) (Finset.Ico (n - m + 1) (n + 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_eq_left]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hlt : n < m + k := by simp only [Finset.mem_Ico] at hk; omega
      simp [mixedStirlingSecond_eq_zero_of_lt hlt]
  · have hlt : n < m := Nat.lt_of_not_ge hmn
    rw [Nat.sub_eq_zero_of_le hlt.le, zero_add, Finset.sum_range_one]
    have hsum0 : ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (x ^ k * (mixedStirlingSecond n m k : R)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [mixedStirlingSecond_eq_zero_of_lt (by omega : n < m + k)]
    rw [hsum0]
    simp [mixedStirlingSecond_eq_zero_of_lt (by omega : n < m + 0)]

/-- Sharp repaired bivariate EGF for `mixedFubiniPoly` (`(1 - x (e^z - 1)) G_{MF,m}(z, x)`). -/
theorem powerSeries_one_sub_mul_mixedFubiniPoly (m : ℕ) (x : R) :
    (1 - PowerSeries.C x * (PowerSeries.exp R - 1)) *
        (PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * mixedFubiniPoly n m x) =
      PowerSeries.stirlingSecondPow R m := by
  rw [← powerSeries_mixedFubiniPoly_mul, ← mul_assoc,
    mul_comm (1 - PowerSeries.C x * (PowerSeries.exp R - 1)), mul_assoc,
    PowerSeries.invOneSubPow_one_subst_exp, PowerSeries.one_sub_exp_mul_fubini, mul_one]

/-- Case-1 counterexample for the literal formula of `eq:master_MF_egf`: at `m = 1, n = 3, x = 1`
the literal expression evaluates to `19`, whereas the true coefficient is `13`. -/
theorem mixedFubiniPaperPoly_one_three_one_ne :
    mixedFubiniPaperPoly 3 1 (1 : ℚ) = 19 ∧ (mixedFubini 3 1 : ℚ) = 13 ∧
      mixedFubiniPaperPoly 3 1 (1 : ℚ) ≠ (mixedFubini 3 1 : ℚ) ∧
      (1 - PowerSeries.C (1 : ℚ) * (PowerSeries.exp ℚ - 1)) *
          (PowerSeries.mk fun n ↦
            algebraMap ℚ ℚ (1 / (n.factorial : ℚ)) * mixedFubiniPaperPoly n 1 (1 : ℚ)) ≠
        PowerSeries.stirlingSecondPow ℚ 1 := by
  have h19 : mixedFubiniPaperPoly 3 1 (1 : ℚ) = 19 := by
    rw [mixedFubiniPaperPoly_def]
    have h0 : mixedStirlingSecond 3 1 0 = 1 := by decide
    have h1 : mixedStirlingSecond 3 1 1 = 6 := by decide
    have h2 : mixedStirlingSecond 3 1 2 = 6 := by decide
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.reduceAdd, h0, h1, h2]
    norm_num
  have h13 : (mixedFubini 3 1 : ℚ) = 13 := by
    exact_mod_cast mixedFubini_table5_initial.2.2.2.1
  refine ⟨h19, h13, by linarith, fun heq ↦ ?_⟩
  have hinv := PowerSeries.one_sub_exp_mul_fubini (1 : ℚ)
  rw [← PowerSeries.invOneSubPow_one_subst_exp (1 : ℚ)] at hinv
  have hmul := congrArg
    ((PowerSeries.invOneSubPow ℚ 1).val.subst (PowerSeries.C (1 : ℚ) * (PowerSeries.exp ℚ - 1)) *
      ·) heq
  rw [← mul_assoc, mul_comm _ (1 - PowerSeries.C (1 : ℚ) * (PowerSeries.exp ℚ - 1)), hinv,
    one_mul, mul_comm, powerSeries_mixedFubiniPoly_mul] at hmul
  simp_rw [mixedFubiniPoly_one] at hmul
  have hcoeff := congrArg (PowerSeries.coeff 3) hmul
  simp only [PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply, h19, h13] at hcoeff
  norm_num at hcoeff

/-- Formal EGF for mixed Fubini numbers $\mathcal{MF}_{n,m}$. -/
theorem powerSeries_mixedFubini (m : ℕ) :
    PowerSeries.stirlingSecondPow R m *
        (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n m : R) := by
  simpa [mixedFubiniPoly_one] using powerSeries_mixedFubiniPoly_mul (R := R) m 1

/-- Cleared EGF for mixed Fubini numbers $(2 - e^X) \mathcal{MF}_m(X) = \frac{(e^X - 1)^m}{m!}$. -/
theorem powerSeries_two_sub_exp_mul_mixedFubini (m : ℕ) :
    (2 - PowerSeries.exp R) *
        (PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n m : R)) =
      PowerSeries.stirlingSecondPow R m := by
  rw [two_sub_exp_eq_one_sub]
  simpa [mixedFubiniPoly_one] using powerSeries_one_sub_mul_mixedFubiniPoly (R := R) m 1

/-- Formal EGF for total mixed Fubini numbers $\mathcal{MF}_n^{\mathrm{tot}}$. -/
theorem powerSeries_totalMixedFubini :
    (PowerSeries.exp R).subst (PowerSeries.exp R - 1) *
        (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (totalMixedFubini n : R) := by
  let S : R⟦X⟧ := (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1)
  ext n
  have htruncate : ∀ l ≤ n,
      PowerSeries.coeff l ((PowerSeries.exp R).subst (PowerSeries.exp R - 1)) =
        PowerSeries.coeff l (∑ m ∈ Finset.range (n + 1), PowerSeries.stirlingSecondPow R m) := by
    intro l hl
    rw [powerSeries_bell, PowerSeries.coeff_mk, map_sum, Finset.sum_congr rfl fun m _ ↦
      PowerSeries.coeff_stirlingSecondPow (R := R) m l, Nat.bell_eq_sum_stirlingSecond,
      Nat.cast_sum, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun m hm hml ↦ ?_).trans
      ?_
    · simp only [Finset.mem_range, not_lt] at hm hml
      simp [Nat.stirlingSecond_eq_zero_of_lt hml]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      exact congrArg (algebraMap ℚ R) (by ring)
  rw [PowerSeries.coeff_mul]
  have hsum_eq : ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 ((PowerSeries.exp R).subst (PowerSeries.exp R - 1)) *
        PowerSeries.coeff p.2 S =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (∑ m ∈ Finset.range (n + 1), PowerSeries.stirlingSecondPow R m) *
          PowerSeries.coeff p.2 S := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [htruncate p.1 ((Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_right p.1 p.2)]
  rw [hsum_eq, ← PowerSeries.coeff_mul, Finset.sum_mul, map_sum]
  dsimp only [S]
  simp_rw [powerSeries_mixedFubini, PowerSeries.coeff_mk]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← totalMixedFubini_def]

/-- Separation of $\mathcal{MF}_n^{\mathrm{tot}}$ from $(3 - 2 e^X)^{-1}$ (`rem:MF-global`):
$\mathcal{MF}_2^{\mathrm{tot}} = 7 \neq 10 = F_2(2)$. -/
theorem powerSeries_totalMixedFubini_ne_inv_three_sub_two_exp :
    (3 - 2 * PowerSeries.exp ℚ) *
        (PowerSeries.mk fun n ↦
          algebraMap ℚ ℚ (1 / (n.factorial : ℚ)) * (totalMixedFubini n : ℚ)) ≠ 1 := by
  intro heq
  have hinv := PowerSeries.one_sub_exp_mul_fubini (2 : ℚ)
  rw [show (1 : ℚ⟦X⟧) - PowerSeries.C (2 : ℚ) * (PowerSeries.exp ℚ - 1) =
    3 - 2 * PowerSeries.exp ℚ by
      have h2 : PowerSeries.C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat _ 2
      rw [h2]; ring] at hinv
  have hmul := congrArg (fun p ↦
    (PowerSeries.mk fun n ↦ algebraMap ℚ ℚ (1 / (n.factorial : ℚ)) * fubiniPoly (2 : ℚ) n) * p)
    heq
  rw [← mul_assoc, mul_comm _ (3 - 2 * PowerSeries.exp ℚ), hinv, one_mul, mul_one] at hmul
  have hcoeff := congrArg (PowerSeries.coeff 2) hmul
  have h7 : totalMixedFubini 2 = 7 := totalMixedFubini_two_ne_ten.1
  have h10 : fubiniPoly (2 : ℚ) 2 = 10 := by rw [fubiniPoly_two]; norm_num
  simp only [PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply, h7, h10] at hcoeff
  norm_num at hcoeff

end FormalPowerSeries

/-! ### 3. Analytic `HasSum` exponential generating functions over `ℂ` and `ℝ` -/

section AnalyticEGF

private lemma hasSum_of_powerSeries_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f g h : 𝕜⟦X⟧} {z a b : 𝕜}
    (hfg : f * g = h)
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * z ^ n) a)
    (hfn : Summable fun n ↦ ‖PowerSeries.coeff n f * z ^ n‖)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * z ^ n) b)
    (hgn : Summable fun n ↦ ‖PowerSeries.coeff n g * z ^ n‖) :
    HasSum (fun n ↦ PowerSeries.coeff n h * z ^ n) (a * b) := by
  have hmul := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [← hfg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k f * PowerSeries.coeff l g),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  symm
  calc
    PowerSeries.coeff k f * z ^ k * (PowerSeries.coeff (n - k) g * z ^ (n - k))
      = PowerSeries.coeff k f * PowerSeries.coeff (n - k) g * (z ^ k * z ^ (n - k)) := by ring
    _ = PowerSeries.coeff k f * PowerSeries.coeff (n - k) g * z ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]

private lemma real_hasSum_of_complex_nat {a : ℕ → ℕ} {t L : ℝ} {zL : ℂ}
    (hC : HasSum (fun n : ℕ ↦ (a n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ)) zL)
    (hzL : zL = (L : ℂ)) :
    HasSum (fun n : ℕ ↦ (a n : ℝ) * t ^ n / (n.factorial : ℝ)) L := by
  refine ((Complex.hasSum_re hC).congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (a n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((a n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  · rw [hzL, Complex.ofReal_re]

private lemma complex_norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have hC := Complex.hasSum_stirlingSecond_div_factorial 1 z
  have hR := Real.hasSum_stirlingSecond_div_factorial 1 ‖z‖
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hC hR
  calc
    ‖Complex.exp z - 1‖
      = ‖∑' n : ℕ, (n.stirlingSecond 1 : ℂ) * z ^ n / (n.factorial : ℂ)‖ := by rw [hC.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(n.stirlingSecond 1 : ℂ) * z ^ n / (n.factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hC.summable.norm
    _ = Real.exp ‖z‖ - 1 := by
        rw [← hR.tsum_eq]
        exact tsum_congr fun n ↦ by simp

private lemma complex_hasSum_pow_div_factorial (w : ℂ) :
    HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℂ)) (Complex.exp w) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h.congr_fun fun k ↦ by rw [smul_eq_mul, div_eq_inv_mul]

private lemma real_hasSum_pow_div_factorial (w : ℝ) :
    HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℝ)) (Real.exp w) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) w
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun k ↦ by rw [smul_eq_mul, div_eq_inv_mul]

private lemma real_exp_norm_sub_one_lt_one_of_lt_log_two {r : ℝ} (hr : r < Real.log 2) :
    Real.exp r - 1 < 1 := by
  have hexp : Real.exp r < Real.exp (Real.log 2) := Real.exp_strictMono hr
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  linarith

/-- Convergent complex EGF for mixed Stirling numbers $\mathcal{S}(n; (m, 1^k))$. -/
theorem complex_hasSum_mixedStirlingSecond_div_factorial (m k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (mixedStirlingSecond n m k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - 1) ^ (m + k) / (m.factorial : ℂ)) := by
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmk0 : ((m + k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
  have h := (Complex.hasSum_stirlingSecond_div_factorial (m + k) z).mul_left
    (((m + k).factorial : ℂ) / (m.factorial : ℂ))
  refine (h.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (by field_simp [hm0, hmk0]))
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac : (m.factorial : ℂ) * (mixedStirlingSecond n m k : ℂ) =
      ((m + k).factorial : ℂ) * (n.stirlingSecond (m + k) : ℂ) := by
    exact_mod_cast factorial_mul_mixedStirlingSecond n m k
  field_simp [hm0, hn0]
  calc
    (mixedStirlingSecond n m k : ℂ) * z ^ n * (m.factorial : ℂ)
      = z ^ n * ((m.factorial : ℂ) * (mixedStirlingSecond n m k : ℂ)) := by ring
    _ = z ^ n * ((m + k).factorial : ℂ) * (n.stirlingSecond (m + k) : ℂ) := by rw [hfac]; ring

/-- Convergent real EGF for mixed Stirling numbers $\mathcal{S}(n; (m, 1^k))$. -/
theorem real_hasSum_mixedStirlingSecond_div_factorial (m k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (mixedStirlingSecond n m k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ (m + k) / (m.factorial : ℝ)) :=
  real_hasSum_of_complex_nat (complex_hasSum_mixedStirlingSecond_div_factorial m k (t : ℂ))
    (by simp [Complex.ofReal_exp])

/-- Convergent complex EGF for Touchard polynomials $\sum_{n=0}^{\infty} T_n(x) \frac{z^n}{n!}$. -/
theorem complex_hasSum_touchardBellPoly_div_factorial (x z : ℂ) :
    HasSum (fun n : ℕ ↦ Combinatorics.touchardBellPoly n x * z ^ n / (n.factorial : ℂ))
      (Complex.exp (x * (Complex.exp z - 1))) := by
  let b : ℕ × ℕ → ℂ := fun p ↦
    (p.2.stirlingSecond p.1 : ℂ) * x ^ p.1 * z ^ p.2 / (p.2.factorial : ℂ)
  have hk (j : ℕ) : HasSum (fun n : ℕ ↦ b (j, n))
      ((x * (Complex.exp z - 1)) ^ j / (j.factorial : ℂ)) := by
    have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    refine (((Complex.hasSum_stirlingSecond_div_factorial j z).mul_left (x ^ j)).congr_fun
      fun n ↦ by dsimp [b]; ring).trans_eq (congrArg nhds (by rw [mul_pow]; field_simp [hj0]))
  have hk_norm (j : ℕ) : HasSum (fun n : ℕ ↦ ‖b (j, n)‖)
      ((‖x‖ * (Real.exp ‖z‖ - 1)) ^ j / (j.factorial : ℝ)) := by
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    refine (((Real.hasSum_stirlingSecond_div_factorial j ‖z‖).mul_left (‖x‖ ^ j)).congr_fun
      fun n ↦ ?_).trans_eq (congrArg nhds (by rw [mul_pow]; field_simp [hj0]))
    simp only [b, norm_div, norm_mul, norm_pow, Complex.norm_natCast]; ring
  have houter := (real_hasSum_pow_div_factorial (‖x‖ * (Real.exp ‖z‖ - 1))).summable
  have hb : Summable b := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun j ↦ (hk_norm j).summable, houter.congr fun j ↦ (hk_norm j).tsum_eq.symm⟩).of_norm
  have hS_eq : ∑' p, b p = Complex.exp (x * (Complex.exp z - 1)) :=
    (hb.hasSum.prod_fiberwise hk).unique
      (complex_hasSum_pow_div_factorial (x * (Complex.exp z - 1)))
  rw [← hS_eq]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hb.hasSum).prod_fiberwise fun n ↦ ?_
  rw [Combinatorics.touchardBellPoly_def, Finset.sum_mul, Finset.sum_div]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  have hlt : n < j := by simp only [Finset.mem_range, not_lt] at hj; omega
  dsimp [b]
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_div]

/-- Convergent complex EGF for general mixed Bell numbers $\mathcal{GB}_n^{(k)}$. -/
theorem complex_hasSum_generalMixedBell_div_factorial (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (generalMixedBell n k : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp ((k : ℂ) * (Complex.exp z - 1))) := by
  simpa [generalMixedBell_eq_touchardBellPoly] using
    complex_hasSum_touchardBellPoly_div_factorial (k : ℂ) z

/-- Convergent real EGF for general mixed Bell numbers $\mathcal{GB}_n^{(k)}$. -/
theorem real_hasSum_generalMixedBell_div_factorial (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (generalMixedBell n k : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp ((k : ℝ) * (Real.exp t - 1))) := by
  simpa [generalMixedBell_eq_touchardBellPoly] using
    Real.hasSum_touchardBellPoly_div_factorial (k : ℝ) t

/-- Convergent complex bivariate EGF for extended order-`k` mixed Bell polynomials. -/
theorem complex_hasSum_extMixedBellPoly_div_factorial (k : ℕ) (y z : ℂ) :
    HasSum (fun n : ℕ ↦ extMixedBellPoly n k y * z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - 1) ^ k * Complex.exp (y * (Complex.exp z - 1))) := by
  have hf : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n ((PowerSeries.exp ℂ - 1) ^ k) * z ^ n) ((Complex.exp z - 1) ^ k) := by
    refine ((complex_hasSum_mixedStirlingSecond_div_factorial 0 k z).congr_fun fun n ↦ ?_).trans_eq
      (by simp)
    have h0 := powerSeries_mixedStirlingSecond (R := ℂ) 0 k
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul, zero_add] at h0
    rw [h0, PowerSeries.coeff_mk, eq_ratCast, mixedStirlingSecond_zero_middle]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.cast_mul]; ring
  have hfn : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n ((PowerSeries.exp ℂ - 1) ^ k) * z ^ n‖ := by
    refine (real_hasSum_mixedStirlingSecond_div_factorial 0 k ‖z‖).summable.congr fun n ↦ ?_
    have h0 := powerSeries_mixedStirlingSecond (R := ℂ) 0 k
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul, zero_add] at h0
    rw [h0, PowerSeries.coeff_mk, eq_ratCast]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, norm_mul, norm_div, norm_one,
      Complex.norm_natCast, norm_pow]; ring
  have hg : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.C y * (PowerSeries.exp ℂ - 1))) *
        z ^ n) (Complex.exp (y * (Complex.exp z - 1))) := by
    refine (complex_hasSum_touchardBellPoly_div_factorial y z).congr_fun fun n ↦ ?_
    rw [powerSeries_touchardBellPoly, PowerSeries.coeff_mk, eq_ratCast]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring
  have hgn : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.C y * (PowerSeries.exp ℂ - 1))) *
        z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.hasSum_touchardBellPoly_div_factorial ‖y‖ ‖z‖).summable
    rw [powerSeries_touchardBellPoly, PowerSeries.coeff_mk, eq_ratCast]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, norm_mul, norm_div, norm_one,
      Complex.norm_natCast, norm_pow]
    have hbd : ‖Combinatorics.touchardBellPoly n y‖ ≤ Combinatorics.touchardBellPoly n ‖y‖ := by
      rw [Combinatorics.touchardBellPoly_def, Combinatorics.touchardBellPoly_def]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by simp [norm_pow])
    calc
      1 / (n.factorial : ℝ) * ‖Combinatorics.touchardBellPoly n y‖ * ‖z‖ ^ n
        ≤ 1 / (n.factorial : ℝ) * Combinatorics.touchardBellPoly n ‖y‖ * ‖z‖ ^ n := by gcongr
      _ = Combinatorics.touchardBellPoly n ‖y‖ * ‖z‖ ^ n / (n.factorial : ℝ) := by ring
  refine (hasSum_of_powerSeries_mul (powerSeries_extMixedBellOrder (R := ℂ) k y) hf hfn hg
    hgn).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_mk, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring

/-- Convergent real bivariate EGF for extended order-`k` mixed Bell polynomials. -/
theorem real_hasSum_extMixedBellPoly_div_factorial (k : ℕ) (y t : ℝ) :
    HasSum (fun n : ℕ ↦ extMixedBellPoly n k y * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ k * Real.exp (y * (Real.exp t - 1))) := by
  have hC := Complex.hasSum_re (complex_hasSum_extMixedBellPoly_div_factorial k (y : ℂ) (t : ℂ))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hmap := map_extMixedBellPoly Complex.ofRealHom n k y
    change ((extMixedBellPoly n k y : ℝ) : ℂ) = extMixedBellPoly n k (y : ℂ) at hmap
    have hterm : extMixedBellPoly n k (y : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        ((extMixedBellPoly n k y * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← hmap]; push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  · rw [show (Complex.exp (t : ℂ) - 1) ^ k * Complex.exp ((y : ℂ) * (Complex.exp (t : ℂ) - 1)) =
        (((Real.exp t - 1) ^ k * Real.exp (y * (Real.exp t - 1)) : ℝ) : ℂ) by
      simp [Complex.ofReal_exp], Complex.ofReal_re]

/-- Convergent complex EGF for order-`k` mixed Bell numbers $\mathcal{MB}_{n,k}$. -/
theorem complex_hasSum_mixedBellOrder_div_factorial (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (mixedBellOrder n k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - 1) ^ k * (Complex.exp (Complex.exp z - 1) - 1)) := by
  have h1 := complex_hasSum_extMixedBellPoly_div_factorial k 1 z
  have h0 := complex_hasSum_mixedStirlingSecond_div_factorial 0 k z
  simp only [extMixedBellPoly_one, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
    one_mul, mixedStirlingSecond_zero_middle] at h1 h0
  refine ((h1.sub h0).congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (by ring))
  have hadd : (mixedBellOrder n k : ℂ) + (k.factorial * n.stirlingSecond k : ℂ) =
      (extMixedBellOrder n k : ℂ) := by
    exact_mod_cast mixedBellOrder_add_factorial_mul_stirlingSecond n k
  rw [← hadd]; push_cast; ring

/-- Convergent real EGF for order-`k` mixed Bell numbers $\mathcal{MB}_{n,k}$. -/
theorem real_hasSum_mixedBellOrder_div_factorial (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (mixedBellOrder n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ k * (Real.exp (Real.exp t - 1) - 1)) :=
  real_hasSum_of_complex_nat (complex_hasSum_mixedBellOrder_div_factorial k (t : ℂ))
    (by simp [Complex.ofReal_exp])

/-- Convergent complex EGF for classical Fubini polynomials whenever
`‖x‖ * (Real.exp ‖z‖ - 1) < 1`. -/
theorem complex_hasSum_fubiniPoly {x z : ℂ} (hxz : ‖x‖ * (Real.exp ‖z‖ - 1) < 1) :
    HasSum (fun n : ℕ ↦ fubiniPoly x n * (z ^ n / (n.factorial : ℂ)))
      ((1 - x * (Complex.exp z - 1))⁻¹) := by
  let u : ℂ := x * (Complex.exp z - 1)
  have hu_lt : ‖u‖ < 1 := lt_of_le_of_lt (by
    rw [show ‖u‖ = ‖x‖ * ‖Complex.exp z - 1‖ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_left (complex_norm_exp_sub_one_le z) (norm_nonneg x)) hxz
  let f : ℕ × ℕ → ℂ := fun p ↦
    (p.1.factorial : ℂ) * x ^ p.1 * ((p.2.stirlingSecond p.1 : ℂ) * z ^ p.2 / (p.2.factorial : ℂ))
  let g : ℕ × ℕ → ℝ := fun p ↦
    (p.1.factorial : ℝ) * ‖x‖ ^ p.1 *
      ((p.2.stirlingSecond p.1 : ℝ) * ‖z‖ ^ p.2 / (p.2.factorial : ℝ))
  have hf_col (k : ℕ) : HasSum (fun n : ℕ ↦ f (k, n)) (u ^ k) := by
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (((Complex.hasSum_stirlingSecond_div_factorial k z).mul_left
      ((k.factorial : ℂ) * x ^ k)).congr_fun fun _ ↦ rfl).trans_eq
      (congrArg nhds (by rw [mul_pow]; field_simp [hk0]))
  have hg_col (k : ℕ) : HasSum (fun n : ℕ ↦ g (k, n)) ((‖x‖ * (Real.exp ‖z‖ - 1)) ^ k) := by
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (((Real.hasSum_stirlingSecond_div_factorial k ‖z‖).mul_left
      ((k.factorial : ℝ) * ‖x‖ ^ k)).congr_fun fun _ ↦ rfl).trans_eq
      (congrArg nhds (by rw [mul_pow]; field_simp [hk0]))
  have hg_outer := (hasSum_geometric_of_lt_one
    (mul_nonneg (norm_nonneg x) (sub_nonneg.mpr (Real.one_le_exp (norm_nonneg z)))) hxz).summable
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg fun p ↦ by dsimp [g]; positivity).mpr
      ⟨fun k ↦ (hg_col k).summable, hg_outer.congr fun k ↦ (hg_col k).tsum_eq.symm⟩
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum fun p ↦ by
    dsimp only [f, g]; simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]; exact le_rfl
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n)) ((1 - u)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hu_lt).congr_fun fun k ↦ (hf_col k).tsum_eq
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) = fubiniPoly x n * (z ^ n / (n.factorial : ℂ)) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [fubiniPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk; dsimp only [f]
      rw [Nat.stirlingSecond_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_div, mul_zero]
  have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have hprod := hf_sum.prod_symm.prod.hasSum
  simp only [Prod.swap_prod_mk] at hprod
  rw [hcomm, hf_outer.tsum_eq] at hprod
  exact hprod.congr_fun fun n ↦ (hrow n).symm

private lemma complex_hasSum_bell_pair (z : ℂ) :
    HasSum (fun n : ℕ ↦
        PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.exp ℂ - 1)) * z ^ n)
        (Complex.exp (Complex.exp z - 1)) ∧
      Summable (fun n : ℕ ↦
        ‖PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.exp ℂ - 1)) * z ^ n‖) := by
  refine ⟨?_, ?_⟩
  · simpa [powerSeries_bell, div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm,
      generalMixedBell_one_right] using complex_hasSum_generalMixedBell_div_factorial 1 z
  · refine (Real.hasSum_touchardBellPoly_div_factorial 1 ‖z‖).summable.congr fun n ↦ ?_
    rw [powerSeries_bell, PowerSeries.coeff_mk, eq_ratCast, Combinatorics.touchardBellPoly_one]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, norm_mul, norm_div, norm_one,
      Complex.norm_natCast, norm_pow]; ring

private lemma complex_hasSum_orderedBell_pair {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦
        PowerSeries.coeff n ((PowerSeries.invOneSubPow ℂ 1).val.subst (PowerSeries.exp ℂ - 1)) *
          z ^ n) ((2 - Complex.exp z)⁻¹) ∧
      Summable (fun n : ℕ ↦
        ‖PowerSeries.coeff n ((PowerSeries.invOneSubPow ℂ 1).val.subst (PowerSeries.exp ℂ - 1)) *
          z ^ n‖) := by
  have h1 : ‖(1 : ℂ)‖ * (Real.exp ‖z‖ - 1) < 1 := by
    simpa using real_exp_norm_sub_one_lt_one_of_lt_log_two hz
  refine ⟨?_, ?_⟩
  · have hF := complex_hasSum_fubiniPoly h1
    rw [show (1 : ℂ) - 1 * (Complex.exp z - 1) = 2 - Complex.exp z by ring] at hF
    refine hF.congr_fun fun n ↦ ?_
    rw [powerSeries_orderedBell, PowerSeries.coeff_mk, eq_ratCast, fubiniPoly_one_right]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring
  · have hR := (Real.hasSum_fubiniPoly (x := (1 : ℝ)) (t := ‖z‖)
      (by simpa [abs_of_nonneg (norm_nonneg z)] using h1)).summable
    refine hR.congr fun n ↦ ?_
    rw [powerSeries_orderedBell, PowerSeries.coeff_mk, eq_ratCast, fubiniPoly_one_right]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, norm_mul, norm_div, norm_one,
      Complex.norm_natCast, norm_pow]; ring

/-- Convergent complex EGF for mixed Fubini numbers on `‖z‖ < Real.log 2`. -/
theorem complex_hasSum_mixedFubini_div_factorial (m : ℕ) {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ (mixedFubini n m : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - 1) ^ m / ((m.factorial : ℂ) * (2 - Complex.exp z))) := by
  have hf : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.stirlingSecondPow ℂ m) * z ^ n)
      ((Complex.exp z - 1) ^ m / (m.factorial : ℂ)) := by
    simpa [PowerSeries.coeff_stirlingSecondPow, div_eq_inv_mul, mul_assoc, mul_left_comm,
      mul_comm] using Complex.hasSum_stirlingSecond_div_factorial m z
  have hfn : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.stirlingSecondPow ℂ m) * z ^ n‖ := by
    refine (Real.hasSum_stirlingSecond_div_factorial m ‖z‖).summable.congr fun n ↦ ?_
    rw [PowerSeries.coeff_stirlingSecondPow, eq_ratCast]
    simp only [Rat.cast_div, Rat.cast_natCast, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    ring
  obtain ⟨hg, hgn⟩ := complex_hasSum_orderedBell_pair hz
  have hmul := hasSum_of_powerSeries_mul (powerSeries_mixedFubini (R := ℂ) m) hf hfn hg hgn
  refine (hmul.congr_fun fun n ↦ ?_).trans_eq
    (congrArg nhds (by rw [div_mul_eq_div_mul_one_div, inv_eq_one_div, mul_one_div]))
  rw [PowerSeries.coeff_mk, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring

/-- Convergent real EGF for mixed Fubini numbers on `|t| < Real.log 2`. -/
theorem real_hasSum_mixedFubini_div_factorial (m : ℕ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (mixedFubini n m : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ m / ((m.factorial : ℝ) * (2 - Real.exp t))) :=
  real_hasSum_of_complex_nat
    (complex_hasSum_mixedFubini_div_factorial m (by simpa using ht : ‖(t : ℂ)‖ < Real.log 2))
    (by simp [Complex.ofReal_exp])

/-- Convergent complex EGF for total mixed Bell numbers $\mathcal{TB}_n$ on `‖z‖ < Real.log 2`. -/
theorem complex_hasSum_totalMixedBell_div_factorial {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ (totalMixedBell n : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Complex.exp (Complex.exp z - 1) - 1) * ((Complex.exp z - 1) / (2 - Complex.exp z))) := by
  obtain ⟨hf0, hfn0⟩ := complex_hasSum_bell_pair z
  obtain ⟨hg0, hgn0⟩ := complex_hasSum_orderedBell_pair hz
  have hsub_coeff (F : ℂ⟦X⟧) (n : ℕ) :
      PowerSeries.coeff n (F - 1) * z ^ n =
        PowerSeries.coeff n F * z ^ n - if n = 0 then (1 : ℂ) else 0 := by
    rw [map_sub, sub_mul, PowerSeries.coeff_one]
    split_ifs with hn0 <;> simp [hn0]
  have hf : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.exp ℂ - 1) - 1) * z ^ n)
      (Complex.exp (Complex.exp z - 1) - 1) :=
    (hf0.sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun n ↦ hsub_coeff _ n
  have hfn : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.exp ℂ - 1) - 1) * z ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [hsub_coeff]; exact (norm_sub_le _ _).trans (by split_ifs <;> simp))
      (hfn0.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable)
  have hne : 2 - Complex.exp z ≠ 0 := by
    have hnorm : ‖Complex.exp z - 1‖ < 1 :=
      (complex_norm_exp_sub_one_le z).trans_lt (real_exp_norm_sub_one_lt_one_of_lt_log_two hz)
    intro heq0
    have : Complex.exp z - 1 = 1 := by linear_combination -heq0
    rw [this, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hg : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n
        ((PowerSeries.invOneSubPow ℂ 1).val.subst (PowerSeries.exp ℂ - 1) - 1) * z ^ n)
      ((Complex.exp z - 1) / (2 - Complex.exp z)) := by
    refine ((hg0.sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun n ↦ ?_).trans_eq
      (congrArg nhds (by field_simp [hne]; ring))
    rw [hsub_coeff]
  have hgn : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n
        ((PowerSeries.invOneSubPow ℂ 1).val.subst (PowerSeries.exp ℂ - 1) - 1) * z ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [hsub_coeff]; exact (norm_sub_le _ _).trans (by split_ifs <;> simp))
      (hgn0.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable)
  have hmul := hasSum_of_powerSeries_mul (powerSeries_totalMixedBell_eq_sub_one (R := ℂ))
    hf hfn hg hgn
  refine hmul.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_mk, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring

/-- Convergent real EGF for total mixed Bell numbers $\mathcal{TB}_n$ on `|t| < Real.log 2`. -/
theorem real_hasSum_totalMixedBell_div_factorial {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (totalMixedBell n : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp (Real.exp t - 1) - 1) * ((Real.exp t - 1) / (2 - Real.exp t))) :=
  real_hasSum_of_complex_nat
    (complex_hasSum_totalMixedBell_div_factorial (by simpa using ht : ‖(t : ℂ)‖ < Real.log 2))
    (by simp [Complex.ofReal_exp])

/-- Convergent complex EGF for total mixed Fubini numbers on `‖z‖ < Real.log 2`. -/
theorem complex_hasSum_totalMixedFubini_div_factorial {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ (totalMixedFubini n : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.exp z - 1) / (2 - Complex.exp z)) := by
  obtain ⟨hf, hfn⟩ := complex_hasSum_bell_pair z
  obtain ⟨hg, hgn⟩ := complex_hasSum_orderedBell_pair hz
  have hmul := hasSum_of_powerSeries_mul (powerSeries_totalMixedFubini (R := ℂ)) hf hfn hg hgn
  refine (hmul.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (div_eq_mul_inv _ _).symm)
  rw [PowerSeries.coeff_mk, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring

/-- Convergent real EGF for total mixed Fubini numbers on `|t| < Real.log 2`. -/
theorem real_hasSum_totalMixedFubini_div_factorial {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (totalMixedFubini n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp t - 1) / (2 - Real.exp t)) :=
  real_hasSum_of_complex_nat
    (complex_hasSum_totalMixedFubini_div_factorial (by simpa using ht : ‖(t : ℂ)‖ < Real.log 2))
    (by simp [Complex.ofReal_exp])

end AnalyticEGF

/-! ### 4. Binomial convolutions and recurrence systems -/

private lemma coeff_mk_inv_factorial_mul (a b : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * a k) *
          (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * b k)) =
      (1 / (n.factorial : ℚ)) *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * a j * b (n - j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : ((n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hj0, hnj0, hn0]
  linear_combination -(a j * b (n - j)) * hch

private lemma sum_choose_eq_of_powerSeries_mul {a b c : ℕ → ℕ}
    (h : (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (a k : ℚ)) *
        (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (b k : ℚ)) =
      PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (c k : ℚ)) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), n.choose j * a j * b (n - j) = c n := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [coeff_mk_inv_factorial_mul, PowerSeries.coeff_mk] at hc
  have hn0 : (1 / (n.factorial : ℚ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hq : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (a j : ℚ) * (b (n - j) : ℚ) =
      (c n : ℚ) := mul_left_cancel₀ hn0 hc
  exact_mod_cast hq

private lemma derivative_mk_inv_factorial (a : ℕ → ℚ) :
    d⁄dX (PowerSeries.mk fun n ↦ (1 / (n.factorial : ℚ)) * a n) =
      PowerSeries.mk fun n ↦ (1 / (n.factorial : ℚ)) * a (n + 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Nat.factorial_succ]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn0, h1]

private lemma exp_rat_eq_mk :
    PowerSeries.exp ℚ = PowerSeries.mk fun n ↦ (1 / (n.factorial : ℚ)) * ((1 : ℕ) : ℚ) := by
  ext n; simp [PowerSeries.coeff_exp]

/-- Binomial-Bell convolution for extended order-`k` mixed Bell numbers. -/
theorem sum_choose_mul_stirlingSecond (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), n.choose j * (k.factorial * j.stirlingSecond k) * (n - j).bell =
      extMixedBellOrder n k := by
  refine sum_choose_eq_of_powerSeries_mul
    (a := fun j ↦ k.factorial * j.stirlingSecond k) (b := Nat.bell)
    (c := (extMixedBellOrder · k)) ?_ n
  have hA : (PowerSeries.exp ℚ - 1) ^ k =
      PowerSeries.mk fun j ↦
        (1 / (j.factorial : ℚ)) * ((k.factorial * j.stirlingSecond k : ℕ) : ℚ) := by
    simpa [mixedStirlingSecond_zero_middle] using powerSeries_mixedStirlingSecond (R := ℚ) 0 k
  have hB : (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (j.bell : ℚ) := by
    simpa using powerSeries_bell (R := ℚ)
  have hC : (PowerSeries.exp ℚ - 1) ^ k * (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (extMixedBellOrder j k : ℚ) := by
    simpa [extMixedBellPoly_one] using powerSeries_extMixedBellOrder (R := ℚ) k 1
  rw [← hA, ← hB, hC]

/-- Binomial convolution representation of $\mathcal{MB}_{n,k}$. -/
theorem mixedBellOrder_eq_sum_Ico (n k : ℕ) :
    mixedBellOrder n k =
      k.factorial * ∑ j ∈ Finset.Ico k n, n.choose j * j.stirlingSecond k * (n - j).bell := by
  by_cases hkn : k ≤ n
  · have hsplit : Finset.range (n + 1) = Finset.range k ∪ Finset.Ico k n ∪ {n} := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    have hd1 : Disjoint (Finset.range k) (Finset.Ico k n) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Finset.range k ∪ Finset.Ico k n) {n} :=
      Finset.disjoint_right.mpr fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj
        simp only [hj, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hsum := sum_choose_mul_stirlingSecond n k
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
      Nat.choose_self, one_mul, Nat.sub_self, Nat.bell_zero, mul_one] at hsum
    have hzero : ∑ j ∈ Finset.range k,
        n.choose j * (k.factorial * j.stirlingSecond k) * (n - j).bell = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero, mul_zero,
          zero_mul]
    rw [hzero, zero_add, ← mixedBellOrder_add_factorial_mul_stirlingSecond] at hsum
    have hmid : ∑ j ∈ Finset.Ico k n,
        n.choose j * (k.factorial * j.stirlingSecond k) * (n - j).bell =
        k.factorial * ∑ j ∈ Finset.Ico k n, n.choose j * j.stirlingSecond k * (n - j).bell := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    omega
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [mixedBellOrder_eq_zero_of_le hlt.le, Finset.Ico_eq_empty_of_le hlt.le, Finset.sum_empty,
      mul_zero]

/-- Binomial-Stirling representation of $D(n, k)$. -/
theorem distinguishedPartitionCount_eq_sum_Icc (n k : ℕ) :
    distinguishedPartitionCount n k =
      ∑ j ∈ Finset.Icc k n, n.choose j * j.stirlingSecond k * (n - j).bell := by
  by_cases hkn : k ≤ n
  · apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [← extMixedBellOrder_eq_factorial_mul_distinguished,
      ← mixedBellOrder_add_factorial_mul_stirlingSecond, mixedBellOrder_eq_sum_Ico, ← mul_add]
    congr 1
    have hsp : Finset.Icc k n = Finset.Ico k n ∪ {n} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    have hdj : Disjoint (Finset.Ico k n) {n} :=
      Finset.disjoint_right.mpr fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj; simp only [hj, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_union hdj, Finset.sum_singleton, Nat.choose_self, one_mul, Nat.sub_self,
      Nat.bell_zero, mul_one]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [distinguishedPartitionCount_eq_zero_of_lt hlt, Finset.Icc_eq_empty hlt.not_ge,
      Finset.sum_empty]

/-- Extended order-$1$ shift identity $\widehat{\mathcal{MB}}_{n,1} + B_n = B_{n+1}$. -/
theorem extMixedBellOrder_one_right (n : ℕ) : extMixedBellOrder n 1 + n.bell = (n + 1).bell := by
  rw [← sum_choose_mul_stirlingSecond n 1, Nat.bell_succ, ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_zero_succ, Nat.factorial_one, one_mul, mul_zero, zero_mul,
    Nat.choose_zero_right, tsub_zero, add_zero]
  refine congrArg (· + n.bell) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Nat.stirlingSecond_one_right, mul_one]

/-- Order-$1$ mixed Bell specialization $\mathcal{MB}_{n,1} = B_{n+1} - B_n - 1$ for `1 ≤ n`. -/
theorem mixedBellOrder_one_right {n : ℕ} (hn : 1 ≤ n) :
    mixedBellOrder n 1 = (n + 1).bell - n.bell - 1 := by
  have h1 := mixedBellOrder_add_factorial_mul_stirlingSecond n 1
  have h2 := extMixedBellOrder_one_right n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.stirlingSecond_one_right, Nat.factorial_one, mul_one] at h1
  omega

/-- Convolution of ordered Bell numbers and Bell numbers for $\mathcal{TB}_n$. -/
theorem totalMixedBell_eq_sum_Ico_orderedBell_mul_bell (n : ℕ) :
    totalMixedBell n =
      ∑ j ∈ Finset.Ico 1 n, n.choose j * Nat.orderedBell j * (n - j).bell := by
  let a : ℕ → ℕ := fun j ↦ if j = 0 then 0 else Nat.orderedBell j
  let b : ℕ → ℕ := fun j ↦ if j = 0 then 0 else j.bell
  have hsum : ∑ j ∈ Finset.range (n + 1), n.choose j * a j * b (n - j) = totalMixedBell n := by
    refine sum_choose_eq_of_powerSeries_mul (a := a) (b := b) (c := totalMixedBell) ?_ n
    have hA : (PowerSeries.invOneSubPow ℚ 1).val.subst (PowerSeries.exp ℚ - 1) - 1 =
        PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (a j : ℚ) := by
      ext j
      rw [map_sub, powerSeries_orderedBell]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
      cases j <;> simp [a]
    have hB : (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) - 1 =
        PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (b j : ℚ) := by
      ext j
      rw [map_sub, powerSeries_bell]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
      cases j <;> simp [b]
    rw [← hA, ← hB, mul_comm]
    simpa using powerSeries_totalMixedBell_eq_sub_one (R := ℚ)
  rw [← hsum]
  by_cases hn0 : n = 0
  · subst hn0; simp [a, b]
  · have hsp : Finset.range (n + 1) = insert 0 (Finset.Ico 1 n ∪ {n}) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_singleton]; omega
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 n ∪ {n} := by simp [Finset.mem_Ico, Ne.symm hn0]
    have hdj : Disjoint (Finset.Ico 1 n) {n} :=
      Finset.disjoint_right.mpr fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj; simp only [hj, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_insert h0mem, Finset.sum_union hdj, Finset.sum_singleton]
    simp only [a, b, ↓reduceIte, mul_zero, zero_mul, tsub_self, zero_add, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    simp [show j ≠ 0 by omega, show n - j ≠ 0 by omega]

/-- Recurrence for general mixed Bell numbers $\mathcal{GB}_{n+1}^{(k)}$. -/
theorem generalMixedBell_succ (n k : ℕ) :
    generalMixedBell (n + 1) k =
      k * ∑ j ∈ Finset.range (n + 1), n.choose j * generalMixedBell j k := by
  have h := Combinatorics.touchardBellPoly_succ (R := ℕ) n k
  simp only [← generalMixedBell_def] at h
  rw [h, ← Finset.sum_range_reflect (fun j ↦ n.choose j * generalMixedBell j k) (n + 1)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.choose_symm hjn, Nat.cast_id]

private lemma derivative_subst_exp_exp_sub_one :
    d⁄dX ((PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) : ℚ⟦X⟧) =
      PowerSeries.exp ℚ * (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
  rw [powerSeries_bell (R := ℚ)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [derivative_mk_inv_factorial, exp_rat_eq_mk]
  ext m
  rw [coeff_mk_inv_factorial_mul, PowerSeries.coeff_mk]
  congr 1
  have hm : ∑ j ∈ Finset.range (m + 1), m.choose j * 1 * (m - j).bell = (m + 1).bell := by
    simpa [mul_one, ← Nat.range_succ_eq_Iic] using (Nat.bell_succ m).symm
  exact_mod_cast hm.symm

/-- Recurrence for order-`k` mixed Bell numbers $\mathcal{MB}_{n+1,k}$. -/
theorem mixedBellOrder_succ (n k : ℕ) :
    mixedBellOrder (n + 1) k =
      ∑ j ∈ Finset.range (n + 1),
        n.choose j * (k * mixedBellOrder j (k - 1) + mixedBellOrder j k +
          k.factorial * j.stirlingSecond k) := by
  let Φ : ℕ → ℚ⟦X⟧ := fun r ↦
    PowerSeries.mk fun m ↦ (1 / (m.factorial : ℚ)) * (mixedBellOrder m r : ℚ)
  have hΦ : ∀ r : ℕ, Φ r =
      (PowerSeries.exp ℚ - 1) ^ r * ((PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) - 1) :=
    fun r ↦ by simpa [Φ] using (powerSeries_mixedBellOrder (R := ℚ) r).symm
  have hderiv_sub :
      d⁄dX ((PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) - 1 : ℚ⟦X⟧) =
        PowerSeries.exp ℚ * (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
    rw [map_sub, PowerSeries.derivative_one, sub_zero, derivative_subst_exp_exp_sub_one]
  have hderiv_exp_sub : d⁄dX (PowerSeries.exp ℚ - 1 : ℚ⟦X⟧) = PowerSeries.exp ℚ := by
    rw [map_sub, PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_exp]
  have hdiff : d⁄dX (Φ k) =
      (PowerSeries.C (k : ℚ) * Φ (k - 1) + Φ k + (PowerSeries.exp ℚ - 1) ^ k) *
        PowerSeries.exp ℚ := by
    cases k with
    | zero =>
      simp only [hΦ, pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add, hderiv_sub]
      ring
    | succ k' =>
      rw [hΦ (k' + 1), PowerSeries.derivative.leibniz, PowerSeries.derivative_pow,
        hderiv_exp_sub, hderiv_sub, Nat.add_sub_cancel]
      simp only [hΦ, smul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← map_natCast (PowerSeries.C (R := ℚ))]
      ring
  have hRHS_eq : PowerSeries.C (k : ℚ) * Φ (k - 1) + Φ k + (PowerSeries.exp ℚ - 1) ^ k =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) *
        ((k * mixedBellOrder j (k - 1) + mixedBellOrder j k +
          k.factorial * j.stirlingSecond k : ℕ) : ℚ) := by
    have hpow : (PowerSeries.exp ℚ - 1 : ℚ⟦X⟧) ^ k =
        PowerSeries.mk fun j ↦
          (1 / (j.factorial : ℚ)) * ((k.factorial * j.stirlingSecond k : ℕ) : ℚ) := by
      simpa [mixedStirlingSecond_zero_middle] using powerSeries_mixedStirlingSecond (R := ℚ) 0 k
    ext j
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Φ, hpow]
    push_cast; ring
  rw [derivative_mk_inv_factorial, hRHS_eq, exp_rat_eq_mk] at hdiff
  simpa [mul_one] using (sum_choose_eq_of_powerSeries_mul hdiff.symm n).symm

/-- Recurrence for extended order-`k` mixed Bell numbers $\widehat{\mathcal{MB}}_{n+1,k}$. -/
theorem extMixedBellOrder_succ (n k : ℕ) :
    extMixedBellOrder (n + 1) k =
      ∑ j ∈ Finset.range (n + 1),
        n.choose j * (k * extMixedBellOrder j (k - 1) + extMixedBellOrder j k) := by
  let Ψ : ℕ → ℚ⟦X⟧ := fun r ↦
    PowerSeries.mk fun m ↦ (1 / (m.factorial : ℚ)) * (extMixedBellOrder m r : ℚ)
  have hΨ : ∀ r : ℕ, Ψ r =
      (PowerSeries.exp ℚ - 1) ^ r * (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) :=
    fun r ↦ by
      simpa [Ψ, extMixedBellPoly_one] using (powerSeries_extMixedBellOrder (R := ℚ) r 1).symm
  have hderiv_exp_sub : d⁄dX (PowerSeries.exp ℚ - 1 : ℚ⟦X⟧) = PowerSeries.exp ℚ := by
    rw [map_sub, PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_exp]
  have hdiff : d⁄dX (Ψ k) =
      (PowerSeries.C (k : ℚ) * Ψ (k - 1) + Ψ k) * PowerSeries.exp ℚ := by
    cases k with
    | zero =>
      simp only [hΨ, pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add,
        derivative_subst_exp_exp_sub_one, mul_comm]
    | succ k' =>
      rw [hΨ (k' + 1), PowerSeries.derivative.leibniz, PowerSeries.derivative_pow,
        hderiv_exp_sub, derivative_subst_exp_exp_sub_one, Nat.add_sub_cancel]
      simp only [hΨ, smul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← map_natCast (PowerSeries.C (R := ℚ))]
      ring
  have hRHS_eq : PowerSeries.C (k : ℚ) * Ψ (k - 1) + Ψ k =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) *
        ((k * extMixedBellOrder j (k - 1) + extMixedBellOrder j k : ℕ) : ℚ) := by
    ext j
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Ψ]
    push_cast; ring
  rw [derivative_mk_inv_factorial, hRHS_eq, exp_rat_eq_mk] at hdiff
  simpa [mul_one] using (sum_choose_eq_of_powerSeries_mul hdiff.symm n).symm

/-- Recurrence for total mixed Bell numbers $\mathcal{TB}_{n+1}$. -/
theorem totalMixedBell_succ (n : ℕ) :
    totalMixedBell (n + 1) =
      ∑ j ∈ Finset.Icc 1 n, (n + 1).choose j * Nat.orderedBell j * (n + 1 - j).bell := by
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  simpa [hIco] using totalMixedBell_eq_sum_Ico_orderedBell_mul_bell (n + 1)

/-- Binomial-Stirling-Fubini convolution for mixed Fubini numbers $\mathcal{MF}_{n,m}$. -/
theorem mixedFubini_eq_sum_choose_stirlingSecond_orderedBell (n m : ℕ) :
    mixedFubini n m =
      ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond m * Nat.orderedBell (n - j) := by
  refine (sum_choose_eq_of_powerSeries_mul
    (a := (·.stirlingSecond m)) (b := Nat.orderedBell) (c := (mixedFubini · m)) ?_ n).symm
  have hA : PowerSeries.stirlingSecondPow ℚ m =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (j.stirlingSecond m : ℚ) := by
    ext j; simp [PowerSeries.coeff_stirlingSecondPow, div_eq_inv_mul]
  have hB : (PowerSeries.invOneSubPow ℚ 1).val.subst (PowerSeries.exp ℚ - 1) =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (Nat.orderedBell j : ℚ) := by
    simpa using powerSeries_orderedBell (R := ℚ)
  rw [← hA, ← hB]
  simpa using powerSeries_mixedFubini (R := ℚ) m

/-- Formal differential recurrence for mixed Fubini EGFs. -/
theorem powerSeries_derivative_mixedFubini {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    d⁄dX (PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n (m + 1) : R)) =
      PowerSeries.exp R *
          (PowerSeries.mk fun n ↦
            algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n m : R)) +
        (2 • (PowerSeries.mk fun n ↦
            algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n 0 : R)) - 1) *
          (PowerSeries.mk fun n ↦
            algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n (m + 1) : R)) := by
  let MF : ℕ → R⟦X⟧ := fun r ↦
    PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (mixedFubini n r : R)
  have h2m : ∀ r : ℕ, (2 - PowerSeries.exp R) * MF r = PowerSeries.stirlingSecondPow R r :=
    fun r ↦ powerSeries_two_sub_exp_mul_mixedFubini (R := R) r
  have h0_inv : (2 - PowerSeries.exp R) * MF 0 = 1 := by
    rw [h2m 0, PowerSeries.stirlingSecondPow_zero]
  have hderiv_stirl : d⁄dX (PowerSeries.stirlingSecondPow R (m + 1)) =
      PowerSeries.exp R * PowerSeries.stirlingSecondPow R m := by
    rw [PowerSeries.derivative_stirlingSecondPow_succ]
    have hC : PowerSeries.C ((m + 1 : ℕ) : R) *
        PowerSeries.C (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ))) =
        PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, Nat.factorial_succ]
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      congr 2; push_cast; field_simp [hm0, hm1]
    have hsmul : ((m + 1 : ℕ) : R) • PowerSeries.stirlingSecondPow R (m + 1) =
        (PowerSeries.exp R - 1) * PowerSeries.stirlingSecondPow R m := by
      simp only [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
        PowerSeries.smul_eq_C_mul]
      calc
        PowerSeries.C ((m + 1 : ℕ) : R) *
            (PowerSeries.C (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ))) *
              (PowerSeries.exp R - 1) ^ (m + 1))
          = (PowerSeries.C ((m + 1 : ℕ) : R) *
              PowerSeries.C (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)))) *
              ((PowerSeries.exp R - 1) * (PowerSeries.exp R - 1) ^ m) := by rw [pow_succ']; ring
        _ = PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) *
              ((PowerSeries.exp R - 1) * (PowerSeries.exp R - 1) ^ m) := by rw [hC]
        _ = (PowerSeries.exp R - 1) *
              (PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) *
                (PowerSeries.exp R - 1) ^ m) := by ring
    rw [Nat.cast_add, Nat.cast_one] at hsmul
    rw [hsmul]; ring
  have hdiff := congrArg (d⁄dX) (h2m (m + 1))
  rw [PowerSeries.derivative.leibniz, map_sub,
    show (2 : R⟦X⟧) = PowerSeries.C (2 : R) from rfl, PowerSeries.derivative_C, zero_sub,
    PowerSeries.derivative_exp, hderiv_stirl] at hdiff
  have h2_deriv : (2 - PowerSeries.exp R) * d⁄dX (MF (m + 1)) =
      PowerSeries.exp R * PowerSeries.stirlingSecondPow R m +
        PowerSeries.exp R * MF (m + 1) := by
    have hC2 : PowerSeries.C (2 : R) = (2 : R⟦X⟧) := rfl
    simp only [smul_eq_mul, hC2] at hdiff
    linear_combination hdiff
  have hmul := congrArg (MF 0 * ·) h2_deriv
  rw [← mul_assoc, mul_comm (MF 0) (2 - PowerSeries.exp R), h0_inv, one_mul, mul_add] at hmul
  have h1 : MF 0 * (PowerSeries.exp R * PowerSeries.stirlingSecondPow R m) =
      PowerSeries.exp R * MF m := by
    have hS : MF 0 = (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.exp R - 1) := by
      have h0 := (powerSeries_mixedFubini (R := R) 0).symm
      rw [PowerSeries.stirlingSecondPow_zero, one_mul] at h0
      exact h0
    rw [← mul_assoc, mul_comm (MF 0) (PowerSeries.exp R), mul_assoc, mul_comm (MF 0), hS,
      powerSeries_mixedFubini]
  have h2 : MF 0 * (PowerSeries.exp R * MF (m + 1)) = (2 • MF 0 - 1) * MF (m + 1) := by
    have hME : MF 0 * PowerSeries.exp R = 2 • MF 0 - 1 := by
      rw [two_nsmul]; linear_combination -h0_inv
    rw [← mul_assoc, hME]
  rw [hmul, h1, h2]

/-- Convolution recurrence for mixed Fubini numbers in `ℕ` (`eq:fubini_conv_correct`). -/
theorem mixedFubini_succ_add (n m : ℕ) :
    mixedFubini (n + 1) (m + 1) + mixedFubini n (m + 1) =
      ∑ i ∈ Finset.range (n + 1), n.choose i * mixedFubini i m +
        2 * ∑ i ∈ Finset.range (n + 1),
          n.choose i * Nat.orderedBell i * mixedFubini (n - i) (m + 1) := by
  have hderiv := powerSeries_derivative_mixedFubini (R := ℚ) m
  have h0 : (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k 0 : ℚ)) =
      PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (Nat.orderedBell k : ℚ) := by
    simp [mixedFubini_zero_right]
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hderiv
  rw [h0, two_nsmul] at hderiv
  have hrew : d⁄dX (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k (m + 1) : ℚ)) +
      (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k (m + 1) : ℚ)) =
      (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k m : ℚ)) *
        PowerSeries.exp ℚ +
      (2 : ℚ) • ((PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (Nat.orderedBell k : ℚ)) *
        (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k (m + 1) : ℚ))) := by
    rw [two_smul]; linear_combination hderiv
  rw [derivative_mk_inv_factorial, exp_rat_eq_mk] at hrew
  have hc := congrArg (PowerSeries.coeff n) hrew
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_add, coeff_mk_inv_factorial_mul,
    PowerSeries.coeff_smul, coeff_mk_inv_factorial_mul, smul_eq_mul] at hc
  simp only [Nat.cast_one, mul_one] at hc
  have hq := congrArg ((n.factorial : ℚ) * ·) hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0] at hq
  exact_mod_cast hq

/-- Convolution recurrence for mixed Fubini numbers in `ℤ` (`eq:fubini_conv_correct`). -/
theorem mixedFubini_succ_sub (n m : ℕ) :
    (mixedFubini (n + 1) (m + 1) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (mixedFubini i m : ℤ) +
        2 * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℤ) * (Nat.orderedBell i : ℤ) * (mixedFubini (n - i) (m + 1) : ℤ) -
        (mixedFubini n (m + 1) : ℤ) := by
  have h := mixedFubini_succ_add n m
  zify at h
  linarith

/-- Algebraic recurrence for mixed Fubini numbers (`thm:fubini_system`(3), `cor:MF-Stirling`). -/
theorem sum_choose_mul_mixedFubini (n m : ℕ) :
    ∑ i ∈ Finset.range (n + 1), n.choose i * mixedFubini i m + n.stirlingSecond m =
      2 * mixedFubini n m := by
  have h := powerSeries_two_sub_exp_mul_mixedFubini (R := ℚ) m
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  have hrew : (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k m : ℚ)) *
      PowerSeries.exp ℚ + PowerSeries.stirlingSecondPow ℚ m =
      (2 : ℚ) • PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (mixedFubini k m : ℚ) := by
    rw [two_smul]; linear_combination -h
  rw [exp_rat_eq_mk] at hrew
  have hc := congrArg (PowerSeries.coeff n) hrew
  rw [map_add, coeff_mk_inv_factorial_mul, PowerSeries.coeff_stirlingSecondPow,
    PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, eq_ratCast, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_natCast] at hc
  simp only [Nat.cast_one, mul_one] at hc
  have hq := congrArg ((n.factorial : ℚ) * ·) hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0] at hq
  exact_mod_cast hq

/-- Subtraction form of `cor:MF-Stirling` over `ℤ`. -/
theorem two_mul_mixedFubini_sub_eq_stirlingSecond (n m : ℕ) :
    2 * (mixedFubini n m : ℤ) -
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (mixedFubini i m : ℤ) =
      (n.stirlingSecond m : ℤ) := by
  have h := sum_choose_mul_mixedFubini n m
  zify at h
  linarith

/-- Classical Fubini recurrence (`cor:fubini-reduction`):
$2 \mathcal{F}_n = \sum_{i=0}^{n} \binom{n}{i} \mathcal{F}_i$ for `1 ≤ n`. -/
theorem two_mul_orderedBell_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.orderedBell n = ∑ i ∈ Finset.range (n + 1), n.choose i * Nat.orderedBell i := by
  have h := sum_choose_mul_mixedFubini n 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.stirlingSecond_succ_zero] using h.symm

/-- Bell-Fubini combinatorial convolution for $\mathcal{MF}_n^{\mathrm{tot}}$
(`cor:MF-combinatorial-convolution`). -/
theorem totalMixedFubini_eq_sum_bell_mul_orderedBell (n : ℕ) :
    totalMixedFubini n =
      ∑ r ∈ Finset.range (n + 1), n.choose r * r.bell * Nat.orderedBell (n - r) := by
  refine (sum_choose_eq_of_powerSeries_mul
    (a := Nat.bell) (b := Nat.orderedBell) (c := totalMixedFubini) ?_ n).symm
  have hA : (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (j.bell : ℚ) := by
    simpa using powerSeries_bell (R := ℚ)
  have hB : (PowerSeries.invOneSubPow ℚ 1).val.subst (PowerSeries.exp ℚ - 1) =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (Nat.orderedBell j : ℚ) := by
    simpa using powerSeries_orderedBell (R := ℚ)
  rw [← hA, ← hB]
  simpa using powerSeries_totalMixedFubini (R := ℚ)

end Papers.arxiv_2608_30097

end
