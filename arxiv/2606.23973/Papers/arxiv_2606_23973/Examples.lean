module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Papers.arxiv_2606_23973.EvenBranch
public import Papers.arxiv_2606_23973.HyperbolicCompanion
public import Papers.arxiv_2606_23973.OddBranch
public import Papers.arxiv_2606_23973.OneSidedFactors

import PaperLib.Analysis.SpecialFunctions.BarnesG
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Explicit Examples and Specialisations of the Regularised Wallis Hierarchy

This module formalizes Section 6 (*Examples*) of S. R. Holcombe, *A Regularised Wallis Hierarchy*
(`arXiv:2606.23973`), in Lean with standard Lean axioms.

We derive closed-form evaluations for: (1) $P_0, P_1, P_2, P_3, P_4$ and their `HasProd` forms;
(2) $F_1(1/2) = 2^{1/12} A^{-3} \exp((\gamma + 2)/4)$ via `hasSum_zeta_odd_mul_pow`, IBP, and
$\int_0^1 \log\Gamma$, $\int_0^{1/2} \log\Gamma$; and (3) hyperbolic and two-parameter cases
$P_0(0,1), P_0(1,1), P_2(0,1), P_2(1,1), P_2(1,-1), P_4(0,1), P_4(1,1)$.

## Main declarations

* `wallisProd_zero_eq`, `hasProd_wallis_zero`, `wallisProd_one_eq`, `hasProd_wallis_one`,
  `wallisProd_two_eq`, `hasProd_wallis_two`, `wallisProd_three_eq`, `hasProd_wallis_three`,
  `wallisProd_four_eq`, `hasProd_wallis_four`: first five members $P_0, P_1, P_2, P_3, P_4$.
* `hasProd_wallisParamFactor_one_half`, `wallisParamProd_one_half_eq`: evaluation of $F_1(1/2)$
  in terms of `Real.glaisherKinkelinConstant`.
* `wallisHypProd_zero_eq`, `wallisTwoParamProd_zero_zero_one`, `hasProd_wallis_zero_zero_one`,
  `wallisTwoParamProd_zero_one_one`, `hasProd_wallis_zero_one_one`: $m = 0$ hyperbolic and
  symmetric two-factor products.
* `polylogTail3`, `polylogTail3_def`, `wallisTwoParamProd_two_zero_one`,
  `hasProd_wallis_two_zero_one`, `wallisTwoParamProd_two_one_one`, `hasProd_wallis_two_one_one`,
  `wallisTwoParamProd_two_one_neg_one`, `hasProd_wallis_two_one_neg_one`: $m = 2$ cases.
* `polylogTail5`, `polylogTail5_def`, `wallisTwoParamProd_four_zero_one`,
  `hasProd_wallis_four_zero_one`, `wallisTwoParamProd_four_one_one`,
  `hasProd_wallis_four_one_one`: $m = 4$ cases (in `Papers.arxiv_2606_23973`).

## Source correspondence

Section 6 (*Examples*, lines 931–1127 of `regularised_wallis_hierarchy.tex`):
* Lines 933–973 ($P_0, \dots, P_4$): `wallisProd_{zero,one,two,three,four}_eq` and
  `hasProd_wallis_{zero,one,two,three,four}`.
* Lines 975–992 ($F_1(1/2)$): `hasProd_wallisParamFactor_one_half`, `wallisParamProd_one_half_eq`.
* Lines 994–1002 ($m = 0$): `wallisHypProd_zero_eq`, `wallisTwoParamProd_zero_{zero,one}_one`,
  `hasProd_wallis_zero_{zero,one}_one`.
* Lines 1004–1080 ($m = 2$): `polylogTail3`, `polylogTail3_def`,
  `wallisTwoParamProd_two_{zero_one,one_one,one_neg_one}`, `hasProd_wallis_two_*`.
* Lines 1082–1127 ($m = 4$): `polylogTail5`, `polylogTail5_def`,
  `wallisTwoParamProd_four_{zero,one}_one`, `hasProd_wallis_four_{zero,one}_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_23973

/-! ### Part 1: First five members $P_0, P_1, P_2, P_3, P_4$ -/

/-- Zeroth member of the regularised Wallis hierarchy: $P_0 = 1 / 2$. -/
theorem wallisProd_zero_eq : wallisProd 0 = 1 / 2 := wallisProd_zero

/-- Explicit infinite product $\prod_{n=2}^{\infty} (1 - n^{-2}) = 1 / 2$. -/
theorem hasProd_wallis_zero :
    HasProd (fun k : ℕ ↦ 1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) (1 / 2 : ℝ) := hasProd_one_sub_inv_sq

/-- First odd member of the regularised Wallis hierarchy: $P_1 = e^{\gamma} / 2$. -/
theorem wallisProd_one_eq : wallisProd 1 = Real.exp Real.eulerMascheroniConstant / 2 := by
  have h := wallisProd_two_mul_add_one 0
  have hh1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic_succ, harmonic_zero]
  simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
    Nat.choose_zero_right, Nat.cast_one, digammaMoment_zero, hh1, harmonic_zero, Rat.cast_zero,
    sub_zero, Nat.cast_zero, zero_add, div_one] at h
  rw [h, show Real.eulerMascheroniConstant + 1 - Real.log 2 - 1 =
      Real.eulerMascheroniConstant + (-Real.log 2) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log two_pos, div_eq_mul_inv]

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e^{1/n} (1 - n^{-2})^n = e^{\gamma} / 2$. -/
theorem hasProd_wallis_one :
    HasProd
      (fun k : ℕ ↦
        Real.exp (1 / ((k + 2 : ℕ) : ℝ)) * (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ (k + 2))
      (Real.exp Real.eulerMascheroniConstant / 2) := by
  have h := hasProd_wallisFactor 1
  rw [wallisProd_one_eq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisFactor_def, wallisCutoff_one, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.cast_one, pow_one, div_one, one_div]
  rw [show (1 : ℤ) - 2 * 1 = -1 by decide, zpow_neg_one]

/-- First non-trivial even member of the regularised Wallis hierarchy:
$P_2 = \pi / e^{3/2}$. -/
theorem wallisProd_two_eq : wallisProd 2 = Real.pi / Real.exp (3 / 2) := by
  have h := wallisProd_two_mul (a := 1) le_rfl
  have hh1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic_succ, harmonic_zero]
  rw [show 2 * 1 = 2 by rfl, show 1 - 1 = 0 by rfl, show Finset.Icc 1 0 = ∅ by decide] at h
  simp only [Nat.cast_one, mul_one, Finset.sum_empty, mul_zero, add_zero, hh1] at h
  rw [h, show (-1 : ℝ) - 1 / 2 = -(3 / 2 : ℝ) by norm_num, Real.exp_neg, ← div_eq_mul_inv]

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e (1 - n^{-2})^{n^2} = \pi / e^{3/2}$. -/
theorem hasProd_wallis_two :
    HasProd
      (fun k : ℕ ↦ Real.exp 1 * (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ 2))
      (Real.pi / Real.exp (3 / 2)) := by
  have h := hasProd_wallisFactor 2
  rw [wallisProd_two_eq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisFactor_def, show wallisCutoff 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
  norm_num

private lemma logGammaMoment_one_eq :
    logGammaMoment 1 =
      -(Real.eulerMascheroniConstant + Real.log 2) / 12 + Real.log Real.pi / 6 +
        Real.log 2 / 4 + (deriv riemannZeta (2 : ℂ)).re / (2 * Real.pi ^ 2) := by
  have h := logGammaMoment_eq_closed_form 1
  rw [show 1 / 2 = 0 by decide, show Finset.Icc 1 0 = ∅ by decide,
    show (1 + 1) / 2 = 1 by decide] at h
  simp only [Nat.cast_one, Finset.sum_empty, mul_zero, add_zero, Finset.range_one,
    Finset.sum_singleton, pow_zero, one_mul, Nat.sub_zero, Nat.factorial_one,
    div_self (one_ne_zero : (1 : ℝ) ≠ 0), CharP.cast_eq_zero, zero_add, pow_one] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]; field_simp [hpi]; ring

private lemma digammaMoment_one_eq :
    digammaMoment 1 = Real.eulerMascheroniConstant / 2 + 1 - Real.log (2 * Real.pi) / 2 := by
  rw [digammaMoment_of_pos le_rfl, Nat.sub_self, logGammaMoment_zero]; norm_num

private lemma digammaMoment_two_eq :
    digammaMoment 2 =
      Real.eulerMascheroniConstant / 2 + 1 / 2 - Real.log (2 * Real.pi) / 3 -
        (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2 := by
  rw [digammaMoment_of_pos (by omega : 1 ≤ 2), show 2 - 1 = 1 by rfl, logGammaMoment_one_eq,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Next odd member of the regularised Wallis hierarchy:
$P_3 = \sqrt{\pi / 2} \exp(\gamma - 7/6 - 3 \mathrm{Re}\,\zeta'(2) / \pi^2)$. -/
theorem wallisProd_three_eq :
    wallisProd 3 =
      Real.sqrt (Real.pi / 2) *
        Real.exp
          (Real.eulerMascheroniConstant - 7 / 6 -
            3 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2) := by
  have h := wallisProd_two_mul_add_one 1
  have hh1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic_succ, harmonic_zero]
  have hh3 : (harmonic 3 : ℝ) = 11 / 6 := by norm_num [harmonic_succ, harmonic_zero]
  rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, digammaMoment_zero, pow_one,
    Nat.choose_one_right, Nat.cast_ofNat, show Nat.choose 3 2 = 3 by decide, hh1, hh3] at h
  rw [digammaMoment_one_eq, digammaMoment_two_eq] at h
  have hsqrt : Real.sqrt (Real.pi / 2) = Real.exp ((Real.log Real.pi - Real.log 2) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos Real.pi_pos two_pos),
      Real.log_div Real.pi_ne_zero two_ne_zero]
    ring_nf
  rw [h, hsqrt, ← Real.exp_add]
  congr 1
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e^{n + 1/(2n)} (1 - n^{-2})^{n^3} =
  \sqrt{\pi / 2} \exp(\gamma - 7/6 - 3 \mathrm{Re}\,\zeta'(2) / \pi^2)$. -/
theorem hasProd_wallis_three :
    HasProd
      (fun k : ℕ ↦
        Real.exp (((k + 2 : ℕ) : ℝ) + 1 / (2 * ((k + 2 : ℕ) : ℝ))) *
          (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ 3))
      (Real.sqrt (Real.pi / 2) *
        Real.exp
          (Real.eulerMascheroniConstant - 7 / 6 -
            3 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2)) := by
  have h := hasProd_wallisFactor 3
  rw [wallisProd_three_eq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisFactor_def, show wallisCutoff 3 = 2 by decide,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  congr 2
  rw [show ((3 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 1 by rfl,
    show ((3 : ℕ) : ℤ) - 2 * ((1 + 1 : ℕ) : ℤ) = -1 by rfl, zpow_one, zpow_neg_one]
  have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk_ne]; ring

/-- Next even member of the regularised Wallis hierarchy:
$P_4 = \pi \exp(-7/4 + 3 \mathrm{Re}\,\zeta(3) / \pi^2)$. -/
theorem wallisProd_four_eq :
    wallisProd 4 =
      Real.pi * Real.exp (-7 / 4 + 3 * (riemannZeta (3 : ℂ)).re / Real.pi ^ 2) := by
  have h := wallisProd_two_mul (a := 2) (by omega)
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic_succ, harmonic_zero]
  simp only [show 2 * 2 = 4 by rfl, Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton,
    show 1 + 1 = 2 by rfl, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat, hh2] at h
  rw [h]
  congr 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  rw [show (2 * (1 : ℂ) + 1) = (3 : ℂ) by norm_num]
  field_simp [hpi]; ring

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e^{n^2 + 1/2} (1 - n^{-2})^{n^4} =
  \pi \exp(-7/4 + 3 \mathrm{Re}\,\zeta(3) / \pi^2)$. -/
theorem hasProd_wallis_four :
    HasProd
      (fun k : ℕ ↦
        Real.exp (((k + 2 : ℕ) : ℝ) ^ 2 + 1 / 2) *
          (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ 4))
      (Real.pi * Real.exp (-7 / 4 + 3 * (riemannZeta (3 : ℂ)).re / Real.pi ^ 2)) := by
  have h := hasProd_wallisFactor 4
  rw [wallisProd_four_eq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisFactor_def, show wallisCutoff 4 = 2 by decide,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  congr 2
  rw [show ((4 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 2 by rfl,
    show ((4 : ℕ) : ℤ) - 2 * ((1 + 1 : ℕ) : ℤ) = 0 by rfl, zpow_two, zpow_zero]
  push_cast; ring

/-! ### Part 2: Half-value $F_1(1/2)$ with the Glaisher–Kinkelin constant $A$ -/

private noncomputable def oneHalfWallisRealFactor (k : ℕ) : ℝ :=
  Real.exp (1 / (4 * ((k + 1 : ℕ) : ℝ))) * (1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) ^ (k + 1)

private noncomputable def oneHalfZetaDoubleTerm (r k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * (r + 2)) / (((r + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (2 * (r + 1) + 1))

private lemma oneHalfWallisRealFactor_pos (k : ℕ) : 0 < oneHalfWallisRealFactor k := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hsub : 0 < 1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  exact mul_pos (Real.exp_pos _) (pow_pos hsub _)

private lemma hasSum_oneHalfZetaDoubleTerm_col (k : ℕ) :
    HasSum (fun r : ℕ ↦ -oneHalfZetaDoubleTerm r k)
      (Real.log (oneHalfWallisRealFactor k)) := by
  have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hsub : 0 < 1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have habs : |1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; nlinarith
  have hlog_fac : Real.log (oneHalfWallisRealFactor k) =
      1 / (4 * ((k + 1 : ℕ) : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * Real.log (1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [oneHalfWallisRealFactor, Real.log_mul (Real.exp_ne_zero _) (pow_pos hsub _).ne',
      Real.log_exp, Real.log_pow]
  have hmerc := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (-((k + 1 : ℕ) : ℝ))
  have hshift := (hasSum_nat_add_iff'
    (f := fun j : ℕ ↦ -((k + 1 : ℕ) : ℝ) *
      ((1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) ^ (j + 1) / ((j : ℝ) + 1))) 1).mpr hmerc
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hshift
  have hrhs_eq : -((k + 1 : ℕ) : ℝ) * (-Real.log (1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2))) -
      -((k + 1 : ℕ) : ℝ) * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) =
      Real.log (oneHalfWallisRealFactor k) := by
    rw [hlog_fac]; field_simp [hn_pos.ne']; ring
  rw [hrhs_eq] at hshift
  refine hshift.congr_fun fun r ↦ ?_
  dsimp only [oneHalfZetaDoubleTerm]
  have h4pow : (4 : ℝ) ^ (r + 1 + 1) = (2 : ℝ) ^ (2 * (r + 2)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [div_pow, div_pow, one_pow, mul_pow, h4pow, ← pow_mul,
    show 2 * (r + 1 + 1) = 1 + (2 * (r + 1) + 1) by omega, pow_add, pow_one]
  push_cast; field_simp [hn_pos.ne']; ring

private lemma hasSum_one_div_nat_add_one_pow_ex {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ s) (riemannZeta (s : ℂ)).re := by
  let g : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ s
  have htail : HasSum (fun r : ℕ ↦ g (r + 1))
      ((riemannZeta (s : ℂ)).re - ∑ i ∈ Finset.range 1, g i) := by
    have h := (hasSum_inv_nat_pow_add_two hs).congr_fun fun r ↦ by dsimp [g]
    have h0 : ∑ i ∈ Finset.range 1, g i = 1 := by simp [g]
    rwa [h0]
  exact (hasSum_nat_add_iff' 1).mp htail

private lemma riemannZeta_re_nonneg_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    0 ≤ (riemannZeta (s : ℂ)).re := by
  linarith [riemannZeta_re_sub_one_nonneg hs]

private lemma riemannZeta_re_le_two_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    (riemannZeta (s : ℂ)).re ≤ 2 := by
  have hpow : 1 / (2 : ℝ) ^ (s - 2) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  linarith [riemannZeta_re_sub_one_le hs]

private lemma summable_oneHalfZetaDoubleTerm :
    Summable (Function.uncurry oneHalfZetaDoubleTerm) ∧
    Summable (fun r : ℕ ↦
      (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
        ((r + 2 : ℕ) : ℝ)) ∧
    ∀ r : ℕ, HasSum (fun k : ℕ ↦ oneHalfZetaDoubleTerm r k)
      ((riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
        ((r + 2 : ℕ) : ℝ)) := by
  have hnn : 0 ≤ Function.uncurry oneHalfZetaDoubleTerm := fun ⟨_, _⟩ ↦ by
    dsimp [oneHalfZetaDoubleTerm]; positivity
  have hrow : ∀ r : ℕ, HasSum (fun k : ℕ ↦ oneHalfZetaDoubleTerm r k)
      ((riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
        ((r + 2 : ℕ) : ℝ)) := fun r ↦ by
    have hz := hasSum_one_div_nat_add_one_pow_ex (s := 2 * (r + 1) + 1) (by omega)
    rw [show ((2 * (r + 1) + 1 : ℕ) : ℂ) = 2 * ((r + 1 : ℕ) : ℂ) + 1 by push_cast; ring] at hz
    have hm := hz.mul_left ((1 / 2 : ℝ) ^ (2 * (r + 2)) / ((r + 2 : ℕ) : ℝ))
    rw [show (1 / 2 : ℝ) ^ (2 * (r + 2)) / ((r + 2 : ℕ) : ℝ) *
        (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re =
        (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
          ((r + 2 : ℕ) : ℝ) by ring] at hm
    exact hm.congr_fun fun k ↦ by dsimp [oneHalfZetaDoubleTerm]; ring
  have hzeta_sum : Summable (fun r : ℕ ↦
      (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
        ((r + 2 : ℕ) : ℝ)) := by
    have hgeom : Summable (fun r : ℕ ↦ 2 * (1 / 4 : ℝ) ^ (r + 2)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        fun _ _ h ↦ Nat.add_right_cancel h).mul_left 2
    refine hgeom.of_nonneg_of_le (fun r ↦ ?_) fun r ↦ ?_
    · rw [show 2 * ((r + 1 : ℕ) : ℂ) + 1 = ((2 * (r + 1) + 1 : ℕ) : ℂ) by push_cast; ring]
      exact div_nonneg (mul_nonneg (riemannZeta_re_nonneg_of_two_le (by omega)) (by positivity))
        (by positivity)
    · rw [show 2 * ((r + 1 : ℕ) : ℂ) + 1 = ((2 * (r + 1) + 1 : ℕ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℝ) ^ (2 * (r + 2)) = (1 / 4 : ℝ) ^ (r + 2) by rw [pow_mul]; norm_num]
      have hz2 := riemannZeta_re_le_two_of_two_le (s := 2 * (r + 1) + 1) (by omega)
      calc (riemannZeta ((2 * (r + 1) + 1 : ℕ) : ℂ)).re * (1 / 4 : ℝ) ^ (r + 2) /
            ((r + 2 : ℕ) : ℝ)
          ≤ (riemannZeta ((2 * (r + 1) + 1 : ℕ) : ℂ)).re * (1 / 4 : ℝ) ^ (r + 2) :=
            div_le_self (mul_nonneg (riemannZeta_re_nonneg_of_two_le (by omega)) (by positivity))
              (by exact_mod_cast (by omega : 1 ≤ r + 2))
        _ ≤ 2 * (1 / 4 : ℝ) ^ (r + 2) := mul_le_mul_of_nonneg_right hz2 (by positivity)
  exact ⟨(summable_prod_of_nonneg hnn).mpr
    ⟨fun r ↦ (hrow r).summable, hzeta_sum.congr fun r ↦ (hrow r).tsum_eq.symm⟩, hzeta_sum, hrow⟩

private lemma hasSum_log_oneHalfWallisRealFactor_eq_zeta_series :
    Summable (fun k : ℕ ↦ Real.log (oneHalfWallisRealFactor k)) ∧
    HasSum
      (fun r : ℕ ↦
        (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
          ((r + 2 : ℕ) : ℝ))
      (-(∑' k : ℕ, Real.log (oneHalfWallisRealFactor k))) := by
  obtain ⟨hF_sum, hzeta_sum, hrow⟩ := summable_oneHalfZetaDoubleTerm
  have hswap_sum : Summable (Function.uncurry fun k r : ℕ ↦ oneHalfZetaDoubleTerm r k) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hF_sum
  have hcol_sum : Summable (fun k : ℕ ↦ ∑' r : ℕ, oneHalfZetaDoubleTerm r k) :=
    hswap_sum.prod
  have hlog_sum : Summable (fun k : ℕ ↦ Real.log (oneHalfWallisRealFactor k)) :=
    hcol_sum.neg.congr fun k ↦ by rw [← (hasSum_oneHalfZetaDoubleTerm_col k).tsum_eq, tsum_neg]
  refine ⟨hlog_sum, ?_⟩
  have hcomm := hF_sum.tsum_comm
  simp_rw [(fun r ↦ (hrow r).tsum_eq)] at hcomm
  have hcol_tsum : (∑' k : ℕ, ∑' r : ℕ, oneHalfZetaDoubleTerm r k) =
      -(∑' k : ℕ, Real.log (oneHalfWallisRealFactor k)) := by
    rw [← tsum_neg]
    exact tsum_congr fun k ↦ by
      rw [← (hasSum_oneHalfZetaDoubleTerm_col k).tsum_eq, tsum_neg, neg_neg]
  rw [hcol_tsum] at hcomm
  have hhas := hzeta_sum.hasSum
  rwa [← hcomm] at hhas

private lemma one_half_zeta_series_eq_integral :
    (∑' r : ℕ,
        (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
          ((r + 2 : ℕ) : ℝ)) =
      -∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        t * (Real.digamma (1 + t) + Real.digamma (1 - t) + 2 * Real.eulerMascheroniConstant) := by
  let F : ℕ → ℝ → ℝ := fun r t ↦
    2 * (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * t ^ (2 * (r + 1) + 1)
  have hbound_sum : Summable (fun r : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (2 * (r + 1) + 1)) := by
    have hg : Summable (fun r : ℕ ↦ 4 * (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ r) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact hg.congr fun r ↦ by
      rw [show 2 * (r + 1) + 1 = 3 + 2 * r by omega, pow_add, pow_mul]; norm_num; ring
  have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (μ := volume) (F := F)
    (f := fun t : ℝ ↦
      -(t * (Real.digamma (1 + t) + Real.digamma (1 - t) + 2 * Real.eulerMascheroniConstant)))
    (bound := fun r _ ↦ 4 * (1 / 2 : ℝ) ^ (2 * (r + 1) + 1))
    (fun r ↦ (by fun_prop : Continuous (F r)).aestronglyMeasurable)
    (fun r ↦ ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have hcast : 2 * ((r + 1 : ℕ) : ℂ) + 1 = ((2 * (r + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, hcast,
        abs_of_nonneg (riemannZeta_re_nonneg_of_two_le (by omega)),
        abs_of_nonneg (pow_nonneg ht.1.le _)]
      have hz2 := riemannZeta_re_le_two_of_two_le (s := 2 * (r + 1) + 1) (by omega)
      have ht_le : t ^ (2 * (r + 1) + 1) ≤ (1 / 2 : ℝ) ^ (2 * (r + 1) + 1) :=
        pow_le_pow_left₀ ht.1.le ht.2 _
      calc 2 * (riemannZeta ((2 * (r + 1) + 1 : ℕ) : ℂ)).re * t ^ (2 * (r + 1) + 1)
          ≤ 2 * 2 * (1 / 2 : ℝ) ^ (2 * (r + 1) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz2 zero_le_two) ht_le
              (pow_nonneg ht.1.le _) (by positivity)
        _ = 4 * (1 / 2 : ℝ) ^ (2 * (r + 1) + 1) := by ring)
    (ae_of_all _ fun _ _ ↦ hbound_sum) intervalIntegrable_const
    (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have htabs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hhas := (hasSum_zeta_odd_mul_pow htabs).mul_left (2 * t)
      rw [show 2 * t * (-(Real.digamma (1 + t) + Real.digamma (1 - t) +
          2 * Real.eulerMascheroniConstant) / 2) = -(t * (Real.digamma (1 + t) +
          Real.digamma (1 - t) + 2 * Real.eulerMascheroniConstant)) by ring] at hhas
      exact hhas.congr_fun fun r ↦ by dsimp only [F]; rw [pow_succ t (2 * (r + 1))]; ring)
  have hterm : ∀ r : ℕ, ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F r t =
      (riemannZeta (2 * ((r + 1 : ℕ) : ℂ) + 1)).re * (1 / 2 : ℝ) ^ (2 * (r + 2)) /
        ((r + 2 : ℕ) : ℝ) := fun r ↦ by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
      show 2 * (r + 1) + 1 + 1 = 2 * (r + 2) by omega,
      show ((2 * (r + 1) + 1 : ℕ) : ℝ) + 1 = 2 * ((r + 2 : ℕ) : ℝ) by push_cast; ring]
    have hr2 : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr2]
  rw [intervalIntegral.integral_neg] at hdct
  exact (hdct.congr_fun fun r ↦ (hterm r).symm).tsum_eq

private lemma continuousOn_digamma_Ioi_ex : ContinuousOn Real.digamma (Ioi 0) := by
  simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn

private lemma integral_t_mul_digamma_half_eq :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        t * (Real.digamma (1 + t) + Real.digamma (1 - t) + 2 * Real.eulerMascheroniConstant) =
      (Real.eulerMascheroniConstant + 2) / 4 + Real.log 2 / 12 -
        3 * Real.log Real.glaisherKinkelinConstant := by
  have hcont_p : ContinuousOn (fun t : ℝ ↦ Real.digamma (1 + t)) (uIcc (0 : ℝ) (1 / 2)) :=
    continuousOn_digamma_Ioi_ex.comp (by fun_prop : Continuous fun t : ℝ ↦ 1 + t).continuousOn
      fun t ht ↦ by rw [uIcc_of_le (by norm_num)] at ht; exact mem_Ioi.mpr (by linarith [ht.1])
  have hcont_m : ContinuousOn (fun t : ℝ ↦ Real.digamma (1 - t)) (uIcc (0 : ℝ) (1 / 2)) :=
    continuousOn_digamma_Ioi_ex.comp (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn
      fun t ht ↦ by rw [uIcc_of_le (by norm_num)] at ht; exact mem_Ioi.mpr (by linarith [ht.2])
  have hint_p : IntervalIntegrable (fun t : ℝ ↦ t * Real.digamma (1 + t)) volume 0 (1 / 2) :=
    (continuous_id.continuousOn.mul hcont_p).intervalIntegrable
  have hint_m : IntervalIntegrable (fun t : ℝ ↦ t * Real.digamma (1 - t)) volume 0 (1 / 2) :=
    (continuous_id.continuousOn.mul hcont_m).intervalIntegrable
  have hint_g : IntervalIntegrable
      (fun t : ℝ ↦ t * (2 * Real.eulerMascheroniConstant)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2)
  have hsplit : (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        t * (Real.digamma (1 + t) + Real.digamma (1 - t) + 2 * Real.eulerMascheroniConstant)) =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * Real.digamma (1 + t)) +
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * Real.digamma (1 - t)) +
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * (2 * Real.eulerMascheroniConstant) := by
    rw [← intervalIntegral.integral_add hint_p hint_m,
      ← intervalIntegral.integral_add (hint_p.add hint_m) hint_g]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hg_eval : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * (2 * Real.eulerMascheroniConstant) =
      Real.eulerMascheroniConstant / 4 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num; ring
  have hibp_p : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * Real.digamma (1 + t) =
      (1 / 2 : ℝ) * Real.log (Real.Gamma (3 / 2)) -
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma (1 + t)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (1 + x))) (Real.digamma (1 + t)) t :=
      fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        have hnp : ∀ m : ℕ, 1 + t ≠ -(m : ℝ) := fun m ↦ by
          linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log_Gamma hnp).comp t ((hasDerivAt_id t).const_add 1)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (u := fun t : ℝ ↦ t) (u' := fun _ ↦ (1 : ℝ))
      (v := fun t ↦ Real.log (Real.Gamma (1 + t))) (v' := fun t ↦ Real.digamma (1 + t))
      (fun t _ ↦ hasDerivAt_id t) hd intervalIntegrable_const hcont_p.intervalIntegrable
    simp only [zero_mul, sub_zero, one_mul] at h
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h; linarith
  have hibp_m : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * Real.digamma (1 - t) =
      -(1 / 2 : ℝ) * Real.log (Real.Gamma (1 / 2)) +
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma (1 - t)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ -Real.log (Real.Gamma (1 - x))) (Real.digamma (1 - t)) t :=
      fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        have hnp : ∀ m : ℕ, 1 - t ≠ -(m : ℝ) := fun m ↦ by
          linarith [ht.2, Nat.cast_nonneg (α := ℝ) m]
        exact ((Real.hasDerivAt_log_Gamma hnp).comp t
          (((hasDerivAt_id t).neg).const_add 1)).neg.congr_deriv (by simp)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (u := fun t : ℝ ↦ t) (u' := fun _ ↦ (1 : ℝ))
      (v := fun t ↦ -Real.log (Real.Gamma (1 - t))) (v' := fun t ↦ Real.digamma (1 - t))
      (fun t _ ↦ hasDerivAt_id t) hd intervalIntegrable_const hcont_m.intervalIntegrable
    simp only [mul_neg, zero_mul, sub_zero, one_mul, intervalIntegral.integral_neg] at h
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; linarith
  have hsub_uIcc : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by norm_num)
  have hint_lg_p : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma (1 + t)) =
      (-Real.log 2 / 2 - 1 / 2) + ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma t) := by
    have hadd : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma (1 + t)) =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log t) +
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma t) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_log'.mono_set hsub_uIcc)
        (Real.intervalIntegrable_log_Gamma.mono_set hsub_uIcc)]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      rw [add_comm 1 t, Real.Gamma_add_one ht.1.ne',
        Real.log_mul ht.1.ne' (Real.Gamma_pos_of_pos ht.1).ne']
    rw [hadd, integral_log]
    simp only [zero_mul, Real.log_zero, sub_zero, add_zero]
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]; ring_nf
  have hint_lg_m : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma (1 - t)) =
      (∫ t in (0 : ℝ)..1, Real.log (Real.Gamma t)) -
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Real.Gamma t) := by
    have hc := intervalIntegral.integral_comp_sub_left (fun u ↦ Real.log (Real.Gamma u))
      (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hc
    have hsub2 : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (Real.intervalIntegrable_log_Gamma.mono_set hsub_uIcc)
      (Real.intervalIntegrable_log_Gamma.mono_set hsub2)
    linarith
  have hG32 : Real.log (Real.Gamma (3 / 2)) - Real.log (Real.Gamma (1 / 2)) = -Real.log 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring
  rw [hsplit, hg_eval, hibp_p, hibp_m, hint_lg_p, hint_lg_m, Real.integral_log_Gamma_zero_one,
    Real.integral_log_Gamma_zero_one_half, Real.glaisherKinkelinLog_eq_log_glaisherKinkelinConstant]
  linarith [hG32]

/-- Explicit `HasProd` evaluation of the half-value product
$F_1(1/2) = \prod_{n=1}^{\infty} e^{1/(4n)} \left(1 - \frac{1}{4n^2}\right)^n =
  2^{1/12} A^{-3} \exp\left(\frac{\gamma + 2}{4}\right)$. -/
theorem hasProd_wallisParamFactor_one_half :
    HasProd
      (fun k : ℕ ↦
        Real.exp (1 / (4 * ((k + 1 : ℕ) : ℝ))) * (1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) ^ (k + 1))
      ((2 : ℝ) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (-3 : ℝ) *
        Real.exp ((Real.eulerMascheroniConstant + 2) / 4)) := by
  obtain ⟨hlog_sum, hzeta⟩ := hasSum_log_oneHalfWallisRealFactor_eq_zeta_series
  have htsum_eq : ∑' k : ℕ, Real.log (oneHalfWallisRealFactor k) =
      (Real.eulerMascheroniConstant + 2) / 4 + Real.log 2 / 12 -
        3 * Real.log Real.glaisherKinkelinConstant := by
    have hz := hzeta.tsum_eq
    rw [one_half_zeta_series_eq_integral, integral_t_mul_digamma_half_eq] at hz
    linarith
  have hprod := Real.hasProd_of_hasSum_log oneHalfWallisRealFactor_pos (htsum_eq ▸ hlog_sum.hasSum)
  have hval : Real.exp
      ((Real.eulerMascheroniConstant + 2) / 4 + Real.log 2 / 12 -
        3 * Real.log Real.glaisherKinkelinConstant) =
      (2 : ℝ) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (-3 : ℝ) *
        Real.exp ((Real.eulerMascheroniConstant + 2) / 4) := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos Real.glaisherKinkelinConstant_pos,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rwa [hval] at hprod

/-- Evaluation of the parameterized Wallis product $F_1$ at $z = 1 / 2$ in terms of the
Glaisher–Kinkelin constant $A$:
$F_1(1/2) = 2^{1/12} A^{-3} \exp((\gamma + 2) / 4)$. -/
theorem wallisParamProd_one_half_eq :
    wallisParamProd 1 (1 / 2 : ℂ) =
      (((2 : ℝ) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (-3 : ℝ) *
        Real.exp ((Real.eulerMascheroniConstant + 2) / 4) : ℝ) : ℂ) := by
  have hc : HasProd
      (fun k : ℕ ↦
        ((Real.exp (1 / (4 * ((k + 1 : ℕ) : ℝ))) *
          (1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) ^ (k + 1) : ℝ) : ℂ))
      (((2 : ℝ) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (-3 : ℝ) *
        Real.exp ((Real.eulerMascheroniConstant + 2) / 4) : ℝ) : ℂ) :=
    hasProd_wallisParamFactor_one_half.map Complex.ofRealHom Complex.continuous_ofReal
  have hcongr : (fun k : ℕ ↦
      ((Real.exp (1 / (4 * ((k + 1 : ℕ) : ℝ))) *
        (1 - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) ^ (k + 1) : ℝ) : ℂ)) =
      fun k : ℕ ↦ wallisParamFactor 1 (k + 1) (1 / 2 : ℂ) := by
    ext k
    rw [wallisParamFactor_def, wallisCutoff_one, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.cast_one, pow_one, div_one, pow_two]
    rw [show (1 : ℤ) - 2 * 1 = -1 by decide, zpow_neg_one]
    push_cast
    congr 2
    · simp only [div_eq_mul_inv, mul_inv]; ring
    · simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hcongr] at hc
  exact (hasProd_wallisParamFactor 1 (1 / 2 : ℂ)).unique hc

/-! ### Part 3: Hyperbolic companion and two-parameter specialisations -/

/-- Pure hyperbolic companion at $m = 0$: $P_0(0, 1) = \sinh(\pi) / (2\pi)$. -/
theorem wallisHypProd_zero_eq :
    wallisHypProd 0 = Real.sinh Real.pi / (2 * Real.pi) := by
  have heuler := (Complex.tendsto_euler_sin_prod Complex.I).comp (Filter.tendsto_add_atTop_nat 1)
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh] at heuler
  have him := Complex.imCLM.continuous.continuousAt.tendsto.comp heuler
  have hrhs_im : Complex.imCLM ((Real.sinh Real.pi : ℂ) * Complex.I) = Real.sinh Real.pi := by
    rw [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hrhs_im] at him
  have him' : Tendsto
      (fun N : ℕ ↦ 2 * Real.pi * ∏ k ∈ Finset.range N, wallisHypFactor 0 (k + 2))
      atTop (𝓝 (Real.sinh Real.pi)) := by
    refine him.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [Finset.prod_range_succ']
    have h0 : 1 - Complex.I ^ 2 / (((0 : ℕ) : ℂ) + 1) ^ 2 = 2 := by rw [Complex.I_sq]; norm_num
    have hprod_eq :
        (∏ k ∈ Finset.range N, (1 - Complex.I ^ 2 / (((k + 1 : ℕ) : ℂ) + 1) ^ 2)) =
          ((∏ k ∈ Finset.range N, wallisHypFactor 0 (k + 2) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [wallisHypFactor_def, wallisCutoff_zero, show Finset.Icc 1 0 = ∅ by decide,
        Finset.sum_empty, Real.exp_zero, one_mul, pow_zero, pow_one, Complex.I_sq]
      push_cast; ring
    have hmul : (Real.pi : ℂ) * Complex.I *
        (((∏ k ∈ Finset.range N, wallisHypFactor 0 (k + 2) : ℝ) : ℂ) * 2) =
        ((2 * Real.pi * ∏ k ∈ Finset.range N, wallisHypFactor 0 (k + 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h0, hprod_eq, Complex.imCLM_apply, hmul, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  have hlim : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, wallisHypFactor 0 (k + 2))
      atTop (𝓝 (Real.sinh Real.pi / (2 * Real.pi))) := by
    refine (him'.div_const (2 * Real.pi)).congr fun N ↦ ?_
    have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [h2pi]
  exact tendsto_nhds_unique (hasProd_wallisHypFactor 0).tendsto_prod_nat hlim

/-- Two-parameter evaluation at $m = 0, (A, B) = (0, 1)$:
$P_0(0, 1) = \sinh(\pi) / (2\pi)$. -/
theorem wallisTwoParamProd_zero_zero_one :
    wallisTwoParamProd 0 0 1 = Real.sinh Real.pi / (2 * Real.pi) := by
  rw [← wallisHypProd_def, wallisHypProd_zero_eq]

/-- Explicit infinite product $\prod_{n=2}^{\infty} (1 + n^{-2}) = \sinh(\pi) / (2\pi)$. -/
theorem hasProd_wallis_zero_zero_one :
    HasProd (fun k : ℕ ↦ 1 + 1 / ((k + 2 : ℕ) : ℝ) ^ 2) (Real.sinh Real.pi / (2 * Real.pi)) := by
  have h := hasProd_wallisHypFactor 0
  rw [wallisHypProd_zero_eq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisHypFactor_def, wallisCutoff_zero, show Finset.Icc 1 0 = ∅ by decide,
    Finset.sum_empty, Real.exp_zero, one_mul, pow_zero, pow_one]

/-- Symmetric two-factor evaluation at $m = 0, (A, B) = (1, 1)$:
$P_0(1, 1) = \sinh(\pi) / (4\pi)$. -/
theorem wallisTwoParamProd_zero_one_one :
    wallisTwoParamProd 0 1 1 = Real.sinh Real.pi / (4 * Real.pi) := by
  rw [wallisTwoParamProd_eq_rpow_mul_rpow, wallisProd_zero, wallisHypProd_zero_eq,
    Real.rpow_one, Real.rpow_one]; ring

/-- Explicit infinite product $\prod_{n=2}^{\infty} (1 - n^{-4}) = \sinh(\pi) / (4\pi)$. -/
theorem hasProd_wallis_zero_one_one :
    HasProd (fun k : ℕ ↦ 1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 4) (Real.sinh Real.pi / (4 * Real.pi)) := by
  have h := hasProd_wallisTwoParamFactor 0 1 1
  rw [wallisTwoParamProd_zero_one_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisTwoParamFactor_def, wallisCutoff_zero, show Finset.Icc 1 0 = ∅ by decide,
    Finset.sum_empty, Real.exp_zero, one_mul, pow_zero, pow_one, Real.rpow_one, Real.rpow_one]
  ring

/-- Finite polylogarithm tail constant
$C_3 = \mathrm{Re}\,\zeta(3) -
  \sum_{s=0}^{2} \frac{(2\pi)^s}{s!} \mathrm{Li}_{3 - s}(e^{-2\pi})$. -/
noncomputable def polylogTail3 : ℝ :=
  (riemannZeta (3 : ℂ)).re -
    ∑ s ∈ Finset.range 3,
      ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
        MultipleZeta.polylog (3 - s) (Real.exp (-2 * Real.pi))

/-- Definitional unfolding of `polylogTail3`. -/
theorem polylogTail3_def :
    polylogTail3 =
      (riemannZeta (3 : ℂ)).re -
        ∑ s ∈ Finset.range 3,
          ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
            MultipleZeta.polylog (3 - s) (Real.exp (-2 * Real.pi)) := by rfl

private lemma log_wallisHypProd_two_eq :
    Real.log (wallisHypProd 2) =
      3 / 2 - Real.log 2 - Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2) := by
  have h := log_wallisHypProd_two_mul (a := 1) le_rfl
  rw [show 2 * 1 = 2 by rfl, Finset.Icc_self, Finset.sum_singleton] at h
  simp only [pow_one, Nat.cast_one, div_one, show 2 * (1 : ℝ) + 1 = 3 by norm_num,
    Nat.factorial_two, Nat.cast_ofNat, show (2 : ℂ) * 1 + 1 = 3 by norm_num,
    show 2 * 1 + 1 = 3 by rfl] at h
  rw [← polylogTail3_def] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]; field_simp [hpi]; ring

/-- Pure hyperbolic companion at $m = 2$:
$P_2(0, 1) = \exp(3/2 - \log 2 - \pi/3 - C_3 / (2\pi^2))$. -/
theorem wallisTwoParamProd_two_zero_one :
    wallisTwoParamProd 2 0 1 =
      Real.exp (3 / 2 - Real.log 2 - Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2)) := by
  rw [← wallisHypProd_def, ← Real.exp_log (wallisHypProd_pos 2), log_wallisHypProd_two_eq]

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e^{-1} (1 + n^{-2})^{n^2} =
  \exp(3/2 - \log 2 - \pi/3 - C_3 / (2\pi^2))$. -/
theorem hasProd_wallis_two_zero_one :
    HasProd
      (fun k : ℕ ↦ Real.exp (-1) * (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ 2))
      (Real.exp (3 / 2 - Real.log 2 - Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2))) := by
  have h := hasProd_wallisTwoParamFactor 2 0 1
  rw [wallisTwoParamProd_two_zero_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisTwoParamFactor_def, show wallisCutoff 2 = 1 by decide, Finset.Icc_self,
    Finset.sum_singleton, show ((2 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0 by rfl, zpow_zero]
  simp only [Nat.cast_one, pow_one, zero_add, one_mul, div_one, mul_one, Real.rpow_zero,
    Real.rpow_one]

/-- Symmetric two-factor evaluation at $m = 2, (A, B) = (1, 1)$:
$P_2(1, 1) = \frac{\pi}{2} \exp(-\pi/3 - C_3 / (2\pi^2))$. -/
theorem wallisTwoParamProd_two_one_one :
    wallisTwoParamProd 2 1 1 =
      Real.pi / 2 * Real.exp (-Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2)) := by
  rw [← Real.exp_log (wallisTwoParamProd_pos 2 1 1), log_wallisTwoParamProd,
    wallisProd_two_eq, Real.log_div Real.pi_ne_zero (Real.exp_pos _).ne', Real.log_exp,
    log_wallisHypProd_two_eq, one_mul, one_mul,
    show Real.log Real.pi - 3 / 2 +
        (3 / 2 - Real.log 2 - Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2)) =
      Real.log Real.pi + (-Real.log 2) + (-Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2)) by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log Real.pi_pos, Real.exp_log two_pos]
  ring

/-- Explicit infinite product
$\prod_{n=2}^{\infty} (1 - n^{-4})^{n^2} = \frac{\pi}{2} \exp(-\pi/3 - C_3 / (2\pi^2))$. -/
theorem hasProd_wallis_two_one_one :
    HasProd
      (fun k : ℕ ↦ (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 4) ^ ((k + 2) ^ 2))
      (Real.pi / 2 * Real.exp (-Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2))) := by
  have h := hasProd_wallisTwoParamFactor 2 1 1
  rw [wallisTwoParamProd_two_one_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisTwoParamFactor_def, show wallisCutoff 2 = 1 by decide, Finset.Icc_self,
    Finset.sum_singleton]
  simp only [pow_one, mul_one, add_neg_cancel, zero_div, zero_mul, Real.exp_zero, one_mul,
    Real.rpow_one]
  congr 1; ring

/-- Quotient two-factor evaluation at $m = 2, (A, B) = (1, -1)$:
$P_2(1, -1) = \pi \exp(-3 + \log 2 + \pi/3 + C_3 / (2\pi^2))$. -/
theorem wallisTwoParamProd_two_one_neg_one :
    wallisTwoParamProd 2 1 (-1) =
      Real.pi * Real.exp (-3 + Real.log 2 + Real.pi / 3 + polylogTail3 / (2 * Real.pi ^ 2)) := by
  rw [← Real.exp_log (wallisTwoParamProd_pos 2 1 (-1)), log_wallisTwoParamProd,
    wallisProd_two_eq, Real.log_div Real.pi_ne_zero (Real.exp_pos _).ne', Real.log_exp,
    log_wallisHypProd_two_eq, one_mul, neg_one_mul,
    show Real.log Real.pi - 3 / 2 +
        -(3 / 2 - Real.log 2 - Real.pi / 3 - polylogTail3 / (2 * Real.pi ^ 2)) =
      Real.log Real.pi + (-3 + Real.log 2 + Real.pi / 3 + polylogTail3 / (2 * Real.pi ^ 2)) by
        ring,
    Real.exp_add, Real.exp_log Real.pi_pos]

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e^2 ((1 - n^{-2}) / (1 + n^{-2}))^{n^2} =
  \pi \exp(-3 + \log 2 + \pi/3 + C_3 / (2\pi^2))$. -/
theorem hasProd_wallis_two_one_neg_one :
    HasProd
      (fun k : ℕ ↦
        Real.exp 2 *
          ((1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) / (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ 2)) ^ ((k + 2) ^ 2))
      (Real.pi * Real.exp (-3 + Real.log 2 + Real.pi / 3 + polylogTail3 / (2 * Real.pi ^ 2))) := by
  have h := hasProd_wallisTwoParamFactor 2 1 (-1)
  rw [wallisTwoParamProd_two_one_neg_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisTwoParamFactor_def, show wallisCutoff 2 = 1 by decide, Finset.Icc_self,
    Finset.sum_singleton, show ((2 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0 by rfl, zpow_zero]
  simp only [Nat.cast_one, pow_one, mul_neg, mul_one, div_one, Real.rpow_one, Real.rpow_neg_one,
    ← div_eq_mul_inv]
  norm_num

/-- Finite polylogarithm tail constant
$C_5 = \mathrm{Re}\,\zeta(5) -
  \sum_{s=0}^{4} \frac{(2\pi)^s}{s!} \mathrm{Li}_{5 - s}(e^{-2\pi})$. -/
noncomputable def polylogTail5 : ℝ :=
  (riemannZeta (5 : ℂ)).re -
    ∑ s ∈ Finset.range 5,
      ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
        MultipleZeta.polylog (5 - s) (Real.exp (-2 * Real.pi))

/-- Definitional unfolding of `polylogTail5`. -/
theorem polylogTail5_def :
    polylogTail5 =
      (riemannZeta (5 : ℂ)).re -
        ∑ s ∈ Finset.range 5,
          ((2 * Real.pi) ^ s / (Nat.factorial s : ℝ)) *
            MultipleZeta.polylog (5 - s) (Real.exp (-2 * Real.pi)) := by
  rfl

private lemma log_wallisHypProd_four_eq :
    Real.log (wallisHypProd 4) =
      1 / 4 - Real.log 2 + Real.pi / 5 + 3 * polylogTail5 / (2 * Real.pi ^ 4) := by
  have h := log_wallisHypProd_two_mul (a := 2) (by omega)
  rw [show 2 * 2 = 4 by rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton] at h
  simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    one_mul, show 2 * (2 : ℝ) = 4 by norm_num, show Nat.factorial 4 = 24 by decide,
    show (2 : ℂ) * 2 + 1 = 5 by norm_num, show 2 * 2 + 1 = 5 by rfl] at h
  rw [← polylogTail5_def] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]; field_simp [hpi]; ring

/-- Pure hyperbolic companion at $m = 4$:
$P_4(0, 1) = \exp(1/4 - \log 2 + \pi/5 + 3 C_5 / (2\pi^4))$. -/
theorem wallisTwoParamProd_four_zero_one :
    wallisTwoParamProd 4 0 1 =
      Real.exp (1 / 4 - Real.log 2 + Real.pi / 5 + 3 * polylogTail5 / (2 * Real.pi ^ 4)) := by
  rw [← wallisHypProd_def, ← Real.exp_log (wallisHypProd_pos 4), log_wallisHypProd_four_eq]

/-- Explicit infinite product
$\prod_{n=2}^{\infty} \exp(-n^2 + 1/2) (1 + n^{-2})^{n^4} =
  \exp(1/4 - \log 2 + \pi/5 + 3 C_5 / (2\pi^4))$. -/
theorem hasProd_wallis_four_zero_one :
    HasProd
      (fun k : ℕ ↦
        Real.exp (-((k + 2 : ℕ) : ℝ) ^ 2 + 1 / 2) *
          (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ 4))
      (Real.exp (1 / 4 - Real.log 2 + Real.pi / 5 + 3 * polylogTail5 / (2 * Real.pi ^ 4))) := by
  have h := hasProd_wallisTwoParamFactor 4 0 1
  rw [wallisTwoParamProd_four_zero_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisTwoParamFactor_def, show wallisCutoff 4 = 2 by decide,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    show ((4 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 2 by rfl,
    show ((4 : ℕ) : ℤ) - 2 * ((1 + 1 : ℕ) : ℤ) = 0 by rfl, zpow_two, zpow_zero]
  simp only [Nat.cast_one, pow_one, zero_add, neg_mul, one_mul, div_one,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, Real.rpow_zero, Real.rpow_one, mul_one]
  congr 2; ring

/-- Symmetric two-factor evaluation at $m = 4, (A, B) = (1, 1)$:
$P_4(1, 1) = \pi \exp(-3/2 - \log 2 + 3 \mathrm{Re}\,\zeta(3) / \pi^2 + \pi/5 +
  3 C_5 / (2\pi^4))$. -/
theorem wallisTwoParamProd_four_one_one :
    wallisTwoParamProd 4 1 1 =
      Real.pi *
        Real.exp
          (-3 / 2 - Real.log 2 + 3 * (riemannZeta (3 : ℂ)).re / Real.pi ^ 2 + Real.pi / 5 +
            3 * polylogTail5 / (2 * Real.pi ^ 4)) := by
  rw [← Real.exp_log (wallisTwoParamProd_pos 4 1 1), log_wallisTwoParamProd,
    wallisProd_four_eq, Real.log_mul Real.pi_ne_zero (Real.exp_pos _).ne', Real.log_exp,
    log_wallisHypProd_four_eq, one_mul, one_mul,
    show Real.log Real.pi + (-7 / 4 + 3 * (riemannZeta (3 : ℂ)).re / Real.pi ^ 2) +
        (1 / 4 - Real.log 2 + Real.pi / 5 + 3 * polylogTail5 / (2 * Real.pi ^ 4)) =
      Real.log Real.pi +
        (-3 / 2 - Real.log 2 + 3 * (riemannZeta (3 : ℂ)).re / Real.pi ^ 2 + Real.pi / 5 +
          3 * polylogTail5 / (2 * Real.pi ^ 4)) by ring,
    Real.exp_add, Real.exp_log Real.pi_pos]

/-- Explicit infinite product
$\prod_{n=2}^{\infty} e (1 - n^{-4})^{n^4} =
  \pi \exp(-3/2 - \log 2 + 3 \mathrm{Re}\,\zeta(3) / \pi^2 + \pi/5 + 3 C_5 / (2\pi^4))$. -/
theorem hasProd_wallis_four_one_one :
    HasProd
      (fun k : ℕ ↦ Real.exp 1 * (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 4) ^ ((k + 2) ^ 4))
      (Real.pi *
        Real.exp
          (-3 / 2 - Real.log 2 + 3 * (riemannZeta (3 : ℂ)).re / Real.pi ^ 2 + Real.pi / 5 +
            3 * polylogTail5 / (2 * Real.pi ^ 4))) := by
  have h := hasProd_wallisTwoParamFactor 4 1 1
  rw [wallisTwoParamProd_four_one_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [wallisTwoParamFactor_def, show wallisCutoff 4 = 2 by decide,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    show ((4 : ℕ) : ℤ) - 2 * ((1 + 1 : ℕ) : ℤ) = 0 by rfl, zpow_zero]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one, mul_one, add_neg_cancel, zero_div, zero_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, Real.rpow_one, mul_one, zero_add]
  congr 1
  · push_cast; norm_num
  · ring

end Papers.arxiv_2606_23973
