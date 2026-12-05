module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import Papers.arxiv_2602_07822.AnalyticIntegral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Section 4.3.1 Examples and Compiled-Source Discrepancy Disproofs

Formalization of Section 4.3.1 (Examples 1--3, lines 1057--1095) of Dmitry Kruchinin and Vladimir
Kruchinin, *"A Family of Generating Functions for Reciprocal Binomial Coefficients and Its
Applications"* (`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`), together with
formal disproofs of the compiled-source discrepancies in Examples 2 and 3.

## Main declarations

- **Example 1 (lines 1059--1072)**:
  `example1_genFunA_half_one_eq`, `example1_row_sum_half`.
- **Example 2 (lines 1074--1084) and Erratum 11**:
  `example2_genFunJ_half_half_eq`, `example2_diag_sum_half_half`, `erratum_example2_rhs_ne`.
- **Example 3 (lines 1086--1095) and Erratum 12**:
  `example3_genFunK_half_half_eq`, `example3_row_sum_half_half`,
  `example3_repaired_diag_sum_half_half`, `erratum_example3_printed_lhs_ne`.

## Source correspondence & errata

- Example 1 (lines 1059--1072): `example1_genFunA_half_one_eq`, `example1_row_sum_half`.
- Example 2 (lines 1074--1084): `example2_genFunJ_half_half_eq`, `example2_diag_sum_half_half`.
- Erratum 11 (line 1081): `erratum_example2_rhs_ne` disproves the printed evaluation
  $(\log 2)^2 + \mathrm{Li}_2(5/4) - \pi^2/6$ for $J(1/2, 1/2)$ in all three readings
  (non-real principal complex value with imaginary part $-\pi \log(5/4)$, divergent real
  power series at $5/4$, and strictly larger real part than `genFunJReal (1 / 2) (1 / 2)`).
- Example 3 (lines 1086--1095): `example3_genFunK_half_half_eq`, `example3_row_sum_half_half`,
  `example3_repaired_diag_sum_half_half`.
- Erratum 12 (line 1089): `erratum_example3_printed_lhs_ne` shows that the printed inner sum
  $\sum_{m=1}^{n+1} \frac{1}{m \binom{n - m + 1}{m - 1}}$ has vanishing denominator binomial
  $\binom{n + 1 - m}{m - 1} = 0$ for $\lfloor (n + 2)/2 \rfloor < m \le n + 1$ (already at
  $n = 1, m = 2$), and under `recipBinom` sums to `2 * genFunKReal (1 / 2) (1 / 2) - 1`,
  which is strictly greater than `genFunKReal (1 / 2) (1 / 2)`.
-/

public section

namespace Papers.arxiv_2602_07822

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Diagonal Fiberwise Grouping and Binomial Helpers -/

section Helpers

private def diagFiberEquiv (n : ℕ) : Fin (n + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = n} where
  toFun m := ⟨(n - m.1, m.1), Nat.sub_add_cancel (Nat.le_of_lt_succ m.2)⟩
  invFun p := ⟨p.1.2, Nat.lt_succ_of_le (by have := p.2; omega)⟩
  left_inv m := by ext; rfl
  right_inv p := by ext <;> [exact Nat.sub_eq_of_eq_add p.2.symm; rfl]

private lemma hasSum_diag_of_biv {f : ℕ × ℕ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), f (n - m, m)) S := by
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 + p.2
  have hsigma : HasSum (fun s : Σ n : ℕ, g ⁻¹' {n} ↦ f s.2) S :=
    (Equiv.sigmaFiberEquiv g).hasSum_iff.mpr hf
  refine hsigma.sigma fun n ↦ ?_
  have hfin : HasSum (fun m : Fin (n + 1) ↦ f (diagFiberEquiv n m).1)
      (∑ m : Fin (n + 1), f (n - m.1, m.1)) := hasSum_fintype _
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ f (n - m, m))] at hfin
  exact (diagFiberEquiv n).hasSum_iff.mp hfin

private lemma bivCoeff_genFunJ_diag_eq {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    ((bivCoeff (n - m) m genFunJ : ℚ) : ℝ) =
      ((m : ℝ) ^ 2)⁻¹ * (recipBinom (n - m) m : ℝ) := by
  have hq : bivCoeff (n - m) m genFunJ = ((m : ℚ) ^ 2)⁻¹ * recipBinom (n - m) m := by
    rw [bivCoeff_genFunJ, ite_eq_right (by omega), recipBinom_def, recipBinom_def]
    have hch := Nat.add_one_mul_choose_eq (n - m - 1) (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n - m), Nat.sub_add_cancel hm] at hch
    have hchQ : (((n - m : ℕ) : ℚ) * ((n - m - 1).choose (m - 1) : ℚ)) =
        ((n - m).choose m : ℚ) * (m : ℚ) := by exact_mod_cast hch
    have hden : ((n - m - 1).choose (m - 1) : ℚ) * (((n - m : ℕ) : ℚ) * (m : ℚ)) =
        ((n - m).choose m : ℚ) * (m : ℚ) ^ 2 := by
      calc
        ((n - m - 1).choose (m - 1) : ℚ) * (((n - m : ℕ) : ℚ) * (m : ℚ))
          = (((n - m : ℕ) : ℚ) * ((n - m - 1).choose (m - 1) : ℚ)) * (m : ℚ) := by ring
        _ = ((n - m).choose m : ℚ) * (m : ℚ) * (m : ℚ) := by rw [hchQ]
        _ = ((n - m).choose m : ℚ) * (m : ℚ) ^ 2 := by ring
    rw [← mul_inv, ← mul_inv]
    congr 1
    linear_combination hden
  rw [hq]
  push_cast
  rfl

end Helpers

/-! ### Example 1: Row Sum with Weight $2^{-n}$ (lines 1059--1072) -/

section Example1

/-- Closed-form evaluation of $A(1/2, 1)$ in both printed forms:
$A(1/2, 1) = \frac{4\log 4}{9} + \frac{8}{3} = \frac{8}{3} + \frac{8\log 2}{9}$. -/
theorem example1_genFunA_half_one_eq :
    genFunAReal (1 / 2) 1 = 4 * Real.log 4 / 9 + 8 / 3 ∧
    genFunAReal (1 / 2) 1 = 8 / 3 + 8 * Real.log 2 / 9 := by
  have h1 : genFunAReal (1 / 2) 1 = 4 * Real.log 4 / 9 + 8 / 3 := by
    rw [genFunAReal_def,
      show (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * 1) = (4 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- Example 1 (lines 1059--1072):
$\sum_{n \ge 0} 2^{-n} \sum_{m=0}^n \binom{n}{m}^{-1} = \frac{8}{3} + \frac{8\log 2}{9} =
\frac{4\log 4}{9} + \frac{8}{3}$. -/
theorem example1_row_sum_half :
    HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℝ))
      (8 / 3 + 8 * Real.log 2 / 9) ∧
    HasSum
      (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1),
        (recipBinom n m : ℝ) * (1 / 2 : ℝ) ^ n * (1 : ℝ) ^ m)
      (4 * Real.log 4 / 9 + 8 / 3) := by
  have hbase :=
    (genFunA_real_hasSum conv_domain_half_one.1 conv_domain_half_one.2.1
      conv_domain_half_one.2.2).2
  refine ⟨?_, example1_genFunA_half_one_eq.1 ▸ hbase⟩
  rw [← example1_genFunA_half_one_eq.2]
  refine hbase.congr_fun fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [one_pow, mul_one, one_div]
  ring

end Example1

/-! ### Example 2: Double Sum with Dilogarithm and Erratum 11 (lines 1074--1084) -/

section Example2

/-- Repaired closed-form evaluation of $J(1/2, 1/2)$:
$J(1/2, 1/2) = 2\mathrm{Li}_2(5/8) + (\log 2)^2 - \frac{\pi^2}{6}$. -/
theorem example2_genFunJ_half_half_eq :
    genFunJReal (1 / 2) (1 / 2) =
      2 * MultipleZeta.polylog 2 (5 / 8) + (Real.log 2) ^ 2 - Real.pi ^ 2 / 6 := by
  rw [genFunJReal_def,
    show (1 / 2 : ℝ) * (1 + (1 - 1 / 2 : ℝ) * (1 / 2)) = 5 / 8 by norm_num,
    MultipleZeta.polylog_two_one_half]
  ring

/-- Example 2 (lines 1074--1084): diagonal `HasSum` evaluation
$\sum_{n \ge 1} 2^{-n} \sum_{m=1}^{\lfloor n/2 \rfloor} \frac{1}{m^2 \binom{n - m}{m}} =
2\mathrm{Li}_2(5/8) + (\log 2)^2 - \frac{\pi^2}{6}$,
stated in both the `(n + 1)`-shifted and `n`-indexed forms. -/
theorem example2_diag_sum_half_half :
    HasSum
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.Icc 1 ((n + 1) / 2),
          ((m : ℝ) ^ 2 * (((n + 1 - m).choose m : ℚ) : ℝ))⁻¹)
      (2 * MultipleZeta.polylog 2 (5 / 8) + (Real.log 2) ^ 2 - Real.pi ^ 2 / 6) ∧
    HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else
        (2 : ℝ)⁻¹ ^ n *
          ∑ m ∈ Finset.Icc 1 (n / 2), ((m : ℝ) ^ 2)⁻¹ * (recipBinom (n - m) m : ℝ))
      (2 * MultipleZeta.polylog 2 (5 / 8) + (Real.log 2) ^ 2 - Real.pi ^ 2 / 6) := by
  have hbiv := (genFunJ_real_hasSum (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)).1
  have hdiag := hasSum_diag_of_biv hbiv
  have hindexed : HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else
        (2 : ℝ)⁻¹ ^ n *
          ∑ m ∈ Finset.Icc 1 (n / 2), ((m : ℝ) ^ 2)⁻¹ * (recipBinom (n - m) m : ℝ))
      (2 * MultipleZeta.polylog 2 (5 / 8) + (Real.log 2) ^ 2 - Real.pi ^ 2 / 6) := by
    rw [← example2_genFunJ_half_half_eq]
    refine hdiag.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Finset.mul_sum]
      have hsub : Finset.Icc 1 ((k + 1) / 2) ⊆ Finset.range (k + 2) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_Icc.mp hm
        have hpow : (1 / 2 : ℝ) ^ (k + 1 - m) * (1 / 2 : ℝ) ^ m = (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), one_div]
        rw [mul_assoc, hpow, bivCoeff_genFunJ_diag_eq hm'.1 (by omega)]
        ring
      · intro m hm hnot
        have hm' := Finset.mem_range.mp hm
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hgt : (k + 1) / 2 < m := hnot (Nat.pos_of_ne_zero hm0)
          dsimp only
          rw [bivCoeff_genFunJ]
          split_ifs with hz
          · simp
          · rw [recipBinom_of_lt (by omega)]
            simp
  refine ⟨?_, hindexed⟩
  have hshift := (hasSum_nat_add_iff' 1).mpr hindexed
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [recipBinom_def, Rat.cast_inv, mul_inv_rev, mul_comm]

private lemma neg_log_one_sub_div_intervalIntegrable :
    IntervalIntegrable (fun u : ℝ ↦ -Real.log (1 - u) / u) volume 0 1 := by
  have hleft : IntervalIntegrable (fun u : ℝ ↦ -Real.log (1 - u) / u) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hcont : ContinuousOn (fun u : ℝ ↦ -Real.log (1 - u) / u) (Ioc (0 : ℝ) (1 / 2)) :=
      ContinuousOn.div (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun u hu ↦ by
        linarith [hu.2])) continuousOn_id fun u hu ↦ hu.1.ne'
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hcont.aestronglyMeasurable measurableSet_Ioc) 2 ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hnonneg : 0 ≤ -Real.log (1 - u) / u :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1u.le (by linarith [hu.1]))) hu.1.le
    have hle : -Real.log (1 - u) / u ≤ 2 := by
      rw [div_le_iff₀ hu.1]
      have hlog := Real.neg_log_one_sub_le_add_two_mul_sq hu.2
      nlinarith [hu.1, hu.2]
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have hright : IntervalIntegrable (fun u : ℝ ↦ -Real.log (1 - u) / u) volume (1 / 2) 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (1 / 2) 1 := by
      have h :=
        (intervalIntegral.intervalIntegrable_log' (a := (1 / 2 : ℝ)) (b := 0)).comp_sub_left 1
      norm_num at h
      exact h
    have hinv : ContinuousOn (fun u : ℝ ↦ -(u⁻¹)) (uIcc (1 / 2 : ℝ) 1) :=
      (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ by
        rw [uIcc_of_le (by norm_num)] at hu
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)).neg
    refine (hlog.mul_continuousOn hinv).congr_ae ?_
    filter_upwards with u
    ring
  exact hleft.trans hright

private lemma integral_neg_log_one_sub_div_zero_one :
    ∫ u in (0 : ℝ)..1, -Real.log (1 - u) / u = Real.pi ^ 2 / 6 := by
  have hC : ((∫ u in (0 : ℝ)..1, -Real.log (1 - u) / u : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..1, ((-Real.log (1 - u) / u : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.intervalIntegral_comp_comm
        neg_log_one_sub_div_intervalIntegrable).symm
  have hcongr : ∫ u in (0 : ℝ)..1, ((-Real.log (1 - u) / u : ℝ) : ℂ) =
      TauCeti.Polylog.polylog 2 1 := by
    rw [TauCeti.Polylog.polylog_two_eq_integral]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have h1u : 0 < 1 - u := by linarith [lt_of_le_of_ne hmem.2 hu]
    rw [mul_one, show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1u.le]
    push_cast
    rfl
  have hre := congrArg Complex.re (hC.trans (hcongr.trans TauCeti.Polylog.polylog_two_one))
  rw [Complex.ofReal_re, show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re] at hre
  exact hre

private lemma polylog_two_five_fourths_intervalIntegrable :
    IntervalIntegrable
      (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)) volume 0 1 := by
  have hleft : IntervalIntegrable
      (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)) volume 0 (4 / 5) := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ ((-Real.log (1 - u) / u : ℝ) : ℂ)) volume 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp neg_log_one_sub_div_intervalIntegrable.1,
        Complex.ofRealCLM.integrable_comp neg_log_one_sub_div_intervalIntegrable.2⟩
    have hcomp : IntervalIntegrable
        (fun t : ℝ ↦ ((-Real.log (1 - (5 / 4 : ℝ) * t) / ((5 / 4 : ℝ) * t) : ℝ) : ℂ))
        volume 0 (4 / 5) := by
      simpa [zero_div, show (1 : ℝ) / (5 / 4 : ℝ) = 4 / 5 by norm_num] using
        h1.comp_mul_left (c := (5 / 4 : ℝ))
    refine (hcomp.const_mul (5 / 4 : ℂ)).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 4 / 5 := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne45 ht
    rw [uIoc_of_le (by norm_num)] at ht
    have h1t : 0 < 1 - 5 / 4 * t := by linarith [lt_of_le_of_ne ht.2 hne45]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    rw [show (1 : ℂ) - (t : ℂ) * (5 / 4 : ℂ) = ((1 - 5 / 4 * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h1t.le]
    push_cast
    field_simp [ht0]
  have hright : IntervalIntegrable
      (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ))
      volume (4 / 5) 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log (5 / 4 * t - 1)) volume (4 / 5) 1 := by
      have h := intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1 / 4)
      have h2 := (h.comp_sub_right 1).comp_mul_left (c := (5 / 4 : ℝ))
      norm_num at h2
      exact h2
    have hlogC : IntervalIntegrable (fun t : ℝ ↦ (Real.log (5 / 4 * t - 1) : ℂ))
        volume (4 / 5) 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hlog.1, Complex.ofRealCLM.integrable_comp hlog.2⟩
    have hnum : IntervalIntegrable
        (fun t : ℝ ↦ -((Real.log (5 / 4 * t - 1) : ℂ) + (Real.pi : ℂ) * Complex.I))
        volume (4 / 5) 1 :=
      (hlogC.add (intervalIntegrable_const (c := (Real.pi : ℂ) * Complex.I))).neg
    have hinv : ContinuousOn (fun t : ℝ ↦ ((t : ℂ))⁻¹) (uIcc (4 / 5 : ℝ) 1) :=
      ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
    refine (hnum.mul_continuousOn hinv).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have hpos : 0 < 5 / 4 * t - 1 := by linarith [ht.1]
    rw [show (1 : ℂ) - (t : ℂ) * (5 / 4 : ℂ) = ((5 / 4 * t - 1 : ℝ) : ℂ) * (-1 : ℂ) by
        push_cast; ring,
      Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one]
    ring
  exact hleft.trans hright

private lemma re_polylog_two_five_fourths_ge :
    Real.pi ^ 2 / 6 ≤ (TauCeti.Polylog.polylog 2 (5 / 4 : ℂ)).re := by
  have hint := polylog_two_five_fourths_intervalIntegrable
  have hre_eq : (TauCeti.Polylog.polylog 2 (5 / 4 : ℂ)).re =
      ∫ t in (0 : ℝ)..1, ((-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)).re := by
    rw [TauCeti.Polylog.polylog_two_eq_integral]
    simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have hint_re : IntervalIntegrable
      (fun t : ℝ ↦ ((-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hint.1, Complex.reCLM.integrable_comp hint.2⟩
  have hmem : (4 / 5 : ℝ) ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; norm_num
  rw [hre_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_re.mono_set (uIcc_subset_uIcc_left hmem))
    (hint_re.mono_set (uIcc_subset_uIcc_right hmem))]
  have hleft_val :
      ∫ t in (0 : ℝ)..(4 / 5), ((-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)).re =
        Real.pi ^ 2 / 6 := by
    have hcongr :
        ∫ t in (0 : ℝ)..(4 / 5), ((-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)).re =
          ∫ t in (0 : ℝ)..(4 / 5), (5 / 4 : ℝ) * (-Real.log (1 - (5 / 4 * t)) / (5 / 4 * t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 4 / 5 := by rw [ae_iff]; simp
      filter_upwards [hne] with t hne45 ht
      rw [uIoc_of_le (by norm_num)] at ht
      have h1t : 0 < 1 - 5 / 4 * t := by linarith [lt_of_le_of_ne ht.2 hne45]
      have ht0 : t ≠ 0 := ht.1.ne'
      have hrew : (-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ) =
          ((-Real.log (1 - 5 / 4 * t) / t : ℝ) : ℂ) := by
        rw [show (1 : ℂ) - (t : ℂ) * (5 / 4 : ℂ) = ((1 - 5 / 4 * t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log h1t.le]
        push_cast
        rfl
      rw [hrew, Complex.ofReal_re]
      field_simp [ht0]
    rw [hcongr, intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 4 / 5)
        (fun u : ℝ ↦ -Real.log (1 - u) / u) (5 / 4 : ℝ),
      mul_zero, show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num,
      integral_neg_log_one_sub_div_zero_one]
  have hright_nonneg :
      0 ≤ ∫ t in (4 / 5 : ℝ)..1,
        ((-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)).re := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht45
    · simp
    · have hpos : 0 < 5 / 4 * t - 1 := by linarith
      have hle : 5 / 4 * t - 1 ≤ 1 / 4 := by linarith [ht.2]
      have hlog_neg : Real.log (5 / 4 * t - 1) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
      have hrew : (-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ) =
          -((Real.log (5 / 4 * t - 1) : ℂ) + (Real.pi : ℂ) * Complex.I) * ((t⁻¹ : ℝ) : ℂ) := by
        rw [show (1 : ℂ) - (t : ℂ) * (5 / 4 : ℂ) = ((5 / 4 * t - 1 : ℝ) : ℂ) * (-1 : ℂ) by
            push_cast; ring,
          Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one]
        push_cast
        ring
      have hre_val : ((-Complex.log (1 - (t : ℂ) * (5 / 4 : ℂ))) / (t : ℂ)).re =
          -Real.log (5 / 4 * t - 1) * t⁻¹ := by
        rw [hrew]; simp
      rw [hre_val]
      exact mul_nonneg (neg_nonneg.mpr hlog_neg) (inv_nonneg.mpr (by linarith : 0 ≤ t))
  linarith

private lemma five_fourths_not_summable :
    ¬ Summable fun n : ℕ ↦ (5 / 4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ (5 / 4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)
  have hmono : ∀ n : ℕ, 9 ≤ n → a 9 ≤ a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine ih.trans ?_
      have hk_r : (9 : ℝ) ≤ k := by exact_mod_cast hk
      have hratio : 1 ≤ (5 / 4 : ℝ) * ((k + 1 : ℝ) / (k + 2 : ℝ)) ^ 2 := by
        have hk1 : (0 : ℝ) < k + 1 := by linarith
        have hk2 : (0 : ℝ) < k + 2 := by linarith
        have h10 : (10 : ℝ) / 11 ≤ (k + 1 : ℝ) / (k + 2 : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hk2]
          linarith
        have hsq : ((10 : ℝ) / 11) ^ 2 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h10 2
        nlinarith
      have ha_pos : 0 ≤ a k := by dsimp only [a]; positivity
      have hstep : a (k + 1) = (5 / 4 : ℝ) * ((k + 1 : ℝ) / (k + 2 : ℝ)) ^ 2 * a k := by
        dsimp only [a]
        have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
        have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.cast_add_one, pow_succ]
        field_simp [hk1, hk2]
        ring
      rw [hstep]
      exact le_mul_of_one_le_left ha_pos hratio
  intro hs
  have hlim := hs.tendsto_atTop_zero
  have ha9 : 0 < a 9 := by dsimp only [a]; positivity
  have hle : a 9 ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨9, fun n hn ↦ hmono n hn⟩)
  linarith

/-- **Erratum 11 (line 1081)**: disproves the printed evaluation
$(\log 2)^2 + \mathrm{Li}_2(5/4) - \pi^2/6$ for $J(1/2, 1/2)$ in all three readings:
(1) the principal complex value has nonzero imaginary part $-\pi\log(5/4) \ne 0$;
(2) the real dilogarithm power series diverges at $z = 5/4$;
(3) the real part is strictly larger than `genFunJReal (1 / 2) (1 / 2)` (hence unequal). -/
theorem erratum_example2_rhs_ne :
    ((Real.log 2 : ℂ) ^ 2 + TauCeti.Polylog.polylog 2 (5 / 4 : ℂ) -
        (Real.pi : ℂ) ^ 2 / 6) ≠ (genFunJReal (1 / 2) (1 / 2) : ℂ) ∧
    (¬ Summable fun n : ℕ ↦ (5 / 4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) ∧
    genFunJReal (1 / 2) (1 / 2) <
      (Real.log 2) ^ 2 + (TauCeti.Polylog.polylog 2 (5 / 4 : ℂ)).re - Real.pi ^ 2 / 6 ∧
    (Real.log 2) ^ 2 + (TauCeti.Polylog.polylog 2 (5 / 4 : ℂ)).re - Real.pi ^ 2 / 6 ≠
      genFunJReal (1 / 2) (1 / 2) := by
  have him_ne : ((Real.log 2 : ℂ) ^ 2 + TauCeti.Polylog.polylog 2 (5 / 4 : ℂ) -
      (Real.pi : ℂ) ^ 2 / 6) ≠ (genFunJReal (1 / 2) (1 / 2) : ℂ) := by
    intro h
    have him := congrArg Complex.im h
    have h1 : ((Real.log 2 : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have h2 : ((Real.pi : ℂ) ^ 2 / 6).im = 0 := by
      rw [show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    have h3 : (TauCeti.Polylog.polylog 2 (5 / 4 : ℂ)).im = -Real.pi * Real.log (5 / 4) := by
      simpa using TauCeti.Polylog.im_polylog_two_ofReal_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4)
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, h1, h2, h3] at him
    have hlog54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
    nlinarith [Real.pi_pos]
  have htail := MultipleZeta.polylog_two_sub_sum_Icc_le
    (x := (5 / 8 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have hsum3 : ∑ j ∈ Finset.Icc (1 : ℕ) 3, (5 / 8 : ℝ) ^ j / (j : ℝ) ^ 2 = 3455 / 4608 := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_self, Finset.sum_singleton]
    norm_num
  rw [hsum3] at htail
  have hpoly_ub : 2 * MultipleZeta.polylog 2 (5 / 8) < Real.pi ^ 2 / 6 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi2 : (3.14 : ℝ) ^ 2 / 6 < Real.pi ^ 2 / 6 := by nlinarith
    linarith
  have hlt : genFunJReal (1 / 2) (1 / 2) <
      (Real.log 2) ^ 2 + (TauCeti.Polylog.polylog 2 (5 / 4 : ℂ)).re - Real.pi ^ 2 / 6 := by
    rw [example2_genFunJ_half_half_eq]
    linarith [re_polylog_two_five_fourths_ge]
  exact ⟨him_ne, five_fourths_not_summable, hlt, hlt.ne'⟩

end Example2

/-! ### Example 3: Sum Using $K(x, y)$ and Erratum 12 (lines 1086--1095) -/

section Example3

/-- Closed-form evaluation of $K(1/2, 1/2)$:
$K(1/2, 1/2) = -\frac{16\log 3}{5} + 2(\log 2)^2 + \frac{28\log 2}{5} +
4\mathrm{Li}_2(5/8) - \frac{\pi^2}{3}$. -/
theorem example3_genFunK_half_half_eq :
    genFunKReal (1 / 2) (1 / 2) =
      -16 * Real.log 3 / 5 + 2 * (Real.log 2) ^ 2 + 28 * Real.log 2 / 5 +
        4 * MultipleZeta.polylog 2 (5 / 8) - Real.pi ^ 2 / 3 := by
  rw [genFunKReal_def,
    show (1 + (1 - 2 * (1 / 2 : ℝ)) * (1 / 2)) = 1 by norm_num,
    show (1 / 2 : ℝ) * (1 + (1 - 1 / 2 : ℝ) * (1 / 2)) = 5 / 8 by norm_num,
    show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num,
    show (1 - (5 / 8 : ℝ)) = 3 / 8 by norm_num,
    Real.log_inv,
    Real.log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
    Real.log_pow, MultipleZeta.polylog_two_one_half]
  push_cast
  ring

/-- Row-grouped `HasSum` evaluation of $K(1/2, 1/2)$:
$\sum_{n \ge 0} 2^{-n} \sum_{m=1}^{n+1} \frac{2^{-m}}{m \binom{n}{m - 1}} = K(1/2, 1/2)$. -/
theorem example3_row_sum_half_half :
    HasSum
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n *
        ∑ m ∈ Finset.Icc 1 (n + 1),
          ((m : ℝ) * (n.choose (m - 1) : ℝ))⁻¹ * (2 : ℝ)⁻¹ ^ m)
      (genFunKReal (1 / 2) (1 / 2)) := by
  have hrow := (genFunK_real_hasSum (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  refine hrow.congr_fun fun n ↦ ?_
  rw [Finset.range_eq_Ico]
  have hsplit : Finset.Ico 0 (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunK, ite_eq_left rfl, Rat.cast_zero,
    zero_mul, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.mp hm
  rw [bivCoeff_genFunK, ite_eq_right (by omega), recipBinom_def]
  push_cast
  rw [one_div, mul_inv_rev]
  ring

/-- Example 3 (repaired diagonal form matching $S_{14}(1/2)$):
$\sum_{n \ge 1} 2^{-n} \sum_{m=1}^{\lfloor (n + 1)/2 \rfloor}
\frac{1}{m \binom{n - m}{m - 1}} = K(1/2, 1/2)$,
stated in both the `(n + 1)`-shifted and `n`-indexed forms. -/
theorem example3_repaired_diag_sum_half_half :
    HasSum
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.Icc 1 ((n + 2) / 2),
          ((m : ℝ) * (((n + 1 - m).choose (m - 1) : ℚ) : ℝ))⁻¹)
      (genFunKReal (1 / 2) (1 / 2)) ∧
    HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else
        (2 : ℝ)⁻¹ ^ n *
          ∑ m ∈ Finset.Icc 1 ((n + 1) / 2),
            ((m : ℝ)⁻¹ * (recipBinom (n - m) (m - 1) : ℝ)))
      (genFunKReal (1 / 2) (1 / 2)) := by
  have hbiv := (genFunK_real_hasSum (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hdiag := hasSum_diag_of_biv hbiv
  have hindexed : HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else
        (2 : ℝ)⁻¹ ^ n *
          ∑ m ∈ Finset.Icc 1 ((n + 1) / 2),
            ((m : ℝ)⁻¹ * (recipBinom (n - m) (m - 1) : ℝ)))
      (genFunKReal (1 / 2) (1 / 2)) := by
    refine hdiag.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Finset.mul_sum]
      have hsub : Finset.Icc 1 ((k + 2) / 2) ⊆ Finset.range (k + 2) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_Icc.mp hm
        have hpow : (1 / 2 : ℝ) ^ (k + 1 - m) * (1 / 2 : ℝ) ^ m = (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), one_div]
        rw [mul_assoc, hpow, bivCoeff_genFunK, ite_eq_right (by omega)]
        push_cast
        ring
      · intro m hm hnot
        have hm' := Finset.mem_range.mp hm
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hgt : (k + 2) / 2 < m := hnot (Nat.pos_of_ne_zero hm0)
          rw [bivCoeff_genFunK, ite_eq_right hm0, recipBinom_of_lt (by omega)]
          simp
  refine ⟨?_, hindexed⟩
  have hshift := (hasSum_nat_add_iff' 1).mpr hindexed
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [recipBinom_def, Rat.cast_inv, mul_inv_rev, mul_comm]

/-- **Erratum 12 (line 1089)**:
(1) the printed binomial coefficient $\binom{n - m + 1}{m - 1}$ vanishes at $n = 1, m = 2$ and
whenever $\lfloor (n + 2) / 2 \rfloor < m \le n + 1$;
(2) under `recipBinom`, the printed LHS sums to $2 K(1/2, 1/2) - 1$, which is strictly greater
than and unequal to $K(1/2, 1/2)$ since $1 < K(1/2, 1/2)$. -/
theorem erratum_example3_printed_lhs_ne :
    ((1 + 1 - 2).choose (2 - 1) = 0 ∧
      ∀ n m : ℕ, (n + 2) / 2 < m → m ≤ n + 1 → (n + 1 - m).choose (m - 1) = 0) ∧
    HasSum
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.Icc 1 (n + 2),
          ((m : ℝ)⁻¹ * (recipBinom (n + 2 - m) (m - 1) : ℝ)))
      (2 * genFunKReal (1 / 2) (1 / 2) - 1) ∧
    genFunKReal (1 / 2) (1 / 2) < 2 * genFunKReal (1 / 2) (1 / 2) - 1 ∧
    2 * genFunKReal (1 / 2) (1 / 2) - 1 ≠ genFunKReal (1 / 2) (1 / 2) := by
  have hvan : ∀ n m : ℕ, (n + 2) / 2 < m → m ≤ n + 1 → (n + 1 - m).choose (m - 1) = 0 :=
    fun n m h1 h2 ↦ Nat.choose_eq_zero_of_lt (by omega)
  have hdiag := example3_repaired_diag_sum_half_half.1
  let d : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) *
    ∑ m ∈ Finset.Icc 1 ((k + 2) / 2), ((m : ℝ) * (((k + 1 - m).choose (m - 1) : ℚ) : ℝ))⁻¹
  have hd0 : d 0 = 1 / 2 := by
    dsimp only [d]
    norm_num [Finset.Icc_self]
  have hshift := ((hasSum_nat_add_iff' 1).mpr hdiag).mul_left 2
  rw [Finset.sum_range_one] at hshift
  change HasSum (fun n : ℕ ↦ 2 * d (n + 1)) (2 * (genFunKReal (1 / 2) (1 / 2) - d 0)) at hshift
  rw [hd0, show 2 * (genFunKReal (1 / 2) (1 / 2) - 1 / 2) =
    2 * genFunKReal (1 / 2) (1 / 2) - 1 by ring] at hshift
  have hprinted : HasSum
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.Icc 1 (n + 2), ((m : ℝ)⁻¹ * (recipBinom (n + 2 - m) (m - 1) : ℝ)))
      (2 * genFunKReal (1 / 2) (1 / 2) - 1) := by
    refine hshift.congr_fun fun n ↦ ?_
    dsimp only [d]
    have hpow : 2 * (2 : ℝ)⁻¹ ^ (n + 1 + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [pow_succ', ← mul_assoc]; norm_num
    rw [← mul_assoc, hpow]
    congr 1
    have hsub : Finset.Icc 1 ((n + 3) / 2) ⊆ Finset.Icc 1 (n + 2) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [show n + 1 + 2 = n + 3 by omega, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [recipBinom_def, Rat.cast_inv, mul_inv_rev, mul_comm]
    · intro m hm hnot
      have hm' := Finset.mem_Icc.mp hm
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      have hgt : (n + 3) / 2 < m := hnot hm'.1
      rw [recipBinom_of_lt (by omega), Rat.cast_zero, mul_zero]
  have hgt1 : 1 < genFunKReal (1 / 2) (1 / 2) := by
    have hnn : ∀ n : ℕ, 0 ≤ d n := fun n ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ by positivity)
    have hpart := hdiag.summable.sum_le_tsum (Finset.range 4) (fun n _ ↦ hnn n)
    rw [hdiag.tsum_eq] at hpart
    have h4 : ∑ n ∈ Finset.range 4, d n = 65 / 64 := by
      dsimp only [d]
      norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top]
    linarith
  exact ⟨⟨by decide, hvan⟩, hprinted, by linarith, by linarith⟩

end Example3

end Papers.arxiv_2602_07822
