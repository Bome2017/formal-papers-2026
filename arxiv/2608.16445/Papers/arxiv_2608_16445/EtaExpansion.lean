module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.EtaFourStep

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cumulative Derivative Expansion Across Escape

This module formalizes Lemma `\label{lem:eta^k}` (`exists_norm_deriv_iterExp_ge_eta_pow`) of
Subsection 3.2 (`lines 421--497`) of `arXiv:2608.16445`, partitioning an escaping trajectory
$z, f(z), \dots, f^{\tau_M(z)}(z)$ into three types of expanding sectors so that
$|(\exp^{[\tau_M(z) + j]})'(z)| \ge \eta^{\tau_M(z) + j}$ for some $j \in \{0, 1, 2\}$ (in fact
$j \in \{0, 1\}$).

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsection 3.2):

* `\label{lem:eta^k}` (`lines 421--497`): `exists_norm_deriv_iterExp_ge_eta_pow` (note that the
  auxiliary half-plane condition $\mathrm{Re}(f^{\tau(z)+j}(z)) \ge M$ for $j \in \{0, 1, 2\}$
  can fail when $\mathrm{Im}(f^{\tau(z)}(z)) \approx \pi$; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology
/-! ### Lemma `\label{lem:eta^k}`: Cumulative Derivative Growth Across Escape -/

private noncomputable def sectorConstA : ℝ :=
  2 / 2425

private lemma sectorConstA_pos : 0 < sectorConstA := by
  dsimp [sectorConstA]
  norm_num

private lemma iterRealExp_four_ge_bound : (3813300 : ℝ) ≤ iterRealExp 4 0 := by
  have he1 : (2718281 / 1000000 : ℝ) ≤ iterRealExp 2 0 := by
    rw [iterRealExp_succ, iterRealExp_succ, iterRealExp_zero, Real.exp_zero]
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 10
    have hsum : (2718281 / 1000000 : ℝ) ≤
        ∑ i ∈ Finset.range 10, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  have he2 : (151541 / 10000 : ℝ) ≤ iterRealExp 3 0 := by
    rw [iterRealExp_succ]
    have hdiv16 : ∑ i ∈ Finset.range 8, ((2718281 / 1000000 : ℝ) / 16) ^ i / (Nat.factorial i : ℝ) ≤
        Real.exp ((2718281 / 1000000 : ℝ) / 16) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 8
    have hbase : (1185177 / 1000000 : ℝ) ≤
        ∑ i ∈ Finset.range 8, ((2718281 / 1000000 : ℝ) / 16) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hp16 : (151541 / 10000 : ℝ) ≤ (1185177 / 1000000 : ℝ) ^ 16 := by norm_num
    have hexp16 : (151541 / 10000 : ℝ) ≤ Real.exp ((2718281 / 1000000 : ℝ) / 16) ^ 16 :=
      hp16.trans (pow_le_pow_left₀ (by positivity) (hbase.trans hdiv16) 16)
    have hexp_mul : Real.exp ((2718281 / 1000000 : ℝ) / 16) ^ 16 =
        Real.exp (2718281 / 1000000 : ℝ) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp_mul] at hexp16
    exact hexp16.trans (Real.exp_le_exp.mpr he1)
  rw [iterRealExp_succ]
  have hdiv : ∑ i ∈ Finset.range 8, ((151541 / 10000 : ℝ) / 64) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp ((151541 / 10000 : ℝ) / 64) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 8
  have hbase : (1267165 / 1000000 : ℝ) ≤
      ∑ i ∈ Finset.range 8, ((151541 / 10000 : ℝ) / 64) ^ i / (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hp2 : (1605707 / 1000000 : ℝ) ≤ (1267165 / 1000000 : ℝ) ^ 2 := by norm_num
  have hp4 : (2578294 / 1000000 : ℝ) ≤ (1267165 / 1000000 : ℝ) ^ 4 := by nlinarith
  have hp8 : (664759 / 100000 : ℝ) ≤ (1267165 / 1000000 : ℝ) ^ 8 := by nlinarith
  have hp16 : (4419 / 100 : ℝ) ≤ (1267165 / 1000000 : ℝ) ^ 16 := by nlinarith
  have hp32 : (195275 / 100 : ℝ) ≤ (1267165 / 1000000 : ℝ) ^ 32 := by nlinarith
  have hp64 : (3813300 : ℝ) ≤ (1267165 / 1000000 : ℝ) ^ 64 := by nlinarith
  have hexp64 : (3813300 : ℝ) ≤ Real.exp ((151541 / 10000 : ℝ) / 64) ^ 64 :=
    hp64.trans (pow_le_pow_left₀ (by positivity) (hbase.trans hdiv) 64)
  have hexp_mul : Real.exp ((151541 / 10000 : ℝ) / 64) ^ 64 = Real.exp (151541 / 10000 : ℝ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp_mul] at hexp64
  exact hexp64.trans (Real.exp_le_exp.mpr he2)

private lemma real_exp_one_le : Real.exp 1 ≤ 272 / 100 := by
  have hup := exp_upper_rat_eight (x := 1) (r := 1) zero_le_one (by norm_num) le_rfl
  have hbase : ∑ i ∈ Finset.range 7, ((1 : ℝ) / 32) ^ i / (Nat.factorial i : ℝ) +
      ((1 : ℝ) / 32) ^ 7 / 2520 ≤ 103175 / 100000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hp2 : (103175 / 100000 : ℝ) ^ 2 ≤ 106451 / 100000 := by norm_num
  have hp4 : (103175 / 100000 : ℝ) ^ 4 ≤ 113319 / 100000 := by nlinarith
  have hp8 : (103175 / 100000 : ℝ) ^ 8 ≤ 128412 / 100000 := by nlinarith
  have hp16 : (103175 / 100000 : ℝ) ^ 16 ≤ 164897 / 100000 := by nlinarith
  have hpow : (103175 / 100000 : ℝ) ^ 32 < 272 / 100 := by nlinarith
  rw [polyExpPosHi_def] at hup
  exact hup.trans ((pow_le_pow_left₀ (by positivity) hbase 32).trans hpow.le)

private lemma real_exp_pi_div_three_le : Real.exp (Real.pi / 3) ≤ 2852 / 1000 := by
  have hpi_lt : Real.pi < 31416 / 10000 := by
    have := Real.pi_lt_d4; norm_num at this; linarith
  have hup := exp_upper_rat_eight (x := Real.pi / 3) (r := 10472 / 10000)
    (by positivity) (by norm_num) (by linarith)
  have hbase : ∑ i ∈ Finset.range 7, ((10472 / 10000 : ℝ) / 32) ^ i / (Nat.factorial i : ℝ) +
      ((10472 / 10000 : ℝ) / 32) ^ 7 / 2520 ≤ 103327 / 100000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hp2 : (103327 / 100000 : ℝ) ^ 2 ≤ 106765 / 100000 := by norm_num
  have hp4 : (103327 / 100000 : ℝ) ^ 4 ≤ 113988 / 100000 := by nlinarith
  have hp8 : (103327 / 100000 : ℝ) ^ 8 ≤ 129933 / 100000 := by nlinarith
  have hp16 : (103327 / 100000 : ℝ) ^ 16 ≤ 168826 / 100000 := by nlinarith
  have hpow : (103327 / 100000 : ℝ) ^ 32 < 2852 / 1000 := by nlinarith
  rw [polyExpPosHi_def] at hup
  exact hup.trans ((pow_le_pow_left₀ (by positivity) hbase 32).trans hpow.le)

private lemma real_exp_pi_div_six_le : Real.exp (Real.pi / 6) ≤ 171 / 100 := by
  have hpi_lt : Real.pi < 31416 / 10000 := by
    have := Real.pi_lt_d4; norm_num at this; linarith
  have hup := exp_upper_rat_eight (x := Real.pi / 6) (r := 53 / 100)
    (by positivity) (by norm_num) (by linarith)
  have hbase : ∑ i ∈ Finset.range 7, ((53 / 100) / 32 : ℝ) ^ i / (Nat.factorial i : ℝ) +
      ((53 / 100) / 32 : ℝ) ^ 7 / 2520 ≤ 101671 / 100000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hp2 : (101671 / 100000 : ℝ) ^ 2 ≤ 10337 / 10000 := by norm_num
  have hp4 : (101671 / 100000 : ℝ) ^ 4 ≤ 10686 / 10000 := by nlinarith
  have hp8 : (101671 / 100000 : ℝ) ^ 8 ≤ 11420 / 10000 := by nlinarith
  have hp16 : (101671 / 100000 : ℝ) ^ 16 ≤ 130417 / 100000 := by nlinarith
  have hpow : (101671 / 100000 : ℝ) ^ 32 < 171 / 100 := by nlinarith
  rw [polyExpPosHi_def] at hup
  exact hup.trans ((pow_le_pow_left₀ (by positivity) hbase 32).trans hpow.le)

private lemma real_exp_neg_five_halves_lt : Real.exp (-5 / 2) < 9 / 100 := by
  have hlo : (100 / 9 : ℝ) < Real.exp (5 / 2) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (5 / 2 : ℝ)) (by norm_num) 6
    have hsum : (100 / 9 : ℝ) < ∑ i ∈ Finset.range 6, (5 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  rw [show (-5 / 2 : ℝ) = -(5 / 2) by ring, Real.exp_neg]
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 100 / 9) hlo
  norm_num at hinv
  exact hinv

private lemma real_exp_09_le : Real.exp (9 / 100 : ℝ) ≤ 11 / 10 := by
  have h := Real.add_one_le_exp (-(9 / 100 : ℝ))
  rw [Real.exp_neg] at h
  have h1 : ((11 / 10 : ℝ))⁻¹ ≤ (Real.exp (9 / 100 : ℝ))⁻¹ := by linarith
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h1

private lemma real_exp_01_le : Real.exp (1 / 10 : ℝ) ≤ 111 / 100 := by
  have h := Real.add_one_le_exp (-(1 / 20 : ℝ))
  rw [Real.exp_neg] at h
  have h1 : ((20 / 19 : ℝ))⁻¹ ≤ (Real.exp (1 / 20 : ℝ))⁻¹ := by linarith
  have h2 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 :=
    (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h1
  have hsq : Real.exp (1 / 10 : ℝ) = Real.exp (1 / 20 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 20 : ℝ)]

private lemma real_exp_two_lt_ten : Real.exp 2 < 10 := by
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he2]
  nlinarith [real_exp_one_le, Real.exp_pos 1]

private lemma sectorConstA_mul_rpow_iterRealExp_ge :
    ∀ t : ℕ, 4 ≤ t → etaConst ^ (t + 1) ≤ sectorConstA * Real.sqrt (iterRealExp t 0)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by
    have hsqrt : (195275 / 100 : ℝ) ≤ Real.sqrt (iterRealExp 4 0) := by
      rw [Real.le_sqrt (by norm_num) (iterRealExp_zero_pos 3).le]
      linarith [iterRealExp_four_ge_bound]
    have hmul : etaConst ^ 5 ≤ sectorConstA * (195275 / 100 : ℝ) := by
      rw [etaConst_def, sectorConstA]
      norm_num
    exact hmul.trans (mul_le_mul_of_nonneg_left hsqrt sectorConstA_pos.le)
  | t + 5, _ => by
    have ih := sectorConstA_mul_rpow_iterRealExp_ge (t + 4) (by omega)
    set x : ℝ := sectorConstA * Real.sqrt (iterRealExp (t + 4) 0)
    have heta5_ge : (1 : ℝ) ≤ etaConst ^ 5 := one_le_pow₀ one_lt_etaConst.le
    have heta_pow : etaConst ^ 5 ≤ etaConst ^ (t + 5) :=
      pow_le_pow_right₀ one_lt_etaConst.le (by omega)
    have hx1 : 1 ≤ x := heta5_ge.trans (heta_pow.trans ih)
    have hnonneg : 0 ≤ iterRealExp (t + 4) 0 := (iterRealExp_zero_pos (t + 3)).le
    have hsq : iterRealExp (t + 4) 0 = (x / sectorConstA) ^ 2 := by
      have hx_div : x / sectorConstA = Real.sqrt (iterRealExp (t + 4) 0) := by
        dsimp [x]; field_simp [sectorConstA_pos.ne']
      rw [hx_div, Real.sq_sqrt hnonneg]
    have hrpow_next : Real.sqrt (iterRealExp (t + 5) 0) =
        Real.exp ((1 / 2 : ℝ) * iterRealExp (t + 4) 0) := by
      rw [iterRealExp_succ]
      have hpos : 0 < Real.exp ((1 / 2 : ℝ) * iterRealExp (t + 4) 0) := Real.exp_pos _
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le hpos.le, ← Real.exp_add]
      ring_nf
    rw [hrpow_next, hsq]
    set u : ℝ := (1 / 2 : ℝ) * (x / sectorConstA) ^ 2
    have hexp_u : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hlin : etaConst * x ≤ sectorConstA * u := by
      dsimp [u, sectorConstA]; rw [etaConst_def]; nlinarith
    calc etaConst ^ (t + 5 + 1)
        = etaConst * etaConst ^ (t + 5) := by ring
      _ ≤ etaConst * x := mul_le_mul_of_nonneg_left ih etaConst_pos.le
      _ ≤ sectorConstA * u := hlin
      _ ≤ sectorConstA * Real.exp u := mul_le_mul_of_nonneg_left hexp_u sectorConstA_pos.le

private lemma deriv_iterExp_add (m n : ℕ) (z : ℂ) :
    deriv (iterExp (m + n)) z = deriv (iterExp n) (iterExp m z) * deriv (iterExp m) z := by
  have hfn : iterExp (m + n) = iterExp n ∘ iterExp m := by
    ext w
    rw [Function.comp_apply, add_comm, iterExp_add]
  rw [hfn, ((differentiableAt_iterExp n (iterExp m z)).hasDerivAt.comp z
    (differentiableAt_iterExp m z).hasDerivAt).deriv]

private lemma iterExp_one_mk (x y : ℝ) :
    iterExp 1 ⟨x, y⟩ = ⟨Real.exp x * Real.cos y, Real.exp x * Real.sin y⟩ := by
  rw [iterExp_succ, iterExp_zero]
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]

private lemma exists_closure_rect_mem_pos_neg (u : ℂ) :
    let R : Set ℂ := {w : ℂ | |w.re - u.re| < 1 / 2 ∧ |w.im - u.im| < Real.pi}
    (∃ w_pos ∈ closure R, iterExp 1 w_pos = ((Real.exp u.re : ℝ) : ℂ)) ∧
    (∃ w_neg ∈ closure R, iterExp 1 w_neg = ((-Real.exp u.re : ℝ) : ℂ)) := by
  intro R
  have hcl_R : closure R = {w : ℂ | |w.re - u.re| ≤ 1 / 2 ∧ |w.im - u.im| ≤ Real.pi} := by
    have hR_eq : R = Set.Ioo (u.re - 1 / 2) (u.re + 1 / 2) ×ℂ
        Set.Ioo (u.im - Real.pi) (u.im + Real.pi) := by
      ext w
      simp only [R, Set.mem_ofPred_eq, Complex.mem_reProdIm, Set.mem_Ioo, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;>
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [hR_eq, closure_reProdIm, closure_Ioo (by linarith),
      closure_Ioo (by linarith [Real.pi_pos])]
    ext w
    simp only [Set.mem_ofPred_eq, Complex.mem_reProdIm, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hs := mem_strip_stripIndex u
  rw [mem_strip_iff] at hs
  push_cast at hs
  constructor
  · refine ⟨⟨u.re, 2 * (stripIndex u : ℝ) * Real.pi⟩, ?_, ?_⟩
    · rw [hcl_R]
      refine ⟨by norm_num, ?_⟩
      dsimp only
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    · rw [iterExp_one_mk]
      have harg : 2 * (stripIndex u : ℝ) * Real.pi =
          0 + (stripIndex u : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_zero, Real.sin_zero]
      apply Complex.ext <;> simp [Complex.exp_ofReal_re]
  · rcases le_total u.im (2 * (stripIndex u : ℝ) * Real.pi) with hle | hge
    · refine ⟨⟨u.re, (2 * (stripIndex u : ℝ) - 1) * Real.pi⟩, ?_, ?_⟩
      · rw [hcl_R]
        refine ⟨by norm_num, ?_⟩
        dsimp only
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      · rw [iterExp_one_mk]
        have harg : (2 * (stripIndex u : ℝ) - 1) * Real.pi =
            -Real.pi + (stripIndex u : ℤ) * (2 * Real.pi) := by ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
          Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
        apply Complex.ext <;> simp [Complex.exp_ofReal_re]
    · refine ⟨⟨u.re, (2 * (stripIndex u : ℝ) + 1) * Real.pi⟩, ?_, ?_⟩
      · rw [hcl_R]
        refine ⟨by norm_num, ?_⟩
        dsimp only
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      · rw [iterExp_one_mk]
        have harg : (2 * (stripIndex u : ℝ) + 1) * Real.pi =
            Real.pi + (stripIndex u : ℤ) * (2 * Real.pi) := by ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
          Real.cos_pi, Real.sin_pi]
        apply Complex.ext <;> simp [Complex.exp_ofReal_re]

private lemma sector_type3_deriv_t (u : ℂ) {t : ℕ}
    (ht4 : 4 ≤ t)
    (ht_prev : ∀ m : ℕ, 1 ≤ m → m < t → Set.MapsTo (iterExp m)
      {w : ℂ | |w.re - u.re| < 1 / 2 ∧ |w.im - u.im| < Real.pi}
      (Metric.ball (iterExp (m - 1) 0) (Real.pi / 6)))
    {ξ : ℂ} (hξ_R : ξ ∈ {w : ℂ | |w.re - u.re| < 1 / 2 ∧ |w.im - u.im| < Real.pi})
    (hξ_deriv : (2 / 25 : ℝ) ≤ ‖deriv (iterExp t) ξ‖) :
    sectorConstA ≤ ‖deriv (iterExp t) u‖ := by
  let R : Set ℂ := {w : ℂ | |w.re - u.re| < 1 / 2 ∧ |w.im - u.im| < Real.pi}
  have hu_mem_R : u ∈ R := by simp [R, Real.pi_pos]
  have ht_split : t = (t - 2) + 2 := by omega
  have hderiv_decomp : ∀ w : ℂ, ‖deriv (iterExp t) w‖ =
      Real.exp (iterExp (t - 1) w).re * ‖deriv (iterExp (t - 2)) (Complex.exp w)‖ *
        Real.exp w.re := by
    intro w
    have h1 : deriv (iterExp t) w =
        deriv Complex.exp (iterExp (t - 1) w) * deriv (iterExp (t - 1)) w := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1]
      rw [deriv_iterExp_succ, Complex.deriv_exp, iterExp_succ]
    have h2 : deriv (iterExp (t - 1)) w =
        deriv (iterExp (t - 2)) (iterExp 1 w) * deriv (iterExp 1) w := by
      have ht2 : t - 1 = 1 + (t - 2) := by omega
      conv_lhs => rw [ht2]
      rw [deriv_iterExp_add]
    rw [h1, h2, Complex.deriv_exp, norm_mul, norm_mul, Complex.norm_exp]
    have hd1 : ‖deriv (iterExp 1) w‖ = Real.exp w.re := by
      rw [show iterExp 1 = Complex.exp from funext (iterExp_succ 0), Complex.deriv_exp,
        Complex.norm_exp]
    rw [hd1, iterExp_succ, iterExp_zero]
    ring
  have hmaps_expR : ∀ m ≤ t - 2,
      Set.MapsTo (iterExp m) (Complex.exp '' R) (Metric.ball (iterExp m 0) (Real.pi / 6)) := by
    rintro m hm _ ⟨w, hw, rfl⟩
    rw [← iterExp_succ']
    exact ht_prev (m + 1) (by omega) (by omega) hw
  have hdist_mid := norm_deriv_iterExp_le_mul_of_mapsTo_ball (n := t - 2) (by omega) hmaps_expR
    ⟨ξ, hξ_R, rfl⟩ ⟨u, hu_mem_R, rfl⟩
  have hr_ge : (171828 / 100000 : ℝ) ≤ iterRealExp (t - 2) 0 - iterRealExp (t - 3) 0 := by
    have h2_ge : 2 ≤ t - 2 := by omega
    have hmono_all : ∀ d : ℕ, iterRealExp 2 0 - iterRealExp 1 0 ≤
        iterRealExp (d + 2) 0 - iterRealExp (d + 1) 0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        have hstep : iterRealExp (d + 2) 0 - iterRealExp (d + 1) 0 ≤
            iterRealExp (d + 1 + 2) 0 - iterRealExp (d + 1 + 1) 0 := by
          let A : ℝ := iterRealExp (d + 1) 0
          let B : ℝ := iterRealExp (d + 2) 0
          have h1 : 1 ≤ B - A := by
            change 1 ≤ iterRealExp (d + 2) 0 - iterRealExp (d + 1) 0
            rw [iterRealExp_succ]
            linarith [Real.add_one_le_exp (iterRealExp (d + 1) 0)]
          have he_ge : (1 : ℝ) ≤ Real.exp A :=
            Real.one_le_exp (self_le_iterRealExp 0 (d + 1))
          have hlin := Real.add_one_le_exp (B - A)
          calc iterRealExp (d + 2) 0 - iterRealExp (d + 1) 0
              = B - A := rfl
            _ ≤ Real.exp A * (Real.exp (B - A) - 1) := by nlinarith
            _ = Real.exp B - Real.exp A := by
                rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
            _ = iterRealExp (d + 1 + 2) 0 - iterRealExp (d + 1 + 1) 0 := by
                have hL1 : iterRealExp (d + 1 + 2) 0 = Real.exp B := by
                  rw [show d + 1 + 2 = (d + 2) + 1 by omega, iterRealExp_succ]
                have hL2 : iterRealExp (d + 1 + 1) 0 = Real.exp A := by
                  rw [show d + 1 + 1 = (d + 1) + 1 by omega, iterRealExp_succ]
                rw [hL1, hL2]
        exact ihd.trans hstep
    have hmono_diff : iterRealExp 2 0 - iterRealExp 1 0 ≤
        iterRealExp (t - 2) 0 - iterRealExp (t - 3) 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h2_ge
      have hd3 : t - 3 = d + 1 := by omega
      rw [hd, hd3]
      exact hmono_all d
    have he1 : (271828 / 100000 : ℝ) ≤ iterRealExp 2 0 := by
      rw [iterRealExp_succ, iterRealExp_succ, iterRealExp_zero, Real.exp_zero]
      have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 10
      have hsum : (271828 / 100000 : ℝ) ≤
          ∑ i ∈ Finset.range 10, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
        simp [Finset.sum_range_succ]; norm_num
      linarith
    have he0 : iterRealExp 1 0 = 1 := by simp [iterRealExp_succ, iterRealExp_zero]
    linarith
  have htheta_le : Real.pi / (6 * (iterRealExp (t - 2) 0 - iterRealExp (t - 3) 0)) ≤
      314160 / 1030968 := by
    have hpi : Real.pi < 314160 / 100000 := by
      have := Real.pi_lt_d4; norm_num at this; linarith
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  set θ := Real.pi / (6 * (iterRealExp (t - 2) 0 - iterRealExp (t - 3) 0))
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_lt : θ < 1 := htheta_le.trans_lt (by norm_num)
  have hpow_le : ((1 + θ) / (1 - θ)) ^ 4 ≤ 25 / 2 := by
    have hfrac : (1 + θ) / (1 - θ) ≤
        (1 + (314160 / 1030968 : ℝ)) / (1 - (314160 / 1030968 : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hpow4 := pow_le_pow_left₀ (by positivity) hfrac 4
    norm_num at hpow4
    linarith
  have hre_first : Real.exp ξ.re ≤ Real.exp 1 * Real.exp u.re := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hξ_R.1).2])
  have hre_last : Real.exp (iterExp (t - 1) ξ).re ≤
      Real.exp (Real.pi / 3) * Real.exp (iterExp (t - 1) u).re := by
    have hξ_ball := ht_prev (t - 1) (by omega) (by omega) hξ_R
    have hu_ball := ht_prev (t - 1) (by omega) (by omega) hu_mem_R
    rw [Metric.mem_ball, dist_eq_norm, show t - 1 - 1 = t - 2 by omega,
      ← Complex.ofReal_zero, iterExp_ofReal] at hξ_ball hu_ball
    have h1 : (iterExp (t - 1) ξ).re - iterRealExp (t - 2) 0 ≤ Real.pi / 6 := by
      have := Complex.re_le_norm (iterExp (t - 1) ξ - ((iterRealExp (t - 2) 0 : ℝ) : ℂ))
      simpa using this.trans hξ_ball.le
    have h2 : iterRealExp (t - 2) 0 - (iterExp (t - 1) u).re ≤ Real.pi / 6 := by
      have := Complex.re_le_norm (((iterRealExp (t - 2) 0 : ℝ) : ℂ) - iterExp (t - 1) u)
      rw [norm_sub_rev] at this
      simpa using this.trans hu_ball.le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hconst_prod : Real.exp 1 * (25 / 2 : ℝ) * Real.exp (Real.pi / 3) ≤ 97 := by
    nlinarith [real_exp_one_le, real_exp_pi_div_three_le, Real.exp_pos 1,
      Real.exp_pos (Real.pi / 3)]
  have hprod_bound : ‖deriv (iterExp t) ξ‖ ≤ 97 * ‖deriv (iterExp t) u‖ := by
    rw [hderiv_decomp ξ, hderiv_decomp u]
    have hmid_le : ‖deriv (iterExp (t - 2)) (Complex.exp ξ)‖ ≤
        (25 / 2 : ℝ) * ‖deriv (iterExp (t - 2)) (Complex.exp u)‖ :=
      hdist_mid.2.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
    have h1 : Real.exp (iterExp (t - 1) ξ).re * ‖deriv (iterExp (t - 2)) (Complex.exp ξ)‖ ≤
        (Real.exp (Real.pi / 3) * Real.exp (iterExp (t - 1) u).re) *
          ((25 / 2 : ℝ) * ‖deriv (iterExp (t - 2)) (Complex.exp u)‖) :=
      mul_le_mul hre_last hmid_le (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hre_first (Real.exp_pos _).le (by positivity)
    have hrearr : (Real.exp (Real.pi / 3) * Real.exp (iterExp (t - 1) u).re) *
        ((25 / 2 : ℝ) * ‖deriv (iterExp (t - 2)) (Complex.exp u)‖) *
        (Real.exp 1 * Real.exp u.re) =
        (Real.exp 1 * (25 / 2 : ℝ) * Real.exp (Real.pi / 3)) *
        (Real.exp (iterExp (t - 1) u).re * ‖deriv (iterExp (t - 2)) (Complex.exp u)‖ *
          Real.exp u.re) := by ring
    rw [hrearr] at h2
    have hnonneg_u : 0 ≤ Real.exp (iterExp (t - 1) u).re *
        ‖deriv (iterExp (t - 2)) (Complex.exp u)‖ * Real.exp u.re := by positivity
    exact h2.trans (mul_le_mul_of_nonneg_right hconst_prod hnonneg_u)
  dsimp [sectorConstA]
  linarith

private lemma sector_type3_step {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {u : ℂ} (hu_lo : -Real.exp M ≤ u.re) (hu_lt : u.re < -3)
    (hesc_u : ∃ n : ℕ, iterExp n u ∈ closedRightHalfPlane M) :
    ∃ t : ℕ, 4 ≤ t ∧
      ((t ≤ escapeTime M u + 1 ∧ etaConst ^ (t + 1) ≤ ‖deriv (iterExp (t + 1)) u‖) ∨
       (t = escapeTime M u + 2 ∧ etaConst ^ t ≤ ‖deriv (iterExp t) u‖)) := by
  have hM_ge4 : iterRealExp 4 0 ≤ M := by
    rw [hM]
    rcases eq_or_lt_of_le hN_M with rfl | hlt
    · exact le_rfl
    · exact (iterRealExp_zero_strictMono hlt).le
  have hM_gt : (10000 : ℝ) < M := by linarith [iterRealExp_four_ge_bound]
  let R : Set ℂ := {w : ℂ | |w.re - u.re| < 1 / 2 ∧ |w.im - u.im| < Real.pi}
  have hu_mem_R : u ∈ R := by simp [R, Real.pi_pos]
  have hR_bdd : Bornology.IsBounded R := by
    refine (Metric.isBounded_iff_subset_closedBall u).mpr ⟨4, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖w - u‖ ^ 2 ≤ 4 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      have h1 : (w.re - u.re) ^ 2 ≤ (1 / 2) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hw.1.le)
      have h2 : (w.im - u.im) ^ 2 ≤ Real.pi ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos Real.pi_pos]; exact hw.2.le)
      have h3 : Real.pi ^ 2 ≤ (7 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d2]) 2
      linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))
  have hR_diam : Metric.diam R ≤ 64 / 10 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [Complex.dist_eq]
    have hre : |w₁.re - w₂.re| ≤ 1 := by
      have ha1 := abs_lt.mp hw₁.1
      have ha2 := abs_lt.mp hw₂.1
      rw [abs_le]; constructor <;> linarith
    have him : |w₁.im - w₂.im| ≤ 2 * Real.pi := by
      have ha1 := abs_lt.mp hw₁.2
      have ha2 := abs_lt.mp hw₂.2
      rw [abs_le]; constructor <;> linarith
    have hsq : ‖w₁ - w₂‖ ^ 2 ≤ (64 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, ← sq]
      have h1 : (w₁.re - w₂.re) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
      have h2 : (w₁.im - w₂.im) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
      have hpi_lt : Real.pi < 315 / 100 := by
        have := Real.pi_lt_d2; norm_num at this; linarith
      have h3 : (2 * Real.pi) ^ 2 ≤ (63 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))
  have hR_conv : Convex ℝ R := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    dsimp [R] at hw₁ hw₂ ⊢
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im]
    constructor
    · have h1 : a * w₁.re + b * w₂.re - u.re = a * (w₁.re - u.re) + b * (w₂.re - u.re) := by
        calc a * w₁.re + b * w₂.re - u.re
            = a * w₁.re + b * w₂.re - (a + b) * u.re := by rw [hab, one_mul]
          _ = a * (w₁.re - u.re) + b * (w₂.re - u.re) := by ring
      rw [h1]
      calc |a * (w₁.re - u.re) + b * (w₂.re - u.re)|
          ≤ |a * (w₁.re - u.re)| + |b * (w₂.re - u.re)| := abs_add_le _ _
        _ = a * |w₁.re - u.re| + b * |w₂.re - u.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (1 / 2) + b * (1 / 2) := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; simpa using hw₂.1
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · simp only [add_zero] at hab; subst hab; simpa using hw₁.1
              · linarith [mul_lt_mul_of_pos_left hw₁.1 ha', mul_lt_mul_of_pos_left hw₂.1 hb']
        _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab
    · have h2 : a * w₁.im + b * w₂.im - u.im = a * (w₁.im - u.im) + b * (w₂.im - u.im) := by
        calc a * w₁.im + b * w₂.im - u.im
            = a * w₁.im + b * w₂.im - (a + b) * u.im := by rw [hab, one_mul]
          _ = a * (w₁.im - u.im) + b * (w₂.im - u.im) := by ring
      simp only [add_zero]
      rw [h2]
      calc |a * (w₁.im - u.im) + b * (w₂.im - u.im)|
          ≤ |a * (w₁.im - u.im)| + |b * (w₂.im - u.im)| := abs_add_le _ _
        _ = a * |w₁.im - u.im| + b * |w₂.im - u.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * Real.pi + b * Real.pi := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; simpa using hw₂.2
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · simp only [add_zero] at hab; subst hab; simpa using hw₁.2
              · linarith [mul_lt_mul_of_pos_left hw₁.2 ha', mul_lt_mul_of_pos_left hw₂.2 hb']
        _ = Real.pi := by linear_combination Real.pi * hab
  have hR_sub_half : R ⊆ openLeftHalfPlane (-5 / 2) := by
    intro w hw; rw [mem_openLeftHalfPlane_iff]; linarith [(abs_lt.mp hw.1).2]
  have he9_lt : Real.exp (-5 / 2) < 9 / 100 := real_exp_neg_five_halves_lt
  have hstep1 : Set.MapsTo (iterExp 1) R (Metric.ball (iterExp 0 0) (Real.pi / 6)) := by
    intro w hw
    rw [Metric.mem_ball, iterExp_zero, dist_zero_right, iterExp_succ, iterExp_zero,
      Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr (hR_sub_half hw)).trans (by linarith [Real.pi_gt_d2, he9_lt])
  have hexp09 : Real.exp (9 / 100 : ℝ) ≤ 11 / 10 := real_exp_09_le
  have hstep2 : Set.MapsTo (iterExp 2) R (Metric.ball (iterExp 1 0) (Real.pi / 6)) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, iterExp_succ (n := 1), iterExp_succ (n := 0), iterExp_zero,
      iterExp_succ (n := 0), iterExp_zero, Complex.exp_zero]
    have hnorm : ‖iterExp 1 w‖ ≤ 9 / 100 := by
      rw [iterExp_succ, iterExp_zero, Complex.norm_exp]
      exact ((Real.exp_lt_exp.mpr (hR_sub_half hw)).trans he9_lt).le
    have hlip := norm_exp_sub_one_le_of_norm_le (by norm_num) hnorm
    have hmul : Real.exp (9 / 100 : ℝ) * ‖iterExp 1 w‖ ≤ (11 / 10) * (9 / 100) :=
      mul_le_mul hexp09 hnorm (norm_nonneg _) (by norm_num)
    rw [iterExp_succ (n := 0), iterExp_zero] at hlip hmul
    have hpi_gt : (1 / 2 : ℝ) < Real.pi / 6 := by linarith [Real.pi_gt_d2]
    linarith
  have hstep3 : Set.MapsTo (iterExp 3) R (Metric.ball (iterExp 2 0) (Real.pi / 6)) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm]
    have h2_le : ‖iterExp 2 w - iterExp 1 0‖ ≤ 1 / 10 := by
      have hnorm : ‖iterExp 1 w‖ ≤ 9 / 100 := by
        rw [iterExp_succ, iterExp_zero, Complex.norm_exp]
        exact ((Real.exp_lt_exp.mpr (hR_sub_half hw)).trans he9_lt).le
      have hlip := norm_exp_sub_one_le_of_norm_le (by norm_num) hnorm
      have hmul : Real.exp (9 / 100 : ℝ) * ‖iterExp 1 w‖ ≤ (11 / 10) * (9 / 100) :=
        mul_le_mul hexp09 hnorm (norm_nonneg _) (by norm_num)
      rw [iterExp_succ (n := 0), iterExp_zero] at hlip hmul
      rw [iterExp_succ (n := 1), iterExp_succ (n := 0), iterExp_zero,
        iterExp_succ (n := 0), iterExp_zero, Complex.exp_zero]
      linarith
    set h : ℂ := iterExp 2 w - iterExp 1 0
    have hdecomp : iterExp 3 w - iterExp 2 0 =
        ((iterRealExp 2 0 : ℝ) : ℂ) * (Complex.exp h - 1) := by
      have h1 : iterExp 3 w = Complex.exp (iterExp 1 0 + h) := by
        rw [iterExp_succ (n := 2)]; congr 1; dsimp [h]; ring
      have h2 : iterExp 2 0 = Complex.exp (iterExp 1 0) := iterExp_succ 1 0
      have h3 : iterExp 2 (0 : ℂ) = ((iterRealExp 2 0 : ℝ) : ℂ) := iterExp_ofReal 2 0
      rw [h1, h2, Complex.exp_add, ← h2, h3]; ring
    rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (iterRealExp_zero_pos 1).le]
    have hlip := norm_exp_sub_one_le_of_norm_le (by norm_num) h2_le
    have he2_lt : iterRealExp 2 0 < 3 := by
      simpa [iterRealExp_succ, iterRealExp_zero, Real.exp_zero] using real_exp_one_lt_three
    have he01 : Real.exp (1 / 10 : ℝ) ≤ 111 / 100 := real_exp_01_le
    have hmul1 : Real.exp (1 / 10 : ℝ) * ‖h‖ ≤ (111 / 100) * (1 / 10) :=
      mul_le_mul he01 h2_le (norm_nonneg _) (by norm_num)
    have hmul2 : iterRealExp 2 0 * ‖Complex.exp h - 1‖ ≤ 3 * ((111 / 100) * (1 / 10)) :=
      mul_le_mul he2_lt.le (hlip.trans hmul1) (norm_nonneg _) (by norm_num)
    have hpi_gt : (1 / 2 : ℝ) < Real.pi / 6 := by linarith [Real.pi_gt_d2]
    linarith
  obtain ⟨⟨w_pos, hw_pos_cl, hw_pos_exp⟩, ⟨w_neg, hw_neg_cl, hw_neg_exp⟩⟩ :=
    exists_closure_rect_mem_pos_neg u
  have hcexp_pos : Complex.exp w_pos = ((Real.exp u.re : ℝ) : ℂ) := by
    simpa [iterExp_succ, iterExp_zero] using hw_pos_exp
  have hcexp_neg : Complex.exp w_neg = ((-Real.exp u.re : ℝ) : ℂ) := by
    simpa [iterExp_succ, iterExp_zero] using hw_neg_exp
  have hpos_gap : ∀ k : ℕ,
      Real.exp u.re * (∏ i ∈ Finset.range k, iterRealExp (i + 1) 0) ≤
        iterRealExp k (Real.exp u.re) - iterRealExp k 0 := by
    intro k
    induction k with
    | zero => simp [iterRealExp_zero]
    | succ k ihk =>
      rw [Finset.prod_range_succ]
      conv_rhs => rw [iterRealExp_succ, iterRealExp_succ]
      have hsub : Real.exp (iterRealExp k (Real.exp u.re)) - Real.exp (iterRealExp k 0) =
          iterRealExp (k + 1) 0 *
            (Real.exp (iterRealExp k (Real.exp u.re) - iterRealExp k 0) - 1) := by
        rw [iterRealExp_succ, mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      rw [hsub]
      have hlin := Real.add_one_le_exp (iterRealExp k (Real.exp u.re) - iterRealExp k 0)
      have hpos : 0 ≤ iterRealExp (k + 1) 0 := (iterRealExp_zero_pos k).le
      calc Real.exp u.re * ((∏ i ∈ Finset.range k, iterRealExp (i + 1) 0) * iterRealExp (k + 1) 0)
          = iterRealExp (k + 1) 0 *
              (Real.exp u.re * ∏ i ∈ Finset.range k, iterRealExp (i + 1) 0) := by
            ring
        _ ≤ iterRealExp (k + 1) 0 * (iterRealExp k (Real.exp u.re) - iterRealExp k 0) :=
            mul_le_mul_of_nonneg_left ihk hpos
        _ ≤ iterRealExp (k + 1) 0 *
              (Real.exp (iterRealExp k (Real.exp u.re) - iterRealExp k 0) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos
  let S : Set ℕ :=
    {n : ℕ | 1 ≤ n ∧ ¬ Set.MapsTo (iterExp n) R (Metric.ball (iterExp (n - 1) 0) (Real.pi / 6))}
  have hpi6_lt_one : Real.pi / 6 < 1 := by linarith [Real.pi_lt_four]
  have hn_wit_mem : N_M + 3 ∈ S := by
    refine ⟨by omega, fun hmaps ↦ ?_⟩
    rw [show N_M + 3 - 1 = N_M + 2 by omega] at hmaps
    have hprod_ge : Real.exp (Real.exp M) * M ≤
        ∏ i ∈ Finset.range (N_M + 2), iterRealExp (i + 1) 0 := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, hM]
      have h1 : (1 : ℝ) ≤ ∏ i ∈ Finset.range N_M, iterRealExp (i + 1) 0 := by
        refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
          (fun a b ha hb ↦ by nlinarith) le_rfl fun i _ ↦ ?_
        rw [iterRealExp_succ]
        exact Real.one_le_exp (self_le_iterRealExp 0 i)
      have hNM2 : iterRealExp (N_M + 1 + 1) 0 = Real.exp (Real.exp (iterRealExp N_M 0)) := by
        rw [iterRealExp_succ, iterRealExp_succ]
      have hNM1 : iterRealExp (N_M + 1) 0 = Real.exp (iterRealExp N_M 0) := iterRealExp_succ _ _
      have heM_lt : Real.exp (Real.exp M) = iterRealExp (N_M + 1 + 1) 0 := by
        rw [hM, hNM2]
      have hM_le : iterRealExp N_M 0 ≤ iterRealExp (N_M + 1) 0 := by
        rw [hNM1]; linarith [Real.add_one_le_exp (iterRealExp N_M 0)]
      have he_nn : 0 ≤ Real.exp (Real.exp (iterRealExp N_M 0)) := Real.exp_pos _ |>.le
      have h1_mul : iterRealExp N_M 0 ≤
          (∏ i ∈ Finset.range N_M, iterRealExp (i + 1) 0) * iterRealExp (N_M + 1) 0 :=
        (le_mul_of_one_le_left (by linarith) h1).trans' (by linarith)
      rw [← hM, hNM2]
      calc Real.exp (Real.exp M) * M
          = iterRealExp N_M 0 * Real.exp (Real.exp (iterRealExp N_M 0)) := by
            rw [← hM]; ring
        _ ≤ ((∏ i ∈ Finset.range N_M, iterRealExp (i + 1) 0) * iterRealExp (N_M + 1) 0) *
              Real.exp (Real.exp (iterRealExp N_M 0)) :=
            mul_le_mul_of_nonneg_right h1_mul he_nn
    have hexp_u_ge : Real.exp (-Real.exp M) ≤ Real.exp u.re := Real.exp_le_exp.mpr hu_lo
    have hgap_ge : (1 : ℝ) < iterRealExp (N_M + 2) (Real.exp u.re) - iterRealExp (N_M + 2) 0 := by
      have h0 : Real.exp (-Real.exp M) * (Real.exp (Real.exp M) * M) = M := by
        rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (N_M + 2), iterRealExp (i + 1) 0 :=
        Finset.prod_nonneg fun i _ ↦ (iterRealExp_zero_pos i).le
      have h1 : M ≤ Real.exp u.re * ∏ i ∈ Finset.range (N_M + 2), iterRealExp (i + 1) 0 := by
        rw [← h0]
        exact mul_le_mul hexp_u_ge hprod_ge (by positivity) (Real.exp_pos _).le
      linarith [hpos_gap (N_M + 2)]
    have hfar : (1 : ℝ) < ‖iterExp (N_M + 3) w_pos - iterExp (N_M + 2) 0‖ := by
      have hw_iter : iterExp (N_M + 3) w_pos =
          ((iterRealExp (N_M + 2) (Real.exp u.re) : ℝ) : ℂ) := by
        rw [iterExp_succ', hcexp_pos, iterExp_ofReal]
      rw [hw_iter, ← Complex.ofReal_zero, iterExp_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hgap_ge
    have hcont : ContinuousAt (iterExp (N_M + 3)) w_pos :=
      (differentiableAt_iterExp (N_M + 3) w_pos).continuousAt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (1 / 4) (by norm_num)
    obtain ⟨w', hw'_R, hw'_dist⟩ := Metric.mem_closure_iff.mp hw_pos_cl δ hδ_pos
    have hw'_ball := hmaps hw'_R
    rw [Metric.mem_ball, dist_eq_norm] at hw'_ball
    have hd := hδ_ball (by rwa [dist_comm])
    rw [dist_eq_norm, norm_sub_rev] at hd
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (iterExp (N_M + 3) w_pos) (iterExp (N_M + 3) w') (iterExp (N_M + 2) 0)
    linarith [Real.pi_lt_four]
  have hS_ne : S.Nonempty := ⟨N_M + 3, hn_wit_mem⟩
  let t : ℕ := sInf S
  have ht_le_NM3 : t ≤ N_M + 3 := Nat.sInf_le hn_wit_mem
  have ht_mem : t ∈ S := Nat.sInf_mem hS_ne
  change 1 ≤ t ∧
    ¬ Set.MapsTo (iterExp t) R (Metric.ball (iterExp (t - 1) 0) (Real.pi / 6)) at ht_mem
  have ht4 : 4 ≤ t := by
    by_contra hlt
    push Not at hlt
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with h1 | h2 | h3
    · rw [h1] at ht_mem; exact ht_mem.2 hstep1
    · rw [h2] at ht_mem; exact ht_mem.2 hstep2
    · rw [h3] at ht_mem; exact ht_mem.2 hstep3
  have ht_prev : ∀ m : ℕ, 1 ≤ m → m < t →
      Set.MapsTo (iterExp m) R (Metric.ball (iterExp (m - 1) 0) (Real.pi / 6)) := by
    intro m hm hmt
    by_contra hnot
    exact Nat.notMem_of_lt_sInf hmt ⟨hm, hnot⟩
  have himg_bdd : Bornology.IsBounded (iterExp t '' R) := by
    have hprev := ht_prev (t - 1) (by omega) (by omega)
    have hsub : iterExp t '' R ⊆
        Metric.ball (iterExp (t - 1) 0) (Real.exp (Real.pi / 6) * (Real.pi / 6) *
          iterRealExp (t - 1) 0) := by
      rintro _ ⟨w, hw, rfl⟩
      have hw1 := hprev hw
      rw [Metric.mem_ball, dist_eq_norm, show t - 1 - 1 = t - 2 by omega] at hw1
      rw [Metric.mem_ball, dist_eq_norm]
      set h : ℂ := iterExp (t - 1) w - iterExp (t - 2) 0
      have hdecomp : iterExp t w - iterExp (t - 1) 0 =
          ((iterRealExp (t - 1) 0 : ℝ) : ℂ) * (Complex.exp h - 1) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        have ht1_eq : t - 1 = (t - 2) + 1 := by omega
        have h1 : iterExp t w = Complex.exp (iterExp (t - 2) 0 + h) := by
          have hidx : t - 1 + 1 - 2 = t - 2 := by omega
          rw [ht_eq, iterExp_succ, hidx]; congr 1; dsimp [h]; ring
        have h2 : iterExp (t - 1) 0 = Complex.exp (iterExp (t - 2) 0) := by
          rw [ht1_eq, iterExp_succ]
        have h3 : iterExp (t - 1) (0 : ℂ) = ((iterRealExp (t - 1) 0 : ℝ) : ℂ) :=
          iterExp_ofReal (t - 1) 0
        rw [h1, h2, Complex.exp_add, ← h2, h3]; ring
      have hnonneg_r : 0 ≤ iterRealExp (t - 1) 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - 1 ≠ 0)
        rw [hm]; exact (iterRealExp_zero_pos m).le
      rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg_r]
      have hlip := norm_exp_sub_one_le_of_norm_le (by positivity) hw1.le
      have hpos_r : 0 < iterRealExp (t - 1) 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - 1 ≠ 0)
        rw [hm]; exact iterRealExp_zero_pos m
      have hprod : 0 < iterRealExp (t - 1) 0 * Real.exp (Real.pi / 6) := by positivity
      nlinarith [hpos_r, hprod]
    exact Metric.isBounded_ball.subset hsub
  have hdiam_ge : Real.pi / 6 ≤ Metric.diam (iterExp t '' R) := by
    have hexists_out : ∃ w_out ∈ R, Real.pi / 6 ≤ ‖iterExp t w_out - iterExp (t - 1) 0‖ := by
      have hnot := ht_mem.2
      simp only [Set.MapsTo, Metric.mem_ball, dist_eq_norm, not_forall, not_lt] at hnot
      obtain ⟨w_out, hw_out_R, hw_out_dist⟩ := hnot
      exact ⟨w_out, hw_out_R, hw_out_dist⟩
    obtain ⟨w_out, hw_out_R, hw_out_dist⟩ := hexists_out
    have htarget_le : ∀ ε : ℝ, 0 < ε → Real.pi / 6 - ε ≤ Metric.diam (iterExp t '' R) := by
      intro ε hε
      rcases le_total (iterRealExp (t - 1) 0) (iterExp t w_out).re with hge | hle
      · have hcont : ContinuousAt (iterExp t) w_neg :=
          (differentiableAt_iterExp t w_neg).continuousAt
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
        obtain ⟨w', hw'_R, hw'_dist⟩ := Metric.mem_closure_iff.mp hw_neg_cl δ hδ_pos
        have hd := hδ_ball (by rwa [dist_comm])
        rw [dist_eq_norm] at hd
        have hw_neg_iter : iterExp t w_neg =
            ((iterRealExp (t - 1) (-Real.exp u.re) : ℝ) : ℂ) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          rw [hm, Nat.succ_sub_one, iterExp_succ', hcexp_neg, iterExp_ofReal]
        have hlt_real : iterRealExp (t - 1) (-Real.exp u.re) < iterRealExp (t - 1) 0 :=
          iterRealExp_strictMono (t - 1) (neg_lt_zero.mpr (Real.exp_pos u.re))
        have hsq_ge : ‖iterExp t w_out - iterExp (t - 1) 0‖ ^ 2 ≤
            ‖iterExp t w_out - iterExp t w_neg‖ ^ 2 := by
          rw [hw_neg_iter, ← Complex.ofReal_zero, iterExp_ofReal, Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
          nlinarith
        have hnorm_ge : ‖iterExp t w_out - iterExp (t - 1) 0‖ ≤
            ‖iterExp t w_out - iterExp t w_neg‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_ge
        have hdist_w' : Real.pi / 6 - ε ≤ dist (iterExp t w_out) (iterExp t w') := by
          rw [dist_eq_norm]
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (iterExp t w_out) (iterExp t w') (iterExp t w_neg)
          linarith
        exact hdist_w'.trans (Metric.dist_le_diam_of_mem himg_bdd
          ⟨w_out, hw_out_R, rfl⟩ ⟨w', hw'_R, rfl⟩)
      · have hcont : ContinuousAt (iterExp t) w_pos :=
          (differentiableAt_iterExp t w_pos).continuousAt
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
        obtain ⟨w', hw'_R, hw'_dist⟩ := Metric.mem_closure_iff.mp hw_pos_cl δ hδ_pos
        have hd := hδ_ball (by rwa [dist_comm])
        rw [dist_eq_norm] at hd
        have hw_pos_iter : iterExp t w_pos =
            ((iterRealExp (t - 1) (Real.exp u.re) : ℝ) : ℂ) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          rw [hm, Nat.succ_sub_one, iterExp_succ', hcexp_pos, iterExp_ofReal]
        have hgt_real : iterRealExp (t - 1) 0 < iterRealExp (t - 1) (Real.exp u.re) :=
          iterRealExp_strictMono (t - 1) (Real.exp_pos u.re)
        have hsq_ge : ‖iterExp t w_out - iterExp (t - 1) 0‖ ^ 2 ≤
            ‖iterExp t w_out - iterExp t w_pos‖ ^ 2 := by
          rw [hw_pos_iter, ← Complex.ofReal_zero, iterExp_ofReal, Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
          nlinarith
        have hnorm_ge : ‖iterExp t w_out - iterExp (t - 1) 0‖ ≤
            ‖iterExp t w_out - iterExp t w_pos‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_ge
        have hdist_w' : Real.pi / 6 - ε ≤ dist (iterExp t w_out) (iterExp t w') := by
          rw [dist_eq_norm]
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (iterExp t w_out) (iterExp t w') (iterExp t w_pos)
          linarith
        exact hdist_w'.trans (Metric.dist_le_diam_of_mem himg_bdd
          ⟨w_out, hw_out_R, rfl⟩ ⟨w', hw'_R, rfl⟩)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [htarget_le ε hε]
  have hexists_xi : ∃ ξ ∈ R, (2 / 25 : ℝ) ≤ ‖deriv (iterExp t) ξ‖ := by
    by_contra hnot
    push Not at hnot
    have hdiam_lt : Metric.diam (iterExp t '' R) ≤ (2 / 25 : ℝ) * (64 / 10 : ℝ) := by
      refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      rw [Complex.dist_eq]
      have hmvt := hR_conv.norm_image_sub_le_of_norm_deriv_le
        (fun w _ ↦ differentiableAt_iterExp t w)
        (fun w hw ↦ (hnot w hw).le) hw₁ hw₂
      have hd12 : ‖w₂ - w₁‖ ≤ 64 / 10 := by
        rw [← Complex.dist_eq, dist_comm]
        exact (Metric.dist_le_diam_of_mem hR_bdd hw₁ hw₂).trans hR_diam
      rw [norm_sub_rev]
      exact hmvt.trans (mul_le_mul_of_nonneg_left hd12 (by norm_num))
    have hpi_gt : (314 / 100 : ℝ) < Real.pi := by
      have := Real.pi_gt_d2; norm_num at this ⊢; linarith
    linarith
  obtain ⟨ξ, hξ_R, hξ_deriv⟩ := hexists_xi
  have hu_t_deriv : sectorConstA ≤ ‖deriv (iterExp t) u‖ :=
    sector_type3_deriv_t u ht4 ht_prev hξ_R hξ_deriv
  -- Step t ↦ t + 1 gives |(f^{t+1})'(u)| ≥ A * (f^t(0))^{1/2} ≥ η^{t+1}
  have hu_t1_deriv : etaConst ^ (t + 1) ≤ ‖deriv (iterExp (t + 1)) u‖ := by
    have hu_ball := ht_prev (t - 1) (by omega) (by omega) hu_mem_R
    rw [Metric.mem_ball, dist_eq_norm, show t - 1 - 1 = t - 2 by omega,
      ← Complex.ofReal_zero, iterExp_ofReal] at hu_ball
    have hre_ge : iterRealExp (t - 2) 0 - Real.pi / 6 ≤ (iterExp (t - 1) u).re := by
      have h1 := Complex.re_le_norm (((iterRealExp (t - 2) 0 : ℝ) : ℂ) - iterExp (t - 1) u)
      rw [norm_sub_rev] at h1
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      linarith
    have him_abs : |(iterExp (t - 1) u).im| ≤ Real.pi / 6 := by
      have := Complex.abs_im_le_norm (iterExp (t - 1) u - ((iterRealExp (t - 2) 0 : ℝ) : ℂ))
      simpa using this.trans hu_ball.le
    have hcos_ge : (866 / 1000 : ℝ) ≤ Real.cos (iterExp (t - 1) u).im := by
      have hcos_anti : Real.cos (Real.pi / 6) ≤ Real.cos (iterExp (t - 1) u).im := by
        rw [← Real.cos_abs (iterExp (t - 1) u).im]
        refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ him_abs
        · exact ⟨abs_nonneg _, him_abs.trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [Real.cos_pi_div_six] at hcos_anti
      have h3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have htu_re : (1 / 2 : ℝ) * iterRealExp (t - 1) 0 ≤ (iterExp t u).re := by
      have ht_eq : t = (t - 1) + 1 := by omega
      have ht1_eq : t - 1 = (t - 2) + 1 := by omega
      have hre_eq : (iterExp t u).re =
          Real.exp (iterExp (t - 1) u).re * Real.cos (iterExp (t - 1) u).im := by
        conv_lhs => rw [ht_eq]
        rw [iterExp_succ, Complex.exp_re]
      have hexp_split : Real.exp (iterRealExp (t - 2) 0 - Real.pi / 6) =
          Real.exp (-(Real.pi / 6)) * iterRealExp (t - 1) 0 := by
        rw [sub_eq_add_neg, Real.exp_add, ht1_eq, iterRealExp_succ]; ring
      have he_pi6 : (866 / 1000 : ℝ) * Real.exp (-(Real.pi / 6)) ≥ 1 / 2 := by
        have h17 := real_exp_pi_div_six_le
        have hinv : (100 / 171 : ℝ) ≤ (Real.exp (Real.pi / 6))⁻¹ := by
          have := inv_anti₀ (Real.exp_pos (Real.pi / 6)) h17
          norm_num at this
          linarith
        rw [Real.exp_neg]
        linarith
      have hpos_r : 0 < iterRealExp (t - 1) 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - 1 ≠ 0)
        rw [hm]; exact iterRealExp_zero_pos m
      rw [hre_eq]
      have h1 : Real.exp (-(Real.pi / 6)) * iterRealExp (t - 1) 0 ≤
          Real.exp (iterExp (t - 1) u).re := by
        rw [← hexp_split]; exact Real.exp_le_exp.mpr hre_ge
      nlinarith [Real.exp_pos (iterExp (t - 1) u).re, Real.exp_pos (-(Real.pi / 6))]
    have hrpow_le : Real.sqrt (iterRealExp t 0) ≤ Real.exp (iterExp t u).re := by
      have ht_eq : t = (t - 1) + 1 := by omega
      have h1 : Real.sqrt (iterRealExp t 0) = Real.exp ((1 / 2 : ℝ) * iterRealExp (t - 1) 0) := by
        conv_lhs => rw [ht_eq]
        rw [iterRealExp_succ]
        rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      rw [h1]
      exact Real.exp_le_exp.mpr htu_re
    rw [deriv_iterExp_succ, iterExp_succ, norm_mul, Complex.norm_exp, mul_comm]
    exact (sectorConstA_mul_rpow_iterRealExp_ge t ht4).trans
      (mul_le_mul hu_t_deriv hrpow_le (Real.sqrt_nonneg _) (norm_nonneg _))
  by_cases ht_le : t ≤ escapeTime M u + 1
  · exact ⟨t, ht4, Or.inl ⟨ht_le, hu_t1_deriv⟩⟩
  · push Not at ht_le
    let τu := escapeTime M u
    have hτu_pos : 0 < τu := escapeTime_pos_of_mem_openLeftHalfPlane (by
      rw [mem_openLeftHalfPlane_iff]; linarith) hesc_u
    have hNM_le_τu : N_M + 1 ≤ τu := by
      have hτu_ball := ht_prev τu hτu_pos (by omega) hu_mem_R
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_zero, iterExp_ofReal] at hτu_ball
      have hτu_re : M ≤ (iterExp τu u).re := iterExp_escapeTime_mem hesc_u
      have hre_diff : (iterExp τu u).re - iterRealExp (τu - 1) 0 < Real.pi / 6 := by
        have h1 : (iterExp τu u - ((iterRealExp (τu - 1) 0 : ℝ) : ℂ)).re =
            (iterExp τu u).re - iterRealExp (τu - 1) 0 := by simp
        exact (h1 ▸ Complex.re_le_norm _).trans_lt hτu_ball
      by_contra hlt_NM
      push Not at hlt_NM
      have hle_prev : iterRealExp (τu - 1) 0 ≤ iterRealExp (N_M - 1) 0 := by
        rcases eq_or_lt_of_le (by omega : τu - 1 ≤ N_M - 1) with heq | hlt'
        · rw [heq]
        · exact (iterRealExp_zero_strictMono hlt').le
      have hM_gap : iterRealExp (N_M - 1) 0 + 1 ≤ M := by
        conv_rhs => rw [hM, show N_M = (N_M - 1) + 1 by omega, iterRealExp_succ]
        linarith [Real.add_one_le_exp (iterRealExp (N_M - 1) 0)]
      linarith [hpi6_lt_one]
    have hτu_eq : τu = N_M + 1 := by omega
    have ht_eq : t = N_M + 3 := by omega
    have hsum_ge : M - ((N_M : ℝ) + 1) * (Real.pi / 6) ≤
        ∑ r ∈ Finset.range (N_M + 3), (iterExp r u).re := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : (iterExp 0 u).re ≥ -Real.exp M := by simpa using hu_lo
      have hmid : (N_M : ℝ) * (-(Real.pi / 6)) ≤
          ∑ r ∈ Finset.range N_M, (iterExp (r + 1) u).re := by
        calc (N_M : ℝ) * (-(Real.pi / 6))
            = ∑ _r ∈ Finset.range N_M, -(Real.pi / 6) := by simp
          _ ≤ ∑ r ∈ Finset.range N_M, (iterExp (r + 1) u).re := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr_lt : r < N_M := Finset.mem_range.mp hr
              have hb := ht_prev (r + 1) (by omega) (by omega) hu_mem_R
              rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, Nat.add_sub_cancel,
                ← Complex.ofReal_zero, iterExp_ofReal] at hb
              have h1 : (((iterRealExp r 0 : ℝ) : ℂ) - iterExp (r + 1) u).re =
                  iterRealExp r 0 - (iterExp (r + 1) u).re := by simp
              have hdiff := (h1 ▸ Complex.re_le_norm _).trans hb.le
              linarith [self_le_iterRealExp 0 r]
      have hNM1 : M ≤ (iterExp (N_M + 1) u).re := by
        rw [← hτu_eq]; exact iterExp_escapeTime_mem hesc_u
      have hNM2 : Real.exp M - Real.pi / 6 ≤ (iterExp (N_M + 2) u).re := by
        have hb := ht_prev (N_M + 2) (by omega) (by omega) hu_mem_R
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, show N_M + 2 - 1 = N_M + 1 by omega,
          ← Complex.ofReal_zero, iterExp_ofReal, iterRealExp_succ, ← hM] at hb
        have h1 : (((Real.exp M : ℝ) : ℂ) - iterExp (N_M + 2) u).re =
            Real.exp M - (iterExp (N_M + 2) u).re := by
          rw [Complex.sub_re, Complex.ofReal_re]
        linarith [(h1 ▸ Complex.re_le_norm _).trans hb.le]
      linarith
    have hexp_M : ((N_M : ℝ) + 1) ≤ M := by
      rw [hM]
      have h1 : (N_M : ℝ) + 1 ≤ Real.exp (N_M : ℝ) := Real.add_one_le_exp (N_M : ℝ)
      exact h1.trans (exp_lt_iterRealExp_of_four_le hN_M).le
    have hlog_le : ((N_M + 3 : ℕ) : ℝ) * Real.log etaConst ≤
        M - ((N_M : ℝ) + 1) * (Real.pi / 6) := by
      have hpi6 : Real.pi / 6 < 6 / 10 := by linarith [Real.pi_lt_d2]
      have hlog : Real.log etaConst < 1 / 10 := log_etaConst_lt
      have h1 : ((N_M + 3 : ℕ) : ℝ) * Real.log etaConst ≤ ((N_M : ℝ) + 3) * (1 / 10) := by
        push_cast
        exact mul_le_mul_of_nonneg_left hlog.le (by positivity)
      have h2 : ((N_M : ℝ) + 1) * (Real.pi / 6) ≤ ((N_M : ℝ) + 1) * (6 / 10) :=
        mul_le_mul_of_nonneg_left hpi6.le (by positivity)
      linarith
    have ht_deriv : etaConst ^ t ≤ ‖deriv (iterExp t) u‖ := by
      rw [norm_deriv_iterExp_eq_exp_sum, ht_eq]
      have hpow_eq : etaConst ^ (N_M + 3) = Real.exp (((N_M + 3 : ℕ) : ℝ) * Real.log etaConst) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos etaConst_pos, mul_comm]
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (hlog_le.trans hsum_ge)
    exact ⟨t, ht4, Or.inr ⟨by omega, ht_deriv⟩⟩

/-- **Lemma `\label{lem:eta^k}`**: for $M = \exp^{[N_M]}(0)$ with $N_M \ge 4$ and any escaping
point $z \in \mathbb{C}$ with $-e^M \le \mathrm{Re}(z) < M$, $\tau_M(z) \ge 1$ and there exists
$j \in \{0, 1, 2\}$ such that $|(\exp^{[\tau_M(z) + j]})'(z)| \ge \eta^{\tau_M(z) + j}$. -/
theorem exists_norm_deriv_iterExp_ge_eta_pow {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {z : ℂ} (hlo : -Real.exp M ≤ z.re) (hhi : z.re < M)
    (hesc : ∃ n : ℕ, iterExp n z ∈ closedRightHalfPlane M) :
    0 < escapeTime M z ∧ ∃ j : ℕ, j ≤ 2 ∧
      etaConst ^ (escapeTime M z + j) ≤ ‖deriv (iterExp (escapeTime M z + j)) z‖ := by
  have hM_ge4 : iterRealExp 4 0 ≤ M := by
    rw [hM]
    rcases eq_or_lt_of_le hN_M with rfl | hlt
    · exact le_rfl
    · exact (iterRealExp_zero_strictMono hlt).le
  have hM_gt : (10000 : ℝ) < M := by linarith [iterRealExp_four_ge_bound]
  set τ : ℕ := escapeTime M z
  have htau_pos : 0 < τ := escapeTime_pos_of_mem_openLeftHalfPlane hhi hesc
  refine ⟨htau_pos, ?_⟩
  have hstep : ∀ d : ℕ, ∀ m ≤ τ, τ - m = d →
      etaConst ^ m ≤ ‖deriv (iterExp m) z‖ →
      ∃ j : ℕ, j ≤ 2 ∧
        etaConst ^ (τ + j) ≤ ‖deriv (iterExp (τ + j)) z‖ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro m hm hd hderiv_m
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact ⟨0, by omega, by simpa using hderiv_m⟩
      · set u : ℂ := iterExp m z
        have hu_re_lt : u.re < M := by
          have := not_mem_closedRightHalfPlane_of_lt_escapeTime (M := M) (z := z) hlt
          rwa [mem_closedRightHalfPlane_iff, not_le] at this
        have hu_re_ge : -Real.exp M ≤ u.re := by
          rcases m with _ | m'
          · simpa [u] using hlo
          · have hm'_lt : m' < τ := by omega
            have hm'_re : (iterExp m' z).re < M := by
              have := not_mem_closedRightHalfPlane_of_lt_escapeTime (M := M) (z := z) hm'_lt
              rwa [mem_closedRightHalfPlane_iff, not_le] at this
            have hnorm : ‖iterExp (m' + 1) z‖ ≤ Real.exp M := by
              rw [iterExp_succ, Complex.norm_exp]
              exact Real.exp_le_exp.mpr hm'_re.le
            have hneg : -‖iterExp (m' + 1) z‖ ≤ (iterExp (m' + 1) z).re :=
              (abs_le.mp (Complex.abs_re_le_norm _)).1
            dsimp [u]; linarith
        by_cases hcase1 : Real.log etaConst ≤ u.re
        · have hd_step : etaConst ≤ ‖iterExp (m + 1) z‖ := by
            rw [iterExp_succ, Complex.norm_exp]
            have h1 := Real.exp_le_exp.mpr hcase1
            rwa [Real.exp_log etaConst_pos] at h1
          have hderiv_next : etaConst ^ (m + 1) ≤ ‖deriv (iterExp (m + 1)) z‖ := by
            rw [deriv_iterExp_succ, norm_mul, pow_succ']
            exact mul_le_mul hd_step hderiv_m (pow_nonneg etaConst_pos.le m) (norm_nonneg _)
          exact ih (τ - (m + 1)) (by omega) (m + 1) (by omega) rfl hderiv_next
        push Not at hcase1
        by_cases hcase2 : -3 ≤ u.re
        · have hd4 := norm_deriv_iterExp_four_ge_of_lt hcase2 hcase1
          have hderiv_4 : etaConst ^ (m + 4) ≤ ‖deriv (iterExp (m + 4)) z‖ := by
            rw [deriv_iterExp_add, norm_mul, pow_add, mul_comm (etaConst ^ m)]
            exact mul_le_mul hd4 hderiv_m (pow_nonneg etaConst_pos.le m)
              ((pow_nonneg etaConst_pos.le 4).trans hd4)
          have hm4_le : m + 4 ≤ τ := by
            by_contra hgt4
            push Not at hgt4
            have hτ_le : τ ≤ m + 3 := by omega
            have h1_lt : ‖iterExp 1 u‖ < 2 := by
              rw [iterExp_succ, iterExp_zero, Complex.norm_exp]
              have h1 := Real.exp_lt_exp.mpr hcase1
              rw [Real.exp_log etaConst_pos] at h1
              linarith [etaConst_lt_two]
            have h2_lt : ‖iterExp 2 u‖ < Real.exp 2 := by
              rw [iterExp_succ (n := 1), Complex.norm_exp]
              exact Real.exp_lt_exp.mpr ((Complex.re_le_norm _).trans_lt h1_lt)
            have h3_lt : ‖iterExp 3 u‖ < M := by
              rw [iterExp_succ (n := 2), Complex.norm_exp]
              have hexp10 : Real.exp 10 < iterRealExp 4 0 := by
                have h15 := fifteen_le_iterRealExp_three
                rw [iterRealExp_succ]
                exact Real.exp_lt_exp.mpr (by linarith)
              exact (Real.exp_lt_exp.mpr ((Complex.re_le_norm _).trans_lt
                (h2_lt.trans real_exp_two_lt_ten))).trans (hexp10.trans_le hM_ge4)
            have hτ_re := iterExp_escapeTime_mem hesc
            rw [mem_closedRightHalfPlane_iff] at hτ_re
            have hcases_τ : τ = m + 1 ∨ τ = m + 2 ∨ τ = m + 3 := by omega
            rcases hcases_τ with hc1 | hc2 | hc3
            · have : (iterExp τ z).re ≤ ‖iterExp 1 u‖ := by
                rw [hc1, add_comm m 1, iterExp_add]; exact Complex.re_le_norm _
              linarith
            · have : (iterExp τ z).re ≤ ‖iterExp 2 u‖ := by
                rw [hc2, add_comm m 2, iterExp_add]; exact Complex.re_le_norm _
              linarith [real_exp_two_lt_ten]
            · have : (iterExp τ z).re ≤ ‖iterExp 3 u‖ := by
                rw [hc3, add_comm m 3, iterExp_add]; exact Complex.re_le_norm _
              linarith
          exact ih (τ - (m + 4)) (by omega) (m + 4) hm4_le rfl hderiv_4
        push Not at hcase2
        have hesc_u : ∃ n : ℕ, iterExp n u ∈ closedRightHalfPlane M := by
          refine ⟨τ - m, ?_⟩
          dsimp [u]
          rw [← iterExp_add, Nat.sub_add_cancel hm]
          exact iterExp_escapeTime_mem hesc
        have hesc_u_eq : escapeTime M u = τ - m := by
          apply le_antisymm
          · rw [escapeTime_def]
            refine Nat.sInf_le ?_
            change iterExp (τ - m) u ∈ closedRightHalfPlane M
            dsimp [u]
            rw [← iterExp_add, Nat.sub_add_cancel hm]
            exact iterExp_escapeTime_mem hesc
          · by_contra hlt_sub
            push Not at hlt_sub
            have hmem := iterExp_escapeTime_mem hesc_u
            dsimp [u] at hmem
            rw [← iterExp_add] at hmem
            have hlt_tau : escapeTime M u + m < τ := by omega
            exact not_mem_closedRightHalfPlane_of_lt_escapeTime (M := M) (z := z) hlt_tau hmem
        obtain ⟨t, ht4, h_or⟩ := sector_type3_step hN_M hM hu_re_ge hcase2 hesc_u
        rcases h_or with ⟨ht_le_esc, ht_deriv⟩ | ⟨ht_eq_esc2, ht_deriv⟩
        · have hderiv_t1 : etaConst ^ (m + (t + 1)) ≤ ‖deriv (iterExp (m + (t + 1))) z‖ := by
            rw [deriv_iterExp_add, norm_mul, pow_add, mul_comm (etaConst ^ m)]
            exact mul_le_mul ht_deriv hderiv_m (pow_nonneg etaConst_pos.le m)
              ((pow_nonneg etaConst_pos.le (t + 1)).trans ht_deriv)
          by_cases hmt_le : m + (t + 1) ≤ τ
          · exact ih (τ - (m + (t + 1))) (by omega) (m + (t + 1)) hmt_le rfl hderiv_t1
          push Not at hmt_le
          have hcases_j : m + (t + 1) = τ + 1 ∨ m + (t + 1) = τ + 2 := by omega
          rcases hcases_j with hj1 | hj2
          · rw [hj1] at hderiv_t1
            exact ⟨1, by omega, hderiv_t1⟩
          · rw [hj2] at hderiv_t1
            exact ⟨2, by omega, hderiv_t1⟩
        · have hderiv_t : etaConst ^ (m + t) ≤ ‖deriv (iterExp (m + t)) z‖ := by
            rw [deriv_iterExp_add, norm_mul, pow_add, mul_comm (etaConst ^ m)]
            exact mul_le_mul ht_deriv hderiv_m (pow_nonneg etaConst_pos.le m)
              ((pow_nonneg etaConst_pos.le t).trans ht_deriv)
          have hmt_eq : m + t = τ + 2 := by omega
          rw [hmt_eq] at hderiv_t
          exact ⟨2, by omega, hderiv_t⟩
  exact hstep τ 0 (Nat.zero_le τ) (Nat.sub_zero τ) (by
    rw [show iterExp 0 = (fun w : ℂ ↦ w) from rfl, deriv_id'']
    norm_num)

end Papers.arxiv_2608_16445
