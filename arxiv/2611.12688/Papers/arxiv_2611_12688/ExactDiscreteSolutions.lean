module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.AppendixTheta
public import Papers.arxiv_2611_12688.CoeffBounds
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HyperterminantKernels
public import Papers.arxiv_2611_12688.HyperterminantsAndStokes
public import Papers.arxiv_2611_12688.PartialFractions
public import Papers.arxiv_2611_12688.ResummationAndErrorBounds
public import Papers.arxiv_2611_12688.SecondSolution
public import Papers.arxiv_2611_12688.ThetaIdentities
public import Papers.arxiv_2611_12688.Wronskian

public import Papers.arxiv_2611_12688.ExactSolutions

import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Discrete Exact Resummations and Canonical q-Difference Equations (§6)

This module proves:
* `vHyperDiscrete_eq_tsum_inv_add_qThetaFn`,
* `exists_dist_add_qpow_pos`, `norm_vHyperDiscrete_le_of_mul_bound_complex`,
  `norm_vHyperDiscrete_le_of_re_nonneg_complex`, `norm_vHyperDiscrete_le_of_sector_complex`,
  `vHyperDiscrete_bound_complex`,
* `norm_vHyperDiscrete_le_of_re_nonneg`, `norm_vHyperDiscrete_le_of_sector`, and
  `vHyperDiscrete_bound_slitPlane` (`\eqref{RNbound0}`, `\eqref{RNboundC}`),
* `ySolDiscrete_eq_tsum_vHyperDiscrete_complex`,
  `ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete_complex`,
  `ySolDiscrete_eq_tsum_vHyperDiscrete`, `ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete`, and
* `ySolE_satisfies_q_difference`, `ySolTheta_satisfies_q_difference`, and
  `ySolDiscrete_satisfies_q_difference`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

section DiscreteExactResummations

private lemma q_norm_lt_one_e {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_e {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma summable_int_qpow_mul_self {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ) :
    Summable fun m : ℤ ↦ (q : ℂ) ^ (m * (m - 1) / 2) * a ^ m := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖a‖ + 1))) hq1
    have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htail : Summable fun m : ℕ ↦
        ‖(q : ℂ) ^ (((m : ℤ) * ((m : ℤ) - 1)) / 2) * a ^ (m : ℤ)‖ := by
      refine (summable_nat_add_iff (2 * N + 2)).mp ?_
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      set m : ℕ := k + (2 * N + 2)
      have hm_ge : 2 * N + 2 ≤ m := Nat.le_add_left _ _
      obtain ⟨p, hp⟩ := Int.even_mul_pred_self (m : ℤ)
      have hdiv : (m : ℤ) * ((m : ℤ) - 1) / 2 = p := by omega
      have hp_ge : ((N * m : ℕ) : ℤ) ≤ p := by
        have h1 : (2 * (N : ℤ) + 1) * (m : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := by
          have : (2 * (N : ℤ) + 1) ≤ (m : ℤ) - 1 := by omega
          linarith [mul_le_mul_of_nonneg_right this (Int.natCast_nonneg m)]
        have h2 : 2 * ((N : ℤ) * (m : ℤ)) ≤ (2 * (N : ℤ) + 1) * (m : ℤ) := by
          nlinarith [Int.natCast_nonneg m]
        push_cast; linarith
      have hq_bd : q ^ p ≤ q ^ (N * m) := by
        rw [← zpow_natCast q (N * m)]
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hp_ge
      have hpow_bd : q ^ (N * m) * ‖a‖ ^ m ≤ (1 / 2 : ℝ) ^ k := by
        have h1 : q ^ (N * m) * ‖a‖ ^ m = (q ^ N * ‖a‖) ^ m := by rw [pow_mul, mul_pow]
        have hqN : q ^ N * ‖a‖ ≤ 1 / 2 := by
          calc q ^ N * ‖a‖ ≤ (1 / (2 * (‖a‖ + 1))) * (‖a‖ + 1) := by gcongr; linarith
            _ = 1 / 2 := by field_simp [(by positivity : ‖a‖ + 1 ≠ 0)]
        rw [h1]
        calc (q ^ N * ‖a‖) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqN m
          _ ≤ (1 / 2 : ℝ) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k _)
      rw [norm_mul, norm_zpow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        hdiv, zpow_natCast]
      calc q ^ p * ‖a‖ ^ m ≤ q ^ (N * m) * ‖a‖ ^ m := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k := hpow_bd
    exact htail.of_norm
  · obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖a⁻¹‖ + 1))) hq1
    have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htail : Summable fun m : ℕ ↦
        ‖(q : ℂ) ^ ((-(m : ℤ) * (-(m : ℤ) - 1)) / 2) * a ^ (-(m : ℤ))‖ := by
      refine (summable_nat_add_iff (2 * N + 2)).mp ?_
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      set m : ℕ := k + (2 * N + 2)
      have hm_ge : 2 * N + 2 ≤ m := Nat.le_add_left _ _
      obtain ⟨p, hp⟩ := Int.even_mul_pred_self (-(m : ℤ))
      have hdiv : -(m : ℤ) * (-(m : ℤ) - 1) / 2 = p := by omega
      have hp_ge : ((N * m : ℕ) : ℤ) ≤ p := by
        have h1 : (2 * (N : ℤ) + 1) * (m : ℤ) ≤ -(m : ℤ) * (-(m : ℤ) - 1) := by
          have h2 : -(m : ℤ) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
          rw [h2]
          have : (2 * (N : ℤ) + 1) ≤ (m : ℤ) + 1 := by omega
          linarith [mul_le_mul_of_nonneg_right this (Int.natCast_nonneg m)]
        have h2 : 2 * ((N : ℤ) * (m : ℤ)) ≤ (2 * (N : ℤ) + 1) * (m : ℤ) := by
          nlinarith [Int.natCast_nonneg m]
        push_cast; linarith
      have hq_bd : q ^ p ≤ q ^ (N * m) := by
        rw [← zpow_natCast q (N * m)]
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hp_ge
      have hpow_bd : q ^ (N * m) * ‖a⁻¹‖ ^ m ≤ (1 / 2 : ℝ) ^ k := by
        have h1 : q ^ (N * m) * ‖a⁻¹‖ ^ m = (q ^ N * ‖a⁻¹‖) ^ m := by
          rw [pow_mul, mul_pow]
        have hqN : q ^ N * ‖a⁻¹‖ ≤ 1 / 2 := by
          calc q ^ N * ‖a⁻¹‖
              ≤ (1 / (2 * (‖a⁻¹‖ + 1))) * (‖a⁻¹‖ + 1) := by gcongr; linarith
            _ = 1 / 2 := by field_simp [(by positivity : ‖a⁻¹‖ + 1 ≠ 0)]
        rw [h1]
        calc (q ^ N * ‖a⁻¹‖) ^ m
            ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqN m
          _ ≤ (1 / 2 : ℝ) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k _)
      rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, hdiv, zpow_neg,
        norm_inv, norm_zpow, zpow_natCast, ← inv_pow, ← norm_inv]
      calc q ^ p * ‖a⁻¹‖ ^ m ≤ q ^ (N * m) * ‖a⁻¹‖ ^ m := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k := hpow_bd
    exact htail.of_norm

private lemma hasProd_ofReal_tprod {f : ℕ → ℝ} (hf : Multipliable f) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) :=
  (hf.hasProd.map
    ({ toFun := Complex.ofReal, map_zero' := Complex.ofReal_zero,
       map_one' := Complex.ofReal_one, map_mul' := Complex.ofReal_mul } : ℝ →*₀ ℂ)
    Complex.continuous_ofReal).tprod_eq.symm

private lemma qThetaFn_ofReal_pos_eq {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ qThetaFn (q : ℂ) (t : ℂ) = (r : ℂ) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_e hq0 hq1
  have hqnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * t := by
    refine multipliable_one_add_of_summable ?_
    have hs : Summable fun n : ℕ ↦ q ^ (n + 1) * t :=
      ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective).mul_right t
    exact hs.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) / t := by
    refine multipliable_one_add_of_summable ?_
    have hs : Summable fun n : ℕ ↦ q ^ (n + 1) / t :=
      ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective).div_const t
    exact hs.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hp1 : 0 < ∏' n : ℕ, (1 + q ^ (n + 1) * t) := by
    have hge : 1 ≤ ∏' n : ℕ, (1 + q ^ (n + 1) * t) := by
      refine ge_of_tendsto hm1.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ih (by linarith [mul_pos (pow_pos hq0 (N + 1)) ht])
    linarith
  have hp2 : 0 < ∏' n : ℕ, (1 + q ^ (n + 1) / t) := by
    have hge : 1 ≤ ∏' n : ℕ, (1 + q ^ (n + 1) / t) := by
      refine ge_of_tendsto hm2.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ih (by linarith [div_pos (pow_pos hq0 (N + 1)) ht])
    linarith
  have hpi_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  have hpi_c : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) =
      ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) := by
    have hm_q : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * q :=
      TauCeti.multipliable_one_sub_pow_mul hqnorm_r q
    rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, hasProd_ofReal_tprod hm_q]
    congr 2; ext n; push_cast; rfl
  have hc1 : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * -(t : ℂ))) =
      ((∏' n : ℕ, (1 + q ^ (n + 1) * t) : ℝ) : ℂ) := by
    rw [hasProd_ofReal_tprod hm1]
    refine tprod_congr fun n ↦ ?_; push_cast; ring
  have hc2 : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (-(t : ℂ))⁻¹)) =
      ((∏' n : ℕ, (1 + q ^ (n + 1) / t) : ℝ) : ℂ) := by
    rw [hasProd_ofReal_tprod hm2]
    refine tprod_congr fun n ↦ ?_; push_cast; ring
  refine ⟨TauCeti.qPochhammerInf q q * ((1 + t) * (∏' n : ℕ, (1 + q ^ (n + 1) * t)) *
      (∏' n : ℕ, (1 + q ^ (n + 1) / t))), by positivity, ?_⟩
  rw [qThetaFn_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hqnorm (-(t : ℂ)), hpi_c, hc1, hc2]
  push_cast; ring

private lemma ofReal_ne_neg_qpow {q lam : ℝ} (hq0 : 0 < q) (hlam : 0 < lam) (m : ℤ) :
    (lam : ℂ) ≠ -((q : ℂ) ^ m) := fun hm ↦ by
  have hre := congrArg Complex.re hm
  rw [Complex.ofReal_re, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre
  linarith [zpow_pos hq0 m]

private lemma ofReal_div_slitPlane_ne_neg_qpow {q lam : ℝ} (hq0 : 0 < q) (hlam : 0 < lam)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (k : ℤ) :
    (lam : ℂ) / z ≠ -((q : ℂ) ^ k) := fun hk ↦ by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqk_ne : (q : ℂ) ^ k ≠ 0 := zpow_ne_zero k (q_ne_zero_e hq0)
  have hz_eq : z = -((lam : ℂ) * (q : ℂ) ^ (-k)) := by
    rw [zpow_neg]
    field_simp [hz0, hqk_ne] at hk ⊢
    linear_combination hk
  rcases hz with h | h
  · rw [hz_eq, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.neg_re,
      Complex.ofReal_re] at h
    linarith [mul_pos hlam (zpow_pos hq0 (-k))]
  · rw [hz_eq, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.neg_im,
      Complex.ofReal_im, neg_zero] at h
    exact h rfl

/-- Partial-fraction reformulation of `vHyperDiscrete` (main text line 717–728):
$q^n z^{-n} v_{n,\lambda}(z) = \sum_{m \in \mathbb{Z}} \frac{1}{(1 + \frac{qz}{\lambda q^{n+m}})
\theta_q(\lambda q^{m+1})}$. -/
theorem vHyperDiscrete_eq_tsum_inv_add_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) (n : ℕ) :
    (q : ℂ) ^ n * z ^ (-(n : ℤ)) * vHyperDiscrete q lam n z =
      ∑' m : ℤ,
        1 / ((1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m))) *
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1))) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_e hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  set μ : ℂ := lam * (q : ℂ) ^ (n : ℤ) / ((q : ℂ) * z)
  have hμ0 : μ ≠ 0 := div_ne_zero (mul_ne_zero hlam (zpow_ne_zero _ hq_ne))
    (mul_ne_zero hq_ne hz)
  have hμ_pole : ∀ k : ℤ, μ ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    apply hz_pole (k + 1 - (n : ℤ))
    have h1 : lam / z = (q : ℂ) ^ (1 - (n : ℤ)) * μ := by
      dsimp only [μ]
      rw [zpow_sub₀ hq_ne, zpow_one]
      field_simp [hq_ne, zpow_ne_zero (n : ℤ) hq_ne]
    rw [h1, hk, mul_neg, ← zpow_add₀ hq_ne]
    congr 2; ring
  have hlz_pole : ∀ k : ℤ, (q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ)) ≠ -((q : ℂ) ^ k) :=
    fun k hk ↦ by
      apply hμ_pole (-k)
      have hprod : μ * ((q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ))) = 1 := by
        dsimp only [μ]
        field_simp [hlam, hq_ne, hz, zpow_ne_zero (n : ℤ) hq_ne]
      rw [hk] at hprod
      have hqm : (q : ℂ) ^ k ≠ 0 := zpow_ne_zero k hq_ne
      rw [zpow_neg]
      calc μ = -(μ * (-((q : ℂ) ^ k)) * ((q : ℂ) ^ k)⁻¹) := by
            rw [mul_neg, neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hqm, mul_one]
        _ = -(((q : ℂ) ^ k)⁻¹) := by rw [hprod, one_mul]
  have hstep1 : (q : ℂ) ^ n * z ^ (-(n : ℤ)) * vHyperDiscrete q lam n z =
      ∑' m : ℤ, 1 / ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m)) := by
    rw [vHyperDiscrete_def, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have harg :
        lam * (q : ℂ) ^ m / ((q : ℂ) * z) = (q : ℂ) ^ (-(n : ℤ)) * (μ * (q : ℂ) ^ m) := by
      dsimp only [μ]
      rw [zpow_neg, zpow_natCast]
      field_simp [hq_ne, hz, zpow_ne_zero (n : ℤ) hq_ne]
    have hμm_ne : μ * (q : ℂ) ^ m ≠ 0 := mul_ne_zero hμ0 (zpow_ne_zero m hq_ne)
    rw [harg, qThetaFn_qpow_mul hqnorm hq_ne (-(n : ℤ)) hμm_ne]
    have h_th_pow : (μ * (q : ℂ) ^ m) ^ (-(-(n : ℤ))) =
        lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) * (q : ℂ) ^ ((n : ℤ) * ((n : ℤ) - 1)) *
          z ^ (-(n : ℤ)) := by
      rw [neg_neg, mul_zpow]
      dsimp only [μ]
      rw [div_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_natCast (q : ℂ) n,
        zpow_natCast lam n, zpow_natCast z n, zpow_neg z n]
      field_simp [hq_ne, hz, zpow_ne_zero (n : ℤ) hq_ne, zpow_ne_zero m hq_ne]
      rw [zpow_natCast z n, ← zpow_natCast (q : ℂ) n,
        mul_right_comm ((q : ℂ) ^ (n : ℤ)) (z ^ n), ← zpow_add₀ hq_ne]
      congr 2; ring
    have h_q_cancel : (q : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) /
        ((q : ℂ) ^ ((n : ℤ) * ((n : ℤ) - 1)) *
          (q : ℂ) ^ (-((-(n : ℤ)) * (-(n : ℤ) - 1) / 2))) = 1 := by
      rw [← zpow_natCast (q : ℂ) n, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne,
        ← zpow_sub₀ hq_ne]
      suffices hexp : ((n : ℤ) + ((n : ℤ) * ((n : ℤ) - 5)) / 2 -
          ((n : ℤ) * ((n : ℤ) - 1) + -(-(n : ℤ) * (-(n : ℤ) - 1) / 2))) = 0 by
        rw [hexp, zpow_zero]
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
      have h5 : (n : ℤ) * ((n : ℤ) - 5) / 2 = k - 2 * (n : ℤ) := by
        have : (n : ℤ) * ((n : ℤ) - 5) = 2 * (k - 2 * (n : ℤ)) := by linarith
        omega
      have hneg : -(n : ℤ) * (-(n : ℤ) - 1) / 2 = k + (n : ℤ) := by
        have : -(n : ℤ) * (-(n : ℤ) - 1) = 2 * (k + (n : ℤ)) := by linarith
        omega
      rw [h5, hneg, hk]; ring
    have hqm_ne : (q : ℂ) ^ m ≠ 0 := zpow_ne_zero m hq_ne
    have hzn_ne : z ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ hz
    have hq_tri_ne : (q : ℂ) ^ (-(-(n : ℤ) * (-(n : ℤ) - 1) / 2)) ≠ 0 :=
      zpow_ne_zero _ hq_ne
    have hden_1 : 1 + lam * (q : ℂ) ^ m ≠ 0 := fun h0 ↦
      hlam_pole (-m) (by
        rw [zpow_neg]
        have h1 : lam * (q : ℂ) ^ m = -1 := eq_neg_of_add_eq_zero_right h0
        calc lam = (lam * (q : ℂ) ^ m) * ((q : ℂ) ^ m)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hqm_ne, mul_one]
          _ = -(((q : ℂ) ^ m)⁻¹) := by rw [h1]; ring)
    have hth_ne : qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m) ≠ 0 :=
      qThetaFn_ne_zero hqnorm hμm_ne (fun k hk ↦ hμ_pole (k - m) (by
        have h1 : μ = -((q : ℂ) ^ k) * ((q : ℂ) ^ m)⁻¹ := by
          calc μ = (μ * (q : ℂ) ^ m) * ((q : ℂ) ^ m)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hqm_ne, mul_one]
            _ = -((q : ℂ) ^ k) * ((q : ℂ) ^ m)⁻¹ := by rw [hk]
        rw [h1, zpow_sub₀ hq_ne]; ring))
    rw [h_th_pow]
    calc (q : ℂ) ^ n * z ^ (-(n : ℤ)) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          (lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
            ((1 + lam * (q : ℂ) ^ m) *
              (lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) * (q : ℂ) ^ ((n : ℤ) * ((n : ℤ) - 1)) *
                z ^ (-(n : ℤ)) *
                (q : ℂ) ^ (-(-(n : ℤ) * (-(n : ℤ) - 1) / 2)) *
                qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m))))
        = ((q : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) /
            ((q : ℂ) ^ ((n : ℤ) * ((n : ℤ) - 1)) *
              (q : ℂ) ^ (-(-(n : ℤ) * (-(n : ℤ) - 1) / 2)))) *
            (1 / ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m))) := by
          have hlamn_ne : lam ^ n ≠ 0 := pow_ne_zero n hlam
          have hqmn_ne : (q : ℂ) ^ (m * (n : ℤ)) ≠ 0 := zpow_ne_zero _ hq_ne
          have hqnn_ne : (q : ℂ) ^ ((n : ℤ) * ((n : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ hq_ne
          field_simp [hlamn_ne, hqmn_ne, hqnn_ne, hzn_ne, hq_tri_ne, hden_1, hth_ne]
      _ = 1 / ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m)) := by
          rw [h_q_cancel, one_mul]
  have hs_unit : Summable fun m : ℤ ↦ 1 / qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m) := by
    have hth_ne : qThetaFn (q : ℂ) μ ≠ 0 := qThetaFn_ne_zero hqnorm hμ0 hμ_pole
    have hterm : (fun m : ℤ ↦ 1 / qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m)) =
        fun m : ℤ ↦
          (qThetaFn (q : ℂ) μ)⁻¹ * ((q : ℂ) ^ (m * (m - 1) / 2) * μ ^ m) := by
      ext m
      rw [mul_comm μ ((q : ℂ) ^ m), qThetaFn_qpow_mul hqnorm hq_ne m hμ0, zpow_neg, zpow_neg]
      field_simp [hth_ne, zpow_ne_zero _ hq_ne, zpow_ne_zero m hμ0]
    rw [hterm]
    exact (summable_int_qpow_mul_self hq0 hq1 μ).mul_left _
  have hs_pf1 := summable_inv_add_mul_qThetaFn hq0 hq1 hlam hμ0 hlam_pole hμ_pole
  have h_unit_1 := tsum_inv_qThetaFn_qpow_eq_one hq0 hq1 hμ0 hμ_pole
  have h_symm := tsum_inv_add_mul_qThetaFn_symm hq0 hq1 hlam hμ0 hlam_pole hμ_pole
  have hs_pf2 := summable_inv_add_mul_qThetaFn hq0 hq1 hμ0 hlam hμ_pole hlam_pole
  have h_decomp1 :
      (∑' m : ℤ, 1 / ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m))) =
        1 - lam * ∑' m : ℤ,
          1 / ((lam + (q : ℂ) ^ (-m)) * qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m)) := by
    conv_rhs => enter [1]; rw [← h_unit_1]
    rw [← tsum_mul_left, ← hs_unit.tsum_sub (hs_pf1.mul_left lam)]
    refine tsum_congr fun m ↦ ?_
    have hqm_ne : (q : ℂ) ^ m ≠ 0 := zpow_ne_zero m hq_ne
    have hden_1 : 1 + lam * (q : ℂ) ^ m ≠ 0 := fun h0 ↦
      hlam_pole (-m) (by
        rw [zpow_neg]
        have h1 : lam * (q : ℂ) ^ m = -1 := eq_neg_of_add_eq_zero_right h0
        calc lam = (lam * (q : ℂ) ^ m) * ((q : ℂ) ^ m)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hqm_ne, mul_one]
          _ = -(((q : ℂ) ^ m)⁻¹) := by rw [h1]; ring)
    have hden_2 : lam + (q : ℂ) ^ (-m) ≠ 0 := fun h0 ↦
      hlam_pole (-m) (eq_neg_of_add_eq_zero_left h0)
    have hth_ne : qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m) ≠ 0 :=
      qThetaFn_ne_zero hqnorm (mul_ne_zero hμ0 hqm_ne) (fun k hk ↦ hμ_pole (k - m) (by
        have h1 : μ = -((q : ℂ) ^ k) * ((q : ℂ) ^ m)⁻¹ := by
          calc μ = (μ * (q : ℂ) ^ m) * ((q : ℂ) ^ m)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hqm_ne, mul_one]
            _ = -((q : ℂ) ^ k) * ((q : ℂ) ^ m)⁻¹ := by rw [hk]
        rw [h1, zpow_sub₀ hq_ne]; ring))
    have hden_1' : 1 + (q : ℂ) ^ m * lam ≠ 0 := by rwa [mul_comm]
    have hth_ne' : qThetaFn (q : ℂ) ((q : ℂ) ^ m * μ) ≠ 0 := by rwa [mul_comm]
    rw [zpow_neg]
    field_simp [hden_1, hden_1', hden_2, hth_ne, hth_ne', hqm_ne]
    have hA : lam * (q : ℂ) ^ m * (1 + lam * (q : ℂ) ^ m)⁻¹ +
        lam ^ 2 * ((q : ℂ) ^ m) ^ 2 * (1 + lam * (q : ℂ) ^ m)⁻¹ = lam * (q : ℂ) ^ m := by
      rw [← add_mul, show lam * (q : ℂ) ^ m + lam ^ 2 * ((q : ℂ) ^ m) ^ 2 =
          lam * (q : ℂ) ^ m * (1 + lam * (q : ℂ) ^ m) by ring,
        mul_assoc, mul_inv_cancel₀ hden_1, mul_one]
    linear_combination hA
  have hlam1_pole : ∀ k : ℤ, lam * (q : ℂ) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    apply hlam_pole (k - 1)
    rw [zpow_sub_one₀ hq_ne]
    calc lam = (lam * (q : ℂ)) * (q : ℂ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
      _ = -((q : ℂ) ^ k) * (q : ℂ)⁻¹ := by rw [hk]
      _ = -((q : ℂ) ^ k * (q : ℂ)⁻¹) := by ring
  have h_unit_lam1 := tsum_inv_qThetaFn_qpow_eq_one hq0 hq1 (mul_ne_zero hlam hq_ne) hlam1_pole
  have hs_unit_lam1 : Summable fun m : ℤ ↦
      1 / qThetaFn (q : ℂ) ((lam * (q : ℂ)) * (q : ℂ) ^ m) := by
    have hth_ne : qThetaFn (q : ℂ) (lam * (q : ℂ)) ≠ 0 :=
      qThetaFn_ne_zero hqnorm (mul_ne_zero hlam hq_ne) hlam1_pole
    have hterm : (fun m : ℤ ↦ 1 / qThetaFn (q : ℂ) ((lam * (q : ℂ)) * (q : ℂ) ^ m)) =
        fun m : ℤ ↦ (qThetaFn (q : ℂ) (lam * (q : ℂ)))⁻¹ *
          ((q : ℂ) ^ (m * (m - 1) / 2) * (lam * (q : ℂ)) ^ m) := by
      ext m
      rw [mul_comm (lam * (q : ℂ)) ((q : ℂ) ^ m),
        qThetaFn_qpow_mul hqnorm hq_ne m (mul_ne_zero hlam hq_ne), zpow_neg, zpow_neg]
      field_simp [hth_ne, zpow_ne_zero _ hq_ne, zpow_ne_zero m (mul_ne_zero hlam hq_ne)]
    rw [hterm]
    exact (summable_int_qpow_mul_self hq0 hq1 (lam * (q : ℂ))).mul_left _
  have hs_rhs : Summable fun m : ℤ ↦
      1 / ((1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m))) *
        qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1))) := by
    have heq : (fun m : ℤ ↦
        1 / ((1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m))) *
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))) =
        fun m : ℤ ↦ 1 / qThetaFn (q : ℂ) ((lam * (q : ℂ)) * (q : ℂ) ^ m) -
          lam * (1 / ((μ + (q : ℂ) ^ (-m)) * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m))) := by
      ext m
      have hqm_ne : (q : ℂ) ^ m ≠ 0 := zpow_ne_zero m hq_ne
      have hden_μ : μ + (q : ℂ) ^ (-m) ≠ 0 :=
        fun h0 ↦ hμ_pole (-m) (eq_neg_of_add_eq_zero_left h0)
      have hden_rhs : 1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m)) ≠ 0 :=
        fun h0 ↦ by
          apply hlz_pole m
          have h1 : (q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ)) * ((q : ℂ) ^ m)⁻¹ = -1 := by
            have h2 : (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m)) = -1 :=
              eq_neg_of_add_eq_zero_right h0
            rw [zpow_add₀ hq_ne] at h2
            field_simp [hlam, hq_ne, zpow_ne_zero (n : ℤ) hq_ne, hqm_ne] at h2 ⊢
            exact h2
          calc (q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ))
              = ((q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ)) * ((q : ℂ) ^ m)⁻¹) *
                  (q : ℂ) ^ m := by
                rw [mul_assoc, inv_mul_cancel₀ hqm_ne, mul_one]
            _ = -((q : ℂ) ^ m) := by rw [h1]; ring
      have hth_m : qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m) ≠ 0 :=
        qThetaFn_ne_zero hqnorm (mul_ne_zero hlam hqm_ne) (fun k hk ↦ hlam_pole (k - m) (by
          rw [zpow_sub₀ hq_ne]
          calc lam = (lam * (q : ℂ) ^ m) * ((q : ℂ) ^ m)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hqm_ne, mul_one]
            _ = -((q : ℂ) ^ k) * ((q : ℂ) ^ m)⁻¹ := by rw [hk]
            _ = -((q : ℂ) ^ k / (q : ℂ) ^ m) := by ring))
      have hqth_shift : qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)) =
          (lam * (q : ℂ) ^ m)⁻¹ * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m) := by
        rw [zpow_add_one₀ hq_ne, show lam * ((q : ℂ) ^ m * (q : ℂ)) =
            (q : ℂ) * (lam * (q : ℂ) ^ m) by ring,
          qThetaFn_mul_q hqnorm hq_ne (mul_ne_zero hlam hqm_ne)]
      have hlam_q_eq : lam * (q : ℂ) * (q : ℂ) ^ m = lam * (q : ℂ) ^ (m + 1) := by
        rw [zpow_add_one₀ hq_ne]; ring
      have hden_prod : lam * (q : ℂ) ^ (n : ℤ) * (q : ℂ) ^ m + (q : ℂ) * z ≠ 0 :=
        fun h0 ↦ by
          apply hden_rhs
          rw [zpow_add₀ hq_ne]
          field_simp [hlam, zpow_ne_zero (n : ℤ) hq_ne, hqm_ne]
          simpa using h0
      have hden_prod' : (q : ℂ) * z + lam * (q : ℂ) ^ m * (q : ℂ) ^ (n : ℤ) ≠ 0 := by
        convert hden_prod using 1; ring
      rw [hlam_q_eq, hqth_shift]
      dsimp only [μ]
      rw [zpow_add₀ hq_ne, zpow_neg]
      field_simp [hlam, hq_ne, hz, hqm_ne, zpow_ne_zero (n : ℤ) hq_ne, hden_μ, hden_rhs, hth_m,
        hden_prod, hden_prod']
      ring
    rw [heq]
    exact hs_unit_lam1.sub (hs_pf2.mul_left lam)
  rw [hstep1, h_decomp1, h_symm]
  conv_lhs => enter [1]; rw [← h_unit_lam1]
  have htsum_sub := hs_unit_lam1.tsum_sub (hs_pf2.mul_left lam)
  rw [tsum_mul_left] at htsum_sub
  conv_lhs => rw [← htsum_sub]
  refine tsum_congr fun m ↦ ?_
  have hqm_ne : (q : ℂ) ^ m ≠ 0 := zpow_ne_zero m hq_ne
  have hden_μ : μ + (q : ℂ) ^ (-m) ≠ 0 :=
    fun h0 ↦ hμ_pole (-m) (eq_neg_of_add_eq_zero_left h0)
  have hden_rhs : 1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m)) ≠ 0 := fun h0 ↦ by
    apply hlz_pole m
    have h1 : (q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ)) * ((q : ℂ) ^ m)⁻¹ = -1 := by
      have h2 : (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m)) = -1 :=
        eq_neg_of_add_eq_zero_right h0
      rw [zpow_add₀ hq_ne] at h2
      field_simp [hlam, hq_ne, zpow_ne_zero (n : ℤ) hq_ne, hqm_ne] at h2 ⊢
      exact h2
    calc (q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ))
        = ((q : ℂ) * z / (lam * (q : ℂ) ^ (n : ℤ)) * ((q : ℂ) ^ m)⁻¹) *
            (q : ℂ) ^ m := by
          rw [mul_assoc, inv_mul_cancel₀ hqm_ne, mul_one]
      _ = -((q : ℂ) ^ m) := by rw [h1]; ring
  have hth_m : qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (mul_ne_zero hlam hqm_ne) (fun k hk ↦ hlam_pole (k - m) (by
      rw [zpow_sub₀ hq_ne]
      calc lam = (lam * (q : ℂ) ^ m) * ((q : ℂ) ^ m)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hqm_ne, mul_one]
        _ = -((q : ℂ) ^ k) * ((q : ℂ) ^ m)⁻¹ := by rw [hk]
        _ = -((q : ℂ) ^ k / (q : ℂ) ^ m) := by ring))
  have hqth_shift : qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)) =
      (lam * (q : ℂ) ^ m)⁻¹ * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m) := by
    rw [zpow_add_one₀ hq_ne, show lam * ((q : ℂ) ^ m * (q : ℂ)) =
        (q : ℂ) * (lam * (q : ℂ) ^ m) by ring,
      qThetaFn_mul_q hqnorm hq_ne (mul_ne_zero hlam hqm_ne)]
  have hlam_q_eq : lam * (q : ℂ) * (q : ℂ) ^ m = lam * (q : ℂ) ^ (m + 1) := by
    rw [zpow_add_one₀ hq_ne]; ring
  have hden_prod : lam * (q : ℂ) ^ (n : ℤ) * (q : ℂ) ^ m + (q : ℂ) * z ≠ 0 :=
    fun h0 ↦ by
      apply hden_rhs
      rw [zpow_add₀ hq_ne]
      field_simp [hlam, zpow_ne_zero (n : ℤ) hq_ne, hqm_ne]
      simpa using h0
  have hden_prod' : (q : ℂ) * z + lam * (q : ℂ) ^ m * (q : ℂ) ^ (n : ℤ) ≠ 0 := by
    convert hden_prod using 1; ring
  rw [hlam_q_eq, hqth_shift]
  dsimp only [μ]
  rw [zpow_add₀ hq_ne, zpow_neg]
  field_simp [hlam, hq_ne, hz, hqm_ne, zpow_ne_zero (n : ℤ) hq_ne, hden_μ, hden_rhs, hth_m,
    hden_prod, hden_prod']
  rw [sub_eq_iff_eq_add, ← add_div, div_self (by convert hden_prod' using 1; ring)]

/-- Uniform distance lower bound away from $-q^{\mathbb{Z}}$: for $0 < q < 1$ and $a \ne 0$
avoiding $-q^{\mathbb{Z}}$, there exists $\delta > 0$ such that $\delta \le \|a + q^k\|$ for all
$k \in \mathbb{Z}$. -/
theorem exists_dist_add_qpow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℂ}
    (ha0 : a ≠ 0) (ha_pole : ∀ k : ℤ, a ≠ -((q : ℂ) ^ k)) :
    ∃ δ > (0 : ℝ), ∀ k : ℤ, δ ≤ ‖a + (q : ℂ) ^ k‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (half_pos ha_pos) hq1
  obtain ⟨N₂, hN₂⟩ :=
    exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖a‖ + 1))) hq1
  let S : Finset ℤ := Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ)
  have hS0 : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_pos : ∀ k ∈ S, 0 < ‖a + (q : ℂ) ^ k‖ := fun k _ ↦
    norm_pos_iff.mpr fun h0 ↦ ha_pole k (eq_neg_of_add_eq_zero_left h0)
  let δ : ℝ := min (‖a‖ / 2) (S.inf' ⟨0, hS0⟩ fun k ↦ ‖a + (q : ℂ) ^ k‖)
  have hδ_pos : 0 < δ := lt_min (half_pos ha_pos) ((Finset.lt_inf'_iff _).mpr hS_pos)
  refine ⟨δ, hδ_pos, fun k ↦ ?_⟩
  by_cases hk : k ∈ S
  · exact (min_le_right _ _).trans (Finset.inf'_le _ hk)
  · have hqnorm : ‖(q : ℂ) ^ k‖ = q ^ k := by
      rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_pos hq0 k).le]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk_lo | hk_hi
    · have hle : (N₂ : ℤ) ≤ -k := by omega
      have hq_lt : q ^ (-k) < 1 / (2 * (‖a‖ + 1)) :=
        (zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hle).trans_lt
          (by simpa [zpow_natCast] using hN₂)
      have hqk_ge : 2 * (‖a‖ + 1) ≤ q ^ k := by
        rw [← inv_inv (q ^ k), ← zpow_neg]
        exact (le_inv_comm₀ (by positivity) (zpow_pos hq0 _)).mpr
          (by simpa [one_div] using hq_lt.le)
      have htri := norm_sub_norm_le ((q : ℂ) ^ k) (-a)
      rw [sub_neg_eq_add, add_comm, norm_neg, hqnorm] at htri
      exact (min_le_left _ _).trans (by linarith)
    · have hq_lt : q ^ k < ‖a‖ / 2 :=
        (zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hk_hi.le).trans_lt
          (by simpa [zpow_natCast] using hN₁)
      have htri := norm_sub_norm_le a (-((q : ℂ) ^ k))
      rw [sub_neg_eq_add, norm_neg, hqnorm] at htri
      exact (min_le_left _ _).trans (by linarith)

private lemma exists_dist_one_add_qpow_mul_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha0 : a ≠ 0) (ha_pole : ∀ k : ℤ, a ≠ -((q : ℂ) ^ k)) :
    ∃ δ > (0 : ℝ), ∀ r : ℤ, δ ≤ ‖1 + (q : ℂ) ^ r * a‖ := by
  obtain ⟨δ₁, hδ₁, hdist⟩ := exists_dist_add_qpow_pos hq0 hq1 ha0 ha_pole
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  refine ⟨min (1 / 2) (δ₁ / (2 * ‖a‖)), lt_min (by norm_num) (by positivity), fun r ↦ ?_⟩
  have hqnorm : ‖(q : ℂ) ^ r‖ = q ^ r := by
    rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_pos hq0 r).le]
  rcases le_or_gt (q ^ r * ‖a‖) (1 / 2) with h | h
  · have htri := norm_sub_norm_le (1 : ℂ) (-((q : ℂ) ^ r * a))
    rw [sub_neg_eq_add, norm_neg, norm_one, norm_mul, hqnorm] at htri
    exact (min_le_left _ _).trans (by linarith)
  · have hqr_gt : 1 / (2 * ‖a‖) < q ^ r :=
      (div_lt_iff₀ (mul_pos two_pos ha_pos)).mpr (by linarith)
    have hfac : 1 + (q : ℂ) ^ r * a = (q : ℂ) ^ r * (a + (q : ℂ) ^ (-r)) := by
      rw [mul_add, ← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, add_comm]
    rw [hfac, norm_mul, hqnorm]
    have hmul : δ₁ / (2 * ‖a‖) ≤ q ^ r * ‖a + (q : ℂ) ^ (-r)‖ := by
      calc δ₁ / (2 * ‖a‖) = (1 / (2 * ‖a‖)) * δ₁ := by ring
        _ ≤ q ^ r * ‖a + (q : ℂ) ^ (-r)‖ :=
            mul_le_mul hqr_gt.le (hdist (-r)) hδ₁.le (zpow_pos hq0 r).le
    exact (min_le_right _ _).trans hmul

private lemma exists_dist_mul_qpow_add_qpow_neg_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k)) :
    ∃ δ > (0 : ℝ), ∀ (k : ℤ) (m : ℕ),
      δ ≤ ‖lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ))‖ := by
  obtain ⟨δ, hδ, hdist⟩ := exists_dist_one_add_qpow_mul_pos hq0 hq1 hlam0 hlam_pole
  refine ⟨δ, hδ, fun k m ↦ ?_⟩
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have hfac : lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ)) =
      (q : ℂ) ^ (-(m + 1 : ℤ)) * (1 + (q : ℂ) ^ (k + (m + 1 : ℤ)) * lam) := by
    rw [mul_add, mul_one, ← mul_assoc, ← zpow_add₀ hq_ne,
      show -(m + 1 : ℤ) + (k + (m + 1 : ℤ)) = k by ring]
    ring
  have hqm_ge : 1 ≤ ‖(q : ℂ) ^ (-(m + 1 : ℤ))‖ := by
    rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_pos hq0 _).le,
      show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast]
    exact one_le_inv_iff₀.mpr ⟨pow_pos hq0 _, pow_le_one₀ hq0.le hq1.le⟩
  rw [hfac, norm_mul]
  calc δ = 1 * δ := (one_mul δ).symm
    _ ≤ ‖(q : ℂ) ^ (-(m + 1 : ℤ))‖ * ‖1 + (q : ℂ) ^ (k + (m + 1 : ℤ)) * lam‖ :=
        mul_le_mul hqm_ge (hdist (k + (m + 1 : ℤ))) hδ.le (norm_nonneg _)

private lemma tsum_norm_inv_qThetaFn_mul_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k)) :
    Summable (fun m : ℤ ↦ ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹‖) ∧
      (∑' m : ℤ, ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹‖) =
        ‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
          (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_e hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have hlam1_pole : ∀ m : ℤ, lam * (q : ℂ) ≠ -((q : ℂ) ^ m) := fun m hm ↦ by
    apply hlam_pole (m - 1)
    rw [zpow_sub_one₀ hq_ne]
    calc lam = (lam * (q : ℂ)) * (q : ℂ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
      _ = -((q : ℂ) ^ m) * (q : ℂ)⁻¹ := by rw [hm]
      _ = -((q : ℂ) ^ m * (q : ℂ)⁻¹) := by ring
  have hth_ne : qThetaFn (q : ℂ) (lam * (q : ℂ)) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (mul_ne_zero hlam0 hq_ne) hlam1_pole
  have hterm : ∀ m : ℤ, (qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹ =
      (qThetaFn (q : ℂ) (lam * (q : ℂ)))⁻¹ *
        ((q : ℂ) ^ (m * (m - 1) / 2) * (lam * (q : ℂ)) ^ m) := fun m ↦ by
    rw [zpow_add_one₀ hq_ne,
      show lam * ((q : ℂ) ^ m * (q : ℂ)) = (q : ℂ) ^ m * (lam * (q : ℂ)) by ring,
      qThetaFn_qpow_mul hqnorm hq_ne m (mul_ne_zero hlam0 hq_ne), zpow_neg, zpow_neg]
    field_simp [hth_ne, zpow_ne_zero _ hq_ne, zpow_ne_zero m (mul_ne_zero hlam0 hq_ne)]
  have hsum : Summable fun m : ℤ ↦ ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹‖ := by
    simp_rw [hterm]
    exact ((summable_int_qpow_mul_self hq0 hq1 (lam * (q : ℂ))).mul_left _).norm
  have hnorm_eq : (fun m : ℤ ↦ ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹‖) =
      fun m : ℤ ↦ ‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
        ((q : ℂ) ^ (m * (m - 1) / 2) * (‖lam * (q : ℂ)‖ : ℂ) ^ m).re := by
    ext m
    rw [hterm, norm_mul, norm_inv, norm_mul, norm_zpow, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg hq0.le, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hs_real : Summable fun m : ℤ ↦
      (q : ℂ) ^ (m * (m - 1) / 2) * (‖lam * (q : ℂ)‖ : ℂ) ^ m :=
    summable_int_qpow_mul_self hq0 hq1 (‖lam * (q : ℂ)‖ : ℂ)
  have hlq_ne : (‖lam * (q : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero hlam0 hq_ne))
  refine ⟨hsum, ?_⟩
  rw [hnorm_eq, tsum_mul_left, ← Complex.re_tsum hs_real, ← qThetaFn_eq_tsum hqnorm hlq_ne]

/-- Positivity of the $\lambda$-dependent theta normalization constant appearing in
complex-$\lambda$ bounds on `vHyperDiscrete` and `remainderDiscrete`. -/
theorem norm_inv_qThetaFn_mul_qThetaFn_norm_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k)) :
    0 < ‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
      (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_e hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have hlam1_pole : ∀ m : ℤ, lam * (q : ℂ) ≠ -((q : ℂ) ^ m) := fun m hm ↦ by
    apply hlam_pole (m - 1)
    rw [zpow_sub_one₀ hq_ne]
    calc lam = (lam * (q : ℂ)) * (q : ℂ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
      _ = -((q : ℂ) ^ m) * (q : ℂ)⁻¹ := by rw [hm]
      _ = -((q : ℂ) ^ m * (q : ℂ)⁻¹) := by ring
  have hth_ne : qThetaFn (q : ℂ) (lam * (q : ℂ)) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (mul_ne_zero hlam0 hq_ne) hlam1_pole
  obtain ⟨r, hr_pos, hr_eq⟩ :=
    qThetaFn_ofReal_pos_eq hq0 hq1 (norm_pos_iff.mpr (mul_ne_zero hlam0 hq_ne))
  rw [hr_eq, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hth_ne)) hr_pos

private lemma norm_inv_qThetaFn_mul_qThetaFn_norm_re_ofReal_pos {q lam : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hlam : 0 < lam) :
    ‖qThetaFn (q : ℂ) ((lam : ℂ) * (q : ℂ))‖⁻¹ *
      (qThetaFn (q : ℂ) (‖(lam : ℂ) * (q : ℂ)‖ : ℂ)).re = 1 := by
  have hnn : 0 < lam * q := mul_pos hlam hq0
  have harg : (lam : ℂ) * (q : ℂ) = ((lam * q : ℝ) : ℂ) := by push_cast; rfl
  have hnorm : ‖(lam : ℂ) * (q : ℂ)‖ = lam * q := by
    rw [harg, Complex.norm_real, Real.norm_of_nonneg hnn.le]
  obtain ⟨r, hr_pos, hr_eq⟩ := qThetaFn_ofReal_pos_eq hq0 hq1 hnn
  rw [hnorm, harg, hr_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.ofReal_re]
  exact inv_mul_cancel₀ hr_pos.ne'

/-- General multiplier-bound reduction for `vHyperDiscrete` with complex $\lambda$:
if $\|(1 + \frac{q}{q^{n+m}} \frac{z}{\lambda})^{-1}\| \le C$ for all $m \in \mathbb{Z}$, then
$\|v_{n,\lambda}(z)\| \le C_\lambda C q^{-n} \|z\|^n$. -/
theorem norm_vHyperDiscrete_le_of_mul_bound_complex {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (_hC : 0 ≤ C) {z : ℂ} (hz : z ≠ 0) (n : ℕ)
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k))
    (hden : ∀ m : ℤ, ‖1 + ((q / q ^ ((n : ℤ) + m) : ℝ) : ℂ) * (z / lam)‖⁻¹ ≤ C) :
    ‖vHyperDiscrete q lam n z‖ ≤
      (‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
        (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) *
        C * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have h_id := vHyperDiscrete_eq_tsum_inv_add_qThetaFn hq0 hq1 hlam0 hz hlam_pole hz_pole n
  obtain ⟨hsum_real, htsum_eq⟩ := tsum_norm_inv_qThetaFn_mul_qpow hq0 hq1 hlam0 hlam_pole
  set C_lam : ℝ := ‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
    (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re
  have hterm_le : ∀ m : ℤ,
      ‖1 / ((1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m))) *
        qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))‖ ≤
        C * ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹‖ := fun m ↦ by
    have hsc : (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m)) =
        ((q / q ^ ((n : ℤ) + m) : ℝ) : ℂ) * (z / lam) := by
      rw [← Complex.ofReal_zpow]; push_cast
      field_simp [hlam0, zpow_ne_zero ((n : ℤ) + m) hq_ne]
    rw [one_div, mul_inv, norm_mul, norm_inv, hsc]
    exact mul_le_mul_of_nonneg_right (hden m) (norm_nonneg _)
  have h_prod_bd :
      ‖(q : ℂ) ^ n * z ^ (-(n : ℤ)) * vHyperDiscrete q lam n z‖ ≤ C_lam * C := by
    rw [h_id]
    have hs_term : Summable fun m : ℤ ↦
        ‖1 / ((1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m))) *
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))‖ :=
      (hsum_real.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc ‖∑' m : ℤ, _‖
        ≤ ∑' m : ℤ,
            ‖1 / ((1 + (q : ℂ) * z / (lam * (q : ℂ) ^ ((n : ℤ) + m))) *
              qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))‖ :=
          norm_tsum_le_tsum_norm hs_term
      _ ≤ ∑' m : ℤ, C * ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ (m + 1)))⁻¹‖ :=
          hs_term.tsum_le_tsum hterm_le (hsum_real.mul_left C)
      _ = C_lam * C := by rw [tsum_mul_left, htsum_eq, mul_comm]
  rw [norm_mul, norm_mul, norm_pow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    at h_prod_bd
  have hqz_pos : 0 < q ^ n * ‖z‖ ^ (-(n : ℤ)) :=
    mul_pos (pow_pos hq0 n) (zpow_pos (norm_pos_iff.mpr hz) _)
  have h_fin := mul_le_mul_of_nonneg_left h_prod_bd (inv_pos.mpr hqz_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hqz_pos.ne', one_mul] at h_fin
  refine h_fin.trans_eq ?_
  rw [mul_inv, zpow_neg ‖z‖ n, inv_inv, zpow_natCast, ← zpow_natCast q n, ← zpow_neg]
  ring

private lemma div_ne_neg_qpow_of_re_nonneg {q : ℝ} (hq0 : 0 < q) {lam z : ℂ}
    (hre : 0 ≤ (z / lam).re) (k : ℤ) : lam / z ≠ -((q : ℂ) ^ k) := fun hk ↦ by
  have hre' : 0 ≤ (lam / z).re := by
    rw [show lam / z = (z / lam)⁻¹ by rw [inv_div], Complex.inv_re]
    exact div_nonneg hre (Complex.normSq_nonneg _)
  rw [hk, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre'
  linarith [zpow_pos hq0 k]

private lemma div_ne_neg_qpow_of_sin_arg {q : ℝ} {lam z : ℂ}
    (hz0 : z ≠ 0) (hlam0 : lam ≠ 0) (hsin : Real.sin (z / lam).arg ≠ 0) (k : ℤ) :
    lam / z ≠ -((q : ℂ) ^ k) := fun hk ↦ by
  have hw0 : z / lam ≠ 0 := div_ne_zero hz0 hlam0
  have hinv : z / lam = -((q : ℂ) ^ (-k)) := by
    rw [zpow_neg, ← inv_div, hk, inv_neg]
  have him : (z / lam).im = 0 := by
    rw [hinv, ← Complex.ofReal_zpow, Complex.neg_im, Complex.ofReal_im, neg_zero]
  have harg : (z / lam).arg = 0 ∨ (z / lam).arg = Real.pi := by
    rw [Complex.arg_eq_zero_iff, Complex.arg_eq_pi_iff]
    rcases lt_or_gt_of_ne (fun hre ↦ hw0 (Complex.ext hre him)) with h | h
    · right; exact ⟨h, him⟩
    · left; exact ⟨h.le, him⟩
  rcases harg with h | h <;> simp [h] at hsin

/-- Complex-$\lambda$ half-plane bound on `vHyperDiscrete`:
for $\lambda \ne 0$ avoiding $-q^{\mathbb{Z}}$, $z \ne 0$, and $\mathrm{Re}(z/\lambda) \ge 0$,
$\|v_{n,\lambda}(z)\| \le C_\lambda q^{-n} \|z\|^n$. -/
theorem norm_vHyperDiscrete_le_of_re_nonneg_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hre : 0 ≤ (z / lam).re) :
    ‖vHyperDiscrete q lam n z‖ ≤
      (‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
        (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) *
        q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  simpa [mul_one] using norm_vHyperDiscrete_le_of_mul_bound_complex hq0 hq1 hlam0 hlam_pole
    zero_le_one hz0 n (div_ne_neg_qpow_of_re_nonneg hq0 hre)
    fun m ↦ norm_one_add_mul_inv_le_of_re_nonneg (by positivity) hre

/-- Complex-$\lambda$ sector bound on `vHyperDiscrete`:
for $\lambda \ne 0$ avoiding $-q^{\mathbb{Z}}$, $z \ne 0$, and $\sin(\arg(z/\lambda)) \ne 0$,
$\|v_{n,\lambda}(z)\| \le C_\lambda |\sin(\arg(z/\lambda))|^{-1} q^{-n} \|z\|^n$. -/
theorem norm_vHyperDiscrete_le_of_sector_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hsin : Real.sin (z / lam).arg ≠ 0) :
    ‖vHyperDiscrete q lam n z‖ ≤
      (‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
        (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) *
        |Real.sin (z / lam).arg|⁻¹ * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  exact norm_vHyperDiscrete_le_of_mul_bound_complex hq0 hq1 hlam0 hlam_pole
    (inv_nonneg.mpr (abs_nonneg _)) hz0 n (div_ne_neg_qpow_of_sin_arg hz0 hlam0 hsin)
    fun m ↦ norm_one_add_mul_inv_le_of_sin_arg (by positivity) (div_ne_zero hz0 hlam0) hsin

/-- Uniform non-pole bound on `vHyperDiscrete` for complex $\lambda$: for $\lambda \ne 0$
avoiding $-q^{\mathbb{Z}}$, $z \ne 0$, and $\lambda / z \notin -q^{\mathbb{Z}}$, there exists
$C > 0$ such that $\|v_{n,\lambda}(z)\| \le C q^{-n} \|z\|^n$ for all $n$. -/
theorem vHyperDiscrete_bound_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    {z : ℂ} (hz0 : z ≠ 0) (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖vHyperDiscrete q lam n z‖ ≤ C * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have ha_pole : ∀ k : ℤ, z / lam ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    apply hz_pole (-k)
    rw [zpow_neg, ← inv_div, hk, inv_neg]
  obtain ⟨δ, hδ, hdist⟩ :=
    exists_dist_one_add_qpow_mul_pos hq0 hq1 (div_ne_zero hz0 hlam0) ha_pole
  have hC_pos := norm_inv_qThetaFn_mul_qThetaFn_norm_re_pos hq0 hq1 hlam0 hlam_pole
  refine ⟨(‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
      (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) * δ⁻¹,
    mul_pos hC_pos (inv_pos.mpr hδ), fun n ↦ ?_⟩
  have hden : ∀ m : ℤ, ‖1 + ((q / q ^ ((n : ℤ) + m) : ℝ) : ℂ) * (z / lam)‖⁻¹ ≤ δ⁻¹ := fun m ↦ by
    have hq_eq : ((q / q ^ ((n : ℤ) + m) : ℝ) : ℂ) = (q : ℂ) ^ (1 - ((n : ℤ) + m)) := by
      rw [Complex.ofReal_div, Complex.ofReal_zpow, zpow_sub₀ (q_ne_zero_e hq0), zpow_one]
    rw [hq_eq]
    exact inv_anti₀ hδ (hdist (1 - ((n : ℤ) + m)))
  simpa only [mul_assoc] using norm_vHyperDiscrete_le_of_mul_bound_complex hq0 hq1 hlam0 hlam_pole
    (inv_pos.mpr hδ).le hz0 n hz_pole hden

/-- Half-plane bound `\eqref{RNbound0}` on `vHyperDiscrete` (main text line 729–730):
for $\lambda > 0$, $\mathrm{Re}(z) \ge 0$, $z \ne 0$, $|v_{n,\lambda}(z)| \le q^{-n} |z|^n$. -/
theorem norm_vHyperDiscrete_le_of_re_nonneg {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz_re : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖vHyperDiscrete q (lam : ℂ) n z‖ ≤ q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hre : 0 ≤ (z / (lam : ℂ)).re := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_pos.mpr hlam).le hz_re
  have hbd := norm_vHyperDiscrete_le_of_re_nonneg_complex hq0 hq1
    (Complex.ofReal_ne_zero.mpr hlam.ne') (ofReal_ne_neg_qpow hq0 hlam) n hz0 hre
  rwa [norm_inv_qThetaFn_mul_qThetaFn_norm_re_ofReal_pos hq0 hq1 hlam, one_mul] at hbd

/-- Sector bound `\eqref{RNboundC}` on `vHyperDiscrete` (main text line 732–734):
for $\lambda > 0$, $z \ne 0$, $\sin(\arg z) \ne 0$,
$|v_{n,\lambda}(z)| \le |\sin(\arg z)|^{-1} q^{-n} |z|^n$. -/
theorem norm_vHyperDiscrete_le_of_sector {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hsin : Real.sin z.arg ≠ 0) :
    ‖vHyperDiscrete q (lam : ℂ) n z‖ ≤
      |Real.sin z.arg|⁻¹ * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have harg : (z / (lam : ℂ)).arg = z.arg := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_real_mul _ (inv_pos.mpr hlam)]
  have hbd := norm_vHyperDiscrete_le_of_sector_complex hq0 hq1
    (Complex.ofReal_ne_zero.mpr hlam.ne') (ofReal_ne_neg_qpow hq0 hlam) n hz0
    (by rwa [harg])
  rwa [harg, norm_inv_qThetaFn_mul_qThetaFn_norm_re_ofReal_pos hq0 hq1 hlam, one_mul] at hbd

/-- Uniform slit-plane bound on `vHyperDiscrete`: for $\lambda > 0$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$, there exists $C > 0$ such that
$\|v_{n,\lambda}(z)\| \le C q^{-n} \|z\|^n$ for all $n$. -/
theorem vHyperDiscrete_bound_slitPlane {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      ‖vHyperDiscrete q (lam : ℂ) n z‖ ≤ C * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rcases le_or_gt 0 z.re with hz_re | hz_re
  · refine ⟨1, one_pos, fun n ↦ ?_⟩
    simpa using norm_vHyperDiscrete_le_of_re_nonneg hq0 hq1 hlam n hz_re hz0
  · have hzim : z.im ≠ 0 := by
      rcases hz with h | h
      · linarith
      · exact h
    have hsin : Real.sin z.arg ≠ 0 := by
      intro h0
      rw [Complex.sin_arg] at h0
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      exact hzim ((div_eq_zero_iff.mp h0).resolve_right hzn)
    refine ⟨|Real.sin z.arg|⁻¹, inv_pos.mpr (abs_pos.mpr hsin), fun n ↦ ?_⟩
    exact norm_vHyperDiscrete_le_of_sector hq0 hq1 hlam n hz0 hsin

/-- Complex-$\lambda$ exact resummation `\eqref{yvnexpression}` / `\eqref{exactresummation}` for
`ySolDiscrete`: for $\lambda \ne 0$ avoiding $-q^{\mathbb{Z}}$, $z \ne 0$ with
$\lambda / z \notin -q^{\mathbb{Z}}$, and $\|z\| < q / D$,
$y_\lambda(z) = \sum_{\ell=0}^\infty \sum_{m=0}^\ell d_m \alpha_{\ell-m} z^m$
$\times v_{\ell-m,\lambda}(z)$. -/
theorem ySolDiscrete_eq_tsum_vHyperDiscrete_complex {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k))
    (hz_rad : ‖z‖ < q / D) :
    ySolDiscrete q lam a b z =
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperDiscrete q lam (l - m) z := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_e hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have hlam_norm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨δ₀, hδ₀, hsep_lam⟩ := exists_dist_mul_qpow_add_qpow_neg_pos hq0 hq1 hlam0 hlam_pole
  let g : ℕ → ℤ → ℂ := fun l k ↦
    (lam * (q : ℂ) ^ k) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      (∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          (lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ)))) /
      qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / z)
  have hrow_hasSum : ∀ k : ℤ,
      HasSum (fun l : ℕ ↦ g l k)
        (qBorelMerom (q : ℂ) a b ((q : ℂ) ^ k * lam) /
          qThetaFn (q : ℂ) ((q : ℂ) ^ k * lam / z)) := fun k ↦ by
    have hs := (summable_norm_qBorelMerom hq0 hq1 hM hD.le hδ₀ hsum (hsep_lam k)).of_norm
    have harg_eq : lam * (q : ℂ) ^ k = (q : ℂ) ^ k * lam := mul_comm _ _
    rw [← harg_eq, qBorelMerom_def]
    exact hs.hasSum.div_const _
  let μ₀ : ℂ := lam / z
  have hμ₀_ne : μ₀ ≠ 0 := div_ne_zero hlam0 hz0
  have hth₀_ne : qThetaFn (q : ℂ) μ₀ ≠ 0 := qThetaFn_ne_zero hqnorm hμ₀_ne hz_pole
  have hinv_theta_bd : ∀ k : ℤ,
      ‖(qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / z))⁻¹‖ =
        ‖qThetaFn (q : ℂ) μ₀‖⁻¹ *
          (q ^ (k * (k - 1) / 2) * (‖lam‖ / ‖z‖) ^ k) := fun k ↦ by
    have harg : lam * (q : ℂ) ^ k / z = (q : ℂ) ^ k * μ₀ := by dsimp only [μ₀]; ring
    rw [harg, qThetaFn_qpow_mul hqnorm hq_ne k hμ₀_ne, mul_inv, mul_inv, norm_mul, norm_mul,
      ← zpow_neg, neg_neg, ← zpow_neg, neg_neg, norm_zpow, norm_zpow, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hμ_norm : ‖μ₀‖ = ‖lam‖ / ‖z‖ := by dsimp only [μ₀]; rw [norm_div]
    rw [hμ_norm]; ring
  have hg_norm_summable : Summable fun p : ℕ × ℤ ↦ ‖g p.1 p.2‖ := by
    have hDzq : D * ‖z‖ / q < 1 := (div_lt_one hq0).mpr (by
      calc D * ‖z‖ < D * (q / D) := mul_lt_mul_of_pos_left hz_rad hD
        _ = q := mul_div_cancel₀ q hD.ne')
    have hsum_l : Summable fun l : ℕ ↦
        (M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) * (D * ‖z‖ / q) ^ l :=
      (summable_geometric_of_lt_one (by positivity) hDzq).mul_left _
    have hsum_k : ∀ l : ℕ, Summable fun k : ℤ ↦
        (q : ℝ) ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k := fun l ↦ by
      have hs :=
        (summable_int_qpow_mul_self hq0 hq1 ((‖lam‖ * q ^ (l : ℤ) / ‖z‖ : ℝ) : ℂ)).norm
      refine hs.congr fun k ↦ ?_
      rw [norm_mul, norm_zpow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum_k_eq : ∀ l : ℕ,
        (∑' k : ℤ, (q : ℝ) ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k) =
          (qThetaFn (q : ℂ) ((‖lam‖ * q ^ (l : ℤ) / ‖z‖ : ℝ) : ℂ)).re := fun l ↦ by
      have harg_ne : ((‖lam‖ * q ^ (l : ℤ) / ‖z‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hqt := congrArg Complex.re (qThetaFn_eq_tsum hqnorm harg_ne)
      have hs_c :=
        summable_int_qpow_mul_self hq0 hq1 ((‖lam‖ * q ^ (l : ℤ) / ‖z‖ : ℝ) : ℂ)
      rw [Complex.re_tsum hs_c] at hqt
      rw [hqt]
      refine tsum_congr fun k ↦ ?_
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hθ_scaled : ∀ l : ℕ,
        (∑' k : ℤ, q ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k) =
          (‖z‖ / ‖lam‖) ^ l * q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) *
            (qThetaFn (q : ℂ) ((‖lam‖ / ‖z‖ : ℝ) : ℂ)).re := fun l ↦ by
      rw [hsum_k_eq l]
      have harg_c : ((‖lam‖ * q ^ (l : ℤ) / ‖z‖ : ℝ) : ℂ) =
          (q : ℂ) ^ (l : ℤ) * ((‖lam‖ / ‖z‖ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_zpow]; push_cast; ring
      have hne_c : ((‖lam‖ / ‖z‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [harg_c, qThetaFn_qpow_mul hqnorm hq_ne (l : ℤ) hne_c, zpow_neg, zpow_neg]
      have hpow_c : (((‖lam‖ / ‖z‖ : ℝ) : ℂ) ^ (l : ℤ))⁻¹ =
          (((‖z‖ / ‖lam‖) ^ l : ℝ) : ℂ) := by
        rw [zpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
        congr 1; rw [← inv_pow, inv_div]
      have hq_c : ((q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 1)) / 2))⁻¹ =
          ((q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_inv, ← zpow_neg]
      rw [hpow_c, hq_c, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have hbd_prod : ∀ p : ℕ × ℤ,
        ‖g p.1 p.2‖ ≤
          (M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
            (D ^ p.1 * q ^ (((p.1 : ℤ) * ((p.1 : ℤ) - 3)) / 2)) *
            (‖lam‖ ^ p.1 *
              (q ^ (p.2 * (p.2 - 1) / 2) * (‖lam‖ * q ^ (p.1 : ℤ) / ‖z‖) ^ p.2)) := by
      rintro ⟨l, k⟩
      have hsum_bd : ‖∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤
          M * D ^ l * δ₀⁻¹ := by
        calc ‖∑ m ∈ Finset.range (l + 1), _‖
            ≤ ∑ m ∈ Finset.range (l + 1),
                ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * δ₀⁻¹ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
              rw [norm_div, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ₀ (hsep_lam k m)) (norm_nonneg _)
          _ = (∑ m ∈ Finset.range (l + 1),
                ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) * δ₀⁻¹ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (M * D ^ l) * δ₀⁻¹ := mul_le_mul_of_nonneg_right (hsum l) (inv_pos.mpr hδ₀).le
      have hq_norm : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
          q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹ := by
        rw [zpow_sub_one₀ hq_ne, norm_mul, norm_inv, norm_zpow, Complex.norm_real,
          Real.norm_of_nonneg hq0.le]
      have hlam_qk_norm : ‖lam * (q : ℂ) ^ k‖ = ‖lam‖ * q ^ k := by
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      dsimp only [g]
      rw [norm_div, norm_mul, norm_mul, norm_pow, hq_norm, hlam_qk_norm, div_eq_mul_inv,
        ← norm_inv, hinv_theta_bd k]
      calc (‖lam‖ * q ^ k) ^ l * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
            ‖∑ m ∈ Finset.range (l + 1), _‖ *
            (‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q ^ (k * (k - 1) / 2) * (‖lam‖ / ‖z‖) ^ k))
          ≤ (‖lam‖ * q ^ k) ^ l * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
              (M * D ^ l * δ₀⁻¹) *
              (‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q ^ (k * (k - 1) / 2) * (‖lam‖ / ‖z‖) ^ k)) := by
            gcongr
        _ = (M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
              (D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) *
              (‖lam‖ ^ l * (q ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k)) := by
            have hpow1 : (‖lam‖ * q ^ k) ^ l = ‖lam‖ ^ l * (q ^ (l : ℤ)) ^ k := by
              rw [mul_pow, ← zpow_natCast (q ^ k) l, ← zpow_mul, mul_comm k (l : ℤ), zpow_mul]
            have hpow2 : (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k =
                (q ^ (l : ℤ)) ^ k * (‖lam‖ / ‖z‖) ^ k := by
              rw [show ‖lam‖ * q ^ (l : ℤ) / ‖z‖ = q ^ (l : ℤ) * (‖lam‖ / ‖z‖) by ring, mul_zpow]
            rw [hpow1, hpow2, mul_inv]
            ring
    let F_maj : ℕ × ℤ → ℝ := fun p ↦
      (M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
        (D ^ p.1 * q ^ (((p.1 : ℤ) * ((p.1 : ℤ) - 3)) / 2)) *
        (‖lam‖ ^ p.1 * (q ^ (p.2 * (p.2 - 1) / 2) * (‖lam‖ * q ^ (p.1 : ℤ) / ‖z‖) ^ p.2))
    have hF_summable : Summable F_maj := by
      refine Summable.of_norm ?_
      have h_row : ∀ l : ℕ, Summable fun k : ℤ ↦ ‖F_maj (l, k)‖ := fun l ↦ by
        refine ((hsum_k l).mul_left
          ((M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
            (D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) * ‖lam‖ ^ l)).congr fun k ↦ ?_
        dsimp only [F_maj]
        rw [Real.norm_of_nonneg (by positivity)]
        ring
      have h_col : Summable fun l : ℕ ↦ ∑' k : ℤ, ‖F_maj (l, k)‖ := by
        have hcol_eq : (fun l : ℕ ↦ ∑' k : ℤ, ‖F_maj (l, k)‖) =
            fun l : ℕ ↦ (qThetaFn (q : ℂ) ((‖lam‖ / ‖z‖ : ℝ) : ℂ)).re *
              ((M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) * (D * ‖z‖ / q) ^ l) := by
          ext l
          have hnn : (fun k : ℤ ↦ ‖F_maj (l, k)‖) = fun k : ℤ ↦
              ((M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
                (D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) * ‖lam‖ ^ l) *
                (q ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k) := by
            ext k; dsimp only [F_maj]; rw [Real.norm_of_nonneg (by positivity)]; ring
          rw [hnn, tsum_mul_left, hθ_scaled l]
          have hq_exp : q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) *
              q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) = q ^ (-(l : ℤ)) := by
            rw [← zpow_add₀ hq0.ne']
            congr 1
            have h := qExp_l_sub_three_helper l
            omega
          calc ((M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
                (D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) * ‖lam‖ ^ l) *
                ((‖z‖ / ‖lam‖) ^ l * q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) *
                  (qThetaFn (q : ℂ) ((‖lam‖ / ‖z‖ : ℝ) : ℂ)).re)
              = (qThetaFn (q : ℂ) ((‖lam‖ / ‖z‖ : ℝ) : ℂ)).re *
                  ((M * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q * δ₀)⁻¹) *
                    (D ^ l * (‖lam‖ ^ l * (‖z‖ / ‖lam‖) ^ l) *
                      (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) *
                        q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2))))) := by ring
            _ = _ := by
                rw [hq_exp, ← mul_pow, mul_div_cancel₀ _ hlam_norm_pos.ne',
                  zpow_neg, zpow_natCast, div_pow, mul_pow]
                ring
        rw [hcol_eq]
        exact hsum_l.mul_left _
      exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨h_row, h_col⟩
    exact hF_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_prod
  have hg_summable : Summable fun p : ℕ × ℤ ↦ g p.1 p.2 := hg_norm_summable.of_norm
  have hcomm := hg_summable.tsum_comm'
    (fun l ↦ hg_summable.prod_factor l) (fun k ↦ hg_summable.prod_symm.prod_factor k)
  dsimp only at hcomm
  rw [ySolDiscrete_def, qLaplaceDiscrete_def]
  have h_lhs : (∑' k : ℤ, qBorelMerom (q : ℂ) a b ((q : ℂ) ^ k * lam) /
      qThetaFn (q : ℂ) ((q : ℂ) ^ k * lam / z)) = ∑' k : ℤ, ∑' l : ℕ, g l k :=
    tsum_congr fun k ↦ (hrow_hasSum k).tsum_eq.symm
  rw [h_lhs, hcomm]
  refine tsum_congr fun l ↦ ?_
  have hcol_split : (∑' k : ℤ, g l k) = ∑ m ∈ Finset.range (l + 1),
      ∑' k : ℤ,
        (lam * (q : ℂ) ^ k) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ)))) /
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / z) := by
    have h_each_sum : ∀ m ∈ Finset.range (l + 1), Summable fun k : ℤ ↦
        (lam * (q : ℂ) ^ k) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ)))) /
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / z) := by
      intro m _
      have hs_base : Summable fun k : ℤ ↦
          q ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k := by
        have hs :=
          (summable_int_qpow_mul_self hq0 hq1 ((‖lam‖ * q ^ (l : ℤ) / ‖z‖ : ℝ) : ℂ)).norm
        exact hs.congr fun k ↦ by
          rw [norm_mul, norm_zpow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      let C_m : ℝ := ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
        q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹ * δ₀⁻¹ * ‖qThetaFn (q : ℂ) μ₀‖⁻¹ * ‖lam‖ ^ l
      refine (hs_base.mul_left C_m).of_norm_bounded fun k ↦ ?_
      have hden_inv : ‖lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹ ≤ δ₀⁻¹ :=
        inv_anti₀ hδ₀ (hsep_lam k m)
      have hq_norm : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
          q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹ := by
        rw [zpow_sub_one₀ hq_ne, norm_mul, norm_inv, norm_zpow, Complex.norm_real,
          Real.norm_of_nonneg hq0.le]
      have hlam_qk_norm : ‖lam * (q : ℂ) ^ k‖ = ‖lam‖ * q ^ k := by
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_div, hq_norm, hlam_qk_norm, div_eq_mul_inv,
        ← norm_inv, hinv_theta_bd k]
      have hpow1 : (‖lam‖ * q ^ k) ^ l = ‖lam‖ ^ l * (q ^ (l : ℤ)) ^ k := by
        rw [mul_pow, ← zpow_natCast (q ^ k) l, ← zpow_mul, mul_comm k (l : ℤ), zpow_mul]
      have hpow2 : (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k =
          (q ^ (l : ℤ)) ^ k * (‖lam‖ / ‖z‖) ^ k := by
        rw [show ‖lam‖ * q ^ (l : ℤ) / ‖z‖ = q ^ (l : ℤ) * (‖lam‖ / ‖z‖) by ring, mul_zpow]
      calc (‖lam‖ * q ^ k) ^ l * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
            (‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
              ‖lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹) *
            (‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q ^ (k * (k - 1) / 2) * (‖lam‖ / ‖z‖) ^ k))
          ≤ (‖lam‖ * q ^ k) ^ l * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
              (‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * δ₀⁻¹) *
              (‖qThetaFn (q : ℂ) μ₀‖⁻¹ * (q ^ (k * (k - 1) / 2) * (‖lam‖ / ‖z‖) ^ k)) := by
            gcongr
        _ = C_m * (q ^ (k * (k - 1) / 2) * (‖lam‖ * q ^ (l : ℤ) / ‖z‖) ^ k) := by
            dsimp only [C_m]; rw [hpow1, hpow2]; ring
    rw [← Summable.tsum_finsetSum h_each_sum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hcol_split]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hshift_eq :
      (∑' k : ℤ,
        (lam * (q : ℂ) ^ k) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (lam * (q : ℂ) ^ k + (q : ℂ) ^ (-(m + 1 : ℤ)))) /
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / z)) =
      ∑' r : ℤ,
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
          ((q : ℂ) ^ (-((m : ℤ) ^ 2) - (((l - m : ℕ) : ℤ) - 1) * (m : ℤ)) *
            ((q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (lam ^ l * (q : ℂ) ^ (r * (l : ℤ)) /
                ((1 + lam * (q : ℂ) ^ r) *
                  qThetaFn (q : ℂ) (lam * (q : ℂ) ^ r /
                    ((q : ℂ) * (z * (q : ℂ) ^ m))))))) := by
    rw [← (Equiv.addRight (-(m + 1 : ℤ))).tsum_eq]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.coe_addRight]
    have harg : lam * (q : ℂ) ^ (r + -(m + 1 : ℤ)) =
        lam * (q : ℂ) ^ r * (q : ℂ) ^ (-(m + 1 : ℤ)) := by
      rw [zpow_add₀ hq_ne]; ring
    have hq_arg_th : lam * (q : ℂ) ^ r * (q : ℂ) ^ (-(m + 1 : ℤ)) / z =
        lam * (q : ℂ) ^ r / ((q : ℂ) * (z * (q : ℂ) ^ m)) := by
      rw [zpow_neg, zpow_add_one₀ hq_ne, zpow_natCast]
      field_simp [hq_ne, hz0]
    have hpow_l : (lam * (q : ℂ) ^ r * (q : ℂ) ^ (-(m + 1 : ℤ))) ^ l =
        lam ^ l * (q : ℂ) ^ (r * (l : ℤ)) * (q : ℂ) ^ ((-(m + 1 : ℤ)) * (l : ℤ)) := by
      rw [mul_pow, mul_pow, ← zpow_natCast ((q : ℂ) ^ r) l,
        ← zpow_natCast ((q : ℂ) ^ (-(m + 1 : ℤ))) l, ← zpow_mul, ← zpow_mul]
    have hden_eq :
        lam * (q : ℂ) ^ r * (q : ℂ) ^ (-(m + 1 : ℤ)) + (q : ℂ) ^ (-(m + 1 : ℤ)) =
        (q : ℂ) ^ (-(m + 1 : ℤ)) * (1 + lam * (q : ℂ) ^ r) := by ring
    have hqm_eq : (q : ℂ) ^ ((-(m + 1 : ℤ)) * (l : ℤ)) *
        (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) / (q : ℂ) ^ (-(m + 1 : ℤ)) =
        (q : ℂ) ^ (-((m : ℤ) ^ 2) - (((l - m : ℕ) : ℤ) - 1) * (m : ℤ)) *
          (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) := by
      rw [div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne,
        ← zpow_add₀ hq_ne]
      congr 1
      have h := qExp_scale_vHyper_helper l m hm_le
      linarith
    rw [harg, hq_arg_th, hpow_l, hden_eq]
    have hqm1_ne : (q : ℂ) ^ (-(m + 1 : ℤ)) ≠ 0 := zpow_ne_zero _ hq_ne
    calc lam ^ l * (q : ℂ) ^ (r * (l : ℤ)) * (q : ℂ) ^ ((-(m + 1 : ℤ)) * (l : ℤ)) *
          (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            ((q : ℂ) ^ (-(m + 1 : ℤ)) * (1 + lam * (q : ℂ) ^ r))) /
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ r / ((q : ℂ) * (z * (q : ℂ) ^ m)))
        = dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            (((q : ℂ) ^ ((-(m + 1 : ℤ)) * (l : ℤ)) *
              (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) /
                (q : ℂ) ^ (-(m + 1 : ℤ))) *
              (lam ^ l * (q : ℂ) ^ (r * (l : ℤ)) /
                ((1 + lam * (q : ℂ) ^ r) *
                  qThetaFn (q : ℂ)
                    (lam * (q : ℂ) ^ r / ((q : ℂ) * (z * (q : ℂ) ^ m)))))) := by
          field_simp [hqm1_ne]
      _ = _ := by rw [hqm_eq]; ring
  rw [hshift_eq, tsum_mul_left, tsum_mul_left, tsum_mul_left, ← vHyperDiscrete_def]
  have hmul_v := vHyperDiscrete_mul_pow hq0 hq1 hlam0 hlam_pole (l - m) m hz0 hz_pole
  rw [Nat.sub_add_cancel hm_le] at hmul_v
  rw [← hmul_v]
  ring

/-- Exact resummation `\eqref{yvnexpression}` / `\eqref{exactresummation}` for `ySolDiscrete`:
for $\lambda > 0$ and $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$,
$y_\lambda(z) = \sum_{\ell=0}^\infty \sum_{m=0}^\ell d_m \alpha_{\ell-m} z^m$
$\times v_{\ell-m,\lambda}(z)$. -/
theorem ySolDiscrete_eq_tsum_vHyperDiscrete {q lam M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) :
    ySolDiscrete q (lam : ℂ) a b z =
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperDiscrete q (lam : ℂ) (l - m) z :=
  ySolDiscrete_eq_tsum_vHyperDiscrete_complex hq0 hq1 (Complex.ofReal_ne_zero.mpr hlam.ne')
    (ofReal_ne_neg_qpow hq0 hlam) hM hD hsum (Complex.slitPlane_ne_zero hz)
    (ofReal_div_slitPlane_ne_neg_qpow hq0 hlam hz) hz_rad

/-- Complex-$\lambda$ double-series `vnexpansion` `\eqref{vnexpansion}` for `ySolDiscrete`:
for $\lambda \ne 0$ avoiding $-q^{\mathbb{Z}}$, $z \ne 0$,
$\lambda / z \notin -q^{\mathbb{Z}}$, and $\|z\| < q / D$,
$y_\lambda(z) = u(z) \sum_{n=0}^\infty \alpha_n v_{n,\lambda}(z)$. -/
theorem ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete_complex {q M D : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k)) (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k))
    (hz_rad : ‖z‖ < q / D) :
    ySolDiscrete q lam a b z =
      uSol (q : ℂ) a b z *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperDiscrete q lam n z := by
  obtain ⟨C, hC_pos, hC⟩ := vHyperDiscrete_bound_complex hq0 hq1 hlam0 hlam_pole hz0 hz_pole
  rw [ySolDiscrete_eq_tsum_vHyperDiscrete_complex hq0 hq1 hlam0 hlam_pole hM hD hsum
    hz0 hz_pole hz_rad]
  exact ySol_tsum_double_to_uSol_mul hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (vHyperDiscrete q lam) hC

/-- Double-series `vnexpansion` `\eqref{vnexpansion}` for `ySolDiscrete`:
for $\lambda > 0$ and $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$,
$y_\lambda(z) = u(z) \sum_{n=0}^\infty \alpha_n v_{n,\lambda}(z)$. -/
theorem ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete {q lam M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) :
    ySolDiscrete q (lam : ℂ) a b z =
      uSol (q : ℂ) a b z *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperDiscrete q (lam : ℂ) n z := by
  obtain ⟨C, hC_pos, hC⟩ := vHyperDiscrete_bound_slitPlane hq0 hq1 hlam hz
  rw [ySolDiscrete_eq_tsum_vHyperDiscrete hq0 hq1 hlam hM hD hsum hz hz_rad]
  exact ySol_tsum_double_to_uSol_mul hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (vHyperDiscrete q (lam : ℂ)) hC

private lemma ySol_satisfies_q_difference_of_vn {q A B R₀ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) (hR₀ : 0 < R₀) {a b : ℕ → ℂ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    (v : ℕ → ℂ → ℂ) (y : ℂ → ℂ)
    (hy_eq : ∀ w ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R₀,
      y w = uSol (q : ℂ) a b w * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n w)
    (hv_qdiff : ∀ (n : ℕ) {w : ℂ}, w ∈ Complex.slitPlane →
      v n ((q : ℂ) * w) + w * (q : ℂ) ^ 2 * v n w = w ^ n)
    (hv_bd : ∀ {w : ℂ}, w ∈ Complex.slitPlane →
      ∃ C > (0 : ℝ), ∀ n : ℕ, ‖v n w‖ ≤ C * q ^ (-(n : ℤ)) * ‖w‖ ^ n) :
    let a_fn := fun w : ℂ ↦ ∑' m : ℕ, a m * w ^ m
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    ∃ R > (0 : ℝ), ∀ z ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      z * y (z * (q : ℂ)⁻¹ ^ 2) + a_fn z * y (z * (q : ℂ)⁻¹) - b_fn z * y z = 0 := by
  intro a_fn b_fn
  obtain ⟨K, hK_pos, hK⟩ := norm_alphaCoeff_le hq0 hq1 hA hB ha hb
  obtain ⟨R_b, hR_b_pos, hR_b⟩ := betaProd_div_uSol_eq_tsum_alphaCoeff hq0 hq1 hA hB hb0 ha hb
  let R : ℝ := min (q ^ 2 * R₀) (min (q ^ 2 * R_b)
    (min (q ^ 2 * (max A B)⁻¹) (min (q ^ 2 * B⁻¹) (q ^ 3 * K⁻¹))))
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, fun z ⟨hz_slit, hz_ball⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have hz_R0 : ‖z‖ < q ^ 2 * R₀ := hz_ball.trans_le (min_le_left _ _)
  have hz_Rb : ‖z‖ < q ^ 2 * R_b :=
    hz_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_C : ‖z‖ < q ^ 2 * (max A B)⁻¹ :=
    hz_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_B : ‖z‖ < q ^ 2 * B⁻¹ :=
    hz_ball.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hz_K : ‖z‖ < q ^ 3 * K⁻¹ :=
    hz_ball.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have hq_sq_le1 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hz1_slit : z * (q : ℂ)⁻¹ ∈ Complex.slitPlane := by
    rw [mul_comm, ← zpow_neg_one]
    exact slitPlane_mul_qpow_mem hq0 (-1) hz_slit
  have hz2_slit : z * (q : ℂ)⁻¹ ^ 2 ∈ Complex.slitPlane := by
    have h2 : z * (q : ℂ)⁻¹ ^ 2 = (q : ℂ) ^ (-2 : ℤ) * z := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]; ring
    rw [h2]
    exact slitPlane_mul_qpow_mem hq0 (-2) hz_slit
  have hz1_norm : ‖z * (q : ℂ)⁻¹‖ = ‖z‖ / q := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le, div_eq_mul_inv]
  have hz2_norm : ‖z * (q : ℂ)⁻¹ ^ 2‖ = ‖z‖ / q ^ 2 := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le,
      div_eq_mul_inv, inv_pow]
  have hz_le_z1 : ‖z‖ ≤ ‖z * (q : ℂ)⁻¹‖ := by
    rw [hz1_norm, le_div_iff₀ hq0]
    exact mul_le_of_le_one_right (norm_nonneg z) hq1.le
  have hz1_le_z2 : ‖z * (q : ℂ)⁻¹‖ ≤ ‖z * (q : ℂ)⁻¹ ^ 2‖ := by
    rw [hz1_norm, hz2_norm, div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hq0).mpr hq1.le)
  have hz2_R0 : z * (q : ℂ)⁻¹ ^ 2 ∈ Metric.ball (0 : ℂ) R₀ := by
    rw [Metric.mem_ball, dist_zero_right, hz2_norm, div_lt_iff₀ (sq_pos_of_pos hq0)]
    linarith
  have hz1_R0 : z * (q : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) R₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hz2_R0
    exact hz1_le_z2.trans_lt hz2_R0
  have hz0_R0 : z ∈ Metric.ball (0 : ℂ) R₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hz1_R0
    exact hz_le_z1.trans_lt hz1_R0
  have hz2_Rb : z * (q : ℂ)⁻¹ ^ 2 ∈ Metric.ball (0 : ℂ) R_b := by
    rw [Metric.mem_ball, dist_zero_right, hz2_norm, div_lt_iff₀ (sq_pos_of_pos hq0)]
    linarith
  have hz1_Rb : z * (q : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) R_b := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hz2_Rb
    exact hz1_le_z2.trans_lt hz2_Rb
  have hz2_K : ‖z * (q : ℂ)⁻¹ ^ 2‖ < q * K⁻¹ := by
    rw [hz2_norm, div_lt_iff₀ (sq_pos_of_pos hq0)]
    linarith [show q * K⁻¹ * q ^ 2 = q ^ 3 * K⁻¹ by ring]
  have hz1_K : ‖z * (q : ℂ)⁻¹‖ < q * K⁻¹ := hz1_le_z2.trans_lt hz2_K
  have hz0_K : ‖z‖ < q * K⁻¹ := hz_le_z1.trans_lt hz1_K
  have hs_w : ∀ {w : ℂ}, w ∈ Complex.slitPlane → ‖w‖ < q * K⁻¹ →
      Summable fun n : ℕ ↦ alphaCoeff (q : ℂ) a b n * v n w := fun {w} hw_slit hw_K ↦ by
    obtain ⟨C, hC_pos, hC⟩ := hv_bd hw_slit
    have hKwq : K * ‖w‖ / q < 1 := (div_lt_one hq0).mpr (by
      calc K * ‖w‖ < K * (q * K⁻¹) := mul_lt_mul_of_pos_left hw_K hK_pos
        _ = q := by field_simp [hK_pos.ne'])
    refine ((summable_geometric_of_lt_one (by positivity) hKwq).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) |>.of_norm
    rw [norm_mul]
    calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n w‖
        ≤ K ^ n * (C * q ^ (-(n : ℤ)) * ‖w‖ ^ n) :=
          mul_le_mul (hK n) (hC n) (norm_nonneg _) (by positivity)
      _ = C * (K * ‖w‖ / q) ^ n := by
          rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring
  have hy0 := hy_eq z ⟨hz_slit, hz0_R0⟩
  have hy1 := hy_eq (z * (q : ℂ)⁻¹) ⟨hz1_slit, hz1_R0⟩
  have hy2 := hy_eq (z * (q : ℂ)⁻¹ ^ 2) ⟨hz2_slit, hz2_R0⟩
  have hq_z1 : (q : ℂ) * (z * (q : ℂ)⁻¹) = z := by field_simp [hq_ne]
  have hq_z2 : (q : ℂ) * (z * (q : ℂ)⁻¹ ^ 2) = z * (q : ℂ)⁻¹ := by field_simp [hq_ne]
  have hRb1 := hR_b (z * (q : ℂ)⁻¹) hz1_Rb
  have hRb2 := hR_b (z * (q : ℂ)⁻¹ ^ 2) hz2_Rb
  have hbeta1 : betaProd (q : ℂ) b_fn z =
      uSol (q : ℂ) a b z * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * (z * (q : ℂ)⁻¹) ^ n := by
    have h1 := hRb1.1
    have h := hRb1.2.2
    rw [hq_z1] at h1 h
    dsimp only [b_fn]
    exact ((div_eq_iff (mul_ne_zero h1 hRb1.2.1)).mp h).trans (mul_comm _ _)
  have hbeta2 : betaProd (q : ℂ) b_fn (z * (q : ℂ)⁻¹) =
      uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹ ^ 2) *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * (z * (q : ℂ)⁻¹ ^ 2) ^ n := by
    have h1 := hRb2.1
    have h := hRb2.2.2
    rw [hq_z2] at h1 h
    dsimp only [b_fn]
    exact ((div_eq_iff (mul_ne_zero h1 hRb2.2.1)).mp h).trans (mul_comm _ _)
  have hW1_raw := vnexpansion_satisfies_wronskian (q := (q : ℂ)) (u := uSol (q : ℂ) a b)
    (y := y) (b_fn := b_fn) (alpha := alphaCoeff (q : ℂ) a b) (v := v) (w := z * (q : ℂ)⁻¹)
    (fun n ↦ hv_qdiff n hz1_slit)
    (by rw [hq_z1]; exact hs_w hz_slit hz0_K) (hs_w hz1_slit hz1_K)
    (by rw [hq_z1]; exact hy0) hy1 (by rw [hq_z1]; exact hbeta1)
  have hW2_raw := vnexpansion_satisfies_wronskian (q := (q : ℂ)) (u := uSol (q : ℂ) a b)
    (y := y) (b_fn := b_fn) (alpha := alphaCoeff (q : ℂ) a b) (v := v)
    (w := z * (q : ℂ)⁻¹ ^ 2)
    (fun n ↦ hv_qdiff n hz2_slit)
    (by rw [hq_z2]; exact hs_w hz1_slit hz1_K) (hs_w hz2_slit hz2_K)
    (by rw [hq_z2]; exact hy1) hy2 (by rw [hq_z2]; exact hbeta2)
  have hW1 : y z * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) +
      z * (q : ℂ) * y (z * (q : ℂ)⁻¹) * uSol (q : ℂ) a b z =
      betaProd (q : ℂ) b_fn z := by
    rw [hq_z1] at hW1_raw
    have hmul : z * (q : ℂ)⁻¹ * (q : ℂ) ^ 2 = z * (q : ℂ) := by field_simp [hq_ne]
    simpa only [hmul] using hW1_raw
  have hW2 : y (z * (q : ℂ)⁻¹) * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹ ^ 2) +
      z * y (z * (q : ℂ)⁻¹ ^ 2) * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) =
      betaProd (q : ℂ) b_fn (z * (q : ℂ)⁻¹) := by
    rw [hq_z2] at hW2_raw
    have hmul : z * (q : ℂ)⁻¹ ^ 2 * (q : ℂ) ^ 2 = z := by field_simp [hq_ne]
    simpa only [hmul] using hW2_raw
  have hzC_ball : ‖z‖ < (max A B)⁻¹ :=
    hz_C.trans_le (mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) hq_sq_le1)
  have hzB_ball : ‖z‖ < B⁻¹ :=
    hz_B.trans_le (mul_le_of_le_one_left (inv_nonneg.mpr hB.le) hq_sq_le1)
  exact vnexpansion_satisfies_q_difference hq0 hq1 hA hB ha0 hb0 ha hb hzC_ball hzB_ball
    hW1 hW2 hRb1.2.1

/-- Canonical $q$-difference equation for `ySolE`: for small
$z \in \mathbb{C} \setminus (-\infty, 0]$,
$z y_E(z q^{-2}) + a(z) y_E(z q^{-1}) - b(z) y_E(z) = 0$. -/
theorem ySolE_satisfies_q_difference {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    let a_fn := fun w : ℂ ↦ ∑' m : ℕ, a m * w ^ m
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    ∃ R > (0 : ℝ), ∀ z ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      z * ySolE q a b (z * (q : ℂ)⁻¹ ^ 2) + a_fn z * ySolE q a b (z * (q : ℂ)⁻¹) -
        b_fn z * ySolE q a b z = 0 := by
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 hA hB ha hb
  refine ySol_satisfies_q_difference_of_vn hq0 hq1 hA hB (div_pos hq0 hD) ha0 hb0 ha hb
    (vHyperE q) (ySolE q a b)
    (fun w ⟨hw_slit, hw_ball⟩ ↦ ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM.le hD hsum hw_slit
      (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball))
    (fun n {w} hw ↦ vHyperE_q_difference hq0 hq1 n hw)
    (fun {w} hw ↦ by
      rcases le_or_gt 0 w.re with hre | hre
      · exact ⟨1, one_pos, fun n ↦ by
          simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hre (Complex.slitPlane_ne_zero hw)⟩
      · have harg_lt : |w.arg| < Real.pi := by
          rw [Complex.mem_slitPlane_iff_arg] at hw
          exact lt_of_le_of_ne (Complex.abs_arg_le_pi w) fun h ↦ by
            rcases (abs_eq Real.pi_pos.le).mp h with h1 | h1
            · exact hw.1 h1
            · linarith [Complex.neg_pi_lt_arg w]
        have harg_gt : Real.pi / 2 < |w.arg| := by
          by_contra hle
          push Not at hle
          have hcos : 0 ≤ Real.cos w.arg :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
          have hwre : 0 ≤ w.re := by
            rw [← Complex.norm_mul_cos_arg w]
            exact mul_nonneg (norm_nonneg w) hcos
          linarith
        exact ⟨Real.exp (-((|w.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)), Real.exp_pos _,
          fun n ↦ norm_vHyperE_le_of_sector hq0 hq1 n harg_gt harg_lt⟩)

/-- Canonical $q$-difference equation for `ySolTheta`: for small
$z \in \mathbb{C} \setminus (-\infty, 0]$,
$z y_\theta(z q^{-2}) + a(z) y_\theta(z q^{-1}) - b(z) y_\theta(z) = 0$. -/
theorem ySolTheta_satisfies_q_difference {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    let a_fn := fun w : ℂ ↦ ∑' m : ℕ, a m * w ^ m
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    ∃ R > (0 : ℝ), ∀ z ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      z * ySolTheta q a b (z * (q : ℂ)⁻¹ ^ 2) +
        a_fn z * ySolTheta q a b (z * (q : ℂ)⁻¹) -
        b_fn z * ySolTheta q a b z = 0 := by
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 hA hB ha hb
  refine ySol_satisfies_q_difference_of_vn hq0 hq1 hA hB (div_pos hq0 hD) ha0 hb0 ha hb
    (vHyperTheta q) (ySolTheta q a b)
    (fun w ⟨hw_slit, hw_ball⟩ ↦ ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM.le hD hsum
      hw_slit (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball))
    (fun n {w} hw ↦ vHyperTheta_q_difference hq0 hq1 n hw)
    (fun {w} hw ↦ vHyperTheta_bound_slitPlane hq0 hq1 hw)

/-- Canonical $q$-difference equation for `ySolDiscrete`: for $\lambda > 0$ and small
$z \in \mathbb{C} \setminus (-\infty, 0]$,
$z y_\lambda(z q^{-2}) + a(z) y_\lambda(z q^{-1}) - b(z) y_\lambda(z) = 0$. -/
theorem ySolDiscrete_satisfies_q_difference {q lam A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hA : 0 < A) (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    let a_fn := fun w : ℂ ↦ ∑' m : ℕ, a m * w ^ m
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    ∃ R > (0 : ℝ), ∀ z ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      z * ySolDiscrete q (lam : ℂ) a b (z * (q : ℂ)⁻¹ ^ 2) +
        a_fn z * ySolDiscrete q (lam : ℂ) a b (z * (q : ℂ)⁻¹) -
        b_fn z * ySolDiscrete q (lam : ℂ) a b z = 0 := by
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 hA hB ha hb
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hlam_pole : ∀ m : ℤ, (lam : ℂ) ≠ -((q : ℂ) ^ m) := ofReal_ne_neg_qpow hq0 hlam
  refine ySol_satisfies_q_difference_of_vn hq0 hq1 hA hB (div_pos hq0 hD) ha0 hb0 ha hb
    (vHyperDiscrete q (lam : ℂ)) (ySolDiscrete q (lam : ℂ) a b)
    (fun w ⟨hw_slit, hw_ball⟩ ↦
      ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete hq0 hq1 hlam hM.le hD hsum hw_slit
        (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball))
    (fun n {w} hw ↦
      vHyperDiscrete_q_difference hq0 hq1 hlam_c (Complex.slitPlane_ne_zero hw) hlam_pole
        (ofReal_div_slitPlane_ne_neg_qpow hq0 hlam hw) n)
    (fun {w} hw ↦ vHyperDiscrete_bound_slitPlane hq0 hq1 hlam hw)


end DiscreteExactResummations

end Papers.arxiv_2611_12688
