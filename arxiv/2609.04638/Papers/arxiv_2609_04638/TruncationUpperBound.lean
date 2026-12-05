module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.TruncationVariance

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Uniform-in-Truncation Refined Variance Upper Bound (`arXiv:2609.04638`)

This module extends Lemma 3.1 uniformly across any stationary
centered $L^2$ process $Y$ whose $\rho$-mixing coefficients are dominated by $\rho_X$
(in particular, the right-truncated processes $X_{t,2}$ in Theorem 2.2).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section UniformUpperBound

private lemma dyadic_upper_rec_clt {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mem2 : MemLp (Y 0) 2 μ)
    (hY_rho : ∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k)
    {ell : ℕ → ℝ} {q : ℕ → ℝ} {C_gap : ℝ} (hC_gap : 0 ≤ C_gap)
    (hgap : ∀ j : ℕ, sigma Y μ (twoDagger ell j) ≤
      C_gap * Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt (q (2 ^ j)) * sigma Y μ 1)
    (d : ℕ) :
    (2 : ℝ) ^ (-(((1 + d : ℕ) : ℝ) / 2)) * sigma Y μ (2 ^ (1 + d)) ≤
      (∏ i ∈ Finset.Ico 1 (1 + d), (1 + rhoCoeff X μ (twoDagger ell i)) ^ (1 / 2 : ℝ)) *
        ((2 : ℝ) ^ (-((1 : ℝ) / 2)) * sigma Y μ 2 +
          Real.sqrt 2 * C_gap *
            (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) * sigma Y μ 1) := by
  let w : ℕ → ℝ := fun i ↦ (1 + rhoCoeff X μ (twoDagger ell i)) ^ (1 / 2 : ℝ)
  let P_w : ℕ → ℕ → ℝ := fun k r ↦ ∏ i ∈ Finset.Ico k r, w i
  let u : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma Y μ (2 ^ j)
  have hw_ge1 : ∀ i : ℕ, 1 ≤ w i := fun i ↦
    Real.one_le_rpow (by linarith [rhoCoeff_nonneg X μ (twoDagger ell i)]) (by positivity)
  have hPw_ge1 : ∀ k r : ℕ, 1 ≤ P_w k r := fun k r ↦
    finset_one_le_prod_clt (Finset.Ico k r) fun i _ ↦ hw_ge1 i
  have hu_step : ∀ j : ℕ, u (j + 1) ≤
      w j * u j + Real.sqrt 2 * C_gap * Real.sqrt (q (2 ^ j)) * sigma Y μ 1 := by
    intro j
    have hstep :=
      two_mul_sigma_le_of_rho_le hY_meas hY_stat hY_mem2 hY_rho (2 ^ j) (twoDagger ell j)
    rw [← pow_succ'] at hstep
    have hsqrt_split : Real.sqrt (2 * (1 + rhoCoeff X μ (twoDagger ell j))) =
        Real.sqrt 2 * w j := by
      dsimp only [w]; rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (1 + _)]
    have h2j_cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hscale : (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) / 2)) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have hinv2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hinv2_two : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 = Real.sqrt 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_mul_eq_div,
        div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    have hcancel_j : (2 : ℝ) ^ (-((j : ℝ) / 2)) * Real.sqrt ((2 ^ j : ℕ) : ℝ) = 1 := by
      rw [h2j_cast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      have hexp : -((j : ℝ) / 2) + (j : ℝ) * (1 / 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hinner : sigma Y μ (2 ^ (j + 1)) ≤ Real.sqrt 2 * w j * sigma Y μ (2 ^ j) +
        2 * (C_gap * Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt (q (2 ^ j)) * sigma Y μ 1) := by
      rw [← hsqrt_split]
      linarith [mul_le_mul_of_nonneg_left (hgap j) (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [u]
    have h1 := mul_le_mul_of_nonneg_left hinner
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(((j + 1 : ℕ) : ℝ) / 2)))
    linarith [h1, show (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) / 2)) *
      (Real.sqrt 2 * w j * sigma Y μ (2 ^ j) +
        2 * (C_gap * Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt (q (2 ^ j)) * sigma Y μ 1)) =
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2) * w j *
        ((2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma Y μ (2 ^ j)) +
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) * C_gap *
        ((2 : ℝ) ^ (-((j : ℝ) / 2)) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) *
        Real.sqrt (q (2 ^ j)) * sigma Y μ 1 by rw [hscale]; ring,
      show ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2) * w j *
        ((2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma Y μ (2 ^ j)) +
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) * C_gap *
        ((2 : ℝ) ^ (-((j : ℝ) / 2)) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) *
        Real.sqrt (q (2 ^ j)) * sigma Y μ 1 =
      w j * ((2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma Y μ (2 ^ j)) +
        Real.sqrt 2 * C_gap * Real.sqrt (q (2 ^ j)) * sigma Y μ 1 by
        rw [hinv2, hinv2_two, hcancel_j]; ring]
  have hu1_eq : (2 : ℝ) ^ (-((1 : ℝ) / 2)) * sigma Y μ 2 = u 1 := by
    dsimp only [u]; push_cast; simp
  rw [hu1_eq]
  change u (1 + d) ≤ P_w 1 (1 + d) *
    (u 1 + Real.sqrt 2 * C_gap * (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) * sigma Y μ 1)
  induction d with
  | zero => simp [P_w]
  | succ d ihd =>
    have hs := hu_step (1 + d)
    have hPw_s : P_w 1 (1 + (d + 1)) = P_w 1 (1 + d) * w (1 + d) := by
      dsimp only [P_w]; rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right 1 d)]
    have hsum_s : ∑ i ∈ Finset.Ico 1 (1 + (d + 1)), Real.sqrt (q (2 ^ i)) =
        (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) + Real.sqrt (q (2 ^ (1 + d))) := by
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right 1 d)]
    have h1 := mul_le_mul_of_nonneg_left ihd (le_trans zero_le_one (hw_ge1 (1 + d)))
    have hq_nn : 0 ≤ Real.sqrt 2 * C_gap * Real.sqrt (q (2 ^ (1 + d))) * sigma Y μ 1 := by
      have := sigma_nonneg Y μ 1; positivity
    have htail := le_mul_of_one_le_left hq_nn (hPw_ge1 1 (1 + (d + 1)))
    have hu_eq : u (1 + (d + 1)) = u ((1 + d) + 1) := by ring_nf
    linarith [hs, h1, htail, show w (1 + d) * (P_w 1 (1 + d) *
      (u 1 + Real.sqrt 2 * C_gap *
        (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) * sigma Y μ 1)) =
      P_w 1 (1 + (d + 1)) * (u 1 + Real.sqrt 2 * C_gap *
        (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) * sigma Y μ 1) by rw [hPw_s]; ring,
      show P_w 1 (1 + (d + 1)) * (u 1 + Real.sqrt 2 * C_gap *
        (∑ i ∈ Finset.Ico 1 (1 + (d + 1)), Real.sqrt (q (2 ^ i))) * sigma Y μ 1) =
      P_w 1 (1 + (d + 1)) * (u 1 + Real.sqrt 2 * C_gap *
        (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) * sigma Y μ 1) +
      P_w 1 (1 + (d + 1)) * (Real.sqrt 2 * C_gap * Real.sqrt (q (2 ^ (1 + d))) * sigma Y μ 1) by
        rw [hsum_s]; ring]

private lemma dyadic_upper_sigma_bound_of_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mem2 : MemLp (Y 0) 2 μ)
    (hY_rho : ∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k)
    {ellOver q : ℕ → ℝ} {C_gap C_sq_q C_u : ℝ} (hC_gap : 0 < C_gap) (hC_sq_q : 0 ≤ C_sq_q)
    (hC_u_eq : C_u = Real.sqrt 2 + Real.sqrt 2 * C_gap * C_sq_q)
    (hgap : ∀ i : ℕ, sigma Y μ (twoDagger ellOver i) ≤
      C_gap * Real.sqrt ((2 ^ i : ℕ) : ℝ) * Real.sqrt (q (2 ^ i)) * sigma Y μ 1)
    (hsum_q_le : ∀ r : ℕ, ∑ i ∈ Finset.Ico 1 r, Real.sqrt (q (2 ^ i)) ≤ C_sq_q)
    (j : ℕ) :
    sigma Y μ (2 ^ j) ≤ C_u * (2 : ℝ) ^ ((j : ℝ) / 2) *
      Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i)) *
      sigma Y μ 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero,
      Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, mul_zero,
      Real.exp_zero, mul_one]
    have h1_le_Cu : 1 ≤ C_u := by
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [hC_u_eq]; linarith [show 0 ≤ Real.sqrt 2 * C_gap * C_sq_q by positivity]
    exact le_mul_of_one_le_left (sigma_nonneg Y μ 1) h1_le_Cu
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hj0)
    have hrec := dyadic_upper_rec_clt (ell := ellOver) (q := q)
      hY_meas hY_stat hY_mem2 hY_rho hC_gap.le hgap d
    have hIco_eq : Finset.Ico 1 (1 + d) = Finset.Icc 1 d := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hPw_le : (∏ i ∈ Finset.Ico 1 (1 + d),
        (1 + rhoCoeff X μ (twoDagger ellOver i)) ^ (1 / 2 : ℝ)) ≤
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i)) := by
      have hp1 : (∏ i ∈ Finset.Ico 1 (1 + d),
          (1 + rhoCoeff X μ (twoDagger ellOver i)) ^ (1 / 2 : ℝ)) ≤
          Real.exp ((1 / 2) * ∑ i ∈ Finset.Ico 1 (1 + d),
            rhoCoeff X μ (twoDagger ellOver i)) := by
        calc
          (∏ i ∈ Finset.Ico 1 (1 + d),
              (1 + rhoCoeff X μ (twoDagger ellOver i)) ^ (1 / 2 : ℝ))
              ≤ ∏ i ∈ Finset.Ico 1 (1 + d),
                  Real.exp (rhoCoeff X μ (twoDagger ellOver i) / 2) := by
                refine finset_prod_le_prod_clt (Finset.Ico 1 (1 + d)) ?_ ?_
                · intro i _
                  exact Real.rpow_nonneg
                    (by linarith [rhoCoeff_nonneg X μ (twoDagger ellOver i)]) _
                · intro i _
                  have hadd1 :=
                    (Real.add_one_le_exp (rhoCoeff X μ (twoDagger ellOver i))).trans_eq'
                      (add_comm _ _)
                  have hrp := Real.rpow_le_rpow
                    (by linarith [rhoCoeff_nonneg X μ (twoDagger ellOver i)])
                    hadd1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  refine hrp.trans_eq ?_
                  rw [← Real.exp_mul]; congr 1; ring
          _ = Real.exp ((1 / 2) * ∑ i ∈ Finset.Ico 1 (1 + d),
                  rhoCoeff X μ (twoDagger ellOver i)) := by
                rw [← Real.exp_sum, Finset.mul_sum]
                refine congr_arg Real.exp (Finset.sum_congr rfl fun i _ ↦ ?_)
                ring
      have hsub_sum : ∑ i ∈ Finset.Ico 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i) ≤
          ∑ i ∈ Finset.Icc 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by rw [hIco_eq]; exact Finset.Icc_subset_Icc_right (Nat.le_add_left d 1))
          (fun _ _ _ ↦ rhoCoeff_nonneg X μ _)
      exact hp1.trans (Real.exp_le_exp.mpr (by linarith))
    have hsig2_le : (2 : ℝ) ^ (-((1 : ℝ) / 2)) * sigma Y μ 2 ≤ Real.sqrt 2 * sigma Y μ 1 := by
      have h2 := partialSumStd_add_le hY_meas hY_stat hY_mem2 1 1
      rw [show (1 : ℕ) + 1 = 2 by rfl] at h2
      have hs2 : sigma Y μ 2 ≤ 2 * sigma Y μ 1 := by simp only [sigma_def]; linarith
      have hmul2 : (2 : ℝ) ^ (-((1 : ℝ) / 2)) * 2 = Real.sqrt 2 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_mul_eq_div,
          div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
      calc
        (2 : ℝ) ^ (-((1 : ℝ) / 2)) * sigma Y μ 2
            ≤ (2 : ℝ) ^ (-((1 : ℝ) / 2)) * (2 * sigma Y μ 1) :=
              mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg (by norm_num) _)
        _ = Real.sqrt 2 * sigma Y μ 1 := by rw [← mul_assoc, hmul2]
    have hbr_le : (2 : ℝ) ^ (-((1 : ℝ) / 2)) * sigma Y μ 2 +
        Real.sqrt 2 * C_gap * (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) *
          sigma Y μ 1 ≤ C_u * sigma Y μ 1 := by
      have h1 : Real.sqrt 2 * C_gap *
          (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) * sigma Y μ 1 ≤
          Real.sqrt 2 * C_gap * C_sq_q * sigma Y μ 1 := by
        have hs1 := sigma_nonneg Y μ 1
        gcongr
        exact hsum_q_le (1 + d)
      rw [hC_u_eq]; linarith
    have hbr_nn : 0 ≤ (2 : ℝ) ^ (-((1 : ℝ) / 2)) * sigma Y μ 2 +
        Real.sqrt 2 * C_gap * (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) *
          sigma Y μ 1 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico 1 (1 + d)) ↦
        Real.sqrt_nonneg (q (2 ^ i))
      have := sigma_nonneg Y μ 2; have := sigma_nonneg Y μ 1; positivity
    have hu_b := hrec.trans (mul_le_mul hPw_le hbr_le hbr_nn (Real.exp_pos _).le)
    have hcancel : (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ (-(((1 + d : ℕ) : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hu_b
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (((1 + d : ℕ) : ℝ) / 2))
    rw [← mul_assoc, hcancel, one_mul] at hmul
    linarith [hmul, show (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) *
      (Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i)) *
        (C_u * sigma Y μ 1)) =
      C_u * (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) *
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i)) *
        sigma Y μ 1 by ring]

private lemma overlineEll_overlineH_pos {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁)
    {q : ℕ → ℝ} (hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n) {m : ℕ} (hm : 1 ≤ m) :
    0 < overlineEll q (overlineH X μ c₁ ε₁) m := by
  rw [overlineEll_def]
  exact mul_pos (hq_pos m hm) (inv_pos.mpr (overlineH_pos hX hc₁ m))

private lemma overlineEll_overlineH_antitoneOn {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (hε₁1 : ε₁ < 1)
    {q : ℕ → ℝ} (hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n)
    (hq_anti : AntitoneOn q {n : ℕ | 1 ≤ n}) :
    AntitoneOn (overlineEll q (overlineH X μ c₁ ε₁)) {m : ℕ | 1 ≤ m} := by
  intro m hm n hn hmn
  rw [overlineEll_def, overlineEll_def]
  exact mul_le_mul (hq_anti hm hn hmn)
    (inv_anti₀ (overlineH_pos hX hc₁ m) (overlineH_mono hX hc₁ hε₁1 hm hmn))
    (inv_nonneg.mpr (overlineH_pos hX hc₁ n).le) (hq_pos m hm).le

private lemma sigma_intPart_ell_le_of_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (hε₁1 : ε₁ < 1)
    {q : ℕ → ℝ} (hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n)
    (hq_anti : AntitoneOn q {n : ℕ | 1 ≤ n})
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mean : ∫ ω, Y 0 ω ∂μ = 0)
    (hY_mem2 : MemLp (Y 0) 2 μ)
    {c₁_pel : ℝ} (hc₁_pel_pos : 0 < c₁_pel)
    (hY_pel : ∀ p : ℕ, 1 ≤ p →
      sigma Y μ p ^ 2 ≤
        (p : ℝ) * c₁_pel * (∫ ω, Y 0 ω ^ 2 ∂μ) *
          Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))),
            rhoCoeff X μ (2 ^ i)) / (1 - ε₁)))
    {K_ell : ℕ} (hK_pos : 1 ≤ K_ell)
    (hell1_le : overlineEll q (overlineH X μ c₁ ε₁) 1 ≤ (K_ell : ℝ))
    {C_K C_gap : ℝ} (hCK_pos : 0 < C_K)
    (hCK_eq : C_K = Real.exp (((⌈(1 - ε₁) * log2 (K_ell : ℝ)⌉₊ + 2 : ℕ) : ℝ) / (1 - ε₁)))
    (hC_gap_eq :
      C_gap = Real.sqrt C_K * Real.sqrt (c₁_pel / c₁) / Real.sqrt (∫ ω, X 0 ω ^ 2 ∂μ))
    (m : ℕ) (hm : 1 ≤ m) :
    sigma Y μ (intPart ((m : ℝ) * overlineEll q (overlineH X μ c₁ ε₁) m)) ≤
      C_gap * Real.sqrt (m : ℝ) * Real.sqrt (q m) * sigma Y μ 1 := by
  have hell_pos : ∀ k : ℕ, 1 ≤ k → 0 < overlineEll q (overlineH X μ c₁ ε₁) k := fun k hk ↦
    overlineEll_overlineH_pos hX hc₁ hq_pos hk
  have hell_anti : AntitoneOn (overlineEll q (overlineH X μ c₁ ε₁)) {k : ℕ | 1 ≤ k} :=
    overlineEll_overlineH_antitoneOn hX hc₁ hε₁1 hq_pos hq_anti
  set p : ℕ := intPart ((m : ℝ) * overlineEll q (overlineH X μ c₁ ε₁) m)
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · rw [hp0, sigma_zero]
    have hC_gap_nn : 0 ≤ C_gap := by rw [hC_gap_eq]; positivity
    have hq_nn := (hq_pos m hm).le
    have hs1 := sigma_nonneg Y μ 1
    positivity
  · have hp_le_real : (p : ℝ) ≤ (m : ℝ) * overlineEll q (overlineH X μ c₁ ε₁) m :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (hell_pos m hm).le)
    have hp_le_mK : p ≤ m * K_ell := by
      have h1 : (p : ℝ) ≤ ((m * K_ell : ℕ) : ℝ) := by
        push_cast
        exact hp_le_real.trans (mul_le_mul_of_nonneg_left
          ((hell_anti (show (1 : ℕ) ≤ 1 from le_rfl) hm hm).trans hell1_le)
          (Nat.cast_nonneg m))
      exact_mod_cast h1
    have hh_le : overlineH X μ c₁ ε₁ p ≤ C_K * overlineH X μ c₁ ε₁ m := by
      rw [hCK_eq]
      exact (overlineH_mono hX hc₁ hε₁1 hp_pos hp_le_mK).trans
        (overlineH_mul_const_le hX hc₁ hε₁1 hK_pos hm)
    have hover_p := hY_pel p hp_pos
    have hhexp : Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))),
        rhoCoeff X μ (2 ^ i)) / (1 - ε₁)) =
        overlineH X μ c₁ ε₁ p / (c₁ * ∫ ω, X 0 ω ^ 2 ∂μ) := by
      rw [overlineH_def]; field_simp [hc₁.ne', hX.expect_sq_pos.ne']
    have hY_sq_eq := expect_sq_eq_sq_sigma_one_of_stat hY_meas hY_stat hY_mean hY_mem2
    rw [hhexp, hY_sq_eq] at hover_p
    have hden_pos : 0 < c₁ * ∫ ω, X 0 ω ^ 2 ∂μ := mul_pos hc₁ hX.expect_sq_pos
    have hm_nn : 0 ≤ (m : ℝ) * overlineEll q (overlineH X μ c₁ ε₁) m *
        (c₁_pel * sigma Y μ 1 ^ 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (hell_pos m hm).le)
        (mul_nonneg hc₁_pel_pos.le (sq_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right hp_le_real
      (mul_nonneg hc₁_pel_pos.le (sq_nonneg (sigma Y μ 1)))
    have h2 := mul_le_mul h1 (div_le_div_of_nonneg_right hh_le hden_pos.le)
      (div_nonneg (overlineH_pos hX hc₁ p).le hden_pos.le) hm_nn
    have hrew : (m : ℝ) * overlineEll q (overlineH X μ c₁ ε₁) m *
        (c₁_pel * sigma Y μ 1 ^ 2) *
        ((C_K * overlineH X μ c₁ ε₁ m) / (c₁ * ∫ ω, X 0 ω ^ 2 ∂μ)) =
        (C_gap * Real.sqrt (m : ℝ) * Real.sqrt (q m) * sigma Y μ 1) ^ 2 := by
      rw [hC_gap_eq, overlineEll_def]
      rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hCK_pos.le,
        Real.sq_sqrt (div_nonneg hc₁_pel_pos.le hc₁.le), Real.sq_sqrt hX.expect_sq_pos.le,
        Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (hq_pos m hm).le]
      field_simp [hc₁.ne', hX.expect_sq_pos.ne', (overlineH_pos hX hc₁ m).ne']
    have hsq_le : sigma Y μ p ^ 2 ≤
        (C_gap * Real.sqrt (m : ℝ) * Real.sqrt (q m) * sigma Y μ 1) ^ 2 := by
      calc
        sigma Y μ p ^ 2
            ≤ (p : ℝ) * (c₁_pel * sigma Y μ 1 ^ 2) *
                (overlineH X μ c₁ ε₁ p / (c₁ * ∫ ω, X 0 ω ^ 2 ∂μ)) := by
                  simpa only [mul_assoc] using hover_p
        _ ≤ (m : ℝ) * overlineEll q (overlineH X μ c₁ ε₁) m *
                (c₁_pel * sigma Y μ 1 ^ 2) *
                ((C_K * overlineH X μ c₁ ε₁ m) / (c₁ * ∫ ω, X 0 ω ^ 2 ∂μ)) := h2
        _ = (C_gap * Real.sqrt (m : ℝ) * Real.sqrt (q m) * sigma Y μ 1) ^ 2 := hrew
    have hC_gap_nn : 0 ≤ C_gap := by rw [hC_gap_eq]; positivity
    have hrt := (Real.sqrt_le_sqrt hsq_le).trans_eq
      (Real.sqrt_sq (by have := (hq_pos m hm).le; have := sigma_nonneg Y μ 1; positivity))
    rwa [Real.sqrt_sq (sigma_nonneg Y μ p)] at hrt

private lemma uniform_gap_bound_of_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    {q : ℕ → ℝ} (hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n)
    (hq_anti : AntitoneOn q {n : ℕ | 1 ≤ n}) :
    ∃ C_gap : ℝ, 0 < C_gap ∧ ∀ (Y : ℤ → Ω → ℝ),
      (∀ t : ℤ, Measurable (Y t)) →
      IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω) →
      (∫ ω, Y 0 ω ∂μ = 0) →
      MemLp (Y 0) 2 μ →
      (∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k) →
      ∀ i : ℕ, sigma Y μ (twoDagger (overlineEll q (overlineH X μ c₁ ε₁)) i) ≤
        C_gap * Real.sqrt ((2 ^ i : ℕ) : ℝ) * Real.sqrt (q (2 ^ i)) * sigma Y μ 1 := by
  obtain ⟨c₁_pel, hc₁_pel_pos, hY_pel⟩ :=
    uniform_peligrad_upper_of_rho_le (X := X) (μ := μ) hε₁0 hε₁1
  let K_ell : ℕ := max ⌈overlineEll q (overlineH X μ c₁ ε₁) 1⌉₊ 1
  have hK_pos : 1 ≤ K_ell := le_max_right _ _
  have hell1_le : overlineEll q (overlineH X μ c₁ ε₁) 1 ≤ (K_ell : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_max_left ⌈overlineEll q (overlineH X μ c₁ ε₁) 1⌉₊ 1)
  let C_K : ℝ := Real.exp (((⌈(1 - ε₁) * log2 (K_ell : ℝ)⌉₊ + 2 : ℕ) : ℝ) / (1 - ε₁))
  let C_gap : ℝ := Real.sqrt C_K * Real.sqrt (c₁_pel / c₁) / Real.sqrt (∫ ω, X 0 ω ^ 2 ∂μ)
  have hCK_pos : 0 < C_K := Real.exp_pos _
  have hC_gap_pos : 0 < C_gap := by
    have := hX.expect_sq_pos
    positivity
  refine ⟨C_gap, hC_gap_pos, fun Y hY_meas hY_stat hY_mean hY_mem2 hY_rho i ↦ ?_⟩
  rw [twoDagger_def]
  have hpow : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; rfl
  rw [← hpow]
  exact sigma_intPart_ell_le_of_rho_le hX hc₁ hε₁1 hq_pos hq_anti hY_meas hY_stat hY_mean
    hY_mem2 hc₁_pel_pos (hY_pel Y hY_meas hY_stat hY_mean hY_mem2 hY_rho) hK_pos hell1_le
    hCK_pos rfl rfl (2 ^ i) (Nat.one_le_pow i 2 (by norm_num))

private lemma sum_Ico_sqrt_q_le_tsum {q : ℕ → ℝ}
    (hq_sqrt_sum : Summable (fun i : ℕ ↦ Real.sqrt (q (2 ^ (i + 1))))) (r : ℕ) :
    ∑ i ∈ Finset.Ico 1 r, Real.sqrt (q (2 ^ i)) ≤ ∑' j : ℕ, Real.sqrt (q (2 ^ (j + 1))) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
  · have hmap : ∑ i ∈ Finset.Ico 1 r, Real.sqrt (q (2 ^ i)) =
        ∑ j ∈ Finset.range (r - 1), Real.sqrt (q (2 ^ (j + 1))) :=
      Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; congr 3; omega)
    rw [hmap]
    exact hq_sqrt_sum.sum_le_tsum (Finset.range (r - 1)) fun _ _ ↦ Real.sqrt_nonneg _

private lemma sigma_sq_le_of_dyadic_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mean : ∫ ω, Y 0 ω ∂μ = 0)
    (hY_mem2 : MemLp (Y 0) 2 μ)
    (ellOver : ℕ → ℝ) {C_u C_geom C_up : ℝ} (hC_u_pos : 0 < C_u)
    (hC_geom_eq : C_geom = Real.sqrt 2 / (Real.sqrt 2 - 1))
    (hCup_eq : C_up = (C_u * C_geom) ^ 2)
    (hdyad_sigma : ∀ j : ℕ,
      sigma Y μ (2 ^ j) ≤ C_u * (2 : ℝ) ^ ((j : ℝ) / 2) *
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i)) *
        sigma Y μ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    sigma Y μ n ^ 2 ≤
      C_up * (n : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂μ) *
        Real.exp (∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
          rhoCoeff X μ (twoDagger ellOver i)) := by
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hC_geom_pos : 0 < C_geom := by
    rw [hC_geom_eq]; exact div_pos (by linarith) (by linarith)
  set r : ℕ := intPart (log2 (n : ℝ))
  have hbin :=
    sigma_le_sum_dyadic_of_stat hY_meas hY_stat hY_mem2 r n (lt_two_pow_intPart_log2_succ hn)
  have hsum_s2 : ∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ ((j : ℝ) / 2) ≤
      C_geom * (2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hrew : ∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) / 2) = (Real.sqrt 2) ^ j := fun j ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    simp_rw [hrew]; rw [geom_sum_eq hs2_gt1.ne']
    have hden_pos : 0 < Real.sqrt 2 - 1 := by linarith
    rw [pow_succ', div_le_iff₀ hden_pos, hC_geom_eq,
      div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne']
    linarith
  have h2r_le_n : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ Real.sqrt (n : ℝ) := by
    have h2r_nat : ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_pow_intPart_log2_le hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h2r_nat
    have heq : (2 : ℝ) ^ ((r : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ (r : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [heq]; exact Real.sqrt_le_sqrt h2r_nat
  have hpoint : ∀ j ∈ Finset.range (r + 1),
      sigma Y μ (2 ^ j) ≤
        (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
            rhoCoeff X μ (twoDagger ellOver i)) * sigma Y μ 1) *
          (2 : ℝ) ^ ((j : ℝ) / 2) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_sum : ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i) ≤
        ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjr)
        (fun _ _ _ ↦ rhoCoeff_nonneg X μ _)
    have hexp_le :
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i)) ≤
          Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h1 := (hdyad_sigma j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le
        (mul_nonneg hC_u_pos.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)))
      (sigma_nonneg Y μ 1))
    exact h1.trans_eq (by ring)
  have hnn_pref : 0 ≤ C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
      rhoCoeff X μ (twoDagger ellOver i)) * sigma Y μ 1 := by
    have := sigma_nonneg Y μ 1; positivity
  have hsig_n : sigma Y μ n ≤
      C_u * C_geom * Real.sqrt (n : ℝ) *
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) *
        sigma Y μ 1 := by
    have h1 := hbin.trans (Finset.sum_le_sum hpoint)
    rw [← Finset.mul_sum] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (hsum_s2.trans (mul_le_mul_of_nonneg_left h2r_le_n hC_geom_pos.le)) hnn_pref)
    exact h2.trans_eq (by ring)
  have hY_sq_eq := expect_sq_eq_sq_sigma_one_of_stat hY_meas hY_stat hY_mean hY_mem2
  have hsq := pow_le_pow_left₀ (sigma_nonneg Y μ n) hsig_n 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    ← hY_sq_eq, sq (Real.exp _), ← Real.exp_add, hCup_eq]
  have hexp_eq : (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i) +
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i) =
      ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (twoDagger ellOver i) := by
    dsimp only [r]; ring
  rw [hexp_eq]
  ring

/-- Uniform version of Lemma 3.1 valid simultaneously for all
stationary centered $L^2$ processes $Y$ with $\rho_Y(k) \le \rho_X(k)$. -/
theorem uniform_upper_bound_of_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    {q : ℕ → ℝ} (hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n)
    (hq_anti : AntitoneOn q {n : ℕ | 1 ≤ n})
    (hq_sqrt_sum : Summable (fun i : ℕ ↦ Real.sqrt (q (2 ^ (i + 1))))) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ (Y : ℤ → Ω → ℝ),
      (∀ t : ℤ, Measurable (Y t)) →
      IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω) →
      (∫ ω, Y 0 ω ∂μ = 0) →
      MemLp (Y 0) 2 μ →
      (∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k) →
      ∀ n : ℕ, 1 ≤ n →
        sigma Y μ n ^ 2 ≤
          C_up * (n : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂μ) *
            Real.exp (∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
              rhoCoeff X μ (twoDagger (overlineEll q (overlineH X μ c₁ ε₁)) i)) := by
  obtain ⟨C_gap, hC_gap_pos, hgap_all⟩ :=
    uniform_gap_bound_of_rho_le hX hc₁ hε₁0 hε₁1 hq_pos hq_anti
  let C_sq_q : ℝ := ∑' j : ℕ, Real.sqrt (q (2 ^ (j + 1)))
  let C_u : ℝ := Real.sqrt 2 + Real.sqrt 2 * C_gap * C_sq_q
  let C_geom : ℝ := Real.sqrt 2 / (Real.sqrt 2 - 1)
  have hCsq_nn : 0 ≤ C_sq_q := tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hC_u_pos : 0 < C_u := by positivity
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hC_geom_pos : 0 < C_geom := div_pos (by linarith) (by linarith)
  refine ⟨(C_u * C_geom) ^ 2, by positivity,
    fun Y hY_meas hY_stat hY_mean hY_mem2 hY_rho n hn ↦ ?_⟩
  have hdyad : ∀ j : ℕ,
      sigma Y μ (2 ^ j) ≤ C_u * (2 : ℝ) ^ ((j : ℝ) / 2) *
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j,
          rhoCoeff X μ (twoDagger (overlineEll q (overlineH X μ c₁ ε₁)) i)) *
        sigma Y μ 1 :=
    dyadic_upper_sigma_bound_of_rho_le hY_meas hY_stat hY_mem2 hY_rho hC_gap_pos hCsq_nn rfl
      (hgap_all Y hY_meas hY_stat hY_mean hY_mem2 hY_rho) (sum_Ico_sqrt_q_le_tsum hq_sqrt_sum)
  exact sigma_sq_le_of_dyadic_upper_bound hY_meas hY_stat hY_mean hY_mem2
    (overlineEll q (overlineH X μ c₁ ε₁)) hC_u_pos rfl rfl hdyad hn

end UniformUpperBound

end Papers.arxiv_2609_04638
