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

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HypergeometricConnections
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2611_12688.HypergeometricCauchyHeineHalfPlane
import Papers.arxiv_2611_12688.HypergeometricExamples
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.ThetaIdentities
import Papers.arxiv_2611_12688.UniversalPeriodic

/-!
# Entire Second-Solution Factor and Cauchy–Heine Kernel Decay for ${}_2\phi_0$

This module defines `w2FactorHCH`, establishes its identification with `uSol` near $0$ and with
${}_1\phi_1(q/a; -b q t; q; -a q t)$, proves algebraic decay along $(0, \infty)$, and establishes
holomorphicity of the Cauchy–Heine integral on $\mathbb{C} \setminus (-\infty, 0]$.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (phi11)
open scoped BigOperators Real Topology

section CauchyHeineKernel

private lemma q_norm_lt_one_hch {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_hch {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

/-- Globally entire second-solution factor appearing in the ${}_2\phi_0$ Cauchy–Heine kernel,
rearranged as a convergent series of $(b q^2 z q^n; q)_\infty$ terms so that all apparent poles
cancel (`main.tex` L971–974). -/
noncomputable def w2FactorHCH (a b q z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * qPochhammer (q / a) q n /
      qPochhammer q q n * (a * q ^ 2 * z) ^ n *
    qPochhammerInf (b * q ^ 2 * z * q ^ n) q

/-- Defining series for `w2FactorHCH`. -/
theorem w2FactorHCH_def (a b q z : ℂ) :
    w2FactorHCH a b q z =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * qPochhammer (q / a) q n /
          qPochhammer q q n * (a * q ^ 2 * z) ^ n *
        qPochhammerInf (b * q ^ 2 * z * q ^ n) q := by
  unfold w2FactorHCH; rfl

/-- Auxiliary lemma `differentiable_w2FactorHCH` for the Cauchy–Heine proof. -/
lemma differentiable_w2FactorHCH {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    Differentiable ℂ (w2FactorHCH a b (q : ℂ)) := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let term : ℕ → ℂ → ℂ := fun n z ↦
    (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
      qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) ^ 2 * z) ^ n *
      qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball 0 R) := fun n ↦
    (((differentiableOn_const _).mul
      (((differentiableOn_const _).mul differentiableOn_id).pow n)).mul
      ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (((differentiable_const _).mul differentiable_id).mul_const _)).differentiableOn)
  let C : ℝ := Real.exp (‖(q : ℂ) / a‖ / (1 - q)) *
    ((1 + ‖b‖ * q ^ 2 * R) * Real.exp (‖b‖ * q ^ 2 * R / (1 - q)))
  let u : ℕ → ℝ := fun n ↦
    C * ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * (R : ℂ)) ^ n /
      qPochhammer (q : ℂ) (q : ℂ) n‖
  have hu_sum : Summable u :=
    (QCalculus.summable_norm_euler_qPochhammerInf hqnorm (a * (q : ℂ) ^ 2 * (R : ℂ))).mul_left C
  have hM : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖term n z‖ ≤ u n := fun n z hz ↦ by
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hq_norm : ‖(q : ℂ)‖ = q := by simp [Real.norm_of_nonneg hq0.le]
    have h1 := QCalculus.norm_qPochhammer_le_exp ((q : ℂ) / a) hqnorm n
    rw [hq_norm] at h1
    have hbn : ‖b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n‖ ≤ ‖b‖ * q ^ 2 * R := by
      simp only [norm_mul, norm_pow, hq_norm]
      calc ‖b‖ * q ^ 2 * ‖z‖ * q ^ n ≤ ‖b‖ * q ^ 2 * R * 1 := by
            gcongr; exact pow_le_one₀ hq0.le hq1.le
        _ = ‖b‖ * q ^ 2 * R := by ring
    have h2 : ‖qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)‖ ≤
        (1 + ‖b‖ * q ^ 2 * R) * Real.exp (‖b‖ * q ^ 2 * R / (1 - q)) := by
      refine (TauCeti.norm_qPochhammerInf_le hqnorm _).trans ?_
      rw [hq_norm]
      have hsub : ‖1 - b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n‖ ≤ 1 + ‖b‖ * q ^ 2 * R :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      exact mul_le_mul hsub (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans hbn)
        (sub_pos.mpr hq1).le)) (Real.exp_nonneg _) (by positivity)
    have hrew : ‖term n z‖ =
        (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ *
          ‖qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)‖) *
          ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * z) ^ n /
            qPochhammer (q : ℂ) (q : ℂ) n‖ := by
      dsimp only [term]; simp only [norm_div, norm_mul]; ring
    have htail : ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * z) ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ ≤
        ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * (R : ℂ)) ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      gcongr
    rw [hrew]
    refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le) htail
      (norm_nonneg _) (by positivity)
  have hdiff := (differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball
    hM).congr fun z _ ↦ rfl
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

private lemma w2FactorHCH_eq_phi11 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b z : ℂ}
    (hbq : ∀ k : ℕ, b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ k ≠ 1) :
    w2FactorHCH a b (q : ℂ) z =
      qPochhammerInf (b * (q : ℂ) ^ 2 * z) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) ^ 2 * z) (q : ℂ) (a * (q : ℂ) ^ 2 * z) := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  rw [QCalculus.phi11_def, QCalculus.basicHypergeom_def, ← tsum_mul_left, w2FactorHCH]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Nat.cast_one, show ((1 : ℤ) + 1 - 1) = 1 by omega, zpow_one]
  have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (b * (q : ℂ) ^ 2 * z) n
  have hne : qPochhammer (b * (q : ℂ) ^ 2 * z) (q : ℂ) n ≠ 0 := by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hbq k).symm
  rw [hsplit]
  have hmul :
      (qPochhammer (b * (q : ℂ) ^ 2 * z) (q : ℂ) n *
          qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)) *
        (qPochhammer ((q : ℂ) / a) (q : ℂ) n /
          (qPochhammer (q : ℂ) (q : ℂ) n * qPochhammer (b * (q : ℂ) ^ 2 * z) (q : ℂ) n) *
          ((-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2)) * (a * (q : ℂ) ^ 2 * z) ^ n) =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
        qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) ^ 2 * z) ^ n *
        qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ) := by
    field_simp [hne]
  exact hmul.symm

/-- Auxiliary lemma `uSol_twoPhi0_eq_w2FactorHCH_of_small` for the Cauchy–Heine proof. -/
lemma uSol_twoPhi0_eq_w2FactorHCH_of_small {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha : a ≠ 0) {b z : ℂ} (hz : ‖b‖ * q ^ 2 * ‖z‖ < 1) :
    uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z = w2FactorHCH a b (q : ℂ) z := by
  have hbq : ∀ k : ℕ, b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    have hnorm := congrArg norm hk
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hq0.le, norm_one] at hnorm
    have hk_le : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hlt : ‖b‖ * q ^ 2 * ‖z‖ * q ^ k < 1 :=
      (mul_le_of_le_one_right (by positivity) hk_le).trans_lt hz
    linarith
  rw [uSol_twoPhi0_eq_twoPhi0W2Alt_factor hq0 hq1 ha b z hbq, w2FactorHCH_eq_phi11 hq0 hq1 hbq]

private lemma kappaE_mul_qpow_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {s : ℂ} (hs : s ≠ 0) :
    kappaE q (s * (q : ℂ) ^ (-(m : ℤ))) =
      (q : ℂ) ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2) * s ^ (-(m : ℤ)) * kappaE q s := by
  have hq_ne := q_ne_zero_hch hq0
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (q : ℂ) * (s * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) = s * (q : ℂ) ^ (-(m : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hq_ne, zpow_neg_one]; field_simp [hq_ne]
    have hstep := kappaE_mul_left hq0 hq1 (t := s * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)))
      (mul_ne_zero hs (zpow_ne_zero _ hq_ne))
    rw [hmul, ih] at hstep
    have hne : s * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) ≠ 0 :=
      mul_ne_zero hs (zpow_ne_zero _ hq_ne)
    have hke : kappaE q (s * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) =
        (s * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)))⁻¹ *
          ((q : ℂ) ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2) * s ^ (-(m : ℤ)) * kappaE q s) :=
      eq_inv_mul_iff_mul_eq₀ hne |>.mpr hstep.symm
    rw [hke, mul_inv, ← zpow_neg, neg_neg]
    have hsexp : s⁻¹ * s ^ (-(m : ℤ)) = s ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hs]; congr 1; omega
    have hqexp : (q : ℂ) ^ ((m + 1 : ℕ) : ℤ) * (q : ℂ) ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2) =
        (q : ℂ) ^ ((((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1)) / 2) := by
      rw [← zpow_add₀ hq_ne]; congr 1
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self (m : ℤ)
      rw [show (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1)) = 2 * (k + (m : ℤ) + 1) by
          push_cast; linarith,
        Int.mul_ediv_cancel_left _ two_ne_zero,
        show (m : ℤ) * ((m : ℤ) + 1) = 2 * k by linarith,
        Int.mul_ediv_cancel_left _ two_ne_zero]
      push_cast; ring
    calc (s⁻¹ * (q : ℂ) ^ ((m + 1 : ℕ) : ℤ)) *
          ((q : ℂ) ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2) * s ^ (-(m : ℤ)) * kappaE q s)
        = ((q : ℂ) ^ ((m + 1 : ℕ) : ℤ) * (q : ℂ) ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2)) *
            (s⁻¹ * s ^ (-(m : ℤ))) * kappaE q s := by ring
      _ = _ := by rw [hqexp, hsexp]

private lemma norm_qPochhammer_div_mul_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    ∃ C_a > (0 : ℝ), ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n * a ^ n‖ ≤ C_a * r₁ ^ n := by
  let r₁ : ℝ := (1 + ‖a‖) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (1 - ‖a‖) / 2) hq1
  let C_a : ℝ := (2 / r₁) ^ J
  refine ⟨C_a, by positivity, r₁, ⟨hr₁_pos, hr₁_lt⟩, fun n ↦ ?_⟩
  have hprod : qPochhammer ((q : ℂ) / a) (q : ℂ) n * a ^ n =
      ∏ j ∈ Finset.range n, (a - (q : ℂ) ^ (j + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [TauCeti.qPochhammer_succ, Finset.prod_range_succ, pow_succ]
      calc (qPochhammer ((q : ℂ) / a) (q : ℂ) n * (1 - (q : ℂ) / a * (q : ℂ) ^ n)) *
            (a ^ n * a)
          = (qPochhammer ((q : ℂ) / a) (q : ℂ) n * a ^ n) *
              (a * (1 - (q : ℂ) / a * (q : ℂ) ^ n)) := by ring
        _ = (∏ j ∈ Finset.range n, (a - (q : ℂ) ^ (j + 1))) * (a - (q : ℂ) ^ (n + 1)) := by
            rw [ih, pow_succ]; field_simp [ha0]
  rw [hprod, norm_prod]
  have hfac : ∀ j ∈ Finset.range n, ‖a - (q : ℂ) ^ (j + 1)‖ ≤
      (if j < J then (2 / r₁) else 1) * r₁ := fun j _ ↦ by
    by_cases hj : j < J
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), div_mul_cancel₀ _ hr₁_pos.ne']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      linarith [pow_le_one₀ hq0.le hq1.le (n := j + 1)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), one_mul]
      push Not at hj
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hqj : q ^ (j + 1) ≤ q ^ J := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ_of_le hj)
      dsimp [r₁]; linarith
  calc ∏ j ∈ Finset.range n, ‖a - (q : ℂ) ^ (j + 1)‖
      ≤ ∏ j ∈ Finset.range n, ((if j < J then (2 / r₁) else 1) * r₁) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
    _ = (∏ j ∈ Finset.range n, (if j < J then (2 / r₁) else 1)) * r₁ ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ C_a * r₁ ^ n := by
        have h2r : 1 ≤ 2 / r₁ := by rw [one_le_div hr₁_pos]; linarith
        have hle : ∏ j ∈ Finset.range n, (if j < J then (2 / r₁) else 1) ≤ C_a := by
          have hpeq : (∏ j ∈ Finset.range n, (if j < J then (2 / r₁) else 1)) =
              (2 / r₁) ^ ((Finset.range n).filter (· < J)).card := by
            rw [← Finset.prod_filter (p := (· < J)), Finset.prod_const]
          rw [hpeq]
          exact pow_le_pow_right₀ h2r
            ((Finset.card_le_card fun k hk ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans (Finset.card_range J).le)
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg hr₁_pos.le n)

/-- Auxiliary lemma `norm_w2FactorHCH_mul_kappaE_le_rpow` for the Cauchy–Heine proof. -/
lemma norm_w2FactorHCH_mul_kappaE_le_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ))‖ ≤
        C * (1 + t) ^ (-ε) := by
  have hqnorm := q_norm_lt_one_hch hq0 hq1
  have hq_ne := q_ne_zero_hch hq0
  obtain ⟨C_a, hCa_pos, r₁, ⟨hr₁_pos, hr₁_lt⟩, hCa⟩ :=
    norm_qPochhammer_div_mul_pow_le hq0 hq1 ha0 ha
  let r₂ : ℝ := (1 + ‖b‖) / 2
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₂_lt : r₂ < 1 := by dsimp [r₂]; linarith
  obtain ⟨J_b, hJb⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (1 - ‖b‖) / 2) hq1
  let ρ : ℝ := max r₁ r₂
  have hρ_pos : 0 < ρ := lt_max_iff.mpr (Or.inl hr₁_pos)
  have hρ_lt : ρ < 1 := max_lt hr₁_lt hr₂_lt
  let ρ' : ℝ := (1 + ρ) / 2
  have hρ'_pos : 0 < ρ' := by positivity
  have hρ'_lt : ρ' < 1 := by dsimp [ρ']; linarith
  have hρ_lt_ρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let ε : ℝ := -Real.log ρ' / -Real.log q
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg hρ'_pos hρ'_lt)) (neg_pos.mpr hlogq)
  let C_b : ℝ := (1 + ‖b‖ * q⁻¹) * Real.exp (‖b‖ * q⁻¹ * q / (1 - q))
  have hCb_bd : ∀ z : ℂ, ‖z‖ ≤ ‖b‖ * q⁻¹ → ‖qPochhammerInf z (q : ℂ)‖ ≤ C_b := fun z hz ↦ by
    refine (TauCeti.norm_qPochhammerInf_le hqnorm z).trans ?_
    rw [show ‖(q : ℂ)‖ = q by simp [Real.norm_of_nonneg hq0.le], mul_comm q ‖z‖]
    have h1 : ‖1 - z‖ ≤ 1 + ‖b‖ * q⁻¹ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : Real.exp (‖z‖ * q / (1 - q)) ≤ Real.exp (‖b‖ * q⁻¹ * q / (1 - q)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz hq0.le) (sub_pos.mpr hq1).le)
    exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
  have hshift_b : ∀ (s : ℝ) (k : ℕ), 1 ≤ s → s ≤ q⁻¹ →
      ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ)‖ ≤
        ((2 / r₂) ^ J_b * C_b) * s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) * r₂ ^ k := by
    intro s k hs1 hsq
    have hs_pos : 0 < s := by linarith
    have hm_shift : ∀ w : ℂ, qPochhammerInf (w * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ) =
        (∏ j ∈ Finset.range k, (1 - w * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) *
          qPochhammerInf w (q : ℂ) := fun w ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := TauCeti.qPochhammerInf_eq_mul_shift hqnorm
          (w * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ)))
        have hexp : w * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * (q : ℂ) = w * (q : ℂ) ^ (-(k : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hq_ne, zpow_neg_one]
          field_simp [hq_ne]
        rw [hexp] at hstep; rw [hstep, ih, Finset.prod_range_succ]; ring
    rw [hm_shift (-b * (s : ℂ)), norm_mul, norm_prod]
    have hfac : ∀ j ∈ Finset.range k,
        ‖1 - -b * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖ ≤
          s * q ^ (-((j + 1 : ℕ) : ℤ)) * ((if j < J_b then (2 / r₂) else 1) * r₂) := fun j _ ↦ by
      have hrew : 1 - -b * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) =
          (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) *
            (b + (s : ℂ)⁻¹ * (q : ℂ) ^ (j + 1)) := by
        rw [zpow_neg, zpow_natCast]; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne', hq_ne]; ring
      rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs_inv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      by_cases hj : j < J_b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), div_mul_cancel₀ _ hr₂_pos.ne']
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have hsq' : s⁻¹ * q ^ (j + 1) ≤ 1 :=
          (mul_le_mul hs_inv (pow_le_one₀ hq0.le hq1.le) (by positivity) zero_le_one).trans_eq
            (one_mul 1)
        linarith [hb]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), one_mul]
        push Not at hj
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have hqj : q ^ (j + 1) ≤ q ^ J_b :=
          pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ_of_le hj)
        have h1 : s⁻¹ * q ^ (j + 1) ≤ 1 * q ^ J_b :=
          mul_le_mul hs_inv hqj (by positivity) zero_le_one
        dsimp [r₂]; linarith
    have hq_prod : ∀ m : ℕ, (∏ j ∈ Finset.range m, q ^ (-((j + 1 : ℕ) : ℤ))) =
        q ^ (-(((m : ℤ) * ((m : ℤ) + 1)) / 2)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq0.ne']; congr 1
        obtain ⟨p, hp⟩ := Int.even_mul_succ_self (m : ℤ)
        rw [show (m : ℤ) * ((m : ℤ) + 1) = 2 * p by linarith,
          Int.mul_ediv_cancel_left _ two_ne_zero,
          show (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1)) = 2 * (p + (m : ℤ) + 1) by
            push_cast; linarith,
          Int.mul_ediv_cancel_left _ two_ne_zero]
        push_cast; ring
    have hprod_le : ∏ j ∈ Finset.range k,
          ‖1 - -b * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖ ≤
        (2 / r₂) ^ J_b * s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) * r₂ ^ k := by
      have h1 : ∏ j ∈ Finset.range k, ‖1 - -b * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖ ≤
          ∏ j ∈ Finset.range k,
            (s * q ^ (-((j + 1 : ℕ) : ℤ)) * ((if j < J_b then (2 / r₂) else 1) * r₂)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      refine h1.trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_range, hq_prod k]
      have h2r : 1 ≤ 2 / r₂ := by rw [one_le_div hr₂_pos]; linarith
      have hleft : (∏ j ∈ Finset.range k, (if j < J_b then (2 / r₂) else 1)) ≤ (2 / r₂) ^ J_b := by
        have hpeq : (∏ j ∈ Finset.range k, (if j < J_b then (2 / r₂) else 1)) =
            (2 / r₂) ^ ((Finset.range k).filter (· < J_b)).card := by
          rw [← Finset.prod_filter (p := (· < J_b)), Finset.prod_const]
        rw [hpeq]
        exact pow_le_pow_right₀ h2r
          ((Finset.card_le_card fun x hx ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hx).2).trans (Finset.card_range J_b).le)
      have : (s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2))) *
            ((∏ j ∈ Finset.range k, if j < J_b then 2 / r₂ else 1) * r₂ ^ k) ≤
          (s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2))) * ((2 / r₂) ^ J_b * r₂ ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hleft (by positivity)) (by positivity)
      exact this.trans_eq (by ring)
    have hcb : ‖qPochhammerInf (-b * (s : ℂ)) (q : ℂ)‖ ≤ C_b := by
      refine hCb_bd _ ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_left hsq (norm_nonneg b)
    calc (∏ j ∈ Finset.range k, ‖1 - -b * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖) *
          ‖qPochhammerInf (-b * (s : ℂ)) (q : ℂ)‖
        ≤ ((2 / r₂) ^ J_b * s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) * r₂ ^ k) * C_b :=
          mul_le_mul hprod_le hcb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨C_κ, hCκ_nn, hCκ⟩ := kappaE_superpoly_bound hq0 hq1 (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi) 0
  have hκ_Icc : ∀ s : ℝ, 0 < s → s ≤ q⁻¹ → ‖kappaE q (s : ℂ)‖ ≤ C_κ := fun s hs _ ↦ by
    have hmem : (s : ℂ) ∈ Complex.openSector 1 :=
      Complex.mem_openSector_iff.mpr ⟨Complex.ofReal_ne_zero.mpr hs.ne',
        by rw [Complex.arg_ofReal_of_nonneg hs.le, abs_zero]; norm_num⟩
    have h1 := hCκ (s : ℂ) hmem
    rw [zpow_zero, one_mul] at h1
    exact h1.trans (div_le_self hCκ_nn (by nlinarith [norm_nonneg (s : ℂ)]))
  let C_qinf : ℝ := (qPochhammerInf q q)⁻¹
  have hqinf_pos : 0 < C_qinf := inv_pos.mpr (qPochhammerInf_self_pos hq0.le hq1)
  have hq_inv_le : ∀ n : ℕ, (qPochhammer q q n)⁻¹ ≤ C_qinf := fun n ↦
    inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n)
  let C_head : ℝ := C_a * C_b * C_qinf * (1 - r₁)⁻¹ * C_κ + 1
  have hhead_bd : ∀ t : ℝ, 0 < t → q * t < 1 →
      ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ))‖ ≤ C_head := by
    intro t ht hqt
    have hterm_bd : ∀ n : ℕ,
        ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
            qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ))) ^ n *
          qPochhammerInf (b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ n) (q : ℂ)‖ ≤
        (C_a * C_b * C_qinf) * r₁ ^ n := fun n ↦ by
      have ha_rew : a * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) = a * (-((q * t : ℝ) : ℂ)) := by
        push_cast; field_simp [hq_ne]
      have hb_rew : b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ n =
          -b * ((q * t : ℝ) : ℂ) * (q : ℂ) ^ n := by
        push_cast; field_simp [hq_ne]
      rw [ha_rew, hb_rew, mul_pow, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le, norm_qPochhammer_self_hch hq0.le hq1 n]
      have h1 : ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n * a ^ n‖ ≤ C_a * r₁ ^ n := hCa n
      have h2 : ‖(-((q * t : ℝ) : ℂ)) ^ n‖ ≤ 1 := by
        rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_pos hq0 ht).le]
        exact pow_le_one₀ (mul_pos hq0 ht).le hqt.le
      have h3 : ‖qPochhammerInf (-b * ((q * t : ℝ) : ℂ) * (q : ℂ) ^ n) (q : ℂ)‖ ≤ C_b := by
        refine hCb_bd _ ?_
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (mul_pos hq0 ht).le, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have : ‖b‖ * (q * t) * q ^ n ≤ ‖b‖ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqt.le (norm_nonneg b))
            (pow_le_one₀ hq0.le hq1.le) (by positivity) (by positivity)
        have : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
        nlinarith [norm_nonneg b]
      have h4 : q ^ (n.choose 2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h1' : ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ * ‖a ^ n‖ ≤ C_a * r₁ ^ n := by
        rw [← norm_mul]; exact h1
      have hprod1 : q ^ (n.choose 2) * ‖(-((q * t : ℝ) : ℂ)) ^ n‖ ≤ 1 :=
        (mul_le_mul h4 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hqinv_nn : 0 ≤ (qPochhammer q q n)⁻¹ :=
        inv_nonneg.mpr (qPochhammer_self_pos hq0.le hq1 n).le
      calc q ^ (n.choose 2) * ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ / qPochhammer q q n *
              (‖a ^ n‖ * ‖(-((q * t : ℝ) : ℂ)) ^ n‖) *
              ‖qPochhammerInf (-b * ((q * t : ℝ) : ℂ) * (q : ℂ) ^ n) (q : ℂ)‖
          = (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ * ‖a ^ n‖) * (q ^ (n.choose 2) *
              ‖(-((q * t : ℝ) : ℂ)) ^ n‖) * (qPochhammer q q n)⁻¹ *
              ‖qPochhammerInf (-b * ((q * t : ℝ) : ℂ) * (q : ℂ) ^ n) (q : ℂ)‖ := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (C_a * r₁ ^ n) * 1 * C_qinf * C_b :=
            mul_le_mul (mul_le_mul (mul_le_mul h1' hprod1 (by positivity) (by positivity))
              (hq_inv_le n) hqinv_nn (by positivity)) h3 (norm_nonneg _) (by positivity)
        _ = (C_a * C_b * C_qinf) * r₁ ^ n := by ring
    have hsum_r : Summable (fun n : ℕ ↦ (C_a * C_b * C_qinf) * r₁ ^ n) :=
      (summable_geometric_of_lt_one hr₁_pos.le hr₁_lt).mul_left _
    have hsum_w := hsum_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    have hw_le : ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ))‖ ≤
        (C_a * C_b * C_qinf) * (1 - r₁)⁻¹ := by
      rw [w2FactorHCH]
      calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_w
        _ ≤ ∑' n : ℕ, (C_a * C_b * C_qinf) * r₁ ^ n := hsum_w.tsum_le_tsum hterm_bd hsum_r
        _ = (C_a * C_b * C_qinf) * (1 - r₁)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr₁_pos.le hr₁_lt]
    rw [norm_mul, ← Complex.ofReal_mul]
    calc ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ))‖ * ‖kappaE q ((q * t : ℝ) : ℂ)‖
        ≤ ((C_a * C_b * C_qinf) * (1 - r₁)⁻¹) * C_κ :=
          mul_le_mul hw_le (hκ_Icc (q * t) (mul_pos hq0 ht) (by
            have : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le; linarith))
            (norm_nonneg _) (by positivity)
      _ ≤ C_head := by dsimp [C_head]; linarith
  let δ : ℝ := ρ' / ρ - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hρ_pos).mpr hρ_lt_ρ')
  let C_tail0 : ℝ := C_a * C_b * C_qinf * C_κ * q⁻¹ *
    ((2 / r₂) ^ J_b * δ⁻¹ + (1 - r₁)⁻¹)
  let C_tail : ℝ := C_tail0 * (2 / q ^ 2) ^ ε + 1
  let C_tot : ℝ := max (C_head * (1 + q⁻¹) ^ ε) C_tail
  refine ⟨C_tot, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_tail) (le_max_right _ _), ε,
    hε_pos, fun t ht ↦ ?_⟩
  by_cases hqt : q * t < 1
  · have ht_le : 1 + t ≤ 1 + q⁻¹ := by
      have : t < q⁻¹ := by rw [← one_div]; exact (lt_div_iff₀' hq0).mpr hqt
      linarith
    have hpow : (1 + q⁻¹) ^ (-ε) ≤ (1 + t) ^ (-ε) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) ht_le hε_pos.le)
    calc ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ))‖
        ≤ C_head := hhead_bd t ht hqt
      _ = (C_head * (1 + q⁻¹) ^ ε) * (1 + q⁻¹) ^ (-ε) := by
          rw [Real.rpow_neg (by positivity), mul_assoc, mul_inv_cancel₀
            (Real.rpow_pos_of_pos (by positivity) _).ne', mul_one]
      _ ≤ C_tot * (1 + t) ^ (-ε) :=
          mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)
  · push Not at hqt
    set u : ℝ := q * t
    have hu1 : 1 ≤ u := hqt
    have hm_ex : ∃ m : ℕ, 1 ≤ u * q ^ m ∧ u * q ^ m < q⁻¹ := by
      have h0 : 0 ≤ Real.log u / (-Real.log q) :=
        div_nonneg (Real.log_nonneg hu1) (neg_pos.mpr hlogq).le
      let m : ℕ := Nat.floor (Real.log u / (-Real.log q))
      refine ⟨m, ?_, ?_⟩
      · rw [← Real.exp_log (by linarith : 0 < u), ← Real.rpow_natCast q m,
          Real.rpow_def_of_pos hq0, ← Real.exp_add, Real.one_le_exp_iff]
        have hfl := Nat.floor_le h0
        have hmul : (m : ℝ) * (-Real.log q) ≤ Real.log u :=
          (le_div_iff₀ (neg_pos.mpr hlogq)).mp hfl
        linarith
      · rw [← Real.exp_log (by linarith : 0 < u), ← Real.rpow_natCast q m,
          Real.rpow_def_of_pos hq0, ← Real.exp_add, ← Real.exp_log (inv_pos.mpr hq0),
          Real.exp_lt_exp, Real.log_inv]
        have hlt : Real.log u < ((m : ℝ) + 1) * (-Real.log q) :=
          (div_lt_iff₀ (neg_pos.mpr hlogq)).mp (Nat.lt_floor_add_one (Real.log u / (-Real.log q)))
        linarith
    obtain ⟨m, hs1, hsq⟩ := hm_ex
    set s : ℝ := u * q ^ m
    have hs_pos : 0 < s := by linarith
    have hu_eq : (q : ℂ) * (t : ℂ) = (s : ℂ) * (q : ℂ) ^ (-(m : ℤ)) := by
      dsimp [s, u]; push_cast; rw [zpow_neg, zpow_natCast, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero m hq_ne), mul_one]
    have hκ_eq := kappaE_mul_qpow_neg hq0 hq1 m (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    rw [← hu_eq] at hκ_eq
    let A_term : ℕ → ℝ := fun n ↦
      if n < m then C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ρ ^ m
      else C_a * C_b * C_qinf * C_κ * q⁻¹ * r₁ ^ n
    have hterm_bd : ∀ n : ℕ,
        ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
            qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ))) ^ n *
          qPochhammerInf (b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ n) (q : ℂ) *
          kappaE q ((q : ℂ) * (t : ℂ))‖ ≤ A_term n := fun n ↦ by
      have ha_rew : a * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) =
          a * (-((s : ℂ) * (q : ℂ) ^ (-(m : ℤ)))) := by
        rw [← hu_eq]; field_simp [hq_ne]
      have hb_rew : b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ n =
          -b * (s : ℂ) * (q : ℂ) ^ ((n : ℤ) - (m : ℤ)) := by
        have hqt_c : (q : ℂ) * (t : ℂ) = (s : ℂ) * (q : ℂ) ^ (-(m : ℤ)) := hu_eq
        calc b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ n
            = -b * ((q : ℂ) * (t : ℂ)) * (q : ℂ) ^ (n : ℤ) := by
              rw [zpow_natCast]; field_simp [hq_ne]
          _ = -b * (s : ℂ) * ((q : ℂ) ^ (-(m : ℤ)) * (q : ℂ) ^ (n : ℤ)) := by rw [hqt_c]; ring
          _ = -b * (s : ℂ) * (q : ℂ) ^ ((n : ℤ) - (m : ℤ)) := by
              rw [← zpow_add₀ hq_ne]; congr 2; omega
      rw [ha_rew, hb_rew, hκ_eq, mul_pow]
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow,
        Complex.norm_real, Real.norm_of_nonneg hq0.le, Real.norm_of_nonneg hs_pos.le,
        norm_qPochhammer_self_hch hq0.le hq1 n]
      have h1 : ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ * ‖a‖ ^ n ≤ C_a * r₁ ^ n := by
        rw [← norm_pow a n, ← norm_mul]; exact hCa n
      have hκ_s := hκ_Icc s hs_pos hsq.le
      have hq_exp : q ^ (n.choose 2) * (q ^ (-(m : ℤ))) ^ n *
            q ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2) =
          q ^ ((((n : ℤ) - (m : ℤ)) * ((n : ℤ) - (m : ℤ) - 1)) / 2) := by
        rw [← zpow_natCast q (n.choose 2), ← zpow_natCast (q ^ (-(m : ℤ))) n, ← zpow_mul,
          ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']; congr 1
        have hch : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
          cases n with
          | zero => simp
          | succ n =>
            have hev := (Nat.even_mul_pred_self (n + 1)).two_dvd
            have h1 : 2 * ((n + 1).choose 2) = (n + 1) * n := by
              rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
              exact Nat.mul_div_cancel' hev
            zify at h1; push_cast; linarith
        obtain ⟨p, hp⟩ := Int.even_mul_pred_self (n : ℤ)
        obtain ⟨r, hr⟩ := Int.even_mul_succ_self (m : ℤ)
        have hnm : (((n : ℤ) - (m : ℤ)) * ((n : ℤ) - (m : ℤ) - 1)) =
            2 * (p - (n : ℤ) * (m : ℤ) + r) := by linarith
        rw [hnm, Int.mul_ediv_cancel_left _ two_ne_zero,
          show (m : ℤ) * ((m : ℤ) + 1) = 2 * r by linarith,
          Int.mul_ediv_cancel_left _ two_ne_zero]; linarith
      have hs_exp : s ^ n * s ^ (-(m : ℤ)) = s ^ ((n : ℤ) - (m : ℤ)) := by
        rw [← zpow_natCast s n, ← zpow_add₀ hs_pos.ne', sub_eq_add_neg]
      have hcommon :
          q ^ (n.choose 2) * ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ / qPochhammer q q n *
              (‖a‖ ^ n * (s * q ^ (-(m : ℤ))) ^ n) *
              ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ ((n : ℤ) - (m : ℤ))) (q : ℂ)‖ *
              (q ^ (((m : ℤ) * ((m : ℤ) + 1)) / 2) * s ^ (-(m : ℤ)) * ‖kappaE q (s : ℂ)‖) =
            (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ * ‖a‖ ^ n) * (qPochhammer q q n)⁻¹ *
              ‖kappaE q (s : ℂ)‖ *
              (s ^ ((n : ℤ) - (m : ℤ)) *
                q ^ ((((n : ℤ) - (m : ℤ)) * ((n : ℤ) - (m : ℤ) - 1)) / 2) *
                ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ ((n : ℤ) - (m : ℤ))) (q : ℂ)‖) := by
        rw [div_eq_mul_inv, mul_pow, ← hq_exp, ← hs_exp]; ring
      rw [hcommon]
      by_cases hnm : n < m
      · dsimp [A_term]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnm h)]
        set k : ℕ := m - n
        have hk_pos : 0 < k := Nat.sub_pos_of_lt hnm
        have hk_eq : (n : ℤ) - (m : ℤ) = -(k : ℤ) := by omega
        have hb_k := hshift_b s k hs1 hsq.le
        rw [hk_eq]
        have hq_k : (((-(k : ℤ)) * (-(k : ℤ) - 1)) / 2) = (((k : ℤ) * ((k : ℤ) + 1)) / 2) := by
          congr 1; ring
        rw [hq_k]
        have hsq_cancel : s ^ (-(k : ℤ)) *
              q ^ (((k : ℤ) * ((k : ℤ) + 1)) / 2) *
              (((2 / r₂) ^ J_b * C_b) * s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) *
                r₂ ^ k) =
            C_b * (2 / r₂) ^ J_b * r₂ ^ k := by
          have hqq : q ^ (((k : ℤ) * ((k : ℤ) + 1)) / 2) *
              q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) = 1 := by
            rw [← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero]
          have hss : s ^ (-(k : ℤ)) * s ^ k = 1 := by
            rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hs_pos.ne')]
          calc s ^ (-(k : ℤ)) * q ^ (((k : ℤ) * ((k : ℤ) + 1)) / 2) *
                (((2 / r₂) ^ J_b * C_b) * s ^ k * q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) *
                  r₂ ^ k)
              = (s ^ (-(k : ℤ)) * s ^ k) *
                  (q ^ (((k : ℤ) * ((k : ℤ) + 1)) / 2) *
                    q ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2))) *
                  (C_b * (2 / r₂) ^ J_b * r₂ ^ k) := by ring
            _ = C_b * (2 / r₂) ^ J_b * r₂ ^ k := by rw [hss, hqq, one_mul, one_mul]
        have hmid_le : s ^ (-(k : ℤ)) * q ^ (((k : ℤ) * ((k : ℤ) + 1)) / 2) *
              ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ)‖ ≤
            C_b * (2 / r₂) ^ J_b * r₂ ^ k :=
          (mul_le_mul_of_nonneg_left hb_k (by positivity)).trans_eq hsq_cancel
        have hr_le : r₁ ^ n * r₂ ^ k ≤ ρ ^ m := by
          have h1' : r₁ ^ n ≤ ρ ^ n := pow_le_pow_left₀ hr₁_pos.le (le_max_left _ _) n
          have h2' : r₂ ^ k ≤ ρ ^ k := pow_le_pow_left₀ hr₂_pos.le (le_max_right _ _) k
          calc r₁ ^ n * r₂ ^ k ≤ ρ ^ n * ρ ^ k := mul_le_mul h1' h2' (by positivity) (by positivity)
            _ = ρ ^ (n + k) := (pow_add _ _ _).symm
            _ = ρ ^ m := by rw [Nat.add_sub_cancel' hnm.le]
        have hqinv_nn : 0 ≤ (qPochhammer q q n)⁻¹ :=
          inv_nonneg.mpr (qPochhammer_self_pos hq0.le hq1 n).le
        calc (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ * ‖a‖ ^ n) * (qPochhammer q q n)⁻¹ *
              ‖kappaE q (s : ℂ)‖ *
              (s ^ (-(k : ℤ)) * q ^ (((k : ℤ) * ((k : ℤ) + 1)) / 2) *
                ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ)‖)
            ≤ (C_a * r₁ ^ n) * C_qinf * C_κ * (C_b * (2 / r₂) ^ J_b * r₂ ^ k) :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 (hq_inv_le n) hqinv_nn (by positivity))
                hκ_s (norm_nonneg _) (by positivity)) hmid_le (by positivity) (by positivity)
          _ = C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * (r₁ ^ n * r₂ ^ k) := by ring
          _ ≤ C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ρ ^ m :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
      · dsimp [A_term]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
        push Not at hnm
        set k : ℕ := n - m
        have hk_eq : (n : ℤ) - (m : ℤ) = (k : ℤ) := by omega
        rw [hk_eq]
        have hb_le : ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ (k : ℤ)) (q : ℂ)‖ ≤ C_b := by
          refine hCb_bd _ ?_
          rw [norm_mul, norm_mul, norm_neg, norm_zpow, Complex.norm_real,
            Real.norm_of_nonneg hs_pos.le, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          have hqk : q ^ (k : ℤ) ≤ 1 := by rw [zpow_natCast]; exact pow_le_one₀ hq0.le hq1.le
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq.le (norm_nonneg b)) hqk (by positivity)
            (by positivity)).trans_eq (mul_one _)
        have hsq_le : s ^ (k : ℤ) * q ^ (((k : ℤ) * ((k : ℤ) - 1)) / 2) ≤ q⁻¹ := by
          rw [zpow_natCast]
          have hs_k : s ^ k ≤ (q⁻¹) ^ k := pow_le_pow_left₀ hs_pos.le hsq.le k
          have hq_k : (q⁻¹) ^ k * q ^ (((k : ℤ) * ((k : ℤ) - 1)) / 2) =
              q ^ (((k : ℤ) * ((k : ℤ) - 3)) / 2) := by
            rw [← zpow_natCast (q⁻¹) k, inv_zpow, ← zpow_neg, ← zpow_add₀ hq0.ne']; congr 1
            obtain ⟨p, hp⟩ := Int.even_mul_pred_self (k : ℤ)
            rw [show (k : ℤ) * ((k : ℤ) - 1) = 2 * p by linarith,
              Int.mul_ediv_cancel_left _ two_ne_zero,
              show (k : ℤ) * ((k : ℤ) - 3) = 2 * (p - (k : ℤ)) by linarith,
              Int.mul_ediv_cancel_left _ two_ne_zero]; ring
          have hpow_le : q ^ (((k : ℤ) * ((k : ℤ) - 3)) / 2) ≤ q⁻¹ := by
            rw [← zpow_neg_one]
            have hge : (-2 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 3) := by
              have h12 : (0 : ℤ) ≤ ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
                cases k with
                | zero => norm_num
                | succ k => cases k with
                  | zero => norm_num
                  | succ k =>
                    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
              linarith
            exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
          calc s ^ k * q ^ (((k : ℤ) * ((k : ℤ) - 1)) / 2)
              ≤ (q⁻¹) ^ k * q ^ (((k : ℤ) * ((k : ℤ) - 1)) / 2) :=
                mul_le_mul_of_nonneg_right hs_k (zpow_nonneg hq0.le _)
            _ = q ^ (((k : ℤ) * ((k : ℤ) - 3)) / 2) := hq_k
            _ ≤ q⁻¹ := hpow_le
        have hqinv_nn : 0 ≤ (qPochhammer q q n)⁻¹ :=
          inv_nonneg.mpr (qPochhammer_self_pos hq0.le hq1 n).le
        have hmid_nn : 0 ≤ s ^ (k : ℤ) * q ^ (((k : ℤ) * ((k : ℤ) - 1)) / 2) *
            ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ (k : ℤ)) (q : ℂ)‖ :=
          mul_nonneg (mul_nonneg (zpow_nonneg hs_pos.le _) (zpow_nonneg hq0.le _)) (norm_nonneg _)
        have hleft_nn : 0 ≤ (C_a * r₁ ^ n) * C_qinf * C_κ :=
          mul_nonneg (mul_nonneg (mul_nonneg hCa_pos.le (pow_nonneg hr₁_pos.le n)) hqinf_pos.le)
            hCκ_nn
        calc (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ * ‖a‖ ^ n) * (qPochhammer q q n)⁻¹ *
              ‖kappaE q (s : ℂ)‖ *
              (s ^ (k : ℤ) * q ^ (((k : ℤ) * ((k : ℤ) - 1)) / 2) *
                ‖qPochhammerInf (-b * (s : ℂ) * (q : ℂ) ^ (k : ℤ)) (q : ℂ)‖)
            ≤ (C_a * r₁ ^ n) * C_qinf * C_κ * (q⁻¹ * C_b) :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 (hq_inv_le n) hqinv_nn (by positivity))
                hκ_s (norm_nonneg _) (mul_nonneg (by positivity) hqinf_pos.le))
                (mul_le_mul hsq_le hb_le (norm_nonneg _) (inv_nonneg.mpr hq0.le))
                hmid_nn hleft_nn
          _ = C_a * C_b * C_qinf * C_κ * q⁻¹ * r₁ ^ n := by ring
    have hsum_A : Summable A_term := by
      have hgeom : Summable (fun n : ℕ ↦ C_a * C_b * C_qinf * C_κ * q⁻¹ * r₁ ^ n) :=
        (summable_geometric_of_lt_one hr₁_pos.le hr₁_lt).mul_left _
      exact (summable_nat_add_iff m).mp (hgeom.comp_injective (add_left_injective m) |>.congr
        fun n ↦ by dsimp [A_term]; rw [ite_eq_right_iff.mpr (by omega)])
    have hsum_w := hsum_A.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    have hA_le : (∑' n : ℕ, A_term n) ≤ C_tail0 * ρ' ^ m := by
      rw [← hsum_A.sum_add_tsum_nat_add m]
      have hhead_sum : (∑ n ∈ Finset.range m, A_term n) =
          (m : ℝ) * (C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ρ ^ m) := by
        calc (∑ n ∈ Finset.range m, A_term n)
            = ∑ _n ∈ Finset.range m, C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ρ ^ m :=
              Finset.sum_congr rfl fun n hn ↦ by
                dsimp [A_term]; simp [Finset.mem_range.mp hn]
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      have htail_sum : (∑' n : ℕ, A_term (n + m)) ≤
          C_a * C_b * C_qinf * C_κ * q⁻¹ * (1 - r₁)⁻¹ * ρ' ^ m := by
        have hrew : (fun n : ℕ ↦ A_term (n + m)) =
            fun n : ℕ ↦ C_a * C_b * C_qinf * C_κ * q⁻¹ * r₁ ^ m * r₁ ^ n := funext fun n ↦ by
          dsimp [A_term]; rw [ite_eq_right_iff.mpr (by omega), pow_add]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr₁_pos.le hr₁_lt]
        have hr_le : r₁ ^ m ≤ ρ' ^ m :=
          pow_le_pow_left₀ hr₁_pos.le ((le_max_left _ _).trans hρ_lt_ρ'.le) m
        calc C_a * C_b * C_qinf * C_κ * q⁻¹ * r₁ ^ m * (1 - r₁)⁻¹
            ≤ C_a * C_b * C_qinf * C_κ * q⁻¹ * ρ' ^ m * (1 - r₁)⁻¹ := by gcongr
          _ = _ := by ring
      have hm_le : (m : ℝ) * ρ ^ m ≤ δ⁻¹ * ρ' ^ m := by
        have hbern_all : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            have h1d0 : 0 ≤ 1 + δ := by linarith
            calc 1 + ((k + 1 : ℕ) : ℝ) * δ
                ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by
                  push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
                    (mul_nonneg hδ.le hδ.le)]
              _ ≤ (1 + δ) ^ k * (1 + δ) := mul_le_mul_of_nonneg_right ih h1d0
              _ = (1 + δ) ^ (k + 1) := (pow_succ _ _).symm
        have hbern := hbern_all m
        have h1d : 1 + δ = ρ' / ρ := by dsimp [δ]; ring
        rw [h1d, div_pow] at hbern
        have h2 : (m : ℝ) * δ ≤ ρ' ^ m / ρ ^ m := by linarith
        have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ_pos.le m)
        rw [div_mul_cancel₀ _ (pow_ne_zero m hρ_pos.ne')] at this
        calc (m : ℝ) * ρ ^ m = δ⁻¹ * ((m : ℝ) * δ * ρ ^ m) := by field_simp [hδ.ne']
          _ ≤ δ⁻¹ * ρ' ^ m := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hδ.le)
      have hq1_le : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
      have hhead_le : C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ((m : ℝ) * ρ ^ m) ≤
          C_a * C_b * C_qinf * C_κ * q⁻¹ * ((2 / r₂) ^ J_b * (δ⁻¹ * ρ' ^ m)) := by
        calc C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ((m : ℝ) * ρ ^ m)
            ≤ C_a * C_b * C_qinf * C_κ * 1 * ((2 / r₂) ^ J_b * (δ⁻¹ * ρ' ^ m)) := by
              rw [mul_one]
              exact (mul_le_mul_of_nonneg_left hm_le (by positivity)).trans_eq (by ring)
          _ ≤ C_a * C_b * C_qinf * C_κ * q⁻¹ * ((2 / r₂) ^ J_b * (δ⁻¹ * ρ' ^ m)) := by gcongr
      calc (∑ n ∈ Finset.range m, A_term n) + ∑' n : ℕ, A_term (n + m)
          = C_a * C_b * C_qinf * C_κ * (2 / r₂) ^ J_b * ((m : ℝ) * ρ ^ m) +
              ∑' n : ℕ, A_term (n + m) := by rw [hhead_sum]; ring
        _ ≤ C_a * C_b * C_qinf * C_κ * q⁻¹ * ((2 / r₂) ^ J_b * (δ⁻¹ * ρ' ^ m)) +
              C_a * C_b * C_qinf * C_κ * q⁻¹ * (1 - r₁)⁻¹ * ρ' ^ m :=
            add_le_add hhead_le htail_sum
        _ = C_tail0 * ρ' ^ m := by dsimp [C_tail0]; ring
    have hprod_le :
        ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ))‖ ≤
          C_tail0 * ρ' ^ m := by
      rw [w2FactorHCH, ← tsum_mul_right]
      calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_w
        _ ≤ ∑' n : ℕ, A_term n := hsum_w.tsum_le_tsum hterm_bd hsum_A
        _ ≤ C_tail0 * ρ' ^ m := hA_le
    have hρ'_pow : ρ' ^ m = q ^ (ε * (m : ℝ)) := by
      have hlog_eq : Real.log ρ' * (m : ℝ) = Real.log q * (ε * (m : ℝ)) := by
        dsimp [ε]; have hln : Real.log q ≠ 0 := hlogq.ne; field_simp [hln]
      rw [← Real.rpow_natCast ρ' m, Real.rpow_def_of_pos hρ'_pos, Real.rpow_def_of_pos hq0,
        hlog_eq]
    have hqm_le : q ^ (ε * (m : ℝ)) ≤ (2 / q ^ 2) ^ ε * (1 + t) ^ (-ε) := by
      have h1t_le : 1 + t ≤ (2 / q ^ 2) * q ^ (-(m : ℤ)) := by
        have hq_inv : 1 ≤ q ^ (-(m : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          exact one_le_inv_iff₀.mpr ⟨pow_pos hq0 m, pow_le_one₀ hq0.le hq1.le⟩
        have ht_eq : t = (s / q) * q ^ (-(m : ℤ)) := by
          dsimp [s, u]; rw [zpow_neg, zpow_natCast]; field_simp [hq0.ne']
        have hs_q : s / q < q⁻¹ / q := div_lt_div_of_pos_right hsq hq0
        have h1_le : 1 ≤ q⁻¹ / q * q ^ (-(m : ℤ)) := by
          refine one_le_mul_of_one_le_of_one_le ?_ hq_inv
          rw [div_eq_mul_inv, ← mul_inv]
          exact (one_le_inv₀ (mul_pos hq0 hq0)).mpr
            ((mul_le_mul hq1.le hq1.le hq0.le zero_le_one).trans_eq (one_mul 1))
        calc 1 + t = 1 + (s / q) * q ^ (-(m : ℤ)) := by rw [ht_eq]
          _ ≤ (q⁻¹ / q) * q ^ (-(m : ℤ)) + (q⁻¹ / q) * q ^ (-(m : ℤ)) := by gcongr
          _ = (2 / q ^ 2) * q ^ (-(m : ℤ)) := by ring
      have hbase : (q ^ 2 / 2) * (1 + t) ≤ q ^ (-(m : ℤ)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ two_pos]
        have := mul_le_mul_of_nonneg_left h1t_le (sq_nonneg q)
        have hqm : q ^ 2 * (2 / q ^ 2 * q ^ (-(m : ℤ))) = 2 * q ^ (-(m : ℤ)) := by
          field_simp [hq0.ne']
        linarith
      have hq_eq : (q ^ (-(m : ℤ))) ^ (-ε) = q ^ (ε * (m : ℝ)) := by
        rw [← Real.rpow_intCast q (-(m : ℤ)), ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : -ε ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity), hq_eq] at hrpow
      have hq2 : (q ^ 2 / 2) ^ (-ε) = (2 / q ^ 2) ^ ε := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rwa [hq2] at hrpow
    have hCtail0_nn : 0 ≤ C_tail0 := by
      have : 0 ≤ 1 - r₁ := sub_nonneg.mpr hr₁_lt.le
      positivity
    calc ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ))‖
        ≤ C_tail0 * ρ' ^ m := hprod_le
      _ = C_tail0 * q ^ (ε * (m : ℝ)) := by rw [hρ'_pow]
      _ ≤ C_tail0 * ((2 / q ^ 2) ^ ε * (1 + t) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hqm_le hCtail0_nn
      _ ≤ C_tail * (1 + t) ^ (-ε) := by
          have hCtail_le : C_tail0 * (2 / q ^ 2) ^ ε ≤ C_tail :=
            le_add_of_le_of_nonneg le_rfl zero_le_one
          calc C_tail0 * ((2 / q ^ 2) ^ ε * (1 + t) ^ (-ε))
              = (C_tail0 * (2 / q ^ 2) ^ ε) * (1 + t) ^ (-ε) := by ring
            _ ≤ C_tail * (1 + t) ^ (-ε) :=
                mul_le_mul_of_nonneg_right hCtail_le (Real.rpow_nonneg (by positivity) _)
      _ ≤ C_tot * (1 + t) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

/-- Auxiliary lemma `norm_w2FactorHCH_mul_kappaTheta_le_rpow` for the Cauchy–Heine proof. -/
lemma norm_w2FactorHCH_mul_kappaTheta_le_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaTheta q ((q : ℂ) * (t : ℂ))‖ ≤
        C * (1 + t) ^ (-ε) := by
  obtain ⟨C_E, hCE, ε, hε, hE⟩ := norm_w2FactorHCH_mul_kappaE_le_rpow hq0 hq1 ha0 ha hb
  obtain ⟨C_P, hCP, hP⟩ := inv_qPeriodicP_div_bound_ofReal_pos hq0 hq1 (z := (1 : ℂ))
    (Complex.mem_slitPlane_iff.mpr (Or.inl one_pos))
  refine ⟨C_E * C_P, mul_pos hCE hCP, ε, hε, fun t ht ↦ ?_⟩
  have hqt_pos : 0 < q * t := mul_pos hq0 ht
  have hqt_slit : (q : ℂ) * (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hqt_pos]))
  have hqt_ne : (q : ℂ) * (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hqt_slit
  have hth_ne : qThetaFn (q : ℂ) ((q : ℂ) * (t : ℂ)) ≠ 0 := by
    refine qThetaFn_ne_zero (q_norm_lt_one_hch hq0 hq1) hqt_ne fun n hn ↦ ?_
    have hre := congrArg Complex.re hn
    have hpow : -q ^ n < 0 := neg_lt_zero.mpr (zpow_pos hq0 n)
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow,
      Complex.ofReal_re] at hre
    linarith
  have hk_eq := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 hqt_ne hth_ne
  have hp_ne : qPeriodicP q ((q : ℂ) * (t : ℂ)) ≠ 0 :=
    qPeriodicP_ne_zero_of_slitPlane hq0 hq1 hqt_slit
  have hkt_eq : kappaTheta q ((q : ℂ) * (t : ℂ)) =
      kappaE q ((q : ℂ) * (t : ℂ)) * (qPeriodicP q ((q : ℂ) * (t : ℂ)))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hp_ne).mpr hk_eq.symm
  rw [hkt_eq, ← mul_assoc, norm_mul]
  have hp_le : ‖(qPeriodicP q ((q : ℂ) * (t : ℂ)))⁻¹‖ ≤ C_P := by
    simpa [← Complex.ofReal_mul, div_one] using hP (q * t) hqt_pos
  calc ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ))‖ *
        ‖(qPeriodicP q ((q : ℂ) * (t : ℂ)))⁻¹‖
      ≤ (C_E * (1 + t) ^ (-ε)) * C_P :=
        mul_le_mul (hE t ht) hp_le (norm_nonneg _) (by positivity)
    _ = C_E * C_P * (1 + t) ^ (-ε) := by ring

/-- Auxiliary lemma `differentiableOn_cauchyHeine_rhs` for the Cauchy–Heine proof. -/
lemma differentiableOn_cauchyHeine_rhs {q C ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) {a b : ℂ} {κ : ℂ → ℂ}
    (hκ_cont : ContinuousOn κ Complex.slitPlane)
    (hbd : ∀ t : ℝ, 0 < t →
      ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * κ ((q : ℂ) * (t : ℂ))‖ ≤
        C * (1 + t) ^ (-ε)) :
    DifferentiableOn ℂ (fun x : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ),
      w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * κ ((q : ℂ) * (t : ℂ)) / ((t : ℂ) + x))
      Complex.slitPlane := by
  intro x₀ hx₀
  obtain ⟨r, hr0, c, hc0, _, hlow⟩ := slitPlane_add_ofReal_linear_lower hx₀
  let F : ℂ → ℝ → ℂ := fun x t ↦
    w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * κ ((q : ℂ) * (t : ℂ)) / ((t : ℂ) + x)
  let F' : ℂ → ℝ → ℂ := fun x t ↦
    -(w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * κ ((q : ℂ) * (t : ℂ)) / ((t : ℂ) + x) ^ 2)
  have hw2_cont : Continuous fun t : ℝ ↦ w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) :=
    (differentiable_w2FactorHCH hq0 hq1 a b).continuous.comp
      (Complex.continuous_ofReal.neg.div_const _)
  have hκ_cont' : ContinuousOn (fun t : ℝ ↦ κ ((q : ℂ) * (t : ℂ))) (Set.Ioi 0) :=
    hκ_cont.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn fun t ht ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [mul_pos hq0 (Set.mem_Ioi.mp ht)]))
  have hF_meas : ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) := fun x hx ↦ by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hden_ne : (t : ℂ) + x ≠ 0 := by
      have := hlow x hx t ht0.le
      intro h0; rw [h0, norm_zero] at this; linarith [mul_pos hc0 (by linarith : 0 < 1 + t)]
    exact (((hw2_cont.continuousAt.mul (hκ_cont'.continuousAt
      (isOpen_Ioi.mem_nhds ht))).div
      (Complex.continuous_ofReal.continuousAt.add continuousAt_const) hden_ne)).continuousWithinAt
  let M : ℝ := max (C / c) (C / c ^ 2)
  let g : ℝ → ℝ := fun t ↦ M * (1 + t) ^ (-(1 + ε))
  have hg_int : Integrable g (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_Ioi_one_add_rpow_hch (by linarith)).const_mul M
  have hF_bd : ∀ x ∈ Metric.ball x₀ r, ∀ t : ℝ, 0 < t →
      ‖F x t‖ ≤ g t ∧ ‖F' x t‖ ≤ g t := fun x hx t ht ↦ by
    have hden := hlow x hx t ht.le
    have hnum := hbd t ht
    have h1t : 1 ≤ 1 + t := by linarith
    have hc1t : 0 < c * (1 + t) := by positivity
    have hpow_neg : (1 + t) ^ (-ε) * (1 + t)⁻¹ = (1 + t) ^ (-(1 + ε)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_add (by positivity), Real.rpow_one, mul_inv]; ring
    have hF_le : ‖F x t‖ ≤ (C / c) * (1 + t) ^ (-(1 + ε)) := by
      dsimp [F]; rw [norm_div]
      calc ‖_‖ / ‖(t : ℂ) + x‖ ≤ (C * (1 + t) ^ (-ε)) / (c * (1 + t)) :=
            div_le_div₀ (by positivity) hnum hc1t hden
        _ = (C / c) * ((1 + t) ^ (-ε) * (1 + t)⁻¹) := by field_simp [hc0.ne', h1t]
        _ = (C / c) * (1 + t) ^ (-(1 + ε)) := by rw [hpow_neg]
    have hF'_le : ‖F' x t‖ ≤ (C / c ^ 2) * (1 + t) ^ (-(1 + ε)) := by
      dsimp [F']; rw [norm_neg, norm_div, norm_pow]
      have hsq : c ^ 2 * (1 + t) ^ 2 ≤ ‖(t : ℂ) + x‖ ^ 2 := by
        calc c ^ 2 * (1 + t) ^ 2 = (c * (1 + t)) ^ 2 := by ring
          _ ≤ ‖(t : ℂ) + x‖ ^ 2 := pow_le_pow_left₀ hc1t.le hden 2
      have h1t_inv : ((1 + t) ^ 2)⁻¹ ≤ (1 + t)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact le_self_pow₀ h1t (by norm_num)
      calc ‖_‖ / ‖(t : ℂ) + x‖ ^ 2 ≤ (C * (1 + t) ^ (-ε)) / (c ^ 2 * (1 + t) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hsq
        _ = (C / c ^ 2) * ((1 + t) ^ (-ε) * ((1 + t) ^ 2)⁻¹) := by
            field_simp [pow_ne_zero 2 hc0.ne', h1t]
        _ ≤ (C / c ^ 2) * ((1 + t) ^ (-ε) * (1 + t)⁻¹) := by gcongr
        _ = (C / c ^ 2) * (1 + t) ^ (-(1 + ε)) := by rw [hpow_neg]
    exact ⟨hF_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hF'_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hF_int : Integrable (F x₀) (volume.restrict (Set.Ioi 0)) :=
    hg_int.mono' (hF_meas x₀ (Metric.mem_ball_self hr0))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        (hF_bd x₀ (Metric.mem_ball_self hr0) t (Set.mem_Ioi.mp ht)).1)
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hden_ne : (t : ℂ) + x₀ ≠ 0 := by
      have := hlow x₀ (Metric.mem_ball_self hr0) t ht0.le
      intro h0; rw [h0, norm_zero] at this; linarith [mul_pos hc0 (by linarith : 0 < 1 + t)]
    exact (((hw2_cont.continuousAt.mul (hκ_cont'.continuousAt (isOpen_Ioi.mem_nhds ht))).div
      ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).pow 2)
      (pow_ne_zero 2 hden_ne)).neg).continuousWithinAt
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ x ∈ Metric.ball x₀ r, ‖F' x t‖ ≤ g t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx ↦
      (hF_bd x hx t (Set.mem_Ioi.mp ht)).2
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (F · t) (F' x t) x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx ↦ by
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hden_ne : (t : ℂ) + x ≠ 0 := by
        have := hlow x hx t ht0.le
        intro h0; rw [h0, norm_zero] at this; linarith [mul_pos hc0 (by linarith : 0 < 1 + t)]
      have hd := ((hasDerivAt_id x).const_add (t : ℂ)).inv hden_ne
      simpa [F, F', div_eq_mul_inv] using hd.const_mul
        (w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * κ ((q : ℂ) * (t : ℂ)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hr0)
    (Eventually.mono (Metric.ball_mem_nhds x₀ hr0) hF_meas) hF_int hF'_meas h_bound hg_int
    h_diff).2.differentiableAt.differentiableWithinAt

/-- Auxiliary lemma `cauchyHeine_rhs_eq_phi11_integral` for the Cauchy–Heine proof. -/
lemma cauchyHeine_rhs_eq_phi11_integral {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (κ : ℂ → ℂ) (x : ℂ) :
    (∫ t in Set.Ioi (0 : ℝ),
      w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * κ ((q : ℂ) * (t : ℂ)) / ((t : ℂ) + x)) =
    ∫ t in Set.Ioi (0 : ℝ),
      qPochhammerInf (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) *
        phi11 ((q : ℂ) / a) (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) (-a * (q : ℂ) * (t : ℂ)) /
        ((t : ℂ) + x) * κ ((q : ℂ) * (t : ℂ)) := by
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ k : ℕ, volume {t : ℝ | -b * (q : ℂ) * (t : ℂ) * (q : ℂ) ^ k = 1} = 0 := fun k ↦ by
    by_cases h0 : -b * (q : ℂ) * (q : ℂ) ^ k = 0
    · have hempty : {t : ℝ | -b * (q : ℂ) * (t : ℂ) * (q : ℂ) ^ k = 1} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h1
        have : -b * (q : ℂ) * (t : ℂ) * (q : ℂ) ^ k = (-b * (q : ℂ) * (q : ℂ) ^ k) * (t : ℂ) :=
          by ring
        rw [this, h0, zero_mul] at h1; exact zero_ne_one h1
      rw [hempty, measure_empty]
    · have hsub : {t : ℝ | -b * (q : ℂ) * (t : ℂ) * (q : ℂ) ^ k = 1} ⊆
          {((-b * (q : ℂ) * (q : ℂ) ^ k)⁻¹).re} := fun t ht ↦ by
        have h1 : (t : ℂ) = (-b * (q : ℂ) * (q : ℂ) ^ k)⁻¹ :=
          eq_inv_of_mul_eq_one_right (by simpa [mul_assoc, mul_comm (t : ℂ)] using ht)
        have := congrArg Complex.re h1
        simpa using this
      exact measure_mono_null hsub Real.volume_singleton
  have hUnion : (⋃ k : ℕ, {t : ℝ | -b * (q : ℂ) * (t : ℂ) * (q : ℂ) ^ k = 1})ᶜ ∈
      ae volume := by
    rw [compl_mem_ae_iff]
    exact measure_iUnion_null hnull
  filter_upwards [hUnion] with t ht _
  have hbq : ∀ k : ℕ, b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    apply ht; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simpa [show b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) * (q : ℂ) ^ k =
      -b * (q : ℂ) * (t : ℂ) * (q : ℂ) ^ k by field_simp [q_ne_zero_hch hq0]] using hk
  have hw := w2FactorHCH_eq_phi11 (a := a) hq0 hq1 hbq
  have hrew_b : b * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) = -b * (q : ℂ) * (t : ℂ) := by
    field_simp [q_ne_zero_hch hq0]
  have hrew_a : a * (q : ℂ) ^ 2 * (-(t : ℂ) / (q : ℂ)) = -a * (q : ℂ) * (t : ℂ) := by
    field_simp [q_ne_zero_hch hq0]
  rw [hw, hrew_b, hrew_a]; ring

end CauchyHeineKernel

end Papers.arxiv_2611_12688
