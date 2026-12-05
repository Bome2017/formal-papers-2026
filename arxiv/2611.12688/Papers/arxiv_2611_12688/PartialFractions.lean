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

public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.ThetaIdentities

import PaperLib.Analysis.QCalculus.RamanujanPsi11
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Partial-Fraction Expansions for $\theta_q$

Formalizes Appendix A Lemma `\ref{lemmaparfrac}` partial-fraction identities
(`\eqref{PartFrac1}`, `\eqref{PartFrac1a}`, `\eqref{PartFrac2}`) and the unit sum
$\sum_{m \in \mathbb{Z}} 1 / \theta_q(\mu q^m) = 1$ in `arXiv:2611.12688v1`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Common `q`-Bounds, `qThetaFn` Differentiability, and Series Helpers -/

section Helpers

private lemma q_norm_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma log_q_ne_zero_pf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma q_zpow_inj {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Function.Injective (fun n : ℤ ↦ (q : ℂ) ^ n) := by
  intro m n h
  have hre : q ^ m = q ^ n := by
    have := congrArg Complex.re h
    simpa [← Complex.ofReal_zpow] using this
  have hlog : (m : ℝ) * Real.log q = (n : ℝ) * Real.log q := by
    have := congrArg Real.log hre
    simpa [Real.log_zpow] using this
  exact_mod_cast mul_right_cancel₀ (Real.log_neg hq0 hq1).ne hlog

private lemma summable_q_tri {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℤ ↦ q ^ (n * (n - 1) / 2) := by
  have hg : Summable fun n : ℕ ↦ q⁻¹ * q ^ n :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left q⁻¹
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hg.of_nonneg_of_le (fun _ ↦ (zpow_pos hq0 _).le) fun n ↦ ?_,
      hg.of_nonneg_of_le (fun _ ↦ (zpow_pos hq0 _).le) fun n ↦ ?_⟩
  · have hexp : ((n : ℤ) - 1) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 := by
      rcases le_or_gt n 2 with h | h
      · interval_cases n <;> norm_num
      · have : 2 * ((n : ℤ) - 1) ≤ (n : ℤ) * ((n : ℤ) - 1) := by nlinarith
        omega
    have h1 : q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) ≤ q ^ ((n : ℤ) - 1) :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
    simpa [zpow_sub₀ hq0.ne', zpow_one, div_eq_mul_inv, mul_comm] using h1
  · have hexp : (n : ℤ) ≤ (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 := by
      have : (-(n : ℤ)) * (-(n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      rw [this]
      have hmul : 2 * (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) := by
        rcases n with _ | n
        · simp
        · have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
          push_cast; nlinarith
      omega
    have h1 : q ^ (-(n : ℤ) * (-(n : ℤ) - 1) / 2) ≤ q ^ (n : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
    refine h1.trans ?_
    simp only [zpow_natCast]
    exact le_mul_of_one_le_left (pow_nonneg hq0.le n) ((one_le_inv₀ hq0).mpr hq1.le)

private lemma qThetaFn_differentiableOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (qThetaFn (q : ℂ)) {0}ᶜ := by
  have hd := TauCeti.differentiableOn_qTheta (q_norm_lt_one hq0 hq1)
  have hneg : DifferentiableOn ℂ (fun x : ℂ ↦ TauCeti.qTheta (q : ℂ) (-x)) {0}ᶜ :=
    hd.comp differentiable_neg.differentiableOn fun x hx ↦ by simpa using hx
  have hmul : DifferentiableOn ℂ
      (fun x : ℂ ↦ TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qTheta (q : ℂ) (-x))
      {0}ᶜ :=
    (differentiableOn_const (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))).mul hneg
  exact hmul.congr fun x _ ↦ qThetaFn_def (q : ℂ) x

private lemma qThetaFn_at_neg_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℤ) :
    qThetaFn (q : ℂ) (-((q : ℂ) ^ k)) = 0 := by
  have hth_eq := qThetaFn_qpow_mul (q_norm_lt_one hq0 hq1) (q_ne_zero hq0) k
    (by norm_num : (-1 : ℂ) ≠ 0)
  rw [mul_neg_one] at hth_eq
  have h0 : qThetaFn (q : ℂ) (-1) = 0 := by
    rw [qThetaFn_def, neg_neg, TauCeti.qTheta_one, mul_zero]
  rw [h0, mul_zero] at hth_eq
  exact hth_eq

private lemma qPochhammerInf_self_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (q_norm_lt_one hq0 hq1) (q_norm_lt_one hq0 hq1)

private lemma qThetaFn_deriv_neg_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (qThetaFn (q : ℂ)) (-1) = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 := by
  have hqnorm := q_norm_lt_one hq0 hq1
  have h1 : HasDerivAt (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t))
      (-(∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1))) ^ 2 * (-1)) (-1) :=
    (TauCeti.hasDerivAt_qTheta_one hqnorm).comp_of_eq (-1)
      (hasDerivAt_neg (-1 : ℂ)) (by norm_num)
  have h2 : HasDerivAt (qThetaFn (q : ℂ))
      (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
        (-(∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1))) ^ 2 * (-1))) (-1) := by
    have := h1.const_mul (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))
    simpa only [← qThetaFn_def] using this
  have hq_prod : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1))) =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := by
    have hshift := TauCeti.tprod_one_sub_pow_mul_eq hqnorm (1 : ℂ)
    rw [mul_one] at hshift
    calc (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1)))
        = ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * 1) := by simp
      _ = (1 - (q : ℂ)) * ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (q : ℂ)) := hshift
      _ = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := (TauCeti.qPochhammerInf_def _ _).symm
  rw [h2.deriv, hq_prod]; ring

private lemma exists_ball_add_qpow_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (S : Set ℤ) (hS : ∀ n ∈ S, x₀ ≠ -((q : ℂ) ^ (-n))) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ Metric.ball x₀ r, ∀ n ∈ S,
      C ≤ ‖x + (q : ℂ) ^ (-n)‖ ∧ (0 ≤ n → C * q ^ (-n) ≤ ‖x + (q : ℂ) ^ (-n)‖) := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (div_pos hx₀_pos (by norm_num : (0 : ℝ) < 4)) hq1
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one
    (one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * (‖x₀‖ + 1))) hq1
  let F : Finset ℤ := (Finset.Icc (-(N₁ : ℤ)) (N₂ : ℤ)).filter
    (fun n ↦ x₀ + (q : ℂ) ^ (-n) ≠ 0)
  have hF_pos : ∀ n ∈ F, 0 < ‖x₀ + (q : ℂ) ^ (-n)‖ := fun n hn ↦
    norm_pos_iff.mpr (Finset.mem_filter.mp hn).2
  let δ : ℝ := if hF : F.Nonempty then F.inf' hF (fun n ↦ ‖x₀ + (q : ℂ) ^ (-n)‖) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hF
    · rw [Finset.lt_inf'_iff]; exact fun n hn ↦ hF_pos n hn
    · exact one_pos
  let r : ℝ := min (1 / 2) (min (‖x₀‖ / 4) (δ / 2))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (div_pos hx₀_pos (by norm_num))
    (div_pos hδ_pos (by norm_num)))
  let C : ℝ := min (1 / 2) (min (‖x₀‖ / 4) (min (δ / 2) (δ / 2 * q ^ N₂)))
  have hC_pos : 0 < C := lt_min (by norm_num) (lt_min (div_pos hx₀_pos (by norm_num))
    (lt_min (div_pos hδ_pos (by norm_num)) (mul_pos (div_pos hδ_pos (by norm_num))
      (pow_pos hq0 N₂))))
  refine ⟨r, hr_pos, C, hC_pos, fun x hx n hnS ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ ‖x₀‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hC1 : C ≤ 1 / 2 := min_le_left _ _
  have hC2 : C ≤ ‖x₀‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hC3 : C ≤ δ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC4 : C ≤ δ / 2 * q ^ N₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqnorm_neg : ‖(q : ℂ) ^ (-n)‖ = q ^ (-n) := by
    rw [← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le]
  rcases lt_or_ge n (-(N₁ : ℤ)) with hn1 | hn1
  · have hn_neg : ¬ (0 ≤ n) := by omega
    have hq_le : q ^ (-n) ≤ ‖x₀‖ / 4 := by
      have hge : (N₁ : ℤ) ≤ -n := by omega
      calc q ^ (-n) ≤ q ^ (N₁ : ℤ) := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hge
        _ = q ^ N₁ := zpow_natCast q N₁
        _ ≤ ‖x₀‖ / 4 := hN₁.le
    have hx_ge : 3 / 4 * ‖x₀‖ ≤ ‖x‖ := by
      have := norm_sub_norm_le x₀ x
      rw [norm_sub_rev] at this
      linarith
    have hlow : ‖x₀‖ / 2 ≤ ‖x + (q : ℂ) ^ (-n)‖ := by
      have h1 := norm_sub_norm_le x (-((q : ℂ) ^ (-n)))
      rw [sub_neg_eq_add, norm_neg, hqnorm_neg] at h1
      linarith
    exact ⟨hC2.trans (by linarith), fun hn0 ↦ absurd hn0 hn_neg⟩
  · rcases le_or_gt n (N₂ : ℤ) with hn2 | hn2
    · have hne : x₀ + (q : ℂ) ^ (-n) ≠ 0 := by
        intro h0; exact hS n hnS (eq_neg_of_add_eq_zero_left h0)
      have hnF : n ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn2⟩, hne⟩
      have hδ_le : δ ≤ ‖x₀ + (q : ℂ) ^ (-n)‖ := by
        dsimp [δ]
        split_ifs with hF
        · exact Finset.inf'_le _ hnF
        · exact absurd ⟨n, hnF⟩ hF
      have hlow : δ / 2 ≤ ‖x + (q : ℂ) ^ (-n)‖ := by
        have h1 : ‖x₀ + (q : ℂ) ^ (-n)‖ - ‖x - x₀‖ ≤ ‖x + (q : ℂ) ^ (-n)‖ := by
          have := norm_sub_norm_le (x₀ + (q : ℂ) ^ (-n)) (x₀ - x)
          rw [show (x₀ + (q : ℂ) ^ (-n)) - (x₀ - x) = x + (q : ℂ) ^ (-n) by ring,
            norm_sub_rev x₀ x] at this
          exact this
        linarith
      refine ⟨hC3.trans hlow, fun _ ↦ ?_⟩
      have hq_le : q ^ (-n) ≤ q ^ (-(N₂ : ℤ)) :=
        zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (neg_le_neg hn2)
      calc C * q ^ (-n) ≤ (δ / 2 * q ^ N₂) * q ^ (-(N₂ : ℤ)) :=
            mul_le_mul hC4 hq_le (zpow_pos hq0 _).le (by positivity)
        _ = δ / 2 := by rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀
            (pow_ne_zero N₂ hq0.ne'), mul_one]
        _ ≤ ‖x + (q : ℂ) ^ (-n)‖ := hlow
    · have hq_ge : 2 * (‖x₀‖ + 1) ≤ q ^ (-n) := by
        have hle : q ^ n ≤ q ^ (N₂ : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hn2.le
        have hN₂' : q ^ (N₂ : ℤ) < 1 / (2 * (‖x₀‖ + 1)) := by
          simpa [zpow_natCast] using hN₂
        rw [zpow_neg, ← one_div]
        calc 2 * (‖x₀‖ + 1) ≤ 1 / (q ^ (N₂ : ℤ)) := by
              rw [le_div_iff₀ (zpow_pos hq0 _)]
              have := mul_lt_mul_of_pos_left hN₂' (by positivity : 0 < 2 * (‖x₀‖ + 1))
              rw [mul_one_div_cancel (by positivity : 2 * (‖x₀‖ + 1) ≠ 0)] at this
              linarith
          _ ≤ 1 / (q ^ n) := one_div_le_one_div_of_le (zpow_pos hq0 _) hle
      have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 / 2 := by
        have h1 := norm_le_norm_add_norm_sub' x x₀
        linarith
      have hlow : (1 / 2 : ℝ) * q ^ (-n) ≤ ‖x + (q : ℂ) ^ (-n)‖ := by
        have h1 := norm_sub_norm_le ((q : ℂ) ^ (-n)) (-x)
        rw [sub_neg_eq_add, add_comm, norm_neg, hqnorm_neg] at h1
        linarith
      have hq_ge1 : 1 ≤ q ^ (-n) := by linarith [norm_nonneg x₀]
      refine ⟨hC1.trans (by linarith), fun _ ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_right hC1 (zpow_pos hq0 _).le).trans hlow

end Helpers

/-! ### Partial-Fraction Expansions `\eqref{PartFrac1}`, `\eqref{PartFrac1a}`,
    `\eqref{PartFrac2}`, and Unit Sum -/

section PartialFractionsCore

/-- Absolute summability of the partial-fraction series in `\eqref{PartFrac1}`. -/
theorem summable_norm_inv_qThetaFn_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n))‖ := by
  obtain ⟨r, hr, C, hC, hbd⟩ :=
    exists_ball_add_qpow_bound hq0 hq1 hx0 Set.univ fun n _ ↦ hx (-n)
  refine ((summable_q_tri hq0 hq1).mul_left C⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  have hCn := (hbd x (Metric.mem_ball_self hr) n trivial).1
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hCn) (zpow_pos hq0 _).le

/-- Summability of the partial-fraction series in `\eqref{PartFrac1}`. -/
theorem summable_inv_qThetaFn_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n)) :=
  (summable_norm_inv_qThetaFn_term hq0 hq1 hx0 hx).of_norm

private noncomputable def pfSeries (q : ℝ) (x : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n))

private lemma pfSeries_mul_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    pfSeries q ((q : ℂ) * x) = x * pfSeries q x := by
  have hreindex : pfSeries q ((q : ℂ) * x) =
      ∑' k : ℤ, (-1 : ℂ) ^ (k - 1) * (q : ℂ) ^ ((k - 1) * (k - 2) / 2) /
        ((q : ℂ) * x + (q : ℂ) ^ (-(k - 1))) := by
    rw [pfSeries, ← (Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / ((q : ℂ) * x + (q : ℂ) ^ (-n)))]
    exact tsum_congr fun k ↦ by
      simp only [Equiv.subRight_apply, show ∀ a : ℤ, a - 1 - 1 = a - 2 from fun _ ↦ by omega]
  have htheta_neg1 : ∑' k : ℤ, (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) = 0 := by
    have h := (qThetaFn_eq_tsum (q_norm_lt_one hq0 hq1) (by norm_num : (-1 : ℂ) ≠ 0)).symm
    have h0 : qThetaFn (q : ℂ) (-1) = 0 := by
      rw [qThetaFn_def, neg_neg, TauCeti.qTheta_one, mul_zero]
    rw [h0] at h
    convert h using 1
    refine tsum_congr fun k ↦ by ring
  have hsum_x := (summable_inv_qThetaFn_term hq0 hq1 hx0 hx).mul_left x
  have hsum_th : Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) := by
    refine ((summable_q_tri hq0 hq1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le]
  rw [hreindex, pfSeries, ← tsum_mul_left]
  have hterm : ∀ k : ℤ, (-1 : ℂ) ^ (k - 1) * (q : ℂ) ^ ((k - 1) * (k - 2) / 2) /
        ((q : ℂ) * x + (q : ℂ) ^ (-(k - 1))) =
      x * ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) / (x + (q : ℂ) ^ (-k))) -
        (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) := fun k ↦ by
    have hexp : (k - 1) * (k - 2) / 2 - 1 = k * (k - 1) / 2 - k := by
      obtain ⟨a, ha⟩ := Int.even_mul_pred_self k
      obtain ⟨b, hb⟩ := Int.even_mul_pred_self (k - 1)
      have h1 : k * (k - 1) / 2 = a := by omega
      have h2 : (k - 1) * (k - 2) / 2 = b := by
        have : (k - 1) * (k - 1 - 1) = (k - 1) * (k - 2) := by ring
        omega
      rw [h1, h2]; linarith
    have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero hq0
    have hden_ne : x + (q : ℂ) ^ (-k) ≠ 0 := fun h ↦ hx (-k) (eq_neg_of_add_eq_zero_left h)
    have hq_den : (q : ℂ) * x + (q : ℂ) ^ (-(k - 1)) = (q : ℂ) * (x + (q : ℂ) ^ (-k)) := by
      rw [mul_add, ← zpow_one_add₀ hq_ne]; congr 2; ring
    have hpow : (q : ℂ) ^ ((k - 1) * (k - 2) / 2) / (q : ℂ) =
        (q : ℂ) ^ (k * (k - 1) / 2) * (q : ℂ) ^ (-k) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne,
        show (k - 1) * (k - 2) / 2 + -1 = (k - 1) * (k - 2) / 2 - 1 by ring, hexp]; rfl
    have hsign : (-1 : ℂ) ^ (k - 1) = -((-1 : ℂ) ^ k) := by
      rw [zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one]
    rw [hq_den, hsign,
      show -((-1 : ℂ) ^ k) * (q : ℂ) ^ ((k - 1) * (k - 2) / 2) / ((q : ℂ) * (x + (q : ℂ) ^ (-k))) =
        -((-1 : ℂ) ^ k) * ((q : ℂ) ^ ((k - 1) * (k - 2) / 2) / (q : ℂ)) / (x + (q : ℂ) ^ (-k)) by
      field_simp [hq_ne, hden_ne], hpow,
      show -((-1 : ℂ) ^ k) * ((q : ℂ) ^ (k * (k - 1) / 2) * (q : ℂ) ^ (-k)) / (x + (q : ℂ) ^ (-k)) =
        (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * (-(q : ℂ) ^ (-k) / (x + (q : ℂ) ^ (-k))) by
      ring]
    have hfrac : -(q : ℂ) ^ (-k) / (x + (q : ℂ) ^ (-k)) = x / (x + (q : ℂ) ^ (-k)) - 1 := by
      field_simp [hden_ne]; ring
    rw [hfrac]; ring
  rw [tsum_congr hterm, hsum_x.tsum_sub hsum_th, htheta_neg1, sub_zero]

private noncomputable def pfExt (q : ℝ) (x : ℂ) : ℂ :=
  @dite ℂ (∃ k : ℤ, x = -((q : ℂ) ^ (-k))) (Classical.propDecidable _)
    (fun h ↦ (-1 : ℂ) ^ h.choose * (q : ℂ) ^ (h.choose * (h.choose - 1) / 2) *
      deriv (qThetaFn (q : ℂ)) x)
    (fun _ ↦ qThetaFn (q : ℂ) x * pfSeries q x)

private lemma pfExt_at_pole {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℤ) :
    pfExt q (-((q : ℂ) ^ (-k))) =
      (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
        deriv (qThetaFn (q : ℂ)) (-((q : ℂ) ^ (-k))) := by
  classical
  have hex : ∃ m : ℤ, -((q : ℂ) ^ (-k)) = -((q : ℂ) ^ (-m)) := ⟨k, rfl⟩
  have hk : hex.choose = k := by
    have h := hex.choose_spec
    have := q_zpow_inj hq0 hq1 (neg_inj.mp h)
    omega
  rw [pfExt, dite_eq_left_of_eq_true (eq_true hex), hk]

private lemma pfExt_differentiableOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (pfExt q) {0}ᶜ := by
  intro x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := hx₀
  have hq_diff : DifferentiableOn ℂ (qThetaFn (q : ℂ)) {0}ᶜ := qThetaFn_differentiableOn hq0 hq1
  by_cases hpol : ∃ k : ℤ, x₀ = -((q : ℂ) ^ (-k))
  · obtain ⟨k, rfl⟩ := hpol
    obtain ⟨r, hr, C, hC, hbd⟩ := exists_ball_add_qpow_bound hq0 hq1 hx₀_ne
      {n : ℤ | n ≠ k} fun n hn h ↦ hn (by
        have := q_zpow_inj hq0 hq1 (neg_inj.mp h)
        omega)
    let f : ℤ → ℂ → ℂ := fun n x ↦
      if n = k then 0 else (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n))
    let r₁ : ℝ := min r (‖-((q : ℂ) ^ (-k))‖ / 2)
    have hr₁ : 0 < r₁ := lt_min hr (div_pos (norm_pos_iff.mpr hx₀_ne) two_pos)
    have hball_ne0 : ∀ x ∈ Metric.ball (-((q : ℂ) ^ (-k))) r₁, x ≠ 0 := fun x hx h0 ↦ by
      rw [Metric.mem_ball, dist_eq_norm, h0, zero_sub, norm_neg] at hx
      linarith [min_le_right r (‖-((q : ℂ) ^ (-k))‖ / 2)]
    have hF_unif : TendstoUniformlyOn (fun s : Finset ℤ ↦ fun x ↦ ∑ n ∈ s, f n x)
        (fun x ↦ ∑' n : ℤ, f n x) atTop (Metric.ball (-((q : ℂ) ^ (-k))) r₁) := by
      refine tendstoUniformlyOn_tsum ((summable_q_tri hq0 hq1).mul_left C⁻¹) fun n x hx ↦ ?_
      dsimp [f]
      split_ifs with hnk
      · simp [mul_nonneg (inv_nonneg.mpr hC.le) (zpow_pos hq0 _).le]
      · have hx' : x ∈ Metric.ball (-((q : ℂ) ^ (-k))) r :=
          Metric.ball_subset_ball (min_le_left _ _) hx
        have hCn := (hbd x hx' n hnk).1
        rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le, div_eq_mul_inv,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hCn) (zpow_pos hq0 _).le
    have hF_diff : DifferentiableOn ℂ (fun x ↦ ∑' n : ℤ, f n x)
        (Metric.ball (-((q : ℂ) ^ (-k))) r₁) := by
      refine hF_unif.differentiableOn (Eventually.of_forall fun s ↦ ?_) Metric.isOpen_ball
      refine DifferentiableOn.fun_sum fun n _ ↦ ?_
      dsimp [f]
      split_ifs with hnk
      · exact differentiableOn_const 0
      · intro x hx
        have hx' : x ∈ Metric.ball (-((q : ℂ) ^ (-k))) r :=
          Metric.ball_subset_ball (min_le_left _ _) hx
        have hden : x + (q : ℂ) ^ (-n) ≠ 0 := by
          intro h0; have := (hbd x hx' n hnk).1; rw [h0, norm_zero] at this; linarith
        have hg : DifferentiableAt ℂ (fun y : ℂ ↦ y + (q : ℂ) ^ (-n)) x :=
          differentiableAt_id.add_const _
        exact ((differentiableAt_const _).fun_div hg hden).differentiableWithinAt
    let g₀ : ℂ → ℂ := dslope (qThetaFn (q : ℂ)) (-((q : ℂ) ^ (-k)))
    have hg₀_an : AnalyticAt ℂ g₀ (-((q : ℂ) ^ (-k))) :=
      (hq_diff.analyticAt (isOpen_compl_singleton.mem_nhds hx₀_ne)).dslope _
    let G : ℂ → ℂ := fun x ↦
      (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * g₀ x +
        qThetaFn (q : ℂ) x * (∑' n : ℤ, f n x)
    have hG_diff : DifferentiableAt ℂ G (-((q : ℂ) ^ (-k))) :=
      ((differentiableAt_const _).mul hg₀_an.differentiableAt).add
        ((hq_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx₀_ne)).mul
          (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))))
    have hG_eq : G =ᶠ[𝓝 (-((q : ℂ) ^ (-k)))] pfExt q := by
      filter_upwards [Metric.ball_mem_nhds (-((q : ℂ) ^ (-k))) hr₁] with x hx
      have hx' : x ∈ Metric.ball (-((q : ℂ) ^ (-k))) r :=
        Metric.ball_subset_ball (min_le_left _ _) hx
      by_cases hxk : x = -((q : ℂ) ^ (-k))
      · subst hxk
        have hth0 : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-k))) = 0 := qThetaFn_at_neg_qpow hq0 hq1 (-k)
        dsimp [G, g₀]
        rw [dslope_same, hth0, zero_mul, add_zero, pfExt_at_pole hq0 hq1 k]
      · have hnopole : ∀ n : ℤ, x ≠ -((q : ℂ) ^ (-n)) := fun n h ↦ by
          by_cases hnk : n = k
          · exact hxk (hnk ▸ h)
          · have hCn := (hbd x hx' n hnk).1
            rw [h, neg_add_cancel, norm_zero] at hCn
            linarith
        have hx_ne : x ≠ 0 := hball_ne0 x hx
        have hnopole' : ∀ m : ℤ, x ≠ -((q : ℂ) ^ m) := fun m ↦ by
          simpa using hnopole (-m)
        have hsum_all := summable_norm_inv_qThetaFn_term hq0 hq1 hx_ne hnopole'
        have hsplit : pfSeries q x =
            (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) / (x + (q : ℂ) ^ (-k)) +
              ∑' n : ℤ, f n x := by
          have hadd : (fun n : ℤ ↦
              (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n))) =
              fun n : ℤ ↦
                (if n = k then
                  (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) / (x + (q : ℂ) ^ (-k))
                else 0) + f n x := by
            ext n; dsimp [f]; split_ifs with hnk <;> simp [hnk]
          have hf_sum : Summable fun n : ℤ ↦ f n x := by
            refine hsum_all.of_norm_bounded fun n ↦ ?_
            dsimp [f]; split_ifs
            · simp only [norm_zero, norm_nonneg]
            · exact le_rfl
          have hsingle_sum : Summable fun n : ℤ ↦
              if n = k then (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) / (x + (q : ℂ) ^ (-k))
              else 0 := summable_of_ne_finset_zero (s := {k}) fun n hnk ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hnk)
          rw [pfSeries, hadd, hsingle_sum.tsum_add hf_sum,
            tsum_eq_single k (fun n hnk ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hnk)),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hth_fac : qThetaFn (q : ℂ) x = (x + (q : ℂ) ^ (-k)) * g₀ x := by
          have hth0 : qThetaFn (q : ℂ) (-((q : ℂ) ^ (-k))) = 0 := qThetaFn_at_neg_qpow hq0 hq1 (-k)
          have hdsl := sub_smul_dslope (qThetaFn (q : ℂ)) (-((q : ℂ) ^ (-k))) x
          rw [hth0, sub_zero, smul_eq_mul, sub_neg_eq_add] at hdsl
          exact hdsl.symm
        have hden0 : x + (q : ℂ) ^ (-k) ≠ 0 := fun h0 ↦ hxk (eq_neg_of_add_eq_zero_left h0)
        have hnopole_ex : ¬ ∃ m : ℤ, x = -((q : ℂ) ^ (-m)) := fun ⟨m, hm⟩ ↦ hnopole m hm
        rw [pfExt, dite_eq_right_of_eq_false (eq_false hnopole_ex), hsplit, mul_add]
        dsimp [G]
        rw [hth_fac, show ((x + (q : ℂ) ^ (-k)) * g₀ x) *
            ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) / (x + (q : ℂ) ^ (-k))) =
            (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * g₀ x by
          field_simp [hden0], ← hth_fac]
    exact (hG_diff.congr_of_eventuallyEq hG_eq.symm).differentiableWithinAt
  · obtain ⟨r, hr, C, hC, hbd⟩ := exists_ball_add_qpow_bound hq0 hq1 hx₀_ne
      Set.univ fun n _ h ↦ hpol ⟨n, h⟩
    let r₁ : ℝ := min r (‖x₀‖ / 2)
    have hr₁ : 0 < r₁ := lt_min hr (div_pos (norm_pos_iff.mpr hx₀_ne) two_pos)
    have hF_unif : TendstoUniformlyOn
        (fun s : Finset ℤ ↦ fun x ↦ ∑ n ∈ s,
          (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n)))
        (pfSeries q) atTop (Metric.ball x₀ r₁) := by
      refine tendstoUniformlyOn_tsum ((summable_q_tri hq0 hq1).mul_left C⁻¹) fun n x hx ↦ ?_
      have hx' : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hx
      have hCn := (hbd x hx' n trivial).1
      rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le, div_eq_mul_inv,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hCn) (zpow_pos hq0 _).le
    have hF_diff : DifferentiableOn ℂ (pfSeries q) (Metric.ball x₀ r₁) := by
      refine hF_unif.differentiableOn (Eventually.of_forall fun s ↦ ?_) Metric.isOpen_ball
      refine DifferentiableOn.fun_sum fun n _ x hx ↦ ?_
      have hx' : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hx
      have hden : x + (q : ℂ) ^ (-n) ≠ 0 := by
        intro h0; have := (hbd x hx' n trivial).1; rw [h0, norm_zero] at this; linarith
      have hg : DifferentiableAt ℂ (fun y : ℂ ↦ y + (q : ℂ) ^ (-n)) x :=
        differentiableAt_id.add_const _
      exact ((differentiableAt_const _).fun_div hg hden).differentiableWithinAt
    have hprod_diff : DifferentiableAt ℂ (fun x ↦ qThetaFn (q : ℂ) x * pfSeries q x) x₀ :=
      (hq_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx₀_ne)).mul
        (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)))
    have hG_eq : (fun x ↦ qThetaFn (q : ℂ) x * pfSeries q x) =ᶠ[𝓝 x₀] pfExt q := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr₁] with x hx
      have hx' : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hx
      have hnopole : ¬ ∃ m : ℤ, x = -((q : ℂ) ^ (-m)) := fun ⟨m, hm⟩ ↦ by
        have := (hbd x hx' m trivial).1
        rw [hm, neg_add_cancel, norm_zero] at this; linarith
      rw [pfExt, dite_eq_right_of_eq_false (eq_false hnopole)]
    exact (hprod_diff.congr_of_eventuallyEq hG_eq.symm).differentiableWithinAt

private lemma pfExt_mul_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx0 : x ≠ 0) :
    pfExt q ((q : ℂ) * x) = pfExt q x := by
  have hcont_lhs : ContinuousAt (fun t : ℂ ↦ pfExt q ((q : ℂ) * t)) x :=
    ((pfExt_differentiableOn hq0 hq1).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero (q_ne_zero hq0) hx0))).comp
      (continuousAt_const.mul continuousAt_id)
  have hcont_rhs : ContinuousAt (pfExt q) x :=
    (pfExt_differentiableOn hq0 hq1).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hx0)
  obtain ⟨r₁, hr₁, C₁, hC₁, hbd₁⟩ := exists_ball_add_qpow_bound hq0 hq1 hx0
    {n : ℤ | x ≠ -((q : ℂ) ^ (-n))} fun _ h ↦ h
  obtain ⟨r₂, hr₂, C₂, hC₂, hbd₂⟩ := exists_ball_add_qpow_bound hq0 hq1
    (mul_ne_zero (q_ne_zero hq0) hx0)
    {n : ℤ | (q : ℂ) * x ≠ -((q : ℂ) ^ (-n))} fun _ h ↦ h
  let r : ℝ := min (‖x‖ / 2) (min r₁ (r₂ / q))
  have hr : 0 < r := lt_min (div_pos (norm_pos_iff.mpr hx0) two_pos)
    (lt_min hr₁ (div_pos hr₂ hq0))
  have hev : ∀ᶠ t in 𝓝[≠] x, pfExt q ((q : ℂ) * t) = pfExt q t := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds x hr] with t ht ht_ne
    have ht_norm : t ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_ball, dist_eq_norm, h0, zero_sub, norm_neg] at ht
      linarith [min_le_left (‖x‖ / 2) (min r₁ (r₂ / q))]
    have ht1 : t ∈ Metric.ball x r₁ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht
    have ht2 : (q : ℂ) * t ∈ Metric.ball ((q : ℂ) * x) r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, ← mul_sub, norm_mul,
        Complex.norm_of_nonneg hq0.le]
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have htr : ‖t - x‖ < r₂ / q :=
        ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_lt_mul_of_pos_left htr hq0).trans_eq (mul_div_cancel₀ _ hq0.ne')
    have htp : ∀ k : ℤ, t ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
      by_cases hxk : x = -((q : ℂ) ^ k)
      · exact ht_ne (hk.trans hxk.symm)
      · have := (hbd₁ t ht1 (-k) (by simpa using hxk)).1
        rw [neg_neg, hk, neg_add_cancel, norm_zero] at this; linarith
    have hqtp : ∀ k : ℤ, (q : ℂ) * t ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
      by_cases hxk : (q : ℂ) * x = -((q : ℂ) ^ k)
      · exact ht_ne (mul_left_cancel₀ (q_ne_zero hq0) (hk.trans hxk.symm))
      · have := (hbd₂ ((q : ℂ) * t) ht2 (-k) (by simpa using hxk)).1
        rw [neg_neg, hk, neg_add_cancel, norm_zero] at this; linarith
    have hn1 : ¬ ∃ m : ℤ, t = -((q : ℂ) ^ (-m)) := fun ⟨m, hm⟩ ↦ htp (-m) hm
    have hn2 : ¬ ∃ m : ℤ, (q : ℂ) * t = -((q : ℂ) ^ (-m)) := fun ⟨m, hm⟩ ↦ hqtp (-m) hm
    rw [pfExt, dite_eq_right_of_eq_false (eq_false hn2),
      pfExt, dite_eq_right_of_eq_false (eq_false hn1),
      qThetaFn_mul_q (q_norm_lt_one hq0 hq1) (q_ne_zero hq0) ht_norm,
      pfSeries_mul_q hq0 hq1 ht_norm htp]
    calc (t⁻¹ * qThetaFn (q : ℂ) t) * (t * pfSeries q t)
        = (t⁻¹ * t) * (qThetaFn (q : ℂ) t * pfSeries q t) := by ring
      _ = qThetaFn (q : ℂ) t * pfSeries q t := by rw [inv_mul_cancel₀ ht_norm, one_mul]
  exact tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))

private lemma pfExt_zpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ)
    {x : ℂ} (hx0 : x ≠ 0) :
    pfExt q ((q : ℂ) ^ n * x) = pfExt q x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) by ring, zpow_add₀ (q_ne_zero hq0), zpow_one, mul_assoc,
      pfExt_mul_q hq0 hq1 (mul_ne_zero (zpow_ne_zero _ (q_ne_zero hq0)) hx0), ih]
  | pred k ih =>
    have hm : pfExt q ((q : ℂ) * ((q : ℂ) ^ (-(k : ℤ) - 1) * x)) =
        pfExt q ((q : ℂ) ^ (-(k : ℤ) - 1) * x) :=
      pfExt_mul_q hq0 hq1 (mul_ne_zero (zpow_ne_zero _ (q_ne_zero hq0)) hx0)
    rw [← mul_assoc, ← zpow_one_add₀ (q_ne_zero hq0),
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega, ih] at hm
    exact hm.symm

/-- Partial-fraction expansion `\eqref{PartFrac1}`: for $0 < q < 1$, $x \neq 0$, and
$x \neq -q^k$ for all $k \in \mathbb{Z}$,
$\frac{1}{\theta_q(x)} = \frac{1}{(q; q)_\infty^3} \sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{n(n-1)/2}}{x + q^{-n}}$. -/
theorem inv_qThetaFn_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    1 / qThetaFn (q : ℂ) x =
      (1 / TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) / (x + (q : ℂ) ^ (-n)) := by
  let H : ℂ → ℂ := fun w ↦ pfExt q (Complex.exp w)
  have hH_diff : Differentiable ℂ H := fun w ↦
    ((pfExt_differentiableOn hq0 hq1).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero w))).comp w
      (Complex.differentiable_exp w)
  let A : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ (Metric.ball (0 : ℂ) q)ᶜ
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right Metric.isOpen_ball.isClosed_compl
  have hA_ne0 : A ⊆ {0}ᶜ := fun z hz h0 ↦ by
    have hz2 : q ≤ ‖z‖ := by
      have := hz.2
      rwa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at this
    rw [h0, norm_zero] at hz2; linarith
  have hA_cont : ContinuousOn (pfExt q) A :=
    (pfExt_differentiableOn hq0 hq1).continuousOn.mono hA_ne0
  obtain ⟨M, hM⟩ := hA_comp.exists_bound_of_continuousOn hA_cont
  have hH_bdd : Bornology.IsBounded (Set.range H) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max M 0, fun y hy ↦ ?_⟩
    obtain ⟨w, rfl⟩ := hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hexp_pos : 0 < ‖Complex.exp w‖ := norm_pos_iff.mpr (Complex.exp_ne_zero w)
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    let n : ℤ := ⌈-Real.log ‖Complex.exp w‖ / Real.log q⌉
    have hn_lo : -Real.log ‖Complex.exp w‖ / Real.log q ≤ (n : ℝ) := Int.le_ceil _
    have hn_hi : (n : ℝ) < -Real.log ‖Complex.exp w‖ / Real.log q + 1 := Int.ceil_lt_add_one _
    have hmul_hi : (n : ℝ) * Real.log q ≤ -Real.log ‖Complex.exp w‖ := by
      have := mul_le_mul_of_nonpos_right hn_lo hlogq_neg.le
      rwa [div_mul_cancel₀ _ hlogq_neg.ne] at this
    have hmul_lo : Real.log q - Real.log ‖Complex.exp w‖ < (n : ℝ) * Real.log q := by
      have := mul_lt_mul_of_neg_right hn_hi hlogq_neg
      rw [add_mul, one_mul, div_mul_cancel₀ _ hlogq_neg.ne] at this
      linarith
    have hnorm_in : ‖(q : ℂ) ^ n * Complex.exp w‖ = q ^ n * ‖Complex.exp w‖ := by
      rw [norm_mul, ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le]
    have hq_exp : q ^ n * ‖Complex.exp w‖ =
        Real.exp ((n : ℝ) * Real.log q + Real.log ‖Complex.exp w‖) := by
      rw [Real.exp_add, Real.exp_log hexp_pos, ← Real.rpow_intCast q n,
        Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]
    have hmemA : (q : ℂ) ^ n * Complex.exp w ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hnorm_in, hq_exp, Real.exp_le_one_iff]
        linarith
      · rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, hnorm_in, hq_exp]
        calc q = Real.exp (Real.log q) := (Real.exp_log hq0).symm
          _ ≤ Real.exp ((n : ℝ) * Real.log q + Real.log ‖Complex.exp w‖) :=
            Real.exp_le_exp.mpr (by linarith)
    have hEq : H w = pfExt q ((q : ℂ) ^ n * Complex.exp w) :=
      (pfExt_zpow_mul hq0 hq1 n (Complex.exp_ne_zero w)).symm
    rw [hEq]
    exact (hM _ hmemA).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ := hH_diff.exists_const_forall_eq_of_bounded hH_bdd
  have hc_val : c = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 := by
    have hpi := (hc (Real.pi * Complex.I)).symm
    dsimp [H] at hpi
    rw [Complex.exp_pi_mul_I] at hpi
    have h0 := pfExt_at_pole hq0 hq1 0
    norm_num at h0
    rw [h0, qThetaFn_deriv_neg_one hq0 hq1] at hpi
    exact hpi
  have hlogx : pfExt q x = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 := by
    have := hc (Complex.log x)
    dsimp [H] at this
    rwa [Complex.exp_log hx0, hc_val] at this
  have hnopole : ¬ ∃ k : ℤ, x = -((q : ℂ) ^ (-k)) := fun ⟨k, hk⟩ ↦ hx (-k) hk
  rw [pfExt, dite_eq_right_of_eq_false (eq_false hnopole)] at hlogx
  have hth_ne : qThetaFn (q : ℂ) x ≠ 0 := qThetaFn_ne_zero (q_norm_lt_one hq0 hq1) hx0 hx
  rw [← pfSeries]
  field_simp [hth_ne, pow_ne_zero 3 (qPochhammerInf_self_ne_zero hq0 hq1)]
  rw [hlogx, div_self (pow_ne_zero 3 (qPochhammerInf_self_ne_zero hq0 hq1))]

private lemma summable_q_tri_mul_rpow {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    Summable fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * r ^ n := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hq0 (by positivity : 0 < r + r⁻¹ + 1)) hq1
  have hK1 : q ^ K * r ≤ q := by
    have h2 : q ^ K * (r + r⁻¹ + 1) < q := (lt_div_iff₀ (by positivity)).mp hK
    nlinarith [pow_pos hq0 K, inv_pos.mpr hr]
  have hK2 : q ^ K * r⁻¹ ≤ q := by
    have h2 : q ^ K * (r + r⁻¹ + 1) < q := (lt_div_iff₀ (by positivity)).mp hK
    nlinarith [pow_pos hq0 K]
  let N : ℕ := 2 * K + 2
  have hgeom : Summable fun m : ℕ ↦ q ^ m := summable_geometric_of_lt_one hq0.le hq1
  have hpos : Summable fun n : ℕ ↦ q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * r ^ (n : ℤ) := by
    rw [← summable_nat_add_iff N]
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hexp : (K : ℤ) * ((m + N : ℕ) : ℤ) ≤
        ((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) - 1) / 2 := by
      have hdiv : 2 * (((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) - 1) / 2) =
          ((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) - 1) := by
        obtain ⟨a, ha⟩ := Int.even_mul_pred_self ((m + N : ℕ) : ℤ); omega
      have hmul : 2 * ((K : ℤ) * ((m + N : ℕ) : ℤ)) ≤
          ((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) - 1) := by
        have hle : 2 * (K : ℤ) ≤ ((m + N : ℕ) : ℤ) - 1 := by dsimp [N]; omega
        nlinarith
      linarith
    calc q ^ (((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) - 1) / 2) * r ^ ((m + N : ℕ) : ℤ)
        ≤ q ^ ((K : ℤ) * ((m + N : ℕ) : ℤ)) * r ^ (m + N) := by
          rw [zpow_natCast]
          exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp)
            (pow_nonneg hr.le _)
      _ = (q ^ K * r) ^ (m + N) := by rw [zpow_mul, zpow_natCast, zpow_natCast, mul_pow]
      _ ≤ q ^ (m + N) := pow_le_pow_left₀ (by positivity) hK1 _
      _ ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right m N)
  have hneg : Summable fun n : ℕ ↦ q ^ ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) * r ^ (-(n : ℤ)) := by
    rw [← summable_nat_add_iff N]
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hexp : (K : ℤ) * ((m + N : ℕ) : ℤ) ≤
        (-((m + N : ℕ) : ℤ)) * (-((m + N : ℕ) : ℤ) - 1) / 2 := by
      have hdiv : 2 * ((-((m + N : ℕ) : ℤ)) * (-((m + N : ℕ) : ℤ) - 1) / 2) =
          (-((m + N : ℕ) : ℤ)) * (-((m + N : ℕ) : ℤ) - 1) := by
        obtain ⟨a, ha⟩ := Int.even_mul_pred_self (-((m + N : ℕ) : ℤ)); omega
      have heq : (-((m + N : ℕ) : ℤ)) * (-((m + N : ℕ) : ℤ) - 1) =
          ((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) + 1) := by ring
      have hmul : 2 * ((K : ℤ) * ((m + N : ℕ) : ℤ)) ≤
          ((m + N : ℕ) : ℤ) * (((m + N : ℕ) : ℤ) + 1) := by
        have hle : 2 * (K : ℤ) ≤ ((m + N : ℕ) : ℤ) + 1 := by dsimp [N]; omega
        nlinarith
      linarith
    calc q ^ ((-((m + N : ℕ) : ℤ)) * (-((m + N : ℕ) : ℤ) - 1) / 2) * r ^ (-((m + N : ℕ) : ℤ))
        ≤ q ^ ((K : ℤ) * ((m + N : ℕ) : ℤ)) * (r⁻¹) ^ (m + N) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp)
            (pow_nonneg (inv_nonneg.mpr hr.le) _)
      _ = (q ^ K * r⁻¹) ^ (m + N) := by rw [zpow_mul, zpow_natCast, zpow_natCast, mul_pow]
      _ ≤ q ^ (m + N) := pow_le_pow_left₀ (by positivity) hK2 _
      _ ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right m N)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma summable_q_tri_mul_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℤ) :
    Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ r) ^ m := by
  refine ((summable_q_tri_mul_rpow hq0 hq1 (zpow_pos hq0 r)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_).of_norm
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, norm_zpow,
    Complex.norm_of_nonneg (zpow_pos hq0 _).le, Complex.norm_of_nonneg (zpow_pos hq0 _).le]

private lemma tsum_qThetaFn_pole_moment_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℤ) :
    ∑' m : ℤ, (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ r) ^ m = 0 := by
  have h := (qThetaFn_eq_tsum (q_norm_lt_one hq0 hq1)
    (neg_ne_zero.mpr (zpow_ne_zero r (q_ne_zero hq0)))).symm
  rw [qThetaFn_at_neg_qpow hq0 hq1 r] at h
  convert h using 1
  refine tsum_congr fun m ↦ ?_
  rw [← neg_one_mul ((q : ℂ) ^ r), mul_zpow]
  ring

private lemma pfSeries_mul_zpow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y : ℂ}
    (hy0 : y ≠ 0) (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k)) (n : ℤ) :
    y ^ n * pfSeries q y =
      ∑' m : ℤ, (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
        (-((q : ℂ) ^ (-m))) ^ n / (y + (q : ℂ) ^ (-m)) := by
  have hsum_y := summable_inv_qThetaFn_term hq0 hq1 hy0 hy
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero hq0
  have hfact : ∃ (N : ℕ) (c : ℕ → ℂ) (r : ℕ → ℤ), ∀ m : ℤ,
      (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
        (y ^ n - (-((q : ℂ) ^ (-m))) ^ n) / (y + (q : ℂ) ^ (-m)) =
        ∑ j ∈ Finset.range N,
          c j * ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ r j) ^ m) := by
    cases n with
    | ofNat k =>
      refine ⟨k, fun j ↦ (-1 : ℂ) ^ (k - 1 - j) * y ^ j, fun j ↦ -((k - 1 - j : ℕ) : ℤ),
        fun m ↦ ?_⟩
      have hden : y + (q : ℂ) ^ (-m) ≠ 0 := fun h ↦ hy (-m) (eq_neg_of_add_eq_zero_left h)
      have hgeom := geom_sum₂_mul y (-((q : ℂ) ^ (-m))) k
      rw [sub_neg_eq_add] at hgeom
      change (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
          (y ^ k - (-((q : ℂ) ^ (-m))) ^ k) / (y + (q : ℂ) ^ (-m)) = _
      rw [← hgeom]
      have hsimp : (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
          ((∑ i ∈ Finset.range k, y ^ i * (-((q : ℂ) ^ (-m))) ^ (k - 1 - i)) *
            (y + (q : ℂ) ^ (-m))) / (y + (q : ℂ) ^ (-m)) =
          (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
            ∑ i ∈ Finset.range k, y ^ i * (-((q : ℂ) ^ (-m))) ^ (k - 1 - i) := by
        field_simp [hden]
      rw [hsimp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : (-((q : ℂ) ^ (-m))) ^ (k - 1 - j) =
          (-1 : ℂ) ^ (k - 1 - j) * ((q : ℂ) ^ (-((k - 1 - j : ℕ) : ℤ))) ^ m := by
        rw [← neg_one_mul ((q : ℂ) ^ (-m)), mul_pow]
        congr 1
        rw [← zpow_natCast ((q : ℂ) ^ (-m)), ← zpow_mul, ← zpow_mul]
        congr 1; ring
      rw [h1]; ring
    | negSucc k =>
      refine ⟨k + 1, fun j ↦ -((-1 : ℂ) ^ (j + 1) * y ^ (-(k + 1 - j : ℤ))),
        fun j ↦ ((j + 1 : ℕ) : ℤ), fun m ↦ ?_⟩
      have hden : y + (q : ℂ) ^ (-m) ≠ 0 := fun h ↦ hy (-m) (eq_neg_of_add_eq_zero_left h)
      have ha_ne : (-((q : ℂ) ^ (-m))) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)
      change (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
          ((y ^ (k + 1))⁻¹ - ((-((q : ℂ) ^ (-m))) ^ (k + 1))⁻¹) / (y + (q : ℂ) ^ (-m)) = _
      have hdiff_inv : (y ^ (k + 1))⁻¹ - ((-((q : ℂ) ^ (-m))) ^ (k + 1))⁻¹ =
          -(((y ^ (k + 1) - (-((q : ℂ) ^ (-m))) ^ (k + 1)) /
            (y ^ (k + 1) * (-((q : ℂ) ^ (-m))) ^ (k + 1)))) := by
        field_simp [pow_ne_zero (k + 1) hy0, pow_ne_zero (k + 1) ha_ne]; ring
      have hgeom := geom_sum₂_mul y (-((q : ℂ) ^ (-m))) (k + 1)
      rw [sub_neg_eq_add] at hgeom
      rw [hdiff_inv, ← hgeom]
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_neg, neg_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow_y : y ^ j / y ^ (k + 1) = y ^ (-(k + 1 - j : ℤ)) := by
        rw [show (-(k + 1 - j : ℤ)) = (j : ℤ) - (k + 1 : ℕ) by omega,
          zpow_sub₀ hy0, zpow_natCast, zpow_natCast]
      have hpow_a : (-((q : ℂ) ^ (-m))) ^ (k + 1 - 1 - j) / (-((q : ℂ) ^ (-m))) ^ (k + 1) =
          (-1 : ℂ) ^ (j + 1) * ((q : ℂ) ^ ((j + 1 : ℕ) : ℤ)) ^ m := by
        have hexp : (-((q : ℂ) ^ (-m))) ^ (k + 1 - 1 - j) / (-((q : ℂ) ^ (-m))) ^ (k + 1) =
            (-((q : ℂ) ^ (-m))) ^ (-(j + 1 : ℤ)) := by
          rw [show (-(j + 1 : ℤ)) = ((k + 1 - 1 - j : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) by omega,
            zpow_sub₀ ha_ne, zpow_natCast, zpow_natCast]
        rw [hexp, ← neg_one_mul ((q : ℂ) ^ (-m)), mul_zpow, ← zpow_mul, ← zpow_mul]
        have hsign : (-1 : ℂ) ^ (-(j + 1 : ℤ)) = (-1 : ℂ) ^ (j + 1) := by
          rw [show (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          rcases neg_one_pow_eq_or ℂ (j + 1) with h | h <;> simp [h]
        rw [hsign]; congr 2; rw [mul_comm]; push_cast; ring
      calc -((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
            (y ^ j * (-((q : ℂ) ^ (-m))) ^ (k + 1 - 1 - j) * (y + (q : ℂ) ^ (-m)) *
              (y ^ (k + 1) * (-((q : ℂ) ^ (-m))) ^ (k + 1))⁻¹) * (y + (q : ℂ) ^ (-m))⁻¹)
          = -((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
              ((y ^ j / y ^ (k + 1)) *
                ((-((q : ℂ) ^ (-m))) ^ (k + 1 - 1 - j) / (-((q : ℂ) ^ (-m))) ^ (k + 1)))) := by
            field_simp [hden, pow_ne_zero (k + 1) hy0, pow_ne_zero (k + 1) ha_ne]
        _ = (-((-1 : ℂ) ^ (j + 1) * y ^ (-(k + 1 - j : ℤ)))) *
              ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
                ((q : ℂ) ^ ((j + 1 : ℕ) : ℤ)) ^ m) := by
            rw [hpow_y, hpow_a]; ring
        _ = -(((-1 : ℂ) ^ (j + 1) * y ^ (-(k + 1 - j : ℤ))) *
              ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
                ((q : ℂ) ^ ((j + 1 : ℕ) : ℤ)) ^ m)) := by ring
  obtain ⟨N, c, r, hfact⟩ := hfact
  have hsum_diff : Summable fun m : ℤ ↦
      (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
        (y ^ n - (-((q : ℂ) ^ (-m))) ^ n) / (y + (q : ℂ) ^ (-m)) := by
    simp_rw [hfact]; exact summable_sum fun j _ ↦ (summable_q_tri_mul_zpow hq0 hq1 (r j)).mul_left _
  have hsum_n : Summable fun m : ℤ ↦
      (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
        (-((q : ℂ) ^ (-m))) ^ n / (y + (q : ℂ) ^ (-m)) := by
    have heq : (fun m : ℤ ↦
        (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
          (-((q : ℂ) ^ (-m))) ^ n / (y + (q : ℂ) ^ (-m))) =
        fun m ↦ y ^ n * ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) / (y + (q : ℂ) ^ (-m))) -
          (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
            (y ^ n - (-((q : ℂ) ^ (-m))) ^ n) / (y + (q : ℂ) ^ (-m)) := by ext m; ring
    rw [heq]; exact (hsum_y.mul_left _).sub hsum_diff
  have hzero : ∑' m : ℤ,
      (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
        (y ^ n - (-((q : ℂ) ^ (-m))) ^ n) / (y + (q : ℂ) ^ (-m)) = 0 := by
    simp_rw [hfact]
    rw [Summable.tsum_finsetSum fun j _ ↦ (summable_q_tri_mul_zpow hq0 hq1 (r j)).mul_left _]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [tsum_mul_left, tsum_qThetaFn_pole_moment_zero hq0 hq1, mul_zero]
  have hsub : y ^ n * pfSeries q y -
      ∑' m : ℤ, (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) *
        (-((q : ℂ) ^ (-m))) ^ n / (y + (q : ℂ) ^ (-m)) = 0 := by
    dsimp [pfSeries]
    rw [← tsum_mul_left, ← (hsum_y.mul_left _).tsum_sub hsum_n]
    convert hzero using 2 with m
    ext m; ring
  exact sub_eq_zero.mp hsub

/-- Summability of each side in `\eqref{PartFrac1a}`. -/
theorem summable_inv_add_mul_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k)) :
    Summable fun n : ℤ ↦ 1 / ((x + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (y * (q : ℂ) ^ n)) := by
  obtain ⟨r, hr, C, hC, hbd⟩ :=
    exists_ball_add_qpow_bound hq0 hq1 hx0 Set.univ fun n _ ↦ hx (-n)
  have hth_ne : qThetaFn (q : ℂ) y ≠ 0 := qThetaFn_ne_zero (q_norm_lt_one hq0 hq1) hy0 hy
  have hterm : (fun n : ℤ ↦ 1 / ((x + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (y * (q : ℂ) ^ n))) =
      fun n : ℤ ↦ (qThetaFn (q : ℂ) y)⁻¹ *
        ((q : ℂ) ^ (n * (n - 1) / 2) * y ^ n / (x + (q : ℂ) ^ (-n))) := by
    ext n
    rw [mul_comm y ((q : ℂ) ^ n), qThetaFn_qpow_mul (q_norm_lt_one hq0 hq1) (q_ne_zero hq0) n hy0,
      zpow_neg (q : ℂ) (n * (n - 1) / 2), zpow_neg y n]
    field_simp [hth_ne, zpow_ne_zero (n * (n - 1) / 2) (q_ne_zero hq0), zpow_ne_zero n hy0]
  rw [hterm]
  refine Summable.mul_left _ ?_
  have hsum_num := (summable_q_tri_mul_rpow hq0 hq1 (norm_pos_iff.mpr hy0)).mul_left C⁻¹
  refine hsum_num.of_norm_bounded fun n ↦ ?_
  have hCn := (hbd x (Metric.mem_ball_self hr) n trivial).1
  rw [norm_div, norm_mul, ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le,
    norm_zpow, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hCn) (by positivity)

/-- Symmetry partial-fraction identity `\eqref{PartFrac1a}`:
$\sum_{n \in \mathbb{Z}} \frac{1}{(x + q^{-n})\theta_q(y q^n)} =
\sum_{n \in \mathbb{Z}} \frac{1}{(y + q^{-n})\theta_q(x q^n)}$. -/
theorem tsum_inv_add_mul_qThetaFn_symm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k)) :
    (∑' n : ℤ, 1 / ((x + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (y * (q : ℂ) ^ n))) =
      ∑' n : ℤ, 1 / ((y + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (x * (q : ℂ) ^ n)) := by
  let F : ℤ × ℤ → ℂ := fun nm ↦
    (-1 : ℂ) ^ (nm.1 + nm.2) *
      (q : ℂ) ^ (nm.1 * (nm.1 - 1) / 2 + nm.2 * (nm.2 - 1) / 2 - nm.1 * nm.2) /
      ((x + (q : ℂ) ^ (-nm.1)) * (y + (q : ℂ) ^ (-nm.2)))
  obtain ⟨rx, hrx, Cx, hCx, hbdx⟩ :=
    exists_ball_add_qpow_bound hq0 hq1 hx0 Set.univ fun n _ ↦ hx (-n)
  obtain ⟨ry, hry, Cy, hCy, hbdy⟩ :=
    exists_ball_add_qpow_bound hq0 hq1 hy0 Set.univ fun n _ ↦ hy (-n)
  have hF_sum : Summable F := by
    let s : ℝ := Real.sqrt q
    have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
    have hs1 : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq0.le hq1
    have hs_int : Summable fun n : ℤ ↦ s ^ n.natAbs := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨by simpa using summable_geometric_of_lt_one hs0.le hs1,
        (summable_geometric_of_lt_one hs0.le hs1).congr fun n ↦ by simp [Int.natAbs_neg]⟩
    have hprod_sum : Summable fun nm : ℤ × ℤ ↦
        (Cx⁻¹ * Cy⁻¹) * (s ^ nm.1.natAbs * s ^ nm.2.natAbs) :=
      (hs_int.mul_of_nonneg hs_int (fun _ ↦ pow_nonneg hs0.le _)
        (fun _ ↦ pow_nonneg hs0.le _)).mul_left _
    refine hprod_sum.of_norm_bounded fun ⟨n, m⟩ ↦ ?_
    have hxn : Cx * q ^ (-max n 0) ≤ ‖x + (q : ℂ) ^ (-n)‖ := by
      rcases le_or_gt 0 n with hn | hn
      · rw [max_eq_left hn]; exact (hbdx x (Metric.mem_ball_self hrx) n trivial).2 hn
      · rw [max_eq_right hn.le, neg_zero, zpow_zero, mul_one]
        exact (hbdx x (Metric.mem_ball_self hrx) n trivial).1
    have hym : Cy * q ^ (-max m 0) ≤ ‖y + (q : ℂ) ^ (-m)‖ := by
      rcases le_or_gt 0 m with hm | hm
      · rw [max_eq_left hm]; exact (hbdy y (Metric.mem_ball_self hry) m trivial).2 hm
      · rw [max_eq_right hm.le, neg_zero, zpow_zero, mul_one]
        exact (hbdy y (Metric.mem_ball_self hry) m trivial).1
    have hinv_x : ‖x + (q : ℂ) ^ (-n)‖⁻¹ ≤ Cx⁻¹ * q ^ (max n 0) := by
      calc ‖x + (q : ℂ) ^ (-n)‖⁻¹ ≤ (Cx * q ^ (-max n 0))⁻¹ :=
            inv_anti₀ (mul_pos hCx (zpow_pos hq0 _)) hxn
        _ = Cx⁻¹ * q ^ (max n 0) := by rw [mul_inv, zpow_neg, inv_inv]
    have hinv_y : ‖y + (q : ℂ) ^ (-m)‖⁻¹ ≤ Cy⁻¹ * q ^ (max m 0) := by
      calc ‖y + (q : ℂ) ^ (-m)‖⁻¹ ≤ (Cy * q ^ (-max m 0))⁻¹ :=
            inv_anti₀ (mul_pos hCy (zpow_pos hq0 _)) hym
        _ = Cy⁻¹ * q ^ (max m 0) := by rw [mul_inv, zpow_neg, inv_inv]
    have hE_ge : (n.natAbs : ℤ) + (m.natAbs : ℤ) ≤
        2 * (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m + max n 0 + max m 0) := by
      have hn2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        obtain ⟨a, ha⟩ := Int.even_mul_pred_self n; omega
      have hm2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
        obtain ⟨a, ha⟩ := Int.even_mul_pred_self m; omega
      have hn_abs : (n.natAbs : ℤ) = 2 * max n 0 - n := by
        rcases le_or_gt 0 n with hn | hn
        · rw [max_eq_left hn, Int.natAbs_of_nonneg hn]; omega
        · rw [max_eq_right hn.le, Int.ofNat_natAbs_of_nonpos hn.le]; omega
      have hm_abs : (m.natAbs : ℤ) = 2 * max m 0 - m := by
        rcases le_or_gt 0 m with hm | hm
        · rw [max_eq_left hm, Int.natAbs_of_nonneg hm]; omega
        · rw [max_eq_right hm.le, Int.ofNat_natAbs_of_nonpos hm.le]; omega
      have hsq : 0 ≤ (n - m) ^ 2 := sq_nonneg (n - m)
      nlinarith
    have hs_pow : q ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m + max n 0 + max m 0) ≤
        s ^ n.natAbs * s ^ m.natAbs := by
      have hsq : q = s ^ (2 : ℤ) := by norm_cast; exact (Real.sq_sqrt hq0.le).symm
      calc q ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m + max n 0 + max m 0)
          = s ^ (2 * (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m + max n 0 + max m 0)) := by
            conv_lhs => rw [hsq, ← zpow_mul]
        _ ≤ s ^ ((n.natAbs : ℤ) + (m.natAbs : ℤ)) :=
            zpow_le_zpow_right_of_le_one₀ hs0 hs1.le hE_ge
        _ = s ^ n.natAbs * s ^ m.natAbs := by
            rw [zpow_add₀ hs0.ne', zpow_natCast, zpow_natCast]
    dsimp [F]
    rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      ← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_pos hq0 _).le, div_eq_mul_inv, mul_inv]
    calc q ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m) *
          (‖x + (q : ℂ) ^ (-n)‖⁻¹ * ‖y + (q : ℂ) ^ (-m)‖⁻¹)
        ≤ q ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m) *
            ((Cx⁻¹ * q ^ (max n 0)) * (Cy⁻¹ * q ^ (max m 0))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hinv_x hinv_y (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            (zpow_pos hq0 _).le
      _ = (Cx⁻¹ * Cy⁻¹) *
            q ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m + max n 0 + max m 0) := by
          rw [zpow_add₀ hq0.ne', zpow_add₀ hq0.ne']; ring
      _ ≤ (Cx⁻¹ * Cy⁻¹) * (s ^ n.natAbs * s ^ m.natAbs) :=
          mul_le_mul_of_nonneg_left hs_pow (by positivity)
  have hlhs_eq : ∀ u v : ℂ, (hu0 : u ≠ 0) → (hv0 : v ≠ 0) →
      (hu : ∀ k : ℤ, u ≠ -((q : ℂ) ^ k)) → (hv : ∀ k : ℤ, v ≠ -((q : ℂ) ^ k)) →
      (∑' n : ℤ, 1 / ((u + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (v * (q : ℂ) ^ n))) =
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3)⁻¹ *
          ∑' n : ℤ, ∑' m : ℤ,
            (-1 : ℂ) ^ (n + m) * (q : ℂ) ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m) /
              ((u + (q : ℂ) ^ (-n)) * (v + (q : ℂ) ^ (-m))) := fun u v hu0 hv0 hu hv ↦ by
    have hq_ne := q_ne_zero hq0
    have h1 : ∀ n : ℤ,
        1 / ((u + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (v * (q : ℂ) ^ n)) =
          (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3)⁻¹ *
            ∑' m : ℤ, (-1 : ℂ) ^ (n + m) *
              (q : ℂ) ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m) /
                ((u + (q : ℂ) ^ (-n)) * (v + (q : ℂ) ^ (-m))) := fun n ↦ by
      have hth := qThetaFn_qpow_mul (q_norm_lt_one hq0 hq1) hq_ne n hv0
      rw [mul_comm ((q : ℂ) ^ n) v] at hth
      have hpf := inv_qThetaFn_eq_tsum hq0 hq1 hv0 hv
      rw [one_div, one_div, ← pfSeries] at hpf
      have hmul := pfSeries_mul_zpow_eq hq0 hq1 hv0 hv n
      have hterm1 : 1 / ((u + (q : ℂ) ^ (-n)) * qThetaFn (q : ℂ) (v * (q : ℂ) ^ n)) =
          ((q : ℂ) ^ (n * (n - 1) / 2) / (u + (q : ℂ) ^ (-n))) *
            (v ^ n * (qThetaFn (q : ℂ) v)⁻¹) := by
        rw [hth, zpow_neg v n, zpow_neg (q : ℂ) (n * (n - 1) / 2)]
        have hth_ne := qThetaFn_ne_zero (q_norm_lt_one hq0 hq1) hv0 hv
        have hden : u + (q : ℂ) ^ (-n) ≠ 0 := fun h ↦ hu (-n) (eq_neg_of_add_eq_zero_left h)
        field_simp [hth_ne, hden, zpow_ne_zero (n * (n - 1) / 2) hq_ne, zpow_ne_zero n hv0]
      rw [hterm1, hpf,
        show (q : ℂ) ^ (n * (n - 1) / 2) / (u + (q : ℂ) ^ (-n)) *
            (v ^ n * ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3)⁻¹ * pfSeries q v)) =
          (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3)⁻¹ *
            ((q : ℂ) ^ (n * (n - 1) / 2) / (u + (q : ℂ) ^ (-n)) * (v ^ n * pfSeries q v)) by
          ring,
        hmul, ← tsum_mul_left]
      refine congrArg _ (tsum_congr fun m ↦ ?_)
      have hpow_neg : (-((q : ℂ) ^ (-m))) ^ n = (-1 : ℂ) ^ n * (q : ℂ) ^ (-n * m) := by
        rw [← neg_one_mul ((q : ℂ) ^ (-m)), mul_zpow, ← zpow_mul]; congr 2; ring
      have hpow_add : (q : ℂ) ^ (n * (n - 1) / 2 + m * (m - 1) / 2 - n * m) =
          (q : ℂ) ^ (n * (n - 1) / 2) * (q : ℂ) ^ (m * (m - 1) / 2) * (q : ℂ) ^ (-n * m) := by
        rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]; congr 1; ring
      rw [hpow_neg, hpow_add, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simp_rw [h1, tsum_mul_left]
  rw [hlhs_eq x y hx0 hy0 hx hy, hlhs_eq y x hy0 hx0 hy hx]
  congr 1
  have hcomm := (hF_sum.tsum_comm'
    (fun n ↦ hF_sum.prod_factor n)
    (fun m ↦ hF_sum.prod_symm.prod_factor m)).symm
  refine hcomm.trans (tsum_congr fun m ↦ tsum_congr fun n ↦ ?_)
  dsimp [F]; rw [add_comm m n, mul_comm m n, add_comm (m * (m - 1) / 2), mul_comm (y + _)]

/-- Unit-sum identity for `1 / θ_q(μ q^m)` (main text line 716): for $0 < q < 1$, $\mu \neq 0$,
and $\mu \neq -q^k$ for all $k \in \mathbb{Z}$,
$\sum_{m \in \mathbb{Z}} \frac{1}{\theta_q(\mu q^m)} = 1$. -/
theorem tsum_inv_qThetaFn_qpow_eq_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {μ : ℂ}
    (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ -((q : ℂ) ^ k)) :
    ∑' m : ℤ, 1 / qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m) = 1 := by
  have hth_ne : qThetaFn (q : ℂ) μ ≠ 0 := qThetaFn_ne_zero (q_norm_lt_one hq0 hq1) hμ0 hμ
  have hterm : (fun m : ℤ ↦ 1 / qThetaFn (q : ℂ) (μ * (q : ℂ) ^ m)) =
      fun m : ℤ ↦ (q : ℂ) ^ (m * (m - 1) / 2) * μ ^ m * (qThetaFn (q : ℂ) μ)⁻¹ := by
    ext m
    rw [mul_comm μ ((q : ℂ) ^ m),
      qThetaFn_qpow_mul (q_norm_lt_one hq0 hq1) (q_ne_zero hq0) m hμ0,
      zpow_neg μ m, zpow_neg (q : ℂ) (m * (m - 1) / 2)]
    field_simp [hth_ne, zpow_ne_zero (m * (m - 1) / 2) (q_ne_zero hq0), zpow_ne_zero m hμ0]
  rw [hterm, tsum_mul_right, ← qThetaFn_eq_tsum (q_norm_lt_one hq0 hq1) hμ0,
    mul_inv_cancel₀ hth_ne]

/-- Bilateral Lambert partial-fraction expansion `\eqref{PartFrac2}`: for $0 < q < 1$,
$q < \lVert a \rVert < 1$, $x \neq 0$, and $x \neq -q^k$ for all $k \in \mathbb{Z}$,
$\frac{\theta_q(ax)}{\theta_q(x)} = \frac{\theta_q(-a)}{(q; q)_\infty^3}
\sum_{n \in \mathbb{Z}} \frac{a^n}{1 + x q^n}$. -/
theorem qThetaFn_mul_div_qThetaFn_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a x : ℂ}
    (hqa : q < ‖a‖) (ha1 : ‖a‖ < 1) (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    qThetaFn (q : ℂ) (a * x) / qThetaFn (q : ℂ) x =
      (qThetaFn (q : ℂ) (-a) / TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3) *
        ∑' n : ℤ, a ^ n / (1 + x * (q : ℂ) ^ n) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq0 hq1
  have hqa' : ‖(q : ℂ)‖ < ‖a‖ := by rwa [Complex.norm_of_nonneg hq0.le]
  have h1x : ∀ n : ℤ, 1 - (-x) * (q : ℂ) ^ n ≠ 0 := fun n h ↦ by
    have h1 : (-x) * (q : ℂ) ^ n = 1 := (sub_eq_zero.mp h).symm
    have h2 : x = -((q : ℂ) ^ (-n)) := by
      rw [zpow_neg]
      have hq_ne : (q : ℂ) ^ n ≠ 0 := zpow_ne_zero n (q_ne_zero hq0)
      calc x = -(-x * (q : ℂ) ^ n * ((q : ℂ) ^ n)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ hq_ne, mul_one, neg_neg]
        _ = -(((q : ℂ) ^ n)⁻¹) := by rw [h1, one_mul]
    exact hx (-n) h2
  have hlam := QCalculus.tsum_bilateral_lambert (a := -x) (q := (q : ℂ)) (z := a)
    (q_ne_zero hq0) hqa' ha1 (neg_ne_zero.mpr hx0) h1x
  simp only [neg_mul, sub_neg_eq_add] at hlam
  have hqdiv_neg : (q : ℂ) / (-x) = -((q : ℂ) * x⁻¹) := by ring
  have hqdiv_ax : (q : ℂ) / (-(x * a)) = -((q : ℂ) * (a * x)⁻¹) := by ring
  have hqdiv_a : (q : ℂ) / a = (q : ℂ) * a⁻¹ := by ring
  have h_a_ne : TauCeti.qPochhammerInf a (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm ha1
  have h_qa_ne : TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm (by
      rw [norm_div, Complex.norm_of_nonneg hq0.le]
      exact (div_lt_one (hq0.trans hqa)).mpr hqa)
  have h_x_ne : TauCeti.qPochhammerInf (-x) (q : ℂ) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ ?_
    have := h1x (k : ℤ)
    rw [neg_mul, sub_neg_eq_add, zpow_natCast] at this
    exact this (by linear_combination -hk)
  have h_qx_ne : TauCeti.qPochhammerInf ((q : ℂ) / (-x)) (q : ℂ) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ ?_
    have := h1x (-(k + 1 : ℕ))
    rw [neg_mul, sub_neg_eq_add, zpow_neg, zpow_natCast] at this
    apply this
    have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero hq0
    have hpow : (q : ℂ) ^ (k + 1) = (q : ℂ) * (q : ℂ) ^ k := pow_succ' (q : ℂ) k
    rw [hpow]
    field_simp [hx0, hq_ne] at hk ⊢
    linear_combination -hk
  have h_q_ne := qPochhammerInf_self_ne_zero hq0 hq1
  rw [hqdiv_neg, hqdiv_ax] at hlam
  rw [hlam, qThetaFn_def, qThetaFn_def, qThetaFn_def, neg_neg,
    TauCeti.qTheta_eq_qPochhammerInf_mul hqnorm (-(a * x)),
    TauCeti.qTheta_eq_qPochhammerInf_mul hqnorm (-x),
    TauCeti.qTheta_eq_qPochhammerInf_mul hqnorm a,
    show (q : ℂ) * (-(a * x))⁻¹ = -((q : ℂ) * (a * x)⁻¹) by ring,
    show (q : ℂ) * (-x)⁻¹ = -((q : ℂ) * x⁻¹) by ring,
    ← hqdiv_a, mul_comm a x]
  field_simp [h_q_ne, h_a_ne, h_qa_ne, h_x_ne, h_qx_ne]

end PartialFractionsCore

end Papers.arxiv_2611_12688




