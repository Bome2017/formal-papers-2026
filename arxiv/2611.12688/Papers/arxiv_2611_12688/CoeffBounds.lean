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


public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Papers.arxiv_2611_12688.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General-to-Canonical Reduction and Appendix B Coefficient Bounds

This module formalizes §3 and Appendix B of `arXiv:2611.12688v1`
("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis).

## Main declarations

* `general_balance_periodic_eq`, `general_to_canonical_iff`, `general_to_canonical_coeff_series`:
  reduction of the general equation $x w(x q^{-2}) + f(x) w(x q^{-1}) - g(x) w(x) = 0$
  ($f_0 g_0 \ne 0$) to canonical form with $a_0 = b_0 = 1$.
* `norm_cCoeff_le`, `norm_cCoeff_le_complex`, `norm_dCoeff_le`, `norm_dCoeff_succ_le`:
  explicit $q$-Pochhammer majorant bounds on $c_n$ and $d_n$.
* `summable_norm_dCoeff_mul_pow`, `summable_dCoeff_mul_pow`, `norm_uSol_le`,
  `hasFPowerSeriesOnBall_uSol`, `analyticOnNhd_uSol`, `analyticAt_uSol`, `differentiableOn_uSol`:
  analyticity and growth bound of $u(z) = \sum_{n=0}^\infty d_n z^n$ on $|z| < (C q^2)^{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2611.12688v1`):
  - §3: `general_balance_periodic_eq`, `general_to_canonical_iff`,
    `general_to_canonical_coeff_series`.
  - Appendix B (`\label{AppLemma}`, Lemmas `\ref{lemmacn}`, `\ref{lemmadn}`):
    `norm_cCoeff_le`, `norm_dCoeff_le`, `summable_dCoeff_mul_pow`, `norm_uSol_le`,
    `analyticAt_uSol`, `differentiableOn_uSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology


section GeneralReduction

theorem complex_log_mul_of_pos {x : ℂ} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    Complex.log (x * (r : ℂ)) = Complex.log x + (Real.log r : ℂ) := by
  apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact Real.log_mul (norm_ne_zero_iff.mpr hx) hr.ne'
  · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [mul_comm x (r : ℂ), Complex.arg_real_mul x hr]

private lemma complex_log_div_of_pos {x : ℂ} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    Complex.log (x / (r : ℂ)) = Complex.log x - (Real.log r : ℂ) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, complex_log_mul_of_pos hx (inv_pos.mpr hr),
    Real.log_inv, Complex.ofReal_neg, sub_eq_add_neg]

private lemma cpow_log_div_log_mul_inv {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    c ^ (Complex.log (x * (q : ℂ)⁻¹) / (Real.log q : ℂ)) =
      c ^ (Complex.log x / (Real.log q : ℂ)) * c⁻¹ := by
  have hlogq : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  have hlog : Complex.log (x * (q : ℂ)⁻¹) = Complex.log x - (Real.log q : ℂ) := by
    rw [← div_eq_mul_inv]; exact complex_log_div_of_pos hx hq0
  rw [hlog, sub_div, div_self hlogq, sub_eq_add_neg, Complex.cpow_add _ _ hc,
    Complex.cpow_neg_one]

/-- Solution of the leading-balance equation
$f_0 \widetilde{w}(x q^{-1}) - g_0 \widetilde{w}(x) = 0$
via $\widetilde{w}(x) = (f_0 / g_0)^{\ln x / \ln q} p(x)$ for a $q$-periodic function $p$. -/
theorem general_balance_periodic_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f₀ g₀ : ℂ}
    (hf₀ : f₀ ≠ 0) (hg₀ : g₀ ≠ 0) {p w : ℂ → ℂ}
    (hp : ∀ x : ℂ, x ≠ 0 → p (x * (q : ℂ)⁻¹) = p x)
    (hw : ∀ x : ℂ, w x = (f₀ / g₀) ^ (Complex.log x / (Real.log q : ℂ)) * p x)
    {x : ℂ} (hx : x ≠ 0) :
    f₀ * w (x * (q : ℂ)⁻¹) - g₀ * w x = 0 := by
  have hc : f₀ / g₀ ≠ 0 := div_ne_zero hf₀ hg₀
  rw [hw (x * (q : ℂ)⁻¹), hw x, hp x hx, cpow_log_div_log_mul_inv hc hx hq0 hq1, inv_div]
  field_simp [hf₀, hg₀]
  ring

/-- Equivalence between the general equation $x w(x q^{-2}) + f(x) w(x q^{-1}) - g(x) w(x) = 0$
and the normalized canonical equation under $w(x) = (f(0)/g(0))^{\ln x / \ln q} v(x)$ and
$y(z) = v(x)$ with $z = (g(0) / f(0)^2) x$. -/
theorem general_to_canonical_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f g w v y : ℂ → ℂ}
    (hf₀ : f 0 ≠ 0) (hg₀ : g 0 ≠ 0)
    (hw : ∀ x : ℂ, w x = (f 0 / g 0) ^ (Complex.log x / (Real.log q : ℂ)) * v x)
    (hy : ∀ x : ℂ, v x = y ((g 0 / f 0 ^ 2) * x)) {x : ℂ} (hx : x ≠ 0) :
    x * w (x * (q : ℂ)⁻¹ ^ 2) + f x * w (x * (q : ℂ)⁻¹) - g x * w x = 0 ↔
      ((g 0 / f 0 ^ 2) * x) * y (((g 0 / f 0 ^ 2) * x) * (q : ℂ)⁻¹ ^ 2) +
        (f x / f 0) * y (((g 0 / f 0 ^ 2) * x) * (q : ℂ)⁻¹) -
        (g x / g 0) * y ((g 0 / f 0 ^ 2) * x) = 0 := by
  have hc : f 0 / g 0 ≠ 0 := div_ne_zero hf₀ hg₀
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hx1 : x * (q : ℂ)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hq_ne)
  have hE1 : (f 0 / g 0) ^ (Complex.log (x * (q : ℂ)⁻¹) / (Real.log q : ℂ)) =
      (f 0 / g 0) ^ (Complex.log x / (Real.log q : ℂ)) * (g 0 / f 0) := by
    rw [cpow_log_div_log_mul_inv hc hx hq0 hq1, inv_div]
  have hE2 : (f 0 / g 0) ^ (Complex.log (x * (q : ℂ)⁻¹ ^ 2) / (Real.log q : ℂ)) =
      (f 0 / g 0) ^ (Complex.log x / (Real.log q : ℂ)) * (g 0 / f 0) ^ 2 := by
    rw [sq, ← mul_assoc, cpow_log_div_log_mul_inv hc hx1 hq0 hq1,
      cpow_log_div_log_mul_inv hc hx hq0 hq1, inv_div, mul_assoc, ← sq]
  set E := (f 0 / g 0) ^ (Complex.log x / (Real.log q : ℂ))
  have hE_ne : E ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hc)
  have h_eq :
      x * w (x * (q : ℂ)⁻¹ ^ 2) + f x * w (x * (q : ℂ)⁻¹) - g x * w x =
        E * g 0 *
          (((g 0 / f 0 ^ 2) * x) * y (((g 0 / f 0 ^ 2) * x) * (q : ℂ)⁻¹ ^ 2) +
            (f x / f 0) * y (((g 0 / f 0 ^ 2) * x) * (q : ℂ)⁻¹) -
            (g x / g 0) * y ((g 0 / f 0 ^ 2) * x)) := by
    rw [hw (x * (q : ℂ)⁻¹ ^ 2), hw (x * (q : ℂ)⁻¹), hw x, hE2, hE1,
      hy (x * (q : ℂ)⁻¹ ^ 2), hy (x * (q : ℂ)⁻¹), hy x]
    have h1 : (g 0 / f 0 ^ 2) * (x * (q : ℂ)⁻¹ ^ 2) = (g 0 / f 0 ^ 2 * x) * (q : ℂ)⁻¹ ^ 2 := by
      ring
    have h2 : (g 0 / f 0 ^ 2) * (x * (q : ℂ)⁻¹) = (g 0 / f 0 ^ 2 * x) * (q : ℂ)⁻¹ := by ring
    rw [h1, h2]
    field_simp [hf₀, hg₀]
    ring
  rw [h_eq, mul_eq_zero, or_iff_right (mul_ne_zero hE_ne hg₀)]

/-- Normalized Taylor coefficients for the canonical equation from Taylor coefficients of $f$ and
$g$: $a_0 = b_0 = 1$, $a(z) = f(x) / f(0)$, and $b(z) = g(x) / g(0)$ where
$z = (g_0 / f_0^2) x$. -/
theorem general_to_canonical_coeff_series {f_m g_m : ℕ → ℂ} (hf₀ : f_m 0 ≠ 0) (hg₀ : g_m 0 ≠ 0)
    (x : ℂ) :
    let a := fun m : ℕ ↦ (f_m 0 ^ 2 / g_m 0) ^ m * (f_m m / f_m 0)
    let b := fun m : ℕ ↦ (f_m 0 ^ 2 / g_m 0) ^ m * (g_m m / g_m 0)
    let z := (g_m 0 / f_m 0 ^ 2) * x
    a 0 = 1 ∧ b 0 = 1 ∧
      (∑' m : ℕ, a m * z ^ m) = (∑' m : ℕ, f_m m * x ^ m) / f_m 0 ∧
      (∑' m : ℕ, b m * z ^ m) = (∑' m : ℕ, g_m m * x ^ m) / g_m 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [div_self hf₀]
  · simp [div_self hg₀]
  · symm
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp only
    rw [mul_pow]
    have h1 : f_m 0 ^ 2 / g_m 0 * (g_m 0 / f_m 0 ^ 2) = 1 := by field_simp [hf₀, hg₀]
    calc f_m m * x ^ m * (f_m 0)⁻¹
        = (f_m 0 ^ 2 / g_m 0 * (g_m 0 / f_m 0 ^ 2)) ^ m * (f_m m / f_m 0) * x ^ m := by
          rw [h1, one_pow, one_mul, div_eq_mul_inv]; ring
      _ = (f_m 0 ^ 2 / g_m 0) ^ m * (f_m m / f_m 0) * ((g_m 0 / f_m 0 ^ 2) ^ m * x ^ m) := by
          rw [mul_pow]; ring
  · symm
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp only
    rw [mul_pow]
    have h1 : f_m 0 ^ 2 / g_m 0 * (g_m 0 / f_m 0 ^ 2) = 1 := by field_simp [hf₀, hg₀]
    calc g_m m * x ^ m * (g_m 0)⁻¹
        = (f_m 0 ^ 2 / g_m 0 * (g_m 0 / f_m 0 ^ 2)) ^ m * (g_m m / g_m 0) * x ^ m := by
          rw [h1, one_pow, one_mul, div_eq_mul_inv]; ring
      _ = (f_m 0 ^ 2 / g_m 0) ^ m * (g_m m / g_m 0) * ((g_m 0 / f_m 0 ^ 2) ^ m * x ^ m) := by
          rw [mul_pow]; ring

end GeneralReduction

/-! ### Appendix B: Coefficient Bounds and Convergence of $u(z)$ -/

section AppendixB

private lemma qPochhammer_real_pos {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    0 < TauCeti.qPochhammer a q n :=
  TauCeti.qPochhammer_pos ha hq0 hq1 n

theorem qPochhammer_self_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 < TauCeti.qPochhammer q q n :=
  qPochhammer_real_pos hq1 hq0 hq1.le n

private lemma qPochhammer_self_mono_anti {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m n : ℕ}
    (hmn : m ≤ n) :
    TauCeti.qPochhammer q q n ≤ TauCeti.qPochhammer q q m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TauCeti.qPochhammer_add]
  refine mul_le_of_le_one_right (qPochhammer_self_pos hq0 hq1 m).le ?_
  rw [TauCeti.qPochhammer_def]
  exact (Finset.prod_induction (fun j : ℕ ↦ 1 - q * q ^ m * q ^ j) (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
      ⟨mul_nonneg ha0 hb0, (mul_le_of_le_one_right ha0 hb1).trans ha1⟩)
    ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨sub_nonneg.mpr (by
      have hqm : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1.le
      have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
      calc q * q ^ m * q ^ j ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul hq1.le hqm (pow_nonneg hq0 _) zero_le_one) hqj
              (pow_nonneg hq0 _) (by norm_num)
        _ = 1 := by ring),
      sub_le_self 1 (mul_nonneg (mul_nonneg hq0 (pow_nonneg hq0 _)) (pow_nonneg hq0 _))⟩).2

theorem qPochhammer_self_inf_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q n := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm q n]
  refine mul_le_of_le_one_right (qPochhammer_self_pos hq0 hq1 n).le ?_
  have h1le : 1 - q * q ^ n ≤ 1 := sub_le_self 1 (mul_nonneg hq0 (pow_nonneg hq0 n))
  have hmul : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) * (q * q ^ n) :=
    TauCeti.multipliable_one_sub_pow_mul hqnorm _
  have htprod : ∏' k : ℕ, (1 - q ^ (k + 1) * (q * q ^ n)) ≤ 1 := by
    refine le_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
    exact (Finset.prod_induction (fun k ↦ 1 - q ^ (k + 1) * (q * q ^ n)) (fun x ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
        ⟨mul_nonneg ha0 hb0, (mul_le_of_le_one_right ha0 hb1).trans ha1⟩)
      ⟨zero_le_one, le_rfl⟩ fun k _ ↦ ⟨by
        rw [sub_nonneg, mul_comm q (q ^ n), ← pow_succ, ← pow_add]
        exact pow_le_one₀ hq0 hq1.le,
        sub_le_self 1 (mul_nonneg (pow_nonneg hq0 _) (mul_nonneg hq0 (pow_nonneg hq0 _)))⟩).2
  have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (q * q ^ n)) := by
    refine ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
    refine Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr ?_
    rw [mul_comm q (q ^ n), ← pow_succ, ← pow_add]
    exact pow_le_one₀ hq0 hq1.le
  rw [TauCeti.qPochhammerInf_def]
  exact (mul_le_of_le_one_left h2nn h1le).trans htprod

theorem hasFPowerSeriesOnBall_of_norm_le_geom {c : ℕ → ℂ} {M R : ℝ} (_hM : 0 ≤ M)
    (hR : 0 < R) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * R ^ n) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R⁻¹) := by
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  have hrad : ENNReal.ofReal R⁻¹ ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < R⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hRinv).mp hr
    have hRr : R * (r : ℝ) < 1 := by
      rw [inv_eq_one_div, lt_div_iff₀ hR] at hr_lt
      linarith
    have hsumm :
        Summable fun n : ℕ ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c) n‖ * (r : ℝ) ^ n := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hRr).mul_left M)
      rw [FormalMultilinearSeries.ofScalars_norm, mul_pow]
      calc ‖c n‖ * (r : ℝ) ^ n ≤ M * R ^ n * (r : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (hc n) (pow_nonneg r.coe_nonneg n)
        _ = M * (R ^ n * (r : ℝ) ^ n) := by ring
    exact FormalMultilinearSeries.le_radius_of_summable_norm _ hsumm
  have hR_enn : (0 : ℝ≥0∞) < ENNReal.ofReal R⁻¹ := ENNReal.ofReal_pos.mpr hRinv
  refine (((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (hR_enn.trans_le hrad)).mono hR_enn hrad).congr fun z hz ↦ ?_
  rw [FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by simp [mul_comm]

theorem analyticOnNhd_of_norm_le_geom {c : ℕ → ℂ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ M * R ^ n) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 R⁻¹) := by
  intro z hz
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  refine (hasFPowerSeriesOnBall_of_norm_le_geom hM hR hc).analyticAt_of_mem ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hRinv] using hz

private noncomputable def cDomSeq (q C : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      (1 - q ^ (n + 1))⁻¹ *
        (cDomSeq q C n +
          ∑ m : Fin (n + 1),
            cDomSeq q C m.1 * q ^ ((n + 1).choose 2 - m.1.choose 2) * C ^ (n + 1 - m.1) *
              (TauCeti.qPochhammer q q m.1 / TauCeti.qPochhammer q q n))

private lemma cDomSeq_zero (q C : ℝ) : cDomSeq q C 0 = 1 := cDomSeq.eq_1 q C

private lemma cDomSeq_succ (q C : ℝ) (n : ℕ) :
    cDomSeq q C (n + 1) =
      (1 - q ^ (n + 1))⁻¹ *
        (cDomSeq q C n +
          ∑ m ∈ Finset.range (n + 1),
            cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) *
              (TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n)) := by
  rw [cDomSeq.eq_2, Finset.sum_fin_eq_sum_range]
  refine congr_arg (fun s ↦ (1 - q ^ (n + 1))⁻¹ * (cDomSeq q C n + s)) ?_
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp [Finset.mem_range.mp hm]

theorem norm_one_sub_q_pow_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ‖(1 : ℂ) - (q : ℂ) ^ (n + 1)‖ = 1 - q ^ (n + 1) := by
  have h1q_pos : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n))
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg h1q_pos.le]

theorem qPochhammerInf_self_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf q q := by
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  have hmul : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) * q :=
    TauCeti.multipliable_one_sub_pow_mul hq_norm q
  have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * q) := by
    refine ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
    refine Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr ?_
    rw [← pow_succ]
    exact pow_le_one₀ hq0 hq1.le
  have hnn : 0 ≤ TauCeti.qPochhammerInf q q := by
    rw [TauCeti.qPochhammerInf_def]
    exact mul_nonneg (sub_nonneg.mpr hq1.le) h2nn
  exact hnn.lt_of_ne' hne

private lemma cDomSeq_nonneg {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C) (n : ℕ) :
    0 ≤ cDomSeq q C n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [cDomSeq_zero]; exact zero_le_one
    | succ n =>
      rw [cDomSeq_succ]
      have h1q : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n))
      refine mul_nonneg (inv_nonneg.mpr h1q.le) (add_nonneg (ih n (Nat.lt_succ_self n)) ?_)
      refine Finset.sum_nonneg fun m hm ↦ ?_
      have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      have h1 : 0 ≤ cDomSeq q C m := ih m hm_lt
      have h2 : 0 ≤ TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n :=
        div_nonneg (qPochhammer_self_pos hq0 hq1 m).le (qPochhammer_self_pos hq0 hq1 n).le
      positivity

private lemma norm_cCoeff_le_cDomSeq {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C)
    {a b : ℕ → ℂ} (hab : ∀ n ≥ 1, ‖a n‖ + ‖b n‖ ≤ C ^ n) (n : ℕ) :
    ‖cCoeff (q : ℂ) a b n‖ ≤ cDomSeq q C n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [cCoeff_zero, cDomSeq_zero, norm_one]
    | succ n =>
      rw [cCoeff_succ, cDomSeq_succ, norm_mul, norm_inv]
      have h1q_pos : 0 < 1 - q ^ (n + 1) :=
        sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
      rw [norm_one_sub_q_pow_succ hq0.le hq1 n]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1q_pos.le)
      refine (norm_sub_le _ _).trans (add_le_add (ih n (Nat.lt_succ_self n)) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hc_le : ‖cCoeff (q : ℂ) a b m‖ ≤ cDomSeq q C m := ih m hm_lt
      have hab_le : ‖a (n + 1 - m) - b (n + 1 - m) * (q : ℂ) ^ m‖ ≤ C ^ (n + 1 - m) := by
        calc ‖a (n + 1 - m) - b (n + 1 - m) * (q : ℂ) ^ m‖
            ≤ ‖a (n + 1 - m)‖ + ‖b (n + 1 - m) * (q : ℂ) ^ m‖ := norm_sub_le _ _
          _ = ‖a (n + 1 - m)‖ + ‖b (n + 1 - m)‖ * q ^ m := by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          _ ≤ ‖a (n + 1 - m)‖ + ‖b (n + 1 - m)‖ * 1 := by
              gcongr; exact pow_le_one₀ hq0.le hq1.le
          _ = ‖a (n + 1 - m)‖ + ‖b (n + 1 - m)‖ := by rw [mul_one]
          _ ≤ C ^ (n + 1 - m) := hab (n + 1 - m) (by omega)
      have hqp_ge : 1 ≤ TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n :=
        (one_le_div (qPochhammer_self_pos hq0.le hq1 n)).mpr
          (qPochhammer_self_mono_anti hq0.le hq1 hm_le)
      have hcm_nn : 0 ≤ cDomSeq q C m := cDomSeq_nonneg hq0.le hq1 hC.le m
      calc ‖cCoeff (q : ℂ) a b m‖ * q ^ ((n + 1).choose 2 - m.choose 2) *
              ‖a (n + 1 - m) - b (n + 1 - m) * (q : ℂ) ^ m‖
          ≤ cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) := by
            gcongr
        _ = cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) * 1 := by
            rw [mul_one]
        _ ≤ cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) *
              (TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n) := by
            gcongr

private lemma choose_two_mono {m n : ℕ} (hmn : m ≤ n) : m.choose 2 ≤ n.choose 2 := by
  have h : m * (m - 1) ≤ n * (n - 1) := Nat.mul_le_mul hmn (Nat.sub_le_sub_right hmn 1)
  rw [Nat.choose_two_right, Nat.choose_two_right]
  exact Nat.div_le_div_right h

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

private lemma cDomSeq_scaled_recurrence {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    let f := fun k : ℕ ↦ cDomSeq q C k * TauCeti.qPochhammer q q k * q ^ (-(k.choose 2 : ℤ))
    f (n + 1) = q ^ (-(n : ℤ)) * f n + ∑ m ∈ Finset.range (n + 1), f m * C ^ (n + 1 - m) := by
  intro f
  have h1q : 1 - q ^ (n + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))).ne'
  have hqpn : TauCeti.qPochhammer q q n ≠ 0 := (qPochhammer_self_pos hq0.le hq1 n).ne'
  have hq_ne : q ≠ 0 := hq0.ne'
  dsimp only [f]
  rw [cDomSeq_succ, TauCeti.qPochhammer_succ q q n, ← pow_succ' q n]
  calc (1 - q ^ (n + 1))⁻¹ * (cDomSeq q C n + ∑ m ∈ Finset.range (n + 1),
          cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) *
            (TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n)) *
        (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) * q ^ (-((n + 1).choose 2 : ℤ))
      = ((cDomSeq q C n + ∑ m ∈ Finset.range (n + 1),
          cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) *
            (TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n)) *
          TauCeti.qPochhammer q q n) * q ^ (-((n + 1).choose 2 : ℤ)) := by
        field_simp [h1q]
    _ = (cDomSeq q C n * TauCeti.qPochhammer q q n * q ^ (-((n + 1).choose 2 : ℤ))) +
          ∑ m ∈ Finset.range (n + 1),
            cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) *
              (TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n) *
              TauCeti.qPochhammer q q n * q ^ (-((n + 1).choose 2 : ℤ)) := by
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    _ = q ^ (-(n : ℤ)) * (cDomSeq q C n * TauCeti.qPochhammer q q n * q ^ (-(n.choose 2 : ℤ))) +
          ∑ m ∈ Finset.range (n + 1),
            cDomSeq q C m * TauCeti.qPochhammer q q m * q ^ (-(m.choose 2 : ℤ)) *
              C ^ (n + 1 - m) := by
        congr 1
        · rw [choose_two_succ n, Nat.cast_add, neg_add, zpow_add₀ hq_ne]; ring
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hch_le : m.choose 2 ≤ (n + 1).choose 2 := choose_two_mono (by omega)
          have hpow : q ^ ((n + 1).choose 2 - m.choose 2) * q ^ (-((n + 1).choose 2 : ℤ)) =
              q ^ (-(m.choose 2 : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ hq_ne, Nat.cast_sub hch_le]
            congr 1; omega
          calc cDomSeq q C m * q ^ ((n + 1).choose 2 - m.choose 2) * C ^ (n + 1 - m) *
                  (TauCeti.qPochhammer q q m / TauCeti.qPochhammer q q n) *
                  TauCeti.qPochhammer q q n * q ^ (-((n + 1).choose 2 : ℤ))
              = cDomSeq q C m * TauCeti.qPochhammer q q m *
                  (q ^ ((n + 1).choose 2 - m.choose 2) * q ^ (-((n + 1).choose 2 : ℤ))) *
                  C ^ (n + 1 - m) := by field_simp [hqpn]
            _ = cDomSeq q C m * TauCeti.qPochhammer q q m * q ^ (-(m.choose 2 : ℤ)) *
                  C ^ (n + 1 - m) := by rw [hpow]

private lemma cDomSeq_recurrence_two {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    cDomSeq q C (n + 2) =
      (1 + 2 * C * q ^ (n + 1)) / (1 - q ^ (n + 2)) * cDomSeq q C (n + 1) -
        C * q ^ (n + 1) / ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2))) * cDomSeq q C n := by
  let f := fun k : ℕ ↦ cDomSeq q C k * TauCeti.qPochhammer q q k * q ^ (-(k.choose 2 : ℤ))
  have hf1 :
      f (n + 1) = q ^ (-(n : ℤ)) * f n + ∑ m ∈ Finset.range (n + 1), f m * C ^ (n + 1 - m) :=
    cDomSeq_scaled_recurrence hq0 hq1 n
  have hf2 :
      f (n + 2) =
        q ^ (-((n + 1 : ℕ) : ℤ)) * f (n + 1) +
          ∑ m ∈ Finset.range (n + 2), f m * C ^ (n + 2 - m) :=
    cDomSeq_scaled_recurrence hq0 hq1 (n + 1)
  have hsum_split :
      ∑ m ∈ Finset.range (n + 2), f m * C ^ (n + 2 - m) =
        C * (∑ m ∈ Finset.range (n + 1), f m * C ^ (n + 1 - m)) + f (n + 1) * C := by
    rw [Finset.sum_range_succ]
    have hlast : n + 2 - (n + 1) = 1 := by omega
    rw [hlast, pow_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : n + 2 - m = (n + 1 - m) + 1 := by omega
    rw [hsub, pow_succ']
    ring
  have hf_rec : f (n + 2) =
      (q ^ (-((n + 1 : ℕ) : ℤ)) + 2 * C) * f (n + 1) - C * q ^ (-(n : ℤ)) * f n := by
    dsimp only [f] at hf1 hf2 hsum_split ⊢
    rw [hf2, hsum_split]
    linear_combination -C * hf1
  have hq_ne : q ≠ 0 := hq0.ne'
  have h1qn1 : 1 - q ^ (n + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))).ne'
  have h1qn2 : 1 - q ^ (n + 2) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero (n + 1)))).ne'
  have hqpn : TauCeti.qPochhammer q q n ≠ 0 := (qPochhammer_self_pos hq0.le hq1 n).ne'
  have hqpn1 : TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
    (qPochhammer_self_pos hq0.le hq1 (n + 1)).ne'
  have hqpn2 : TauCeti.qPochhammer q q (n + 2) ≠ 0 :=
    (qPochhammer_self_pos hq0.le hq1 (n + 2)).ne'
  have hqp_rel1 : TauCeti.qPochhammer q q (n + 1) / TauCeti.qPochhammer q q (n + 2) =
      (1 - q ^ (n + 2))⁻¹ := by
    rw [TauCeti.qPochhammer_succ q q (n + 1), ← pow_succ' q (n + 1)]
    field_simp [hqpn1, h1qn2]
  have hqp_rel0 : TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n + 2) =
      ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2)))⁻¹ := by
    rw [TauCeti.qPochhammer_succ q q (n + 1), TauCeti.qPochhammer_succ q q n,
      ← pow_succ' q (n + 1), ← pow_succ' q n]
    field_simp [hqpn, h1qn1, h1qn2]
  have hpow1 : q ^ (((n + 2).choose 2 : ℤ)) * q ^ (-((n + 1).choose 2 : ℤ)) = q ^ (n + 1) := by
    rw [choose_two_succ (n + 1), Nat.cast_add, zpow_add₀ hq_ne, zpow_natCast]
    calc q ^ ((n + 1).choose 2 : ℤ) * q ^ (n + 1) * q ^ (-((n + 1).choose 2 : ℤ))
        = (q ^ ((n + 1).choose 2 : ℤ) * q ^ (-((n + 1).choose 2 : ℤ))) * q ^ (n + 1) := by ring
      _ = q ^ (n + 1) := by rw [← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, one_mul]
  have hpow0 : q ^ (((n + 2).choose 2 : ℤ)) * q ^ (-(n.choose 2 : ℤ)) =
      q ^ (n + 1) * q ^ n := by
    rw [choose_two_succ (n + 1), choose_two_succ n, Nat.cast_add, Nat.cast_add,
      zpow_add₀ hq_ne, zpow_add₀ hq_ne, ← zpow_natCast q (n + 1), ← zpow_natCast q n]
    calc q ^ (n.choose 2 : ℤ) * q ^ (n : ℤ) * q ^ ((n + 1 : ℕ) : ℤ) * q ^ (-(n.choose 2 : ℤ))
        = (q ^ (n.choose 2 : ℤ) * q ^ (-(n.choose 2 : ℤ))) *
            (q ^ ((n + 1 : ℕ) : ℤ) * q ^ (n : ℤ)) := by ring
      _ = q ^ ((n + 1 : ℕ) : ℤ) * q ^ (n : ℤ) := by
          rw [← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, one_mul]
  have hsolve : cDomSeq q C (n + 2) =
      f (n + 2) * q ^ (((n + 2).choose 2 : ℤ)) / TauCeti.qPochhammer q q (n + 2) := by
    dsimp only [f]
    rw [mul_assoc (cDomSeq q C (n + 2) * TauCeti.qPochhammer q q (n + 2)),
      ← zpow_add₀ hq_ne, neg_add_cancel, zpow_zero, mul_one, mul_div_cancel_right₀ _ hqpn2]
  rw [hsolve, hf_rec]
  dsimp only [f]
  have hz1 : q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ (n + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq_ne, neg_add_cancel, zpow_zero]
  have hz0 : q ^ (-(n : ℤ)) * q ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq_ne, neg_add_cancel, zpow_zero]
  have h2 : C * q ^ (-(n : ℤ)) * (q ^ (n + 1) * q ^ n) = C * q ^ (n + 1) := by
    calc C * q ^ (-(n : ℤ)) * (q ^ (n + 1) * q ^ n)
        = C * (q ^ (-(n : ℤ)) * q ^ n) * q ^ (n + 1) := by ring
      _ = C * q ^ (n + 1) := by rw [hz0, mul_one]
  calc ((q ^ (-((n + 1 : ℕ) : ℤ)) + 2 * C) *
          (cDomSeq q C (n + 1) * TauCeti.qPochhammer q q (n + 1) * q ^ (-((n + 1).choose 2 : ℤ))) -
          C * q ^ (-(n : ℤ)) *
            (cDomSeq q C n * TauCeti.qPochhammer q q n * q ^ (-(n.choose 2 : ℤ)))) *
          q ^ (((n + 2).choose 2 : ℤ)) / TauCeti.qPochhammer q q (n + 2)
      = (q ^ (-((n + 1 : ℕ) : ℤ)) + 2 * C) *
          (q ^ (((n + 2).choose 2 : ℤ)) * q ^ (-((n + 1).choose 2 : ℤ))) *
          (TauCeti.qPochhammer q q (n + 1) / TauCeti.qPochhammer q q (n + 2)) *
          cDomSeq q C (n + 1) -
          C * q ^ (-(n : ℤ)) * (q ^ (((n + 2).choose 2 : ℤ)) * q ^ (-(n.choose 2 : ℤ))) *
          (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n + 2)) * cDomSeq q C n := by
        ring
    _ = (q ^ (-((n + 1 : ℕ) : ℤ)) + 2 * C) * q ^ (n + 1) * (1 - q ^ (n + 2))⁻¹ *
          cDomSeq q C (n + 1) -
          C * q ^ (-(n : ℤ)) * (q ^ (n + 1) * q ^ n) *
          ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2)))⁻¹ * cDomSeq q C n := by
        rw [hpow1, hpow0, hqp_rel1, hqp_rel0]
    _ = (1 + 2 * C * q ^ (n + 1)) / (1 - q ^ (n + 2)) * cDomSeq q C (n + 1) -
          C * q ^ (n + 1) / ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2))) * cDomSeq q C n := by
        rw [add_mul, hz1, h2, div_eq_mul_inv, div_eq_mul_inv]

private lemma cDomSeq_le_qPochhammer {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C) (n : ℕ) :
    cDomSeq q C n ≤ TauCeti.qPochhammer (-2 * C) q n / TauCeti.qPochhammer q q n := by
  induction n with
  | zero => simp [cDomSeq_zero]
  | succ n ih =>
    have h1q : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
    have hstep :
        cDomSeq q C (n + 1) ≤ (1 + 2 * C * q ^ n) / (1 - q ^ (n + 1)) * cDomSeq q C n := by
      cases n with
      | zero =>
        rw [cDomSeq_succ, cDomSeq_zero, Finset.range_one, Finset.sum_singleton]
        simp only [cDomSeq_zero, tsub_zero, pow_zero, mul_one,
          TauCeti.qPochhammer_zero, div_self one_ne_zero]
        norm_num
        calc (1 - q)⁻¹ * (1 + C) ≤ (1 - q)⁻¹ * (1 + 2 * C) := by gcongr; linarith
          _ = (1 + 2 * C) / (1 - q) := by ring
      | succ n =>
        rw [cDomSeq_recurrence_two hq0 hq1 n]
        have h1qn1 : 0 < 1 - q ^ (n + 1) :=
          sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
        have h1qn2 : 0 < 1 - q ^ (n + 2) :=
          sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero (n + 1)))
        have hsub_nn : 0 ≤ C * q ^ (n + 1) / ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2))) *
            cDomSeq q C n :=
          mul_nonneg (div_nonneg (mul_nonneg hC.le (pow_nonneg hq0.le _))
            (mul_nonneg h1qn1.le h1qn2.le)) (cDomSeq_nonneg hq0.le hq1 hC.le n)
        exact sub_le_self _ hsub_nn
    have hcoeff_nn : 0 ≤ (1 + 2 * C * q ^ n) / (1 - q ^ (n + 1)) :=
      div_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hC.le)
        (pow_nonneg hq0.le n))) h1q.le
    refine hstep.trans ?_
    calc (1 + 2 * C * q ^ n) / (1 - q ^ (n + 1)) * cDomSeq q C n
        ≤ (1 + 2 * C * q ^ n) / (1 - q ^ (n + 1)) *
            (TauCeti.qPochhammer (-2 * C) q n / TauCeti.qPochhammer q q n) :=
          mul_le_mul_of_nonneg_left ih hcoeff_nn
      _ = TauCeti.qPochhammer (-2 * C) q (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
          rw [TauCeti.qPochhammer_succ (-2 * C) q n, TauCeti.qPochhammer_succ q q n,
            ← pow_succ' q n]
          have hqpn : TauCeti.qPochhammer q q n ≠ 0 := (qPochhammer_self_pos hq0.le hq1 n).ne'
          field_simp [hqpn, h1q.ne']
          ring

/-- Lemma B.1 (`\ref{lemmacn}`): for $0 < q < 1$ and $C > 0$ with $|a_n| + |b_n| \le C^n$ for all
$n \ge 1$, the formal series coefficients satisfy $|c_n| \le (-2C; q)_n / (q; q)_n$. -/
theorem norm_cCoeff_le {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C) {a b : ℕ → ℂ}
    (hab : ∀ n ≥ 1, ‖a n‖ + ‖b n‖ ≤ C ^ n) (n : ℕ) :
    ‖cCoeff (q : ℂ) a b n‖ ≤ TauCeti.qPochhammer (-2 * C) q n / TauCeti.qPochhammer q q n :=
  (norm_cCoeff_le_cDomSeq hq0 hq1 hC hab n).trans (cDomSeq_le_qPochhammer hq0 hq1 hC n)

/-- Complex-norm form of `norm_cCoeff_le`:
$\|c_n\| \le \|(-2C; q)_n / (q; q)_n\|$ over $\mathbb{C}$. -/
theorem norm_cCoeff_le_complex {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C) {a b : ℕ → ℂ}
    (hab : ∀ n ≥ 1, ‖a n‖ + ‖b n‖ ≤ C ^ n) (n : ℕ) :
    ‖cCoeff (q : ℂ) a b n‖ ≤
      ‖TauCeti.qPochhammer (-2 * C : ℂ) (q : ℂ) n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n‖ := by
  have hnum : 0 < TauCeti.qPochhammer (-2 * C) q n :=
    qPochhammer_real_pos (by linarith) hq0.le hq1.le n
  have hden : 0 < TauCeti.qPochhammer q q n := qPochhammer_self_pos hq0.le hq1 n
  have hcast :
      TauCeti.qPochhammer (-2 * C : ℂ) (q : ℂ) n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n =
        ((TauCeti.qPochhammer (-2 * C) q n / TauCeti.qPochhammer q q n : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    congr 1
    · simpa using (TauCeti.map_qPochhammer (algebraMap ℝ ℂ) (-2 * C) q n).symm
    · simpa using (TauCeti.map_qPochhammer (algebraMap ℝ ℂ) q q n).symm
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum.le hden.le)]
  exact norm_cCoeff_le hq0 hq1 hC hab n

private noncomputable def dDomSeq (q C : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      (1 + q / C) * q ^ (2 * (n + 1)) * C ^ (n + 1) *
        TauCeti.qPochhammer (-(1 + q / C) * q) q n / TauCeti.qPochhammer q q (n + 1)

private lemma dDomSeq_zero (q C : ℝ) : dDomSeq q C 0 = 1 := rfl

private lemma dDomSeq_succ (q C : ℝ) (n : ℕ) :
    dDomSeq q C (n + 1) =
      (1 + q / C) * q ^ (2 * (n + 1)) * C ^ (n + 1) *
        TauCeti.qPochhammer (-(1 + q / C) * q) q n / TauCeti.qPochhammer q q (n + 1) := rfl

private lemma dDomSeq_nonneg {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 < C) (n : ℕ) :
    0 ≤ dDomSeq q C n := by
  cases n with
  | zero => rw [dDomSeq_zero]; exact zero_le_one
  | succ n =>
    rw [dDomSeq_succ]
    have hr : 0 ≤ 1 + q / C := by positivity
    have hnum : 0 < TauCeti.qPochhammer (-(1 + q / C) * q) q n :=
      qPochhammer_real_pos (by nlinarith) hq0 hq1.le n
    have hden : 0 < TauCeti.qPochhammer q q (n + 1) := qPochhammer_self_pos hq0 hq1 (n + 1)
    positivity

private lemma dDomSeq_sum_identity {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C) (n : ℕ) :
    let r := 1 + q / C
    ∑ k ∈ Finset.range (n + 1), q ^ (-(k : ℤ)) * TauCeti.qPochhammer q q k *
      C ^ (n + 1 - k) * dDomSeq q C k = C ^ (n + 1) * TauCeti.qPochhammer (-r * q) q n := by
  intro r
  have hq_ne : q ≠ 0 := hq0.ne'
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    simp [dDomSeq_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          q ^ (-(k : ℤ)) * TauCeti.qPochhammer q q k * C ^ (n + 2 - k) * dDomSeq q C k =
          C * ∑ k ∈ Finset.range (n + 1),
            q ^ (-(k : ℤ)) * TauCeti.qPochhammer q q k * C ^ (n + 1 - k) * dDomSeq q C k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 2 - k = (n + 1 - k) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    have hlast :
        q ^ (-((n + 1 : ℕ) : ℤ)) * TauCeti.qPochhammer q q (n + 1) *
          C ^ (n + 2 - (n + 1)) * dDomSeq q C (n + 1) =
          C ^ (n + 2) * (r * q ^ (n + 1) * TauCeti.qPochhammer (-r * q) q n) := by
      have hsub : n + 2 - (n + 1) = 1 := by omega
      rw [hsub, pow_one, dDomSeq_succ]
      have hqpn1 : TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
        (qPochhammer_self_pos hq0.le hq1 (n + 1)).ne'
      have hpow_q : q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ (2 * (n + 1)) = q ^ (n + 1) := by
        rw [← zpow_natCast q (2 * (n + 1)), ← zpow_add₀ hq_ne]
        have hexp : (-((n + 1 : ℕ) : ℤ)) + ((2 * (n + 1) : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
          omega
        rw [hexp, zpow_natCast]
      calc q ^ (-((n + 1 : ℕ) : ℤ)) * TauCeti.qPochhammer q q (n + 1) * C *
              (r * q ^ (2 * (n + 1)) * C ^ (n + 1) * TauCeti.qPochhammer (-r * q) q n /
                TauCeti.qPochhammer q q (n + 1))
          = (C * C ^ (n + 1)) * (r * (q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ (2 * (n + 1))) *
              TauCeti.qPochhammer (-r * q) q n) := by
            field_simp [hqpn1]
        _ = C ^ (n + 2) * (r * q ^ (n + 1) * TauCeti.qPochhammer (-r * q) q n) := by
            rw [hpow_q, ← pow_succ']
    rw [hsplit, ih, hlast, TauCeti.qPochhammer_succ (-r * q) q n, pow_succ' C (n + 1)]
    ring

private lemma dDomSeq_recurrence {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C) (n : ℕ) :
    let r := 1 + q / C
    dDomSeq q C (n + 1) =
      (r * q ^ (2 * (n + 1)) / TauCeti.qPochhammer q q (n + 1)) *
        ∑ k ∈ Finset.range (n + 1), q ^ (-(k : ℤ)) * TauCeti.qPochhammer q q k *
          C ^ (n + 1 - k) * dDomSeq q C k := by
  intro r
  rw [dDomSeq_sum_identity hq0 hq1 hC n, dDomSeq_succ]
  ring

/-- Lemma B.2 (`\ref{lemmadn}`): for $0 < q < 1$ and $A, B > 0$ with $|a_m| \le A^m$ and
$|b_m| \le B^m$, setting $C = \max(A, B)$ and $r = 1 + q C^{-1}$, we have $|d_n| \le e_n$ where
$e_0 = 1$ and $e_n = r q^{2n} C^n (-rq; q)_{n-1} / (q; q)_n$ for $n \ge 1$. -/
theorem norm_dCoeff_le {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) (n : ℕ) :
    let C := max A B
    let r := 1 + q / C
    ‖dCoeff (q : ℂ) a b n‖ ≤
      if n = 0 then 1
      else r * q ^ (2 * n) * C ^ n * TauCeti.qPochhammer (-r * q) q (n - 1) /
        TauCeti.qPochhammer q q n := by
  intro C r
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  have hgoal : ‖dCoeff (q : ℂ) a b n‖ ≤ dDomSeq q C n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [dCoeff_zero, dDomSeq_zero, norm_one]
      | succ n =>
        rw [dCoeff_succ, dDomSeq_recurrence hq0 hq1 hC n, norm_mul, norm_div]
        have h1q_pos : 0 < 1 - q ^ (n + 1) :=
          sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
        have hq2_norm : ‖(q : ℂ) ^ (2 * (n + 1))‖ = q ^ (2 * (n + 1)) := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        rw [hq2_norm, norm_one_sub_q_pow_succ hq0.le hq1 n]
        have hsum_le :
            ‖∑ k ∈ Finset.range (n + 1),
                (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
                  (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k))‖ ≤
              ∑ k ∈ Finset.range (n + 1),
                r * q ^ (-(k : ℤ)) * (TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q n) *
                  C ^ (n + 1 - k) * dDomSeq q C k := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hk_lt : k < n + 1 := Finset.mem_range.mp hk
          rw [norm_mul, norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
            Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
          have hab_le : ‖a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)‖ ≤ r * C ^ (n + 1 - k) := by
            have hqpow_le : q ^ (k + 1) ≤ q := by
              rw [pow_succ]
              exact mul_le_of_le_one_left hq0.le (pow_le_one₀ hq0.le hq1.le)
            have hsub : n + 1 - k = (n - k) + 1 := by omega
            calc ‖a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)‖
                ≤ ‖a (n + 1 - k)‖ + ‖(q : ℂ) ^ (k + 1) * b (n - k)‖ := norm_add_le _ _
              _ = ‖a (n + 1 - k)‖ + q ^ (k + 1) * ‖b (n - k)‖ := by
                  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
              _ ≤ A ^ (n + 1 - k) + q ^ (k + 1) * B ^ (n - k) := by
                  gcongr
                  · exact ha _
                  · exact hb _
              _ ≤ C ^ (n + 1 - k) + q * C ^ (n - k) := by
                  gcongr
                  · exact le_max_left A B
                  · exact le_max_right A B
              _ = (1 + q / C) * C ^ (n + 1 - k) := by
                  rw [hsub, pow_succ']; field_simp [hC.ne']
          have hqp_ge : 1 ≤ TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q n :=
            (one_le_div (qPochhammer_self_pos hq0.le hq1 n)).mpr
              (qPochhammer_self_mono_anti hq0.le hq1 hk_le)
          have hdk_le : ‖dCoeff (q : ℂ) a b k‖ ≤ dDomSeq q C k := ih k hk_lt
          have hdk_nn : 0 ≤ dDomSeq q C k := dDomSeq_nonneg hq0.le hq1 hC k
          have hr_nn : 0 ≤ r := by positivity
          calc q ^ (-(k : ℤ)) * ‖dCoeff (q : ℂ) a b k‖ *
                  ‖a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)‖
              ≤ q ^ (-(k : ℤ)) * dDomSeq q C k * (r * C ^ (n + 1 - k)) := by gcongr
            _ = r * q ^ (-(k : ℤ)) * 1 * C ^ (n + 1 - k) * dDomSeq q C k := by ring
            _ ≤ r * q ^ (-(k : ℤ)) * (TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q n) *
                  C ^ (n + 1 - k) * dDomSeq q C k := by
                gcongr
        have hfac_nn : 0 ≤ q ^ (2 * (n + 1)) / (1 - q ^ (n + 1)) :=
          div_nonneg (pow_nonneg hq0.le _) h1q_pos.le
        refine (mul_le_mul_of_nonneg_left hsum_le hfac_nn).trans_eq ?_
        have hqpn : TauCeti.qPochhammer q q n ≠ 0 := (qPochhammer_self_pos hq0.le hq1 n).ne'
        rw [TauCeti.qPochhammer_succ q q n, ← pow_succ' q n, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [r]
        field_simp [hqpn, h1q_pos.ne']
  cases n with
  | zero => simp [dDomSeq_zero] at hgoal ⊢
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    simpa only [dDomSeq_succ] using hgoal

/-- Successor-index form of `norm_dCoeff_le`. -/
theorem norm_dCoeff_succ_le {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) (n : ℕ) :
    let C := max A B
    let r := 1 + q / C
    ‖dCoeff (q : ℂ) a b (n + 1)‖ ≤
      r * q ^ (2 * (n + 1)) * C ^ (n + 1) * TauCeti.qPochhammer (-r * q) q n /
        TauCeti.qPochhammer q q (n + 1) := by
  dsimp only
  simpa using norm_dCoeff_le hq0 hq1 hA hB ha hb (n + 1)

private lemma norm_dCoeff_le_dDomSeq {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    (n : ℕ) :
    ‖dCoeff (q : ℂ) a b n‖ ≤ dDomSeq q (max A B) n := by
  have h := norm_dCoeff_le hq0 hq1 hA hB ha hb n
  cases n with
  | zero => simp [dDomSeq_zero] at h ⊢
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
    simpa only [dDomSeq_succ] using h

private lemma hasSum_dDomSeq_mul_pow {q C x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C)
    (hx0 : 0 ≤ x) (hx1 : x < (C * q ^ 2)⁻¹) :
    let r := 1 + q / C
    let t := C * q ^ 2 * x
    HasSum (fun n : ℕ ↦ dDomSeq q C n * x ^ n)
      (1 / (1 + r) + (r / (1 + r)) *
        (TauCeti.qPochhammerInf (-r * t) q / TauCeti.qPochhammerInf t q)) := by
  intro r t
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have ht_nn : 0 ≤ t := by positivity
  have ht_lt : t < 1 := by
    dsimp only [t]
    rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hC (sq_pos_of_pos hq0))] at hx1
    linarith
  have ht_norm : ‖t‖ < 1 := by simpa [Real.norm_of_nonneg ht_nn] using ht_lt
  have hbin : HasSum (fun k : ℕ ↦ TauCeti.qPochhammer (-r) q k / TauCeti.qPochhammer q q k * t ^ k)
      (TauCeti.qPochhammerInf (-r * t) q / TauCeti.qPochhammerInf t q) :=
    QCalculus.hasSum_qBinomial (-r) hq_norm ht_norm
  have hscaled : HasSum (fun k : ℕ ↦
      (r / (1 + r)) * (TauCeti.qPochhammer (-r) q k / TauCeti.qPochhammer q q k * t ^ k))
      ((r / (1 + r)) * (TauCeti.qPochhammerInf (-r * t) q / TauCeti.qPochhammerInf t q)) :=
    hbin.mul_left (r / (1 + r))
  have hr_pos : 0 < r := by positivity
  have h1r_ne : 1 + r ≠ 0 := by positivity
  have hshift := (hasSum_nat_add_iff' 1).mpr hscaled
  rw [Finset.sum_range_one, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, div_one, pow_zero,
    mul_one] at hshift
  have hterm :
      (fun n : ℕ ↦ r / (1 + r) *
        (TauCeti.qPochhammer (-r) q (n + 1) / TauCeti.qPochhammer q q (n + 1) * t ^ (n + 1))) =
      (fun n : ℕ ↦ dDomSeq q C (n + 1) * x ^ (n + 1)) := by
    ext n
    rw [TauCeti.qPochhammer_succ_left (-r) q n, dDomSeq_succ]
    have h1r_eq : 1 - (-r) = 1 + r := sub_neg_eq_add 1 r
    have ht_eq : t ^ (n + 1) = C ^ (n + 1) * q ^ (2 * (n + 1)) * x ^ (n + 1) := by
      dsimp only [t]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 (n + 1)]
    have hmul_r : r / (1 + r) * (1 + r) = r := by field_simp [h1r_ne]
    rw [h1r_eq, ht_eq]
    calc r / (1 + r) *
            ((1 + r) * TauCeti.qPochhammer (-r * q) q n / TauCeti.qPochhammer q q (n + 1) *
              (C ^ (n + 1) * q ^ (2 * (n + 1)) * x ^ (n + 1)))
        = (r / (1 + r) * (1 + r)) * q ^ (2 * (n + 1)) * C ^ (n + 1) *
            TauCeti.qPochhammer (-r * q) q n / TauCeti.qPochhammer q q (n + 1) * x ^ (n + 1) := by
          ring
      _ = (1 + q / C) * q ^ (2 * (n + 1)) * C ^ (n + 1) *
            TauCeti.qPochhammer (-(1 + q / C) * q) q n / TauCeti.qPochhammer q q (n + 1) *
            x ^ (n + 1) := by
          rw [hmul_r]
  rw [hterm] at hshift
  have hsum_eq :
      (1 / (1 + r) + r / (1 + r) *
        (TauCeti.qPochhammerInf (-r * t) q / TauCeti.qPochhammerInf t q)) -
          ∑ i ∈ Finset.range 1, dDomSeq q C i * x ^ i =
        r / (1 + r) * (TauCeti.qPochhammerInf (-r * t) q / TauCeti.qPochhammerInf t q) -
          r / (1 + r) * 1 := by
    rw [Finset.sum_range_one, dDomSeq_zero, pow_zero, mul_one]
    field_simp [h1r_ne]
    ring
  rw [← hsum_eq] at hshift
  exact (hasSum_nat_add_iff' 1).mp hshift

/-- Absolute summability of the Taylor series for $u(z)$ on $|z| < (C q^2)^{-1}$. -/
theorem summable_norm_dCoeff_mul_pow {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {z : ℂ} (hz : ‖z‖ < (max A B * q ^ 2)⁻¹) :
    Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * z ^ n‖ := by
  set C := max A B
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  have hdom : Summable fun n : ℕ ↦ dDomSeq q C n * ‖z‖ ^ n :=
    (hasSum_dDomSeq_mul_pow hq0 hq1 hC (norm_nonneg z) hz).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_dCoeff_le_dDomSeq hq0 hq1 hA hB ha hb n)
    (pow_nonneg (norm_nonneg z) n)

/-- Summability of the Taylor series for $u(z)$ on $|z| < (C q^2)^{-1}$. -/
theorem summable_dCoeff_mul_pow {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {z : ℂ} (hz : ‖z‖ < (max A B * q ^ 2)⁻¹) :
    Summable fun n : ℕ ↦ dCoeff (q : ℂ) a b n * z ^ n :=
  (summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz).of_norm

/-- Explicit $q$-Pochhammer upper bound on $|u(z)|$ (Appendix B, eq. (1360)) for
$|z| < (C q^2)^{-1}$ where $C = \max(A, B)$ and $r = 1 + q C^{-1}$. -/
theorem norm_uSol_le {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {z : ℂ} (hz : ‖z‖ < (max A B * q ^ 2)⁻¹) :
    let C := max A B
    let r := 1 + q / C
    ‖uSol (q : ℂ) a b z‖ ≤
      1 / (1 + r) + (r / (1 + r)) *
        (TauCeti.qPochhammerInf (-r * C * q ^ 2 * ‖z‖) q /
          TauCeti.qPochhammerInf (C * q ^ 2 * ‖z‖) q) := by
  intro C r
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  have hdom := hasSum_dDomSeq_mul_pow hq0 hq1 hC (norm_nonneg z) hz
  have hs_norm := summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz
  rw [uSol_def]
  calc ‖∑' n : ℕ, dCoeff (q : ℂ) a b n * z ^ n‖
      ≤ ∑' n : ℕ, ‖dCoeff (q : ℂ) a b n * z ^ n‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' n : ℕ, dDomSeq q C n * ‖z‖ ^ n := by
        refine hs_norm.tsum_le_tsum (fun n ↦ ?_) hdom.summable
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_dCoeff_le_dDomSeq hq0 hq1 hA hB ha hb n)
          (pow_nonneg (norm_nonneg z) n)
    _ = 1 / (1 + r) + (r / (1 + r)) *
          (TauCeti.qPochhammerInf (-r * C * q ^ 2 * ‖z‖) q /
            TauCeti.qPochhammerInf (C * q ^ 2 * ‖z‖) q) := by
        rw [hdom.tsum_eq]
        have heq1 : -(1 + q / C) * (C * q ^ 2 * ‖z‖) = -r * C * q ^ 2 * ‖z‖ := by
          dsimp only [r]; ring
        dsimp only [r]
        rw [heq1]

/-- Power-series representation of `uSol` on the open ball `Metric.ball 0 (max A B * q ^ 2)⁻¹`. -/
theorem hasFPowerSeriesOnBall_uSol {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    HasFPowerSeriesOnBall (uSol (q : ℂ) a b)
      (FormalMultilinearSeries.ofScalars ℂ (dCoeff (q : ℂ) a b)) 0
      (ENNReal.ofReal (max A B * q ^ 2)⁻¹) := by
  set C := max A B
  set R : ℝ := (C * q ^ 2)⁻¹
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  have hR_pos : 0 < R := inv_pos.mpr (mul_pos hC (sq_pos_of_pos hq0))
  have hrad :
      ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℂ (dCoeff (q : ℂ) a b)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hr
    have hr_lt' : (r : ℝ) < (C * q ^ 2)⁻¹ := hr_lt
    have hsumm : Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * ((r : ℝ) : ℂ) ^ n‖ :=
      summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb (by
        simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hr_lt')
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ (hsumm.congr fun n ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
      FormalMultilinearSeries.ofScalars_norm]
  have hR_enn : (0 : ℝ≥0∞) < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR_pos
  refine (((FormalMultilinearSeries.ofScalars ℂ (dCoeff (q : ℂ) a b)).hasFPowerSeriesOnBall
    (hR_enn.trans_le hrad)).mono hR_enn hrad).congr fun z hz ↦ ?_
  rw [uSol_def, FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by simp [mul_comm]

/-- Analyticity of `uSol` on the open ball `Metric.ball 0 (max A B * q ^ 2)⁻¹`. -/
theorem analyticOnNhd_uSol {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    AnalyticOnNhd ℂ (uSol (q : ℂ) a b) (Metric.ball 0 (max A B * q ^ 2)⁻¹) := by
  intro z hz
  have hfps := hasFPowerSeriesOnBall_uSol hq0 hq1 hA hB ha hb
  have hC : 0 < max A B := lt_max_iff.mpr (Or.inl hA)
  have hR_pos : 0 < (max A B * q ^ 2)⁻¹ := inv_pos.mpr (mul_pos hC (sq_pos_of_pos hq0))
  refine hfps.analyticAt_of_mem ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR_pos] using hz

/-- Pointwise analyticity of `uSol` at any `z` with `‖z‖ < (max A B * q ^ 2)⁻¹`. -/
theorem analyticAt_uSol {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {z : ℂ} (hz : ‖z‖ < (max A B * q ^ 2)⁻¹) :
    AnalyticAt ℂ (uSol (q : ℂ) a b) z :=
  analyticOnNhd_uSol hq0 hq1 hA hB ha hb z (by rw [Metric.mem_ball, dist_zero_right]; exact hz)

/-- Complex differentiability of `uSol` on `Metric.ball 0 (max A B * q ^ 2)⁻¹`. -/
theorem differentiableOn_uSol {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    DifferentiableOn ℂ (uSol (q : ℂ) a b) (Metric.ball 0 (max A B * q ^ 2)⁻¹) :=
  (analyticOnNhd_uSol hq0 hq1 hA hB ha hb).differentiableOn

/-- Normalization `uSol q a b 0 = 1`. -/
@[simp]
theorem uSol_zero (q : ℂ) (a b : ℕ → ℂ) : uSol q a b 0 = 1 := by
  rw [uSol_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

end AppendixB


end Papers.arxiv_2611_12688
