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


public import Papers.arxiv_2611_12688.CoeffBounds

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Second Solution $y_u(z) = \tilde{K}(z) u(z)$

This module formalizes §4 of `arXiv:2611.12688v1`
("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis).

## Main declarations

* `kappa_secondsol_eq`, `kappaE_mul_left`, `kappaTheta_mul_left`, `kappaELog_add_log`,
  `kappaE_secondsol_eq`, `kappaTheta_secondsol_eq`, `kappaE_ne_zero`, `kappaTheta_ne_zero`:
  $q$-difference and nonvanishing properties of the second-solution kernel $\tilde{K}(z)$.
* `secondsol_uequation_iff`, `uSol_satisfies_uequation`: equivalence between the canonical
  equation for $y_u(z) = \tilde{K}(z) u(z)$ and `\eqref{uequation}`, and proof that
  `uSol q a b` satisfies `\eqref{uequation}` on $|z| < (\max(A, B))^{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2611.12688v1`), §4 (`\label{S:secondsolution}`,
  `\eqref{uequation}`): `kappa_secondsol_eq`, `secondsol_uequation_iff`,
  `uSol_satisfies_uequation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 4: The Second Solution -/

section SecondSolution

/-- For any kernel $K$ satisfying $K(qt) = t K(t)$ ($t \ne 0$),
$\tilde{K}(z) := K(e^{\pi i} q^2 z)$ satisfies $\tilde{K}(qz) = -q^2 z \tilde{K}(z)$ and
$z \tilde{K}(z q^{-2}) + \tilde{K}(z q^{-1}) = 0$. -/
theorem kappa_secondsol_eq {q : ℂ} (hq : q ≠ 0) {K : ℂ → ℂ}
    (hK : ∀ t : ℂ, t ≠ 0 → K (q * t) = t * K t) :
    let tK := fun z : ℂ ↦ K (Complex.exp (Real.pi * Complex.I) * q ^ 2 * z)
    (∀ z : ℂ, z ≠ 0 → tK (q * z) = -q ^ 2 * z * tK z) ∧
      (∀ z : ℂ, z ≠ 0 → z * tK (z * q⁻¹ ^ 2) + tK (z * q⁻¹) = 0) := by
  intro tK
  have hexp : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have htK_mul : ∀ z : ℂ, z ≠ 0 → tK (q * z) = -q ^ 2 * z * tK z := by
    intro z hz
    dsimp only [tK]
    rw [hexp]
    have ht_ne : -1 * q ^ 2 * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)) hz
    have h1 : -1 * q ^ 2 * (q * z) = q * (-1 * q ^ 2 * z) := by ring
    rw [h1, hK _ ht_ne]
    ring
  refine ⟨htK_mul, fun z hz ↦ ?_⟩
  have hzq2 : z * q⁻¹ ^ 2 ≠ 0 := mul_ne_zero hz (pow_ne_zero 2 (inv_ne_zero hq))
  have h1 : z * q⁻¹ = q * (z * q⁻¹ ^ 2) := by field_simp [hq]
  rw [h1, htK_mul _ hzq2]
  field_simp [hq]
  ring

private lemma real_log_sqrt {q : ℝ} (hq0 : 0 < q) :
    Complex.log (Real.sqrt q : ℂ) = (Real.log q : ℂ) / 2 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [← Complex.ofReal_log hsq.le, Real.log_sqrt hq0.le]
  push_cast
  ring

/-- Scaling identity $\kappa_E(qt) = t \kappa_E(t)$ for $0 < q < 1$ and $t \ne 0$. -/
theorem kappaE_mul_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ} (ht : t ≠ 0) :
    kappaE q ((q : ℂ) * t) = t * kappaE q t := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hlogq : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  have hdiv_ne : t / (Real.sqrt q : ℂ) ≠ 0 :=
    div_ne_zero ht (Complex.ofReal_ne_zero.mpr hsq_pos.ne')
  have hlog_mul :
      Complex.log ((q : ℂ) * t / (Real.sqrt q : ℂ)) =
        Complex.log (t / (Real.sqrt q : ℂ)) + (Real.log q : ℂ) := by
    rw [mul_div_assoc, mul_comm (q : ℂ)]
    exact complex_log_mul_of_pos hdiv_ne hq0
  have hlog_t :
      Complex.log (t / (Real.sqrt q : ℂ)) + (Real.log q : ℂ) / 2 = Complex.log t := by
    rw [← real_log_sqrt hq0, ← Complex.ofReal_log hsq_pos.le,
      ← complex_log_mul_of_pos hdiv_ne hsq_pos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsq_pos.ne')]
  have hexp_eq :
      (Complex.log (t / (Real.sqrt q : ℂ)) + (Real.log q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ)) =
        Complex.log t + (Complex.log (t / (Real.sqrt q : ℂ))) ^ 2 / (2 * (Real.log q : ℂ)) := by
    rw [← hlog_t]
    field_simp [hlogq]
    ring
  rw [kappaE_def, kappaE_def, qExpKernel_def, qExpKernel_def, hlog_mul, hexp_eq, Complex.exp_add,
    Complex.exp_log ht]
  ring

/-- Scaling identity $\kappa_\theta(qt) = t \kappa_\theta(t)$ for $0 < q < 1$ and $t \ne 0$. -/
theorem kappaTheta_mul_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ} (ht : t ≠ 0) :
    kappaTheta q ((q : ℂ) * t) = t * kappaTheta q t := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [kappaTheta_def, kappaTheta_def, qThetaFn_def, qThetaFn_def]
  have hth : TauCeti.qTheta (q : ℂ) (-((q : ℂ) * t)) = t⁻¹ * TauCeti.qTheta (q : ℂ) (-t) := by
    rw [show -((q : ℂ) * t) = (q : ℂ) * (-t) by ring,
      TauCeti.qTheta_mul_left hq_norm hq_ne (neg_ne_zero.mpr ht)]
    simp
  rw [hth]
  field_simp [ht]

/-- Log-cover scaling identity $\kappa_{E,\log}(w + \ln q) = e^w \kappa_{E,\log}(w)$. -/
theorem kappaELog_add_log {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (w : ℂ) :
    kappaELog q (w + (Real.log q : ℂ)) = Complex.exp w * kappaELog q w := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  have hexp_eq :
      (w + (Real.log q : ℂ) - Complex.log (Real.sqrt q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ)) =
        w + (w - Complex.log (Real.sqrt q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ)) := by
    rw [real_log_sqrt hq0]
    field_simp [hlogq]
    ring
  rw [kappaELog_def, kappaELog_def, qExpKernelLog_def, qExpKernelLog_def, hexp_eq, Complex.exp_add]
  ring

/-- Instantiation of `kappa_secondsol_eq` for `kappaE`. -/
theorem kappaE_secondsol_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let tK := fun z : ℂ ↦ kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) ^ 2 * z)
    (∀ z : ℂ, z ≠ 0 → tK ((q : ℂ) * z) = -(q : ℂ) ^ 2 * z * tK z) ∧
      (∀ z : ℂ, z ≠ 0 → z * tK (z * (q : ℂ)⁻¹ ^ 2) + tK (z * (q : ℂ)⁻¹) = 0) :=
  kappa_secondsol_eq (Complex.ofReal_ne_zero.mpr hq0.ne')
    fun _ ht ↦ kappaE_mul_left hq0 hq1 ht

/-- Instantiation of `kappa_secondsol_eq` for `kappaTheta`. -/
theorem kappaTheta_secondsol_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let tK := fun z : ℂ ↦ kappaTheta q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) ^ 2 * z)
    (∀ z : ℂ, z ≠ 0 → tK ((q : ℂ) * z) = -(q : ℂ) ^ 2 * z * tK z) ∧
      (∀ z : ℂ, z ≠ 0 → z * tK (z * (q : ℂ)⁻¹ ^ 2) + tK (z * (q : ℂ)⁻¹) = 0) :=
  kappa_secondsol_eq (Complex.ofReal_ne_zero.mpr hq0.ne')
    fun _ ht ↦ kappaTheta_mul_left hq0 hq1 ht

/-- Nonvanishing of `kappaE q t` for $0 < q < 1$ and $t \ne 0$. -/
theorem kappaE_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ} (_ht0 : t ≠ 0) :
    kappaE q t ≠ 0 := by
  have hC : qNormConst q ≠ 0 := by
    rw [qNormConst_def]
    have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
    have hpos : 0 < -2 * Real.pi * Real.log q := by nlinarith [Real.pi_pos]
    exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  rw [kappaE_def, qExpKernel_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hC) (Complex.exp_ne_zero _)

/-- Nonvanishing of `kappaTheta q t` when $0 < q < 1$, $t \ne 0$, and $-t \ne q^k$ for all
$k \in \mathbb{Z}$. -/
theorem kappaTheta_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ} (_ht0 : t ≠ 0)
    (ht : ∀ k : ℤ, -t ≠ (q : ℂ) ^ k) : kappaTheta q t ≠ 0 := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
  have hth_ne : qThetaFn (q : ℂ) t ≠ 0 := by
    rw [qThetaFn_def]
    exact mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm)
      (TauCeti.qTheta_ne_zero hq_norm ht)
  rw [kappaTheta_def]
  exact div_ne_zero (div_ne_zero (by norm_num) hlogq) hth_ne

/-- Equivalence between the canonical $q$-difference equation for $y(z) = \tilde{K}(z) u(z)$
and `\eqref{uequation}`: $u(zq^{-2}) - a(z) u(zq^{-1}) - q z b(z) u(z) = 0$. -/
theorem secondsol_uequation_iff {q : ℂ} (hq : q ≠ 0) {tK u y a_fn b_fn : ℂ → ℂ}
    (htK : ∀ w : ℂ, w ≠ 0 → tK (q * w) = -q ^ 2 * w * tK w)
    (hy : ∀ z : ℂ, y z = tK z * u z) {z : ℂ} (hz : z ≠ 0)
    (htK_ne : tK (z * q⁻¹ ^ 2) ≠ 0) :
    z * y (z * q⁻¹ ^ 2) + a_fn z * y (z * q⁻¹) - b_fn z * y z = 0 ↔
      u (z * q⁻¹ ^ 2) - a_fn z * u (z * q⁻¹) - q * z * b_fn z * u z = 0 := by
  have hzq2 : z * q⁻¹ ^ 2 ≠ 0 := mul_ne_zero hz (pow_ne_zero 2 (inv_ne_zero hq))
  have hzq1 : z * q⁻¹ ≠ 0 := mul_ne_zero hz (inv_ne_zero hq)
  have htK1 : tK (z * q⁻¹) = -z * tK (z * q⁻¹ ^ 2) := by
    have h1 : z * q⁻¹ = q * (z * q⁻¹ ^ 2) := by field_simp [hq]
    rw [h1, htK _ hzq2]
    field_simp [hq]
  have htK0 : tK z = q * z ^ 2 * tK (z * q⁻¹ ^ 2) := by
    have h1 : z = q * (z * q⁻¹) := by field_simp [hq]
    rw [h1, htK _ hzq1, htK1]
    field_simp [hq]
  have hfactor :
      z * y (z * q⁻¹ ^ 2) + a_fn z * y (z * q⁻¹) - b_fn z * y z =
        z * tK (z * q⁻¹ ^ 2) *
          (u (z * q⁻¹ ^ 2) - a_fn z * u (z * q⁻¹) - q * z * b_fn z * u z) := by
    rw [hy (z * q⁻¹ ^ 2), hy (z * q⁻¹), hy z, htK1, htK0]
    ring
  rw [hfactor, mul_eq_zero, or_iff_right (mul_ne_zero hz htK_ne)]

/-- On the open disk $\|z\| < (\max(A, B))^{-1}$, the convergent factor `uSol q a b` satisfies
`\eqref{uequation}`: $u(zq^{-2}) - a(z) u(zq^{-1}) - q z b(z) u(z) = 0$. -/
theorem uSol_satisfies_uequation {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B)
    {a b : ℕ → ℂ} (ha0 : a 0 = 1) (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {z : ℂ} (hz : ‖z‖ < (max A B)⁻¹) :
    let a_fn := fun w : ℂ ↦ ∑' m : ℕ, a m * w ^ m
    let b_fn := fun w : ℂ ↦ ∑' m : ℕ, b m * w ^ m
    uSol (q : ℂ) a b (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) -
      (q : ℂ) * z * b_fn z * uSol (q : ℂ) a b z = 0 := by
  intro a_fn b_fn
  set C := max A B
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hz_q2 : ‖z * (q : ℂ)⁻¹ ^ 2‖ < (C * q ^ 2)⁻¹ := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le, mul_inv,
      ← inv_pow]
    exact mul_lt_mul_of_pos_right hz (pow_pos (inv_pos.mpr hq0) 2)
  have hz_q1 : ‖z * (q : ℂ)⁻¹‖ < (C * q ^ 2)⁻¹ := by
    have hle : ‖z * (q : ℂ)⁻¹‖ ≤ ‖z * (q : ℂ)⁻¹ ^ 2‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      rw [sq]
      exact le_mul_of_one_le_right (inv_nonneg.mpr hq0.le) ((one_le_inv₀ hq0).mpr hq1.le)
    exact hle.trans_lt hz_q2
  have hz_0 : ‖z‖ < (C * q ^ 2)⁻¹ := by
    have hCinv : C⁻¹ ≤ (C * q ^ 2)⁻¹ := by
      rw [mul_inv, le_mul_iff_one_le_right (inv_pos.mpr hC)]
      exact (one_le_inv₀ (sq_pos_of_pos hq0)).mpr (by nlinarith)
    exact hz.trans_le hCinv
  have hsu2 : Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * (z * (q : ℂ)⁻¹ ^ 2) ^ n‖ :=
    summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz_q2
  have hsu1 : Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * (z * (q : ℂ)⁻¹) ^ n‖ :=
    summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz_q1
  have hsu0 : Summable fun n : ℕ ↦ ‖dCoeff (q : ℂ) a b n * z ^ n‖ :=
    summable_norm_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz_0
  have hCz : C * ‖z‖ < 1 := by
    rw [inv_eq_one_div, lt_div_iff₀ hC] at hz; linarith
  have hsa : Summable fun m : ℕ ↦ ‖a m * z ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hCz)
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right ((ha m).trans (pow_le_pow_left₀ hA.le (le_max_left A B) m))
      (pow_nonneg (norm_nonneg z) m)
  have hsb : Summable fun m : ℕ ↦ ‖b m * z ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hCz)
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right ((hb m).trans (pow_le_pow_left₀ hB.le (le_max_right A B) m))
      (pow_nonneg (norm_nonneg z) m)
  have hca := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsu1 hsa
  have hcb := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsu0 hsb
  have hca_s : Summable fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
        (a (n - k) * z ^ (n - k)) :=
    (summable_norm_sum_mul_range_of_summable_norm hsu1 hsa).of_norm
  have hcb_s : Summable fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k)) :=
    (summable_norm_sum_mul_range_of_summable_norm hsu0 hsb).of_norm
  have hcb_s' : Summable fun n : ℕ ↦
      (q : ℂ) * z *
        ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k)) :=
    hcb_s.mul_left _
  have hsu2_shift :
      (∑' n : ℕ, dCoeff (q : ℂ) a b n * (z * (q : ℂ)⁻¹ ^ 2) ^ n) =
        dCoeff (q : ℂ) a b 0 +
          ∑' n : ℕ, dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) := by
    simpa only [pow_zero, mul_one] using hsu2.of_norm.tsum_eq_zero_add
  have hca_shift :
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
          (a (n - k) * z ^ (n - k))) =
        dCoeff (q : ℂ) a b 0 * a 0 +
          ∑' n : ℕ, ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
            (a (n + 1 - k) * z ^ (n + 1 - k)) := by
    rw [hca_s.tsum_eq_zero_add]
    simp
  have hsum_all :
      uSol (q : ℂ) a b (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * uSol (q : ℂ) a b (z * (q : ℂ)⁻¹) -
        (q : ℂ) * z * b_fn z * uSol (q : ℂ) a b z =
      (dCoeff (q : ℂ) a b 0 - dCoeff (q : ℂ) a b 0 * a 0) +
        ∑' n : ℕ, (dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
          (∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
            (a (n + 1 - k) * z ^ (n + 1 - k))) -
          (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * z ^ k *
            (b (n - k) * z ^ (n - k))) := by
    rw [uSol_def, uSol_def, uSol_def]
    dsimp only [a_fn, b_fn]
    rw [mul_comm (∑' m, a m * z ^ m), hca, mul_assoc ((q : ℂ) * z),
      mul_comm (∑' m, b m * z ^ m), hcb]
    rw [show (q : ℂ) * z * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k)) =
        ∑' n : ℕ, (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1),
          dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k)) from
      (hcb_s.tsum_mul_left ((q : ℂ) * z)).symm]
    rw [hsu2_shift, hca_shift]
    have hs1 := hsu2.of_norm.comp_injective Nat.succ_injective
    have hs2 := hca_s.comp_injective Nat.succ_injective
    have hsub1 :
        (∑' n : ℕ, dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1)) -
          (∑' n : ℕ, ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
            (a (n + 1 - k) * z ^ (n + 1 - k))) =
        ∑' n : ℕ, (dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
          ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
            (a (n + 1 - k) * z ^ (n + 1 - k))) :=
      (hs1.tsum_sub hs2).symm
    have hsub2 :
        (∑' n : ℕ, (dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
          ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
            (a (n + 1 - k) * z ^ (n + 1 - k)))) -
          (∑' n : ℕ, (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1),
            dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k))) =
        ∑' n : ℕ, (dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
          ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
            (a (n + 1 - k) * z ^ (n + 1 - k)) -
          (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * z ^ k *
            (b (n - k) * z ^ (n - k))) :=
      ((hs1.sub hs2).tsum_sub hcb_s').symm
    calc (dCoeff (q : ℂ) a b 0 +
            ∑' n : ℕ, dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1)) -
          (dCoeff (q : ℂ) a b 0 * a 0 +
            ∑' n : ℕ, ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
              (a (n + 1 - k) * z ^ (n + 1 - k))) -
          ∑' n : ℕ, (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1),
            dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k))
        = (dCoeff (q : ℂ) a b 0 - dCoeff (q : ℂ) a b 0 * a 0) +
            ((∑' n : ℕ, dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1)) -
              (∑' n : ℕ, ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
                (a (n + 1 - k) * z ^ (n + 1 - k))) -
              ∑' n : ℕ, (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1),
                dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k))) := by ring
      _ = (dCoeff (q : ℂ) a b 0 - dCoeff (q : ℂ) a b 0 * a 0) +
            ∑' n : ℕ, (dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
              ∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
                (a (n + 1 - k) * z ^ (n + 1 - k)) -
              (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * z ^ k *
                (b (n - k) * z ^ (n - k))) := by rw [hsub1, hsub2]
  rw [hsum_all, ha0, mul_one, sub_self, zero_add]
  have hterm0 : ∀ n : ℕ,
      dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
        (∑ k ∈ Finset.range (n + 2), dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k *
          (a (n + 1 - k) * z ^ (n + 1 - k))) -
        (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1), dCoeff (q : ℂ) a b k * z ^ k *
          (b (n - k) * z ^ (n - k)) = 0 := by
    intro n
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h1q : (1 : ℂ) - (q : ℂ) ^ (n + 1) ≠ 0 := by
      have hpos : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))
      intro h
      have h' : ((1 - q ^ (n + 1) : ℝ) : ℂ) = 0 := by simpa using h
      exact hpos.ne' (Complex.ofReal_eq_zero.mp h')
    have h_inv_pow : ∀ m : ℕ, ((q : ℂ)⁻¹ ^ m) = (q : ℂ) ^ (-(m : ℤ)) := fun m ↦ by
      rw [inv_pow, ← zpow_natCast, zpow_neg]
    have h_inv2_pow : ((q : ℂ)⁻¹ ^ 2) ^ (n + 1) = (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) := by
      rw [← pow_mul, mul_comm 2 (n + 1), h_inv_pow]
      congr 1; omega
    have hqpow_split :
        (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) - (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) =
          (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) * (1 - (q : ℂ) ^ (n + 1)) := by
      rw [mul_sub, mul_one, ← zpow_natCast (q : ℂ) (n + 1), ← zpow_add₀ hq_ne]
      congr 2; omega
    have hd_term :
        dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹ ^ 2) ^ (n + 1) -
          dCoeff (q : ℂ) a b (n + 1) * (z * (q : ℂ)⁻¹) ^ (n + 1) * a 0 =
        ((1 - (q : ℂ) ^ (n + 1)) * dCoeff (q : ℂ) a b (n + 1)) *
          (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) * z ^ (n + 1) := by
      rw [ha0, mul_one, mul_pow, mul_pow, h_inv2_pow, h_inv_pow]
      calc dCoeff (q : ℂ) a b (n + 1) * (z ^ (n + 1) * (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ))) -
            dCoeff (q : ℂ) a b (n + 1) * (z ^ (n + 1) * (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)))
          = dCoeff (q : ℂ) a b (n + 1) * z ^ (n + 1) *
              ((q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) - (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) := by ring
        _ = ((1 - (q : ℂ) ^ (n + 1)) * dCoeff (q : ℂ) a b (n + 1)) *
              (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) * z ^ (n + 1) := by
            rw [hqpow_split]; ring
    have hd_succ_mul :
        ((1 - (q : ℂ) ^ (n + 1)) * dCoeff (q : ℂ) a b (n + 1)) *
            (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range (n + 1),
            (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
              (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)) := by
      rw [dCoeff_succ]
      have hpow_q : (q : ℂ) ^ (2 * (n + 1)) * (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_natCast (q : ℂ) (2 * (n + 1)), ← zpow_add₀ hq_ne]
        have hexp : ((2 * (n + 1) : ℕ) : ℤ) + (-2 * ((n + 1 : ℕ) : ℤ)) = 0 := by omega
        rw [hexp, zpow_zero]
      calc (1 - (q : ℂ) ^ (n + 1)) *
              ((q : ℂ) ^ (2 * (n + 1)) / (1 - (q : ℂ) ^ (n + 1)) *
                ∑ k ∈ Finset.range (n + 1),
                  (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
                    (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k))) *
              (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ))
          = ((1 - (q : ℂ) ^ (n + 1)) / (1 - (q : ℂ) ^ (n + 1))) *
              ((q : ℂ) ^ (2 * (n + 1)) * (q : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℤ))) *
              ∑ k ∈ Finset.range (n + 1),
                (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
                  (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)) := by ring
        _ = ∑ k ∈ Finset.range (n + 1),
              (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
                (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)) := by
            rw [div_self h1q, hpow_q, one_mul, one_mul]
    have hsum_combine :
        (∑ k ∈ Finset.range (n + 1),
            dCoeff (q : ℂ) a b k * (z * (q : ℂ)⁻¹) ^ k * (a (n + 1 - k) * z ^ (n + 1 - k))) +
          (q : ℂ) * z * ∑ k ∈ Finset.range (n + 1),
            dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k)) =
        (∑ k ∈ Finset.range (n + 1),
          (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
            (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k))) * z ^ (n + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_pow, h_inv_pow]
      have hqcancel : (q : ℂ) ^ (-(k : ℤ)) * (q : ℂ) ^ (k + 1) = q := by
        rw [← zpow_natCast (q : ℂ) (k + 1), ← zpow_add₀ hq_ne]
        have hexp : -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 := by omega
        rw [hexp, zpow_one]
      have hzp1 : z ^ k * z ^ (n + 1 - k) = z ^ (n + 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hzp2 : z * (z ^ k * z ^ (n - k)) = z ^ (n + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le, ← pow_succ']
      calc dCoeff (q : ℂ) a b k * (z ^ k * (q : ℂ) ^ (-(k : ℤ))) *
              (a (n + 1 - k) * z ^ (n + 1 - k)) +
            (q : ℂ) * z * (dCoeff (q : ℂ) a b k * z ^ k * (b (n - k) * z ^ (n - k)))
          = (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k * a (n + 1 - k) *
              (z ^ k * z ^ (n + 1 - k)) +
              dCoeff (q : ℂ) a b k * (q : ℂ) * b (n - k) * (z * (z ^ k * z ^ (n - k))) := by ring
        _ = (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) a b k *
              (a (n + 1 - k) + (q : ℂ) ^ (k + 1) * b (n - k)) * z ^ (n + 1) := by
            rw [hzp1, hzp2]
            linear_combination -dCoeff (q : ℂ) a b k * b (n - k) * z ^ (n + 1) * hqcancel
    linear_combination hd_term + z ^ (n + 1) * hd_succ_mul - hsum_combine
  simp_rw [hterm0, tsum_zero]

end SecondSolution


end Papers.arxiv_2611_12688
