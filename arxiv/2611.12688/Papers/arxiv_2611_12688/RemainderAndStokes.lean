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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2611_12688.Defs

import PaperLib.Analysis.Asymptotics.SectorCauchy
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.AppendixTheta
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactDiscreteSolutions
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.PqReciprocal
import Papers.arxiv_2611_12688.ResummationAndErrorBounds
import Papers.arxiv_2611_12688.ThetaIdentities

/-!
# Remainder Resummations, Theorem 7.1 Error Bounds, and Stokes Connection Formulas

This module formalizes:
* **§7 Remainder resummations** (`\eqref{RNresummation}`): `remainderE_eq_tsum`,
  `remainderTheta_eq_tsum`, `remainderDiscrete_eq_tsum_complex`, `remainderDiscrete_eq_tsum`.
* **§7 Theorem 7.1 error bounds** (`\eqref{RNbound0}`, `\eqref{RNboundC}`):
  `norm_vHyperTheta_le_of_sector`, `remainder_bound_of_vHyper_bound`, and half-plane and sector
  remainder bounds for all three resummations ($e = E, \theta, \lambda$, complex $\lambda$).
* **§6 & §1.3 Analytic continuation and Stokes connection formulas** (`\eqref{573}`,
  `\eqref{connection}`, `\eqref{connectionsimple}`): rotated-ray continuations `vHyperRotE`,
  `vHyperRotTheta`, `ySolRotE`, `ySolRotTheta`, their holomorphicity across the cut,
  convergence of `stokesMult`, and monodromy formulas across the negative real axis.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one_rs {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_rs {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma abs_arg_lt_pi_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    |z.arg| < Real.pi := by
  rw [Complex.mem_slitPlane_iff_arg] at hz
  exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hz.1⟩

private lemma re_nonneg_of_abs_arg_le_pi_div_two {z : ℂ} (harg : |z.arg| ≤ Real.pi / 2) :
    0 ≤ z.re := by
  rw [← Complex.norm_mul_cos_arg z]
  have h := abs_le.mp harg
  exact mul_nonneg (norm_nonneg z) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], h.2⟩)

private lemma summable_exactResummation_of_v_bound {q M D C_v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (_hM : 0 ≤ M) (hD : 0 < D) (hCv : 0 ≤ C_v) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz_rad : ‖z‖ < q / D) (v : ℕ → ℂ)
    (hv_bd : ∀ n : ℕ, ‖v n‖ ≤ C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :
    Summable fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) := by
  have hDzq : D * ‖z‖ / q < 1 := (div_lt_one hq0).mpr (by
    calc D * ‖z‖ < D * (q / D) := mul_lt_mul_of_pos_left hz_rad hD
      _ = q := mul_div_cancel₀ q hD.ne')
  refine ((summable_geometric_of_lt_one (by positivity) hDzq).mul_left
    (C_v * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) |>.of_norm
  calc ‖∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m)‖
      ≤ ∑ m ∈ Finset.range (l + 1),
          ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (l + 1),
          ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
            (C_v * q ^ (-(l : ℤ)) * ‖z‖ ^ l) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hq_le : q ^ (-((l - m : ℕ) : ℤ)) ≤ q ^ (-(l : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
        have hz_pow : ‖z‖ ^ m * ‖z‖ ^ (l - m) = ‖z‖ ^ l := by
          rw [← pow_add, Nat.add_sub_of_le hm_le]
        rw [norm_mul, norm_mul, norm_pow]
        calc ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * ‖z‖ ^ m * ‖v (l - m)‖
            ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * ‖z‖ ^ m *
                (C_v * q ^ (-((l - m : ℕ) : ℤ)) * ‖z‖ ^ (l - m)) := by
              gcongr; exact hv_bd (l - m)
          _ = ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                (C_v * q ^ (-((l - m : ℕ) : ℤ)) * (‖z‖ ^ m * ‖z‖ ^ (l - m))) := by ring
          _ ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                (C_v * q ^ (-(l : ℤ)) * ‖z‖ ^ l) := by
              rw [hz_pow]; gcongr
    _ = (∑ m ∈ Finset.range (l + 1),
          ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) *
          (C_v * q ^ (-(l : ℤ)) * ‖z‖ ^ l) := (Finset.sum_mul _ _ _).symm
    _ ≤ (M * D ^ l) * (C_v * q ^ (-(l : ℤ)) * ‖z‖ ^ l) := by gcongr; exact hsum l
    _ = C_v * M * (D * ‖z‖ / q) ^ l := by
        rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring

end Helpers

/-! ### §7 Remainder Resummations (`\eqref{RNresummation}`) -/

section RemainderResummations

/-- Remainder expansion `\eqref{RNresummation}` for `remainderE`:
for $0 < q < 1$, $a_0 = b_0 = 1$, $z \in \mathbb{C} \setminus (-\infty, 0]$ with
$\|z\| < q / D$,
$$R_{N,E}(z) = \sum_{\ell=0}^{N-1}\sum_{m=0}^\ell (-1)^{N-\ell}
  q^{-\frac{1}{2}(N-\ell)(N+\ell-2m-5)} d_m \alpha_{\ell-m} z^m v_{N-m,E}(z)
  + \sum_{\ell=0}^\infty \sum_{m=0}^{\ell+N} d_m \alpha_{\ell+N-m} z^m v_{\ell+N-m,E}(z).$$ -/
theorem remainderE_eq_tsum {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    remainderE q a b N z =
      (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperE q (N - m) z) +
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m *
          vHyperE q (l + N - m) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hC : ∃ C > (0 : ℝ), ∀ n : ℕ, ‖vHyperE q n z‖ ≤ C * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
    rcases le_or_gt 0 z.re with hz_re | _
    · exact ⟨1, one_pos, fun n ↦ by simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hz_re hz0⟩
    · have harg_lt : |z.arg| < Real.pi := abs_arg_lt_pi_of_slitPlane hz
      have harg_gt : Real.pi / 2 < |z.arg| := by
        by_contra hle; push Not at hle
        linarith [re_nonneg_of_abs_arg_le_pi_div_two hle]
      exact ⟨_, Real.exp_pos _, fun n ↦ norm_vHyperE_le_of_sector hq0 hq1 n harg_gt harg_lt⟩
  obtain ⟨C, hC_pos, hCv⟩ := hC
  have hs := summable_exactResummation_of_v_bound hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (fun n ↦ vHyperE q n z) hCv
  have hy : HasSum (fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * vHyperE q (l - m) z)
      (ySolE q a b z) := by
    rw [ySolE_eq_tsum_vHyperE hq0 hq1 hM hD hsum hz hz_rad]; exact hs.hasSum
  have hrem := remainder_eq_of_exact_and_recurrence hq0 hq1 ha0 hb0
    (fun n ↦ vHyperE q n z) hy (fun n ↦ vHyperE_succ hq0 hq1 n hz) N
  rw [remainderE_def, hrem, add_comm]

/-- Remainder expansion `\eqref{RNresummation}` for `remainderTheta`. -/
theorem remainderTheta_eq_tsum {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    remainderTheta q a b N z =
      (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperTheta q (N - m) z) +
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m *
          vHyperTheta q (l + N - m) z := by
  obtain ⟨C, hC_pos, hCv⟩ := vHyperTheta_bound_slitPlane hq0 hq1 hz
  have hs := summable_exactResummation_of_v_bound hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (fun n ↦ vHyperTheta q n z) hCv
  have hy : HasSum (fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * vHyperTheta q (l - m) z)
      (ySolTheta q a b z) := by
    rw [ySolTheta_eq_tsum_vHyperTheta hq0 hq1 hM hD hsum hz hz_rad]; exact hs.hasSum
  have hrem := remainder_eq_of_exact_and_recurrence hq0 hq1 ha0 hb0
    (fun n ↦ vHyperTheta q n z) hy (fun n ↦ vHyperTheta_succ hq0 hq1 n hz) N
  rw [remainderTheta_def, hrem, add_comm]

/-- Complex-$\lambda$ remainder expansion `\eqref{RNresummation}` for `remainderDiscrete`. -/
theorem remainderDiscrete_eq_tsum_complex {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k))
    (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    remainderDiscrete q lam a b N z =
      (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperDiscrete q lam (N - m) z) +
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m *
          vHyperDiscrete q lam (l + N - m) z := by
  obtain ⟨C, hC_pos, hCv⟩ := vHyperDiscrete_bound_complex hq0 hq1 hlam0 hlam_pole hz0 hz_pole
  have hs := summable_exactResummation_of_v_bound hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (fun n ↦ vHyperDiscrete q lam n z) hCv
  have hy : HasSum (fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
        vHyperDiscrete q lam (l - m) z) (ySolDiscrete q lam a b z) := by
    rw [ySolDiscrete_eq_tsum_vHyperDiscrete_complex hq0 hq1 hlam0 hlam_pole hM hD hsum
      hz0 hz_pole hz_rad]
    exact hs.hasSum
  have hrem := remainder_eq_of_exact_and_recurrence hq0 hq1 ha0 hb0
    (fun n ↦ vHyperDiscrete q lam n z) hy
    (fun n ↦ vHyperDiscrete_succ hq0 hq1 hlam0 hz0 hlam_pole hz_pole n) N
  rw [remainderDiscrete_def, hrem, add_comm]

/-- Remainder expansion `\eqref{RNresummation}` for `remainderDiscrete` with $\lambda > 0$. -/
theorem remainderDiscrete_eq_tsum {q lam M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    remainderDiscrete q (lam : ℂ) a b N z =
      (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperDiscrete q (lam : ℂ) (N - m) z) +
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m *
          vHyperDiscrete q (lam : ℂ) (l + N - m) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hlam_pole : ∀ m : ℤ, (lam : ℂ) ≠ -((q : ℂ) ^ m) := fun m hk ↦ by
    have hre := congrArg Complex.re hk
    rw [Complex.ofReal_re, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [zpow_pos hq0 m]
  have hz_pole : ∀ k : ℤ, (lam : ℂ) / z ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hinv : z⁻¹ ∈ Complex.slitPlane := by
      rcases hz with h | h
      · left; rw [Complex.inv_re]; exact div_pos h (Complex.normSq_pos.mpr hz0)
      · right; rw [Complex.inv_im]
        exact div_ne_zero (neg_ne_zero.mpr h) (Complex.normSq_pos.mpr hz0).ne'
    have hdiv_slit : (lam : ℂ) / z ∈ Complex.slitPlane := by
      rw [div_eq_mul_inv]
      rcases hinv with h | h
      · left; rw [Complex.re_ofReal_mul]; exact mul_pos hlam h
      · right; rw [Complex.im_ofReal_mul]; exact mul_ne_zero hlam.ne' h
    rw [hk] at hdiv_slit
    rcases hdiv_slit with h | h
    · rw [← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at h
      linarith [zpow_pos hq0 k]
    · rw [← Complex.ofReal_zpow, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
      exact h rfl
  obtain ⟨C, hC_pos, hCv⟩ := vHyperDiscrete_bound_slitPlane hq0 hq1 hlam hz
  have hs := summable_exactResummation_of_v_bound hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (fun n ↦ vHyperDiscrete q (lam : ℂ) n z) hCv
  have hy : HasSum (fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
        vHyperDiscrete q (lam : ℂ) (l - m) z) (ySolDiscrete q (lam : ℂ) a b z) := by
    rw [ySolDiscrete_eq_tsum_vHyperDiscrete hq0 hq1 hlam hM hD hsum hz hz_rad]
    exact hs.hasSum
  have hrem := remainder_eq_of_exact_and_recurrence hq0 hq1 ha0 hb0
    (fun n ↦ vHyperDiscrete q (lam : ℂ) n z) hy
    (fun n ↦ vHyperDiscrete_succ hq0 hq1 hlam_c hz0 hlam_pole hz_pole n) N
  rw [remainderDiscrete_def, hrem, add_comm]

end RemainderResummations

/-! ### §7 Theorem 7.1 Error Bounds (`\eqref{RNbound0}`, `\eqref{RNboundC}`) -/

section Theorem71Bounds

/-- Sector bound `\eqref{RNboundC}` on `vHyperTheta` for $|\arg z| \in (\pi/2, \pi)$:
with $\zeta = |\arg z| - \pi/2$,
$$|v_{n,\theta}(z)| \le \frac{\exp(-\zeta^2 / (2 \ln q))}{(\hat{q}^2; \hat{q}^2)_\infty^3}
  \frac{1 + \sqrt{\hat{q}}}{1 - \sqrt{\hat{q}}} q^{-n} |z|^n.$$ -/
theorem norm_vHyperTheta_le_of_sector {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_lo : Real.pi / 2 < |z.arg|) :
    ‖vHyperTheta q n z‖ ≤
      ((Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) /
          TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
        ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))) *
        q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz_hi : |z.arg| < Real.pi := abs_arg_lt_pi_of_slitPlane hz
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_rs hq0
  have hqnorm : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_rs hq0 hq1
  set ζ : ℝ := |z.arg| - Real.pi / 2
  have hζ0 : 0 < ζ := sub_pos.mpr hz_lo
  have hζ_hi : ζ < Real.pi / 2 := by dsimp [ζ]; linarith
  have hcauchy_rot :
      (∫ τ in Set.Ioi (0 : ℝ),
        (τ : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)) =
      Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
        ∫ r in Set.Ioi (0 : ℝ),
          (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) ^
              ((n : ℤ) - 1) *
            kappaTheta q
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) /
            (1 + (q : ℂ) * z *
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ))) := by
    set sgn : ℝ := if 0 < z.arg then -1 else 1
    have hsgn : (if 0 < z.arg then -ζ else ζ) = sgn * ζ := by
      dsimp [sgn]; split_ifs <;> ring
    let u₀ : ℂ := Complex.exp (((sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I)
    let w₁ : ℂ := Complex.exp ((((-sgn) * (ζ / 2) : ℝ) : ℂ) * Complex.I)
    let w₂ : ℂ := Complex.exp (((sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I)
    let g : ℂ → ℂ := fun w ↦ (u₀ * w) ^ ((n : ℤ) - 1) * kappaTheta q (u₀ * w) /
      (1 + (q : ℂ) * z * (u₀ * w))
    set θ : ℝ := Real.pi / 4
    have hθ0 : 0 < θ := by dsimp [θ]; positivity
    have hw₁_mem : w₁ ∈ Complex.openSector θ :=
      Complex.exp_mul_I_mem_openSector (by
        dsimp [sgn, θ]; split_ifs
        · rw [neg_neg, one_mul, abs_of_pos (half_pos hζ0)]; linarith
        · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]; linarith)
    have hw₂_mem : w₂ ∈ Complex.openSector θ :=
      Complex.exp_mul_I_mem_openSector (by
        dsimp [sgn, θ]; split_ifs
        · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]; linarith
        · rw [one_mul, abs_of_pos (half_pos hζ0)]; linarith)
    have hu₀_arg : u₀.arg = sgn * (ζ / 2) := by
      have hmem : sgn * (ζ / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
        dsimp [sgn]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
      dsimp [u₀]; rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I hmem
    have hu₀w_mem : ∀ w ∈ Complex.openSector θ,
        u₀ * w ∈ Complex.openSector (Real.pi / 2) := fun w hw ↦ by
      obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
      have harg_bd : |u₀.arg + w.arg| < Real.pi / 2 := by
        rw [hu₀_arg]
        have habs : |sgn * (ζ / 2)| = ζ / 2 := by
          dsimp [sgn]; split_ifs
          · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]
          · rw [one_mul, abs_of_pos (half_pos hζ0)]
        calc |sgn * (ζ / 2) + w.arg| ≤ |sgn * (ζ / 2)| + |w.arg| := abs_add_le _ _
          _ < ζ / 2 + θ := by linarith
          _ < Real.pi / 2 := by dsimp [θ]; linarith
      have h' := abs_lt.mp (harg_bd.trans (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi))
      refine Complex.mem_openSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _) hw0, ?_⟩
      rwa [Complex.arg_mul (Complex.exp_ne_zero _) hw0 ⟨h'.1, h'.2.le⟩]
    set δ₀ : ℝ := Real.pi / 4 - ζ / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
    have hδ₀_lt : δ₀ < Real.pi := by dsimp [δ₀]; linarith [Real.pi_pos]
    have hqz_mul_bd : ∀ w ∈ Complex.openSector θ,
        (q : ℂ) * z * (u₀ * w) ∈ Complex.openSector (Real.pi - δ₀) := fun w hw ↦ by
      obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
      have hqz_arg : ((q : ℂ) * z).arg = z.arg := Complex.arg_real_mul _ hq0
      have huw_sum : |u₀.arg + w.arg| < Real.pi := by
        have habs : |u₀.arg| = ζ / 2 := by
          rw [hu₀_arg]; dsimp [sgn]; split_ifs
          · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]
          · rw [one_mul, abs_of_pos (half_pos hζ0)]
        calc |u₀.arg + w.arg| ≤ |u₀.arg| + |w.arg| := abs_add_le _ _
          _ < ζ / 2 + θ := by linarith
          _ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
      have huw_arg : (u₀ * w).arg = u₀.arg + w.arg := by
        have h' := abs_lt.mp huw_sum
        exact Complex.arg_mul (Complex.exp_ne_zero _) hw0 ⟨h'.1, h'.2.le⟩
      have hsum_bd : |((q : ℂ) * z).arg + (u₀ * w).arg| < Real.pi - δ₀ := by
        rw [hqz_arg, huw_arg, hu₀_arg]
        dsimp [sgn, θ, ζ, δ₀] at *
        split_ifs with hpos
        · have hz_pos : z.arg = |z.arg| := (abs_of_pos hpos).symm
          have hw_abs := abs_lt.mp hw_arg
          rw [abs_lt]; constructor <;> linarith
        · have hz_neg : z.arg = -|z.arg| := by
            rw [abs_of_nonpos (not_lt.mp hpos), neg_neg]
          have hw_abs := abs_lt.mp hw_arg
          rw [abs_lt]; constructor <;> linarith
      have h' := abs_lt.mp (hsum_bd.trans_le (sub_le_self Real.pi hδ₀_pos.le))
      refine Complex.mem_openSector_iff.mpr
        ⟨mul_ne_zero (mul_ne_zero hq_ne hz0) (mul_ne_zero (Complex.exp_ne_zero _) hw0), ?_⟩
      rwa [Complex.arg_mul (mul_ne_zero hq_ne hz0) (mul_ne_zero (Complex.exp_ne_zero _) hw0)
        ⟨h'.1, h'.2.le⟩]
    have hsin_pos : 0 < Real.sin (δ₀ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hg_diff : DifferentiableOn ℂ g (Complex.openSector θ) := by
      intro w hw
      have huw_mem := hu₀w_mem w hw
      have huw_slit : u₀ * w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) huw_mem
      have huw0 : u₀ * w ≠ 0 := Complex.slitPlane_ne_zero huw_slit
      have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ u₀ * x) w :=
        (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) w).const_mul u₀
      have hpow : DifferentiableAt ℂ (fun x : ℂ ↦ (u₀ * x) ^ ((n : ℤ) - 1)) w :=
        hd_mul.zpow (Or.inl huw0)
      have hkap : DifferentiableAt ℂ (fun x : ℂ ↦ kappaTheta q (u₀ * x)) w :=
        ((differentiableOn_kappaTheta_slitPlane hq0 hq1).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds huw_slit)).comp w hd_mul
      have hden_ne : 1 + (q : ℂ) * z * (u₀ * w) ≠ 0 := by
        have hlow := one_add_mul_lower_bound_of_mem_openSector hδ₀_pos hδ₀_lt (hqz_mul_bd w hw)
        intro h0; rw [h0, norm_zero] at hlow; linarith
      have hden : DifferentiableAt ℂ (fun x : ℂ ↦ 1 + (q : ℂ) * z * (u₀ * x)) w :=
        (hd_mul.const_mul ((q : ℂ) * z)).const_add 1
      exact ((hpow.mul hkap).div hden hden_ne).differentiableWithinAt
    have hg_bd : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖g w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
      obtain ⟨C₁, _, hT⟩ := kappaTheta_superpoly_bound (θ := Real.pi / 2) hq0 hq1
        (by positivity) (by linarith [Real.pi_pos]) ((n : ℤ) - 1)
      refine ⟨C₁ / Real.sin (δ₀ / 2), fun w hw ↦ ?_⟩
      have huw_mem := hu₀w_mem w hw
      have hnorm_uw : ‖u₀ * w‖ = ‖w‖ := by
        rw [norm_mul]; dsimp [u₀]; rw [Complex.norm_exp_ofReal_mul_I, one_mul]
      have hden_low := one_add_mul_lower_bound_of_mem_openSector hδ₀_pos hδ₀_lt (hqz_mul_bd w hw)
      dsimp [g]; rw [norm_div]
      calc ‖(u₀ * w) ^ ((n : ℤ) - 1) * kappaTheta q (u₀ * w)‖ / ‖1 + (q : ℂ) * z * (u₀ * w)‖
          ≤ (C₁ / (1 + ‖u₀ * w‖) ^ 2) / Real.sin (δ₀ / 2) :=
            div_le_div₀ (by positivity) (hT (u₀ * w) huw_mem) hsin_pos hden_low
        _ = C₁ / Real.sin (δ₀ / 2) / (1 + ‖w‖) ^ 2 := by rw [hnorm_uw]; ring
    have hc1 := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hg_diff hg_bd hw₁_mem
    have hc2 := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hg_diff hg_bd hw₂_mem
    have hu₀w₁ : u₀ * w₁ = 1 := by
      dsimp [u₀, w₁]; rw [← Complex.exp_add]
      rw [show (((sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I +
        ((-sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero]
    have hu₀w₂ :
        u₀ * w₂ = Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) := by
      rw [hsgn]; dsimp [u₀, w₂]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hlhs1 : (∫ x in Set.Ioi (0 : ℝ), g (w₁ * (x : ℂ))) =
        ∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp [g]; rw [← mul_assoc, hu₀w₁, one_mul]; ring
    have hlhs2 : (∫ r in Set.Ioi (0 : ℝ), g (w₂ * (r : ℂ))) =
        ∫ r in Set.Ioi (0 : ℝ),
          (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) ^
              ((n : ℤ) - 1) *
            kappaTheta q
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) /
            (1 + (q : ℂ) * z *
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
                (r : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp [g]; rw [← mul_assoc, hu₀w₂]
    rw [hlhs1] at hc1
    rw [hlhs2] at hc2
    have hw_prod :
        w₁⁻¹ * w₂ = Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) := by
      rw [hsgn]; dsimp [w₁, w₂]; rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h_g_eq : (∫ x in Set.Ioi (0 : ℝ), g (x : ℂ)) =
        w₂ * ∫ r in Set.Ioi (0 : ℝ),
          (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) ^
              ((n : ℤ) - 1) *
            kappaTheta q
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) /
            (1 + (q : ℂ) * z *
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
                (r : ℂ))) := by
      rw [hc2, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    rw [hc1, h_g_eq, ← mul_assoc, hw_prod]
  rw [vHyperTheta_def, zpow_mul_kappa_div_one_add_eq hq0
    (differentiableOn_kappaTheta_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k) n hz, hcauchy_rot,
    norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_zpow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hq0.le]
  set α : ℝ := if 0 < z.arg then -ζ else ζ
  have hα_abs : |α| = ζ := by dsimp [α]; split_ifs <;> simp [abs_of_pos hζ0]
  have hα_lt : |α| < Real.pi := by rw [hα_abs]; linarith [Real.pi_pos]
  have hα_half : |-α| < Real.pi / 2 := by rw [abs_neg, hα_abs]; exact hζ_hi
  set P_const : ℝ :=
    (TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3)⁻¹ *
      ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))
  have hqh0 : 0 < qHat q := by rw [qHat_def]; exact Real.exp_pos _
  have hqh1 : qHat q < 1 := by
    rw [qHat_def, Real.exp_lt_one_iff]
    exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos))
      (Real.log_neg hq0 hq1)
  have hsq1 : Real.sqrt (qHat q) < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hqh1)
  have hqp_pos : 0 < TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) :=
    qPochhammerInf_self_pos (sq_nonneg _) (pow_lt_one₀ hqh0.le hqh1 two_ne_zero)
  have hP_nn : 0 ≤ P_const := by
    dsimp [P_const]; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hqp_pos.le 3))
      (div_nonneg (by positivity) (sub_pos.mpr hsq1).le)
  set C_tot : ℝ := Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * P_const
  have h_int_bd :
      ‖∫ r in Set.Ioi (0 : ℝ),
        (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
          kappaTheta q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
          (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))‖ ≤
      C_tot * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
    have h_int_re : IntegrableOn (fun r : ℝ ↦ C_tot *
        ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re) (Set.Ioi (0 : ℝ)) := by
      change IntegrableOn (fun r : ℝ ↦ C_tot *
          RCLike.re ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ))) (Set.Ioi (0 : ℝ))
      exact ((integrableOn_Ioi_zpow_kappa (differentiableOn_kappaE_slitPlane hq0 hq1)
        (kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 (by positivity)
          (by linarith [Real.pi_pos]) ((n : ℤ) - 1))).re).const_mul _
    have h_mom_re : (∫ r in Set.Ioi (0 : ℝ), C_tot *
        ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re) =
        C_tot * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
      rw [MeasureTheory.integral_const_mul]; congr 1
      have hre := congrArg Complex.re (integral_kappaE_moment hq0 hq1 (n : ℂ))
      have hint_re : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaE q (t : ℂ)).re =
          ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ ((n : ℤ) - 1) * kappaE q (t : ℂ)).re :=
        (integral_re (integrableOn_Ioi_zpow_kappa (differentiableOn_kappaE_slitPlane hq0 hq1)
          (kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 (by positivity)
            (by linarith [Real.pi_pos]) ((n : ℤ) - 1)))).symm
      have hlhs_eq : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaE q (t : ℂ)) =
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℂ) - 1) * kappaE q (t : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [show (n : ℂ) - 1 = (((n : ℤ) - 1 : ℤ) : ℂ) by push_cast; rfl, Complex.cpow_intCast]
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
      have hk1 : ((n : ℤ) * ((n : ℤ) - 1) / 2 : ℤ) = k := by
        rw [show (n : ℤ) * ((n : ℤ) - 1) = 2 * k by linarith,
          Int.mul_ediv_cancel_left _ two_ne_zero]
      have hk2 : (n : ℂ) * ((n : ℂ) - 1) / 2 = (k : ℂ) := by
        have hkc : (n : ℂ) * ((n : ℂ) - 1) = 2 * (k : ℂ) := by
          exact_mod_cast (by linarith : (n : ℤ) * ((n : ℤ) - 1) = 2 * k)
        rw [hkc]; ring
      have hrhs_c : (q : ℂ) ^ (-((n : ℂ) * ((n : ℂ) - 1) / 2)) =
          ((q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) : ℝ) : ℂ) := by
        rw [hk1, hk2, show -(k : ℂ) = ((-k : ℤ) : ℂ) by push_cast; rfl,
          Complex.cpow_intCast, Complex.ofReal_zpow]
      rw [← hlhs_eq] at hre
      rw [hint_re, hrhs_c, Complex.ofReal_re] at hre
      exact hre
    rw [← h_mom_re]
    have hpt_bd : ∀ r : ℝ, 0 < r →
        ‖(Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
          kappaTheta q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
          (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))‖ ≤
        C_tot * ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re := fun r hr_pos ↦ by
      have hz_re_eq : (z * Complex.exp ((α : ℂ) * Complex.I)).re = 0 := by
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        have hadd : (z.arg : ℂ) * Complex.I + (α : ℂ) * Complex.I =
            (((if 0 < z.arg then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          dsimp [α, ζ]; split_ifs with hpos
          · rw [abs_of_pos hpos]; push_cast; ring
          · rw [abs_of_nonpos (not_lt.mp hpos)]; push_cast; ring
        rw [hz_eq, mul_assoc, ← Complex.exp_add, hadd, Complex.exp_mul_I]
        split_ifs <;> simp
      have hden_ge : 1 ≤ ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖ := by
        have hre : (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))).re = 1 := by
          have heq : (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) =
              ((q * r : ℝ) : ℂ) * (z * Complex.exp ((α : ℂ) * Complex.I)) := by push_cast; ring
          rw [Complex.add_re, Complex.one_re, heq, Complex.re_ofReal_mul, hz_re_eq, mul_zero,
            add_zero]
        exact hre ▸ Complex.re_le_norm _
      have her_slit : Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ) ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (by
          rw [mul_comm, Complex.ofReal_mul_mem_openSector_iff hr_pos]
          exact Complex.exp_mul_I_mem_openSector hα_lt)
      have her_ne : Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ) ≠ 0 :=
        Complex.slitPlane_ne_zero her_slit
      have hth_ne : qThetaFn (q : ℂ) (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ≠ 0 :=
        qThetaFn_ne_zero hqnorm her_ne fun k hk ↦ by
          rcases her_slit with h | h
          · rw [hk, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at h
            linarith [zpow_pos hq0 k]
          · rw [hk, ← Complex.ofReal_zpow, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
            exact h rfl
      have hke := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 her_ne hth_ne
      have hp_ne : qPeriodicP q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hke; exact kappaE_ne_zero hq0 hq1 her_ne hke
      have hkt : kappaTheta q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) =
          (qPeriodicP q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))⁻¹ *
            kappaE q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) := by
        rw [hke]; field_simp [hp_ne]
      have hP_bd : ‖(qPeriodicP q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))⁻¹‖ ≤ P_const := by
        have harg : Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ) =
            (r : ℂ) * Complex.exp (-Complex.I * ((-α : ℝ) : ℂ)) := by
          push_cast; ring_nf
        rw [harg]
        exact norm_inv_qPeriodicP_mul_exp_le hq0 hq1 hr_pos hα_half
      have hnorm_pow : ‖(Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1)‖ =
          r ^ ((n : ℤ) - 1) := by
        rw [norm_zpow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      have hnorm_kap := norm_kappaE_mul_exp_I_of_pos hq0 hq1 hr_pos hα_lt
      have hκ_pos := kappaE_ofReal_pos_re_nonneg hq0 hq1 hr_pos
      have hr_pow : (r : ℂ) ^ ((n : ℤ) - 1) = ((r ^ ((n : ℤ) - 1) : ℝ) : ℂ) := by
        push_cast; rfl
      have h_eq : ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re =
          r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re := by
        rw [hr_pow, Complex.re_ofReal_mul]
      rw [h_eq, norm_div, norm_mul, hnorm_pow, hkt, norm_mul, hnorm_kap, ← sq_abs α, hα_abs,
        div_eq_mul_inv]
      have hnn : 0 ≤ C_tot * (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hP_nn)
          (mul_nonneg (zpow_nonneg hr_pos.le _) hκ_pos.1)
      have h1 : ‖(qPeriodicP q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))⁻¹‖ *
          (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * (kappaE q (r : ℂ)).re) ≤
          P_const * (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * (kappaE q (r : ℂ)).re) :=
        mul_le_mul_of_nonneg_right hP_bd (mul_nonneg (Real.exp_pos _).le hκ_pos.1)
      calc r ^ ((n : ℤ) - 1) *
            (‖(qPeriodicP q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))⁻¹‖ *
              (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * (kappaE q (r : ℂ)).re)) *
            ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖⁻¹
          ≤ r ^ ((n : ℤ) - 1) *
              (P_const * (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * (kappaE q (r : ℂ)).re)) *
              1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (zpow_nonneg hr_pos.le _))
              (inv_le_one_of_one_le₀ hden_ge) (inv_nonneg.mpr (norm_nonneg _))
              (mul_nonneg (zpow_nonneg hr_pos.le _)
                (mul_nonneg hP_nn (mul_nonneg (Real.exp_pos _).le hκ_pos.1)))
        _ = C_tot * (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) := by dsimp [C_tot]; ring
    have hmeas_lhs : AEStronglyMeasurable
        (fun r : ℝ ↦ (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
          kappaTheta q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
          (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))))
        (volume.restrict (Set.Ioi 0)) := by
      have hcont : ContinuousOn
          (fun r : ℝ ↦ (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
            kappaTheta q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
            (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))))
          (Set.Ioi 0) := by
        intro r hr
        have hr_pos : 0 < r := Set.mem_Ioi.mp hr
        set e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
        have her_slit : e * (r : ℂ) ∈ Complex.slitPlane :=
          Complex.openSector_subset_slitPlane le_rfl (by
            rw [mul_comm, Complex.ofReal_mul_mem_openSector_iff hr_pos]
            exact Complex.exp_mul_I_mem_openSector hα_lt)
        have her0 : e * (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero her_slit
        have hden_ne : 1 + (q : ℂ) * z * (e * (r : ℂ)) ≠ 0 := by
          have hz_re_eq : (z * e).re = 0 := by
            have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I z).symm
            have hadd : (z.arg : ℂ) * Complex.I + (α : ℂ) * Complex.I =
                (((if 0 < z.arg then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
              dsimp [α, ζ]; split_ifs with hpos
              · rw [abs_of_pos hpos]; push_cast; ring
              · rw [abs_of_nonpos (not_lt.mp hpos)]; push_cast; ring
            dsimp [e]; rw [hz_eq, mul_assoc, ← Complex.exp_add, hadd, Complex.exp_mul_I]
            split_ifs <;> simp
          have hmul_re : ((q : ℂ) * z * (e * (r : ℂ))).re = 0 := by
            have heq : (q : ℂ) * z * (e * (r : ℂ)) = ((q * r : ℝ) : ℂ) * (z * e) := by
              push_cast; ring
            rw [heq, Complex.re_ofReal_mul, hz_re_eq, mul_zero]
          intro h0; have hre0 := congrArg Complex.re h0; simp [hmul_re] at hre0
        have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ e * x) (r : ℂ) :=
          (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) (r : ℂ)).const_mul e
        have hd_pow : DifferentiableAt ℂ (fun x : ℂ ↦ (e * x) ^ ((n : ℤ) - 1)) (r : ℂ) :=
          hd_mul.zpow (Or.inl her0)
        have hd_kap : DifferentiableAt ℂ (fun x : ℂ ↦ kappaTheta q (e * x)) (r : ℂ) :=
          ((differentiableOn_kappaTheta_slitPlane hq0 hq1).differentiableAt
            (Complex.isOpen_slitPlane.mem_nhds her_slit)).comp (r : ℂ) hd_mul
        have hd_den : DifferentiableAt ℂ (fun x : ℂ ↦ 1 + (q : ℂ) * z * (e * x)) (r : ℂ) :=
          (hd_mul.const_mul ((q : ℂ) * z)).const_add 1
        exact ((hd_pow.mul hd_kap).div hd_den hden_ne).continuousAt.comp_continuousWithinAt
          Complex.continuous_ofReal.continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on ?_ h_int_re measurableSet_Ioi fun r hr ↦
        hpt_bd r (Set.mem_Ioi.mp hr))
    refine h_int_re.mono' hmeas_lhs.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [norm_norm] using hpt_bd r (Set.mem_Ioi.mp hr)
  calc q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖z‖ ^ n *
        ‖∫ r in Set.Ioi (0 : ℝ), _‖
      ≤ q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖z‖ ^ n *
          (C_tot * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) := by gcongr
    _ = C_tot *
          (q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) *
          ‖z‖ ^ n := by ring
    _ = ((Real.exp (-(ζ ^ 2) / (2 * Real.log q)) /
            TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
          ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))) *
          q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
        rw [← zpow_add₀ hq0.ne', show ((n : ℤ) - 3) = (n : ℤ) - (2 * 1 + 1) by ring,
          int_mul_sub_odd_div_two]
        dsimp [C_tot, P_const]
        have hexp_mul :
            ((n : ℤ) * ((n : ℤ) - 1) / 2 - 1 * (n : ℤ)) + -(((n : ℤ) * ((n : ℤ) - 1)) / 2) =
              -(n : ℤ) := by
          obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
          have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 = k := by
            rw [show (n : ℤ) * ((n : ℤ) - 1) = 2 * k by linarith,
              Int.mul_ediv_cancel_left _ two_ne_zero]
          omega
        rw [hexp_mul]
        ring

private lemma qPochhammer_self_pos_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (l : ℕ) :
    (1 - q) ^ l ≤ TauCeti.qPochhammer q q l ∧ TauCeti.qPochhammer q q l ≤ 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [TauCeti.qPochhammer_succ, pow_succ]
    have hq_k : 0 < 1 - q * q ^ l ∧ 1 - q * q ^ l ≤ 1 := by
      have hle : q * q ^ l ≤ q := mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
      have hpos : q * q ^ l < 1 := lt_of_le_of_lt hle hq1
      exact ⟨sub_pos.mpr hpos, sub_le_self _ (by positivity)⟩
    have hlo : 1 - q ≤ 1 - q * q ^ l := by
      nlinarith [pow_le_one₀ hq0.le hq1.le (n := l)]
    exact ⟨mul_le_mul ih.1 hlo (sub_nonneg.mpr hq1.le)
        ((pow_nonneg (sub_nonneg.mpr hq1.le) l).trans ih.1),
      (mul_le_of_le_one_left hq_k.1.le ih.2).trans hq_k.2⟩

private lemma summable_euler_q_l_sub_five {q D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 ≤ D) :
    Summable fun l : ℕ ↦
      q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l := by
  let A : ℝ := D / (1 - q) + 1
  have hA_pos : 0 < A := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * A)) hq1
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (summable_nat_add_iff (2 * K + 10)).mp ?_
  refine hgeom.of_nonneg_of_le (fun m ↦ by
    have hp := (qPochhammer_self_pos_le_one hq0 hq1 (m + (2 * K + 10))).1
    have hpos : 0 < TauCeti.qPochhammer q q (m + (2 * K + 10)) :=
      lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) _) hp
    positivity) fun m ↦ ?_
  set l : ℕ := m + (2 * K + 10)
  have hqp_lo : 0 < (1 - q) ^ l := pow_pos (sub_pos.mpr hq1) l
  have hqp_bd : (1 - q) ^ l ≤ TauCeti.qPochhammer q q l :=
    (qPochhammer_self_pos_le_one hq0 hq1 l).1
  obtain ⟨p, hp⟩ := Int.even_mul_pred_self (l : ℤ)
  have hp_2 : (l : ℤ) * ((l : ℤ) - 1) = 2 * p := by linarith
  have hp_div : (l : ℤ) * ((l : ℤ) - 5) / 2 = p - 2 * (l : ℤ) := by
    rw [show (l : ℤ) * ((l : ℤ) - 5) = 2 * (p - 2 * (l : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hp_ge : ((K * l + 2 * l : ℕ) : ℤ) ≤ p - 2 * (l : ℤ) := by
    have hl_def : (l : ℤ) = (m : ℤ) + 2 * (K : ℤ) + 10 := by dsimp [l]; ring
    have h1 : (2 * (K : ℤ) + 9) * (l : ℤ) ≤ (l : ℤ) * ((l : ℤ) - 1) := by
      have : (2 * (K : ℤ) + 9) ≤ (l : ℤ) - 1 := by linarith
      linarith [mul_le_mul_of_nonneg_right this (Int.natCast_nonneg l)]
    have h2 : 2 * ((K : ℤ) * (l : ℤ) + 4 * (l : ℤ)) ≤ (2 * (K : ℤ) + 9) * (l : ℤ) := by
      nlinarith [Int.natCast_nonneg l]
    push_cast; linarith
  have hq_bd : q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) ≤ q ^ (K * l) := by
    rw [hp_div]
    calc q ^ (p - 2 * (l : ℤ)) ≤ q ^ ((K * l + 2 * l : ℕ) : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hp_ge
      _ = q ^ (K * l + 2 * l) := zpow_natCast q _
      _ ≤ q ^ (K * l) := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right _ _)
  have hDA : D / (1 - q) ≤ A := by dsimp [A]; linarith
  have hqA : q ^ K * A ≤ 1 / 2 := by
    calc q ^ K * A ≤ (1 / (2 * A)) * A := by gcongr
      _ = 1 / 2 := by field_simp [hA_pos.ne']
  calc q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l
      ≤ q ^ (K * l) * D ^ l / (1 - q) ^ l := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hq_bd (pow_nonneg hD l))
          hqp_lo hqp_bd
    _ = (q ^ K * (D / (1 - q))) ^ l := by rw [pow_mul, mul_pow, div_pow]; ring
    _ ≤ (q ^ K * A) ^ l :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hDA (by positivity)) l
    _ ≤ (1 / 2 : ℝ) ^ l := pow_le_pow_left₀ (by positivity) hqA l
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right m _)

private lemma tsum_euler_q_l_sub_five {q D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' l : ℕ, q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l) =
      TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  rw [← QCalculus.tsum_euler_qPochhammerInf hqnorm (-D * q ^ (-2 : ℤ))]
  refine tsum_congr fun l ↦ ?_
  have hsign : (-1 : ℝ) ^ l * (-D * q ^ (-2 : ℤ)) ^ l = D ^ l * q ^ (-(2 * (l : ℤ))) := by
    rw [show -D * q ^ (-2 : ℤ) = (-1 : ℝ) * (D * q ^ (-2 : ℤ)) by ring, mul_pow, ← mul_assoc,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_pow,
      ← zpow_natCast (q ^ (-2 : ℤ)) l, ← zpow_mul,
      show (-2 : ℤ) * (l : ℤ) = -(2 * (l : ℤ)) by ring]
  have hq_exp : q ^ l.choose 2 * q ^ (-(2 * (l : ℤ))) =
      q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) := by
    rw [← zpow_natCast q (l.choose 2), ← zpow_add₀ hq0.ne']
    congr 1
    obtain ⟨p, hp⟩ := Int.even_mul_pred_self (l : ℤ)
    have hp_2 : (l : ℤ) * ((l : ℤ) - 1) = 2 * p := by linarith
    have h1 : (l.choose 2 : ℤ) = p := by
      cases l with
      | zero => simp at hp_2 ⊢; omega
      | succ k =>
        have hcho' : 2 * (k + 1).choose 2 = (k + 1) * k := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
        have hc : 2 * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
          exact_mod_cast hcho'
        have hp_2' : ((k + 1 : ℕ) : ℤ) * (k : ℤ) = 2 * p := by
          push_cast at hp_2 ⊢; linarith
        omega
    have h2 : (l : ℤ) * ((l : ℤ) - 5) / 2 = p - 2 * (l : ℤ) := by
      rw [show (l : ℤ) * ((l : ℤ) - 5) = 2 * (p - 2 * (l : ℤ)) by linarith,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    omega
  rw [mul_assoc, mul_comm (q ^ l.choose 2), ← mul_assoc, hsign]
  congr 1
  calc q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l
      = (q ^ l.choose 2 * q ^ (-(2 * (l : ℤ)))) * D ^ l := by rw [hq_exp]
    _ = D ^ l * q ^ (-(2 * (l : ℤ))) * q ^ l.choose 2 := by ring

private lemma exp_rem_bound_helper (N l m : ℕ) (hm : m ≤ l) (hl : l < N) :
    -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 - ((N - m : ℕ) : ℤ) =
      -(((N : ℤ) * ((N : ℤ) - 3)) / 2) + ((l : ℤ) * ((l : ℤ) - 5)) / 2 +
        (m : ℤ) * (((N : ℤ) - l) + 1) := by
  have hNl : ((N - l : ℕ) : ℤ) = (N : ℤ) - (l : ℤ) := by omega
  have hNm : ((N - m : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) := by omega
  obtain ⟨aN, haN⟩ := Int.even_mul_pred_self (N : ℤ)
  obtain ⟨al, hal⟩ := Int.even_mul_pred_self (l : ℤ)
  obtain ⟨aNl, haNl⟩ := Int.even_mul_pred_self ((N : ℤ) - (l : ℤ))
  have haN2 : (N : ℤ) * ((N : ℤ) - 1) = 2 * aN := by linarith
  have hal2 : (l : ℤ) * ((l : ℤ) - 1) = 2 * al := by linarith
  have haNl2 : ((N : ℤ) - (l : ℤ)) * (((N : ℤ) - (l : ℤ)) - 1) = 2 * aNl := by linarith
  have hN3 : (N : ℤ) * ((N : ℤ) - 3) / 2 = aN - (N : ℤ) := by
    rw [show (N : ℤ) * ((N : ℤ) - 3) = 2 * (aN - (N : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hl5 : (l : ℤ) * ((l : ℤ) - 5) / 2 = al - 2 * (l : ℤ) := by
    rw [show (l : ℤ) * ((l : ℤ) - 5) = 2 * (al - 2 * (l : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hdiv : -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 =
      -(aNl + ((N : ℤ) - l) * ((l : ℤ) - m - 2)) := by
    rw [show -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) =
      2 * (-(aNl + ((N : ℤ) - l) * ((l : ℤ) - m - 2))) by rw [hNl]; linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have ha_rel : 2 * aNl = 2 * aN - 2 * (N : ℤ) * l + 2 * al + 2 * l := by linarith
  have hl_sq : 2 * (l : ℤ) ^ 2 - 2 * al = 2 * al + 2 * (l : ℤ) := by linarith
  rw [hdiv, hNm, hN3, hl5]
  suffices h2 :
      2 * (-(aNl + ((N : ℤ) - l) * ((l : ℤ) - m - 2)) - ((N : ℤ) - m)) =
        2 * (-(aN - (N : ℤ)) + (al - 2 * (l : ℤ)) + (m : ℤ) * (((N : ℤ) - l) + 1)) by
    omega
  calc 2 * (-(aNl + ((N : ℤ) - l) * ((l : ℤ) - m - 2)) - ((N : ℤ) - m))
      = -(2 * aNl) - 2 * ((N : ℤ) - l) * ((l : ℤ) - m - 2) - 2 * ((N : ℤ) - m) := by ring
    _ = -(2 * aN - 2 * (N : ℤ) * l + 2 * al + 2 * l) -
          2 * ((N : ℤ) - l) * ((l : ℤ) - m - 2) - 2 * ((N : ℤ) - m) := by rw [ha_rel]
    _ = -2 * aN + 2 * (N : ℤ) + (2 * (l : ℤ) ^ 2 - 2 * al) - 6 * (l : ℤ) +
          2 * (m : ℤ) * (((N : ℤ) - l) + 1) := by ring
    _ = -2 * aN + 2 * (N : ℤ) + (2 * al + 2 * (l : ℤ)) - 6 * (l : ℤ) +
          2 * (m : ℤ) * (((N : ℤ) - l) + 1) := by rw [hl_sq]
    _ = 2 * (-(aN - (N : ℤ)) + (al - 2 * (l : ℤ)) + (m : ℤ) * (((N : ℤ) - l) + 1)) := by ring

/-- General Theorem 7.1 remainder error bound `\eqref{RNbound0}` from a uniform hyperterminant
bound $\|v_n\| \le C q^{-n} \|z\|^n$ and the remainder expansion `\eqref{RNresummation}`. -/
theorem remainder_bound_of_vHyper_bound {q M D C : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hC : 0 ≤ C) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz_rad : ‖z‖ < q / D) (v : ℕ → ℂ)
    (hv_bd : ∀ n : ℕ, ‖v n‖ ≤ C * q ^ (-(n : ℤ)) * ‖z‖ ^ n) (N : ℕ) :
    ‖(∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m)) +
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m)‖ ≤
      C * M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hDzq : ‖z‖ * D / q < 1 := (div_lt_one hq0).mpr (by
    calc ‖z‖ * D < (q / D) * D := mul_lt_mul_of_pos_right hz_rad hD
      _ = q := div_mul_cancel₀ q hD.ne')
  have hs_full := summable_exactResummation_of_v_bound hq0 hq1 hM hD hC hsum hz_rad v hv_bd
  have hs_tail : Summable fun l : ℕ ↦ ∑ m ∈ Finset.range (l + N + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m) := by
    simpa [Nat.add_comm N, add_assoc] using (summable_nat_add_iff N).mpr hs_full
  have hs_tail_norm : Summable fun l : ℕ ↦
      ‖∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m)‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hDzq).mul_left
      (C * M * ‖z‖ ^ N * (D / q) ^ N)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
    calc ‖∑ m ∈ Finset.range (l + N + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m)‖
        ≤ ∑ m ∈ Finset.range (l + N + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
              (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          have hm_le : m ≤ l + N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hq_le : q ^ (-((l + N - m : ℕ) : ℤ)) ≤ q ^ (-((l + N : ℕ) : ℤ)) :=
            zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
          have hz_pow : ‖z‖ ^ m * ‖z‖ ^ (l + N - m) = ‖z‖ ^ (l + N) := by
            rw [← pow_add, Nat.add_sub_of_le hm_le]
          rw [norm_mul, norm_mul, norm_pow]
          calc ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                ‖z‖ ^ m * ‖v (l + N - m)‖
              ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                  ‖z‖ ^ m * (C * q ^ (-((l + N - m : ℕ) : ℤ)) * ‖z‖ ^ (l + N - m)) := by
                gcongr; exact hv_bd (l + N - m)
            _ = ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                  (C * q ^ (-((l + N - m : ℕ) : ℤ)) * (‖z‖ ^ m * ‖z‖ ^ (l + N - m))) := by
                ring
            _ ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                  (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := by
                rw [hz_pow]; gcongr
      _ = (∑ m ∈ Finset.range (l + N + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖) *
            (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M * D ^ (l + N)) * (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := by
          gcongr; exact hsum (l + N)
      _ = C * M * ‖z‖ ^ N * (D / q) ^ N * (‖z‖ * D / q) ^ l := by
          rw [zpow_neg, zpow_natCast, pow_add, pow_add, pow_add, div_pow, div_pow]
          ring
  have htail_bd :
      ‖∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m *
            v (l + N - m)‖ ≤
        C * M * ‖z‖ ^ N * ((D / q) ^ N / (1 - ‖z‖ * D / q)) := by
    have hgeom_sum :
        (∑' l : ℕ, C * M * ‖z‖ ^ N * (D / q) ^ N * (‖z‖ * D / q) ^ l) =
          C * M * ‖z‖ ^ N * ((D / q) ^ N / (1 - ‖z‖ * D / q)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hDzq]; ring
    rw [← hgeom_sum]
    refine (norm_tsum_le_tsum_norm hs_tail_norm).trans
      (hs_tail_norm.tsum_le_tsum (fun l ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hDzq).mul_left _))
    calc ‖∑ m ∈ Finset.range (l + N + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m)‖
        ≤ ∑ m ∈ Finset.range (l + N + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
              (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          have hm_le : m ≤ l + N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hq_le : q ^ (-((l + N - m : ℕ) : ℤ)) ≤ q ^ (-((l + N : ℕ) : ℤ)) :=
            zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
          have hz_pow : ‖z‖ ^ m * ‖z‖ ^ (l + N - m) = ‖z‖ ^ (l + N) := by
            rw [← pow_add, Nat.add_sub_of_le hm_le]
          rw [norm_mul, norm_mul, norm_pow]
          calc ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                ‖z‖ ^ m * ‖v (l + N - m)‖
              ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                  ‖z‖ ^ m * (C * q ^ (-((l + N - m : ℕ) : ℤ)) * ‖z‖ ^ (l + N - m)) := by
                gcongr; exact hv_bd (l + N - m)
            _ = ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                  (C * q ^ (-((l + N - m : ℕ) : ℤ)) * (‖z‖ ^ m * ‖z‖ ^ (l + N - m))) := by
                ring
            _ ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖ *
                  (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := by
                rw [hz_pow]; gcongr
      _ = (∑ m ∈ Finset.range (l + N + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m)‖) *
            (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M * D ^ (l + N)) * (C * q ^ (-((l + N : ℕ) : ℤ)) * ‖z‖ ^ (l + N)) := by
          gcongr; exact hsum (l + N)
      _ = C * M * ‖z‖ ^ N * (D / q) ^ N * (‖z‖ * D / q) ^ l := by
          rw [zpow_neg, zpow_natCast, pow_add, pow_add, pow_add, div_pow, div_pow]
          ring
  have hhead_bd :
      ‖∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
          (-1 : ℂ) ^ (N - l) *
            (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
            dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m)‖ ≤
        C * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q) := by
    have hs_eul := summable_euler_q_l_sub_five hq0 hq1 hD.le
    calc ‖∑ l ∈ Finset.range N, _‖
        ≤ ∑ l ∈ Finset.range N,
            ‖∑ m ∈ Finset.range (l + 1),
              (-1 : ℂ) ^ (N - l) *
                (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range N,
            C * M * ‖z‖ ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              (q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_lt : l < N := Finset.mem_range.mp hl
          have hqp_pos : 0 < TauCeti.qPochhammer q q l :=
            lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) l)
              (qPochhammer_self_pos_le_one hq0 hq1 l).1
          have hqp_le : TauCeti.qPochhammer q q l ≤ 1 :=
            (qPochhammer_self_pos_le_one hq0 hq1 l).2
          calc ‖∑ m ∈ Finset.range (l + 1), _‖
              ≤ ∑ m ∈ Finset.range (l + 1),
                  ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                    (C * ‖z‖ ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2) +
                      ((l : ℤ) * ((l : ℤ) - 5)) / 2)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
                have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                have hm_N : m ≤ N := hm_le.trans hl_lt.le
                have hz_pow : ‖z‖ ^ m * ‖z‖ ^ (N - m) = ‖z‖ ^ N := by
                  rw [← pow_add, Nat.add_sub_of_le hm_N]
                have hexp_ge : -(((N : ℤ) * ((N : ℤ) - 3)) / 2) + ((l : ℤ) * ((l : ℤ) - 5)) / 2 ≤
                    -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
                      ((N - m : ℕ) : ℤ) := by
                  rw [exp_rem_bound_helper N l m hm_le hl_lt]
                  have hNl1 : 0 ≤ (m : ℤ) * (((N : ℤ) - l) + 1) :=
                    mul_nonneg (Int.natCast_nonneg m) (by omega)
                  linarith
                have hq_le :
                    q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
                        ((N - m : ℕ) : ℤ)) ≤
                      q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2) +
                        ((l : ℤ) * ((l : ℤ) - 5)) / 2) :=
                  zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp_ge
                rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
                  one_pow, one_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
                  norm_pow]
                calc q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                      ‖dCoeff (q : ℂ) a b m‖ * ‖alphaCoeff (q : ℂ) a b (l - m)‖ *
                      ‖z‖ ^ m * ‖v (N - m)‖
                    ≤ q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                        (‖dCoeff (q : ℂ) a b m‖ * ‖alphaCoeff (q : ℂ) a b (l - m)‖) *
                        ‖z‖ ^ m * (C * q ^ (-((N - m : ℕ) : ℤ)) * ‖z‖ ^ (N - m)) := by
                      rw [mul_assoc (q ^ _)]; gcongr; exact hv_bd (N - m)
                  _ = ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                        (C * (‖z‖ ^ m * ‖z‖ ^ (N - m)) *
                          (q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                            q ^ (-((N - m : ℕ) : ℤ)))) := by
                      rw [norm_mul]; ring
                  _ ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                        (C * ‖z‖ ^ N *
                          q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2) +
                            ((l : ℤ) * ((l : ℤ) - 5)) / 2)) := by
                      rw [hz_pow, ← zpow_add₀ hq0.ne']
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hq_le
                          (mul_nonneg hC (pow_nonneg (norm_nonneg z) N)))
                        (norm_nonneg _)
            _ = (∑ m ∈ Finset.range (l + 1),
                  ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) *
                  (C * ‖z‖ ^ N *
                    q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2) + ((l : ℤ) * ((l : ℤ) - 5)) / 2)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (M * D ^ l) * (C * ‖z‖ ^ N *
                  q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2) + ((l : ℤ) * ((l : ℤ) - 5)) / 2)) := by
                gcongr; exact hsum l
            _ ≤ (M * D ^ l / TauCeti.qPochhammer q q l) * (C * ‖z‖ ^ N *
                  q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2) + ((l : ℤ) * ((l : ℤ) - 5)) / 2)) := by
                gcongr; exact le_div_self (by positivity) hqp_pos hqp_le
            _ = C * M * ‖z‖ ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
                  (q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l) := by
                rw [zpow_add₀ hq0.ne']; ring
      _ = C * M * ‖z‖ ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            ∑ l ∈ Finset.range N,
              q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * M * ‖z‖ ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            ∑' l : ℕ,
              q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l := by
          gcongr
          exact hs_eul.sum_le_tsum (Finset.range N) fun l _ ↦ by
            have hp := (qPochhammer_self_pos_le_one hq0 hq1 l).1
            have hpos : 0 < TauCeti.qPochhammer q q l :=
              lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) l) hp
            positivity
      _ = C * M * ‖z‖ ^ N *
            (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q) := by
          rw [tsum_euler_q_l_sub_five hq0 hq1]; ring
  calc ‖_‖ ≤ ‖∑ l ∈ Finset.range N, _‖ + ‖∑' l : ℕ, _‖ := norm_add_le _ _
    _ ≤ C * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q) +
          C * M * ‖z‖ ^ N * ((D / q) ^ N / (1 - ‖z‖ * D / q)) := add_le_add hhead_bd htail_bd
    _ = _ := by ring

/-- Theorem 7.1 (`\eqref{RNbound0}`) half-plane bound ($C = 1$) for `remainderE` when
$|\arg z| \le \pi/2$, $z \ne 0$, and $\|z\| < q / D$. -/
theorem remainderE_bound_halfplane {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (harg : |z.arg| ≤ Real.pi / 2) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderE q a b N z‖ ≤
      M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hz_re : 0 ≤ z.re := re_nonneg_of_abs_arg_le_pi_div_two harg
  have hz_slit : z ∈ Complex.slitPlane := by
    rcases lt_or_eq_of_le hz_re with h | h
    · exact Or.inl h
    · exact Or.inr fun him ↦ hz0 (Complex.ext h.symm him)
  rw [remainderE_eq_tsum hq0 hq1 hM hD ha0 hb0 hsum hz_slit hz_rad N]
  simpa using remainder_bound_of_vHyper_bound hq0 hq1 hM hD zero_le_one hsum hz_rad
    (fun n ↦ vHyperE q n z) (fun n ↦ by
      simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hz_re hz0) N

/-- Theorem 7.1 (`\eqref{RNbound0}`) half-plane bound ($C = 1$) for `remainderTheta` when
$|\arg z| \le \pi/2$, $z \ne 0$, and $\|z\| < q / D$. -/
theorem remainderTheta_bound_halfplane {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (harg : |z.arg| ≤ Real.pi / 2) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderTheta q a b N z‖ ≤
      M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hz_re : 0 ≤ z.re := re_nonneg_of_abs_arg_le_pi_div_two harg
  have hz_slit : z ∈ Complex.slitPlane := by
    rcases lt_or_eq_of_le hz_re with h | h
    · exact Or.inl h
    · exact Or.inr fun him ↦ hz0 (Complex.ext h.symm him)
  rw [remainderTheta_eq_tsum hq0 hq1 hM hD ha0 hb0 hsum hz_slit hz_rad N]
  simpa using remainder_bound_of_vHyper_bound hq0 hq1 hM hD zero_le_one hsum hz_rad
    (fun n ↦ vHyperTheta q n z) (fun n ↦ by
      simpa using norm_vHyperTheta_le_of_re_nonneg hq0 hq1 n hz_re hz0) N

/-- Theorem 7.1 (`\eqref{RNbound0}`) half-plane bound ($C = 1$) for `remainderDiscrete` when
$\lambda > 0$, $|\arg z| \le \pi/2$, $z \ne 0$, and $\|z\| < q / D$. -/
theorem remainderDiscrete_bound_halfplane {q lam M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (harg : |z.arg| ≤ Real.pi / 2) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderDiscrete q (lam : ℂ) a b N z‖ ≤
      M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hz_re : 0 ≤ z.re := re_nonneg_of_abs_arg_le_pi_div_two harg
  have hz_slit : z ∈ Complex.slitPlane := by
    rcases lt_or_eq_of_le hz_re with h | h
    · exact Or.inl h
    · exact Or.inr fun him ↦ hz0 (Complex.ext h.symm him)
  rw [remainderDiscrete_eq_tsum hq0 hq1 hlam hM hD ha0 hb0 hsum hz_slit hz_rad N]
  simpa using remainder_bound_of_vHyper_bound hq0 hq1 hM hD zero_le_one hsum hz_rad
    (fun n ↦ vHyperDiscrete q (lam : ℂ) n z) (fun n ↦ by
      simpa using norm_vHyperDiscrete_le_of_re_nonneg hq0 hq1 hlam n hz_re hz0) N

/-- Theorem 7.1 (`\eqref{RNboundC}`) sector bound for `remainderE` when
$|\arg z| \in (\pi/2, \pi)$ and $\|z\| < q / D$. -/
theorem remainderE_bound_sector {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_lo : Real.pi / 2 < |z.arg|)
    (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderE q a b N z‖ ≤
      Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) * M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hz_hi : |z.arg| < Real.pi := abs_arg_lt_pi_of_slitPlane hz
  rw [remainderE_eq_tsum hq0 hq1 hM hD ha0 hb0 hsum hz hz_rad N]
  exact remainder_bound_of_vHyper_bound hq0 hq1 hM hD (Real.exp_pos _).le hsum hz_rad
    (fun n ↦ vHyperE q n z) (fun n ↦ norm_vHyperE_le_of_sector hq0 hq1 n hz_lo hz_hi) N

/-- Theorem 7.1 (`\eqref{RNboundC}`) sector bound for `remainderTheta` when
$|\arg z| \in (\pi/2, \pi)$ and $\|z\| < q / D$. -/
theorem remainderTheta_bound_sector {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_lo : Real.pi / 2 < |z.arg|)
    (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderTheta q a b N z‖ ≤
      ((Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) /
          TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
        ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))) * M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hqh0 : 0 < qHat q := by rw [qHat_def]; exact Real.exp_pos _
  have hqh1 : qHat q < 1 := by
    rw [qHat_def, Real.exp_lt_one_iff]
    exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos))
      (Real.log_neg hq0 hq1)
  have hsq1 : Real.sqrt (qHat q) < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hqh1)
  have hqp_pos : 0 < TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) :=
    qPochhammerInf_self_pos (sq_nonneg _) (pow_lt_one₀ hqh0.le hqh1 two_ne_zero)
  have hC_nn : 0 ≤ (Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) /
      TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
      ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q))) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_nonneg hqp_pos.le 3))
      (div_nonneg (by positivity) (sub_pos.mpr hsq1).le)
  rw [remainderTheta_eq_tsum hq0 hq1 hM hD ha0 hb0 hsum hz hz_rad N]
  exact remainder_bound_of_vHyper_bound hq0 hq1 hM hD hC_nn hsum hz_rad
    (fun n ↦ vHyperTheta q n z) (fun n ↦ norm_vHyperTheta_le_of_sector hq0 hq1 n hz hz_lo) N

/-- Theorem 7.1 (`\eqref{RNboundC}`) sector bound for `remainderDiscrete` when
$\lambda > 0$, $|\arg z| \in (\pi/2, \pi)$, and $\|z\| < q / D$. -/
theorem remainderDiscrete_bound_sector {q lam M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_lo : Real.pi / 2 < |z.arg|)
    (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderDiscrete q (lam : ℂ) a b N z‖ ≤
      |Real.sin z.arg|⁻¹ * M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have harg_lt : |z.arg| < Real.pi := abs_arg_lt_pi_of_slitPlane hz
  have hsin : Real.sin z.arg ≠ 0 := by
    have h0 : 0 < |z.arg| := lt_trans (by positivity) hz_lo
    rcases abs_lt.mp harg_lt with ⟨h1, h2⟩
    rcases lt_or_gt_of_ne (abs_pos.mp h0) with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg h1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos h2).ne'
  rw [remainderDiscrete_eq_tsum hq0 hq1 hlam hM hD ha0 hb0 hsum hz hz_rad N]
  exact remainder_bound_of_vHyper_bound hq0 hq1 hM hD (inv_nonneg.mpr (abs_nonneg _)) hsum
    hz_rad (fun n ↦ vHyperDiscrete q (lam : ℂ) n z)
    (fun n ↦ norm_vHyperDiscrete_le_of_sector hq0 hq1 hlam n hz0 hsin) N

/-- Complex-$\lambda$ Theorem 7.1 (`\eqref{RNbound0}`) half-plane bound for `remainderDiscrete`
when $\lambda \ne 0$ avoids $-q^{\mathbb{Z}}$, $z \ne 0$, $\mathrm{Re}(z / \lambda) \ge 0$, and
$\|z\| < q / D$. -/
theorem remainderDiscrete_bound_halfplane_complex {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz0 : z ≠ 0) (hre : 0 ≤ (z / lam).re) (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderDiscrete q lam a b N z‖ ≤
      (‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
        (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) * M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hre' : 0 ≤ (lam / z).re := by
      rw [show lam / z = (z / lam)⁻¹ by rw [inv_div], Complex.inv_re]
      exact div_nonneg hre (Complex.normSq_nonneg _)
    rw [hk, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre'
    linarith [zpow_pos hq0 k]
  have hC_pos := norm_inv_qThetaFn_mul_qThetaFn_norm_re_pos hq0 hq1 hlam0 hlam_pole
  rw [remainderDiscrete_eq_tsum_complex hq0 hq1 hlam0 hlam_pole hM hD ha0 hb0 hsum
    hz0 hz_pole hz_rad N]
  exact remainder_bound_of_vHyper_bound hq0 hq1 hM hD hC_pos.le hsum hz_rad
    (fun n ↦ vHyperDiscrete q lam n z)
    (fun n ↦ norm_vHyperDiscrete_le_of_re_nonneg_complex hq0 hq1 hlam0 hlam_pole n hz0 hre) N

/-- Complex-$\lambda$ Theorem 7.1 (`\eqref{RNboundC}`) sector bound for `remainderDiscrete` when
$\lambda \ne 0$ avoids $-q^{\mathbb{Z}}$, $z / \lambda \in \mathbb{C} \setminus (-\infty, 0]$,
$|\arg(z / \lambda)| \in (\pi/2, \pi)$, and $\|z\| < q / D$. -/
theorem remainderDiscrete_bound_sector_complex {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z / lam ∈ Complex.slitPlane) (hz_lo : Real.pi / 2 < |(z / lam).arg|)
    (hz_rad : ‖z‖ < q / D) (N : ℕ) :
    ‖remainderDiscrete q lam a b N z‖ ≤
      ((‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
        (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) *
          |Real.sin (z / lam).arg|⁻¹) * M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
  have hw0 : z / lam ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz0 : z ≠ 0 := fun h ↦ hw0 (by simp [h])
  have harg_lt : |(z / lam).arg| < Real.pi := abs_arg_lt_pi_of_slitPlane hz
  have hsin : Real.sin (z / lam).arg ≠ 0 := by
    have h0 : 0 < |(z / lam).arg| := lt_trans (by positivity) hz_lo
    rcases abs_lt.mp harg_lt with ⟨h1, h2⟩
    rcases lt_or_gt_of_ne (abs_pos.mp h0) with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg h1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos h2).ne'
  have hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k) := fun k hk ↦
    slitPlane_ne_neg_qpow hq0 hz (-k) (by rw [zpow_neg, ← inv_div, hk, inv_neg])
  have hC_pos := norm_inv_qThetaFn_mul_qThetaFn_norm_re_pos hq0 hq1 hlam0 hlam_pole
  have hC_nn : 0 ≤ (‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ *
      (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re) * |Real.sin (z / lam).arg|⁻¹ :=
    mul_nonneg hC_pos.le (inv_nonneg.mpr (abs_nonneg _))
  rw [remainderDiscrete_eq_tsum_complex hq0 hq1 hlam0 hlam_pole hM hD ha0 hb0 hsum
    hz0 hz_pole hz_rad N]
  exact remainder_bound_of_vHyper_bound hq0 hq1 hM hD hC_nn hsum hz_rad
    (fun n ↦ vHyperDiscrete q lam n z)
    (fun n ↦ norm_vHyperDiscrete_le_of_sector_complex hq0 hq1 hlam0 hlam_pole n hz0 hsin) N

end Theorem71Bounds

end Papers.arxiv_2611_12688

