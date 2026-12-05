module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Papers.arxiv_2605_31088.CoalescenceMaps
public import Papers.arxiv_2605_31088.OBABOScheme
public import Papers.arxiv_2605_31088.OptimizedControl
public import Papers.arxiv_2605_31088.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Affine
import Papers.arxiv_2605_31088.DiffeoBounds

/-!
# Optimized Trajectory Bounds and Wasserstein-to-TV Regularization for OBABO

Formalization of the force-free operator norm bound (Appendix C), optimized coalescence map
estimates (Section 3.3), the main total variation and Wasserstein-to-TV regularization bounds
(Theorem 3.2, Corollary 3.3, and Theorem 1.1), and force-free maximality (Remark 3.18) from
`arXiv:2605.31088` (*On couplings for kinetic Langevin diffusions* by Nawaf Bou-Rabee, Sonja Cox,
and Roy Schieven) under standard Lean axioms.

## Main declarations

* `opNorm_obaboCovMatrix_inv_sqrt_mul_pow_le`: Proposition C.1, operator-norm bound on
  $\Sigma_{h, n}^{-1/2} A_h^n$.
* `norm_sq_trajectoryCoalescenceMap_sub_le`: Lemma 3.14, squared-distance bound for the coalescence
  map along the optimized trajectory.
* `sum_norm_sq_obaboControlE_le`: Lemma 3.15, force-free control-energy bound.
* `norm_posPart_optimizedTrajectory_le`: Lemma 3.16, position-component bounds along the optimized
  trajectory.
* `obaboTVBoundConst`, `dTV_obaboLaw_le`, `klDiv_obaboLaw_le`: Theorem 3.2 and Remark 3.17,
  explicit total variation and Kullback–Leibler regularization bounds for $n$-step OBABO laws.
* `dTV_obaboMeasureLaw_le_wasserstein`, `dTV_obaboMeasureLaw_le_wasserstein_toReal`: Corollary 3.3,
  Wasserstein-to-TV regularization for arbitrary initial probability measures.
* `dTV_obaboLaw_le_chakMonmarche`: Theorem 1.1, OBABO version of the Chak–Monmarché bound derived
  as a consequence of Theorem 3.2.
* `trajectoryCoalescenceMap_zero_optimized`, `obaboLaw_zero_eq_multivariateGaussian`,
  `dTV_obaboLaw_zero_eq_coalescence`: Remark 3.18, force-free reduction to a deterministic shift
  and exact attainment of the total variation distance.
-/

public section

namespace Papers.arxiv_2605_31088

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal MatrixOrder

/-! ### 1. Force-Free Operator Norm Bound (Proposition C.1) and Lemma 3.15 -/

section PotentialFreeBound

private lemma one_sub_exp_pos' {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    0 < 1 - Real.exp (-γ * h) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

private lemma scalar_one_toEuclideanLin' {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x = c • x := by
  ext i
  change ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x.ofLp) i = c * x i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

private lemma one_toEuclideanLin' {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  have h := scalar_one_toEuclideanLin' (1 : ℝ) x; rwa [one_smul, one_smul] at h

private lemma zero_toEuclideanLin' {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = 0 := by
  have h := scalar_one_toEuclideanLin' (0 : ℝ) x; rwa [zero_smul, zero_smul] at h

private lemma quad_form_psd_trace_le {d : ℕ} {a m q : ℝ} (ha : 0 < a) (hdet : m ^ 2 ≤ a * q)
    (x w : EuclideanSpace ℝ (Fin d)) :
    a * ‖x‖ ^ 2 + 2 * m * ⟪x, w⟫ + q * ‖w‖ ^ 2 ≤ (a + q) * (‖x‖ ^ 2 + ‖w‖ ^ 2) := by
  have hcs : |⟪x, w⟫| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
  have hm_cs : -2 * m * ⟪x, w⟫ ≥ -2 * |m| * (‖x‖ * ‖w‖) := by
    have h1 : m * ⟪x, w⟫ ≤ |m| * (‖x‖ * ‖w‖) :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg m)
    linarith
  have hnonneg : 0 ≤ a * (q * ‖x‖ ^ 2 - 2 * |m| * (‖x‖ * ‖w‖) + a * ‖w‖ ^ 2) := by
    have hid :
        a * (q * ‖x‖ ^ 2 - 2 * |m| * (‖x‖ * ‖w‖) + a * ‖w‖ ^ 2) =
          (a * ‖w‖ - |m| * ‖x‖) ^ 2 + (a * q - m ^ 2) * ‖x‖ ^ 2 := by
      have hsq : |m| ^ 2 = m ^ 2 := sq_abs m
      nlinarith
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
  have hdiv : 0 ≤ q * ‖x‖ ^ 2 - 2 * |m| * (‖x‖ * ‖w‖) + a * ‖w‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hnonneg ha
  linarith

private lemma obaboSigma_det_lower_bound_1 {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    let η := Real.exp (-γ * h)
    let x := γ * h * (n : ℝ)
    (1 / 11 : ℝ) * (h ^ 2 * η / (1 - η) ^ 2) * (x ^ 4 / (1 + x ^ 3)) ≤
      obaboSigmaXX γ h n * obaboSigmaVV γ h n - (obaboSigmaXV γ h n) ^ 2 := by
  intro η x
  rw [obaboSigma_det_eq_obaboAlpha]
  have hlo := obaboAlpha_self_lower_bound hγ hh n
  dsimp only at hlo
  have hs : 0 < γ * h := mul_pos hγ hh
  have hη2 : η ^ 2 = Real.exp (-2 * (γ * h)) := by
    dsimp only [η]; rw [sq, ← Real.exp_add]; ring_nf
  have h3 : η ≤ (1 - η ^ 2) / (2 * γ * h) := by
    have h3' := (auxiliary_exp_bound_3 hs).1
    rw [← hη2, ← neg_mul, ← mul_assoc] at h3'
    dsimp only [η]; linarith
  have h1m : 0 < 1 - η := one_sub_exp_pos' hγ hh
  have hx_nn : 0 ≤ x := by positivity
  calc
    (1 / 11 : ℝ) * (h ^ 2 * η / (1 - η) ^ 2) * (x ^ 4 / (1 + x ^ 3)) =
        (h ^ 2 / (1 - η) ^ 2) * ((1 / 11 : ℝ) * η * (x ^ 4 / (1 + x ^ 3))) := by ring
    _ ≤ (h ^ 2 / (1 - η) ^ 2) *
          ((1 / 11 : ℝ) * ((1 - η ^ 2) / (2 * γ * h)) * (x ^ 4 / (1 + x ^ 3))) := by
      gcongr
    _ ≤ (h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n := by gcongr

private lemma obaboSigma_det_lower_bound_2 {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    let x := γ * h * (n : ℝ)
    (1 / (22 * γ ^ 2)) * (x ^ 4 / (1 + x ^ 3)) ≤
      obaboSigmaXX γ h n * obaboSigmaVV γ h n - (obaboSigmaXV γ h n) ^ 2 := by
  intro x
  rw [obaboSigma_det_eq_obaboAlpha]
  set η := Real.exp (-γ * h)
  have hlo := obaboAlpha_self_lower_bound hγ hh n
  dsimp only at hlo
  have h1m : 0 < 1 - η := one_sub_exp_pos' hγ hh
  have hη_pos : 0 < η := Real.exp_pos _
  have h1m_le : 1 - η ≤ γ * h := by
    have := Real.add_one_le_exp (-γ * h); dsimp only [η]; linarith
  have hfac : 1 / (2 * γ ^ 2) ≤ (h ^ 2 / (1 - η) ^ 2) * ((1 - η ^ 2) / (2 * γ * h)) := by
    have hsimp : (h ^ 2 / (1 - η) ^ 2) * ((1 - η ^ 2) / (2 * γ * h)) =
        h * (1 + η) / (2 * γ * (1 - η)) := by
      have h1m_ne : 1 - η ≠ 0 := h1m.ne'
      have hh_ne : h ≠ 0 := hh.ne'
      have hγ_ne : γ ≠ 0 := hγ.ne'
      field_simp [h1m_ne, hh_ne, hγ_ne]; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * γ * (1 - η) ≤ 2 * γ ^ 2 * h := by nlinarith
    have hmul2 : 2 * γ ^ 2 * h ≤ 2 * γ ^ 2 * (h * (1 + η)) := by
      have hnn : 0 ≤ 2 * γ ^ 2 * h * η := by positivity
      linarith
    linarith
  have hx_nn : 0 ≤ x := by positivity
  calc
    (1 / (22 * γ ^ 2)) * (x ^ 4 / (1 + x ^ 3)) =
        (1 / 11 : ℝ) * (1 / (2 * γ ^ 2)) * (x ^ 4 / (1 + x ^ 3)) := by ring
    _ ≤ (1 / 11 : ℝ) * ((h ^ 2 / (1 - η) ^ 2) * ((1 - η ^ 2) / (2 * γ * h))) *
          (x ^ 4 / (1 + x ^ 3)) := by gcongr
    _ = (h ^ 2 / (1 - η) ^ 2) *
          ((1 / 11 : ℝ) * ((1 - η ^ 2) / (2 * γ * h)) * (x ^ 4 / (1 + x ^ 3))) := by ring
    _ ≤ (h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n := by gcongr

/-- **Proposition C.1** (`\label{prop: potential free operator norm bound}`): operator-norm upper
bound on $\Sigma_{h, n}^{-1/2} A_h^n$ for $\gamma, h > 0$ and $n > 0$:
$$\bigl\|\Sigma_{h, n}^{-1/2} A_h^n\bigr\| \le
\left(\frac{44}{\gamma (h n)^3} + \frac{264 + 44\gamma^2}{\gamma h n}\right)^{1/2}.$$ -/
theorem opNorm_obaboCovMatrix_inv_sqrt_mul_pow_le {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) :
    ‖(((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
        (obaboA d γ h) ^ n).toEuclideanLin).toContinuousLinearMap‖ ≤
      √(44 / (γ * (h * (n : ℝ)) ^ 3) + (264 + 44 * γ ^ 2) / (γ * h * (n : ℝ))) := by
  set η := Real.exp (-γ * h)
  set x := γ * h * (n : ℝ)
  set b := obaboMeanB γ h n
  set c := obaboMeanC γ h n
  set sxx := obaboSigmaXX γ h n
  set sxv := obaboSigmaXV γ h n
  set svv := obaboSigmaVV γ h n
  set D := sxx * svv - sxv ^ 2
  have h1m_pos : 0 < 1 - η := one_sub_exp_pos' hγ hh
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt : η < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hx_pos : 0 < x := mul_pos (mul_pos hγ hh) (Nat.cast_pos.mpr hn)
  have hD_pos : 0 < D := obaboSigma_det_pos hγ hh hn
  have hηn_exp : η ^ n = Real.exp (-x) := by
    dsimp only [η, x]; rw [← Real.exp_nat_mul]; ring_nf
  have hη2n_exp : η ^ (2 * n) = Real.exp (-(2 * x)) := by
    dsimp only [η, x]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hηn_lt : η ^ n < 1 := pow_lt_one₀ hη_pos.le hη_lt hn.ne'
  have hsvv_pos : 0 < svv := by
    dsimp only [svv]; rw [obaboSigmaVV_def]
    have hlt : η ^ (2 * n) < 1 := pow_lt_one₀ hη_pos.le hη_lt (by omega)
    linarith
  have hb_nn : 0 ≤ b := by
    dsimp only [b]; rw [obaboMeanB_def]
    have h1 : 0 ≤ 1 - η ^ n := sub_nonneg.mpr hηn_lt.le
    positivity
  have hc_nn : 0 ≤ c := by dsimp only [c]; rw [obaboMeanC_def]; positivity
  have hsxv_nn : 0 ≤ sxv := by dsimp only [sxv]; rw [obaboSigmaXV_def]; positivity
  have hsvv_le : svv ≤ 2 * x / (1 + x) := by
    have h1 := (auxiliary_exp_bound_1 (by positivity : 0 ≤ 2 * x)).2
    dsimp only [svv]; rw [obaboSigmaVV_def, hη2n_exp]
    have hsimp : 2 * (2 * x) / (2 + 2 * x) = 2 * x / (1 + x) := by
      have h1x : 1 + x ≠ 0 := by positivity
      have h2x : 2 + 2 * x ≠ 0 := by positivity
      field_simp [h1x, h2x]
    linarith
  have hterm_b : b ^ 2 * svv / D ≤ 88 / x := by
    have hb2 : b ^ 2 ≤ (h ^ 2 * η / (1 - η) ^ 2) * (4 * x ^ 2 / (2 + x) ^ 2) := by
      have hhalf : Real.exp (-γ * h / 2) ^ 2 = η := by
        dsimp only [η]; rw [sq, ← Real.exp_add]; ring_nf
      have h1 := (auxiliary_exp_bound_1 hx_pos.le).2
      rw [← hηn_exp] at h1
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hηn_lt.le) h1 2
      have hb_sq_eq : b ^ 2 = (h ^ 2 * η / (1 - η) ^ 2) * (1 - η ^ n) ^ 2 := by
        dsimp only [b]; rw [obaboMeanB_def, mul_pow, div_pow, mul_pow, hhalf]
      rw [hb_sq_eq]
      calc
        (h ^ 2 * η / (1 - η) ^ 2) * (1 - η ^ n) ^ 2
            ≤ (h ^ 2 * η / (1 - η) ^ 2) * ((2 * x / (2 + x)) ^ 2) := by gcongr
        _ = (h ^ 2 * η / (1 - η) ^ 2) * (4 * x ^ 2 / (2 + x) ^ 2) := by rw [div_pow]; ring
    have hnum : b ^ 2 * svv ≤ (h ^ 2 * η / (1 - η) ^ 2) * (8 * x ^ 3 / (1 + x ^ 3)) := by
      have hden_cmp : 1 + x ^ 3 ≤ (2 + x) ^ 2 * (1 + x) := by
        have hnn : 0 ≤ 3 + 8 * x + 5 * x ^ 2 := by positivity
        nlinarith [sq_nonneg x]
      calc
        b ^ 2 * svv ≤ ((h ^ 2 * η / (1 - η) ^ 2) * (4 * x ^ 2 / (2 + x) ^ 2)) *
              (2 * x / (1 + x)) :=
            mul_le_mul hb2 hsvv_le hsvv_pos.le (by positivity)
        _ = (h ^ 2 * η / (1 - η) ^ 2) * (8 * x ^ 3 / ((2 + x) ^ 2 * (1 + x))) := by
            rw [mul_assoc, div_mul_div_comm]; ring
        _ ≤ (h ^ 2 * η / (1 - η) ^ 2) * (8 * x ^ 3 / (1 + x ^ 3)) := by gcongr
    have hD1 := obaboSigma_det_lower_bound_1 hγ hh n
    dsimp only at hD1
    rw [div_le_iff₀ hD_pos]
    calc
      b ^ 2 * svv ≤ (h ^ 2 * η / (1 - η) ^ 2) * (8 * x ^ 3 / (1 + x ^ 3)) := hnum
      _ = (88 / x) * ((1 / 11 : ℝ) * (h ^ 2 * η / (1 - η) ^ 2) * (x ^ 4 / (1 + x ^ 3))) := by
        have hx_ne : x ≠ 0 := hx_pos.ne'
        field_simp [hx_ne]; ring
      _ ≤ (88 / x) * D := by gcongr
  have hterm_1 : svv / D ≤ 44 / (γ * (h * (n : ℝ)) ^ 3) + 44 * γ / (h * (n : ℝ)) := by
    have hD2 := obaboSigma_det_lower_bound_2 hγ hh n
    dsimp only at hD2
    have hfac : (1 + x ^ 3) / (1 + x) ≤ 1 + x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hid : (1 + x ^ 2) * (1 + x) - (1 + x ^ 3) = x + x ^ 2 := by ring
      have hnn : 0 ≤ x + x ^ 2 := by positivity
      linarith
    have h1 : svv / D ≤ (44 * γ ^ 2 / x ^ 3) * (1 + x ^ 2) := by
      rw [div_le_iff₀ hD_pos]
      calc
        svv ≤ 2 * x / (1 + x) := hsvv_le
        _ = (44 * γ ^ 2 / x ^ 3) * ((1 + x ^ 3) / (1 + x)) *
              ((1 / (22 * γ ^ 2)) * (x ^ 4 / (1 + x ^ 3))) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'
          have hγ_ne : γ ≠ 0 := hγ.ne'
          have h1x3 : 1 + x ^ 3 ≠ 0 := by positivity
          field_simp [hx_ne, hγ_ne, h1x3]; ring
        _ ≤ (44 * γ ^ 2 / x ^ 3) * (1 + x ^ 2) * D := by
          refine mul_le_mul ?_ hD2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hfac (by positivity)
    have hrhs : (44 * γ ^ 2 / x ^ 3) * (1 + x ^ 2) =
        44 / (γ * (h * (n : ℝ)) ^ 3) + 44 * γ / (h * (n : ℝ)) := by
      dsimp only [x]
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hh_ne : h ≠ 0 := hh.ne'
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hγ_ne, hh_ne, hn_ne]
    linarith
  have hterm_c : c ^ 2 * sxx / D ≤ 176 / x := by
    have hc2 : c ^ 2 ≤ 6 * η / (1 + x ^ 3) := by
      have h2 := (auxiliary_exp_bound_2 hx_pos.le).2
      have hηn_le_η : η ^ n ≤ η := by
        calc
          η ^ n ≤ η ^ 1 := pow_le_pow_of_le_one hη_pos.le hη_lt.le hn
          _ = η := pow_one η
      have hden : 1 + x ^ 3 ≤ 6 + x ^ 3 := by linarith
      dsimp only [c]; rw [obaboMeanC_def]
      calc
        (η ^ n) ^ 2 = η ^ n * Real.exp (-x) := by rw [sq, ← hηn_exp]
        _ ≤ η * (6 / (6 + x ^ 3)) :=
          mul_le_mul hηn_le_η h2 (Real.exp_pos _).le hη_pos.le
        _ = 6 * η / (6 + x ^ 3) := by ring
        _ ≤ 6 * η / (1 + x ^ 3) := by gcongr
    have hsxx_le : sxx ≤ (8 / 3 : ℝ) * (h ^ 2 / (1 - η) ^ 2) * x ^ 3 := by
      set a := (1 - η ^ 2) / (2 * γ * h)
      have hs_pos : 0 < γ * h := mul_pos hγ hh
      have hη2 : η ^ 2 = Real.exp (-2 * (γ * h)) := by
        dsimp only [η]; rw [sq, ← Real.exp_add]; ring_nf
      have hab_hi : a - η ≤ (2 / 3 : ℝ) * x ^ 2 := by
        have h3' := (auxiliary_exp_bound_3 hs_pos).2
        rw [← hη2, ← neg_mul, ← mul_assoc] at h3'
        have hsx : γ * h ≤ x := by
          dsimp only [x]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        have hsq : (γ * h) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs_pos.le hsx 2
        dsimp only [a, η]; nlinarith
      have h5 := auxiliary_exp_bound_5 (a := a) hη_pos.le hx_pos.le
      have h2ax : 2 * a * x = (1 - η ^ 2) * (n : ℝ) := by
        dsimp only [a, x]; have hs_ne : γ * h ≠ 0 := hs_pos.ne'; field_simp [hs_ne]
      have hbrack :
          (1 - η ^ 2) * (n : ℝ) - 4 * η * (1 - η ^ n) + η * (1 - η ^ (2 * n)) ≤
            (8 / 3 : ℝ) * x ^ 3 := by
        rw [← h2ax, hηn_exp, hη2n_exp, show -(2 * x) = -2 * x by ring]
        calc
          2 * a * x - 4 * η * (1 - Real.exp (-x)) + η * (1 - Real.exp (-2 * x))
              ≤ 2 * (a - η) * x + 4 / 3 * η * x ^ 3 := h5
          _ ≤ 2 * ((2 / 3 : ℝ) * x ^ 2) * x + 4 / 3 * 1 * x ^ 3 := by
            have h1 : 2 * (a - η) * x ≤ 2 * ((2 / 3 : ℝ) * x ^ 2) * x := by nlinarith
            have h2 : 4 / 3 * η * x ^ 3 ≤ 4 / 3 * 1 * x ^ 3 := by
              have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx_pos.le 3
              nlinarith
            linarith
          _ = (8 / 3 : ℝ) * x ^ 3 := by ring
      dsimp only [sxx]; rw [obaboSigmaXX_def]
      calc
        (h ^ 2 / (1 - η) ^ 2) *
              ((1 - η ^ 2) * (n : ℝ) - 4 * η * (1 - η ^ n) + η * (1 - η ^ (2 * n)))
            ≤ (h ^ 2 / (1 - η) ^ 2) * ((8 / 3 : ℝ) * x ^ 3) := by gcongr
        _ = (8 / 3 : ℝ) * (h ^ 2 / (1 - η) ^ 2) * x ^ 3 := by ring
    have hsxx_nn : 0 ≤ sxx := by
      have hprod : 0 ≤ sxx * svv := le_trans (sq_nonneg sxv) (sub_nonneg.mp hD_pos.le)
      exact nonneg_of_mul_nonneg_left hprod hsvv_pos
    have hD1 := obaboSigma_det_lower_bound_1 hγ hh n
    dsimp only at hD1
    rw [div_le_iff₀ hD_pos]
    calc
      c ^ 2 * sxx ≤ (6 * η / (1 + x ^ 3)) * ((8 / 3 : ℝ) * (h ^ 2 / (1 - η) ^ 2) * x ^ 3) :=
        mul_le_mul hc2 hsxx_le hsxx_nn (by positivity)
      _ = (176 / x) * ((1 / 11 : ℝ) * (h ^ 2 * η / (1 - η) ^ 2) * (x ^ 4 / (1 + x ^ 3))) := by
        have hx_ne : x ≠ 0 := hx_pos.ne'
        field_simp [hx_ne]; ring
      _ ≤ (176 / x) * D := by gcongr
  have htrace_le :
      ((1 + b ^ 2) * svv + c ^ 2 * sxx) / D ≤
        44 / (γ * (h * (n : ℝ)) ^ 3) + (264 + 44 * γ ^ 2) / (γ * h * (n : ℝ)) := by
    have hsplit :
        ((1 + b ^ 2) * svv + c ^ 2 * sxx) / D = svv / D + b ^ 2 * svv / D + c ^ 2 * sxx / D := by
      ring
    have hrhs_eq :
        44 / (γ * (h * (n : ℝ)) ^ 3) + 44 * γ / (h * (n : ℝ)) + 88 / x + 176 / x =
          44 / (γ * (h * (n : ℝ)) ^ 3) + (264 + 44 * γ ^ 2) / (γ * h * (n : ℝ)) := by
      dsimp only [x]
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hh_ne : h ≠ 0 := hh.ne'
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hγ_ne, hh_ne, hn_ne]; ring
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq_eq :
      ‖(((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
          (obaboA d γ h) ^ n).toEuclideanLin).toContinuousLinearMap v‖ ^ 2 =
        ⟪((obaboA d γ h) ^ n).toEuclideanLin v,
          (obaboCovMatrix d γ h n)⁻¹.toEuclideanLin (((obaboA d γ h) ^ n).toEuclideanLin v)⟫ := by
    change ‖((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
        (obaboA d γ h) ^ n).toEuclideanLin v‖ ^ 2 = _
    rw [← sum_norm_sq_obaboControlE_eq_norm_sq_inv_sqrt hγ hh hn v,
      sum_norm_sq_obaboControlE_eq_inner hγ hh hn v]
  have hquad_le :
      ⟪((obaboA d γ h) ^ n).toEuclideanLin v,
          (obaboCovMatrix d γ h n)⁻¹.toEuclideanLin (((obaboA d γ h) ^ n).toEuclideanLin v)⟫ ≤
        (((1 + b ^ 2) * svv + c ^ 2 * sxx) / D) * ‖v‖ ^ 2 := by
    set x_v := posPart v
    set w_v := velPart v
    have hAn_v : ((obaboA d γ h) ^ n).toEuclideanLin v = mkPhase (x_v + b • w_v) (c • w_v) := by
      conv_lhs => rw [← mkPhase_posPart_velPart v]
      rw [obaboA_pow hγ hh n, blockMatrix_toEuclideanLin_mkPhase, one_toEuclideanLin',
        scalar_one_toEuclideanLin', zero_toEuclideanLin', scalar_one_toEuclideanLin', zero_add]
    have hInv_v :
        (obaboCovMatrix d γ h n)⁻¹.toEuclideanLin (mkPhase (x_v + b • w_v) (c • w_v)) =
          mkPhase ((svv / D) • (x_v + b • w_v) + (-sxv / D) • (c • w_v))
            ((-sxv / D) • (x_v + b • w_v) + (sxx / D) • (c • w_v)) := by
      rw [obaboCovMatrix_inv_eq_blockMatrix hγ hh hn, blockMatrix_toEuclideanLin_mkPhase]
      simp only [scalar_one_toEuclideanLin']
      rfl
    rw [hAn_v, hInv_v, inner_mkPhase]
    have hexpand :
        ⟪x_v + b • w_v, (svv / D) • (x_v + b • w_v) + (-sxv / D) • (c • w_v)⟫ +
            ⟪c • w_v, (-sxv / D) • (x_v + b • w_v) + (sxx / D) • (c • w_v)⟫ =
          (svv * ‖x_v‖ ^ 2 + 2 * (b * svv - c * sxv) * ⟪x_v, w_v⟫ +
            (b ^ 2 * svv - 2 * b * c * sxv + c ^ 2 * sxx) * ‖w_v‖ ^ 2) / D := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, conj_trivial]
      rw [real_inner_comm w_v x_v]
      ring
    rw [hexpand]
    have hdet_psd :
        (b * svv - c * sxv) ^ 2 ≤ svv * (b ^ 2 * svv - 2 * b * c * sxv + c ^ 2 * sxx) := by
      have hid :
          svv * (b ^ 2 * svv - 2 * b * c * sxv + c ^ 2 * sxx) - (b * svv - c * sxv) ^ 2 =
            c ^ 2 * D := by dsimp only [D]; ring
      have hnn : 0 ≤ c ^ 2 * D := mul_nonneg (sq_nonneg c) hD_pos.le
      linarith
    have htr := quad_form_psd_trace_le hsvv_pos hdet_psd x_v w_v
    have hcross_le :
        svv + (b ^ 2 * svv - 2 * b * c * sxv + c ^ 2 * sxx) ≤ (1 + b ^ 2) * svv + c ^ 2 * sxx := by
      have hnn : 0 ≤ 2 * b * c * sxv := by positivity
      linarith
    have hnorm_v : ‖x_v‖ ^ 2 + ‖w_v‖ ^ 2 = ‖v‖ ^ 2 := (norm_sq_phaseSpace v).symm
    rw [hnorm_v] at htr
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    calc
      svv * ‖x_v‖ ^ 2 + 2 * (b * svv - c * sxv) * ⟪x_v, w_v⟫ +
            (b ^ 2 * svv - 2 * b * c * sxv + c ^ 2 * sxx) * ‖w_v‖ ^ 2
          ≤ (svv + (b ^ 2 * svv - 2 * b * c * sxv + c ^ 2 * sxx)) * ‖v‖ ^ 2 := htr
      _ ≤ ((1 + b ^ 2) * svv + c ^ 2 * sxx) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcross_le (sq_nonneg _)
  have hsq_le :
      ‖(((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
          (obaboA d γ h) ^ n).toEuclideanLin).toContinuousLinearMap v‖ ^ 2 ≤
        (√(44 / (γ * (h * (n : ℝ)) ^ 3) + (264 + 44 * γ ^ 2) / (γ * h * (n : ℝ))) * ‖v‖) ^ 2 := by
    rw [hsq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    exact hquad_le.trans (mul_le_mul_of_nonneg_right htrace_le (sq_nonneg _))
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Lemma 3.15** (`\label{lemma: potential free part bound}`): force-free control-energy bound
$$\sum_{k=0}^{n-1} \|E_k\|^2 \le
\left(\frac{44}{\gamma (h n)^3} + \frac{264 + 44\gamma^2}{\gamma h n}\right) \|\tilde z - z\|^2$$
for $\gamma, h > 0$ and $n > 0$. -/
theorem sum_norm_sq_obaboControlE_le {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (z zTilde : PhaseSpace d) :
    ∑ k : Fin n, ‖obaboControlE d γ h n (zTilde - z) k‖ ^ 2 ≤
      (44 / (γ * (h * (n : ℝ)) ^ 3) + (264 + 44 * γ ^ 2) / (γ * h * (n : ℝ))) *
        ‖zTilde - z‖ ^ 2 := by
  let T := (((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
    (obaboA d γ h) ^ n).toEuclideanLin).toContinuousLinearMap
  have hnorm_le : ‖T (zTilde - z)‖ ≤
      √(44 / (γ * (h * (n : ℝ)) ^ 3) + (264 + 44 * γ ^ 2) / (γ * h * (n : ℝ))) *
        ‖zTilde - z‖ :=
    (T.le_opNorm (zTilde - z)).trans
      (mul_le_mul_of_nonneg_right (opNorm_obaboCovMatrix_inv_sqrt_mul_pow_le hγ hh hn)
        (norm_nonneg _))
  rw [sum_norm_sq_obaboControlE_eq_norm_sq_inv_sqrt hγ hh hn (zTilde - z)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq

end PotentialFreeBound

/-! ### 2. Coalescence Map Squared Distance (Lemma 3.14) and Trajectory Bound (Lemma 3.16) -/

section OptimizedTrajectoryBounds

private lemma obaboLInv_grad_perturbation {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (dgk dgk1 : EuclideanSpace ℝ (Fin d)) :
    (obaboLInv d γ h).toEuclideanLin
        ((h / 2) • mkPhase (h • dgk) (Real.exp (-γ * h / 2) • (dgk + dgk1))) =
      mkPhase ((h / (2 * √(1 - Real.exp (-γ * h)))) • dgk)
        ((h * Real.exp (-γ * h / 2) / (2 * √(1 - Real.exp (-γ * h)))) • dgk1) := by
  have hs_ne : √(1 - Real.exp (-γ * h)) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_exp_pos' hγ hh)).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  rw [obaboLInv_toEuclideanLin]
  apply phaseSpace_ext
  · simp only [posPart_mkPhase, posPart_smul, smul_smul]
    congr 1
    field_simp [hs_ne, hh_ne]
  · simp only [velPart_mkPhase, posPart_mkPhase, posPart_smul, velPart_smul, smul_smul, smul_add]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs_ne, hh_ne]; ring

private lemma norm_sq_add_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_sq_real a b
  have h2 := norm_add_sq_real a b
  have hnn : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  linarith

/-- **Lemma 3.14** (`\label{lem: coalescence map square distance}`): deterministic upper bound on
$|\Psi^n_{z, \tilde z}(\xi) - \xi|^2$ for the trajectory-based coalescence map built from
`optimizedTrajectory` when the force field `gradU` is $L$-Lipschitz. -/
theorem norm_sq_trajectoryCoalescenceMap_sub_le {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hL : LipschitzWith L gradU) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z zTilde : PhaseSpace d) (ξ : NoiseSpace d n) :
    ‖trajectoryCoalescenceMap gradU γ h n z zTilde
        (optimizedTrajectory d γ h n (zTilde - z)) ξ - ξ‖ ^ 2 ≤
      2 * ∑ k : Fin n, ‖obaboControlE d γ h n (zTilde - z) k‖ ^ 2 +
        (h ^ 2 * (L : ℝ) ^ 2 / (1 - Real.exp (-γ * h))) *
          ∑ k : Fin n, ‖posPart (optimizedTrajectory d γ h n (zTilde - z) k.castSucc)‖ ^ 2 := by
  set y := optimizedTrajectory d γ h n (zTilde - z)
  set η := Real.exp (-γ * h)
  have h1m_pos : 0 < 1 - η := one_sub_exp_pos' hγ hh
  have hη_le : η ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hhalf_sq : Real.exp (-γ * h / 2) ^ 2 = η := by
    dsimp only [η]; rw [sq, ← Real.exp_add]; ring_nf
  have hstep_le : ∀ k : Fin n,
      ‖noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ - ξ) k‖ ^ 2 ≤
        2 * ‖obaboControlE d γ h n (zTilde - z) k‖ ^ 2 +
          (h ^ 2 * (L : ℝ) ^ 2 / (2 * (1 - η))) *
            (‖posPart (y k.castSucc)‖ ^ 2 + η * ‖posPart (y k.succ)‖ ^ 2) := by
    intro k
    let zk := obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)
    let zk1 := obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)
    let dgk := gradU (posPart (zk + y k.castSucc)) - gradU (posPart zk)
    let dgk1 := gradU (posPart (zk1 + y k.succ)) - gradU (posPart zk1)
    have hdiff :
        noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ - ξ) k =
          -obaboControlE d γ h n (zTilde - z) k +
            mkPhase ((h / (2 * √(1 - η))) • dgk)
              ((h * Real.exp (-γ * h / 2) / (2 * √(1 - η))) • dgk1) := by
      have hsub_step :
          noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ - ξ) k =
            noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ) k - noiseStep ξ k := by
        ext s; rfl
      rw [hsub_step, trajectoryCoalescenceMap_step_eq, trajectoryCoalescenceMapStep_def,
        add_sub_cancel_left]
      have hy_step :
          y k.succ - (obaboA d γ h).toEuclideanLin (y k.castSucc) =
            -((obaboL d γ h).toEuclideanLin (obaboControlE d γ h n (zTilde - z) k)) := by
        dsimp only [y]; rw [optimizedTrajectory_succ]; abel
      rw [map_add, hy_step, map_neg, obaboLInv_toEuclideanLin_obaboL hγ hh]
      congr 1
      exact obaboLInv_grad_perturbation hγ hh dgk dgk1
    rw [hdiff]
    have hsplit := norm_sq_add_le_two_mul_add (-obaboControlE d γ h n (zTilde - z) k)
      (mkPhase ((h / (2 * √(1 - η))) • dgk)
        ((h * Real.exp (-γ * h / 2) / (2 * √(1 - η))) • dgk1))
    rw [norm_neg, norm_sq_mkPhase, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs] at hsplit
    have hc1 : (h / (2 * √(1 - η))) ^ 2 = h ^ 2 / (4 * (1 - η)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt h1m_pos.le]; ring
    have hc2 : (h * Real.exp (-γ * h / 2) / (2 * √(1 - η))) ^ 2 =
        h ^ 2 * η / (4 * (1 - η)) := by
      rw [div_pow, mul_pow, mul_pow, hhalf_sq, Real.sq_sqrt h1m_pos.le]; ring
    rw [hc1, hc2] at hsplit
    have hdgk : ‖dgk‖ ≤ (L : ℝ) * ‖posPart (y k.castSucc)‖ := by
      have h := hL.norm_sub_le (posPart (zk + y k.castSucc)) (posPart zk)
      rwa [posPart_add, add_sub_cancel_left] at h
    have hdgk1 : ‖dgk1‖ ≤ (L : ℝ) * ‖posPart (y k.succ)‖ := by
      have h := hL.norm_sub_le (posPart (zk1 + y k.succ)) (posPart zk1)
      rwa [posPart_add, add_sub_cancel_left] at h
    have hdgk_sq : ‖dgk‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖posPart (y k.castSucc)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdgk 2
      rwa [mul_pow] at hsq
    have hdgk1_sq : ‖dgk1‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖posPart (y k.succ)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdgk1 2
      rwa [mul_pow] at hsq
    have hpart2 :
        2 * (h ^ 2 / (4 * (1 - η)) * ‖dgk‖ ^ 2 + h ^ 2 * η / (4 * (1 - η)) * ‖dgk1‖ ^ 2) ≤
          h ^ 2 * (L : ℝ) ^ 2 / (2 * (1 - η)) *
            (‖posPart (y k.castSucc)‖ ^ 2 + η * ‖posPart (y k.succ)‖ ^ 2) := by
      have hη_nn : 0 ≤ η := (Real.exp_pos _).le
      have h1 : h ^ 2 / (4 * (1 - η)) * ‖dgk‖ ^ 2 ≤
          h ^ 2 / (4 * (1 - η)) * ((L : ℝ) ^ 2 * ‖posPart (y k.castSucc)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdgk_sq (by positivity)
      have h2 : h ^ 2 * η / (4 * (1 - η)) * ‖dgk1‖ ^ 2 ≤
          h ^ 2 * η / (4 * (1 - η)) * ((L : ℝ) ^ 2 * ‖posPart (y k.succ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdgk1_sq (by positivity)
      calc
        2 * (h ^ 2 / (4 * (1 - η)) * ‖dgk‖ ^ 2 + h ^ 2 * η / (4 * (1 - η)) * ‖dgk1‖ ^ 2)
            ≤ 2 * (h ^ 2 / (4 * (1 - η)) * ((L : ℝ) ^ 2 * ‖posPart (y k.castSucc)‖ ^ 2) +
                h ^ 2 * η / (4 * (1 - η)) * ((L : ℝ) ^ 2 * ‖posPart (y k.succ)‖ ^ 2)) := by
              linarith
        _ = h ^ 2 * (L : ℝ) ^ 2 / (2 * (1 - η)) *
              (‖posPart (y k.castSucc)‖ ^ 2 + η * ‖posPart (y k.succ)‖ ^ 2) := by
            have h1m_ne : 1 - η ≠ 0 := h1m_pos.ne'
            field_simp [h1m_ne]; ring
    linarith
  rw [norm_sq_noiseSpace]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep_le k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hshift :
      ∑ k : Fin n, ‖posPart (y k.succ)‖ ^ 2 ≤ ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 := by
    let f : Fin (n + 1) → ℝ := fun j ↦ ‖posPart (y j)‖ ^ 2
    have hcast := Fin.sum_univ_castSucc f
    have hsucc := Fin.sum_univ_succ f
    have hlast : f (Fin.last n) = 0 := by
      dsimp only [f, y]
      have hyn : optimizedTrajectory d γ h n (zTilde - z) (Fin.last n) = 0 :=
        optimizedTrajectory_last hγ hh hn (zTilde - z)
      have hp0 : posPart (0 : PhaseSpace d) = 0 := by ext i; rfl
      rw [hyn, hp0, norm_zero, zero_pow two_ne_zero]
    have hf0 : 0 ≤ f 0 := sq_nonneg _
    change ∑ k : Fin n, f k.succ ≤ ∑ k : Fin n, f k.castSucc
    linarith
  have hcomb :
      ∑ k : Fin n, (‖posPart (y k.castSucc)‖ ^ 2 + η * ‖posPart (y k.succ)‖ ^ 2) ≤
        2 * ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : η * ∑ k : Fin n, ‖posPart (y k.succ)‖ ^ 2 ≤
        1 * ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 :=
      mul_le_mul hη_le hshift (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
    linarith
  have hcoeff_nn : 0 ≤ h ^ 2 * (L : ℝ) ^ 2 / (2 * (1 - η)) := by positivity
  have hterm2 := mul_le_mul_of_nonneg_left hcomb hcoeff_nn
  have hsimp :
      h ^ 2 * (L : ℝ) ^ 2 / (2 * (1 - η)) * (2 * ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2) =
        h ^ 2 * (L : ℝ) ^ 2 / (1 - η) * ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 := by
    have h1m_ne : 1 - η ≠ 0 := h1m_pos.ne'
    field_simp [h1m_ne]
  linarith

/-- **Lemma 3.16** (`\label{lemma: potential part bound}`): uniform upper bounds on the position
component $u_k = \mathrm{posPart}(y_k)$ along `optimizedTrajectory` for $\gamma, h > 0$, $n > 0$,
and all $k \in \{0, \dots, n\}$:
$$\|u_k\| \le \|\Delta x\| + \frac{h e^{-\gamma h/2}}{1 - e^{-\gamma h}}(1 - e^{-\gamma h n})
\|\Delta v\| \le 2\left(1 + \frac{h n}{2 + \gamma h n}\right)\|\Delta z\|.$$ -/
theorem norm_posPart_optimizedTrajectory_le {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (z zTilde : PhaseSpace d) (k : Fin (n + 1)) :
    ‖posPart (optimizedTrajectory d γ h n (zTilde - z) k)‖ ≤
        ‖posPart (zTilde - z)‖ +
          (h * Real.exp (-γ * h / 2) / (1 - Real.exp (-γ * h))) *
            (1 - Real.exp (-γ * h * (n : ℝ))) * ‖velPart (zTilde - z)‖ ∧
      ‖posPart (zTilde - z)‖ +
          (h * Real.exp (-γ * h / 2) / (1 - Real.exp (-γ * h))) *
            (1 - Real.exp (-γ * h * (n : ℝ))) * ‖velPart (zTilde - z)‖ ≤
        2 * (1 + h * (n : ℝ) / (2 + γ * h * (n : ℝ))) * ‖zTilde - z‖ := by
  set η := Real.exp (-γ * h)
  have h1m_pos : 0 < 1 - η := one_sub_exp_pos' hγ hh
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt : η < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hηn_eq : η ^ n = Real.exp (-γ * h * (n : ℝ)) := by
    dsimp only [η]; rw [← Real.exp_nat_mul]; ring_nf
  have h1mηn_nn : 0 ≤ 1 - η ^ n := sub_nonneg.mpr (pow_le_one₀ hη_pos.le hη_lt.le)
  refine ⟨?_, ?_⟩
  · have hu := posPart_optimizedTrajectory_eq hγ hh hn (zTilde - z) k
    dsimp only at hu
    rw [hu]
    set r : Fin (n + 1) := ⟨n - k.1, by omega⟩
    have hα_mono := monotone_obaboAlpha hγ hh n
    have hβ_mono := monotone_obaboBeta hγ hh n
    have hα_pos : 0 < obaboAlpha γ h n n := obaboAlpha_self_pos hγ hh hn
    have hα_nn : 0 ≤ obaboAlpha γ h n r.1 := by
      have := hα_mono (Fin.zero_le r); simpa [obaboAlpha_zero] using this
    have hα_le : obaboAlpha γ h n r.1 ≤ obaboAlpha γ h n n :=
      hα_mono (show r ≤ Fin.last n from Fin.le_last r)
    have hβ_nn : 0 ≤ obaboBeta γ h n r.1 := by
      have := hβ_mono (Fin.zero_le r); simpa [obaboBeta_zero] using this
    have hβ_le : obaboBeta γ h n r.1 ≤ obaboBeta γ h n n :=
      hβ_mono (show r ≤ Fin.last n from Fin.le_last r)
    have hβn : η ^ n * obaboBeta γ h n n = (1 - η ^ n) * obaboAlpha γ h n n :=
      obaboBeta_self γ h n
    have hc1 : |obaboAlpha γ h n r.1 / obaboAlpha γ h n n| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hα_nn hα_pos.le)]
      exact (div_le_one hα_pos).mpr hα_le
    have hc2 :
        |(η ^ n * obaboBeta γ h n r.1 - (1 - η ^ n) * obaboAlpha γ h n r.1) /
          obaboAlpha γ h n n| ≤ 1 - η ^ n := by
      rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos, abs_le]
      have hmul_lo : 0 ≤ η ^ n * obaboBeta γ h n r.1 := mul_nonneg (pow_nonneg hη_pos.le _) hβ_nn
      have hmul_hi : η ^ n * obaboBeta γ h n r.1 ≤ (1 - η ^ n) * obaboAlpha γ h n n := by
        rw [← hβn]; exact mul_le_mul_of_nonneg_left hβ_le (pow_nonneg hη_pos.le _)
      have hα_prod_nn : 0 ≤ (1 - η ^ n) * obaboAlpha γ h n r.1 := mul_nonneg h1mηn_nn hα_nn
      have hα_prod_le : (1 - η ^ n) * obaboAlpha γ h n r.1 ≤ (1 - η ^ n) * obaboAlpha γ h n n :=
        mul_le_mul_of_nonneg_left hα_le h1mηn_nn
      constructor <;> linarith
    have htri := norm_sub_le
      ((obaboAlpha γ h n r.1 / obaboAlpha γ h n n) • posPart (zTilde - z))
      (((h * Real.exp (-γ * h / 2) / (1 - η)) *
        ((η ^ n * obaboBeta γ h n r.1 - (1 - η ^ n) * obaboAlpha γ h n r.1) /
          obaboAlpha γ h n n)) • velPart (zTilde - z))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ h * Real.exp (-γ * h / 2) / (1 - η))] at htri
    have h1 : |obaboAlpha γ h n r.1 / obaboAlpha γ h n n| * ‖posPart (zTilde - z)‖ ≤
        ‖posPart (zTilde - z)‖ := by
      simpa using mul_le_mul_of_nonneg_right hc1 (norm_nonneg (posPart (zTilde - z)))
    have h2 :
        (h * Real.exp (-γ * h / 2) / (1 - η)) *
            |(η ^ n * obaboBeta γ h n r.1 - (1 - η ^ n) * obaboAlpha γ h n r.1) /
              obaboAlpha γ h n n| * ‖velPart (zTilde - z)‖ ≤
          (h * Real.exp (-γ * h / 2) / (1 - η)) * (1 - η ^ n) * ‖velPart (zTilde - z)‖ := by
      gcongr
    rw [← hηn_eq]
    exact htri.trans (add_le_add h1 h2)
  · have hfac1 : h * Real.exp (-γ * h / 2) / (1 - η) ≤ 1 / γ := by
      have h3 := (auxiliary_exp_bound_3 (by positivity : 0 < γ * h / 2)).1
      rw [show -2 * (γ * h / 2) = -γ * h by ring, show 2 * (γ * h / 2) = γ * h by ring,
        show -(γ * h / 2) = -γ * h / 2 by ring] at h3
      have hexp_le : Real.exp (-γ * h / 2) ≤ (1 - η) / (γ * h) := by dsimp only [η]; linarith
      rw [div_le_div_iff₀ h1m_pos hγ]
      have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_pos hγ hh).le
      have hsimp : γ * h * ((1 - η) / (γ * h)) = 1 - η := by
        have hne : γ * h ≠ 0 := (mul_pos hγ hh).ne'; field_simp [hne]
      linarith
    have hfac2 : 1 - Real.exp (-γ * h * (n : ℝ)) ≤
        2 * (γ * h * (n : ℝ)) / (2 + γ * h * (n : ℝ)) := by
      have h1 := (auxiliary_exp_bound_1 (by positivity : 0 ≤ γ * h * (n : ℝ))).2
      rwa [show -(γ * h * (n : ℝ)) = -γ * h * (n : ℝ) by ring] at h1
    have hprod :
        (h * Real.exp (-γ * h / 2) / (1 - η)) * (1 - Real.exp (-γ * h * (n : ℝ))) ≤
          2 * h * (n : ℝ) / (2 + γ * h * (n : ℝ)) := by
      have hnn : 0 ≤ 1 - Real.exp (-γ * h * (n : ℝ)) := by rw [← hηn_eq]; exact h1mηn_nn
      calc
        (h * Real.exp (-γ * h / 2) / (1 - η)) * (1 - Real.exp (-γ * h * (n : ℝ)))
            ≤ (1 / γ) * (2 * (γ * h * (n : ℝ)) / (2 + γ * h * (n : ℝ))) :=
          mul_le_mul hfac1 hfac2 hnn (by positivity)
        _ = 2 * h * (n : ℝ) / (2 + γ * h * (n : ℝ)) := by
          have hγ_ne : γ ≠ 0 := hγ.ne'; field_simp [hγ_ne]
    have hx_le : ‖posPart (zTilde - z)‖ ≤ ‖zTilde - z‖ := norm_posPart_le (zTilde - z)
    have hv_le : ‖velPart (zTilde - z)‖ ≤ ‖zTilde - z‖ := norm_velPart_le (zTilde - z)
    calc
      ‖posPart (zTilde - z)‖ +
            (h * Real.exp (-γ * h / 2) / (1 - η)) *
              (1 - Real.exp (-γ * h * (n : ℝ))) * ‖velPart (zTilde - z)‖
          ≤ ‖zTilde - z‖ + (2 * h * (n : ℝ) / (2 + γ * h * (n : ℝ))) * ‖zTilde - z‖ := by
        refine add_le_add hx_le ?_
        exact mul_le_mul hprod hv_le (norm_nonneg _) (by positivity)
      _ ≤ 2 * (1 + h * (n : ℝ) / (2 + γ * h * (n : ℝ))) * ‖zTilde - z‖ := by
        have hnorm_nn : 0 ≤ ‖zTilde - z‖ := norm_nonneg _
        have hdiff :
            2 * (1 + h * (n : ℝ) / (2 + γ * h * (n : ℝ))) * ‖zTilde - z‖ -
              (‖zTilde - z‖ + (2 * h * (n : ℝ) / (2 + γ * h * (n : ℝ))) * ‖zTilde - z‖) =
              ‖zTilde - z‖ := by ring
        linarith

end OptimizedTrajectoryBounds

/-! ### 3. Main Total Variation Bound (Theorem 3.2) and Wasserstein-to-TV (Corollary 3.3) -/

section MainTVAndWassersteinBounds

/-- Explicit constant in the OBABO total variation regularization bound (Theorem 3.2):
$$C(L, \gamma, h, n) = \frac{1}{\gamma^{1/2}}\left[\frac{5}{(hn)^{3/2}} +
\frac{12 + 5\gamma}{(hn)^{1/2}} + \frac{L(\gamma h)^{1/2}}{(1 - e^{-\gamma h})^{1/2}}
\left(1 + \frac{hn}{1 + \gamma hn}\right)(hn)^{1/2}\right].$$ -/
noncomputable def obaboTVBoundConst (L γ h : ℝ) (n : ℕ) : ℝ :=
  (1 / √γ) *
    (5 / (h * (n : ℝ)) ^ (3 / 2 : ℝ) +
      (12 + 5 * γ) / (h * (n : ℝ)) ^ (1 / 2 : ℝ) +
      (L * √(γ * h) / √(1 - Real.exp (-γ * h))) *
        (1 + h * (n : ℝ) / (1 + γ * h * (n : ℝ))) * (h * (n : ℝ)) ^ (1 / 2 : ℝ))

theorem obaboTVBoundConst_def (L γ h : ℝ) (n : ℕ) :
    obaboTVBoundConst L γ h n =
      (1 / √γ) *
        (5 / (h * (n : ℝ)) ^ (3 / 2 : ℝ) +
          (12 + 5 * γ) / (h * (n : ℝ)) ^ (1 / 2 : ℝ) +
          (L * √(γ * h) / √(1 - Real.exp (-γ * h))) *
            (1 + h * (n : ℝ) / (1 + γ * h * (n : ℝ))) * (h * (n : ℝ)) ^ (1 / 2 : ℝ)) := by
  rfl

/-- Nonnegativity of `obaboTVBoundConst L γ h n` for $L \ge 0$, $\gamma, h > 0$, and $n > 0$. -/
theorem obaboTVBoundConst_nonneg {L γ h : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) : 0 ≤ obaboTVBoundConst L γ h n := by
  rw [obaboTVBoundConst_def]
  have h1m : 0 < 1 - Real.exp (-γ * h) := one_sub_exp_pos' hγ hh
  have hhn : 0 < h * (n : ℝ) := mul_pos hh (Nat.cast_pos.mpr hn)
  positivity

/-- Positivity of `obaboTVBoundConst L γ h n` for $L \ge 0$, $\gamma, h > 0$, and $n > 0$. -/
theorem obaboTVBoundConst_pos {L γ h : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) : 0 < obaboTVBoundConst L γ h n := by
  rw [obaboTVBoundConst_def]
  have h1m : 0 < 1 - Real.exp (-γ * h) := one_sub_exp_pos' hγ hh
  have hhn : 0 < h * (n : ℝ) := mul_pos hh (Nat.cast_pos.mpr hn)
  have hterm1 : 0 < 5 / (h * (n : ℝ)) ^ (3 / 2 : ℝ) := by positivity
  have hterm2 : 0 ≤ (12 + 5 * γ) / (h * (n : ℝ)) ^ (1 / 2 : ℝ) := by positivity
  have hterm3 : 0 ≤ (L * √(γ * h) / √(1 - Real.exp (-γ * h))) *
      (1 + h * (n : ℝ) / (1 + γ * h * (n : ℝ))) * (h * (n : ℝ)) ^ (1 / 2 : ℝ) := by positivity
  exact mul_pos (by positivity) (by linarith)

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hid : (√a + √b) ^ 2 = a + b + 2 * √a * √b := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]

private lemma optimizedCoalescenceMap_norm_sq_bound {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 U) {L : ℝ≥0} (hL : LipschitzWith L (gradient U))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) (z zTilde : PhaseSpace d) :
    let y := optimizedTrajectory d γ h n (zTilde - z)
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    let T := h * (n : ℝ)
    let B := ((88 / (γ * T ^ 3) + (528 + 88 * γ ^ 2) / (γ * T)) +
        (4 * h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ) / (1 - Real.exp (-γ * h))) *
          (1 + T / (1 + γ * T)) ^ 2) * ‖zTilde - z‖ ^ 2
    Integrable (fun ξ ↦ ‖Φ ξ - ξ‖ ^ 2) (stdGaussian (NoiseSpace d n)) ∧
      ∫ ξ, ‖Φ ξ - ξ‖ ^ 2 ∂(stdGaussian (NoiseSpace d n)) ≤ B := by
  intro y Φ T B
  have h1m_pos : 0 < 1 - Real.exp (-γ * h) := one_sub_exp_pos' hγ hh
  have hT_pos : 0 < T := mul_pos hh (Nat.cast_pos.mpr hn)
  have hpw : ∀ ξ : NoiseSpace d n, ‖Φ ξ - ξ‖ ^ 2 ≤ B := fun ξ ↦ by
    have h1 := norm_sq_trajectoryCoalescenceMap_sub_le hL hγ hh hn z zTilde ξ
    have h2 := sum_norm_sq_obaboControlE_le hγ hh hn z zTilde
    have h3 : ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 ≤
        4 * (n : ℝ) * (1 + T / (1 + γ * T)) ^ 2 * ‖zTilde - z‖ ^ 2 := by
      have hterm : ∀ k : Fin n,
          ‖posPart (y k.castSucc)‖ ^ 2 ≤ 4 * (1 + T / (1 + γ * T)) ^ 2 * ‖zTilde - z‖ ^ 2 := by
        intro k
        have hk := (norm_posPart_optimizedTrajectory_le hγ hh hn z zTilde k.castSucc)
        have hle1 : ‖posPart (y k.castSucc)‖ ≤ 2 * (1 + T / (2 + γ * T)) * ‖zTilde - z‖ := by
          have := hk.1.trans hk.2
          rwa [show γ * h * (n : ℝ) = γ * T by dsimp only [T]; ring] at this
        have hden : T / (2 + γ * T) ≤ T / (1 + γ * T) :=
          div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
        have hle2 : ‖posPart (y k.castSucc)‖ ≤ 2 * (1 + T / (1 + γ * T)) * ‖zTilde - z‖ :=
          hle1.trans (by gcongr)
        exact (pow_le_pow_left₀ (norm_nonneg _) hle2 2).trans_eq (by ring)
      exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hpf : 2 * ∑ k : Fin n, ‖obaboControlE d γ h n (zTilde - z) k‖ ^ 2 ≤
        (88 / (γ * T ^ 3) + (528 + 88 * γ ^ 2) / (γ * T)) * ‖zTilde - z‖ ^ 2 := by
      have h2' : ∑ k : Fin n, ‖obaboControlE d γ h n (zTilde - z) k‖ ^ 2 ≤
          (44 / (γ * T ^ 3) + (264 + 44 * γ ^ 2) / (γ * T)) * ‖zTilde - z‖ ^ 2 := by
        simpa only [T, mul_assoc] using h2
      exact (mul_le_mul_of_nonneg_left h2' (zero_le_two : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hpot : (h ^ 2 * (L : ℝ) ^ 2 / (1 - Real.exp (-γ * h))) *
          ∑ k : Fin n, ‖posPart (y k.castSucc)‖ ^ 2 ≤
        (4 * h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ) / (1 - Real.exp (-γ * h))) *
          (1 + T / (1 + γ * T)) ^ 2 * ‖zTilde - z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ h ^ 2 * (L : ℝ) ^ 2 /
        (1 - Real.exp (-γ * h)))).trans_eq (by ring)
    exact (h1.trans (add_le_add hpf hpot)).trans_eq (by dsimp only [B]; ring)
  have hΦ_diff : ContDiff ℝ 1 Φ :=
    (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y
      (optimizedTrajectory_zero d γ h n (zTilde - z))).1
  have hΦ_int : Integrable (fun ξ ↦ ‖Φ ξ - ξ‖ ^ 2) (stdGaussian (NoiseSpace d n)) :=
    Integrable.of_bound
      (((hΦ_diff.continuous.sub continuous_id).norm).pow 2).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ξ)
  refine ⟨hΦ_int, (integral_mono hΦ_int (integrable_const B) hpw).trans_eq (by simp)⟩

/-- **Remark 3.17** (`\label{rem: KL Renyi extension}`): explicit Kullback–Leibler divergence
regularization bound for the $n$-step OBABO scheme derived from the optimized coalescence map and
Lemmas 3.14–3.16. -/
theorem klDiv_obaboLaw_le {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient U)) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (z zTilde : PhaseSpace d) :
    InformationTheory.klDiv (obaboLaw (gradient U) γ h n z)
        (obaboLaw (gradient U) γ h n zTilde) ≤
      ENNReal.ofReal ((44 / (γ * (h * (n : ℝ)) ^ 3) +
          (264 + 44 * γ ^ 2) / (γ * (h * (n : ℝ))) +
          (2 * h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ) / (1 - Real.exp (-γ * h))) *
            (1 + (h * (n : ℝ)) / (1 + γ * (h * (n : ℝ)))) ^ 2) * ‖zTilde - z‖ ^ 2) := by
  obtain ⟨hΦ_int, hint_le⟩ := optimizedCoalescenceMap_norm_sq_bound hU hL hγ hh hn z zTilde
  refine (klDiv_obaboLaw_le_trajectoryCoalescenceMap hU hγ hh hn z zTilde
    (optimizedTrajectory d γ h n (zTilde - z))
    (optimizedTrajectory_zero d γ h n (zTilde - z))
    (optimizedTrajectory_last hγ hh hn (zTilde - z)) hΦ_int).trans ?_
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hint_le (by norm_num)).trans_eq (by ring))

/-- **Theorem 3.2** (`\label{thm: TV bound via coalescence map}`): explicit total variation
regularization bound for the $n$-step OBABO scheme with $U \in C^2(\mathbb{R}^d)$ and
$L$-Lipschitz gradient, valid for arbitrary $\gamma, h > 0$ and $n > 0$:
$$d_{\mathrm{TV}}\bigl(\pi_n(\delta_z), \pi_n(\delta_{\tilde z})\bigr) \le
\mathrm{obaboTVBoundConst}(L, \gamma, h, n)\, \|\tilde z - z\|.$$ -/
theorem dTV_obaboLaw_le {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient U)) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (z zTilde : PhaseSpace d) :
    dTV (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ≤
      obaboTVBoundConst (L : ℝ) γ h n * ‖zTilde - z‖ := by
  set y := optimizedTrajectory d γ h n (zTilde - z)
  set T := h * (n : ℝ)
  set η := Real.exp (-γ * h)
  have h1m_pos : 0 < 1 - η := one_sub_exp_pos' hγ hh
  have hT_pos : 0 < T := mul_pos hh (Nat.cast_pos.mpr hn)
  obtain ⟨hΦ_int, hint_le'⟩ := optimizedCoalescenceMap_norm_sq_bound hU hL hγ hh hn z zTilde
  have htv := dTV_obaboLaw_le_trajectoryCoalescenceMap hU hγ hh hn z zTilde y
    (optimizedTrajectory_zero d γ h n (zTilde - z))
    (optimizedTrajectory_last hγ hh hn (zTilde - z)) hΦ_int
  set B_pf : ℝ := (88 / (γ * T ^ 3) + (528 + 88 * γ ^ 2) / (γ * T)) * ‖zTilde - z‖ ^ 2
  set B_pot : ℝ :=
    (4 * h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ) / (1 - η)) *
      (1 + T / (1 + γ * T)) ^ 2 * ‖zTilde - z‖ ^ 2
  have hint_le : ∫ ξ, ‖trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ‖ ^ 2
      ∂(stdGaussian (NoiseSpace d n)) ≤ B_pf + B_pot := by
    convert hint_le' using 1; dsimp only [B_pf, B_pot, T, η]; ring
  have hsqrt_le :
      (1 / 2 : ℝ) * √(B_pf + B_pot) ≤ obaboTVBoundConst (L : ℝ) γ h n * ‖zTilde - z‖ := by
    set a1 := (22 / (γ * T ^ 3)) * ‖zTilde - z‖ ^ 2
    set a2 := (132 / (γ * T)) * ‖zTilde - z‖ ^ 2
    set a3 := (22 * γ / T) * ‖zTilde - z‖ ^ 2
    set a4 := (h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ) / (1 - η)) *
        (1 + T / (1 + γ * T)) ^ 2 * ‖zTilde - z‖ ^ 2
    have hdecomp : (1 / 4 : ℝ) * (B_pf + B_pot) = a1 + a2 + a3 + a4 := by
      dsimp only [B_pf, B_pot, a1, a2, a3, a4]
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hT_ne : T ≠ 0 := hT_pos.ne'
      field_simp [hγ_ne, hT_ne]; ring
    rw [show (1 / 2 : ℝ) * √(B_pf + B_pot) = √(a1 + a2 + a3 + a4) by
      rw [← hdecomp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        show √(1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    have hsubadd : √(a1 + a2 + a3 + a4) ≤ √a1 + √a2 + √a3 + √a4 := by
      have h12 := sqrt_add_le_add_sqrt (by positivity : 0 ≤ a1) (by positivity : 0 ≤ a2)
      have h123 := sqrt_add_le_add_sqrt (by positivity : 0 ≤ a1 + a2) (by positivity : 0 ≤ a3)
      have h1234 := sqrt_add_le_add_sqrt (by positivity : 0 ≤ a1 + a2 + a3) (by positivity : 0 ≤ a4)
      linarith
    have hT_rpow32 : √(T ^ 3) = T ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast T 3, ← Real.rpow_mul hT_pos.le]; norm_num
    have hT_rpow12 : √T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have h22 : √(22 : ℝ) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h132 : √(132 : ℝ) ≤ 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have ha1 : √a1 ≤ (1 / √γ) * (5 / T ^ (3 / 2 : ℝ)) * ‖zTilde - z‖ := by
      dsimp only [a1]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num),
        Real.sqrt_mul hγ.le, hT_rpow32, show (1 / √γ) * (5 / T ^ (3 / 2 : ℝ)) =
          5 / (√γ * T ^ (3 / 2 : ℝ)) by ring]
      gcongr
    have ha2 : √a2 ≤ (1 / √γ) * (12 / T ^ (1 / 2 : ℝ)) * ‖zTilde - z‖ := by
      dsimp only [a2]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num),
        Real.sqrt_mul hγ.le, hT_rpow12, show (1 / √γ) * (12 / T ^ (1 / 2 : ℝ)) =
          12 / (√γ * T ^ (1 / 2 : ℝ)) by ring]
      gcongr
    have ha3 : √a3 ≤ (1 / √γ) * (5 * γ / T ^ (1 / 2 : ℝ)) * ‖zTilde - z‖ := by
      dsimp only [a3]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hT_rpow12]
      have hγ_sqrt : √γ = γ / √γ := by
        rw [eq_div_iff (Real.sqrt_pos.mpr hγ).ne', Real.mul_self_sqrt hγ.le]
      rw [show (1 / √γ) * (5 * γ / T ^ (1 / 2 : ℝ)) = 5 * √γ / T ^ (1 / 2 : ℝ) by
        (conv_rhs => rw [hγ_sqrt]); ring]
      gcongr
    have ha4 :
        √a4 = (1 / √γ) * ((L : ℝ) * √(γ * h) / √(1 - η)) *
          (1 + T / (1 + γ * T)) * T ^ (1 / 2 : ℝ) * ‖zTilde - z‖ := by
      dsimp only [a4]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : 0 ≤ 1 + T / (1 + γ * T)),
        Real.sqrt_div (by positivity)]
      have hnum : √(h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ)) = (L : ℝ) * √h * T ^ (1 / 2 : ℝ) := by
        rw [show h ^ 2 * (L : ℝ) ^ 2 * (n : ℝ) = ((L : ℝ) ^ 2) * (h * T) by dsimp only [T]; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg L),
          Real.sqrt_mul hh.le, hT_rpow12, mul_assoc]
      rw [hnum, Real.sqrt_mul hγ.le]
      have hγ_ne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
      field_simp [hγ_ne]
    rw [obaboTVBoundConst_def, show γ * h * (n : ℝ) = γ * T by dsimp only [T]; ring]
    calc
      √(a1 + a2 + a3 + a4) ≤ √a1 + √a2 + √a3 + √a4 := hsubadd
      _ ≤ (1 / √γ) * (5 / T ^ (3 / 2 : ℝ)) * ‖zTilde - z‖ +
          (1 / √γ) * (12 / T ^ (1 / 2 : ℝ)) * ‖zTilde - z‖ +
          (1 / √γ) * (5 * γ / T ^ (1 / 2 : ℝ)) * ‖zTilde - z‖ +
          (1 / √γ) * ((L : ℝ) * √(γ * h) / √(1 - η)) *
            (1 + T / (1 + γ * T)) * T ^ (1 / 2 : ℝ) * ‖zTilde - z‖ := by linarith
      _ = (1 / √γ) * (5 / T ^ (3 / 2 : ℝ) + (12 + 5 * γ) / T ^ (1 / 2 : ℝ) +
            ((L : ℝ) * √(γ * h) / √(1 - η)) * (1 + T / (1 + γ * T)) * T ^ (1 / 2 : ℝ)) *
          ‖zTilde - z‖ := by ring
  exact htv.trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_le) (by norm_num)).trans hsqrt_le

private lemma isProbabilityMeasure_obaboMeasureLaw {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgrad : Measurable gradU)
    (γ h : ℝ) (n : ℕ) (ν : Measure (PhaseSpace d)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (obaboMeasureLaw gradU γ h n ν) := by
  refine ⟨?_⟩
  rw [obaboMeasureLaw_def, Measure.bind_apply MeasurableSet.univ
    (measurable_obaboLaw hgrad γ h n).aemeasurable]
  have h1 : ∀ z : PhaseSpace d, obaboLaw gradU γ h n z Set.univ = 1 := fun z ↦ by
    have := isProbabilityMeasure_obaboLaw hgrad γ h n z
    exact measure_univ
  simp [h1]

/-- **Corollary 3.3** (`\label{cor: Wasserstein-to-TV regularization}`), extended-real form:
for any two initial probability measures $\nu, \tilde\nu$ on $\mathbb{R}^{2d}$,
$$d_{\mathrm{TV}}\bigl(\pi_n(\nu), \pi_n(\tilde\nu)\bigr) \le
\mathrm{obaboTVBoundConst}(L, \gamma, h, n)\,\mathcal{W}_1(\nu, \tilde\nu).$$ -/
theorem dTV_obaboMeasureLaw_le_wasserstein {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 U) {L : ℝ≥0} (hL : LipschitzWith L (gradient U))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (ν νTilde : Measure (PhaseSpace d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure νTilde] :
    ENNReal.ofReal
        (dTV (obaboMeasureLaw (gradient U) γ h n ν)
          (obaboMeasureLaw (gradient U) γ h n νTilde)) ≤
      ENNReal.ofReal (obaboTVBoundConst (L : ℝ) γ h n) * TauCeti.wassersteinEDist 1 ν νTilde := by
  have hgrad : Measurable (gradient U) :=
    (contDiff_gradient_of_contDiff_two hU).continuous.measurable
  have hprob1 : IsProbabilityMeasure (obaboMeasureLaw (gradient U) γ h n ν) :=
    isProbabilityMeasure_obaboMeasureLaw hgrad γ h n ν
  have hprob2 : IsProbabilityMeasure (obaboMeasureLaw (gradient U) γ h n νTilde) :=
    isProbabilityMeasure_obaboMeasureLaw hgrad γ h n νTilde
  set C := obaboTVBoundConst (L : ℝ) γ h n
  have hC_pos : 0 < C := obaboTVBoundConst_pos (NNReal.coe_nonneg L) hγ hh hn
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  have hC_top : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep : ∀ (π : Measure (PhaseSpace d × PhaseSpace d)),
      TauCeti.IsCoupling π ν νTilde →
      ENNReal.ofReal
          (dTV (obaboMeasureLaw (gradient U) γ h n ν)
            (obaboMeasureLaw (gradient U) γ h n νTilde)) ≤
        ENNReal.ofReal C * eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist p.1 p.2) 1 π := by
    intro π hπ
    have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have heLp : eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist p.1 p.2) 1 π =
        ∫⁻ p, edist p.1 p.2 ∂π := by
      rw [eLpNorm_one_eq_lintegral_eNorm continuous_edist.aestronglyMeasurable]; rfl
    rw [heLp]
    set I := ∫⁻ p, edist p.1 p.2 ∂π
    by_cases htop : ENNReal.ofReal C * I = ⊤
    · rw [htop]; exact le_top
    set r := (ENNReal.ofReal C * I).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hofReal_r : ENNReal.ofReal r = ENNReal.ofReal C * I := ENNReal.ofReal_toReal htop
    rw [← hofReal_r]
    refine ENNReal.ofReal_le_ofReal ((dTV_le_iff _ _ hr_nn).mpr fun A hA ↦ ?_)
    have hmeas_law : Measurable (fun z : PhaseSpace d ↦ obaboLaw (gradient U) γ h n z A) :=
      (Measure.measurable_coe hA).comp (measurable_obaboLaw hgrad γ h n)
    have hmeas_real : Measurable (fun z : PhaseSpace d ↦ (obaboLaw (gradient U) γ h n z).real A) :=
      ENNReal.measurable_toReal.comp hmeas_law
    let f₁ : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦ (obaboLaw (gradient U) γ h n p.1).real A
    let f₂ : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦ (obaboLaw (gradient U) γ h n p.2).real A
    have hreal_proj : ∀ (proj : PhaseSpace d × PhaseSpace d → PhaseSpace d)
        (μ₀ : Measure (PhaseSpace d)),
        Measurable proj →
        (∫⁻ p, obaboLaw (gradient U) γ h n (proj p) A ∂π =
          ∫⁻ z, obaboLaw (gradient U) γ h n z A ∂μ₀) →
        Integrable (fun p ↦ (obaboLaw (gradient U) γ h n (proj p)).real A) π ∧
          (obaboMeasureLaw (gradient U) γ h n μ₀).real A =
            ∫ p, (obaboLaw (gradient U) γ h n (proj p)).real A ∂π := by
      intro proj μ₀ hproj hlin
      have hint : Integrable (fun p ↦ (obaboLaw (gradient U) γ h n (proj p)).real A) π :=
        Integrable.of_bound (hmeas_real.comp hproj).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ by
            have := isProbabilityMeasure_obaboLaw hgrad γ h n (proj p)
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact measureReal_le_one)
      refine ⟨hint, ?_⟩
      have hm : (obaboMeasureLaw (gradient U) γ h n μ₀) A =
          ∫⁻ p, ENNReal.ofReal ((obaboLaw (gradient U) γ h n (proj p)).real A) ∂π := by
        rw [obaboMeasureLaw_def, Measure.bind_apply hA
          (measurable_obaboLaw hgrad γ h n).aemeasurable, ← hlin]
        refine lintegral_congr fun p ↦ ?_
        have := isProbabilityMeasure_obaboLaw hgrad γ h n (proj p)
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ A)]
      rw [measureReal_def, hm, ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
    obtain ⟨hf₁_int, hreal1⟩ := hreal_proj Prod.fst ν measurable_fst
      (hπ.lintegral_comp_fst hmeas_law.aemeasurable)
    obtain ⟨hf₂_int, hreal2⟩ := hreal_proj Prod.snd νTilde measurable_snd
      (hπ.lintegral_comp_snd hmeas_law.aemeasurable)
    have habs_le : |(obaboMeasureLaw (gradient U) γ h n ν).real A -
        (obaboMeasureLaw (gradient U) γ h n νTilde).real A| ≤ ∫ p, |f₁ p - f₂ p| ∂π := by
      rw [hreal1, hreal2, ← integral_sub hf₁_int hf₂_int]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p ↦ f₁ p - f₂ p)
    have hofReal_le : ENNReal.ofReal (∫ p, |f₁ p - f₂ p| ∂π) ≤ ENNReal.ofReal C * I := by
      have habs_int : Integrable (fun p ↦ |f₁ p - f₂ p|) π := (hf₁_int.sub hf₂_int).abs
      rw [ofReal_integral_eq_lintegral_ofReal habs_int
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _), ← lintegral_const_mul' _ _ hC_top]
      refine lintegral_mono fun p ↦ ?_
      have hp1 := isProbabilityMeasure_obaboLaw hgrad γ h n p.1
      have hp2 := isProbabilityMeasure_obaboLaw hgrad γ h n p.2
      have hpt : |f₁ p - f₂ p| ≤ C * ‖p.2 - p.1‖ := by
        have htv1 := (dTV_le_iff (obaboLaw (gradient U) γ h n p.1)
          (obaboLaw (gradient U) γ h n p.2) dTV_nonneg).mp le_rfl A hA
        exact htv1.trans (dTV_obaboLaw_le hU hL hγ hh hn p.1 p.2)
      calc
        ENNReal.ofReal |f₁ p - f₂ p| ≤ ENNReal.ofReal (C * ‖p.2 - p.1‖) :=
          ENNReal.ofReal_le_ofReal hpt
        _ = ENNReal.ofReal C * ENNReal.ofReal ‖p.2 - p.1‖ := ENNReal.ofReal_mul hC_pos.le
        _ = ENNReal.ofReal C * edist p.1 p.2 := by
          rw [edist_comm, edist_dist, dist_eq_norm]
    have hfinal : ENNReal.ofReal |(obaboMeasureLaw (gradient U) γ h n ν).real A -
        (obaboMeasureLaw (gradient U) γ h n νTilde).real A| ≤ ENNReal.ofReal r := by
      rw [hofReal_r]
      exact (ENNReal.ofReal_le_ofReal habs_le).trans hofReal_le
    exact (ENNReal.ofReal_le_ofReal_iff hr_nn).mp hfinal
  have hle_W : (ENNReal.ofReal C)⁻¹ *
      ENNReal.ofReal
        (dTV (obaboMeasureLaw (gradient U) γ h n ν)
          (obaboMeasureLaw (gradient U) γ h n νTilde)) ≤
      TauCeti.wassersteinEDist 1 ν νTilde := by
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    have hπ_le := hstep π hπ
    calc
      (ENNReal.ofReal C)⁻¹ *
            ENNReal.ofReal
              (dTV (obaboMeasureLaw (gradient U) γ h n ν)
                (obaboMeasureLaw (gradient U) γ h n νTilde))
          ≤ (ENNReal.ofReal C)⁻¹ *
              (ENNReal.ofReal C *
                eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist p.1 p.2) 1 π) := by gcongr
      _ = eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist p.1 p.2) 1 π := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hC_ne0 hC_top, one_mul]
  calc
    ENNReal.ofReal
          (dTV (obaboMeasureLaw (gradient U) γ h n ν)
            (obaboMeasureLaw (gradient U) γ h n νTilde))
        = ENNReal.ofReal C * ((ENNReal.ofReal C)⁻¹ *
            ENNReal.ofReal
              (dTV (obaboMeasureLaw (gradient U) γ h n ν)
                (obaboMeasureLaw (gradient U) γ h n νTilde))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hC_ne0 hC_top, one_mul]
    _ ≤ ENNReal.ofReal C * TauCeti.wassersteinEDist 1 ν νTilde := by gcongr

/-- **Corollary 3.3** (`\label{cor: Wasserstein-to-TV regularization}`), real-valued form when
$\mathcal{W}_1(\nu, \tilde\nu) < \infty$. -/
theorem dTV_obaboMeasureLaw_le_wasserstein_toReal {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 U) {L : ℝ≥0} (hL : LipschitzWith L (gradient U))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (ν νTilde : Measure (PhaseSpace d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure νTilde]
    (hW : TauCeti.wassersteinEDist 1 ν νTilde ≠ ⊤) :
    dTV (obaboMeasureLaw (gradient U) γ h n ν)
        (obaboMeasureLaw (gradient U) γ h n νTilde) ≤
      obaboTVBoundConst (L : ℝ) γ h n * (TauCeti.wassersteinEDist 1 ν νTilde).toReal := by
  have hC_nn : 0 ≤ obaboTVBoundConst (L : ℝ) γ h n :=
    obaboTVBoundConst_nonneg (NNReal.coe_nonneg L) hγ hh hn
  have h := dTV_obaboMeasureLaw_le_wasserstein hU hL hγ hh hn ν νTilde
  rw [← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_mul hC_nn] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn ENNReal.toReal_nonneg)).mp h

end MainTVAndWassersteinBounds

/-! ### 4. Chak–Monmarché OBABO Bound (Theorem 1.1) -/

section ChakMonmarcheBound

/-- **Theorem 1.1** (`\label{thm: CM Wasserstein-to-TV regularization}`): OBABO specialization of
Theorem 2.1 of the supplement to Chak–Monmarché (2025), derived directly from Theorem 3.2
(the Lipschitz-Hessian hypothesis stated in Theorem 1.1 is unnecessary because the proof passes
through Theorem 3.2, which only requires a bounded Hessian / Lipschitz gradient). -/
theorem dTV_obaboLaw_le_chakMonmarche {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 U) (hHess_bound : ∃ M : ℝ, ∀ x, ‖fderiv ℝ (gradient U) x‖ ≤ M)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∃ h₀ > 0, ∀ (z zTilde : PhaseSpace d) (h : ℝ) (n : ℕ),
      0 < h → h ≤ h₀ → 0 < n → h * (n : ℝ) ≤ 1 →
      dTV (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ≤
        C * (√h / √(1 - Real.exp (-γ * h / 2))) *
          (Real.exp (γ * h / 2) / (h * (n : ℝ)) ^ (3 / 2 : ℝ) +
            ((1 - Real.exp (-γ * h / 2)) / h) *
              (Real.exp (γ * h / 2) / (h * (n : ℝ)) ^ (1 / 2 : ℝ)) +
            (h * (n : ℝ)) ^ (1 / 2 : ℝ)) * ‖zTilde - z‖ := by
  obtain ⟨M, hM⟩ := hHess_bound
  let L : ℝ≥0 := Real.toNNReal M
  have hgrad_diff : Differentiable ℝ (gradient U) :=
    (contDiff_gradient_of_contDiff_two hU).differentiable one_ne_zero
  have hL : LipschitzWith L (gradient U) := by
    refine lipschitzWith_of_nnNorm_fderiv_le hgrad_diff fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM x).trans (Real.le_coe_toNNReal M)
  let c₁ : ℝ := 5
  let c₂ : ℝ := (12 + 5 * γ) * √(2 + γ) / γ
  let c₃ : ℝ := 2 * (L : ℝ) * √(1 + γ)
  refine ⟨c₁ + c₂ + c₃, by positivity, 1, zero_lt_one, fun z zTilde h n hh hh1 hn hhn1 ↦ ?_⟩
  have htv := dTV_obaboLaw_le hU hL hγ hh hn z zTilde
  refine htv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  set T := h * (n : ℝ)
  have hT_pos : 0 < T := mul_pos hh (Nat.cast_pos.mpr hn)
  have h1m_half_pos : 0 < 1 - Real.exp (-γ * h / 2) := by
    refine sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_); nlinarith
  have h1m_pos : 0 < 1 - Real.exp (-γ * h) := one_sub_exp_pos' hγ hh
  have hexp_ge_one : 1 ≤ Real.exp (γ * h / 2) := Real.one_le_exp (by positivity)
  have hpre_ge : 1 / √γ ≤ √h / √(1 - Real.exp (-γ * h / 2)) := by
    have h1m_le : 1 - Real.exp (-γ * h / 2) ≤ γ * h := by
      have hlin := Real.add_one_le_exp (-γ * h / 2)
      nlinarith
    have hsqrt_le : √(1 - Real.exp (-γ * h / 2)) ≤ √γ * √h := by
      rw [← Real.sqrt_mul hγ.le]; exact Real.sqrt_le_sqrt h1m_le
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hγ) (Real.sqrt_pos.mpr h1m_half_pos)]
    linarith
  have hterm1 :
      (1 / √γ) * (5 / T ^ (3 / 2 : ℝ)) ≤
        c₁ * ((√h / √(1 - Real.exp (-γ * h / 2))) * (Real.exp (γ * h / 2) / T ^ (3 / 2 : ℝ))) := by
    have h1 : 1 / T ^ (3 / 2 : ℝ) ≤ Real.exp (γ * h / 2) / T ^ (3 / 2 : ℝ) := by gcongr
    have h2 : (1 / √γ) * (1 / T ^ (3 / 2 : ℝ)) ≤
        (√h / √(1 - Real.exp (-γ * h / 2))) * (Real.exp (γ * h / 2) / T ^ (3 / 2 : ℝ)) :=
      mul_le_mul hpre_ge h1 (by positivity) (by positivity)
    calc
      (1 / √γ) * (5 / T ^ (3 / 2 : ℝ)) = 5 * ((1 / √γ) * (1 / T ^ (3 / 2 : ℝ))) := by ring
      _ ≤ c₁ * ((√h / √(1 - Real.exp (-γ * h / 2))) * (Real.exp (γ * h / 2) / T ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have hterm2 :
      (1 / √γ) * ((12 + 5 * γ) / T ^ (1 / 2 : ℝ)) ≤
        c₂ * ((√h / √(1 - Real.exp (-γ * h / 2))) *
          (((1 - Real.exp (-γ * h / 2)) / h) * (Real.exp (γ * h / 2) / T ^ (1 / 2 : ℝ)))) := by
    have h1m_lo : γ * h / (2 + γ) ≤ 1 - Real.exp (-γ * h / 2) := by
      have hb1 := (auxiliary_exp_bound_1 (by positivity : 0 ≤ γ * h / 2)).1
      rw [show -(γ * h / 2) = -γ * h / 2 by ring] at hb1
      have hden : 1 + γ * h / 2 ≤ 1 + γ / 2 := by nlinarith
      calc
        γ * h / (2 + γ) = (γ * h / 2) / (1 + γ / 2) := by
          have h2γ : 2 + γ ≠ 0 := by positivity
          have h1γ : 1 + γ / 2 ≠ 0 := by positivity
          field_simp [h2γ, h1γ]
        _ ≤ (γ * h / 2) / (1 + γ * h / 2) := by gcongr
        _ ≤ 1 - Real.exp (-γ * h / 2) := hb1
    have hratio : √(γ / (2 + γ)) ≤
        (√h / √(1 - Real.exp (-γ * h / 2))) * ((1 - Real.exp (-γ * h / 2)) / h) := by
      have hsimp :
          (√h / √(1 - Real.exp (-γ * h / 2))) * ((1 - Real.exp (-γ * h / 2)) / h) =
            √((1 - Real.exp (-γ * h / 2)) / h) := by
        set u := 1 - Real.exp (-γ * h / 2)
        have hu_pos : 0 < u := h1m_half_pos
        rw [Real.sqrt_div hu_pos.le]
        have hs1 : √u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        have hs2 : √h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
        have hh_ne : h ≠ 0 := hh.ne'
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hs1 hh_ne) hs2]
        calc
          √h * u * √h = (√h * √h) * (√u * √u) := by rw [Real.mul_self_sqrt hu_pos.le]; ring
          _ = √u * (√u * h) := by rw [Real.mul_self_sqrt hh.le]; ring
      rw [hsimp]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) hh]
      have hmul := mul_le_mul_of_nonneg_right h1m_lo (by positivity : 0 ≤ 2 + γ)
      have hsimp2 : γ * h / (2 + γ) * (2 + γ) = γ * h := div_mul_cancel₀ (γ * h) (by positivity)
      linarith
    have h2 : √(γ / (2 + γ)) * (1 / T ^ (1 / 2 : ℝ)) ≤
        (√h / √(1 - Real.exp (-γ * h / 2))) *
          (((1 - Real.exp (-γ * h / 2)) / h) * (Real.exp (γ * h / 2) / T ^ (1 / 2 : ℝ))) := by
      rw [← mul_assoc]
      refine mul_le_mul hratio (by gcongr) (by positivity) (by positivity)
    have hcoeff : c₂ * √(γ / (2 + γ)) = (12 + 5 * γ) / √γ := by
      dsimp only [c₂]
      rw [Real.sqrt_div hγ.le]
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hsγ_ne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
      have hs2_ne : √(2 + γ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hγ_eq : γ = √γ * √γ := (Real.mul_self_sqrt hγ.le).symm
      field_simp [hγ_ne, hsγ_ne, hs2_ne]
      conv_rhs => rw [hγ_eq]
      ring
    calc
      (1 / √γ) * ((12 + 5 * γ) / T ^ (1 / 2 : ℝ))
          = (c₂ * √(γ / (2 + γ))) * (1 / T ^ (1 / 2 : ℝ)) := by rw [hcoeff]; ring
      _ = c₂ * (√(γ / (2 + γ)) * (1 / T ^ (1 / 2 : ℝ))) := by ring
      _ ≤ c₂ * ((√h / √(1 - Real.exp (-γ * h / 2))) *
            (((1 - Real.exp (-γ * h / 2)) / h) * (Real.exp (γ * h / 2) / T ^ (1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have hterm3 :
      (1 / √γ) * (((L : ℝ) * √(γ * h) / √(1 - Real.exp (-γ * h))) *
          (1 + T / (1 + γ * T)) * T ^ (1 / 2 : ℝ)) ≤
        c₃ * ((√h / √(1 - Real.exp (-γ * h / 2))) * T ^ (1 / 2 : ℝ)) := by
    have h1m_lo : γ * h / (1 + γ) ≤ 1 - Real.exp (-γ * h) := by
      have hb1 := (auxiliary_exp_bound_1 (by positivity : 0 ≤ γ * h)).1
      rw [show -(γ * h) = -γ * h by ring] at hb1
      have hden : 1 + γ * h ≤ 1 + γ := by nlinarith
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans hb1
    have hratio : √(γ * h) / √(1 - Real.exp (-γ * h)) ≤ √(1 + γ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr h1m_pos), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hmul := mul_le_mul_of_nonneg_left h1m_lo (by positivity : 0 ≤ 1 + γ)
      have hsimp : (1 + γ) * (γ * h / (1 + γ)) = γ * h := mul_div_cancel₀ (γ * h) (by positivity)
      linarith
    have hbrack : 1 + T / (1 + γ * T) ≤ 2 := by
      have hdiv : T / (1 + γ * T) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hpart :
        ((L : ℝ) * √(γ * h) / √(1 - Real.exp (-γ * h))) * (1 + T / (1 + γ * T)) ≤ c₃ := by
      dsimp only [c₃]
      calc
        ((L : ℝ) * √(γ * h) / √(1 - Real.exp (-γ * h))) * (1 + T / (1 + γ * T))
            = (L : ℝ) * (√(γ * h) / √(1 - Real.exp (-γ * h))) * (1 + T / (1 + γ * T)) := by ring
        _ ≤ (L : ℝ) * √(1 + γ) * 2 := by
          refine mul_le_mul ?_ hbrack (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hratio (NNReal.coe_nonneg L)
        _ = 2 * (L : ℝ) * √(1 + γ) := by ring
    calc
      (1 / √γ) * (((L : ℝ) * √(γ * h) / √(1 - Real.exp (-γ * h))) *
            (1 + T / (1 + γ * T)) * T ^ (1 / 2 : ℝ))
          = ((L : ℝ) * √(γ * h) / √(1 - Real.exp (-γ * h))) * (1 + T / (1 + γ * T)) *
              ((1 / √γ) * T ^ (1 / 2 : ℝ)) := by ring
      _ ≤ c₃ * ((√h / √(1 - Real.exp (-γ * h / 2))) * T ^ (1 / 2 : ℝ)) :=
        mul_le_mul hpart (mul_le_mul_of_nonneg_right hpre_ge (by positivity))
          (by positivity) (by positivity)
  set P := √h / √(1 - Real.exp (-γ * h / 2))
  set B₁ := P * (Real.exp (γ * h / 2) / T ^ (3 / 2 : ℝ))
  set B₂ := P * (((1 - Real.exp (-γ * h / 2)) / h) * (Real.exp (γ * h / 2) / T ^ (1 / 2 : ℝ)))
  set B₃ := P * T ^ (1 / 2 : ℝ)
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hB₂_nn : 0 ≤ B₂ := by positivity
  have hB₃_nn : 0 ≤ B₃ := by positivity
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  have hc₃_nn : 0 ≤ c₃ := by positivity
  rw [obaboTVBoundConst_def]
  have hγT : γ * h * (n : ℝ) = γ * T := by dsimp only [T]; ring
  rw [hγT]
  have hsum_le :
      (1 / √γ) * (5 / T ^ (3 / 2 : ℝ) + (12 + 5 * γ) / T ^ (1 / 2 : ℝ) +
          ((L : ℝ) * √(γ * h) / √(1 - Real.exp (-γ * h))) *
            (1 + T / (1 + γ * T)) * T ^ (1 / 2 : ℝ)) ≤
        c₁ * B₁ + c₂ * B₂ + c₃ * B₃ := by linarith
  have hcomb : c₁ * B₁ + c₂ * B₂ + c₃ * B₃ ≤ (c₁ + c₂ + c₃) * (B₁ + B₂ + B₃) := by nlinarith
  have hrhs_eq : (c₁ + c₂ + c₃) * (B₁ + B₂ + B₃) =
      (c₁ + c₂ + c₃) * P *
        (Real.exp (γ * h / 2) / T ^ (3 / 2 : ℝ) +
          ((1 - Real.exp (-γ * h / 2)) / h) * (Real.exp (γ * h / 2) / T ^ (1 / 2 : ℝ)) +
          T ^ (1 / 2 : ℝ)) := by dsimp only [B₁, B₂, B₃]; ring
  exact hsum_le.trans (hcomb.trans_eq hrhs_eq)

end ChakMonmarcheBound

/-! ### 5. Force-Free Maximality (Remark 3.18) -/

section ForceFreeMaximality

private lemma toEuclideanLin_mul_apply' {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M : Matrix ι₁ ι₂ ℝ) (N : Matrix ι₂ ι₃ ℝ) (v : EuclideanSpace ℝ ι₃) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i
  change ((M * N).mulVec v.ofLp) i = (M.mulVec (N.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- **Remark 3.18 (part 1)**: in the force-free case $\nabla U \equiv 0$, the optimized coalescence
map reduces to the deterministic shift $\Psi^n_{z, \tilde z}(\xi) = \xi - E$. -/
theorem trajectoryCoalescenceMap_zero_optimized {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (n : ℕ) (z zTilde : PhaseSpace d) (ξ : NoiseSpace d n) :
    trajectoryCoalescenceMap (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n
        z zTilde (optimizedTrajectory d γ h n (zTilde - z)) ξ =
      ξ - ofNoiseSteps (obaboControlE d γ h n (zTilde - z)) := by
  apply noiseSpace_ext
  intro k
  have hsub : noiseStep (ξ - ofNoiseSteps (obaboControlE d γ h n (zTilde - z))) k =
      noiseStep ξ k - obaboControlE d γ h n (zTilde - z) k := by
    ext s
    change ξ (k, s) - (ofNoiseSteps (obaboControlE d γ h n (zTilde - z))) (k, s) =
      ξ (k, s) - obaboControlE d γ h n (zTilde - z) k s
    rfl
  rw [trajectoryCoalescenceMap_step_eq, trajectoryCoalescenceMapStep_def, hsub]
  simp only [Pi.zero_apply, sub_zero, smul_zero, add_zero, mkPhase_zero,
    optimizedTrajectory_succ]
  have hy_diff :
      (obaboA d γ h).toEuclideanLin
          (optimizedTrajectory d γ h n (zTilde - z) k.castSucc) -
        (obaboL d γ h).toEuclideanLin (obaboControlE d γ h n (zTilde - z) k) -
        (obaboA d γ h).toEuclideanLin
          (optimizedTrajectory d γ h n (zTilde - z) k.castSucc) =
      -((obaboL d γ h).toEuclideanLin (obaboControlE d γ h n (zTilde - z) k)) := by abel
  rw [hy_diff, map_neg, obaboLInv_toEuclideanLin_obaboL hγ hh]
  abel

private lemma obaboMultiStep_zero_eq {d : ℕ} (γ h : ℝ) (n : ℕ) (z : PhaseSpace d)
    (ξ : NoiseSpace d n) :
    obaboMultiStep (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z ξ =
      ((obaboA d γ h) ^ n).toEuclideanLin z +
        ∑ k : Fin n, ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h).toEuclideanLin
          (noiseStep ξ k) := by
  induction n with
  | zero =>
    simp only [obaboMultiStep_zero, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    ext s; change z.ofLp s = ((1 : Matrix _ _ ℝ).mulVec z.ofLp) s; rw [Matrix.one_mulVec]
  | succ m ih =>
    rw [obaboMultiStep_succ, obaboStep_eq_linear_add_grad]
    simp only [Pi.zero_apply, smul_zero, add_zero, mkPhase_zero, sub_zero]
    rw [ih (noisePrefix m (Nat.le_succ m) ξ), map_add, ← toEuclideanLin_mul_apply', ← pow_succ',
      map_sum, Fin.sum_univ_castSucc, add_assoc]
    congr 1
    have hlast :
        ((obaboA d γ h) ^ (m + 1 - 1 - (Fin.last m).1) * obaboL d γ h).toEuclideanLin
          (noiseStep ξ (Fin.last m)) =
        (obaboL d γ h).toEuclideanLin (noiseStep ξ ⟨m, Nat.lt_succ_self m⟩) := by
      simp [Fin.last]
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : m + 1 - 1 - j.1 = (m - 1 - j.1) + 1 := by omega
    rw [← toEuclideanLin_mul_apply', ← Matrix.mul_assoc, ← pow_succ', ← hexp,
      noiseStep_noisePrefix (Nat.le_succ m) ξ j]
    rfl

/-- In the force-free case $\nabla U \equiv 0$, the $n$-step OBABO law `obaboLaw 0 γ h n z` is the
multivariate Gaussian $\mathcal{N}(A_h^n z, \Sigma_{h, n})$. -/
theorem obaboLaw_zero_eq_multivariateGaussian {d : ℕ} (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) :
    obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z =
      multivariateGaussian (((obaboA d γ h) ^ n).toEuclideanLin z) (obaboCovMatrix d γ h n) := by
  let B : Matrix (Fin d ⊕ Fin d) (Fin n × (Fin d ⊕ Fin d)) ℝ :=
    Matrix.of fun i p ↦ ((obaboA d γ h) ^ (n - 1 - p.1.1) * obaboL d γ h) i p.2
  have hB_apply : ∀ ξ : NoiseSpace d n,
      B.toEuclideanLin ξ =
        ∑ k : Fin n, ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h).toEuclideanLin
          (noiseStep ξ k) := fun ξ ↦ by
    ext i
    change (B.mulVec ξ.ofLp) i =
      EuclideanSpace.proj (𝕜 := ℝ) i
        (∑ k : Fin n, ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h).toEuclideanLin
          (noiseStep ξ k))
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [B, Matrix.of_apply]
    change ∑ s : Fin d ⊕ Fin d,
        ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h) i s * ξ (k, s) =
      (((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h).mulVec (noiseStep ξ k).ofLp) i
    rw [Matrix.mulVec, dotProduct]
    rfl
  have hBB : B * B.transpose = obaboCovMatrix d γ h n := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    have hterm : ∀ k : Fin n,
        ∑ s : Fin d ⊕ Fin d,
            ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h) i s *
              ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h) j s =
          ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h *
            (obaboL d γ h).transpose * ((obaboA d γ h).transpose) ^ (n - 1 - k.1)) i j := by
      intro k
      have htr : ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h).transpose =
          (obaboL d γ h).transpose * ((obaboA d γ h).transpose) ^ (n - 1 - k.1) := by
        rw [Matrix.transpose_mul, Matrix.transpose_pow]
      rw [Matrix.mul_assoc ((obaboA d γ h) ^ (n - 1 - k.1) * obaboL d γ h), ← htr,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.transpose_apply]
    simp_rw [hterm]
    rw [obaboCovMatrix_def, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
    let e : Fin n ≃ Fin n := Fin.revPerm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (e k).1 = n - 1 - k.1 := by
      change (Fin.rev k).1 = n - 1 - k.1
      rw [Fin.val_rev]; omega
    have hk2 : n - 1 - (n - 1 - k.1) = k.1 := by omega
    rw [hk, hk2]
  have hfun : obaboMultiStep (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z =
      fun ξ ↦ B.toEuclideanLin ξ + ((obaboA d γ h) ^ n).toEuclideanLin z := by
    funext ξ
    rw [obaboMultiStep_zero_eq, hB_apply, add_comm]
  rw [obaboLaw_def, hfun, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one B
      (((obaboA d γ h) ^ n).toEuclideanLin z)]
  simp only [map_zero, zero_add, Matrix.mul_one, hBB]

/-- **Remark 3.18 (part 2)**: in the force-free case $\nabla U \equiv 0$, the optimized coalescence
map attains the exact total variation distance between the two OBABO laws:
$$d_{\mathrm{TV}}\bigl(\mathcal{N}(0, I_{2dn}), \Psi^n_{z, \tilde z}{}_\# \mathcal{N}(0, I_{2dn})
\bigr) = d_{\mathrm{TV}}\bigl(\pi_n(\delta_z), \pi_n(\delta_{\tilde z})\bigr) =
2\Phi\!\left(\frac{\|\Sigma_{h, n}^{-1/2} A_h^n(\tilde z - z)\|}{2}\right) - 1.$$ -/
theorem dTV_obaboLaw_zero_eq_coalescence {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (z zTilde : PhaseSpace d) :
    let Φ := trajectoryCoalescenceMap
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z zTilde
      (optimizedTrajectory d γ h n (zTilde - z))
    dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        dTV (obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z)
          (obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n zTilde) ∧
      dTV (obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z)
          (obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n zTilde) =
        2 * stdNormalCDF
          (‖((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
            (obaboA d γ h) ^ n).toEuclideanLin (zTilde - z)‖ / 2) - 1 := by
  intro Φ
  set E := ofNoiseSteps (obaboControlE d γ h n (zTilde - z))
  set rhs := ‖((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ *
    (obaboA d γ h) ^ n).toEuclideanLin (zTilde - z)‖
  have hE_norm : ‖E‖ = rhs := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_noiseSpace]; simp only [E, noiseStep_ofNoiseSteps]
    exact sum_norm_sq_obaboControlE_eq_norm_sq_inv_sqrt hγ hh hn (zTilde - z)
  have hlaw_tv :
      dTV (obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n z)
          (obaboLaw (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ h n zTilde) =
        2 * stdNormalCDF (rhs / 2) - 1 := by
    rw [obaboLaw_zero_eq_multivariateGaussian, obaboLaw_zero_eq_multivariateGaussian,
      dTV_multivariateGaussian_eq_of_posDef _ _ (posDef_obaboCovMatrix hγ hh hn), ← map_sub,
      ← sum_norm_sq_obaboControlE_eq_inner hγ hh hn (zTilde - z),
      sum_norm_sq_obaboControlE_eq_norm_sq_inv_sqrt hγ hh hn (zTilde - z),
      Real.sqrt_sq (norm_nonneg _)]
  have h1_id : ∀ v : NoiseSpace d n,
      (1 : Matrix (Fin n × (Fin d ⊕ Fin d)) _ ℝ).toEuclideanLin v = v := fun v ↦ by
    ext p; change ((1 : Matrix _ _ ℝ).mulVec v.ofLp) p = v.ofLp p; rw [Matrix.one_mulVec]
  have hmap_Φ : (stdGaussian (NoiseSpace d n)).map Φ =
      multivariateGaussian (-E) (1 : Matrix (Fin n × (Fin d ⊕ Fin d)) _ ℝ) := by
    have hfun : Φ = fun ξ : NoiseSpace d n ↦
        (1 : Matrix (Fin n × (Fin d ⊕ Fin d)) _ ℝ).toEuclideanLin ξ + (-E) := funext fun ξ ↦ by
      dsimp only [Φ]
      rw [h1_id, trajectoryCoalescenceMap_zero_optimized hγ hh n z zTilde ξ, sub_eq_add_neg]
    rw [hfun, ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one 1 (-E)]
    simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one]
  have hcoal_tv : dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
      2 * stdNormalCDF (rhs / 2) - 1 := by
    rw [hmap_Φ, ← multivariateGaussian_zero_one,
      dTV_multivariateGaussian_eq_of_posDef _ _ Matrix.PosDef.one, sub_zero,
      Matrix.inv_eq_left_inv (Matrix.one_mul 1), h1_id, real_inner_self_eq_norm_sq, norm_neg,
      Real.sqrt_sq (norm_nonneg _), hE_norm]
  exact ⟨hcoal_tv.trans hlaw_tv.symm, hlaw_tv⟩

end ForceFreeMaximality

end Papers.arxiv_2605_31088
