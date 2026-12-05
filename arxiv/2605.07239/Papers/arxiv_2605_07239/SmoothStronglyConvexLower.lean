module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2605_07239.SmoothStronglyConvexAnchoredUC
import Papers.arxiv_2605_07239.SmoothStronglyConvexSetup
import Papers.arxiv_2605_07239.SmoothStronglyConvexUpper
import Papers.arxiv_2605_07239.TestingAndPacking

/-!
# Smooth Strongly Convex Lower Bounds and Combined ERM Optimality

Minimax proper-algorithm sample complexity lower bound over $X_R^{(\infty)}$ for smooth strongly
convex stochastic optimization (covering both high-conditioning $\kappa \ge 64$ via the
two-dimensional block gadget and well-conditioned $\kappa < 64$ via coordinate Gaussian linear
tilts) and the combined tight ERM optimality theorem over bounded and unbounded integer boxes.

## Main declarations

- `Papers.arxiv_2605_07239.sc_opt_lower`: proper-algorithm sample complexity lower bound
  $m_{X_R^{(\infty)}}^\star(\varepsilon, \delta; \mathfrak{D}_{\mu,L,\sigma}^{\mathrm{sc}}) \ge
  c (\sigma^2 d \min\{\kappa, \lfloor R \rfloor^2\} / \varepsilon^2)(d + \log(1/\delta))$ for
  $d \ge 2$, $R \in [1, \infty]$, $0 < \varepsilon \le c_0 \mu d$, and $0 < \delta \le 1 / 4$
  (`\label{thm:sc-erm-upper-lower}`, lower bound).
- `Papers.arxiv_2605_07239.thm_sc_erm_upper_lower`: combined ERM upper bound and minimax
  algorithmic lower bound over $X_R^{(\infty)}$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Theorem 5.5 (`\label{thm:sc-erm-upper-lower}`, `L578-588`, `L1671-1812`, lower bound and
  combined theorem): `sc_opt_lower`, `thm_sc_erm_upper_lower`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_07239

/-! ### 1. Coordinate-Flip Identity and Gaussian Product Sign Testing Lower Bound -/

private lemma sum_boolSign_flip_eq {k : ℕ} (j : Fin k) (g : (Fin k → Bool) → ℝ) :
    (2 : ℝ) * ∑ b : Fin k → Bool, boolSign (b j) * g b =
      ∑ b : Fin k → Bool, (g (Function.update b j true) - g (Function.update b j false)) := by
  let T : Finset (Fin k → Bool) := Finset.univ.filter fun b ↦ b j = true
  let F : Finset (Fin k → Bool) := Finset.univ.filter fun b ↦ b j = false
  have hsum_true : ∑ b : Fin k → Bool, g (Function.update b j true) = 2 * ∑ b ∈ T, g b := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun b ↦ b j = true)]
    have hT : ∑ b ∈ T, g (Function.update b j true) = ∑ b ∈ T, g b :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hb).2.symm]
    have hF : ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ (b j = true)),
        g (Function.update b j true) = ∑ b ∈ T, g b := by
      refine Finset.sum_bij' (fun b _ ↦ Function.update b j true)
        (fun b _ ↦ Function.update b j false) ?_ ?_ ?_ ?_ ?_
      · intro b _; simp [T]
      · intro b _; simp
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        ext i; by_cases hi : i = j
        · subst hi; simp [Bool.eq_false_iff.mpr hb]
        · simp [Function.update_of_ne hi]
      · intro b hb; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        ext i; by_cases hi : i = j
        · subst hi; simp [hb]
        · simp [Function.update_of_ne hi]
      · intro _ _; rfl
    rw [show Finset.univ.filter (fun b ↦ b j = true) = T from rfl, hT, hF]; ring
  have hsum_false : ∑ b : Fin k → Bool, g (Function.update b j false) = 2 * ∑ b ∈ F, g b := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun b ↦ b j = false)]
    have hF : ∑ b ∈ F, g (Function.update b j false) = ∑ b ∈ F, g b :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hb).2.symm]
    have hT : ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ (b j = false)),
        g (Function.update b j false) = ∑ b ∈ F, g b := by
      refine Finset.sum_bij' (fun b _ ↦ Function.update b j false)
        (fun b _ ↦ Function.update b j true) ?_ ?_ ?_ ?_ ?_
      · intro b _; simp [F]
      · intro b _; simp
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        ext i; by_cases hi : i = j
        · subst hi; simp [Bool.eq_true_of_not_eq_false hb]
        · simp [Function.update_of_ne hi]
      · intro b hb; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        ext i; by_cases hi : i = j
        · subst hi; simp [hb]
        · simp [Function.update_of_ne hi]
      · intro _ _; rfl
    rw [show Finset.univ.filter (fun b ↦ b j = false) = F from rfl, hF, hT]; ring
  have hsplit : ∑ b : Fin k → Bool, boolSign (b j) * g b =
      ∑ b ∈ T, g b - ∑ b ∈ F, g b := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun b ↦ b j = true)]
    have h1 : ∑ b ∈ T, boolSign (b j) * g b = ∑ b ∈ T, g b :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [(Finset.mem_filter.mp hb).2, boolSign_true, one_mul]
    have h2 : ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ (b j = true)), boolSign (b j) * g b =
        - ∑ b ∈ F, g b := by
      have hF_eq : Finset.univ.filter (fun b : Fin k → Bool ↦ ¬ (b j = true)) = F := by
        ext b; simp [F]
      rw [hF_eq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [(Finset.mem_filter.mp hb).2, boolSign_false]; ring
    rw [show Finset.univ.filter (fun b ↦ b j = true) = T from rfl, h1, h2]; ring
  rw [Finset.sum_sub_distrib, hsum_true, hsum_false, hsplit]; ring

private lemma gaussian_product_sign_lower {k d m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    {σ s_scale γ_dec ε δ : ℝ} (hσ : 0 < σ) (hs_pos : 0 < s_scale) (hγ_pos : 0 < γ_dec)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hε_le : ε ≤ (1 / 8) * γ_dec * (k : ℝ))
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ : (Fin k → Bool) → EuclideanSpace ℝ (Fin d))
    (hθ_mem : ∀ b, multivariateGaussian (θ b) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∈
      scDistributionClass X f σ)
    (hθ_flip : ∀ b (j : Fin k),
      ‖θ (Function.update b j true) - θ (Function.update b j false)‖ ^ 2 ≤ 4 * s_scale ^ 2)
    (hθ_pair : ‖θ (fun _ ↦ true) - θ (fun _ ↦ false)‖ ^ 2 ≤ 4 * s_scale ^ 2 * (k : ℝ))
    (xMin : (Fin k → Bool) → EuclideanSpace ℝ (Fin d)) (hxMin : ∀ b, xMin b ∈ X)
    (hatB : EuclideanSpace ℝ (Fin d) → Fin k → ℝ)
    (hhatB_meas : ∀ j, Measurable (fun x ↦ hatB x j)) (hhatB_bd : ∀ x j, |hatB x j| ≤ 1)
    (hregret : ∀ b x, x ∈ X →
      γ_dec * ((k : ℝ) - ∑ j : Fin k, boolSign (b j) * hatB x j) ≤
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) x -
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) (xMin b))
    (hm_opt : IsOptSampleSize X f ε δ (scDistributionClass X f σ) m) :
    (13 / 32 : ℝ) ^ 2 * (σ ^ 2 / s_scale ^ 2) ≤ (m : ℝ) ∧
      (1 / 8 : ℝ) * (σ ^ 2 / (s_scale ^ 2 * (k : ℝ))) * Real.log (1 / δ) ≤ (m : ℝ) := by
  rw [isOptSampleSize_iff] at hm_opt
  obtain ⟨_, A, hA_prop, hopt⟩ := hm_opt
  rw [isProperRule_iff] at hA_prop
  obtain ⟨hA_meas, hA_mem⟩ := hA_prop
  let S_cov : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let D (b : Fin k → Bool) : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian (θ b) S_cov
  let P (b : Fin k → Bool) : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin m ↦ D b
  have hD_prob (b : _) : IsProbabilityMeasure (D b) := inferInstance
  have hP_prob (b : _) : IsProbabilityMeasure (P b) := inferInstance
  let Y (j : Fin k) (S : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ := hatB (A S) j
  have hY_meas (j : Fin k) : Measurable (Y j) := (hhatB_meas j).comp hA_meas
  have hY_bd (j : Fin k) (S : _) : |Y j S| ≤ 1 := hhatB_bd (A S) j
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Good (b : Fin k → Bool) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {S | ∀ x ∈ X, populationLoss f (D b) (A S) - populationLoss f (D b) x ≤ ε}
  have hgood_prob (b : _) : 1 - δ ≤ (P b).real (Good b) := hopt (D b) (hθ_mem b)
  have hgood_corr (b : _) {S : Fin m → EuclideanSpace ℝ (Fin d)} (hS : S ∈ Good b) :
      (7 / 8 : ℝ) * (k : ℝ) ≤ ∑ j : Fin k, boolSign (b j) * Y j S := by
    have hreg := hregret b (A S) (hA_mem S)
    have hwin := hS (xMin b) (hxMin b)
    have hgam : γ_dec * ((k : ℝ) - ∑ j : Fin k, boolSign (b j) * Y j S) ≤
        γ_dec * ((1 / 8 : ℝ) * (k : ℝ)) := by
      linarith [hreg.trans hwin]
    have hdiv := le_of_mul_le_mul_left hgam hγ_pos
    linarith
  have hm_dim : (13 / 32 : ℝ) ^ 2 * (σ ^ 2 / s_scale ^ 2) ≤ (m : ℝ) := by
    let corr (b : Fin k → Bool) (S : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
      (k : ℝ)⁻¹ * ∑ j : Fin k, boolSign (b j) * Y j S
    have hcorr_meas (b : _) : Measurable (corr b) :=
      measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hY_meas j))
    have hcorr_bd (b : _) (S : _) : |corr b S| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * |∑ j : Fin k, boolSign (b j) * Y j S|
          ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, |boolSign (b j) * Y j S| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_boolSign, one_mul]; exact hY_bd j S) (by positivity)
        _ = 1 := by simp [inv_mul_cancel₀ hk_pos.ne']
    have hcorr_int (b : _) : Integrable (corr b) (P b) :=
      Integrable.of_bound (hcorr_meas b).aestronglyMeasurable 1 (ae_of_all _ fun S ↦ hcorr_bd b S)
    let Ecorr (b : Fin k → Bool) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
      {S | (7 / 8 : ℝ) ≤ corr b S}
    have hEcorr_meas (b : _) : MeasurableSet (Ecorr b) :=
      measurableSet_le measurable_const (hcorr_meas b)
    have hcorr_exp_lb (b : _) : (13 / 32 : ℝ) ≤ ∫ S, corr b S ∂(P b) := by
      have hsub : Good b ⊆ Ecorr b := fun S hS ↦ by
        have hsum := hgood_corr b hS
        calc (7 / 8 : ℝ) = (k : ℝ)⁻¹ * ((7 / 8 : ℝ) * (k : ℝ)) := by
              field_simp [hk_pos.ne']
          _ ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, boolSign (b j) * Y j S :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
      have hp34 : (3 / 4 : ℝ) ≤ (P b).real (Ecorr b) :=
        (by linarith : (3 / 4 : ℝ) ≤ 1 - δ).trans ((hgood_prob b).trans (measureReal_mono hsub))
      have hmono1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (P b) _))
        (hcorr_int b).integrableOn (hEcorr_meas b) fun S hS ↦ hS
      rw [setIntegral_const, smul_eq_mul] at hmono1
      have hmono2 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (P b) _))
        (hcorr_int b).integrableOn (hEcorr_meas b).compl fun S _ ↦ (abs_le.mp (hcorr_bd b S)).1
      rw [setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub (hEcorr_meas b)] at hmono2
      have hsplit := integral_add_compl (hEcorr_meas b) (hcorr_int b)
      linarith
    have hY_int (b : _) (j : Fin k) : Integrable (Y j) (P b) :=
      Integrable.of_bound (hY_meas j).aestronglyMeasurable 1 (ae_of_all _ fun S ↦ hY_bd j S)
    have hcorr_int_eq (b : _) :
        ∫ S, corr b S ∂(P b) = (k : ℝ)⁻¹ * ∑ j : Fin k, boolSign (b j) * ∫ S, Y j S ∂(P b) := by
      dsimp [corr]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hY_int b j).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hpair_ub (b : Fin k → Bool) (j : Fin k) :
        (1 / 2 : ℝ) * (∫ S, Y j S ∂(P (Function.update b j true)) -
            ∫ S, Y j S ∂(P (Function.update b j false))) ≤ √(m : ℝ) * s_scale / σ := by
      let b1 := Function.update b j true
      let b0 := Function.update b j false
      have hpinsk := half_abs_integral_sub_le_sqrt_klDiv (P b1) (P b0)
        (klDiv_pi_multivariateGaussian_ne_top d m (θ b1) (θ b0) hσ) (hY_meas j) (hY_bd j)
      have hle_abs : (1 / 2 : ℝ) * (∫ S, Y j S ∂(P b1) - ∫ S, Y j S ∂(P b0)) ≤
          (1 / 2 : ℝ) * |∫ S, Y j S ∂(P b1) - ∫ S, Y j S ∂(P b0)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      have hkl_le : (InformationTheory.klDiv (P b1) (P b0)).toReal / 2 ≤
          (m : ℝ) * s_scale ^ 2 / σ ^ 2 := by
        rw [show P b1 = Measure.pi fun _ : Fin m ↦
            multivariateGaussian (θ b1) ((σ ^ 2) • 1) from rfl,
          show P b0 = Measure.pi fun _ : Fin m ↦
            multivariateGaussian (θ b0) ((σ ^ 2) • 1) from rfl,
          toReal_klDiv_pi_multivariateGaussian_eq d m (θ b1) (θ b0) hσ]
        have hfl := hθ_flip b j
        calc (m : ℝ) / (2 * σ ^ 2) * ‖θ b1 - θ b0‖ ^ 2 / 2
            ≤ (m : ℝ) / (2 * σ ^ 2) * (4 * s_scale ^ 2) / 2 := by gcongr
          _ = (m : ℝ) * s_scale ^ 2 / σ ^ 2 := by field_simp [hσ.ne']; ring
      have hsqrt_eq : √((m : ℝ) * s_scale ^ 2 / σ ^ 2) = √(m : ℝ) * s_scale / σ := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg m),
          Real.sqrt_sq hs_pos.le, Real.sqrt_sq hσ.le]
      exact (hle_abs.trans hpinsk).trans ((Real.sqrt_le_sqrt hkl_le).trans_eq hsqrt_eq)
    have hcard_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have havg_lb : (13 / 32 : ℝ) ≤
        ((2 : ℝ) ^ k)⁻¹ * ∑ b : Fin k → Bool, ∫ S, corr b S ∂(P b) := by
      have hsum_lb : (2 : ℝ) ^ k * (13 / 32 : ℝ) ≤ ∑ b : Fin k → Bool, ∫ S, corr b S ∂(P b) := by
        calc (2 : ℝ) ^ k * (13 / 32 : ℝ)
            = ∑ _b : Fin k → Bool, (13 / 32 : ℝ) := by simp [nsmul_eq_mul]
          _ ≤ ∑ b : Fin k → Bool, ∫ S, corr b S ∂(P b) :=
              Finset.sum_le_sum fun b _ ↦ hcorr_exp_lb b
      have hmul := mul_le_mul_of_nonneg_left hsum_lb (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul
    have havg_ub : ((2 : ℝ) ^ k)⁻¹ * ∑ b : Fin k → Bool, ∫ S, corr b S ∂(P b) ≤
        √(m : ℝ) * s_scale / σ := by
      simp_rw [hcorr_int_eq]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner (j : Fin k) : ((2 : ℝ) ^ k)⁻¹ *
          ∑ b : Fin k → Bool, boolSign (b j) * ∫ S, Y j S ∂(P b) ≤ √(m : ℝ) * s_scale / σ := by
        have hfl := sum_boolSign_flip_eq j (fun b ↦ ∫ S, Y j S ∂(P b))
        have heq_j : ∑ b : Fin k → Bool, boolSign (b j) * ∫ S, Y j S ∂(P b) =
            ∑ b : Fin k → Bool, (1 / 2 : ℝ) *
              (∫ S, Y j S ∂(P (Function.update b j true)) -
                ∫ S, Y j S ∂(P (Function.update b j false))) := by
          rw [← Finset.mul_sum]; linarith
        rw [heq_j]
        have hsum_le : ∑ b : Fin k → Bool, (1 / 2 : ℝ) *
            (∫ S, Y j S ∂(P (Function.update b j true)) -
              ∫ S, Y j S ∂(P (Function.update b j false))) ≤
            (2 : ℝ) ^ k * (√(m : ℝ) * s_scale / σ) :=
          (Finset.sum_le_sum fun b _ ↦ hpair_ub b j).trans_eq (by simp [nsmul_eq_mul])
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹)
        rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul
      calc ((2 : ℝ) ^ k)⁻¹ *
            ((k : ℝ)⁻¹ * ∑ j : Fin k, ∑ b : Fin k → Bool, boolSign (b j) * ∫ S, Y j S ∂(P b))
          = (k : ℝ)⁻¹ * ∑ j : Fin k,
              (((2 : ℝ) ^ k)⁻¹ * ∑ b : Fin k → Bool, boolSign (b j) * ∫ S, Y j S ∂(P b)) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k)⁻¹ (k : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (√(m : ℝ) * s_scale / σ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hinner j) (by positivity)
        _ = √(m : ℝ) * s_scale / σ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    have hrt_le : (13 / 32 : ℝ) * σ / s_scale ≤ √(m : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      have h1 : (13 / 32 : ℝ) ≤ √(m : ℝ) * s_scale / σ := havg_lb.trans havg_ub
      have hmul := mul_le_mul_of_nonneg_right h1 hσ.le
      rwa [div_mul_cancel₀ _ hσ.ne'] at hmul
    have hsq := pow_le_pow_left₀ (by positivity) hrt_le 2
    rw [Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
    exact (le_of_eq (by ring)).trans hsq
  have hm_conf : (1 / 8 : ℝ) * (σ ^ 2 / (s_scale ^ 2 * (k : ℝ))) * Real.log (1 / δ) ≤ (m : ℝ) := by
    let bPlus : Fin k → Bool := fun _ ↦ true
    let bMinus : Fin k → Bool := fun _ ↦ false
    let E : Set (Fin m → EuclideanSpace ℝ (Fin d)) := {S | 0 ≤ ∑ j : Fin k, Y j S}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ hY_meas j)
    have hPE : 1 - δ ≤ (P bPlus).real E := by
      refine (hgood_prob bPlus).trans (measureReal_mono fun S hS ↦ ?_)
      have hc := hgood_corr bPlus hS
      simp only [bPlus, boolSign_true, one_mul] at hc
      exact le_trans (by positivity) hc
    have hQE : (P bMinus).real E ≤ δ := by
      have hsub : Good bMinus ⊆ Eᶜ := fun S hS hmem ↦ by
        have hc := hgood_corr bMinus hS
        simp only [bMinus, boolSign_false, neg_one_mul, Finset.sum_neg_distrib] at hc
        change 0 ≤ ∑ j : Fin k, Y j S at hmem
        linarith
      have hcomp := (hgood_prob bMinus).trans (measureReal_mono hsub)
      rw [probReal_compl_eq_one_sub hE_meas] at hcomp
      linarith
    have hsep := toReal_klDiv_ge_of_event_separation (P bPlus) (P bMinus)
      (klDiv_pi_multivariateGaussian_ne_top d m (θ bPlus) (θ bMinus) hσ) hE_meas hδ0 hδ1 hPE hQE
    have hkl_ub : (InformationTheory.klDiv (P bPlus) (P bMinus)).toReal ≤
        2 * (m : ℝ) * s_scale ^ 2 * (k : ℝ) / σ ^ 2 := by
      rw [show P bPlus = Measure.pi fun _ : Fin m ↦
          multivariateGaussian (θ bPlus) ((σ ^ 2) • 1) from rfl,
        show P bMinus = Measure.pi fun _ : Fin m ↦
          multivariateGaussian (θ bMinus) ((σ ^ 2) • 1) from rfl,
        toReal_klDiv_pi_multivariateGaussian_eq d m (θ bPlus) (θ bMinus) hσ]
      calc (m : ℝ) / (2 * σ ^ 2) * ‖θ bPlus - θ bMinus‖ ^ 2
          ≤ (m : ℝ) / (2 * σ ^ 2) * (4 * s_scale ^ 2 * (k : ℝ)) := by gcongr
        _ = 2 * (m : ℝ) * s_scale ^ 2 * (k : ℝ) / σ ^ 2 := by field_simp [hσ.ne']; ring
    have hlog2 : Real.log (1 / δ) ≤ 2 * Real.log (1 / (2 * δ)) := by
      have h1d : (1 / δ : ℝ) ≤ (1 / (2 * δ)) ^ 2 := by
        rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (by positivity)]; nlinarith
      have := Real.log_le_log (one_div_pos.mpr hδ0) h1d
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hcomb : (1 / 4 : ℝ) * Real.log (1 / δ) ≤ 2 * (m : ℝ) * s_scale ^ 2 * (k : ℝ) / σ ^ 2 := by
      linarith [hsep.trans hkl_ub]
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (by positivity : 0 ≤ σ ^ 2 / (2 * s_scale ^ 2 * k))
    have hlhs : (1 / 4 : ℝ) * Real.log (1 / δ) * (σ ^ 2 / (2 * s_scale ^ 2 * (k : ℝ))) =
        (1 / 8 : ℝ) * (σ ^ 2 / (s_scale ^ 2 * (k : ℝ))) * Real.log (1 / δ) := by ring
    have hrhs : 2 * (m : ℝ) * s_scale ^ 2 * (k : ℝ) / σ ^ 2 *
        (σ ^ 2 / (2 * s_scale ^ 2 * (k : ℝ))) = (m : ℝ) := by
      field_simp [hσ.ne', hs_pos.ne', hk_pos.ne']
    rwa [hlhs, hrhs] at hmul
  exact ⟨hm_dim, hm_conf⟩

/-! ### 2. High-Conditioning ($\kappa \ge 64$) Block-Gadget Construction -/

private def pairLeft (d : ℕ) (j : Fin (d / 2)) : Fin d := ⟨2 * j.1, by omega⟩
private def pairRight (d : ℕ) (j : Fin (d / 2)) : Fin d := ⟨2 * j.1 + 1, by omega⟩
private def tailIdx (d : ℕ) (r : Fin (d % 2)) : Fin d := ⟨2 * (d / 2) + r.1, by omega⟩

private def finSplitEquiv (d : ℕ) : (Fin (d / 2) × Fin 2) ⊕ Fin (d % 2) ≃ Fin d where
  toFun
    | Sum.inl (j, ⟨0, _⟩) => pairLeft d j
    | Sum.inl (j, ⟨_ + 1, _⟩) => pairRight d j
    | Sum.inr r => tailIdx d r
  invFun i :=
    if h : i.1 < 2 * (d / 2) then
      Sum.inl (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩)
    else
      Sum.inr ⟨i.1 - 2 * (d / 2), by omega⟩
  left_inv x := by
    rcases x with ⟨j, ⟨k, hk⟩⟩ | ⟨r, hr⟩
    · have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · simp only [pairLeft, show 2 * j.1 < 2 * (d / 2) by omega, ↓reduceDIte, Sum.inl.injEq,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      · simp only [pairRight, show 2 * j.1 + 1 < 2 * (d / 2) by omega, ↓reduceDIte, Sum.inl.injEq,
          Prod.mk.injEq, Fin.ext_iff]
        omega
    · simp only [tailIdx, show ¬ (2 * (d / 2) + r < 2 * (d / 2)) by omega, ↓reduceDIte,
        Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv i := by
    by_cases h : i.1 < 2 * (d / 2)
    · rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · simp only [h, hm, ↓reduceDIte, pairLeft, Fin.ext_iff]; omega
      · simp only [h, hm, ↓reduceDIte, pairRight, Fin.ext_iff]; omega
    · simp only [h, ↓reduceDIte, tailIdx, Fin.ext_iff]; omega

private lemma sum_fin_pairs_tail (d : ℕ) (g : Fin d → ℝ) :
    ∑ i : Fin d, g i =
      (∑ j : Fin (d / 2), (g (pairLeft d j) + g (pairRight d j))) +
        ∑ r : Fin (d % 2), g (tailIdx d r) := by
  rw [← Fintype.sum_equiv (finSplitEquiv d) (fun x ↦ g (finSplitEquiv d x)) g (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finSplitEquiv]

private lemma sc_opt_lower_kappa_ge {d : ℕ} (hd : 2 ≤ d) {R : ℝ≥0∞} (hR : 1 ≤ R)
    {μ L σ : ℝ} (hμ : 0 < μ) (hκ : 64 ≤ L / μ) (hσ : 0 < σ) :
    let c₁ : ℝ := 1 / 192
    let c₀ : ℝ := c₁ / 72
    let c_hi : ℝ := min ((13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / (64 * 9))
      ((1 / 8 : ℝ) * c₁ ^ 2 / (64 * 3)) / 2
    ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, Measurable (f x)) ∧ (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * μ * d → 0 < δ → δ ≤ 1 / 4 →
        ∀ m : ℕ, IsOptSampleSize (linftyIntBall d R) f ε δ
            (scDistributionClass (linftyIntBall d R) f σ) m →
          c_hi * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) := by
  intro c₁ c₀ c_hi
  let dbar : ℕ := d / 2
  have hdbar1 : 1 ≤ dbar := by dsimp [dbar]; omega
  have hd_le_3dbar : (d : ℝ) ≤ 3 * (dbar : ℝ) := by
    have : d ≤ 3 * dbar := by dsimp [dbar]; omega
    exact_mod_cast this
  let sEff : ℝ := if R = ⊤ then √(L / μ) else min (√(L / μ)) ((⌊R.toReal⌋₊ : ℝ))
  have hκ8 : 8 ≤ √(L / μ) := Real.le_sqrt_of_sq_le (by linarith)
  have hsEff_ge1 : 1 ≤ sEff := by
    by_cases htop : R = ⊤
    · simp only [sEff, htop, ↓reduceIte]; linarith
    · simp only [sEff, htop, ↓reduceIte, le_min_iff]
      have hr1 : (1 : ℕ) ≤ ⌊R.toReal⌋₊ :=
        Nat.le_floor (by simpa using ENNReal.toReal_mono htop hR)
      exact ⟨by linarith, by exact_mod_cast hr1⟩
  have hsEff_sq : sEff ^ 2 = effectiveKappa (L / μ) R := by
    by_cases htop : R = ⊤
    · simp only [sEff, effectiveKappa_def, htop, ↓reduceIte]
      exact Real.sq_sqrt (by linarith)
    · simp only [sEff, effectiveKappa_def, htop, ↓reduceIte]
      have hrt_nn : 0 ≤ √(L / μ) := Real.sqrt_nonneg _
      have hr_nn : 0 ≤ ((⌊R.toReal⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases min_cases (√(L / μ)) ((⌊R.toReal⌋₊ : ℕ) : ℝ) with ⟨heq, hle⟩ | ⟨heq, hle⟩
      · rw [heq, Real.sq_sqrt (by linarith)]
        symm; exact min_eq_left <| by
          have hsq := pow_le_pow_left₀ hrt_nn hle 2
          rwa [Real.sq_sqrt (by linarith)] at hsq
      · rw [heq]
        symm; exact min_eq_right <| by
          have hsq := pow_le_pow_left₀ hr_nn hle.le 2
          rwa [Real.sq_sqrt (by linarith)] at hsq
  let τ : ℕ := max 1 ⌊sEff / 4⌋₊
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ1
  have hτ_le_sq : (τ : ℝ) ^ 2 ≤ (L / μ) / 16 := by
    rcases max_cases 1 ⌊sEff / 4⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp [τ]; rw [heq]; norm_num; linarith
    · dsimp [τ]; rw [heq]
      have hfl : ((⌊sEff / 4⌋₊ : ℕ) : ℝ) ≤ √(L / μ) / 4 := by
        refine (Nat.floor_le (by linarith)).trans ?_
        by_cases htop : R = ⊤
        · simp [sEff, htop]
        · simp only [sEff, htop, ↓reduceIte]; linarith [min_le_left (√(L / μ)) ((⌊R.toReal⌋₊ : ℝ))]
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
      rwa [div_pow, Real.sq_sqrt (by linarith), show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
  have hτ_ge_sq : (1 / 64 : ℝ) * effectiveKappa (L / μ) R ≤ (τ : ℝ) ^ 2 := by
    rw [← hsEff_sq]
    have hrt : sEff / 8 ≤ (τ : ℝ) := by
      by_cases h8 : sEff < 8
      · have h1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
        linarith
      · push Not at h8
        have hfl : sEff / 4 - 1 < (⌊sEff / 4⌋₊ : ℝ) := by
          linarith [Nat.lt_floor_add_one (sEff / 4)]
        have htau : (⌊sEff / 4⌋₊ : ℝ) ≤ τ := by exact_mod_cast le_max_right 1 ⌊sEff / 4⌋₊
        linarith
    have hsq := pow_le_pow_left₀ (by linarith) hrt 2
    linarith [show (sEff / 8) ^ 2 = (1 / 64 : ℝ) * sEff ^ 2 by ring]
  have hτ_le_R : ENNReal.ofReal (τ : ℝ) ≤ R := by
    by_cases htop : R = ⊤
    · simp [htop]
    · have hle_fl : (τ : ℝ) ≤ (⌊R.toReal⌋₊ : ℝ) := by
        rcases max_cases 1 ⌊sEff / 4⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
        · dsimp [τ]; rw [heq]
          exact_mod_cast (Nat.le_floor (by simpa using ENNReal.toReal_mono htop hR))
        · dsimp [τ]; rw [heq]
          have h1 : ((⌊sEff / 4⌋₊ : ℕ) : ℝ) ≤ sEff / 4 := Nat.floor_le (by linarith)
          have h2 : sEff ≤ (⌊R.toReal⌋₊ : ℝ) := by
            simp only [sEff, htop, ↓reduceIte]; exact min_le_right _ _
          linarith
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr (hle_fl.trans (Nat.floor_le
        ENNReal.toReal_nonneg))
  let blockProj (j : Fin dbar) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x (pairLeft d j), x (pairRight d j)]
  let f₀ (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (∑ j : Fin dbar, (μ * (x (pairLeft d j) - (τ : ℝ) * x (pairRight d j)) ^ 2 +
      L / 4 * (x (pairRight d j) - 1 / 2) ^ 2)) +
      ∑ r : Fin (d % 2), μ / 2 * (x (tailIdx d r)) ^ 2
  let f (x z : EuclideanSpace ℝ (Fin d)) : ℝ := f₀ x - ⟪z, x⟫
  have hf_meas (x : EuclideanSpace ℝ (Fin d)) : Measurable (f x) :=
    measurable_const.sub (Continuous.inner continuous_id continuous_const).measurable
  have h64μ : 64 * μ ≤ L := (le_div_iff₀ hμ).mp hκ
  have hL : 0 < L := by linarith
  have h16τ : 16 * μ * (τ : ℝ) ^ 2 ≤ L := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hτ_le_sq
    linarith [(le_div_iff₀ hμ).mp (by linarith : 16 * (τ : ℝ) ^ 2 ≤ L / μ)]
  have hf_sc (z : EuclideanSpace ℝ (Fin d)) : IsStronglyConvexSmooth μ L (fun x ↦ f x z) := by
    let φ₁ (w : EuclideanSpace ℝ (Fin d)) : ℝ := f w z - μ / 2 * ‖w‖ ^ 2
    let φ₂ (w : EuclideanSpace ℝ (Fin d)) : ℝ := L / 2 * ‖w‖ ^ 2 - f w z
    have hnorm_split (w : EuclideanSpace ℝ (Fin d)) :
        ‖w‖ ^ 2 = (∑ j : Fin dbar, ((w (pairLeft d j)) ^ 2 + (w (pairRight d j)) ^ 2)) +
          ∑ r : Fin (d % 2), (w (tailIdx d r)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have := sum_fin_pairs_tail d (fun i ↦ ‖w i‖ ^ 2)
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]
    refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩,
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩⟩
    · change φ₁ (a • u + b • v) ≤ a • φ₁ u + b • φ₁ v; simp only [smul_eq_mul]
      let q₁ (j : Fin dbar) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
        μ * (w (pairLeft d j) - (τ : ℝ) * w (pairRight d j)) ^ 2 +
          L / 4 * (w (pairRight d j) - 1 / 2) ^ 2 -
          μ / 2 * ((w (pairLeft d j)) ^ 2 + (w (pairRight d j)) ^ 2)
      have hφ₁_eq (w : EuclideanSpace ℝ (Fin d)) :
          φ₁ w = (∑ j : Fin dbar, q₁ j w) - ⟪z, w⟫ := by
        dsimp [φ₁, f, f₀, q₁]; rw [hnorm_split]
        simp only [Finset.sum_sub_distrib, mul_add, Finset.mul_sum]; ring
      have hq₁_comb (j : Fin dbar) :
          a * q₁ j u + b * q₁ j v - q₁ j (a • u + b • v) =
            a * b * (μ / 2 * ((u (pairLeft d j) - v (pairLeft d j)) -
              2 * (τ : ℝ) * (u (pairRight d j) - v (pairRight d j))) ^ 2 +
              (L / 4 - μ * (τ : ℝ) ^ 2 - μ / 2) * (u (pairRight d j) - v (pairRight d j)) ^ 2) := by
        simp only [q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        obtain rfl := eq_sub_of_add_eq' hab; ring
      have hterm_nn (j : Fin dbar) : 0 ≤ a * q₁ j u + b * q₁ j v - q₁ j (a • u + b • v) := by
        rw [hq₁_comb j]
        have hcoef1 : 0 ≤ L / 4 - μ * (τ : ℝ) ^ 2 - μ / 2 := by linarith
        exact mul_nonneg (mul_nonneg ha hb) (add_nonneg (by positivity)
          (mul_nonneg hcoef1 (sq_nonneg _)))
      have hsum_nn : 0 ≤ ∑ j : Fin dbar, (a * q₁ j u + b * q₁ j v - q₁ j (a • u + b • v)) :=
        Finset.sum_nonneg fun j _ ↦ hterm_nn j
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nn
      rw [hφ₁_eq (a • u + b • v), hφ₁_eq u, hφ₁_eq v, inner_add_right, inner_smul_right,
        inner_smul_right]
      linarith
    · change φ₂ (a • u + b • v) ≤ a • φ₂ u + b • φ₂ v; simp only [smul_eq_mul]
      let q₂ (j : Fin dbar) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
        L / 2 * ((w (pairLeft d j)) ^ 2 + (w (pairRight d j)) ^ 2) -
          (μ * (w (pairLeft d j) - (τ : ℝ) * w (pairRight d j)) ^ 2 +
            L / 4 * (w (pairRight d j) - 1 / 2) ^ 2)
      let t₂ (r : Fin (d % 2)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
        (L - μ) / 2 * (w (tailIdx d r)) ^ 2
      have hφ₂_eq (w : EuclideanSpace ℝ (Fin d)) :
          φ₂ w = (∑ j : Fin dbar, q₂ j w) + (∑ r : Fin (d % 2), t₂ r w) + ⟪z, w⟫ := by
        have ht_eq : ∑ r : Fin (d % 2), t₂ r w =
            ∑ r : Fin (d % 2), L / 2 * (w (tailIdx d r)) ^ 2 -
              ∑ r : Fin (d % 2), μ / 2 * (w (tailIdx d r)) ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [t₂]; ring
        have hq_eq : ∑ j : Fin dbar, q₂ j w =
            ∑ j : Fin dbar,
                (L / 2 * (w (pairLeft d j)) ^ 2 + L / 2 * (w (pairRight d j)) ^ 2) -
              ∑ j : Fin dbar,
                (μ * (w (pairLeft d j) - (τ : ℝ) * w (pairRight d j)) ^ 2 +
                  L / 4 * (w (pairRight d j) - 1 / 2) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [q₂]; ring
        dsimp [φ₂, f, f₀]
        rw [hnorm_split, hq_eq, ht_eq]
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        ring
      have hq₂_comb (j : Fin dbar) :
          a * q₂ j u + b * q₂ j v - q₂ j (a • u + b • v) =
            a * b * (L / 4 * ((u (pairLeft d j) - v (pairLeft d j)) +
              4 * μ * (τ : ℝ) / L * (u (pairRight d j) - v (pairRight d j))) ^ 2 +
              (L / 4 - μ) * (u (pairLeft d j) - v (pairLeft d j)) ^ 2 +
              (L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L) *
                (u (pairRight d j) - v (pairRight d j)) ^ 2) := by
        simp only [q₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        obtain rfl := eq_sub_of_add_eq' hab; field_simp [hL.ne']; ring
      have hq₂_nn (j : Fin dbar) : 0 ≤ a * q₂ j u + b * q₂ j v - q₂ j (a • u + b • v) := by
        rw [hq₂_comb j]
        have hcoef : 0 ≤ L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L :=
          (show (L * (L / 4 - μ * (τ : ℝ) ^ 2) - 4 * μ * (μ * (τ : ℝ) ^ 2)) / L =
              L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L by field_simp [hL.ne']) ▸
            div_nonneg (by nlinarith) hL.le
        have hcoef0 : 0 ≤ L / 4 - μ := by linarith
        exact mul_nonneg (mul_nonneg ha hb) (add_nonneg (add_nonneg (by positivity)
          (mul_nonneg hcoef0 (sq_nonneg _))) (mul_nonneg hcoef (sq_nonneg _)))
      have ht₂_nn (r : Fin (d % 2)) : 0 ≤ a * t₂ r u + b * t₂ r v - t₂ r (a • u + b • v) := by
        have hcomb : a * t₂ r u + b * t₂ r v - t₂ r (a • u + b • v) =
            a * b * ((L - μ) / 2 * (u (tailIdx d r) - v (tailIdx d r)) ^ 2) := by
          simp only [t₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          obtain rfl := eq_sub_of_add_eq' hab; ring
        rw [hcomb]
        have hLμ : 0 ≤ (L - μ) / 2 := by linarith
        exact mul_nonneg (mul_nonneg ha hb) (mul_nonneg hLμ (sq_nonneg _))
      have hsum_q : 0 ≤ ∑ j : Fin dbar, (a * q₂ j u + b * q₂ j v - q₂ j (a • u + b • v)) :=
        Finset.sum_nonneg fun j _ ↦ hq₂_nn j
      have hsum_t : 0 ≤ ∑ r : Fin (d % 2), (a * t₂ r u + b * t₂ r v - t₂ r (a • u + b • v)) :=
        Finset.sum_nonneg fun r _ ↦ ht₂_nn r
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_q hsum_t
      rw [hφ₂_eq (a • u + b • v), hφ₂_eq u, hφ₂_eq v, inner_add_right, inner_smul_right,
        inner_smul_right]
      linarith
  refine ⟨f, hf_meas, hf_sc, ?_⟩
  intro ε δ hε hε_le hδ0 hδ1 m hm_opt
  have hm_pos : 0 < m := (isOptSampleSize_iff.mp hm_opt).1
  let γ : ℝ := ε / (c₁ * (dbar : ℝ))
  have hdbar_pos : (0 : ℝ) < dbar := Nat.cast_pos.mpr hdbar1
  have hγ_pos : 0 < γ := by dsimp [γ, c₁]; positivity
  have hγ_le : γ ≤ μ / 24 := by
    have hc1_pos : (0 : ℝ) < c₁ := by norm_num [c₁]
    dsimp [γ]
    rw [div_le_iff₀ (mul_pos hc1_pos hdbar_pos)]
    calc ε ≤ c₁ / 72 * μ * (d : ℝ) := hε_le
      _ ≤ c₁ / 72 * μ * (3 * (dbar : ℝ)) := by gcongr
      _ = μ / 24 * (c₁ * (dbar : ℝ)) := by ring
  let θ (b : Fin dbar → Bool) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦
      if h : i.1 / 2 < dbar ∧ i.1 % 2 = 0 then γ * boolSign (b ⟨i.1 / 2, h.1⟩) / (τ : ℝ) else 0
  have hθ_left (b : Fin dbar → Bool) (j : Fin dbar) :
      θ b (pairLeft d j) = γ * boolSign (b j) / (τ : ℝ) := by
    simp only [θ, pairLeft]
    have h1 : (2 * j.1) / 2 < dbar := by omega
    have h2 : (2 * j.1) % 2 = 0 := by omega
    simp only [h1, h2, and_self, ↓reduceDIte, show (⟨(2 * j.1) / 2, h1⟩ : Fin dbar) = j from by
      ext; dsimp; omega]
  have hθ_right (b : Fin dbar → Bool) (j : Fin dbar) : θ b (pairRight d j) = 0 := by
    simp only [θ, pairRight]
    have h2 : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
    simp only [h2, and_false, ↓reduceDIte]
  have hθ_tail (b : Fin dbar → Bool) (r : Fin (d % 2)) : θ b (tailIdx d r) = 0 := by
    simp only [θ, tailIdx]
    have h1 : ¬ ((2 * (d / 2) + r.1) / 2 < dbar) := by dsimp [dbar]; omega
    simp only [h1, false_and, ↓reduceDIte]
  have hθ_mem (b : _) :
      multivariateGaussian (θ b) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∈
        scDistributionClass (linftyIntBall d R) f σ :=
    quad_offset_mem_scDistributionClass (linftyIntBall d R) f₀ (θ b) σ
  have hθ_flip (b : Fin dbar → Bool) (j₀ : Fin dbar) :
      ‖θ (Function.update b j₀ true) - θ (Function.update b j₀ false)‖ ^ 2 ≤
        4 * (γ / (τ : ℝ)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hs := sum_fin_pairs_tail d fun i ↦ ‖(θ (Function.update b j₀ true) -
      θ (Function.update b j₀ false)) i‖ ^ 2
    rw [hs]
    simp only [PiLp.sub_apply, hθ_right, sub_self, norm_zero, zero_pow two_ne_zero,
      add_zero, hθ_tail, Finset.sum_const_zero, hθ_left]
    rw [Finset.sum_eq_single j₀]
    · simp only [Function.update_self, boolSign_true, mul_one, boolSign_false, mul_neg,
        Real.norm_eq_abs, sq_abs]
      exact le_of_eq (by ring)
    · intro j _ hne
      simp only [Function.update_of_ne hne, sub_self, norm_zero, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hθ_pair :
      ‖θ (fun _ ↦ true) - θ (fun _ ↦ false)‖ ^ 2 ≤ 4 * (γ / (τ : ℝ)) ^ 2 * (dbar : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hs := sum_fin_pairs_tail d fun i ↦ ‖(θ (fun _ ↦ true) - θ (fun _ ↦ false)) i‖ ^ 2
    rw [hs]
    simp only [PiLp.sub_apply, hθ_right, sub_self, norm_zero, zero_pow two_ne_zero,
      add_zero, hθ_tail, Finset.sum_const_zero, hθ_left, boolSign_true, mul_one, boolSign_false,
      mul_neg, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  let xMin (b : Fin dbar → Bool) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦
      if h : i.1 / 2 < dbar then
        if b ⟨i.1 / 2, h⟩ then if i.1 % 2 = 0 then (τ : ℝ) else 1 else 0
      else 0
  have hxMin_block (b : Fin dbar → Bool) (j : Fin dbar) :
      blockProj j (xMin b) = scBlockOptPoint τ (b j) := by
    ext i; fin_cases i
    · simp only [blockProj, xMin, pairLeft, show (2 * j.1) / 2 < dbar by omega, ↓reduceDIte,
        show (⟨(2 * j.1) / 2, by omega⟩ : Fin dbar) = j from by ext; dsimp; omega,
        show (2 * j.1) % 2 = 0 by omega, ↓reduceIte]
      cases b j <;> simp
    · simp only [blockProj, xMin, pairRight, show (2 * j.1 + 1) / 2 < dbar by omega, ↓reduceDIte,
        show (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin dbar) = j from by ext; dsimp; omega,
        show ¬ ((2 * j.1 + 1) % 2 = 0) by omega, ↓reduceIte]
      cases b j <;> simp
  have hxMin_tail (b : Fin dbar → Bool) (r : Fin (d % 2)) : xMin b (tailIdx d r) = 0 := by
    simp only [xMin, tailIdx, show ¬ ((2 * (d / 2) + r.1) / 2 < dbar) by
      dsimp [dbar]; omega, ↓reduceDIte]
  have hxMin_mem (b : Fin dbar → Bool) : xMin b ∈ linftyIntBall d R := by
    rw [mem_linftyIntBall_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [xMin]; split_ifs
      · exact (abs_of_nonneg hτ_pos.le).symm ▸ hτ_le_R
      · simpa using hR
      · simp
      · simp
    · simp only [xMin]; split_ifs
      · exact ⟨(τ : ℤ), by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
  let hatB (x : EuclideanSpace ℝ (Fin d)) (j : Fin dbar) : ℝ := scBlockDecoder τ (blockProj j x)
  have hhatB_meas (j : Fin dbar) : Measurable (fun x ↦ hatB x j) := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) |
        x (pairLeft d j) = (τ : ℝ) ∧ x (pairRight d j) = 1} :=
      (isClosed_eq (PiLp.continuous_apply 2 _ _) continuous_const).measurableSet.inter
        (isClosed_eq (PiLp.continuous_apply 2 _ _) continuous_const).measurableSet
    have heq : (fun x ↦ hatB x j) = fun x ↦
        if x (pairLeft d j) = (τ : ℝ) ∧ x (pairRight d j) = 1 then (1 : ℝ) else -1 := by
      ext x; simp [hatB, scBlockDecoder_apply, blockProj]
    rw [heq]; exact Measurable.ite hset measurable_const measurable_const
  have hhatB_bd (x : _) (j : Fin dbar) : |hatB x j| ≤ 1 := by
    simp only [hatB, scBlockDecoder_apply]; split_ifs <;> norm_num
  have hpop_eq (b : Fin dbar → Bool) (x : EuclideanSpace ℝ (Fin d)) :
      populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) x =
        (∑ j : Fin dbar, scBlockGadget μ L τ γ (b j) (blockProj j x)) +
          ∑ r : Fin (d % 2), μ / 2 * (x (tailIdx d r)) ^ 2 := by
    let D_b := multivariateGaussian (θ b) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    have hD_id : ProbabilityTheory.HasGaussianLaw id D_b :=
      ProbabilityTheory.IsGaussian.hasGaussianLaw_id
    have heq (w : EuclideanSpace ℝ (Fin d)) :
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, w⟫) = fun z ↦ (innerSL ℝ w) z := by
      ext z; simp [real_inner_comm]
    have hlin : ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, x⟫ ∂D_b = ⟪θ b, x⟫ := by
      rw [heq x, (innerSL ℝ x).integral_comp_id_comm hD_id.integrable,
        integral_id_multivariateGaussian]
      simp [real_inner_comm]
    rw [populationLoss_apply, show f x = fun z ↦ f₀ x - ⟪z, x⟫ from rfl,
      integral_sub (integrable_const _) (heq x ▸ (hD_id.map (innerSL ℝ x)).integrable),
      integral_const, probReal_univ, one_smul, hlin]
    have hin_eq : ⟪θ b, x⟫ = ∑ j : Fin dbar, γ * boolSign (b j) * (x (pairLeft d j) / (τ : ℝ)) := by
      rw [PiLp.inner_apply, sum_fin_pairs_tail d fun i ↦ inner ℝ (θ b i) (x i)]
      simp only [RCLike.inner_apply, conj_trivial, hθ_right, mul_zero, add_zero, hθ_tail,
        Finset.sum_const_zero, hθ_left]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp [f₀]
    rw [hin_eq, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [scBlockGadget_apply, blockProj, boolSign_def]
  have hgad := scBlockGadget_properties hμ hκ hτ1 hτ_le_sq hγ_pos hγ_le
  have hregret (b : Fin dbar → Bool) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ linftyIntBall d R) :
      (γ / 24) * ((dbar : ℝ) - ∑ j : Fin dbar, boolSign (b j) * hatB x j) ≤
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) x -
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) (xMin b) := by
    rw [hpop_eq b x, hpop_eq b (xMin b)]
    have htail_nn : 0 ≤ ∑ r : Fin (d % 2), μ / 2 * (x (tailIdx d r)) ^ 2 -
        ∑ r : Fin (d % 2), μ / 2 * (xMin b (tailIdx d r)) ^ 2 := by
      simp only [hxMin_tail, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero, sub_zero]
      exact Finset.sum_nonneg fun r _ ↦ by positivity
    have hblock_mem (j : Fin dbar) : blockProj j x ∈ intLattice 2 := by
      rw [mem_linftyIntBall_iff] at hx
      rw [mem_intLattice_iff]; intro i; fin_cases i
      · exact hx.2 (pairLeft d j)
      · exact hx.2 (pairRight d j)
    have hsum_block : (γ / 24) * ((dbar : ℝ) - ∑ j : Fin dbar, boolSign (b j) * hatB x j) ≤
        ∑ j : Fin dbar, (scBlockGadget μ L τ γ (b j) (blockProj j x) -
          scBlockGadget μ L τ γ (b j) (blockProj j (xMin b))) := by
      calc (γ / 24) * ((dbar : ℝ) - ∑ j : Fin dbar, boolSign (b j) * hatB x j)
          = ∑ j : Fin dbar, (γ / 24) * (1 - boolSign (b j) * scBlockDecoder τ (blockProj j x)) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j : Fin dbar, (scBlockGadget μ L τ γ (b j) (blockProj j x) -
              scBlockGadget μ L τ γ (b j) (scBlockOptPoint τ (b j))) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [boolSign_def] using hgad.2.2 (b j) (blockProj j x) (hblock_mem j)
        _ = ∑ j : Fin dbar, (scBlockGadget μ L τ γ (b j) (blockProj j x) -
              scBlockGadget μ L τ γ (b j) (blockProj j (xMin b))) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hxMin_block b j]
    rw [Finset.sum_sub_distrib] at hsum_block
    linarith
  have hε_cond : ε ≤ (1 / 8 : ℝ) * (γ / 24) * (dbar : ℝ) := by
    have : (1 / 8 : ℝ) * (γ / 24) * (dbar : ℝ) = ε := by dsimp [γ, c₁]; field_simp; norm_num
    exact this.symm.le
  obtain ⟨hm_dim, hm_conf⟩ := gaussian_product_sign_lower hdbar1 hm_pos hσ
    (div_pos hγ_pos hτ_pos) (by positivity) hδ0 hδ1 hε_cond θ hθ_mem hθ_flip hθ_pair xMin
    hxMin_mem hatB hhatB_meas hhatB_bd hregret hm_opt
  have hdim_scaled : (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / (64 * 9) *
      (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2) ≤ (m : ℝ) := by
    have heq : (13 / 32 : ℝ) ^ 2 * (σ ^ 2 / (γ / (τ : ℝ)) ^ 2) =
        (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * (dbar : ℝ) ^ 2 * (τ : ℝ) ^ 2 / ε ^ 2) := by
      dsimp [γ]; field_simp [hε.ne', hτ_pos.ne']
    rw [heq] at hm_dim
    have hd_sq : (d : ℝ) ^ 2 / 9 ≤ (dbar : ℝ) ^ 2 := by
      have h1 : (d : ℝ) / 3 ≤ (dbar : ℝ) := by linarith
      nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
    have hlow : (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * ((d : ℝ) ^ 2 / 9) *
        ((1 / 64 : ℝ) * effectiveKappa (L / μ) R) / ε ^ 2) ≤
        (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * (dbar : ℝ) ^ 2 * (τ : ℝ) ^ 2 / ε ^ 2) := by
      have heff_nn : 0 ≤ effectiveKappa (L / μ) R := by rw [← hsEff_sq]; positivity
      gcongr
    exact (le_of_eq (by ring)).trans (hlow.trans hm_dim)
  have hconf_scaled : (1 / 8 : ℝ) * c₁ ^ 2 / (64 * 3) *
      (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2) ≤ (m : ℝ) := by
    have heq : (1 / 8 : ℝ) * (σ ^ 2 / ((γ / (τ : ℝ)) ^ 2 * (dbar : ℝ))) * Real.log (1 / δ) =
        (1 / 8 : ℝ) * c₁ ^ 2 * (σ ^ 2 * (dbar : ℝ) * (τ : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2) := by
      dsimp [γ]; field_simp [hε.ne', hτ_pos.ne', hdbar_pos.ne']
    rw [heq] at hm_conf
    have hd3 : (d : ℝ) / 3 ≤ (dbar : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have heff_nn : 0 ≤ effectiveKappa (L / μ) R := by rw [← hsEff_sq]; positivity
    have hlow : (1 / 8 : ℝ) * c₁ ^ 2 * (σ ^ 2 * ((d : ℝ) / 3) *
        ((1 / 64 : ℝ) * effectiveKappa (L / μ) R) * Real.log (1 / δ) / ε ^ 2) ≤
        (1 / 8 : ℝ) * c₁ ^ 2 *
          (σ ^ 2 * (dbar : ℝ) * (τ : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2) := by
      gcongr
    exact (le_of_eq (by ring)).trans (hlow.trans hm_conf)
  have heff_nn : 0 ≤ effectiveKappa (L / μ) R := by rw [← hsEff_sq]; positivity
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hdim_c : 2 * c_hi * (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (by dsimp [c_hi]; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_left _ _)
      (by positivity)).trans hdim_scaled
  have hconf_c : 2 * c_hi *
      (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (by dsimp [c_hi]; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _)
      (by positivity)).trans hconf_scaled
  have havg : c_hi * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
      ((d : ℝ) + Real.log (1 / δ)) =
      (2 * c_hi * (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2) +
        2 * c_hi *
          (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2)) / 2 := by
    ring
  rw [havg]; linarith

/-! ### 3. Well-Conditioned ($1 \le \kappa < 64$) Coordinate-Gaussian Lower Bound -/

private lemma sc_opt_lower_kappa_lt {d : ℕ} (hd : 2 ≤ d) {R : ℝ≥0∞} (hR : 1 ≤ R)
    {μ L σ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hκ : L / μ < 64) (hσ : 0 < σ) :
    let c₁ : ℝ := 1 / 192
    let c₀ : ℝ := c₁ / 72
    let c_hi : ℝ := min ((13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / (64 * 9))
      ((1 / 8 : ℝ) * c₁ ^ 2 / (64 * 3)) / 2
    ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, Measurable (f x)) ∧ (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * μ * d → 0 < δ → δ ≤ 1 / 4 →
        ∀ m : ℕ, IsOptSampleSize (linftyIntBall d R) f ε δ
            (scDistributionClass (linftyIntBall d R) f σ) m →
          c_hi * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) := by
  intro c₁ c₀ c_hi
  let f (x z : EuclideanSpace ℝ (Fin d)) : ℝ := μ / 2 * ‖x‖ ^ 2 - ⟪z, x⟫
  have hf_meas (x : EuclideanSpace ℝ (Fin d)) : Measurable (f x) :=
    measurable_const.sub (Continuous.inner continuous_id continuous_const).measurable
  refine ⟨f, hf_meas, quad_linear_isStronglyConvexSmooth hμL, ?_⟩
  intro ε δ hε hε_le hδ0 hδ1 m hm_opt
  have hm_pos : 0 < m := (isOptSampleSize_iff.mp hm_opt).1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let γ : ℝ := ε / (c₁ * (d : ℝ))
  have hγ_pos : 0 < γ := by dsimp [γ, c₁]; positivity
  have hγ_le : γ ≤ μ / 72 := by
    have hc1_pos : (0 : ℝ) < c₁ := by norm_num [c₁]
    dsimp [γ]
    rw [div_le_iff₀ (mul_pos hc1_pos hd_pos)]
    calc ε ≤ c₁ / 72 * μ * (d : ℝ) := hε_le
      _ = μ / 72 * (c₁ * (d : ℝ)) := by ring
  let θ (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ μ / 2 + γ * boolSign (b j)
  have hθ_mem (b : _) :
      multivariateGaussian (θ b) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∈
        scDistributionClass (linftyIntBall d R) f σ :=
    quad_offset_mem_scDistributionClass (linftyIntBall d R) (fun x ↦ μ / 2 * ‖x‖ ^ 2) (θ b) σ
  have hθ_flip (b : Fin d → Bool) (j₀ : Fin d) :
      ‖θ (Function.update b j₀ true) - θ (Function.update b j₀ false)‖ ^ 2 ≤ 4 * γ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j₀]
    · simp only [PiLp.sub_apply, θ, Function.update_self, boolSign_true, mul_one,
        boolSign_false, mul_neg, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (by ring)
    · intro j _ hne; simp [θ, Function.update_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hθ_pair : ‖θ (fun _ ↦ true) - θ (fun _ ↦ false)‖ ^ 2 ≤ 4 * γ ^ 2 * (d : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hs : ∑ j : Fin d, ‖(θ (fun _ ↦ true) - θ (fun _ ↦ false)) j‖ ^ 2 =
        ∑ _j : Fin d, 4 * γ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
      simp only [PiLp.sub_apply, θ, boolSign_true, mul_one, boolSign_false,
        mul_neg, Real.norm_eq_abs, sq_abs]
      ring
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  let xMin (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ if b j then 1 else 0
  have hxMin_mem (b : Fin d → Bool) : xMin b ∈ linftyIntBall d R := by
    rw [mem_linftyIntBall_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [xMin]; split_ifs
      · simpa using hR
      · simp
    · simp only [xMin]; split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  let hatB (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ := if 1 ≤ x j then 1 else -1
  have hhatB_meas (j : Fin d) : Measurable (fun x ↦ hatB x j) :=
    Measurable.ite (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ j).measurable)
      measurable_const measurable_const
  have hhatB_bd (x : _) (j : Fin d) : |hatB x j| ≤ 1 := by
    simp only [hatB]; split_ifs <;> norm_num
  have hregret (b : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ linftyIntBall d R) :
      (γ / 2) * ((d : ℝ) - ∑ j : Fin d, boolSign (b j) * hatB x j) ≤
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) x -
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) (xMin b) := by
    have hpop (w : EuclideanSpace ℝ (Fin d)) :
        populationLoss f (multivariateGaussian (θ b) ((σ ^ 2) • 1)) w =
          ∑ j : Fin d, (μ / 2 * (w j) ^ 2 - (μ / 2 + γ * boolSign (b j)) * w j) := by
      let D_b := multivariateGaussian (θ b) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
      have hD_id : ProbabilityTheory.HasGaussianLaw id D_b :=
        ProbabilityTheory.IsGaussian.hasGaussianLaw_id
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, w⟫) = fun z ↦ (innerSL ℝ w) z := by
        ext z; simp [real_inner_comm]
      have hlin : ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, w⟫ ∂D_b = ⟪θ b, w⟫ := by
        rw [heq, (innerSL ℝ w).integral_comp_id_comm hD_id.integrable,
          integral_id_multivariateGaussian]
        simp [real_inner_comm]
      rw [populationLoss_apply, show f w = fun z ↦ μ / 2 * ‖w‖ ^ 2 - ⟪z, w⟫ from rfl,
        integral_sub (integrable_const _) (heq ▸ (hD_id.map (innerSL ℝ w)).integrable),
        integral_const, probReal_univ, one_smul, hlin, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, θ]; ring
    rw [hpop x, hpop (xMin b), ← Finset.sum_sub_distrib]
    have hcoord (j : Fin d) :
        (γ / 2) * (1 - boolSign (b j) * hatB x j) ≤
          (μ / 2 * (x j) ^ 2 - (μ / 2 + γ * boolSign (b j)) * x j) -
          (μ / 2 * (xMin b j) ^ 2 - (μ / 2 + γ * boolSign (b j)) * xMin b j) := by
      rw [mem_linftyIntBall_iff] at hx
      obtain ⟨z, hz⟩ := hx.2 j
      have hz_cases : z = 0 ∨ z = 1 ∨ z ≤ -1 ∨ 2 ≤ z := by omega
      have hpoly (u : ℝ) : u ^ 2 - u = u * (u - 1) := by ring
      cases hbj : b j
      · have hxm : xMin b j = 0 := by simp [xMin, hbj]
        rw [hxm, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero, sub_zero, boolSign_false]
        have hdiff : μ / 2 * (x j) ^ 2 - (μ / 2 + γ * -1) * x j =
            μ / 2 * (x j * (x j - 1)) + γ * x j := by ring
        rw [hdiff]
        rcases hz_cases with rfl | rfl | hle | hge
        · simp only [hz, Int.cast_zero, hatB, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
          norm_num
        · simp only [hz, Int.cast_one, hatB, le_refl, ↓reduceIte]; linarith
        · have hge2 : (2 : ℝ) ≤ x j * (x j - 1) := by
            have hiz : (2 : ℤ) ≤ z * (z - 1) := by nlinarith
            have hrz : (2 : ℝ) ≤ ((z * (z - 1) : ℤ) : ℝ) := by exact_mod_cast hiz
            simpa [hz] using hrz
          have hx_ge : -(x j * (x j - 1)) ≤ x j := by
            have hiz : -(z * (z - 1)) ≤ z := by nlinarith
            have hrz : (-(z * (z - 1) : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hiz
            simpa [hz] using hrz
          have h1 : γ / 2 * (1 - -1 * hatB x j) ≤ γ := by
            dsimp [hatB]; split_ifs <;> linarith
          nlinarith [mul_le_mul_of_nonneg_left hx_ge hγ_pos.le]
        · have hge2 : (2 : ℝ) ≤ x j * (x j - 1) := by
            have hiz : (2 : ℤ) ≤ z * (z - 1) := by nlinarith
            have hrz : (2 : ℝ) ≤ ((z * (z - 1) : ℤ) : ℝ) := by exact_mod_cast hiz
            simpa [hz] using hrz
          have hx_nn : 0 ≤ x j := by rw [hz]; exact_mod_cast (by omega : (0 : ℤ) ≤ z)
          have h1 : γ / 2 * (1 - -1 * hatB x j) ≤ γ := by
            dsimp [hatB]; split_ifs <;> linarith
          nlinarith [mul_nonneg hγ_pos.le hx_nn]
      · have hxm : xMin b j = 1 := by simp [xMin, hbj]
        rw [hxm]
        simp only [one_pow, mul_one, boolSign_true]
        have hdiff : μ / 2 * (x j) ^ 2 - (μ / 2 + γ) * x j - (μ / 2 - (μ / 2 + γ)) =
            μ / 2 * (x j * (x j - 1)) - γ * (x j - 1) := by ring
        rw [hdiff]
        rcases hz_cases with rfl | rfl | hle | hge
        · simp only [hz, Int.cast_zero, hatB, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
          linarith
        · simp [hz, hatB]
        · have hge2 : (2 : ℝ) ≤ x j * (x j - 1) := by
            have hiz : (2 : ℤ) ≤ z * (z - 1) := by nlinarith
            have hrz : (2 : ℝ) ≤ ((z * (z - 1) : ℤ) : ℝ) := by exact_mod_cast hiz
            simpa [hz] using hrz
          have hx_neg : x j - 1 ≤ 0 := by rw [hz]; exact_mod_cast (by omega : z - 1 ≤ 0)
          have h1 : γ / 2 * (1 - 1 * hatB x j) ≤ γ := by
            dsimp [hatB]; split_ifs <;> linarith
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hx_neg]
        · have hge2 : (2 : ℝ) ≤ x j * (x j - 1) := by
            have hiz : (2 : ℤ) ≤ z * (z - 1) := by nlinarith
            have hrz : (2 : ℝ) ≤ ((z * (z - 1) : ℤ) : ℝ) := by exact_mod_cast hiz
            simpa [hz] using hrz
          have hx_le : x j - 1 ≤ x j * (x j - 1) := by
            have hiz : z - 1 ≤ z * (z - 1) := by nlinarith
            have hrz : ((z - 1 : ℤ) : ℝ) ≤ ((z * (z - 1) : ℤ) : ℝ) := by exact_mod_cast hiz
            simpa [hz] using hrz
          have h1 : γ / 2 * (1 - 1 * hatB x j) ≤ γ := by
            dsimp [hatB]; split_ifs <;> linarith
          nlinarith [mul_le_mul_of_nonneg_left hx_le hγ_pos.le]
    calc (γ / 2) * ((d : ℝ) - ∑ j : Fin d, boolSign (b j) * hatB x j)
        = ∑ j : Fin d, (γ / 2) * (1 - boolSign (b j) * hatB x j) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin d, ((μ / 2 * (x j) ^ 2 - (μ / 2 + γ * boolSign (b j)) * x j) -
            (μ / 2 * (xMin b j) ^ 2 - (μ / 2 + γ * boolSign (b j)) * xMin b j)) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
  have hε_cond : ε ≤ (1 / 8 : ℝ) * (γ / 2) * (d : ℝ) := by
    have : ε = (1 / 96 : ℝ) * (γ / 2) * (d : ℝ) := by dsimp [γ, c₁]; field_simp; ring
    rw [this]; gcongr; norm_num
  obtain ⟨hm_dim, hm_conf⟩ := gaussian_product_sign_lower (by omega) hm_pos hσ hγ_pos
    (by positivity) hδ0 hδ1 hε_cond θ hθ_mem hθ_flip hθ_pair xMin hxMin_mem hatB hhatB_meas
    hhatB_bd hregret hm_opt
  have heff_nn : 0 ≤ effectiveKappa (L / μ) R :=
    zero_le_one.trans (one_le_effectiveKappa ((one_le_div hμ).mpr hμL) hR)
  have heff_le : effectiveKappa (L / μ) R ≤ 64 :=
    (effectiveKappa_le_left (L / μ) R).trans hκ.le
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hdim_scaled :
      2 * c_hi * (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2) ≤ (m : ℝ) := by
    have heq : (13 / 32 : ℝ) ^ 2 * (σ ^ 2 / γ ^ 2) =
        (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) := by
      dsimp [γ]; field_simp [hε.ne']
    rw [heq] at hm_dim
    have hlow : (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / 64 *
        (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2) ≤
        (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) := by
      calc (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / 64 *
            (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2)
          = (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) *
              (effectiveKappa (L / μ) R / 64) := by ring
        _ ≤ (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by norm_num)).mpr heff_le) (by positivity)
        _ = _ := mul_one _
    have hc_le : 2 * c_hi ≤ (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / 64 := by
      have hc1 : 2 * c_hi ≤ (13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / (64 * 9) := by
        dsimp [c_hi]; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_left _ _
      refine hc1.trans ?_
      gcongr; norm_num
    exact (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans (hlow.trans hm_dim)
  have hconf_scaled : 2 * c_hi *
      (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2) ≤ (m : ℝ) := by
    have heq : (1 / 8 : ℝ) * (σ ^ 2 / (γ ^ 2 * (d : ℝ))) * Real.log (1 / δ) =
        (1 / 8 : ℝ) * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2) := by
      dsimp [γ]; field_simp [hε.ne', hd_pos.ne']
    rw [heq] at hm_conf
    have hlow : (1 / 8 : ℝ) * c₁ ^ 2 / 64 *
        (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2) ≤
        (1 / 8 : ℝ) * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2) := by
      calc (1 / 8 : ℝ) * c₁ ^ 2 / 64 *
            (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2)
          = (1 / 8 : ℝ) * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2) *
              (effectiveKappa (L / μ) R / 64) := by ring
        _ ≤ (1 / 8 : ℝ) * c₁ ^ 2 * (σ ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by norm_num)).mpr heff_le) (by positivity)
        _ = _ := mul_one _
    have hc_le : 2 * c_hi ≤ (1 / 8 : ℝ) * c₁ ^ 2 / 64 := by
      have hc2 : 2 * c_hi ≤ (1 / 8 : ℝ) * c₁ ^ 2 / (64 * 3) := by
        dsimp [c_hi]; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _
      refine hc2.trans ?_
      gcongr; norm_num
    exact (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans (hlow.trans hm_conf)
  have havg : c_hi * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
      ((d : ℝ) + Real.log (1 / δ)) =
      (2 * c_hi * (σ ^ 2 * (d : ℝ) ^ 2 * effectiveKappa (L / μ) R / ε ^ 2) +
        2 * c_hi *
          (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R * Real.log (1 / δ) / ε ^ 2)) / 2 := by
    ring
  rw [havg]; linarith

/-! ### 4. Theorem 5.5 (Lower Bound and Combined Optimality Result) -/

/-- **Theorem 5.5 (Lower bound)**: There exist absolute
constants $c, c_0 > 0$ such that for every $d \ge 2$, $R \in [1, \infty]$, $0 < \mu \le L$, and
$\sigma > 0$, there exists a measurable $\mu$-strongly convex, $L$-smooth loss map $f$ on
$\mathbb{R}^d \times \mathbb{R}^d$ satisfying
$m_{X_R^{(\infty)}}^\star(\varepsilon, \delta; \mathfrak{D}_{\mu,L,\sigma}^{\mathrm{sc}}) \ge
c (\sigma^2 d \min\{\kappa, \lfloor R \rfloor^2\} / \varepsilon^2)(d + \log(1/\delta))$ for
all $0 < \varepsilon \le c_0 \mu d$ and $0 < \delta \le 1 / 4$. -/
theorem sc_opt_lower :
    ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ ∀ {d : ℕ}, 2 ≤ d → ∀ {R : ℝ≥0∞}, 1 ≤ R →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x, Measurable (f x)) ∧ (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) ∧
        ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * μ * d → 0 < δ → δ ≤ 1 / 4 →
          ENNReal.ofReal (c * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ))) ≤
            (optSampleComplexity (linftyIntBall d R) f ε δ
              (scDistributionClass (linftyIntBall d R) f σ) : ℝ≥0∞) := by
  let c₁ : ℝ := 1 / 192
  let c₀ : ℝ := c₁ / 72
  let c_hi : ℝ := min ((13 / 32 : ℝ) ^ 2 * c₁ ^ 2 / (64 * 9))
    ((1 / 8 : ℝ) * c₁ ^ 2 / (64 * 3)) / 2
  refine ⟨c_hi, c₀, by positivity, by positivity, ?_⟩
  intro d hd R hR μ L σ hμ hμL hσ
  by_cases hκ : 64 ≤ L / μ
  · obtain ⟨f, hf_meas, hf_sc, hm⟩ := sc_opt_lower_kappa_ge hd hR hμ hκ hσ
    refine ⟨f, hf_meas, hf_sc, fun hε hε_le hδ0 hδ1 ↦ ?_⟩
    rw [ofReal_le_optSampleComplexity_iff]
    exact fun m hm_opt ↦ hm hε hε_le hδ0 hδ1 m hm_opt
  · push Not at hκ
    obtain ⟨f, hf_meas, hf_sc, hm⟩ := sc_opt_lower_kappa_lt hd hR hμ hμL hκ hσ
    refine ⟨f, hf_meas, hf_sc, fun hε hε_le hδ0 hδ1 ↦ ?_⟩
    rw [ofReal_le_optSampleComplexity_iff]
    exact fun m hm_opt ↦ hm hε hε_le hδ0 hδ1 m hm_opt

/-- **Theorem 5.5**: Tight ERM upper bound and minimax
algorithmic lower bound for $\mu$-strongly convex, $L$-smooth stochastic optimization over
$X_R^{(\infty)}$ ($R \in [1, \infty]$, $d \ge 2$). -/
theorem thm_sc_erm_upper_lower :
    (∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ≥0∞}, 1 ≤ R → ∀ {μ L σ : ℝ},
      0 < μ → μ ≤ L → 0 < σ →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
      (∀ x, Measurable (f x)) → (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) →
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ μ * d → 0 < δ → δ < 1 →
      ermSampleComplexity (linftyIntBall d R) f ε δ
        (scDistributionClass (linftyIntBall d R) f σ) ≤
        Nat.ceil (C * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
          ((d : ℝ) + Real.log (1 / δ)))) ∧
    (∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ ∀ {d : ℕ}, 2 ≤ d → ∀ {R : ℝ≥0∞}, 1 ≤ R →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x, Measurable (f x)) ∧ (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) ∧
        ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * μ * d → 0 < δ → δ ≤ 1 / 4 →
          ENNReal.ofReal (c * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ))) ≤
            (optSampleComplexity (linftyIntBall d R) f ε δ
              (scDistributionClass (linftyIntBall d R) f σ) : ℝ≥0∞)) :=
  ⟨sc_erm_upper, sc_opt_lower⟩

end Papers.arxiv_2605_07239
