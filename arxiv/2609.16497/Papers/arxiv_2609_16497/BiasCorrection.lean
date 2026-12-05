module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.CalibratedNull

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Delta-Method Bias Correction and Scale Grid

Formalizes Sections 4–5 of Lubukayi and Ntolo (`arXiv:2609.16497v1`):
1. Exact Gaussian kernel moments and squared-kernel Campbell moments
   (`campbell_gaussian_kernel_moments`).
2. Second-order delta-method relative variance (`delta_method_ratio_rel_variance`) and log-bias
   identity (`delta_method_log_bias_eq`).
3. Weight-scaling invariance of `effectiveSampleSize` (`effectiveSampleSize_smul`), boundedness
   (`correctedContrast_mem_Ioo`), equal-`N_eff` calibration
   (`correctedContrast_eq_csrNull_of_eq_nEff`), and general CSR unbiasedness
   (`correctedContrast_unbiased_csrNull`) of `correctedContrast`.
4. Second-order Taylor remainder bound for `log(1 + δ)` (`log_one_add_second_order_remainder`).
5. Candidate grid and minimum kernel mass properties (`minKernelMass_ge`,
   `candidateGrid_strictMono`, `candidateGrid_scale_equivariant`, `candidateGrid_step_ratio`).
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. Second-Order Delta-Method Bias Correction (Section 4) -/

section BiasCorrection

private lemma gaussianKernel_sq_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ u ^ 2 = gaussianKernel (σ / Real.sqrt 2) u := by
  rw [gaussianKernel_def, gaussianKernel_def, sq, ← Real.exp_add]
  congr 1; rw [div_pow, Real.sq_sqrt zero_le_two]; have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring

/-- Exact Gaussian kernel moments and squared-kernel Campbell moments on `ℝ^d`
(Section 4, `main.tex:221-231`). -/
theorem campbell_gaussian_kernel_moments {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * ‖u‖ ^ 2 =
      (d : ℝ) * σ ^ 2 * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2)) ∧
    (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u ^ 2 =
      (2 * Real.pi * (σ ^ 2 / 2)) ^ ((d : ℝ) / 2)) ∧
    (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u ^ 2 * ‖u‖ ^ 2 =
      (d : ℝ) * (σ ^ 2 / 2) * (2 * Real.pi * (σ ^ 2 / 2)) ^ ((d : ℝ) / 2)) ∧
    (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u ^ 2 * ‖u‖ ^ 4 =
      (d : ℝ) * ((d : ℝ) + 2) * (σ ^ 4 / 4) * (2 * Real.pi * (σ ^ 2 / 2)) ^ ((d : ℝ) / 2)) := by
  have hσ2 : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hsq : (σ / Real.sqrt 2) ^ 2 = σ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  have hpow4 : (σ / Real.sqrt 2) ^ 4 = σ ^ 4 / 4 := by
    calc (σ / Real.sqrt 2) ^ 4 = ((σ / Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (σ ^ 2 / 2) ^ 2 := by rw [hsq]
      _ = σ ^ 4 / 4 := by ring
  refine ⟨integral_gaussianKernel_mul_norm_sq hσ, ?_, ?_, ?_⟩
  · simp_rw [gaussianKernel_sq_eq hσ]; rw [integral_gaussianKernel hσ2, hsq]
  · simp_rw [gaussianKernel_sq_eq hσ]; rw [integral_gaussianKernel_mul_norm_sq hσ2, hsq]
  · simp_rw [gaussianKernel_sq_eq hσ]; rw [integral_gaussianKernel_mul_norm_pow4 hd hσ2, hsq, hpow4]

/-- Second-order delta-method relative variance of `V = A / B` under CSR Campbell moments
(Equation (6), `main.tex:229-231`). -/
theorem delta_method_ratio_rel_variance {d : ℕ} (hd : 1 ≤ d) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) :
    let EA := ρ * ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * ‖u‖ ^ 2
    let EB := ρ * ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u
    let VarA := ρ * ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u ^ 2 * ‖u‖ ^ 4
    let VarB := ρ * ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u ^ 2
    let CovAB := ρ * ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u ^ 2 * ‖u‖ ^ 2
    let nEff := EB ^ 2 / VarB
    VarA / EA ^ 2 + VarB / EB ^ 2 - 2 * CovAB / (EA * EB) =
      ((d : ℝ) + 2) / (4 * (d : ℝ)) * (1 / nEff) := by
  dsimp only; obtain ⟨h1, h2, h3, h4⟩ := campbell_gaussian_kernel_moments hd hσ
  rw [integral_gaussianKernel hσ, h1, h2, h3, h4]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ_ne : ρ ≠ 0 := hρ.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
  have hZ1_ne : (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have hZ2_ne : (2 * Real.pi * (σ ^ 2 / 2)) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  field_simp; ring

/-- Second-order Taylor expansion bias `(1/2) * ((d + 2) / (4 * d)) * N_eff⁻¹ = b_σ`
(Equation (7), `main.tex:244`). -/
theorem delta_method_log_bias_eq (d : ℕ) (nEff : ℝ) :
    (1 / 2 : ℝ) * (((d : ℝ) + 2) / (4 * (d : ℝ)) * (1 / nEff)) = biasCorrection d nEff := by
  rw [biasCorrection_def]; ring

/-- Rescaling weights `w ↦ c * w` for `c ≠ 0` leaves `effectiveSampleSize` invariant. -/
theorem effectiveSampleSize_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    effectiveSampleSize s (fun j ↦ c * w j) = effectiveSampleSize s w := by
  rw [effectiveSampleSize_def, effectiveSampleSize_def, ← Finset.mul_sum]
  have hsq : ∑ j ∈ s, (c * w j) ^ 2 = c ^ 2 * ∑ j ∈ s, w j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, mul_pow]; field_simp

/-- The bias-corrected inter-scale contrast `M_corr` takes values strictly in `(-1, 1)`
(Equation (9), `main.tex:260`). -/
theorem correctedContrast_mem_Ioo (V_S V_L b_S b_L : ℝ) :
    correctedContrast V_S V_L b_S b_L ∈ Set.Ioo (-1) 1 := by
  rw [correctedContrast_def]; exact tanh_mem_Ioo _

/-- When `V_L / V_S = (σ_L / σ_S)^2` and `N_eff` matches at both scales, `M_corr` equals `M_0`
(Section 4, `main.tex:256-263`). -/
theorem correctedContrast_eq_csrNull_of_eq_nEff {d : ℕ} (hd : 1 ≤ d)
    {σ_S σ_L c nEff : ℝ} (hS : 0 < σ_S) (hL : 0 < σ_L) (hc : 0 < c) :
    correctedContrast ((d : ℝ) * σ_S ^ 2 * c) ((d : ℝ) * σ_L ^ 2 * c)
      (biasCorrection d nEff) (biasCorrection d nEff) = csrNullContrast σ_S σ_L := by
  rw [correctedContrast_def, correctedLogRatio_def, csrNullContrast_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : σ_S ≠ 0 := hS.ne'; have hc_ne : c ≠ 0 := hc.ne'
  rw [show ((d : ℝ) * σ_L ^ 2 * c) / ((d : ℝ) * σ_S ^ 2 * c) = (σ_L / σ_S) ^ 2 by field_simp,
    Real.log_pow]; congr 1; push_cast; ring

/-- Under the second-order delta-method log-variance bias `E[log V_σ] = log(d σ^2 c) - b_σ`
with distinct scale-dependent bias offsets `b_S, b_L`, the bias-corrected contrast cancels both
`b_S` and `b_L` to recover the exact CSR null `M_0` (Section 4, Equations (7)–(9),
`main.tex:244-263`). -/
theorem correctedContrast_unbiased_csrNull {d : ℕ} (hd : 1 ≤ d)
    {σ_S σ_L c : ℝ} (hS : 0 < σ_S) (hL : 0 < σ_L) (hc : 0 < c) (b_S b_L : ℝ) :
    Real.tanh ((1 / 2) *
      ((Real.log ((d : ℝ) * σ_L ^ 2 * c) - b_L) -
        (Real.log ((d : ℝ) * σ_S ^ 2 * c) - b_S)) +
      (1 / 2) * (b_L - b_S)) = csrNullContrast σ_S σ_L := by
  rw [csrNullContrast_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hS_pos : 0 < (d : ℝ) * σ_S ^ 2 * c := by positivity
  have hL_pos : 0 < (d : ℝ) * σ_L ^ 2 * c := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hS_ne : σ_S ≠ 0 := hS.ne'; have hc_ne : c ≠ 0 := hc.ne'
  have hlog : Real.log ((d : ℝ) * σ_L ^ 2 * c) - Real.log ((d : ℝ) * σ_S ^ 2 * c) =
      2 * Real.log (σ_L / σ_S) := by
    rw [← Real.log_div hL_pos.ne' hS_pos.ne',
      show ((d : ℝ) * σ_L ^ 2 * c) / ((d : ℝ) * σ_S ^ 2 * c) = (σ_L / σ_S) ^ 2 by field_simp,
      Real.log_pow]; push_cast; ring
  congr 1
  calc (1 / 2 : ℝ) *
        ((Real.log ((d : ℝ) * σ_L ^ 2 * c) - b_L) -
          (Real.log ((d : ℝ) * σ_S ^ 2 * c) - b_S)) +
        (1 / 2) * (b_L - b_S)
      = (1 / 2 : ℝ) *
          (Real.log ((d : ℝ) * σ_L ^ 2 * c) - Real.log ((d : ℝ) * σ_S ^ 2 * c)) := by ring
    _ = (1 / 2 : ℝ) * (2 * Real.log (σ_L / σ_S)) := by rw [hlog]
    _ = Real.log (σ_L / σ_S) := by ring

/-- Second-order Taylor remainder bound for `log(1 + δ)` on `|δ| < 1`:
`|log(1 + δ) - (δ - δ^2 / 2)| ≤ |δ|^3 / (3 * (1 - |δ|)^3)` (Section 4, `main.tex:241-245`). -/
theorem log_one_add_second_order_remainder {δ : ℝ} (hδ : |δ| < 1) :
    |Real.log (1 + δ) - (δ - δ ^ 2 / 2)| ≤ |δ| ^ 3 / (3 * (1 - |δ|) ^ 3) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have habs_le : ∀ t ∈ Set.uIcc (0 : ℝ) δ, |t| ≤ |δ| := fun t ht ↦ by
    rcases le_total 0 δ with h0 | h0
    · rw [Set.uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
    · rw [Set.uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht; have htabs := habs_le t ht
    have h1t_pos : 0 < 1 + t := by linarith [neg_abs_le t]
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; norm_num
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t_pos.ne'
    have hsub : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2 / 2))
        (1 / (1 + t) - (1 - t)) t :=
      hlog.sub ((hasDerivAt_id t).sub hp)
    have hval : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
      have hne : 1 + t ≠ 0 := h1t_pos.ne'; field_simp; ring
    exact hval ▸ hsub
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / (1 + t)) (Set.uIcc 0 δ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
      have := habs_le t ht; linarith [neg_abs_le t]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have h1d_pos : 0 < 1 - |δ| := by linarith
  have hcube_le : (1 - |δ|) ^ 3 ≤ 1 - |δ| := by
    nlinarith [sq_nonneg (1 - |δ|), sq_nonneg (1 - (1 - |δ|)), abs_nonneg δ]
  have hpow2 : ∀ b : ℝ, ∫ t in (0 : ℝ)..b, t ^ 2 / (1 - |δ|) ^ 3 = b ^ 3 / (3 * (1 - |δ|) ^ 3) := by
    intro b; rw [intervalIntegral.integral_div, integral_pow 2, div_div]; norm_num
  have hmono : ∀ (s b : ℝ), 0 ≤ b → b ≤ |δ| → (s = 1 ∨ s = -1) →
      |∫ t in (0 : ℝ)..b, t ^ 2 / (1 + s * t)| ≤ b ^ 3 / (3 * (1 - |δ|) ^ 3) := by
    intro s b hb0 hb_le hs
    have hpos_den : ∀ t ∈ Set.Icc (0 : ℝ) b, (1 - |δ|) ^ 3 ≤ 1 + s * t := fun t ht ↦ by
      rcases hs with rfl | rfl <;> linarith [ht.1, ht.2, hcube_le]
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..b, t ^ 2 / (1 + s * t) :=
      intervalIntegral.integral_nonneg hb0 fun t ht ↦
        div_nonneg (sq_nonneg t) (by linarith [hpos_den t ht, pow_pos h1d_pos 3])
    rw [abs_of_nonneg hnonneg, ← hpow2 b]
    refine intervalIntegral.integral_mono_on hb0
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hb0]
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
          by linarith [hpos_den t ht, pow_pos h1d_pos 3]))
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 / (1 - |δ|) ^ 3).intervalIntegrable _ _)
      fun t ht ↦ div_le_div_of_nonneg_left (sq_nonneg t) (pow_pos h1d_pos 3) (hpos_den t ht)
  change |g δ| ≤ |δ| ^ 3 / (3 * (1 - |δ|) ^ 3)
  rw [← hftc]
  rcases le_total 0 δ with h0 | h0
  · simpa [abs_of_nonneg h0] using hmono 1 δ h0 (by rw [abs_of_nonneg h0]) (Or.inl rfl)
  · have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ t ^ 2 / (1 + t)) (a := (0 : ℝ))
      (b := -δ)
    simp only [neg_zero, neg_neg, neg_sq] at hcomp
    rw [intervalIntegral.integral_symm δ 0, ← hcomp, abs_neg,
      show (fun t : ℝ ↦ t ^ 2 / (1 + -t)) = fun t : ℝ ↦ t ^ 2 / (1 + (-1 : ℝ) * t) by ext t; ring]
    simpa [abs_of_nonpos h0] using hmono (-1) (-δ) (by linarith) (by rw [abs_of_nonpos h0])
      (Or.inr rfl)

end BiasCorrection

/-! ### 2. Scale-Equivariant Candidate Grid (Section 5) -/

section CandidateGrid

/-- The reliability floor `m_min = max 15 (d + 2)` satisfies `15 ≤ m_min` and `d + 2 ≤ m_min`
(Section 5.2, `main.tex:295`). -/
theorem minKernelMass_ge (d : ℕ) : 15 ≤ minKernelMass d ∧ d + 2 ≤ minKernelMass d := by
  rw [minKernelMass_def]; exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- For `0 < r_ref`, the 16-point candidate grid `j ↦ S_j` is strictly increasing
(Section 5.1, `main.tex:285`). -/
theorem candidateGrid_strictMono {r_ref : ℝ} (hr : 0 < r_ref) :
    StrictMono (candidateGrid r_ref) := by
  intro i j hij; rw [candidateGrid_def, candidateGrid_def]
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_) hr
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

/-- Rescaling the reference distance `r_ref ↦ a * r_ref` rescales every candidate scale by `a`
(Section 5, `main.tex:272`). -/
theorem candidateGrid_scale_equivariant (a r_ref : ℝ) (j : Fin 16) :
    candidateGrid (a * r_ref) j = a * candidateGrid r_ref j := by
  rw [candidateGrid_def, candidateGrid_def]; ring

/-- Consecutive grid points have constant geometric step ratio `S_{j+1} / S_j = 2^(2/5)`
(Section 5.1, `main.tex:285`). -/
theorem candidateGrid_step_ratio {r_ref : ℝ} (hr : 0 < r_ref) (j : Fin 15) :
    candidateGrid r_ref j.succ / candidateGrid r_ref j.castSucc = (2 : ℝ) ^ (2 / 5 : ℝ) := by
  rw [candidateGrid_def, candidateGrid_def]
  have hr_ne : r_ref ≠ 0 := hr.ne'
  have h2_ne : (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * ((j.castSucc : Fin 16) : ℝ)) ≠ 0 := by positivity
  calc (r_ref * (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * ((j.succ : Fin 16) : ℝ))) /
          (r_ref * (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * ((j.castSucc : Fin 16) : ℝ)))
      = (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * ((j.succ : Fin 16) : ℝ)) /
          (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * ((j.castSucc : Fin 16) : ℝ)) := by field_simp
    _ = (2 : ℝ) ^ ((-(3 : ℝ) + (2 / 5 : ℝ) * ((j.succ : Fin 16) : ℝ)) -
          (-(3 : ℝ) + (2 / 5 : ℝ) * ((j.castSucc : Fin 16) : ℝ))) :=
        (Real.rpow_sub two_pos _ _).symm
    _ = (2 : ℝ) ^ (2 / 5 : ℝ) := by
        congr 1; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

end CandidateGrid

end Papers.arxiv_2609_16497
