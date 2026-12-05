module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Papers.arxiv_2606_01011.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Nuisance Tangent Space, Orthogonal Complement, and Efficient Score under GANM

This module formalizes Sections 3.2–3.4 and Section S.1 of Tang, Ma, and Li (`arXiv:2606.01011`):

- Score elements `scoreRhoLp`, `scoreSigmaXLp`, `scoreSigmaYLp`, `scoreMxLp`, `scoreMyLp`, and
  `scoreFZLp` in `zeroMeanL2 P`.
- Proposition 1 (`prop:space`): nuisance tangent subspaces `nuisanceTangentSigmaX` ($\Lambda_1$),
  `nuisanceTangentSigmaY` ($\Lambda_2$), `nuisanceTangentMx` ($\Lambda_3$), `nuisanceTangentMy`
  ($\Lambda_4$), `nuisanceTangentFZ` ($\Lambda_5$), and `nuisanceTangentSpace` ($\Lambda$).
- Gram–Schmidt orthogonalization ($\tilde\Lambda_2$, `nuisanceTangentSigmaYOrth`; $\tilde\Lambda_4$,
  `nuisanceTangentMyOrth`) and Proposition 2 (`prop:ortho-comp`,
  `mem_orthogonal_nuisanceTangentSpace_iff`).
- Proposition 3 (`prop:eif`): efficient score `efficientScoreFormula` / `efficientScoreLp`,
  projection identity `efficientScoreLp_eq_starProjection`, semiparametric efficiency bound
  `semiparametricEfficiencyBound` $(1 - \rho^2)^2$, and efficient influence function
  `efficientInfluenceFormula` / `efficientInfluenceLp`.
- Section 3.4 (`sec:eff-ee`): explicit solution `efficientEstimatingEq_iff_rho_eq` and plug-in
  coincidence `plugInEfficientEstimator_eq_residualPearsonCorr`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2606_01011

section PolynomialHelpers

private lemma integrable_bivMonomial {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (a b : ℕ)
    (hab : a + b ≤ 4) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b) (bivariateStdGaussian ρ) := by
  have hx : MemLp (fun p : ℝ × ℝ ↦ p.1) 4 (bivariateStdGaussian ρ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by rw [map_fst_bivariateStdGaussian]; exact memLp_id_gaussianReal 4)
  have hy : MemLp (fun p : ℝ × ℝ ↦ p.2) 4 (bivariateStdGaussian ρ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rw [map_snd_bivariateStdGaussian hρ]; exact memLp_id_gaussianReal 4)
  have h41 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 4) (bivariateStdGaussian ρ) :=
    (hx.integrable_norm_rpow (by norm_num) (by norm_num)).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs])
  have h42 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 4) (bivariateStdGaussian ρ) :=
    (hy.integrable_norm_rpow (by norm_num) (by norm_num)).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs])
  refine (((integrable_const (1 : ℝ)).add h41).add h42).mono' (by fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  set m := max |p.1| |p.2|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg p.1) (le_max_left _ _)
  have hmul : |p.1| ^ a * |p.2| ^ b ≤ m ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) a)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) b) (by positivity) (by positivity)
  have hm1 : m ^ (a + b) ≤ 1 + m ^ 4 := by
    rcases le_total m 1 with h | h
    · exact (pow_le_one₀ hm0 h).trans (by linarith [pow_nonneg hm0 4])
    · exact (pow_le_pow_right₀ h hab).trans (by linarith)
  have hm4 : m ^ 4 ≤ p.1 ^ 4 + p.2 ^ 4 := by
    have hpow (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rcases le_total |p.1| |p.2| with h | h
    · rw [show m = |p.2| from max_eq_right h, hpow]; linarith [show 0 ≤ p.1 ^ 4 by positivity]
    · rw [show m = |p.1| from max_eq_left h, hpow]; linarith [show 0 ≤ p.2 ^ 4 by positivity]
  change |p.1| ^ a * |p.2| ^ b ≤ (1 : ℝ) + p.1 ^ 4 + p.2 ^ 4; linarith

private lemma int_biv_cmul {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (a b : ℕ) (hab : a + b ≤ 4)
    (c : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ∀ p, φ p = p.1 ^ a * p.2 ^ b) :
    Integrable (fun p ↦ c * φ p) (bivariateStdGaussian ρ) := by
  rw [show (fun p ↦ c * φ p) = fun p ↦ c * (p.1 ^ a * p.2 ^ b) from
    funext fun p ↦ by rw [hφ p]]
  exact (integrable_bivMonomial hρ a b hab).const_mul c

private lemma fun_add_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

private lemma bivOdd3_spec {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (c10 c01 c30 c21 c12 c03 : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ c10 * p.1 + c01 * p.2 + c30 * p.1 ^ 3 +
      c21 * (p.1 ^ 2 * p.2) + c12 * (p.1 * p.2 ^ 2) + c03 * p.2 ^ 3)
      (bivariateStdGaussian ρ) ∧
    ∫ p : ℝ × ℝ, (c10 * p.1 + c01 * p.2 + c30 * p.1 ^ 3 + c21 * (p.1 ^ 2 * p.2) +
      c12 * (p.1 * p.2 ^ 2) + c03 * p.2 ^ 3) ∂(bivariateStdGaussian ρ) = 0 := by
  have h10 := int_biv_cmul hρ 1 0 (by omega) c10 (φ := fun p ↦ p.1) (fun _ ↦ by ring)
  have h01 := int_biv_cmul hρ 0 1 (by omega) c01 (φ := fun p ↦ p.2) (fun _ ↦ by ring)
  have h30 := int_biv_cmul hρ 3 0 (by omega) c30 (φ := fun p ↦ p.1 ^ 3) (fun _ ↦ by ring)
  have h21 := int_biv_cmul hρ 2 1 (by omega) c21 (φ := fun p ↦ p.1 ^ 2 * p.2) (fun _ ↦ by ring)
  have h12 := int_biv_cmul hρ 1 2 (by omega) c12 (φ := fun p ↦ p.1 * p.2 ^ 2) (fun _ ↦ by ring)
  have h03 := int_biv_cmul hρ 0 3 (by omega) c03 (φ := fun p ↦ p.2 ^ 3) (fun _ ↦ by ring)
  have ha1 := fun_add_int h10 h01; have ha2 := fun_add_int ha1 h30
  have ha3 := fun_add_int ha2 h21; have ha4 := fun_add_int ha3 h12
  refine ⟨fun_add_int ha4 h03, ?_⟩
  rw [integral_add ha4 h03, integral_add ha3 h12, integral_add ha2 h21,
    integral_add ha1 h30, integral_add h10 h01]
  simp only [integral_const_mul, integral_fst_bivariateStdGaussian,
    integral_snd_bivariateStdGaussian hρ, integral_fst_cube_bivariateStdGaussian,
    integral_snd_cube_bivariateStdGaussian hρ, integral_fst_sq_mul_snd_bivariateStdGaussian,
    integral_fst_mul_snd_sq_bivariateStdGaussian]
  ring

private lemma bivEven4_spec {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (c00 c20 c11 c02 c40 c31 c22 c13 c04 : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2 +
      c40 * p.1 ^ 4 + c31 * (p.1 ^ 3 * p.2) + c22 * (p.1 ^ 2 * p.2 ^ 2) +
      c13 * (p.1 * p.2 ^ 3) + c04 * p.2 ^ 4) (bivariateStdGaussian ρ) ∧
    ∫ p : ℝ × ℝ, (c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2 +
      c40 * p.1 ^ 4 + c31 * (p.1 ^ 3 * p.2) + c22 * (p.1 ^ 2 * p.2 ^ 2) +
      c13 * (p.1 * p.2 ^ 3) + c04 * p.2 ^ 4) ∂(bivariateStdGaussian ρ) =
    c00 + c20 + c11 * ρ + c02 + 3 * c40 + 3 * c31 * ρ +
      c22 * (1 + 2 * ρ ^ 2) + 3 * c13 * ρ + 3 * c04 := by
  have h00 : Integrable (fun _ : ℝ × ℝ ↦ c00) (bivariateStdGaussian ρ) := integrable_const c00
  have h20 := int_biv_cmul hρ 2 0 (by omega) c20 (φ := fun p ↦ p.1 ^ 2) (fun _ ↦ by ring)
  have h11 := int_biv_cmul hρ 1 1 (by omega) c11 (φ := fun p ↦ p.1 * p.2) (fun _ ↦ by ring)
  have h02 := int_biv_cmul hρ 0 2 (by omega) c02 (φ := fun p ↦ p.2 ^ 2) (fun _ ↦ by ring)
  have h40 := int_biv_cmul hρ 4 0 (by omega) c40 (φ := fun p ↦ p.1 ^ 4) (fun _ ↦ by ring)
  have h31 := int_biv_cmul hρ 3 1 (by omega) c31 (φ := fun p ↦ p.1 ^ 3 * p.2) (fun _ ↦ by ring)
  have h22 :=
    int_biv_cmul hρ 2 2 (by omega) c22 (φ := fun p ↦ p.1 ^ 2 * p.2 ^ 2) (fun _ ↦ by ring)
  have h13 := int_biv_cmul hρ 1 3 (by omega) c13 (φ := fun p ↦ p.1 * p.2 ^ 3) (fun _ ↦ by ring)
  have h04 := int_biv_cmul hρ 0 4 (by omega) c04 (φ := fun p ↦ p.2 ^ 4) (fun _ ↦ by ring)
  have ha1 := fun_add_int h00 h20; have ha2 := fun_add_int ha1 h11
  have ha3 := fun_add_int ha2 h02; have ha4 := fun_add_int ha3 h40
  have ha5 := fun_add_int ha4 h31; have ha6 := fun_add_int ha5 h22
  have ha7 := fun_add_int ha6 h13
  refine ⟨fun_add_int ha7 h04, ?_⟩
  rw [integral_add ha7 h04, integral_add ha6 h13, integral_add ha5 h22, integral_add ha4 h31,
    integral_add ha3 h40, integral_add ha2 h02, integral_add ha1 h11, integral_add h00 h20]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_fst_sq_bivariateStdGaussian, integral_snd_sq_bivariateStdGaussian hρ,
    integral_fst_mul_snd_bivariateStdGaussian, integral_fst_pow_four_bivariateStdGaussian,
    integral_snd_pow_four_bivariateStdGaussian hρ, integral_fst_cube_mul_snd_bivariateStdGaussian,
    integral_fst_sq_mul_snd_sq_bivariateStdGaussian hρ,
    integral_fst_mul_snd_cube_bivariateStdGaussian hρ]
  ring

private lemma integrable_bivQuad {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (c00 c20 c11 c02 : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2)
      (bivariateStdGaussian ρ) := by
  simpa only [zero_mul, add_zero] using (bivEven4_spec hρ c00 c20 c11 c02 0 0 0 0 0).1

private lemma integral_bivQuad {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (c00 c20 c11 c02 : ℝ) :
    ∫ p : ℝ × ℝ, (c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2)
      ∂(bivariateStdGaussian ρ) = c00 + c20 + c11 * ρ + c02 := by
  simpa only [zero_mul, add_zero, mul_zero] using (bivEven4_spec hρ c00 c20 c11 c02 0 0 0 0 0).2

end PolynomialHelpers

section ScoreElements

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)

private lemma memLp_stdErr_quad (c00 c20 c11 c02 : ℝ) :
    MemLp (fun ω ↦ c00 + c20 * M.stdEpsX ω ^ 2 +
      c11 * (M.stdEpsX ω * M.stdEpsY ω) + c02 * M.stdEpsY ω ^ 2) 2 P := by
  have hx : MemLp M.stdEpsX 4 P :=
    (memLp_map_measure_iff (p := 4) (μ := P) aestronglyMeasurable_id
      M.measurable_stdEpsX.aemeasurable).mp
      (by rw [M.hasLaw_stdEpsX.map_eq]; exact memLp_id_gaussianReal 4)
  have hy : MemLp M.stdEpsY 4 P :=
    (memLp_map_measure_iff (p := 4) (μ := P) aestronglyMeasurable_id
      M.measurable_stdEpsY.aemeasurable).mp
      (by rw [M.hasLaw_stdEpsY.map_eq]; exact memLp_id_gaussianReal 4)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inr (by norm_num))
      (Or.inr (by norm_num)), ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num), one_mul]⟩
  have h20 : MemLp (fun ω ↦ M.stdEpsX ω ^ 2) 2 P := by simpa only [sq] using hx.fun_mul hx
  have h02 : MemLp (fun ω ↦ M.stdEpsY ω ^ 2) 2 P := by simpa only [sq] using hy.fun_mul hy
  exact (((memLp_const c00).add (h20.const_mul c20)).add
    ((hx.fun_mul hy).const_mul c11)).add (h02.const_mul c02)

private lemma memLp_stdErr_lin_mul_comp_Z (a b : ℝ) {h : 𝒵 → ℝ} (hhm : Measurable h)
    (hhL2 : MemLp (fun ω ↦ h (M.Z ω)) 2 P) :
    MemLp (fun ω ↦ (a * M.stdEpsX ω + b * M.stdEpsY ω) * h (M.Z ω)) 2 P := by
  have hlinL2 : MemLp (fun ω ↦ a * M.stdEpsX ω + b * M.stdEpsY ω) 2 P :=
    (M.memLp_stdEpsX.const_mul a).add (M.memLp_stdEpsY.const_mul b)
  have hmeas : Measurable (fun ω ↦ (a * M.stdEpsX ω + b * M.stdEpsY ω) * h (M.Z ω)) :=
    ((measurable_const.mul M.measurable_stdEpsX).add
      (measurable_const.mul M.measurable_stdEpsY)).mul (hhm.comp M.measurable_Z)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hsq : Measurable (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2) ^ 2) := by fun_prop
  have hind : IndepFun (fun ω ↦ (a * M.stdEpsX ω + b * M.stdEpsY ω) ^ 2)
      (fun ω ↦ h (M.Z ω) ^ 2) P :=
    M.indepFun_stdErr_Z.comp hsq (hhm.pow_const 2)
  have heq : (fun ω ↦ ((a * M.stdEpsX ω + b * M.stdEpsY ω) * h (M.Z ω)) ^ 2) =
      fun ω ↦ (a * M.stdEpsX ω + b * M.stdEpsY ω) ^ 2 * h (M.Z ω) ^ 2 := by ext ω; ring
  rw [heq]; exact IndepFun.integrable_mul hind hlinL2.integrable_sq hhL2.integrable_sq

private lemma integral_stdErr_quad (c00 c20 c11 c02 : ℝ) :
    ∫ ω, (c00 + c20 * M.stdEpsX ω ^ 2 + c11 * (M.stdEpsX ω * M.stdEpsY ω) +
      c02 * M.stdEpsY ω ^ 2) ∂P = c00 + c20 + c11 * M.ρ + c02 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hlaw : HasLaw (fun ω' ↦ (M.stdEpsX ω', M.stdEpsY ω')) (bivariateStdGaussian M.ρ) P :=
    M.hasLaw_stdErr
  change ∫ ω, (g ∘ fun ω' ↦ (M.stdEpsX ω', M.stdEpsY ω')) ω ∂P = _
  rw [hlaw.integral_comp hg.aestronglyMeasurable]
  exact integral_bivQuad M.ρ_mem_Icc c00 c20 c11 c02

private lemma integral_stdErr_even4 (c00 c20 c11 c02 c40 c31 c22 c13 c04 : ℝ) :
    ∫ ω, (c00 + c20 * M.stdEpsX ω ^ 2 + c11 * (M.stdEpsX ω * M.stdEpsY ω) +
      c02 * M.stdEpsY ω ^ 2 + c40 * M.stdEpsX ω ^ 4 +
      c31 * (M.stdEpsX ω ^ 3 * M.stdEpsY ω) + c22 * (M.stdEpsX ω ^ 2 * M.stdEpsY ω ^ 2) +
      c13 * (M.stdEpsX ω * M.stdEpsY ω ^ 3) + c04 * M.stdEpsY ω ^ 4) ∂P =
    c00 + c20 + c11 * M.ρ + c02 + 3 * c40 + 3 * c31 * M.ρ +
      c22 * (1 + 2 * M.ρ ^ 2) + 3 * c13 * M.ρ + 3 * c04 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2 +
    c40 * p.1 ^ 4 + c31 * (p.1 ^ 3 * p.2) + c22 * (p.1 ^ 2 * p.2 ^ 2) +
    c13 * (p.1 * p.2 ^ 3) + c04 * p.2 ^ 4
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hlaw : HasLaw (fun ω' ↦ (M.stdEpsX ω', M.stdEpsY ω')) (bivariateStdGaussian M.ρ) P :=
    M.hasLaw_stdErr
  change ∫ ω, (g ∘ fun ω' ↦ (M.stdEpsX ω', M.stdEpsY ω')) ω ∂P = _
  rw [hlaw.integral_comp hg.aestronglyMeasurable]
  exact (bivEven4_spec M.ρ_mem_Icc c00 c20 c11 c02 c40 c31 c22 c13 c04).2

private lemma integral_stdErr_odd3_mul_comp_Z {h : 𝒵 → ℝ} (hhm : Measurable h)
    (c10 c01 c30 c21 c12 c03 : ℝ) {f : Ω → ℝ}
    (hcongr : f =ᵐ[P] fun ω ↦ (c10 * M.stdEpsX ω + c01 * M.stdEpsY ω +
      c30 * M.stdEpsX ω ^ 3 + c21 * (M.stdEpsX ω ^ 2 * M.stdEpsY ω) +
      c12 * (M.stdEpsX ω * M.stdEpsY ω ^ 2) + c03 * M.stdEpsY ω ^ 3) * h (M.Z ω)) :
    ∫ ω, f ω ∂P = 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ c10 * p.1 + c01 * p.2 + c30 * p.1 ^ 3 +
    c21 * (p.1 ^ 2 * p.2) + c12 * (p.1 * p.2 ^ 2) + c03 * p.2 ^ 3
  rw [integral_congr_ae hcongr]
  change ∫ ω, g (M.stdEpsX ω, M.stdEpsY ω) * h (M.Z ω) ∂P = 0
  rw [M.integral_comp_stdErr_mul_comp_Z (by dsimp only [g]; fun_prop) hhm]
  dsimp only [g]; rw [(bivOdd3_spec M.ρ_mem_Icc c10 c01 c30 c21 c12 c03).2, zero_mul]

private lemma scoreRho_eq_stdErr (ω : Ω) :
    scoreRho M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      M.ρ / (1 - M.ρ ^ 2) + (-M.ρ / (1 - M.ρ ^ 2) ^ 2) * M.stdEpsX ω ^ 2 +
        (2 * M.ρ ^ 2 / (1 - M.ρ ^ 2) ^ 2 + (1 - M.ρ ^ 2)⁻¹) * (M.stdEpsX ω * M.stdEpsY ω) +
        (-M.ρ / (1 - M.ρ ^ 2) ^ 2) * M.stdEpsY ω ^ 2 := by
  have hdef : scoreRho M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      M.ρ / (1 - M.ρ ^ 2) - M.ρ / (1 - M.ρ ^ 2) ^ 2 *
        (((M.X ω - M.mx (M.Z ω)) / M.σx) ^ 2 -
          2 * M.ρ * ((M.X ω - M.mx (M.Z ω)) / M.σx) * ((M.Y ω - M.my (M.Z ω)) / M.σy) +
          ((M.Y ω - M.my (M.Z ω)) / M.σy) ^ 2) +
        (1 - M.ρ ^ 2)⁻¹ * (((M.X ω - M.mx (M.Z ω)) / M.σx) *
          ((M.Y ω - M.my (M.Z ω)) / M.σy)) := rfl
  rw [hdef, ← M.epsX_apply ω, ← M.epsY_apply ω, ← M.stdEpsX_apply ω, ← M.stdEpsY_apply ω]; ring

private lemma scoreSigmaX_eq_stdErr (ω : Ω) :
    scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      (-M.σx⁻¹) + (M.σx⁻¹ * (1 - M.ρ ^ 2)⁻¹) * M.stdEpsX ω ^ 2 +
        (-M.σx⁻¹ * (M.ρ / (1 - M.ρ ^ 2))) * (M.stdEpsX ω * M.stdEpsY ω) +
        (0 : ℝ) * M.stdEpsY ω ^ 2 := by
  have hdef : scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      -M.σx⁻¹ + (1 - M.ρ ^ 2)⁻¹ * ((M.X ω - M.mx (M.Z ω)) ^ 2 / M.σx ^ 3) -
        M.ρ / (1 - M.ρ ^ 2) * ((M.X ω - M.mx (M.Z ω)) * (M.Y ω - M.my (M.Z ω)) /
          (M.σx ^ 2 * M.σy)) := rfl
  rw [hdef, ← M.epsX_apply ω, ← M.epsY_apply ω, ← M.σx_mul_stdEpsX ω, ← M.σy_mul_stdEpsY ω]
  field_simp [M.σx_ne_zero, M.σy_ne_zero]; ring

private lemma scoreSigmaY_eq_stdErr (ω : Ω) :
    scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      (-M.σy⁻¹) + (0 : ℝ) * M.stdEpsX ω ^ 2 +
        (-M.σy⁻¹ * (M.ρ / (1 - M.ρ ^ 2))) * (M.stdEpsX ω * M.stdEpsY ω) +
        (M.σy⁻¹ * (1 - M.ρ ^ 2)⁻¹) * M.stdEpsY ω ^ 2 := by
  have hdef : scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      -M.σy⁻¹ + (1 - M.ρ ^ 2)⁻¹ * ((M.Y ω - M.my (M.Z ω)) ^ 2 / M.σy ^ 3) -
        M.ρ / (1 - M.ρ ^ 2) * ((M.X ω - M.mx (M.Z ω)) * (M.Y ω - M.my (M.Z ω)) /
          (M.σx * M.σy ^ 2)) := rfl
  rw [hdef, ← M.epsX_apply ω, ← M.epsY_apply ω, ← M.σx_mul_stdEpsX ω, ← M.σy_mul_stdEpsY ω]
  field_simp [M.σx_ne_zero, M.σy_ne_zero]; ring

private lemma scoreMxDir_eq_stdErr (B1 : 𝒵 → ℝ) (ω : Ω) :
    scoreMxDir M.ρ M.σx M.σy M.mx M.my B1 (M.X ω) (M.Y ω) (M.Z ω) =
      (((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹) * M.stdEpsX ω +
        (-((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹ * M.ρ)) * M.stdEpsY ω) * B1 (M.Z ω) := by
  have hdef : scoreMxDir M.ρ M.σx M.σy M.mx M.my B1 (M.X ω) (M.Y ω) (M.Z ω) =
      (1 - M.ρ ^ 2)⁻¹ * ((M.X ω - M.mx (M.Z ω)) / M.σx ^ 2 -
        M.ρ * ((M.Y ω - M.my (M.Z ω)) / (M.σx * M.σy))) * B1 (M.Z ω) := rfl
  rw [hdef, ← M.epsX_apply ω, ← M.epsY_apply ω, ← M.σx_mul_stdEpsX ω, ← M.σy_mul_stdEpsY ω]
  field_simp [M.σx_ne_zero, M.σy_ne_zero]; ring

private lemma scoreMyDir_eq_stdErr (B2 : 𝒵 → ℝ) (ω : Ω) :
    scoreMyDir M.ρ M.σx M.σy M.mx M.my B2 (M.X ω) (M.Y ω) (M.Z ω) =
      ((-((1 - M.ρ ^ 2)⁻¹ * M.σy⁻¹ * M.ρ)) * M.stdEpsX ω +
        ((1 - M.ρ ^ 2)⁻¹ * M.σy⁻¹) * M.stdEpsY ω) * B2 (M.Z ω) := by
  have hdef : scoreMyDir M.ρ M.σx M.σy M.mx M.my B2 (M.X ω) (M.Y ω) (M.Z ω) =
      (1 - M.ρ ^ 2)⁻¹ * ((M.Y ω - M.my (M.Z ω)) / M.σy ^ 2 -
        M.ρ * ((M.X ω - M.mx (M.Z ω)) / (M.σx * M.σy))) * B2 (M.Z ω) := rfl
  rw [hdef, ← M.epsX_apply ω, ← M.epsY_apply ω, ← M.σx_mul_stdEpsX ω, ← M.σy_mul_stdEpsY ω]
  field_simp [M.σx_ne_zero, M.σy_ne_zero]; ring

private lemma toLp_mem_zeroMeanL2 {f : Ω → ℝ} (hfL2 : MemLp f 2 P) (hf0 : ∫ ω, f ω ∂P = 0) :
    hfL2.toLp f ∈ zeroMeanL2 P :=
  mem_zeroMeanL2_iff.mpr ((integral_congr_ae hfL2.coeFn_toLp).trans hf0)

/-- Square-integrability of `scoreRho` under `GANMModel`. -/
theorem memLp_scoreRho :
    MemLp (fun ω ↦ scoreRho M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) 2 P := by
  simp_rw [scoreRho_eq_stdErr M]; exact memLp_stdErr_quad M _ _ _ _

/-- The $\rho$-score element `scoreRhoLp M` in $L^2(P)$. -/
noncomputable def scoreRhoLp : Lp ℝ 2 P := (memLp_scoreRho M).toLp _

/-- Almost-everywhere pointwise representation of `scoreRhoLp M`. -/
lemma scoreRhoLp_ae_eq : (scoreRhoLp M : Ω → ℝ) =ᵐ[P]
    fun ω ↦ scoreRho M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_scoreRho M).coeFn_toLp

/-- Zero expectation of `scoreRho` under `GANMModel`. -/
theorem integral_scoreRho :
    ∫ ω, scoreRho M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  simp_rw [scoreRho_eq_stdErr M]; rw [integral_stdErr_quad]
  field_simp [M.one_sub_ρ_sq_ne_zero]; ring

/-- `scoreRhoLp M` lies in `zeroMeanL2 P`. -/
theorem scoreRhoLp_mem_zeroMeanL2 : scoreRhoLp M ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_scoreRho M) (integral_scoreRho M)

/-- Square-integrability of `scoreSigmaX` under `GANMModel`. -/
theorem memLp_scoreSigmaX :
    MemLp (fun ω ↦ scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) 2 P := by
  simp_rw [scoreSigmaX_eq_stdErr M]; exact memLp_stdErr_quad M _ _ _ _

/-- The $\sigma_x$-score element `scoreSigmaXLp M` in $L^2(P)$. -/
noncomputable def scoreSigmaXLp : Lp ℝ 2 P := (memLp_scoreSigmaX M).toLp _

/-- Almost-everywhere pointwise representation of `scoreSigmaXLp M`. -/
lemma scoreSigmaXLp_ae_eq : (scoreSigmaXLp M : Ω → ℝ) =ᵐ[P]
    fun ω ↦ scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_scoreSigmaX M).coeFn_toLp

/-- Zero expectation of `scoreSigmaX` under `GANMModel`. -/
theorem integral_scoreSigmaX :
    ∫ ω, scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  simp_rw [scoreSigmaX_eq_stdErr M]; rw [integral_stdErr_quad]
  field_simp [M.one_sub_ρ_sq_ne_zero, M.σx_ne_zero]; ring

/-- `scoreSigmaXLp M` lies in `zeroMeanL2 P`. -/
theorem scoreSigmaXLp_mem_zeroMeanL2 : scoreSigmaXLp M ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_scoreSigmaX M) (integral_scoreSigmaX M)

/-- Square-integrability of `scoreSigmaY` under `GANMModel`. -/
theorem memLp_scoreSigmaY :
    MemLp (fun ω ↦ scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) 2 P := by
  simp_rw [scoreSigmaY_eq_stdErr M]; exact memLp_stdErr_quad M _ _ _ _

/-- The $\sigma_y$-score element `scoreSigmaYLp M` in $L^2(P)$. -/
noncomputable def scoreSigmaYLp : Lp ℝ 2 P := (memLp_scoreSigmaY M).toLp _

/-- Almost-everywhere pointwise representation of `scoreSigmaYLp M`. -/
lemma scoreSigmaYLp_ae_eq : (scoreSigmaYLp M : Ω → ℝ) =ᵐ[P]
    fun ω ↦ scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_scoreSigmaY M).coeFn_toLp

/-- Zero expectation of `scoreSigmaY` under `GANMModel`. -/
theorem integral_scoreSigmaY :
    ∫ ω, scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  simp_rw [scoreSigmaY_eq_stdErr M]; rw [integral_stdErr_quad]
  field_simp [M.one_sub_ρ_sq_ne_zero, M.σy_ne_zero]; ring

/-- `scoreSigmaYLp M` lies in `zeroMeanL2 P`. -/
theorem scoreSigmaYLp_mem_zeroMeanL2 : scoreSigmaYLp M ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_scoreSigmaY M) (integral_scoreSigmaY M)

/-- Square-integrability of `scoreMxDir` for $B_1(\mathbf{Z}) \in L^2(P)$. -/
theorem memLp_scoreMxDir {B1 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) :
    MemLp (fun ω ↦ scoreMxDir M.ρ M.σx M.σy M.mx M.my B1 (M.X ω) (M.Y ω) (M.Z ω)) 2 P := by
  simp_rw [scoreMxDir_eq_stdErr M B1]; exact memLp_stdErr_lin_mul_comp_Z M _ _ hB1m hB1L2

/-- The directional $m_x$-score element `scoreMxLp M B1 hB1m hB1L2` in $L^2(P)$. -/
noncomputable def scoreMxLp (B1 : 𝒵 → ℝ) (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) : Lp ℝ 2 P := (memLp_scoreMxDir M hB1m hB1L2).toLp _

/-- Almost-everywhere pointwise representation of `scoreMxLp`. -/
lemma scoreMxLp_ae_eq {B1 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) : (scoreMxLp M B1 hB1m hB1L2 : Ω → ℝ) =ᵐ[P]
    fun ω ↦ scoreMxDir M.ρ M.σx M.σy M.mx M.my B1 (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_scoreMxDir M hB1m hB1L2).coeFn_toLp

/-- Almost-everywhere standardized-error representation of `scoreMxLp`. -/
lemma scoreMxLp_ae_eq_stdErr {B1 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) :
    (scoreMxLp M B1 hB1m hB1L2 : Ω → ℝ) =ᵐ[P] fun ω ↦
      (((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹) * M.stdEpsX ω +
        (-((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹ * M.ρ)) * M.stdEpsY ω) * B1 (M.Z ω) :=
  (scoreMxLp_ae_eq M hB1m hB1L2).trans (ae_of_all _ fun ω ↦ scoreMxDir_eq_stdErr M B1 ω)

/-- Zero expectation of `scoreMxDir` for measurable $B_1$. -/
theorem integral_scoreMxDir {B1 : 𝒵 → ℝ} (hB1m : Measurable B1) :
    ∫ ω, scoreMxDir M.ρ M.σx M.σy M.mx M.my B1 (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  refine integral_stdErr_odd3_mul_comp_Z M hB1m ((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹)
    (-((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹ * M.ρ)) 0 0 0 0 (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [scoreMxDir_eq_stdErr M B1]; ring

/-- `scoreMxLp M B1 hB1m hB1L2` lies in `zeroMeanL2 P`. -/
theorem scoreMxLp_mem_zeroMeanL2 {B1 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) : scoreMxLp M B1 hB1m hB1L2 ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_scoreMxDir M hB1m hB1L2) (integral_scoreMxDir M hB1m)

/-- Square-integrability of `scoreMyDir` for $B_2(\mathbf{Z}) \in L^2(P)$. -/
theorem memLp_scoreMyDir {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    MemLp (fun ω ↦ scoreMyDir M.ρ M.σx M.σy M.mx M.my B2 (M.X ω) (M.Y ω) (M.Z ω)) 2 P := by
  simp_rw [scoreMyDir_eq_stdErr M B2]; exact memLp_stdErr_lin_mul_comp_Z M _ _ hB2m hB2L2

/-- The directional $m_y$-score element `scoreMyLp M B2 hB2m hB2L2` in $L^2(P)$. -/
noncomputable def scoreMyLp (B2 : 𝒵 → ℝ) (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) : Lp ℝ 2 P := (memLp_scoreMyDir M hB2m hB2L2).toLp _

/-- Almost-everywhere pointwise representation of `scoreMyLp`. -/
lemma scoreMyLp_ae_eq {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) : (scoreMyLp M B2 hB2m hB2L2 : Ω → ℝ) =ᵐ[P]
    fun ω ↦ scoreMyDir M.ρ M.σx M.σy M.mx M.my B2 (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_scoreMyDir M hB2m hB2L2).coeFn_toLp

/-- Zero expectation of `scoreMyDir` for measurable $B_2$. -/
theorem integral_scoreMyDir {B2 : 𝒵 → ℝ} (hB2m : Measurable B2) :
    ∫ ω, scoreMyDir M.ρ M.σx M.σy M.mx M.my B2 (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  refine integral_stdErr_odd3_mul_comp_Z M hB2m (-((1 - M.ρ ^ 2)⁻¹ * M.σy⁻¹ * M.ρ))
    ((1 - M.ρ ^ 2)⁻¹ * M.σy⁻¹) 0 0 0 0 (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [scoreMyDir_eq_stdErr M B2]; ring

/-- `scoreMyLp M B2 hB2m hB2L2` lies in `zeroMeanL2 P`. -/
theorem scoreMyLp_mem_zeroMeanL2 {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) : scoreMyLp M B2 hB2m hB2L2 ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_scoreMyDir M hB2m hB2L2) (integral_scoreMyDir M hB2m)

/-- The directional $f_{\mathbf{Z}}$-score element `scoreFZLp M a ham haL2` in $L^2(P)$. -/
noncomputable def scoreFZLp (a : 𝒵 → ℝ) (_ham : Measurable a)
    (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) : Lp ℝ 2 P :=
  haL2.toLp (fun ω ↦ scoreFZDir a (M.Z ω))

/-- Almost-everywhere pointwise representation of `scoreFZLp`. -/
lemma scoreFZLp_ae_eq {a : 𝒵 → ℝ} (ham : Measurable a) (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) :
    (scoreFZLp M a ham haL2 : Ω → ℝ) =ᵐ[P] fun ω ↦ a (M.Z ω) := haL2.coeFn_toLp

/-- `scoreFZLp M a ham haL2` lies in `zeroMeanL2 P` when $\int a(\mathbf{Z})\,\mathrm{d}P = 0$. -/
theorem scoreFZLp_mem_zeroMeanL2 {a : 𝒵 → ℝ} (ham : Measurable a)
    (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) (ha0 : ∫ ω, a (M.Z ω) ∂P = 0) :
    scoreFZLp M a ham haL2 ∈ zeroMeanL2 P := toLp_mem_zeroMeanL2 haL2 ha0

end ScoreElements

section NuisanceTangentSpace

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)

private noncomputable def dirSubmodule (d : Ω → ℝ)
    (mk : ∀ (B : 𝒵 → ℝ), Measurable B → MemLp (fun ω ↦ B (M.Z ω)) 2 P → Lp ℝ 2 P)
    (hae : ∀ {B : 𝒵 → ℝ} (hm : Measurable B) (hL2 : MemLp (fun ω ↦ B (M.Z ω)) 2 P),
      (mk B hm hL2 : Ω → ℝ) =ᵐ[P] fun ω ↦ d ω * B (M.Z ω)) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {g | ∃ (B : 𝒵 → ℝ) (hm : Measurable B)
    (hL2 : MemLp (fun ω ↦ B (M.Z ω)) 2 P), g = mk B hm hL2}
  zero_mem' := ⟨0, measurable_zero, MemLp.zero, Lp.ext <| by
    filter_upwards [Lp.coeFn_zero ℝ 2 P, hae measurable_zero MemLp.zero] with ω h0 h1
    rw [h0, h1]; simp⟩
  add_mem' := by
    rintro _ _ ⟨B, hm, hL2, rfl⟩ ⟨B', hm', hL2', rfl⟩
    refine ⟨B + B', hm.add hm', hL2.add hL2', Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_add (mk B hm hL2) (mk B' hm' hL2'), hae hm hL2, hae hm' hL2',
      hae (hm.add hm') (hL2.add hL2')] with ω hadd h1 h2 h3
    rw [hadd, Pi.add_apply, h1, h2, h3]; dsimp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro c _ ⟨B, hm, hL2, rfl⟩
    refine ⟨fun z ↦ c * B z, measurable_const.mul hm, hL2.const_mul c, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul c (mk B hm hL2), hae hm hL2,
      hae (measurable_const.mul hm) (hL2.const_mul c)] with ω hsmul h1 h2
    rw [show (c • mk B hm hL2 : Lp ℝ 2 P) ω = c * (mk B hm hL2 : Lp ℝ 2 P) ω from hsmul, h1,
      show (mk (fun z ↦ c * B z) (measurable_const.mul hm) (hL2.const_mul c) : Ω → ℝ) ω =
        d ω * (c * B (M.Z ω)) from h2]; ring

/-- Nuisance tangent subspace $\Lambda_1$ for $\sigma_x$ (Proposition 1). -/
noncomputable def nuisanceTangentSigmaX : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {scoreSigmaXLp M}

theorem nuisanceTangentSigmaX_eq_span :
    nuisanceTangentSigmaX M = Submodule.span ℝ {scoreSigmaXLp M} := by rw [nuisanceTangentSigmaX]

/-- Nuisance tangent subspace $\Lambda_2$ for $\sigma_y$ (Proposition 1). -/
noncomputable def nuisanceTangentSigmaY : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {scoreSigmaYLp M}

theorem nuisanceTangentSigmaY_eq_span :
    nuisanceTangentSigmaY M = Submodule.span ℝ {scoreSigmaYLp M} := by rw [nuisanceTangentSigmaY]

/-- Nuisance tangent subspace $\Lambda_3$ for $m_x(\cdot)$ (Proposition 1). -/
noncomputable def nuisanceTangentMx : Submodule ℝ (Lp ℝ 2 P) :=
  dirSubmodule M (fun ω ↦ ((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹) * M.stdEpsX ω +
    (-((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹ * M.ρ)) * M.stdEpsY ω) (scoreMxLp M)
    (scoreMxLp_ae_eq_stdErr M)

/-- Membership characterization of `nuisanceTangentMx M`. -/
theorem mem_nuisanceTangentMx_iff {g : Lp ℝ 2 P} :
    g ∈ nuisanceTangentMx M ↔ ∃ (B1 : 𝒵 → ℝ) (hB1m : Measurable B1)
      (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P), g = scoreMxLp M B1 hB1m hB1L2 := by
  rw [nuisanceTangentMx]; rfl

/-- Nuisance tangent subspace $\Lambda_4$ for $m_y(\cdot)$ (Proposition 1). -/
noncomputable def nuisanceTangentMy : Submodule ℝ (Lp ℝ 2 P) :=
  dirSubmodule M (fun ω ↦ (-((1 - M.ρ ^ 2)⁻¹ * M.σy⁻¹ * M.ρ)) * M.stdEpsX ω +
    ((1 - M.ρ ^ 2)⁻¹ * M.σy⁻¹) * M.stdEpsY ω) (scoreMyLp M)
    (fun hm hL2 ↦ (scoreMyLp_ae_eq M hm hL2).trans
      (ae_of_all _ fun ω ↦ scoreMyDir_eq_stdErr M _ ω))

/-- Nuisance tangent subspace $\Lambda_5$ for $f_{\mathbf{Z}}(\cdot)$ (Proposition 1). -/
noncomputable def nuisanceTangentFZ : Submodule ℝ (Lp ℝ 2 P) :=
  (dirSubmodule M (fun _ ↦ 1) (scoreFZLp M) (fun ham haL2 ↦
    (scoreFZLp_ae_eq M ham haL2).trans (ae_of_all _ fun _ ↦ (one_mul _).symm))) ⊓ zeroMeanL2 P

/-- Membership characterization of `nuisanceTangentFZ M`. -/
theorem mem_nuisanceTangentFZ_iff {g : Lp ℝ 2 P} :
    g ∈ nuisanceTangentFZ M ↔ ∃ (a : 𝒵 → ℝ) (ham : Measurable a)
      (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) (_ : ∫ ω, a (M.Z ω) ∂P = 0),
      g = scoreFZLp M a ham haL2 := by
  constructor
  · rintro ⟨⟨a, ham, haL2, rfl⟩, hzm⟩
    exact ⟨a, ham, haL2, (integral_congr_ae (scoreFZLp_ae_eq M ham haL2)).symm.trans
      (mem_zeroMeanL2_iff.mp hzm), rfl⟩
  · rintro ⟨a, ham, haL2, ha0, rfl⟩
    exact ⟨⟨a, ham, haL2, rfl⟩, scoreFZLp_mem_zeroMeanL2 M ham haL2 ha0⟩

/-- Total nuisance tangent space
$\Lambda = \Lambda_1 + \Lambda_2 + \Lambda_3 + \Lambda_4 + \Lambda_5$ of Proposition 1. -/
noncomputable def nuisanceTangentSpace : Submodule ℝ (Lp ℝ 2 P) :=
  nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaY M ⊔ nuisanceTangentMx M ⊔
    nuisanceTangentMy M ⊔ nuisanceTangentFZ M

/-- The nuisance tangent space $\Lambda$ lies inside $\mathcal{H} = L^2_0(P)$ (Prop. 1). -/
theorem nuisanceTangentSpace_le_zeroMeanL2 : nuisanceTangentSpace M ≤ zeroMeanL2 P := by
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) inf_le_right
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (scoreSigmaXLp_mem_zeroMeanL2 M))
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (scoreSigmaYLp_mem_zeroMeanL2 M))
  · rintro _ ⟨B1, hB1m, hB1L2, rfl⟩; exact scoreMxLp_mem_zeroMeanL2 M hB1m hB1L2
  · rintro _ ⟨B2, hB2m, hB2L2, rfl⟩; exact scoreMyLp_mem_zeroMeanL2 M hB2m hB2L2

/-- Decomposition characterization of elements of `nuisanceTangentSpace M` (Proposition 1). -/
theorem mem_nuisanceTangentSpace_iff {g : Lp ℝ 2 P} :
    g ∈ nuisanceTangentSpace M ↔
      ∃ g1 ∈ nuisanceTangentSigmaX M, ∃ g2 ∈ nuisanceTangentSigmaY M,
        ∃ g3 ∈ nuisanceTangentMx M, ∃ g4 ∈ nuisanceTangentMy M,
        ∃ g5 ∈ nuisanceTangentFZ M, g = g1 + g2 + g3 + g4 + g5 := by
  simp only [nuisanceTangentSpace, Submodule.mem_sup]; constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨g1, hg1, g2, hg2, rfl⟩, g3, hg3, rfl⟩, g4, hg4, rfl⟩, g5, hg5, rfl⟩
    exact ⟨g1, hg1, g2, hg2, g3, hg3, g4, hg4, g5, hg5, rfl⟩
  · rintro ⟨g1, hg1, g2, hg2, g3, hg3, g4, hg4, g5, hg5, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨g1, hg1, g2, hg2, rfl⟩, g3, hg3, rfl⟩, g4, hg4, rfl⟩, g5, hg5, rfl⟩

end NuisanceTangentSpace

section OrthogonalDecomposition

private lemma inner_eq_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f g : Lp ℝ 2 P) : ⟪f, g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

private lemma mem_orthogonal_sup_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Submodule ℝ E) (x : E) : x ∈ (S₁ ⊔ S₂)ᗮ ↔ x ∈ S₁ᗮ ∧ x ∈ S₂ᗮ := by
  simp only [Submodule.mem_orthogonal, Submodule.mem_sup]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h _ ⟨u, hu, 0, S₂.zero_mem, add_zero u⟩,
      fun v hv ↦ h _ ⟨0, S₁.zero_mem, v, hv, zero_add v⟩⟩,
    fun ⟨h1, h2⟩ _ ⟨u, hu, v, hv, hsum⟩ ↦ ?_⟩
  rw [← hsum, inner_add_left, h1 u hu, h2 v hv, add_zero]

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)

/-- Self inner product $E[S_{\sigma_x}^2] = \frac{2 - \rho^2}{\sigma_x^2 (1 - \rho^2)}$
(Section S.1). -/
theorem inner_scoreSigmaXLp_self :
    ⟪scoreSigmaXLp M, scoreSigmaXLp M⟫_ℝ = (2 - M.ρ ^ 2) / (M.σx ^ 2 * (1 - M.ρ ^ 2)) := by
  rw [inner_eq_integral_mul]
  let a0 := -M.σx⁻¹; let a20 := M.σx⁻¹ * (1 - M.ρ ^ 2)⁻¹
  let a11 := -M.σx⁻¹ * (M.ρ / (1 - M.ρ ^ 2))
  have hcongr : (fun ω ↦ (scoreSigmaXLp M) ω * (scoreSigmaXLp M) ω) =ᵐ[P]
      fun ω ↦ a0 ^ 2 + (2 * a0 * a20) * M.stdEpsX ω ^ 2 +
        (2 * a0 * a11) * (M.stdEpsX ω * M.stdEpsY ω) + 0 * M.stdEpsY ω ^ 2 +
        a20 ^ 2 * M.stdEpsX ω ^ 4 + (2 * a20 * a11) * (M.stdEpsX ω ^ 3 * M.stdEpsY ω) +
        a11 ^ 2 * (M.stdEpsX ω ^ 2 * M.stdEpsY ω ^ 2) +
        0 * (M.stdEpsX ω * M.stdEpsY ω ^ 3) + 0 * M.stdEpsY ω ^ 4 := by
    filter_upwards [scoreSigmaXLp_ae_eq M] with ω hω
    rw [hω, scoreSigmaX_eq_stdErr M]; dsimp only [a0, a20, a11]; ring
  rw [integral_congr_ae hcongr, integral_stdErr_even4]
  dsimp only [a0, a20, a11]; field_simp [M.one_sub_ρ_sq_ne_zero, M.σx_ne_zero]; ring

/-- Cross inner product
$E[S_{\sigma_y} S_{\sigma_x}] = -\frac{\rho^2}{\sigma_x\sigma_y(1-\rho^2)}$ (Section S.1). -/
theorem inner_scoreSigmaYLp_scoreSigmaXLp :
    ⟪scoreSigmaYLp M, scoreSigmaXLp M⟫_ℝ = -M.ρ ^ 2 / (M.σx * M.σy * (1 - M.ρ ^ 2)) := by
  rw [inner_eq_integral_mul]
  let s := M.σx⁻¹ * M.σy⁻¹; let c := (1 - M.ρ ^ 2)⁻¹; let d := M.ρ / (1 - M.ρ ^ 2)
  have hcongr : (fun ω ↦ (scoreSigmaYLp M) ω * (scoreSigmaXLp M) ω) =ᵐ[P]
      fun ω ↦ s + (-s * c) * M.stdEpsX ω ^ 2 + (2 * s * d) * (M.stdEpsX ω * M.stdEpsY ω) +
        (-s * c) * M.stdEpsY ω ^ 2 + 0 * M.stdEpsX ω ^ 4 +
        (-s * c * d) * (M.stdEpsX ω ^ 3 * M.stdEpsY ω) +
        (s * (c ^ 2 + d ^ 2)) * (M.stdEpsX ω ^ 2 * M.stdEpsY ω ^ 2) +
        (-s * c * d) * (M.stdEpsX ω * M.stdEpsY ω ^ 3) + 0 * M.stdEpsY ω ^ 4 := by
    filter_upwards [scoreSigmaYLp_ae_eq M, scoreSigmaXLp_ae_eq M] with ω hy hx
    rw [hy, hx, scoreSigmaY_eq_stdErr M, scoreSigmaX_eq_stdErr M]; dsimp only [s, c, d]; ring
  rw [integral_congr_ae hcongr, integral_stdErr_even4]
  dsimp only [s, c, d]; field_simp [M.one_sub_ρ_sq_ne_zero, M.σx_ne_zero, M.σy_ne_zero]; ring

/-- Cross inner product between $\Lambda_3$ and $\Lambda_4$ (Section S.1). -/
theorem inner_scoreMxLp_scoreMyLp {B1 B2 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    ⟪scoreMxLp M B1 hB1m hB1L2, scoreMyLp M B2 hB2m hB2L2⟫_ℝ =
      -M.ρ / (M.σx * M.σy * (1 - M.ρ ^ 2)) * ∫ ω, B1 (M.Z ω) * B2 (M.Z ω) ∂P := by
  rw [inner_eq_integral_mul]
  let s := (1 - M.ρ ^ 2)⁻¹ ^ 2 * (M.σx⁻¹ * M.σy⁻¹)
  let g : ℝ × ℝ → ℝ := fun p ↦
    0 + (-s * M.ρ) * p.1 ^ 2 + (s * (1 + M.ρ ^ 2)) * (p.1 * p.2) + (-s * M.ρ) * p.2 ^ 2
  have hcongr : (fun ω ↦ (scoreMxLp M B1 hB1m hB1L2) ω * (scoreMyLp M B2 hB2m hB2L2) ω) =ᵐ[P]
      fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) * (fun z ↦ B1 z * B2 z) (M.Z ω) := by
    filter_upwards [scoreMxLp_ae_eq M hB1m hB1L2, scoreMyLp_ae_eq M hB2m hB2L2] with ω h1 h2
    rw [h1, h2, scoreMxDir_eq_stdErr M B1, scoreMyDir_eq_stdErr M B2]; dsimp only [g, s]; ring
  rw [integral_congr_ae hcongr,
    M.integral_comp_stdErr_mul_comp_Z (h := fun z ↦ B1 z * B2 z) (by dsimp only [g]; fun_prop)
      (hB1m.mul hB2m)]
  dsimp only [g]; rw [integral_bivQuad M.ρ_mem_Icc]
  congr 1; dsimp only [s]; field_simp [M.one_sub_ρ_sq_ne_zero, M.σx_ne_zero, M.σy_ne_zero]; ring

/-- Orthogonality $\Lambda_1 \perp \Lambda_3$ (Section S.1). -/
theorem inner_scoreSigmaXLp_scoreMxLp {B1 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) :
    ⟪scoreSigmaXLp M, scoreMxLp M B1 hB1m hB1L2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  let s := M.σx⁻¹ ^ 2 * (1 - M.ρ ^ 2)⁻¹; let c := (1 - M.ρ ^ 2)⁻¹; let d := M.ρ / (1 - M.ρ ^ 2)
  refine integral_stdErr_odd3_mul_comp_Z M hB1m (-s) (s * M.ρ) (s * c)
    (-s * (c * M.ρ + d)) (s * d * M.ρ) 0 ?_
  filter_upwards [scoreSigmaXLp_ae_eq M, scoreMxLp_ae_eq M hB1m hB1L2] with ω h1 h2
  rw [h1, h2, scoreSigmaX_eq_stdErr M, scoreMxDir_eq_stdErr M B1]; dsimp only [s, c, d]; ring

/-- Orthogonality $\Lambda_1 \perp \Lambda_4$ (Section S.1). -/
theorem inner_scoreSigmaXLp_scoreMyLp {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    ⟪scoreSigmaXLp M, scoreMyLp M B2 hB2m hB2L2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  let s := M.σx⁻¹ * M.σy⁻¹ * (1 - M.ρ ^ 2)⁻¹
  let c := (1 - M.ρ ^ 2)⁻¹; let d := M.ρ / (1 - M.ρ ^ 2)
  refine integral_stdErr_odd3_mul_comp_Z M hB2m (s * M.ρ) (-s) (-s * c * M.ρ)
    (s * (c + d * M.ρ)) (-s * d) 0 ?_
  filter_upwards [scoreSigmaXLp_ae_eq M, scoreMyLp_ae_eq M hB2m hB2L2] with ω h1 h2
  rw [h1, h2, scoreSigmaX_eq_stdErr M, scoreMyDir_eq_stdErr M B2]; dsimp only [s, c, d]; ring

/-- Orthogonality $\Lambda_2 \perp \Lambda_3$ (Section S.1). -/
theorem inner_scoreSigmaYLp_scoreMxLp {B1 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) :
    ⟪scoreSigmaYLp M, scoreMxLp M B1 hB1m hB1L2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  let s := M.σy⁻¹ * M.σx⁻¹ * (1 - M.ρ ^ 2)⁻¹
  let c := (1 - M.ρ ^ 2)⁻¹; let d := M.ρ / (1 - M.ρ ^ 2)
  refine integral_stdErr_odd3_mul_comp_Z M hB1m (-s) (s * M.ρ) 0 (-s * d)
    (s * (c + d * M.ρ)) (-s * c * M.ρ) ?_
  filter_upwards [scoreSigmaYLp_ae_eq M, scoreMxLp_ae_eq M hB1m hB1L2] with ω h1 h2
  rw [h1, h2, scoreSigmaY_eq_stdErr M, scoreMxDir_eq_stdErr M B1]; dsimp only [s, c, d]; ring

/-- Orthogonality $\Lambda_2 \perp \Lambda_4$ (Section S.1). -/
theorem inner_scoreSigmaYLp_scoreMyLp {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    ⟪scoreSigmaYLp M, scoreMyLp M B2 hB2m hB2L2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  let s := M.σy⁻¹ ^ 2 * (1 - M.ρ ^ 2)⁻¹; let c := (1 - M.ρ ^ 2)⁻¹; let d := M.ρ / (1 - M.ρ ^ 2)
  refine integral_stdErr_odd3_mul_comp_Z M hB2m (s * M.ρ) (-s) 0 (s * d * M.ρ)
    (-s * (c * M.ρ + d)) (s * c) ?_
  filter_upwards [scoreSigmaYLp_ae_eq M, scoreMyLp_ae_eq M hB2m hB2L2] with ω h1 h2
  rw [h1, h2, scoreSigmaY_eq_stdErr M, scoreMyDir_eq_stdErr M B2]; dsimp only [s, c, d]; ring

private lemma inner_stdErr_quad_mul_comp_Z {h : 𝒵 → ℝ} (hhm : Measurable h)
    (c00 c20 c11 c02 : ℝ) (hc0 : c00 + c20 + c11 * M.ρ + c02 = 0) {f : Ω → ℝ}
    (hcongr : f =ᵐ[P] fun ω ↦ (c00 + c20 * M.stdEpsX ω ^ 2 +
      c11 * (M.stdEpsX ω * M.stdEpsY ω) + c02 * M.stdEpsY ω ^ 2) * h (M.Z ω)) :
    ∫ ω, f ω ∂P = 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ c00 + c20 * p.1 ^ 2 + c11 * (p.1 * p.2) + c02 * p.2 ^ 2
  rw [integral_congr_ae hcongr]
  change ∫ ω, g (M.stdEpsX ω, M.stdEpsY ω) * h (M.Z ω) ∂P = 0
  rw [M.integral_comp_stdErr_mul_comp_Z (by dsimp only [g]; fun_prop) hhm]
  dsimp only [g]; rw [integral_bivQuad M.ρ_mem_Icc, hc0, zero_mul]

/-- Orthogonality $\Lambda_1 \perp \Lambda_5$ (Section S.1). -/
theorem inner_scoreSigmaXLp_scoreFZLp {a : 𝒵 → ℝ} (ham : Measurable a)
    (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) :
    ⟪scoreSigmaXLp M, scoreFZLp M a ham haL2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  refine inner_stdErr_quad_mul_comp_Z M ham (-M.σx⁻¹) (M.σx⁻¹ * (1 - M.ρ ^ 2)⁻¹)
    (-M.σx⁻¹ * (M.ρ / (1 - M.ρ ^ 2))) 0
    (by field_simp [M.one_sub_ρ_sq_ne_zero, M.σx_ne_zero]; ring) ?_
  filter_upwards [scoreSigmaXLp_ae_eq M, scoreFZLp_ae_eq M ham haL2] with ω h1 h2
  rw [h1, show (scoreFZLp M a ham haL2 : Ω → ℝ) ω = a (M.Z ω) from h2, scoreSigmaX_eq_stdErr M]

/-- Orthogonality $\Lambda_2 \perp \Lambda_5$ (Section S.1). -/
theorem inner_scoreSigmaYLp_scoreFZLp {a : 𝒵 → ℝ} (ham : Measurable a)
    (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) :
    ⟪scoreSigmaYLp M, scoreFZLp M a ham haL2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  refine inner_stdErr_quad_mul_comp_Z M ham (-M.σy⁻¹) 0
    (-M.σy⁻¹ * (M.ρ / (1 - M.ρ ^ 2))) (M.σy⁻¹ * (1 - M.ρ ^ 2)⁻¹)
    (by field_simp [M.one_sub_ρ_sq_ne_zero, M.σy_ne_zero]; ring) ?_
  filter_upwards [scoreSigmaYLp_ae_eq M, scoreFZLp_ae_eq M ham haL2] with ω h1 h2
  rw [h1, show (scoreFZLp M a ham haL2 : Ω → ℝ) ω = a (M.Z ω) from h2, scoreSigmaY_eq_stdErr M]

/-- Orthogonality $\Lambda_3 \perp \Lambda_5$ (Section S.1). -/
theorem inner_scoreMxLp_scoreFZLp {B1 a : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) (ham : Measurable a)
    (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) :
    ⟪scoreMxLp M B1 hB1m hB1L2, scoreFZLp M a ham haL2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  have hcongr : (fun ω ↦ (scoreMxLp M B1 hB1m hB1L2) ω * (scoreFZLp M a ham haL2) ω) =ᵐ[P]
      fun ω ↦ scoreMxDir M.ρ M.σx M.σy M.mx M.my (fun z ↦ B1 z * a z)
        (M.X ω) (M.Y ω) (M.Z ω) := by
    filter_upwards [scoreMxLp_ae_eq M hB1m hB1L2, scoreFZLp_ae_eq M ham haL2] with ω h1 h2
    rw [h1, show (scoreFZLp M a ham haL2 : Ω → ℝ) ω = a (M.Z ω) from h2,
      scoreMxDir_eq_stdErr M B1, scoreMxDir_eq_stdErr M (fun z ↦ B1 z * a z)]; ring
  rw [integral_congr_ae hcongr]; exact integral_scoreMxDir M (hB1m.mul ham)

/-- Orthogonality $\Lambda_4 \perp \Lambda_5$ (Section S.1). -/
theorem inner_scoreMyLp_scoreFZLp {B2 a : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) (ham : Measurable a)
    (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) :
    ⟪scoreMyLp M B2 hB2m hB2L2, scoreFZLp M a ham haL2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  have hcongr : (fun ω ↦ (scoreMyLp M B2 hB2m hB2L2) ω * (scoreFZLp M a ham haL2) ω) =ᵐ[P]
      fun ω ↦ scoreMyDir M.ρ M.σx M.σy M.mx M.my (fun z ↦ B2 z * a z)
        (M.X ω) (M.Y ω) (M.Z ω) := by
    filter_upwards [scoreMyLp_ae_eq M hB2m hB2L2, scoreFZLp_ae_eq M ham haL2] with ω h1 h2
    rw [h1, show (scoreFZLp M a ham haL2 : Ω → ℝ) ω = a (M.Z ω) from h2,
      scoreMyDir_eq_stdErr M B2, scoreMyDir_eq_stdErr M (fun z ↦ B2 z * a z)]; ring
  rw [integral_congr_ae hcongr]; exact integral_scoreMyDir M (hB2m.mul ham)

/-- Gram–Schmidt orthogonalized generator for $\tilde\Lambda_2$ (eq. \eqref{eq:lambda-ortho}). -/
noncomputable def scoreSigmaYOrthLp : Lp ℝ 2 P :=
  scoreSigmaYLp M + (M.σx / M.σy * (M.ρ ^ 2 / (2 - M.ρ ^ 2))) • scoreSigmaXLp M

/-- Orthogonalized nuisance tangent subspace $\tilde\Lambda_2$ (eq. \eqref{eq:lambda-ortho}). -/
noncomputable def nuisanceTangentSigmaYOrth : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {scoreSigmaYOrthLp M}

theorem nuisanceTangentSigmaYOrth_eq_span :
    nuisanceTangentSigmaYOrth M = Submodule.span ℝ {scoreSigmaYOrthLp M} := by
  rw [nuisanceTangentSigmaYOrth]

private lemma two_sub_ρ_sq_ne_zero : 2 - M.ρ ^ 2 ≠ 0 := by
  have h1 := M.ρ_mem_Ioo.1; have h2 := M.ρ_mem_Ioo.2; nlinarith

/-- Orthogonality $\tilde\Lambda_2 \perp \Lambda_1$ (Section S.1). -/
theorem inner_scoreSigmaYOrthLp_scoreSigmaXLp :
    ⟪scoreSigmaYOrthLp M, scoreSigmaXLp M⟫_ℝ = 0 := by
  dsimp only [scoreSigmaYOrthLp]
  rw [inner_add_left, real_inner_smul_left,
    inner_scoreSigmaYLp_scoreSigmaXLp M, inner_scoreSigmaXLp_self M]
  field_simp [M.σx_ne_zero, M.σy_ne_zero, M.one_sub_ρ_sq_ne_zero, two_sub_ρ_sq_ne_zero M]; ring

/-- Directional generator $\frac{\epsilon_y}{\sigma_y^2} B_2(\mathbf{z})$ of $\tilde\Lambda_4$
(eq. \eqref{eq:lambda-ortho}). -/
@[expose] noncomputable def scoreMyOrthDir (σy : ℝ) (my B2 : 𝒵 → ℝ) (y : ℝ) (z : 𝒵) : ℝ :=
  (y - my z) / σy ^ 2 * B2 z

private lemma scoreMyOrthDir_eq_stdErr (B2 : 𝒵 → ℝ) (ω : Ω) :
    scoreMyOrthDir M.σy M.my B2 (M.Y ω) (M.Z ω) =
      (0 * M.stdEpsX ω + M.σy⁻¹ * M.stdEpsY ω) * B2 (M.Z ω) := by
  dsimp only [scoreMyOrthDir]; rw [← M.epsY_apply ω, ← M.σy_mul_stdEpsY ω]
  field_simp [M.σy_ne_zero]; ring

private lemma memLp_scoreMyOrthDir {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    MemLp (fun ω ↦ scoreMyOrthDir M.σy M.my B2 (M.Y ω) (M.Z ω)) 2 P := by
  simp_rw [scoreMyOrthDir_eq_stdErr M B2]; exact memLp_stdErr_lin_mul_comp_Z M _ _ hB2m hB2L2

/-- The orthogonalized $m_y$-score element `scoreMyOrthLp M B2 hB2m hB2L2` in $L^2(P)$. -/
noncomputable def scoreMyOrthLp (B2 : 𝒵 → ℝ) (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) : Lp ℝ 2 P :=
  (memLp_scoreMyOrthDir M hB2m hB2L2).toLp _

/-- Almost-everywhere pointwise representation of `scoreMyOrthLp`. -/
lemma scoreMyOrthLp_ae_eq {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    (scoreMyOrthLp M B2 hB2m hB2L2 : Ω → ℝ) =ᵐ[P]
      fun ω ↦ scoreMyOrthDir M.σy M.my B2 (M.Y ω) (M.Z ω) :=
  (memLp_scoreMyOrthDir M hB2m hB2L2).coeFn_toLp

/-- Almost-everywhere standardized-error representation of `scoreMyOrthLp`. -/
lemma scoreMyOrthLp_ae_eq_stdErr {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    (scoreMyOrthLp M B2 hB2m hB2L2 : Ω → ℝ) =ᵐ[P]
      fun ω ↦ (M.σy⁻¹ * M.stdEpsY ω) * B2 (M.Z ω) :=
  (scoreMyOrthLp_ae_eq M hB2m hB2L2).trans
    (ae_of_all _ fun ω ↦ by dsimp only; rw [scoreMyOrthDir_eq_stdErr M B2]; ring)

private lemma scoreMyOrthLp_eq_add_scoreMxLp {B2 : 𝒵 → ℝ} (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    scoreMyOrthLp M B2 hB2m hB2L2 = scoreMyLp M B2 hB2m hB2L2 +
      scoreMxLp M (fun z ↦ (M.σx / M.σy * M.ρ) * B2 z)
        (measurable_const.mul hB2m) (hB2L2.const_mul _) := by
  let k : 𝒵 → ℝ := fun z ↦ (M.σx / M.σy * M.ρ) * B2 z
  have hkm : Measurable k := measurable_const.mul hB2m
  have hkL2 : MemLp (fun ω ↦ k (M.Z ω)) 2 P := hB2L2.const_mul _
  refine Lp.ext ?_
  filter_upwards [scoreMyOrthLp_ae_eq M hB2m hB2L2,
    Lp.coeFn_add (scoreMyLp M B2 hB2m hB2L2) (scoreMxLp M k hkm hkL2),
    scoreMyLp_ae_eq M hB2m hB2L2, scoreMxLp_ae_eq M hkm hkL2] with ω h0 hadd h1 h2
  rw [h0, hadd, Pi.add_apply, h1, h2, scoreMyOrthDir_eq_stdErr M B2,
    scoreMyDir_eq_stdErr M B2, scoreMxDir_eq_stdErr M k]
  dsimp only [k]; field_simp [M.σx_ne_zero, M.σy_ne_zero, M.one_sub_ρ_sq_ne_zero]; ring

/-- Orthogonalized nuisance tangent subspace $\tilde\Lambda_4$ (eq. \eqref{eq:lambda-ortho}). -/
noncomputable def nuisanceTangentMyOrth : Submodule ℝ (Lp ℝ 2 P) :=
  dirSubmodule M (fun ω ↦ M.σy⁻¹ * M.stdEpsY ω) (scoreMyOrthLp M)
    (scoreMyOrthLp_ae_eq_stdErr M)

/-- Membership characterization of `nuisanceTangentMyOrth M`. -/
theorem mem_nuisanceTangentMyOrth_iff {g : Lp ℝ 2 P} :
    g ∈ nuisanceTangentMyOrth M ↔ ∃ (B2 : 𝒵 → ℝ) (hB2m : Measurable B2)
      (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P), g = scoreMyOrthLp M B2 hB2m hB2L2 := by
  rw [nuisanceTangentMyOrth]; rfl

/-- Orthogonality $\tilde\Lambda_4 \perp \Lambda_3$ (Section S.1). -/
theorem inner_scoreMyOrthLp_scoreMxLp {B1 B2 : 𝒵 → ℝ} (hB1m : Measurable B1)
    (hB1L2 : MemLp (fun ω ↦ B1 (M.Z ω)) 2 P) (hB2m : Measurable B2)
    (hB2L2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
    ⟪scoreMyOrthLp M B2 hB2m hB2L2, scoreMxLp M B1 hB1m hB1L2⟫_ℝ = 0 := by
  rw [inner_eq_integral_mul]
  let s := M.σy⁻¹ * (1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹
  let g : ℝ × ℝ → ℝ := fun p ↦ 0 + 0 * p.1 ^ 2 + s * (p.1 * p.2) + (-s * M.ρ) * p.2 ^ 2
  have hcongr : (fun ω ↦ (scoreMyOrthLp M B2 hB2m hB2L2) ω * (scoreMxLp M B1 hB1m hB1L2) ω) =ᵐ[P]
      fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) * (fun z ↦ B2 z * B1 z) (M.Z ω) := by
    filter_upwards [scoreMyOrthLp_ae_eq M hB2m hB2L2, scoreMxLp_ae_eq M hB1m hB1L2] with ω h2 h1
    rw [h2, h1, scoreMyOrthDir_eq_stdErr M B2, scoreMxDir_eq_stdErr M B1]; dsimp only [g, s]; ring
  rw [integral_congr_ae hcongr,
    M.integral_comp_stdErr_mul_comp_Z (h := fun z ↦ B2 z * B1 z) (by dsimp only [g]; fun_prop)
      (hB2m.mul hB1m)]
  dsimp only [g]; rw [integral_bivQuad M.ρ_mem_Icc]; ring

private lemma sup_sigmaX_sigmaY_eq_orth :
    nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaY M =
      nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M := by
  let c := M.σx / M.σy * (M.ρ ^ 2 / (2 - M.ρ ^ 2))
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [nuisanceTangentSigmaY, Submodule.span_le, Set.singleton_subset_iff]
    rw [show scoreSigmaYLp M = scoreSigmaYOrthLp M - c • scoreSigmaXLp M from by
      dsimp only [scoreSigmaYOrthLp, c]; abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
  · rw [nuisanceTangentSigmaYOrth, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span rfl)))

private lemma sup_mx_my_eq_orth :
    nuisanceTangentMx M ⊔ nuisanceTangentMy M =
      nuisanceTangentMx M ⊔ nuisanceTangentMyOrth M := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rintro _ ⟨B2, hB2m, hB2L2, rfl⟩
    rw [show scoreMyLp M B2 hB2m hB2L2 = scoreMyOrthLp M B2 hB2m hB2L2 -
        scoreMxLp M (fun z ↦ (M.σx / M.σy * M.ρ) * B2 z)
          (measurable_const.mul hB2m) (hB2L2.const_mul _) from by
      rw [scoreMyOrthLp_eq_add_scoreMxLp M hB2m hB2L2, add_sub_cancel_right]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨B2, hB2m, hB2L2, rfl⟩)
      (Submodule.mem_sup_left ⟨_, measurable_const.mul hB2m, hB2L2.const_mul _, rfl⟩)
  · rintro _ ⟨B2, hB2m, hB2L2, rfl⟩
    rw [scoreMyOrthLp_eq_add_scoreMxLp M hB2m hB2L2]
    exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨B2, hB2m, hB2L2, rfl⟩)
      (Submodule.mem_sup_left ⟨_, measurable_const.mul hB2m, hB2L2.const_mul _, rfl⟩)

/-- Orthogonal sum decomposition $\Lambda = \Lambda_1 \oplus \tilde\Lambda_2 \oplus \Lambda_3
\oplus \tilde\Lambda_4 \oplus \Lambda_5$ of equation \eqref{eq:lambda-ortho}. -/
theorem nuisanceTangentSpace_eq_ortho_sup :
    nuisanceTangentSpace M =
      nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M ⊔ nuisanceTangentMx M ⊔
        nuisanceTangentMyOrth M ⊔ nuisanceTangentFZ M := by
  dsimp only [nuisanceTangentSpace]
  rw [sup_sigmaX_sigmaY_eq_orth M,
    sup_assoc (nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M),
    sup_mx_my_eq_orth M,
    ← sup_assoc (nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M)]

/-- Pairwise orthogonality of the five subspaces $(\Lambda_1, \tilde\Lambda_2, \Lambda_3,
\tilde\Lambda_4, \Lambda_5)$ in equation \eqref{eq:lambda-ortho}. -/
theorem pairwise_orthogonal_nuisanceTangent :
    (∀ g1 ∈ nuisanceTangentSigmaX M, ∀ g2 ∈ nuisanceTangentSigmaYOrth M, ⟪g1, g2⟫_ℝ = 0) ∧
    (∀ g1 ∈ nuisanceTangentSigmaX M, ∀ g3 ∈ nuisanceTangentMx M, ⟪g1, g3⟫_ℝ = 0) ∧
    (∀ g1 ∈ nuisanceTangentSigmaX M, ∀ g4 ∈ nuisanceTangentMyOrth M, ⟪g1, g4⟫_ℝ = 0) ∧
    (∀ g1 ∈ nuisanceTangentSigmaX M, ∀ g5 ∈ nuisanceTangentFZ M, ⟪g1, g5⟫_ℝ = 0) ∧
    (∀ g2 ∈ nuisanceTangentSigmaYOrth M, ∀ g3 ∈ nuisanceTangentMx M, ⟪g2, g3⟫_ℝ = 0) ∧
    (∀ g2 ∈ nuisanceTangentSigmaYOrth M, ∀ g4 ∈ nuisanceTangentMyOrth M, ⟪g2, g4⟫_ℝ = 0) ∧
    (∀ g2 ∈ nuisanceTangentSigmaYOrth M, ∀ g5 ∈ nuisanceTangentFZ M, ⟪g2, g5⟫_ℝ = 0) ∧
    (∀ g3 ∈ nuisanceTangentMx M, ∀ g4 ∈ nuisanceTangentMyOrth M, ⟪g3, g4⟫_ℝ = 0) ∧
    (∀ g3 ∈ nuisanceTangentMx M, ∀ g5 ∈ nuisanceTangentFZ M, ⟪g3, g5⟫_ℝ = 0) ∧
    (∀ g4 ∈ nuisanceTangentMyOrth M, ∀ g5 ∈ nuisanceTangentFZ M, ⟪g4, g5⟫_ℝ = 0) := by
  dsimp only [nuisanceTangentSigmaX, nuisanceTangentSigmaYOrth]
  have hspan {x : Lp ℝ 2 P} {S : Submodule ℝ (Lp ℝ 2 P)} (hx : ∀ y ∈ S, ⟪x, y⟫_ℝ = 0) :
      ∀ u ∈ Submodule.span ℝ {x}, ∀ y ∈ S, ⟪u, y⟫_ℝ = 0 := by
    intro u hu y hy; rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩; rw [real_inner_smul_left, hx y hy, mul_zero]
  have hsYO {y : Lp ℝ 2 P} (hy1 : ⟪scoreSigmaYLp M, y⟫_ℝ = 0)
      (hy2 : ⟪scoreSigmaXLp M, y⟫_ℝ = 0) : ⟪scoreSigmaYOrthLp M, y⟫_ℝ = 0 := by
    dsimp only [scoreSigmaYOrthLp]
    rw [inner_add_left, real_inner_smul_left, hy1, hy2, mul_zero, add_zero]
  have hsX_mYO {B2 : 𝒵 → ℝ} (hm : Measurable B2) (hL2 : MemLp (fun ω ↦ B2 (M.Z ω)) 2 P) :
      ⟪scoreSigmaXLp M, scoreMyOrthLp M B2 hm hL2⟫_ℝ = 0 := by
    rw [scoreMyOrthLp_eq_add_scoreMxLp M hm hL2, inner_add_right,
      inner_scoreSigmaXLp_scoreMyLp M hm hL2,
      inner_scoreSigmaXLp_scoreMxLp M (B1 := fun z ↦ M.σx / M.σy * M.ρ * B2 z)
        (measurable_const.mul hm) (hL2.const_mul _), add_zero]
  refine ⟨hspan fun u hu ↦ ?_, hspan ?_, hspan ?_, hspan ?_, hspan ?_, hspan ?_, hspan ?_,
    ?_, ?_, ?_⟩
  · rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨c, rfl⟩
    rw [real_inner_smul_right, real_inner_comm, inner_scoreSigmaYOrthLp_scoreSigmaXLp M, mul_zero]
  · rintro _ ⟨B1, hm, hL2, rfl⟩; exact inner_scoreSigmaXLp_scoreMxLp M hm hL2
  · rintro _ ⟨B2, hm, hL2, rfl⟩; exact hsX_mYO hm hL2
  · rintro _ ⟨⟨a, ham, haL2, rfl⟩, _⟩; exact inner_scoreSigmaXLp_scoreFZLp M ham haL2
  · rintro _ ⟨B1, hm, hL2, rfl⟩
    exact hsYO (inner_scoreSigmaYLp_scoreMxLp M hm hL2) (inner_scoreSigmaXLp_scoreMxLp M hm hL2)
  · rintro _ ⟨B2, hm, hL2, rfl⟩; refine hsYO ?_ (hsX_mYO hm hL2)
    rw [scoreMyOrthLp_eq_add_scoreMxLp M hm hL2, inner_add_right,
      inner_scoreSigmaYLp_scoreMyLp M hm hL2,
      inner_scoreSigmaYLp_scoreMxLp M (B1 := fun z ↦ M.σx / M.σy * M.ρ * B2 z)
        (measurable_const.mul hm) (hL2.const_mul _), add_zero]
  · rintro _ ⟨⟨a, ham, haL2, rfl⟩, _⟩
    exact hsYO (inner_scoreSigmaYLp_scoreFZLp M ham haL2)
      (inner_scoreSigmaXLp_scoreFZLp M ham haL2)
  · rintro _ ⟨B1, hB1m, hB1L2, rfl⟩ _ ⟨B2, hB2m, hB2L2, rfl⟩
    exact (real_inner_comm _ _).trans (inner_scoreMyOrthLp_scoreMxLp M hB1m hB1L2 hB2m hB2L2)
  · rintro _ ⟨B1, hB1m, hB1L2, rfl⟩ _ ⟨⟨a, ham, haL2, rfl⟩, _⟩
    exact inner_scoreMxLp_scoreFZLp M hB1m hB1L2 ham haL2
  · rintro _ ⟨B2, hB2m, hB2L2, rfl⟩ _ ⟨⟨a, ham, haL2, rfl⟩, _⟩
    rw [scoreMyOrthLp_eq_add_scoreMxLp M hB2m hB2L2, inner_add_left,
      inner_scoreMyLp_scoreFZLp M hB2m hB2L2 ham haL2,
      inner_scoreMxLp_scoreFZLp M (B1 := fun z ↦ M.σx / M.σy * M.ρ * B2 z)
        (measurable_const.mul hB2m) (hB2L2.const_mul _) ham haL2, add_zero]

private lemma condExp_comap_Z_ae_eq_zero_iff {f : Ω → ℝ} (hf_int : Integrable f P)
    (hprod_int : ∀ {h : 𝒵 → ℝ}, Measurable h → MemLp (fun ω ↦ h (M.Z ω)) 2 P →
      Integrable (fun ω ↦ h (M.Z ω) * f ω) P) :
    (∀ (h : 𝒵 → ℝ), Measurable h → MemLp (fun ω ↦ h (M.Z ω)) 2 P →
      ∫ ω, h (M.Z ω) * f ω ∂P = 0) ↔
    P[f | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
  have hmZ : MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵› ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have : SigmaFinite (P.trim hmZ) := inferInstance
  constructor
  · intro hall
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ hf_int
      (fun _ _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_const).symm
    rintro _ ⟨A, hA, rfl⟩ _
    let h : 𝒵 → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hhm : Measurable h := measurable_const.indicator hA
    have hhL2 : MemLp (fun ω ↦ h (M.Z ω)) 2 P :=
      MemLp.of_bound (hhm.comp M.measurable_Z).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by dsimp [h]; by_cases hω : M.Z ω ∈ A <;> simp [hω])
    have heq : ∫ ω in M.Z ⁻¹' A, f ω ∂P = ∫ ω, h (M.Z ω) * f ω ∂P := by
      rw [← integral_indicator (M.measurable_Z hA)]
      exact integral_congr_ae
        (ae_of_all _ fun ω ↦ by dsimp [h]; by_cases hω : M.Z ω ∈ A <;> simp [hω])
    rw [heq, hall h hhm hhL2]; simp
  · intro hce h hhm hhL2
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hhm.stronglyMeasurable.comp_measurable (comap_measurable M.Z)) (hprod_int hhm hhL2) hf_int
    have hce_prod :
        P[fun ω ↦ h (M.Z ω) * f ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
      filter_upwards [hpull, hce] with ω h1 h2
      have h1' : P[fun ω' ↦ h (M.Z ω') * f ω' |
          MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] ω =
          h (M.Z ω) * P[f | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] ω := h1
      have h2' : P[f | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] ω = 0 := h2
      change P[fun ω' ↦ h (M.Z ω') * f ω' |
        MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] ω = 0
      rw [h1', h2', mul_zero]
    rw [← integral_condExp hmZ, integral_congr_ae hce_prod]; simp

private lemma forall_zeroMean_Z_iff_forall_Z {f : Ω → ℝ} (hf_int : Integrable f P)
    (hf0 : ∫ ω, f ω ∂P = 0)
    (hprod_int : ∀ {h : 𝒵 → ℝ}, Measurable h → MemLp (fun ω ↦ h (M.Z ω)) 2 P →
      Integrable (fun ω ↦ h (M.Z ω) * f ω) P) :
    (∀ (a : 𝒵 → ℝ), Measurable a → MemLp (fun ω ↦ a (M.Z ω)) 2 P →
      ∫ ω, a (M.Z ω) ∂P = 0 → ∫ ω, a (M.Z ω) * f ω ∂P = 0) ↔
    (∀ (h : 𝒵 → ℝ), Measurable h → MemLp (fun ω ↦ h (M.Z ω)) 2 P →
      ∫ ω, h (M.Z ω) * f ω ∂P = 0) := by
  refine ⟨fun hall h hhm hhL2 ↦ ?_, fun hall a ham haL2 _ ↦ hall a ham haL2⟩
  let c := ∫ ω, h (M.Z ω) ∂P; let a : 𝒵 → ℝ := fun z ↦ h z - c
  have ha0 : ∫ ω, a (M.Z ω) ∂P = 0 := by
    dsimp only [a]; rw [integral_sub (hhL2.integrable one_le_two) (integrable_const c),
      integral_const, probReal_univ, one_smul, sub_self]
  have hsub : ∫ ω, a (M.Z ω) * f ω ∂P = ∫ ω, h (M.Z ω) * f ω ∂P - c * ∫ ω, f ω ∂P := by
    have heq : (fun ω ↦ a (M.Z ω) * f ω) = fun ω ↦ h (M.Z ω) * f ω - c * f ω := by
      ext ω; dsimp [a]; ring
    rw [heq, integral_sub (hprod_int hhm hhL2) (hf_int.const_mul c), integral_const_mul]
  have h0 := hall a (hhm.sub measurable_const) (hhL2.sub (memLp_const c)) ha0
  rw [hsub, hf0, mul_zero, sub_zero] at h0; exact h0

private lemma mem_orth_dirSubmodule_iff {d r : Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hrL2 : MemLp r 2 P) (hdr : ∀ ω, d ω = c * r ω)
    (hrZ : ∀ {h : 𝒵 → ℝ}, Measurable h → MemLp (fun ω ↦ h (M.Z ω)) 2 P →
      MemLp (fun ω ↦ d ω * h (M.Z ω)) 2 P)
    (mk : ∀ (B : 𝒵 → ℝ), Measurable B → MemLp (fun ω ↦ B (M.Z ω)) 2 P → Lp ℝ 2 P)
    (hae : ∀ {B : 𝒵 → ℝ} (hm : Measurable B) (hL2 : MemLp (fun ω ↦ B (M.Z ω)) 2 P),
      (mk B hm hL2 : Ω → ℝ) =ᵐ[P] fun ω ↦ d ω * B (M.Z ω))
    (b : Lp ℝ 2 P) :
    b ∈ (dirSubmodule M d mk hae)ᗮ ↔
      P[fun ω ↦ r ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
  rw [Submodule.mem_orthogonal]
  have hprod_int : ∀ {h : 𝒵 → ℝ}, Measurable h → MemLp (fun ω ↦ h (M.Z ω)) 2 P →
      Integrable (fun ω ↦ h (M.Z ω) * (r ω * b ω)) P := by
    intro h hhm hhL2
    have heq : (fun ω ↦ h (M.Z ω) * (r ω * b ω)) =
        fun ω ↦ c⁻¹ * ((d ω * h (M.Z ω)) * b ω) := by ext ω; rw [hdr ω]; field_simp [hc]
    rw [heq]; exact ((hrZ hhm hhL2).integrable_mul (Lp.memLp b)).const_mul c⁻¹
  have h1 : (∀ u ∈ dirSubmodule M d mk hae, ⟪u, b⟫_ℝ = 0) ↔
      ∀ (B : 𝒵 → ℝ), Measurable B → MemLp (fun ω ↦ B (M.Z ω)) 2 P →
        ∫ ω, B (M.Z ω) * (r ω * b ω) ∂P = 0 := by
    have hcongr (B : 𝒵 → ℝ) (hm : Measurable B) (hL2 : MemLp (fun ω ↦ B (M.Z ω)) 2 P) :
        (fun ω ↦ (mk B hm hL2) ω * b ω) =ᵐ[P] fun ω ↦ c * (B (M.Z ω) * (r ω * b ω)) := by
      filter_upwards [hae hm hL2] with ω hω; rw [hω, hdr ω]; ring
    constructor
    · intro h B hm hL2
      have hi := h (mk B hm hL2) ⟨B, hm, hL2, rfl⟩
      rw [inner_eq_integral_mul, integral_congr_ae (hcongr B hm hL2), integral_const_mul,
        mul_eq_zero] at hi
      exact hi.resolve_left hc
    · rintro h _ ⟨B, hm, hL2, rfl⟩
      rw [inner_eq_integral_mul, integral_congr_ae (hcongr B hm hL2), integral_const_mul,
        h B hm hL2, mul_zero]
  rw [h1]
  exact condExp_comap_Z_ae_eq_zero_iff M (hrL2.integrable_mul (Lp.memLp b)) hprod_int

private lemma inner_scoreSigma_eq {s : Lp ℝ 2 P} {σ : ℝ} {e1 e2 : Ω → ℝ}
    (hs : (s : Ω → ℝ) =ᵐ[P] fun ω ↦
      -σ⁻¹ + (σ⁻¹ * (1 - M.ρ ^ 2)⁻¹) * e1 ω ^ 2 -
        σ⁻¹ * (M.ρ / (1 - M.ρ ^ 2)) * (e1 ω * e2 ω))
    (hqL2 : MemLp (fun ω ↦ e1 ω ^ 2 - M.ρ * e1 ω * e2 ω) 2 P)
    {b : Lp ℝ 2 P} (hb0 : ∫ ω, b ω ∂P = 0) :
    ⟪s, b⟫_ℝ = σ⁻¹ * (1 - M.ρ ^ 2)⁻¹ * ∫ ω, (e1 ω ^ 2 - M.ρ * e1 ω * e2 ω) * b ω ∂P := by
  rw [inner_eq_integral_mul]
  have hcongr : (fun ω ↦ s ω * b ω) =ᵐ[P] fun ω ↦
      σ⁻¹ * (1 - M.ρ ^ 2)⁻¹ * ((e1 ω ^ 2 - M.ρ * e1 ω * e2 ω) * b ω) - σ⁻¹ * b ω := by
    filter_upwards [hs] with ω hω; rw [hω]; ring
  rw [integral_congr_ae hcongr,
    integral_sub (f := fun ω ↦ σ⁻¹ * (1 - M.ρ ^ 2)⁻¹ * ((e1 ω ^ 2 - M.ρ * e1 ω * e2 ω) * b ω))
      ((hqL2.integrable_mul (Lp.memLp b)).const_mul _)
      (((Lp.memLp b).integrable one_le_two).const_mul _),
    integral_const_mul, integral_const_mul, hb0, mul_zero, sub_zero]

/-- Characterization of the orthogonal complement $\Lambda^\perp$ inside $\mathcal{H} = L^2_0(P)$
(Proposition 2, `prop:ortho-comp`). -/
theorem mem_orthogonal_nuisanceTangentSpace_iff {b : Lp ℝ 2 P} (hb : b ∈ zeroMeanL2 P) :
    b ∈ (nuisanceTangentSpace M)ᗮ ↔
      (∫ ω, (M.stdEpsX ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) * b ω ∂P = 0) ∧
      (∫ ω, (M.stdEpsY ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) * b ω ∂P = 0) ∧
      (P[fun ω ↦ M.stdEpsX ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0) ∧
      (P[fun ω ↦ M.stdEpsY ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0) ∧
      (P[fun ω ↦ b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0) := by
  have hb_int : Integrable (fun ω ↦ b ω) P := (Lp.memLp b).integrable one_le_two
  have hb0 : ∫ ω, b ω ∂P = 0 := mem_zeroMeanL2_iff.mp hb
  have hqX : MemLp (fun ω ↦ M.stdEpsX ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) 2 P :=
    (funext fun _ ↦ by ring : (fun ω ↦ M.stdEpsX ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) =
      fun ω ↦ 0 + 1 * M.stdEpsX ω ^ 2 + (-M.ρ) * (M.stdEpsX ω * M.stdEpsY ω) +
        0 * M.stdEpsY ω ^ 2) ▸ memLp_stdErr_quad M 0 1 (-M.ρ) 0
  have hqY : MemLp (fun ω ↦ M.stdEpsY ω ^ 2 - M.ρ * M.stdEpsY ω * M.stdEpsX ω) 2 P :=
    (funext fun _ ↦ by ring : (fun ω ↦ M.stdEpsY ω ^ 2 - M.ρ * M.stdEpsY ω * M.stdEpsX ω) =
      fun ω ↦ 0 + 0 * M.stdEpsX ω ^ 2 + (-M.ρ) * (M.stdEpsX ω * M.stdEpsY ω) +
        1 * M.stdEpsY ω ^ 2) ▸ memLp_stdErr_quad M 0 0 (-M.ρ) 1
  have h_inner_sX : ⟪scoreSigmaXLp M, b⟫_ℝ = M.σx⁻¹ * (1 - M.ρ ^ 2)⁻¹ *
      ∫ ω, (M.stdEpsX ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) * b ω ∂P :=
    inner_scoreSigma_eq M (by
      filter_upwards [scoreSigmaXLp_ae_eq M] with ω hω
      rw [hω, scoreSigmaX_eq_stdErr M]; ring) hqX hb0
  have h_inner_sY : ⟪scoreSigmaYLp M, b⟫_ℝ = M.σy⁻¹ * (1 - M.ρ ^ 2)⁻¹ *
      ∫ ω, (M.stdEpsY ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) * b ω ∂P := by
    have h := inner_scoreSigma_eq M (s := scoreSigmaYLp M) (σ := M.σy)
      (e1 := M.stdEpsY) (e2 := M.stdEpsX) (by
        filter_upwards [scoreSigmaYLp_ae_eq M] with ω hω
        rw [hω, scoreSigmaY_eq_stdErr M]; ring) hqY hb0
    rw [h]; congr 2; ext ω; ring
  have h5_iff : b ∈ (nuisanceTangentFZ M)ᗮ ↔
      P[fun ω ↦ b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
    rw [Submodule.mem_orthogonal]
    have h1 : (∀ u ∈ nuisanceTangentFZ M, ⟪u, b⟫_ℝ = 0) ↔
        ∀ (a : 𝒵 → ℝ), Measurable a → MemLp (fun ω ↦ a (M.Z ω)) 2 P →
          ∫ ω, a (M.Z ω) ∂P = 0 → ∫ ω, a (M.Z ω) * b ω ∂P = 0 := by
      have hcongr (a : 𝒵 → ℝ) (ham : Measurable a) (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P) :
          (fun ω ↦ (scoreFZLp M a ham haL2) ω * b ω) =ᵐ[P] fun ω ↦ a (M.Z ω) * b ω := by
        filter_upwards [scoreFZLp_ae_eq M ham haL2] with ω hω; rw [hω]
      refine ⟨fun h a ham haL2 ha0 ↦ ?_, fun h u hu ↦ ?_⟩
      · have hi := h (scoreFZLp M a ham haL2)
          ((mem_nuisanceTangentFZ_iff M).mpr ⟨a, ham, haL2, ha0, rfl⟩)
        rwa [inner_eq_integral_mul, integral_congr_ae (hcongr a ham haL2)] at hi
      · obtain ⟨a, ham, haL2, ha0, rfl⟩ := (mem_nuisanceTangentFZ_iff M).mp hu
        rw [inner_eq_integral_mul, integral_congr_ae (hcongr a ham haL2)]; exact h a ham haL2 ha0
    rw [h1, forall_zeroMean_Z_iff_forall_Z M hb_int hb0
        (fun _ hhL2 ↦ hhL2.integrable_mul (Lp.memLp b)),
      condExp_comap_Z_ae_eq_zero_iff M hb_int (fun _ hhL2 ↦ hhL2.integrable_mul (Lp.memLp b))]
  have h4_iff : b ∈ (nuisanceTangentMyOrth M)ᗮ ↔
      P[fun ω ↦ M.stdEpsY ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 :=
    mem_orth_dirSubmodule_iff M (inv_ne_zero M.σy_ne_zero) M.memLp_stdEpsY (fun _ ↦ rfl)
      (fun {h} hhm hhL2 ↦ by
        rw [show (fun ω ↦ M.σy⁻¹ * M.stdEpsY ω * h (M.Z ω)) =
            fun ω ↦ (0 * M.stdEpsX ω + M.σy⁻¹ * M.stdEpsY ω) * h (M.Z ω) from by ext ω; ring]
        exact memLp_stdErr_lin_mul_comp_Z M 0 M.σy⁻¹ hhm hhL2)
      (scoreMyOrthLp M) (scoreMyOrthLp_ae_eq_stdErr M) b
  have h3_iff : b ∈ (nuisanceTangentMx M)ᗮ ↔
      P[fun ω ↦ (M.stdEpsX ω - M.ρ * M.stdEpsY ω) * b ω |
          MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 :=
    mem_orth_dirSubmodule_iff M
      (mul_ne_zero (inv_ne_zero M.one_sub_ρ_sq_ne_zero) (inv_ne_zero M.σx_ne_zero))
      (M.memLp_stdEpsX.sub (M.memLp_stdEpsY.const_mul M.ρ))
      (fun ω ↦ by simp only [Pi.sub_apply]; ring)
      (fun hhm hhL2 ↦ memLp_stdErr_lin_mul_comp_Z M _ _ hhm hhL2)
      (scoreMxLp M) (scoreMxLp_ae_eq_stdErr M) b
  rw [nuisanceTangentSpace_eq_ortho_sup M, mem_orthogonal_sup_iff, mem_orthogonal_sup_iff,
    mem_orthogonal_sup_iff, mem_orthogonal_sup_iff]
  have h1_iff : b ∈ (nuisanceTangentSigmaX M)ᗮ ↔
      ∫ ω, (M.stdEpsX ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) * b ω ∂P = 0 := by
    rw [nuisanceTangentSigmaX, Submodule.mem_orthogonal_singleton_iff_inner_right,
      h_inner_sX, mul_eq_zero]
    simp [M.σx_ne_zero, M.one_sub_ρ_sq_ne_zero]
  have h2_iff : b ∈ (nuisanceTangentSigmaYOrth M)ᗮ ↔
      ⟪scoreSigmaYLp M, b⟫_ℝ +
        (M.σx / M.σy * (M.ρ ^ 2 / (2 - M.ρ ^ 2))) * ⟪scoreSigmaXLp M, b⟫_ℝ = 0 := by
    rw [nuisanceTangentSigmaYOrth, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [scoreSigmaYOrthLp]; rw [inner_add_left, real_inner_smul_left]
  rw [h1_iff, h2_iff, h3_iff, h4_iff, h5_iff]
  have hce_lin : P[fun ω ↦ (M.stdEpsX ω - M.ρ * M.stdEpsY ω) * b ω |
        MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P]
      P[fun ω ↦ M.stdEpsX ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] -
        M.ρ • P[fun ω ↦ M.stdEpsY ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] := by
    rw [show (fun ω ↦ (M.stdEpsX ω - M.ρ * M.stdEpsY ω) * b ω) =
        (fun ω ↦ M.stdEpsX ω * b ω) - M.ρ • (fun ω ↦ M.stdEpsY ω * b ω) from by
      ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    filter_upwards [condExp_sub (f := fun ω ↦ M.stdEpsX ω * b ω)
        (g := M.ρ • fun ω ↦ M.stdEpsY ω * b ω)
        (M.memLp_stdEpsX.integrable_mul (Lp.memLp b))
        ((M.memLp_stdEpsY.integrable_mul (Lp.memLp b)).const_mul M.ρ)
        (MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›),
      condExp_smul (μ := P) M.ρ (fun ω ↦ M.stdEpsY ω * b ω)
        (MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›)] with ω h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have h2' : ∫ ω, (M.stdEpsY ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) * b ω ∂P = 0 := by
      rw [h_inner_sX, h1, mul_zero, mul_zero, add_zero, h_inner_sY, mul_eq_zero] at h2
      exact h2.resolve_left
        (mul_ne_zero (inv_ne_zero M.σy_ne_zero) (inv_ne_zero M.one_sub_ρ_sq_ne_zero))
    have h3' :
        P[fun ω ↦ M.stdEpsX ω * b ω | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
      filter_upwards [hce_lin, h3, h4] with ω hl h3ω h4ω
      change P[fun ω ↦ M.stdEpsY ω * b ω | _] ω = 0 at h4ω; change _ = 0 at h3ω
      rw [hl, Pi.sub_apply, Pi.smul_apply, h4ω, smul_zero, sub_zero] at h3ω; exact h3ω
    exact ⟨h1, h2', h3', h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h2' : ⟪scoreSigmaYLp M, b⟫_ℝ +
        (M.σx / M.σy * (M.ρ ^ 2 / (2 - M.ρ ^ 2))) * ⟪scoreSigmaXLp M, b⟫_ℝ = 0 := by
      rw [h_inner_sX, h_inner_sY, h1, h2]; ring
    have h3' : P[fun ω ↦ (M.stdEpsX ω - M.ρ * M.stdEpsY ω) * b ω |
        MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
      filter_upwards [hce_lin, h3, h4] with ω hl h3ω h4ω
      change P[fun ω ↦ M.stdEpsX ω * b ω | _] ω = 0 at h3ω
      change P[fun ω ↦ M.stdEpsY ω * b ω | _] ω = 0 at h4ω
      change _ = 0; rw [hl, Pi.sub_apply, Pi.smul_apply, h3ω, h4ω, smul_zero, sub_zero]
    exact ⟨⟨⟨⟨h1, h2'⟩, h3'⟩, h4⟩, h5⟩

end OrthogonalDecomposition

section EfficientScoreAndInfluence

variable {𝒵 : Type*}

/-- Explicit efficient score function $S_{\mathrm{eff}}(x, y, \mathbf{z})$ of equation
\eqref{eq:seff} (Proposition 3, `prop:eif`). -/
@[expose] noncomputable def efficientScoreFormula (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  -(2 * (1 - ρ ^ 2) ^ 2)⁻¹ *
    (ρ * ((x - mx z) / σx) ^ 2 - 2 * ((x - mx z) / σx) * ((y - my z) / σy) +
      ρ * ((y - my z) / σy) ^ 2)

@[simp] theorem efficientScoreFormula_apply (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ) (x y : ℝ) (z : 𝒵) :
    efficientScoreFormula ρ σx σy mx my x y z = -(2 * (1 - ρ ^ 2) ^ 2)⁻¹ *
      (ρ * ((x - mx z) / σx) ^ 2 - 2 * ((x - mx z) / σx) * ((y - my z) / σy) +
        ρ * ((y - my z) / σy) ^ 2) := rfl

/-- Explicit efficient influence function $\phi_{\mathrm{eff}}(x, y, \mathbf{z})$ of equation
\eqref{eq:eif} (Proposition 3, `prop:eif`). -/
@[expose] noncomputable def efficientInfluenceFormula (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  -(2 : ℝ)⁻¹ *
    (ρ * ((x - mx z) / σx) ^ 2 - 2 * ((x - mx z) / σx) * ((y - my z) / σy) +
      ρ * ((y - my z) / σy) ^ 2)

@[simp] theorem efficientInfluenceFormula_apply (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) :
    efficientInfluenceFormula ρ σx σy mx my x y z = -(2 : ℝ)⁻¹ *
      (ρ * ((x - mx z) / σx) ^ 2 - 2 * ((x - mx z) / σx) * ((y - my z) / σy) +
        ρ * ((y - my z) / σy) ^ 2) := rfl

/-- Semiparametric efficiency bound $(1 - \rho^2)^2$ for estimating $\rho$ under GANM
(Proposition 3, `prop:eif`). -/
@[expose] noncomputable def semiparametricEfficiencyBound (ρ : ℝ) : ℝ := (1 - ρ ^ 2) ^ 2

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)

private lemma efficientScoreFormula_eq_stdErr (ω : Ω) :
    efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      0 + (-(2 * (1 - M.ρ ^ 2) ^ 2)⁻¹ * M.ρ) * M.stdEpsX ω ^ 2 +
        (2 * (2 * (1 - M.ρ ^ 2) ^ 2)⁻¹) * (M.stdEpsX ω * M.stdEpsY ω) +
        (-(2 * (1 - M.ρ ^ 2) ^ 2)⁻¹ * M.ρ) * M.stdEpsY ω ^ 2 := by
  dsimp only [efficientScoreFormula]
  rw [← M.epsX_apply ω, ← M.epsY_apply ω, ← M.stdEpsX_apply ω, ← M.stdEpsY_apply ω]; ring

private lemma efficientInfluenceFormula_eq_stdErr (ω : Ω) :
    efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      0 + (-(2 : ℝ)⁻¹ * M.ρ) * M.stdEpsX ω ^ 2 +
        (2 * (2 : ℝ)⁻¹) * (M.stdEpsX ω * M.stdEpsY ω) +
        (-(2 : ℝ)⁻¹ * M.ρ) * M.stdEpsY ω ^ 2 := by
  dsimp only [efficientInfluenceFormula]
  rw [← M.epsX_apply ω, ← M.epsY_apply ω, ← M.stdEpsX_apply ω, ← M.stdEpsY_apply ω]; ring

/-- Square-integrability of `efficientScoreFormula` under `GANMModel`. -/
theorem memLp_efficientScoreFormula :
    MemLp (fun ω ↦ efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω))
      2 P := by
  simp_rw [efficientScoreFormula_eq_stdErr M]; exact memLp_stdErr_quad M _ _ _ _

/-- The efficient score element `efficientScoreLp M` in $L^2(P)$. -/
noncomputable def efficientScoreLp : Lp ℝ 2 P := (memLp_efficientScoreFormula M).toLp _

/-- Almost-everywhere pointwise representation of `efficientScoreLp M`. -/
lemma efficientScoreLp_ae_eq : (efficientScoreLp M : Ω → ℝ) =ᵐ[P]
    fun ω ↦ efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_efficientScoreFormula M).coeFn_toLp

/-- Zero expectation of `efficientScoreFormula` under `GANMModel`. -/
theorem integral_efficientScoreFormula :
    ∫ ω, efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  simp_rw [efficientScoreFormula_eq_stdErr M]; rw [integral_stdErr_quad]; ring

/-- `efficientScoreLp M` lies in `zeroMeanL2 P`. -/
theorem efficientScoreLp_mem_zeroMeanL2 : efficientScoreLp M ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_efficientScoreFormula M) (integral_efficientScoreFormula M)

private lemma condExp_stdErr_odd3_eq_zero (c10 c01 c30 c21 c12 c03 : ℝ) {f : Ω → ℝ}
    (hcongr : f =ᵐ[P] fun ω ↦ c10 * M.stdEpsX ω + c01 * M.stdEpsY ω +
      c30 * M.stdEpsX ω ^ 3 + c21 * (M.stdEpsX ω ^ 2 * M.stdEpsY ω) +
      c12 * (M.stdEpsX ω * M.stdEpsY ω ^ 2) + c03 * M.stdEpsY ω ^ 3) :
    P[f | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P] 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ c10 * p.1 + c01 * p.2 + c30 * p.1 ^ 3 +
    c21 * (p.1 ^ 2 * p.2) + c12 * (p.1 * p.2 ^ 2) + c03 * p.2 ^ 3
  have hce1 := condExp_congr_ae (μ := P)
    (m := MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›) hcongr
  have hce2 := M.condExp_comp_stdErr_ae_eq (g := g) (by dsimp only [g]; fun_prop)
    (bivOdd3_spec M.ρ_mem_Icc c10 c01 c30 c21 c12 c03).1
  have hg0 : ∫ p : ℝ × ℝ, g p ∂(bivariateStdGaussian M.ρ) = 0 :=
    (bivOdd3_spec M.ρ_mem_Icc c10 c01 c30 c21 c12 c03).2
  filter_upwards [hce1, hce2] with ω h1 h2; rw [h1, h2, hg0]; rfl

/-- `efficientScoreLp M` is orthogonal to the nuisance tangent space $\Lambda$
(Proposition 3, `prop:eif`). -/
theorem efficientScoreLp_mem_orthogonal :
    efficientScoreLp M ∈ (nuisanceTangentSpace M)ᗮ := by
  rw [mem_orthogonal_nuisanceTangentSpace_iff M (efficientScoreLp_mem_zeroMeanL2 M)]
  let c := -(2 * (1 - M.ρ ^ 2) ^ 2)⁻¹
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcongr : (fun ω ↦ (M.stdEpsX ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) *
        (efficientScoreLp M) ω) =ᵐ[P] fun ω ↦ 0 + 0 * M.stdEpsX ω ^ 2 +
        0 * (M.stdEpsX ω * M.stdEpsY ω) + 0 * M.stdEpsY ω ^ 2 + (c * M.ρ) * M.stdEpsX ω ^ 4 +
        (-c * (2 + M.ρ ^ 2)) * (M.stdEpsX ω ^ 3 * M.stdEpsY ω) +
        (3 * c * M.ρ) * (M.stdEpsX ω ^ 2 * M.stdEpsY ω ^ 2) +
        (-c * M.ρ ^ 2) * (M.stdEpsX ω * M.stdEpsY ω ^ 3) + 0 * M.stdEpsY ω ^ 4 := by
      filter_upwards [efficientScoreLp_ae_eq M] with ω hω
      rw [hω, efficientScoreFormula_eq_stdErr M]; dsimp only [c]; ring
    rw [integral_congr_ae hcongr, integral_stdErr_even4]; ring
  · have hcongr : (fun ω ↦ (M.stdEpsY ω ^ 2 - M.ρ * M.stdEpsX ω * M.stdEpsY ω) *
        (efficientScoreLp M) ω) =ᵐ[P] fun ω ↦ 0 + 0 * M.stdEpsX ω ^ 2 +
        0 * (M.stdEpsX ω * M.stdEpsY ω) + 0 * M.stdEpsY ω ^ 2 + 0 * M.stdEpsX ω ^ 4 +
        (-c * M.ρ ^ 2) * (M.stdEpsX ω ^ 3 * M.stdEpsY ω) +
        (3 * c * M.ρ) * (M.stdEpsX ω ^ 2 * M.stdEpsY ω ^ 2) +
        (-c * (2 + M.ρ ^ 2)) * (M.stdEpsX ω * M.stdEpsY ω ^ 3) +
        (c * M.ρ) * M.stdEpsY ω ^ 4 := by
      filter_upwards [efficientScoreLp_ae_eq M] with ω hω
      rw [hω, efficientScoreFormula_eq_stdErr M]; dsimp only [c]; ring
    rw [integral_congr_ae hcongr, integral_stdErr_even4]; ring
  · refine condExp_stdErr_odd3_eq_zero M 0 0 (c * M.ρ) (-2 * c) (c * M.ρ) 0 ?_
    filter_upwards [efficientScoreLp_ae_eq M] with ω hω
    rw [hω, efficientScoreFormula_eq_stdErr M]; dsimp only [c]; ring
  · refine condExp_stdErr_odd3_eq_zero M 0 0 0 (c * M.ρ) (-2 * c) (c * M.ρ) ?_
    filter_upwards [efficientScoreLp_ae_eq M] with ω hω
    rw [hω, efficientScoreFormula_eq_stdErr M]; dsimp only [c]; ring
  · let g : ℝ × ℝ → ℝ := fun p ↦ 0 + (c * M.ρ) * p.1 ^ 2 + (-2 * c) * (p.1 * p.2) +
      (c * M.ρ) * p.2 ^ 2
    have hcongr : (fun ω ↦ (efficientScoreLp M) ω) =ᵐ[P]
        fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) := by
      filter_upwards [efficientScoreLp_ae_eq M] with ω hω
      rw [hω, efficientScoreFormula_eq_stdErr M]; dsimp only [g, c]; ring
    have hce1 := condExp_congr_ae (m := MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›) hcongr
    have hce2 := M.condExp_comp_stdErr_ae_eq (g := g) (by dsimp only [g]; fun_prop)
      (integrable_bivQuad M.ρ_mem_Icc 0 (c * M.ρ) (-2 * c) (c * M.ρ))
    have hg0 : ∫ p : ℝ × ℝ, g p ∂(bivariateStdGaussian M.ρ) = 0 := by
      dsimp only [g]; rw [integral_bivQuad M.ρ_mem_Icc]; ring
    filter_upwards [hce1, hce2] with ω h1 h2; rw [h1, h2, hg0]; rfl

/-- The residual $S_\rho - S_{\mathrm{eff}}$ lies in $\Lambda_1 + \Lambda_2 \le \Lambda$
(Proposition 3, `prop:eif`). -/
theorem scoreRhoLp_sub_efficientScoreLp_mem :
    scoreRhoLp M - efficientScoreLp M ∈ nuisanceTangentSpace M := by
  let ax := -(M.ρ * M.σx / (2 * (1 - M.ρ ^ 2)))
  let ay := -(M.ρ * M.σy / (2 * (1 - M.ρ ^ 2)))
  have heq : scoreRhoLp M - efficientScoreLp M =
      ax • scoreSigmaXLp M + ay • scoreSigmaYLp M := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (scoreRhoLp M) (efficientScoreLp M),
      Lp.coeFn_add (ax • scoreSigmaXLp M) (ay • scoreSigmaYLp M),
      Lp.coeFn_smul ax (scoreSigmaXLp M), Lp.coeFn_smul ay (scoreSigmaYLp M),
      scoreRhoLp_ae_eq M, efficientScoreLp_ae_eq M,
      scoreSigmaXLp_ae_eq M, scoreSigmaYLp_ae_eq M] with ω hsub hadd hs1 hs2 hr he hx hy
    rw [hsub, Pi.sub_apply, hr, he, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hx, hy, scoreRho_eq_stdErr M, efficientScoreFormula_eq_stdErr M,
      scoreSigmaX_eq_stdErr M, scoreSigmaY_eq_stdErr M]
    dsimp only [ax, ay]; field_simp [M.σx_ne_zero, M.σy_ne_zero, M.one_sub_ρ_sq_ne_zero]; ring
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))))
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))))

/-- `efficientScoreLp M` coincides with the semiparametric efficient score projection
`efficientScore (nuisanceTangentSpace M) (fun _ : Fin 1 ↦ scoreRhoLp M) 0` (Prop. 3). -/
theorem efficientScoreLp_eq_starProjection [(nuisanceTangentSpace M).HasOrthogonalProjection] :
    efficientScoreLp M =
      efficientScore (nuisanceTangentSpace M) (fun _ : Fin 1 ↦ scoreRhoLp M) 0 := by
  have hproj : (nuisanceTangentSpace M).starProjection (scoreRhoLp M) =
      scoreRhoLp M - efficientScoreLp M :=
    Submodule.eq_starProjection_of_mem_orthogonal' (scoreRhoLp_sub_efficientScoreLp_mem M)
      (efficientScoreLp_mem_orthogonal M) (sub_add_cancel (scoreRhoLp M) (efficientScoreLp M)).symm
  rw [efficientScore_apply, hproj, sub_sub_cancel]

/-- Efficient Fisher information $E[S_{\mathrm{eff}}^2] = (1 - \rho^2)^{-2}$
(Proposition 3, `prop:eif`). -/
theorem integral_efficientScoreFormula_sq :
    ∫ ω, (efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) ^ 2 ∂P =
      (1 - M.ρ ^ 2)⁻¹ ^ 2 := by
  let c := -(2 * (1 - M.ρ ^ 2) ^ 2)⁻¹
  have heq : (fun ω ↦
      (efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) ^ 2) =
      fun ω ↦ 0 + 0 * M.stdEpsX ω ^ 2 + 0 * (M.stdEpsX ω * M.stdEpsY ω) +
        0 * M.stdEpsY ω ^ 2 + (c ^ 2 * M.ρ ^ 2) * M.stdEpsX ω ^ 4 +
        (-4 * c ^ 2 * M.ρ) * (M.stdEpsX ω ^ 3 * M.stdEpsY ω) +
        (c ^ 2 * (4 + 2 * M.ρ ^ 2)) * (M.stdEpsX ω ^ 2 * M.stdEpsY ω ^ 2) +
        (-4 * c ^ 2 * M.ρ) * (M.stdEpsX ω * M.stdEpsY ω ^ 3) +
        (c ^ 2 * M.ρ ^ 2) * M.stdEpsY ω ^ 4 := by
    ext ω; rw [efficientScoreFormula_eq_stdErr M]; dsimp only [c]; ring
  rw [heq, integral_stdErr_even4]; dsimp only [c]; field_simp [M.one_sub_ρ_sq_ne_zero]; ring

/-- Reciprocal efficient Fisher information $E[S_{\mathrm{eff}}^2]^{-1} = (1 - \rho^2)^2$ equals
`semiparametricEfficiencyBound M.ρ` (Proposition 3, `prop:eif`). -/
theorem inv_integral_efficientScoreFormula_sq :
    (∫ ω, (efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) ^ 2 ∂P)⁻¹ =
      semiparametricEfficiencyBound M.ρ := by
  rw [integral_efficientScoreFormula_sq M, semiparametricEfficiencyBound]
  field_simp [M.one_sub_ρ_sq_ne_zero]

/-- Square-integrability of `efficientInfluenceFormula` under `GANMModel`. -/
theorem memLp_efficientInfluenceFormula :
    MemLp (fun ω ↦ efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω))
      2 P := by
  simp_rw [efficientInfluenceFormula_eq_stdErr M]; exact memLp_stdErr_quad M _ _ _ _

/-- The efficient influence function element `efficientInfluenceLp M` in $L^2(P)$. -/
noncomputable def efficientInfluenceLp : Lp ℝ 2 P := (memLp_efficientInfluenceFormula M).toLp _

/-- Almost-everywhere pointwise representation of `efficientInfluenceLp M`. -/
lemma efficientInfluenceLp_ae_eq : (efficientInfluenceLp M : Ω → ℝ) =ᵐ[P]
    fun ω ↦ efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_efficientInfluenceFormula M).coeFn_toLp

private lemma efficientInfluenceFormula_eq_mul (ω : Ω) :
    efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      (1 - M.ρ ^ 2) ^ 2 *
        efficientScoreFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) := by
  dsimp only [efficientInfluenceFormula, efficientScoreFormula]
  field_simp [M.one_sub_ρ_sq_ne_zero]

/-- Zero expectation of `efficientInfluenceFormula` under `GANMModel`. -/
theorem integral_efficientInfluenceFormula :
    ∫ ω, efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) ∂P = 0 := by
  simp_rw [efficientInfluenceFormula_eq_mul M]
  rw [integral_const_mul, integral_efficientScoreFormula M, mul_zero]

/-- `efficientInfluenceLp M` lies in `zeroMeanL2 P`. -/
theorem efficientInfluenceLp_mem_zeroMeanL2 : efficientInfluenceLp M ∈ zeroMeanL2 P :=
  toLp_mem_zeroMeanL2 (memLp_efficientInfluenceFormula M) (integral_efficientInfluenceFormula M)

/-- Variance $E[\phi_{\mathrm{eff}}^2] = (1 - \rho^2)^2$ equals `semiparametricEfficiencyBound M.ρ`
(Proposition 3, `prop:eif`). -/
theorem integral_efficientInfluenceFormula_sq :
    ∫ ω, (efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω)) ^ 2 ∂P =
      semiparametricEfficiencyBound M.ρ := by
  simp_rw [efficientInfluenceFormula_eq_mul M, mul_pow]
  rw [integral_const_mul, integral_efficientScoreFormula_sq M, semiparametricEfficiencyBound]
  field_simp [M.one_sub_ρ_sq_ne_zero]

end EfficientScoreAndInfluence

section EfficientEstimatingEquation

variable {ι 𝒵 : Type*}

/-- Closed-form solution \eqref{eq:rho-hat-ee} to the sample efficient estimating equation
$\sum_{i \in s} S_{\mathrm{eff}}(X_i, Y_i, \mathbf{Z}_i) = 0$ of equation \eqref{eq:est-eq}
(Section 3.4, `sec:eff-ee`). -/
theorem efficientEstimatingEq_iff_rho_eq (s : Finset ι) (X Y : ι → ℝ) (Z : ι → 𝒵)
    (mx my : 𝒵 → ℝ) {ρ σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hss : 0 < ∑ i ∈ s, (X i - mx (Z i)) ^ 2 + ∑ i ∈ s, (Y i - my (Z i)) ^ 2) :
    (∑ i ∈ s, efficientScoreFormula ρ σx σy mx my (X i) (Y i) (Z i) = 0) ↔
      ρ = (2 * σx * σy * ∑ i ∈ s, (X i - mx (Z i)) * (Y i - my (Z i))) /
        (σy ^ 2 * ∑ i ∈ s, (X i - mx (Z i)) ^ 2 + σx ^ 2 * ∑ i ∈ s, (Y i - my (Z i)) ^ 2) := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by have := hρ.1; have := hρ.2; nlinarith
  have hc_ne : -(2 * (1 - ρ ^ 2) ^ 2)⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1ρ)))
  have hSx_nn : 0 ≤ ∑ i ∈ s, (X i - mx (Z i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy_nn : 0 ≤ ∑ i ∈ s, (Y i - my (Z i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdenom_pos :
      0 < σy ^ 2 * ∑ i ∈ s, (X i - mx (Z i)) ^ 2 + σx ^ 2 * ∑ i ∈ s, (Y i - my (Z i)) ^ 2 := by
    rcases hSx_nn.eq_or_lt with h0 | hpos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg σy) hSx_nn)
        (mul_pos (sq_pos_of_pos hσx) (by linarith))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hσy) hpos)
        (mul_nonneg (sq_nonneg σx) hSy_nn)
  have hsum_id :
      (∑ i ∈ s, efficientScoreFormula ρ σx σy mx my (X i) (Y i) (Z i)) =
        (-(2 * (1 - ρ ^ 2) ^ 2)⁻¹ * (σx ^ 2 * σy ^ 2)⁻¹) *
          (ρ * (σy ^ 2 * ∑ i ∈ s, (X i - mx (Z i)) ^ 2 +
            σx ^ 2 * ∑ i ∈ s, (Y i - my (Z i)) ^ 2) -
            2 * σx * σy * ∑ i ∈ s, (X i - mx (Z i)) * (Y i - my (Z i))) := by
    have hterm : ∀ i ∈ s, efficientScoreFormula ρ σx σy mx my (X i) (Y i) (Z i) =
        (-(2 * (1 - ρ ^ 2) ^ 2)⁻¹ * (σx ^ 2 * σy ^ 2)⁻¹) *
          (ρ * (σy ^ 2 * (X i - mx (Z i)) ^ 2 + σx ^ 2 * (Y i - my (Z i)) ^ 2) -
            2 * σx * σy * ((X i - mx (Z i)) * (Y i - my (Z i)))) := by
      intro i _; dsimp only [efficientScoreFormula]; field_simp [hσx.ne', hσy.ne']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_id, mul_eq_zero, or_iff_right (mul_ne_zero hc_ne
    (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hσx.ne') (pow_ne_zero 2 hσy.ne')))),
    sub_eq_zero, eq_div_iff hdenom_pos.ne']

/-- Plug-in coincidence of \eqref{eq:rho-hat-ee} with the sample residual Pearson correlation
\eqref{eq:rho-hat-pearson} when $\hat\sigma_x = (n^{-1}\sum \hat\epsilon_{xi}^2)^{1/2}$ and
$\hat\sigma_y = (n^{-1}\sum \hat\epsilon_{yi}^2)^{1/2}$ (Section 3.4, `sec:eff-ee`). -/
theorem plugInEfficientEstimator_eq_residualPearsonCorr (s : Finset ι) (X Y : ι → ℝ) (Z : ι → 𝒵)
    (mx my : 𝒵 → ℝ) {n : ℝ} (hn : 0 < n)
    (hSx : 0 < ∑ i ∈ s, (X i - mx (Z i)) ^ 2) (hSy : 0 < ∑ i ∈ s, (Y i - my (Z i)) ^ 2) :
    let Sx := ∑ i ∈ s, (X i - mx (Z i)) ^ 2
    let Sy := ∑ i ∈ s, (Y i - my (Z i)) ^ 2
    let Sxy := ∑ i ∈ s, (X i - mx (Z i)) * (Y i - my (Z i))
    let σxHat := Real.sqrt (n⁻¹ * Sx)
    let σyHat := Real.sqrt (n⁻¹ * Sy)
    (2 * σxHat * σyHat * Sxy) / (σyHat ^ 2 * Sx + σxHat ^ 2 * Sy) =
      Sxy / (Real.sqrt Sx * Real.sqrt Sy) := by
  intro Sx Sy Sxy σxHat σyHat
  have hσxy : σxHat * σyHat = n⁻¹ * (Real.sqrt Sx * Real.sqrt Sy) := by
    dsimp only [σxHat, σyHat]
    rw [Real.sqrt_mul (by positivity) Sx, Real.sqrt_mul (by positivity) Sy, mul_mul_mul_comm,
      Real.mul_self_sqrt (by positivity)]
  have hden : (Real.sqrt (n⁻¹ * Sy)) ^ 2 * Sx + (Real.sqrt (n⁻¹ * Sx)) ^ 2 * Sy =
      2 * n⁻¹ * (Real.sqrt Sx) ^ 2 * (Real.sqrt Sy) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by exact hSx.le), Real.sq_sqrt (by exact hSy.le)]; ring
  rw [mul_assoc 2 σxHat, mul_assoc 2 _ Sxy, hσxy, show σyHat ^ 2 * Sx + σxHat ^ 2 * Sy =
    2 * n⁻¹ * (Real.sqrt Sx) ^ 2 * (Real.sqrt Sy) ^ 2 from hden]
  field_simp [hn.ne', (Real.sqrt_ne_zero'.mpr hSx), (Real.sqrt_ne_zero'.mpr hSy)]

end EfficientEstimatingEquation

end Papers.arxiv_2606_01011
