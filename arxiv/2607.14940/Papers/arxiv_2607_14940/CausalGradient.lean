module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_14940.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Föllmer Comparison and Markovian Score Gradient of Mean Outcomes

Specialization of Föllmer's Boolean covariance estimate and the Föllmer--Dobrushin comparison
theorem to the sequential Ising transition kernel `stepProb`, together with exponential-family
score differentiation and the Markovian conditional-covariance decomposition of the directional
and coordinate derivatives of `meanOutcome` from Appendix D of Paschalidis, Daskalakis, and Shah
(`arXiv:2607.14940v1`).

## Main declarations

- `Papers.«arxiv-2607.14940».dobrushinResolvent_stepProb_row_sum_le`,
  `Papers.«arxiv-2607.14940».dobrushinResolvent_stepProb_col_sum_le`
- `Papers.«arxiv-2607.14940».follmer_covariance_stepProb`,
  `Papers.«arxiv-2607.14940».follmer_comparison_stepProb`,
  `Papers.«arxiv-2607.14940».follmer_comparison_stepProb_parent`
- `Papers.«arxiv-2607.14940».siteMeanSpin`, `Papers.«arxiv-2607.14940».stepStatBeta`,
  `Papers.«arxiv-2607.14940».stepStatXi`, `Papers.«arxiv-2607.14940».stepStatEta`,
  `Papers.«arxiv-2607.14940».stepStatAlpha`, `Papers.«arxiv-2607.14940».stepDirStat`,
  `Papers.«arxiv-2607.14940».stepCenteredScore`, `Papers.«arxiv-2607.14940».stepCondCov`,
  `Papers.«arxiv-2607.14940».condFutureMean`
- `Papers.«arxiv-2607.14940».hasDerivAt_stepProb_line`,
  `Papers.«arxiv-2607.14940».hasDerivAt_stepProb_convexComb`,
  `Papers.«arxiv-2607.14940».hasDerivAt_trajProb_line`,
  `Papers.«arxiv-2607.14940».hasDerivAt_trajProb_convexComb`,
  `Papers.«arxiv-2607.14940».hasDerivAt_meanOutcome_line`,
  `Papers.«arxiv-2607.14940».hasDerivAt_meanOutcome_convexComb`
- `Papers.«arxiv-2607.14940».deriv_meanOutcome_beta`,
  `Papers.«arxiv-2607.14940».deriv_meanOutcome_xi`,
  `Papers.«arxiv-2607.14940».deriv_meanOutcome_eta`,
  `Papers.«arxiv-2607.14940».deriv_meanOutcome_latent`

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

- Appendix D.1: `\label{lem:foll_cov_est}` (`follmer_covariance_stepProb`),
  `\label{lem:foll_comp_thm}` (`follmer_comparison_stepProb`,
  `follmer_comparison_stepProb_parent`).
- Appendix D.2: `\label{eq:ate_diff}` / `\label{eq:cov_fixed_s_1}` / `\label{eq:gradient_decomp}`
  (`hasDerivAt_stepProb_line`, `hasDerivAt_trajProb_line`, `hasDerivAt_meanOutcome_line`,
  `hasDerivAt_meanOutcome_convexComb`, `deriv_meanOutcome_beta`, `deriv_meanOutcome_xi`,
  `deriv_meanOutcome_eta`, `deriv_meanOutcome_latent`), `\label{eq:d_bound}`
  (`dobrushinResolvent_stepProb_row_sum_le`, `dobrushinResolvent_stepProb_col_sum_le`).
-/

public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 1. Föllmer covariance and comparison bounds for `stepProb` -/
section FollmerStepProb

private lemma xi_smul_isSymm {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ_symm : Γ.IsSymm)
    (xi : ℝ) : (xi • Γ).IsSymm := by ext i j; simp [hΓ_symm.apply i j]

private lemma xi_smul_diag_zero {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_diag : ∀ i, Γ i i = 0) (xi : ℝ) (i : Fin N) : (xi • Γ) i i = 0 := by simp [hΓ_diag i]

private lemma xi_smul_row_abs_sum_le {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) (xi : ℝ) (i : Fin N) :
    ∑ j : Fin N, |(xi • Γ) i j| ≤ |xi| := by
  calc ∑ j : Fin N, |(xi • Γ) i j|
      = |xi| * ∑ j : Fin N, |Γ i j| := by
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
    _ ≤ |xi| * matrixInfNorm Γ :=
        mul_le_mul_of_nonneg_left (row_abs_sum_le_matrixInfNorm Γ i) (abs_nonneg _)
    _ = |xi| := by rw [hΓ_inf, mul_one]

private lemma abs_tanh_sub_le_abs (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hd : ∀ u : ℝ, HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := fun u ↦ by
      have hdiv := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
      rw [show Real.sinh / Real.cosh = Real.tanh from
        funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at hdiv
      refine hdiv.congr_deriv ?_
      field_simp [(Real.cosh_pos u).ne']; linarith [Real.cosh_sq_sub_sinh_sq u]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun u ↦ (Real.cosh u)⁻¹ ^ 2) hlt
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) fun u _ ↦ hd u
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [abs_sub_comm, abs_sub_comm a b, show Real.tanh b - Real.tanh a =
        (Real.cosh c)⁻¹ ^ 2 * (b - a) by linarith, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (sub_pos.mpr hlt)]
    have hinv : (Real.cosh c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh c)
    exact mul_le_of_le_one_left (sub_pos.mpr hlt).le
      (pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos c).le) hinv)

/-- Row-sum bound on the Dobrushin resolvent of `stepProb` when `|θ.xi| < 1`. -/
theorem dobrushinResolvent_stepProb_row_sum_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) (i : Fin N) :
    ∑ k : Fin N, dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t xPrev)) i k ≤
      (1 - |θ.xi|)⁻¹ := by
  rw [stepProb_def]
  exact dobrushinResolvent_ising_row_sum_le (xi_smul_isSymm hΓ_symm θ.xi)
    (xi_smul_diag_zero hΓ_diag θ.xi) (extField θ z t xPrev) hξ
    (xi_smul_row_abs_sum_le hΓ_inf θ.xi) i

/-- Column-sum bound on the Dobrushin resolvent of `stepProb` when `|θ.xi| < 1`. -/
theorem dobrushinResolvent_stepProb_col_sum_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) (k : Fin N) :
    ∑ i : Fin N, dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t xPrev)) i k ≤
      (1 - |θ.xi|)⁻¹ := by
  rw [stepProb_def]
  exact dobrushinResolvent_ising_col_sum_le (xi_smul_isSymm hΓ_symm θ.xi)
    (xi_smul_diag_zero hΓ_diag θ.xi) (extField θ z t xPrev) hξ
    (xi_smul_row_abs_sum_le hΓ_inf θ.xi) k

/-- Föllmer covariance estimate specialized to `stepProb Γ θ z t xPrev` when `|θ.xi| < 1`. -/
theorem follmer_covariance_stepProb {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool)
    (f g : (Fin N → Bool) → ℝ) :
    |∑ x, stepProb Γ θ z t xPrev x * f x * g x -
        (∑ x, stepProb Γ θ z t xPrev x * f x) * (∑ x, stepProb Γ θ z t xPrev x * g x)| ≤
      (1 / 4 : ℝ) * ∑ i : Fin N, ∑ k : Fin N,
        finSiteOsc f i *
          dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t xPrev)) i k * finSiteOsc g k :=
  follmer_covariance_estimate (stepProb_isProbDist Γ θ z t xPrev)
    (stepProb_pos Γ θ z t xPrev) hξ (fun i ↦
      (dobrushinMatrix_stepProb_row_sum_le hΓ_symm hΓ_diag θ z t xPrev i).trans_eq
        (by rw [hΓ_inf, mul_one])) f g

/-- Föllmer--Dobrushin comparison inequality specialized to `μ = stepProb Γ θ z t y` and any
probability distribution `ν` on `Fin N → Bool` when `|θ.xi| < 1`. -/
theorem follmer_comparison_stepProb {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (t : Fin T) (y : Fin N → Bool)
    {ν : (Fin N → Bool) → ℝ} (hν : IsProbDist ν) (f : (Fin N → Bool) → ℝ) :
    |∑ x, stepProb Γ θ z t y x * f x - ∑ x, ν x * f x| ≤
      ∑ i : Fin N,
        (dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t y)) *ᵥ
          fun k ↦ ∑ x, ν x *
            tvDistVec (siteCondDist (stepProb Γ θ z t y) k x) (siteCondDist ν k x)) i *
          finSiteOsc f i :=
  follmer_comparison (stepProb_isProbDist Γ θ z t y) (stepProb_pos Γ θ z t y) hν hξ (fun i ↦
    (dobrushinMatrix_stepProb_row_sum_le hΓ_symm hΓ_diag θ z t y i).trans_eq
      (by rw [hΓ_inf, mul_one])) f

/-- Single-site conditional total-variation bound between `stepProb Γ θ z t y` and
`stepProb Γ θ z t y'` when `y` and `y'` agree outside site `i`. -/
theorem tvDistVec_siteCondDist_stepProb_le_of_eq_off_site {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ : ModelParam N T}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (z : Fin T → Fin N → Bool) (t : Fin T) {y y' : Fin N → Bool} {i : Fin N}
    (hy : ∀ k ≠ i, y k = y' k) (k : Fin N) (σ : Fin N → Bool) :
    tvDistVec (siteCondDist (stepProb Γ θ z t y) k σ)
        (siteCondDist (stepProb Γ θ z t y') k σ) ≤
      if k = i then |θ.eta| else 0 := by
  have hsymm := xi_smul_isSymm hΓ_symm θ.xi; have hdiag := xi_smul_diag_zero hΓ_diag θ.xi k
  rw [tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist (stepProb_pos Γ θ z t y) k σ)
    (isProbDist_siteCondDist (stepProb_pos Γ θ z t y') k σ),
    stepProb_def, stepProb_def, siteCondDist_isingGibbsVec_true hsymm hdiag,
    siteCondDist_isingGibbsVec_true hsymm hdiag]
  set m₁ := isingLocalField (θ.xi • Γ) (extField θ z t y) k σ
  set m₂ := isingLocalField (θ.xi • Γ) (extField θ z t y') k σ
  have hdiff : m₁ - m₂ = θ.eta * (isingSpin (y k) - isingSpin (y' k)) := by
    simp only [m₁, m₂, isingLocalField_def, extField_def]; ring
  rw [show (1 + Real.tanh m₁) / 2 - (1 + Real.tanh m₂) / 2 =
      (1 / 2 : ℝ) * (Real.tanh m₁ - Real.tanh m₂) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]
    have hspin : |isingSpin (y k) - isingSpin (y' k)| ≤ 2 :=
      (abs_sub _ _).trans_eq (by rw [abs_isingSpin, abs_isingSpin]; norm_num)
    calc (1 / 2 : ℝ) * |Real.tanh m₁ - Real.tanh m₂|
        ≤ (1 / 2 : ℝ) * |m₁ - m₂| :=
          mul_le_mul_of_nonneg_left (abs_tanh_sub_le_abs m₁ m₂) (by norm_num)
      _ = (1 / 2 : ℝ) * (|θ.eta| * |isingSpin (y k) - isingSpin (y' k)|) := by rw [hdiff, abs_mul]
      _ ≤ (1 / 2 : ℝ) * (|θ.eta| * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspin (abs_nonneg _)) (by norm_num)
      _ = |θ.eta| := by ring
  · simp only [hki, ↓reduceIte, hy k hki, sub_self, mul_zero] at hdiff ⊢
    rw [show m₁ = m₂ by linarith, sub_self, abs_zero, mul_zero]

/-- One-coordinate parent perturbation bound for `stepProb`: if `y` and `y'` agree off site `i`,
then `|E_{stepProb y}[f] - E_{stepProb y'}[f]| ≤ |θ.eta| * ∑_j D_{j, i} δ_j(f)`. -/
theorem follmer_comparison_stepProb_parent {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (t : Fin T) {y y' : Fin N → Bool} {i : Fin N}
    (hy : ∀ k ≠ i, y k = y' k) (f : (Fin N → Bool) → ℝ) :
    |∑ x, stepProb Γ θ z t y x * f x - ∑ x, stepProb Γ θ z t y' x * f x| ≤
      |θ.eta| * ∑ j : Fin N,
        dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t y)) j i * finSiteOsc f j := by
  set μ := stepProb Γ θ z t y; set ν := stepProb Γ θ z t y'
  set D := dobrushinResolvent (dobrushinMatrix μ)
  refine (follmer_comparison_stepProb hΓ_symm hΓ_diag hΓ_inf hξ z t y
    (stepProb_isProbDist Γ θ z t y') f).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show |θ.eta| * (D j i * finSiteOsc f j) = (D j i * |θ.eta|) * finSiteOsc f j by ring]
  refine mul_le_mul_of_nonneg_right ?_ (finSiteOsc_nonneg f j)
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ k : Fin N, D j k * (∑ x, ν x * tvDistVec (siteCondDist μ k x) (siteCondDist ν k x))
      ≤ ∑ k : Fin N, D j k * (if k = i then |θ.eta| else 0) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (tvDistVec_siteCondDist_stepProb_le_of_eq_off_site hΓ_symm hΓ_diag z t hy k x)
            (stepProb_nonneg Γ θ z t y' x)).trans_eq
            (by rw [← Finset.sum_mul, stepProb_sum_eq_one Γ θ z t y', one_mul]))
          (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) j k)
    _ = D j i * |θ.eta| := by simp

end FollmerStepProb

/-! ### 2. Exponential-family score and Markovian gradient decomposition -/
section GradientDecomposition

/-- Unit-averaged outcome `(1 / N) ∑_i s(x_i)` of a configuration `x : Fin N → Bool`. -/
noncomputable def siteMeanSpin {N : ℕ} (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, isingSpin (x i)) / (N : ℝ)

/-- Definitional unfolding of `siteMeanSpin`. -/
lemma siteMeanSpin_def {N : ℕ} (x : Fin N → Bool) :
    siteMeanSpin x = (∑ i : Fin N, isingSpin (x i)) / (N : ℝ) := by rfl

/-- Sufficient statistic `M_β^{(t)} = ∑_i s(x_i^{(t)}) s(z_i^{(t)})` for `β` at step `t`. -/
def stepStatBeta {N T : ℕ} (z : Fin T → Fin N → Bool) (t : Fin T) (xCurr : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, isingSpin (xCurr i) * isingSpin (z t i)

/-- Definitional unfolding of `stepStatBeta`. -/
lemma stepStatBeta_def {N T : ℕ} (z : Fin T → Fin N → Bool) (t : Fin T) (xCurr : Fin N → Bool) :
    stepStatBeta z t xCurr = ∑ i : Fin N, isingSpin (xCurr i) * isingSpin (z t i) := by rfl

/-- Sufficient statistic `M_ξ^{(t)} = (1 / 2) ∑_{i, j} Γ_{i, j} s(x_i^{(t)}) s(x_j^{(t)})`. -/
noncomputable def stepStatXi {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (xCurr : Fin N → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Γ i j * isingSpin (xCurr i) * isingSpin (xCurr j)

/-- Definitional unfolding of `stepStatXi`. -/
lemma stepStatXi_def {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (xCurr : Fin N → Bool) :
    stepStatXi Γ xCurr = (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N, Γ i j * isingSpin (xCurr i) * isingSpin (xCurr j) := by rfl

/-- Sufficient statistic `M_η^{(t)} = ∑_i s(x_i^{(t)}) s(x_i^{(t-1)})` for `η` at a step. -/
def stepStatEta {N : ℕ} (xPrev xCurr : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, isingSpin (xCurr i) * isingSpin (xPrev i)

/-- Definitional unfolding of `stepStatEta`. -/
lemma stepStatEta_def {N : ℕ} (xPrev xCurr : Fin N → Bool) :
    stepStatEta xPrev xCurr = ∑ i : Fin N, isingSpin (xCurr i) * isingSpin (xPrev i) := by rfl

/-- Sufficient statistic `M_{α, i}^{(t)} = s(x_i^{(t)})` for latent entry `α_i^{(t)}`. -/
def stepStatAlpha {N : ℕ} (i : Fin N) (xCurr : Fin N → Bool) : ℝ := isingSpin (xCurr i)

/-- Definitional unfolding of `stepStatAlpha`. -/
lemma stepStatAlpha_def {N : ℕ} (i : Fin N) (xCurr : Fin N → Bool) :
    stepStatAlpha i xCurr = isingSpin (xCurr i) := by rfl

/-- Directional sufficient statistic along parameter perturbation `δ` at step `t`. -/
noncomputable def stepDirStat {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (δ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, δ.latents i t * stepStatAlpha i xCurr) + δ.beta * stepStatBeta z t xCurr +
    δ.xi * stepStatXi Γ xCurr + δ.eta * stepStatEta xPrev xCurr

/-- Definitional unfolding of `stepDirStat`. -/
lemma stepDirStat_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (δ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    stepDirStat Γ δ z t xPrev xCurr =
      (∑ i : Fin N, δ.latents i t * stepStatAlpha i xCurr) + δ.beta * stepStatBeta z t xCurr +
        δ.xi * stepStatXi Γ xCurr + δ.eta * stepStatEta xPrev xCurr := by rfl

/-- Centered one-step exponential-family score `M_δ^{(t)} - E_θ[M_δ^{(t)} | x^{(t-1)}]`. -/
noncomputable def stepCenteredScore {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) : ℝ :=
  stepDirStat Γ δ z t xPrev xCurr -
    ∑ y : Fin N → Bool, stepProb Γ θ z t xPrev y * stepDirStat Γ δ z t xPrev y

/-- Definitional unfolding of `stepCenteredScore`. -/
lemma stepCenteredScore_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) :
    stepCenteredScore Γ θ δ z t xPrev xCurr = stepDirStat Γ δ z t xPrev xCurr -
      ∑ y : Fin N → Bool, stepProb Γ θ z t xPrev y * stepDirStat Γ δ z t xPrev y := by rfl

/-- Conditional covariance `Cov_{stepProb Γ θ z t xPrev}(f, g)` given `xPrev`. -/
noncomputable def stepCondCov {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool)
    (f g : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ u : Fin N → Bool, stepProb Γ θ z t xPrev u * f u * g u -
    (∑ u : Fin N → Bool, stepProb Γ θ z t xPrev u * f u) *
      (∑ u : Fin N → Bool, stepProb Γ θ z t xPrev u * g u)

/-- Definitional unfolding of `stepCondCov`. -/
lemma stepCondCov_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool)
    (f g : (Fin N → Bool) → ℝ) :
    stepCondCov Γ θ z t xPrev f g =
      ∑ u : Fin N → Bool, stepProb Γ θ z t xPrev u * f u * g u -
        (∑ u : Fin N → Bool, stepProb Γ θ z t xPrev u * f u) *
          (∑ u : Fin N → Bool, stepProb Γ θ z t xPrev u * g u) := by rfl

private def markovFutureAux {T : ℕ} {S : Type*} [Fintype S]
    (step : Fin T → S → S → ℝ) (φ : S → ℝ) : ∀ (d t : ℕ), t + d < T → S → ℝ
  | 0, _, _, x => φ x
  | d + 1, t, _, x =>
      ∑ u : S, step ⟨t + 1, by omega⟩ x u * markovFutureAux step φ d (t + 1) (by omega) u

private lemma markovFutureAux_congr {T : ℕ} {S : Type*} [Fintype S]
    (step : Fin T → S → S → ℝ) (φ : S → ℝ) {d₁ d₂ t : ℕ}
    (hd : d₁ = d₂) (h₁ : t + d₁ < T) (h₂ : t + d₂ < T) :
    markovFutureAux step φ d₁ t h₁ = markovFutureAux step φ d₂ t h₂ := by subst hd; rfl

/-- Conditional expected unit-averaged outcome `E_θ[(1 / N) ∑_i s(x_i^{(s)}) | x^{(t)} = x]` at
step `t ≤ s` under intervention trajectory `z`. -/
noncomputable def condFutureMean {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (s : Fin T)
    (t : ℕ) (ht : t ≤ s.val) (x : Fin N → Bool) : ℝ :=
  markovFutureAux (stepProb Γ θ z) siteMeanSpin (s.val - t) t (by have := s.isLt; omega) x

/-- Terminal boundary value `condFutureMean Γ θ z s s.val le_rfl x = siteMeanSpin x`. -/
@[simp] lemma condFutureMean_self {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (s : Fin T) (x : Fin N → Bool) :
    condFutureMean Γ θ z s s.val le_rfl x = siteMeanSpin x := by
  simp [condFutureMean, markovFutureAux]

/-- One-step backward recursion for `condFutureMean` when `t < s.val`. -/
lemma condFutureMean_lt {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (s : Fin T)
    {t : ℕ} (hlt : t < s.val) (x : Fin N → Bool) :
    condFutureMean Γ θ z s t hlt.le x =
      ∑ u : Fin N → Bool,
        stepProb Γ θ z ⟨t + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) s.isLt⟩ x u *
          condFutureMean Γ θ z s (t + 1) hlt u := by
  have hd : s.val - t = (s.val - (t + 1)) + 1 := by omega
  rw [condFutureMean, markovFutureAux_congr _ _ hd _ (by have := s.isLt; omega), markovFutureAux]
  rfl

/-- Recursive characterization of `condFutureMean`. -/
lemma condFutureMean_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (s : Fin T) (t : ℕ) (ht : t ≤ s.val) (x : Fin N → Bool) :
    condFutureMean Γ θ z s t ht x =
      if hlt : t < s.val then
        ∑ u : Fin N → Bool,
          stepProb Γ θ z ⟨t + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) s.isLt⟩ x u *
            condFutureMean Γ θ z s (t + 1) hlt u
      else siteMeanSpin x := by
  split_ifs with hlt
  · exact condFutureMean_lt Γ θ z s hlt x
  · have hts : t = s.val := by omega
    subst hts; exact condFutureMean_self Γ θ z s x

private lemma neg_isingHamiltonian_eq_stepDirStat {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    -1 * isingHamiltonian (θ.xi • Γ) (extField θ z t xPrev) xCurr =
      stepDirStat Γ θ z t xPrev xCurr := by
  rw [isingHamiltonian_def, stepDirStat_def, stepStatXi_def, stepStatBeta_def, stepStatEta_def]
  have hquad : ∑ i : Fin N, ∑ j : Fin N,
        (θ.xi • Γ) i j * isingSpin (xCurr i) * isingSpin (xCurr j) =
      θ.xi * ∑ i : Fin N, ∑ j : Fin N, Γ i j * isingSpin (xCurr i) * isingSpin (xCurr j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hlin : ∑ i : Fin N, extField θ z t xPrev i * isingSpin (xCurr i) =
      (∑ i : Fin N, θ.latents i t * stepStatAlpha i xCurr) +
        θ.beta * (∑ i : Fin N, isingSpin (xCurr i) * isingSpin (z t i)) +
        θ.eta * (∑ i : Fin N, isingSpin (xCurr i) * isingSpin (xPrev i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [extField_def, stepStatAlpha_def]; ring
  rw [hquad, hlin]; ring

private lemma stepDirStat_add_smul {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (w : ℝ) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) :
    stepDirStat Γ (θ₀.add (ModelParam.smul w δ)) z t xPrev xCurr =
      stepDirStat Γ θ₀ z t xPrev xCurr + w * stepDirStat Γ δ z t xPrev xCurr := by
  simp only [stepDirStat_def, ModelParam.add_latents, ModelParam.add_beta, ModelParam.add_xi,
    ModelParam.add_eta, ModelParam.smul_latents, ModelParam.smul_beta, ModelParam.smul_xi,
    ModelParam.smul_eta, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring

private lemma convexComb_eq_add_smul {N T : ℕ} (w : ℝ) (θ' θ : ModelParam N T) :
    ModelParam.convexComb w θ' θ = θ'.add (ModelParam.smul w (θ.sub θ')) := by
  ext <;> simp [Matrix.sub_apply] <;> ring

private lemma isingBoltzmannWeight_step_line {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) (w : ℝ) :
    isingBoltzmannWeight 1 ((θ₀.add (ModelParam.smul w δ)).xi • Γ)
        (extField (θ₀.add (ModelParam.smul w δ)) z t xPrev) xCurr =
      isingBoltzmannWeight 1 (θ₀.xi • Γ) (extField θ₀ z t xPrev) xCurr *
        Real.exp (w * stepDirStat Γ δ z t xPrev xCurr) := by
  rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add,
    neg_isingHamiltonian_eq_stepDirStat, neg_isingHamiltonian_eq_stepDirStat, stepDirStat_add_smul]

private lemma hasDerivAt_isingBoltzmannWeight_step_line {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) (w : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ isingBoltzmannWeight 1 ((θ₀.add (ModelParam.smul r δ)).xi • Γ)
        (extField (θ₀.add (ModelParam.smul r δ)) z t xPrev) xCurr)
      (isingBoltzmannWeight 1 ((θ₀.add (ModelParam.smul w δ)).xi • Γ)
        (extField (θ₀.add (ModelParam.smul w δ)) z t xPrev) xCurr *
          stepDirStat Γ δ z t xPrev xCurr) w := by
  set M := stepDirStat Γ δ z t xPrev xCurr
  rw [funext fun r ↦ isingBoltzmannWeight_step_line Γ θ₀ δ z t xPrev xCurr r]
  refine (((hasDerivAt_id w).mul_const M).exp.const_mul
    (isingBoltzmannWeight 1 (θ₀.xi • Γ) (extField θ₀ z t xPrev) xCurr)).congr_deriv ?_
  rw [isingBoltzmannWeight_step_line]; simp only [id_eq, one_mul, M]; ring

/-- Directional derivative of `stepProb` along an affine parameter line `r ↦ θ₀ + r • δ`. -/
theorem hasDerivAt_stepProb_line {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) (w : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ stepProb Γ (θ₀.add (ModelParam.smul r δ)) z t xPrev xCurr)
      (stepProb Γ (θ₀.add (ModelParam.smul w δ)) z t xPrev xCurr *
        stepCenteredScore Γ (θ₀.add (ModelParam.smul w δ)) δ z t xPrev xCurr) w := by
  let line : ℝ → ModelParam N T := fun r ↦ θ₀.add (ModelParam.smul r δ)
  have hfun : (fun r : ℝ ↦ stepProb Γ (line r) z t xPrev xCurr) = fun r ↦
      isingBoltzmannWeight 1 ((line r).xi • Γ) (extField (line r) z t xPrev) xCurr /
        ∑ y : Fin N → Bool,
          isingBoltzmannWeight 1 ((line r).xi • Γ) (extField (line r) z t xPrev) y := by
    ext r; rw [stepProb_def, isingGibbsVec_def, sum_isingBoltzmannWeight_eq_isingPartition]
  rw [hfun]
  have hd_num := hasDerivAt_isingBoltzmannWeight_step_line Γ θ₀ δ z t xPrev xCurr w
  have hd_den := HasDerivAt.fun_sum fun y (_ : y ∈ (Finset.univ : Finset (Fin N → Bool))) ↦
    hasDerivAt_isingBoltzmannWeight_step_line Γ θ₀ δ z t xPrev y w
  set θw := θ₀.add (ModelParam.smul w δ)
  have hZpos : 0 < isingPartition 1 (θw.xi • Γ) (extField θw z t xPrev) := isingPartition_pos _ _ _
  have hZeq := sum_isingBoltzmannWeight_eq_isingPartition 1 (θw.xi • Γ) (extField θw z t xPrev)
  refine (hd_num.div hd_den (hZeq.symm ▸ hZpos.ne')).congr_deriv ?_
  rw [hZeq, stepCenteredScore_def]
  simp only [θw, stepProb_def, isingGibbsVec_def, ← Finset.sum_div, div_mul_eq_mul_div]
  have hZne : isingPartition 1 ((θ₀.add (ModelParam.smul w δ)).xi • Γ)
      (extField (θ₀.add (ModelParam.smul w δ)) z t xPrev) ≠ 0 := hZpos.ne'
  field_simp [hZne]

/-- Directional derivative of `stepProb` along `ModelParam.convexComb w θ' θ`. -/
theorem hasDerivAt_stepProb_convexComb {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ' θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) (w : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ stepProb Γ (ModelParam.convexComb r θ' θ) z t xPrev xCurr)
      (stepProb Γ (ModelParam.convexComb w θ' θ) z t xPrev xCurr *
        stepCenteredScore Γ (ModelParam.convexComb w θ' θ) (θ.sub θ') z t xPrev xCurr) w := by
  simpa only [← convexComb_eq_add_smul] using
    hasDerivAt_stepProb_line Γ θ' (θ.sub θ') z t xPrev xCurr w

/-- Exponential-family score identity for `log (stepProb ...)` along direction `δ`. -/
theorem hasDerivAt_log_stepProb_line {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) (w : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ Real.log (stepProb Γ (θ₀.add (ModelParam.smul r δ)) z t xPrev xCurr))
      (stepCenteredScore Γ (θ₀.add (ModelParam.smul w δ)) δ z t xPrev xCurr) w := by
  have hp := stepProb_pos Γ (θ₀.add (ModelParam.smul w δ)) z t xPrev xCurr
  exact ((hasDerivAt_stepProb_line Γ θ₀ δ z t xPrev xCurr w).log hp.ne').congr_deriv
    (mul_div_cancel_left₀ _ hp.ne')

/-- Conditional zero-mean property of `stepCenteredScore` under `stepProb`. -/
theorem sum_stepProb_mul_stepCenteredScore_eq_zero {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    ∑ xCurr : Fin N → Bool,
      stepProb Γ θ z t xPrev xCurr * stepCenteredScore Γ θ δ z t xPrev xCurr = 0 := by
  simp only [stepCenteredScore_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    stepProb_sum_eq_one, one_mul, sub_self]

private lemma hasDerivAt_finset_prod_score {ι : Type*} (s : Finset ι) (f g : ι → ℝ → ℝ) (w : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f i w * g i w) w) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, f i r) ((∏ i ∈ s, f i w) * ∑ i ∈ s, g i w) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const w (1 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv (by ring)

/-- Directional derivative of `trajProb` along an affine parameter line `r ↦ θ₀ + r • δ`. -/
theorem hasDerivAt_trajProb_line {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool)
    (x : Fin T → Fin N → Bool) (w : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ trajProb Γ (θ₀.add (ModelParam.smul r δ)) z x0 x)
      (trajProb Γ (θ₀.add (ModelParam.smul w δ)) z x0 x *
        ∑ t : Fin T,
          stepCenteredScore Γ (θ₀.add (ModelParam.smul w δ)) δ z t (prevState x0 x t) (x t)) w := by
  simp only [trajProb_def, markovTrajProb_def]
  exact hasDerivAt_finset_prod_score Finset.univ
    (fun t r ↦ stepProb Γ (θ₀.add (ModelParam.smul r δ)) z t (prevState x0 x t) (x t))
    (fun t r ↦ stepCenteredScore Γ (θ₀.add (ModelParam.smul r δ)) δ z t (prevState x0 x t) (x t))
    w fun t _ ↦ hasDerivAt_stepProb_line Γ θ₀ δ z t (prevState x0 x t) (x t) w

/-- Directional derivative of `trajProb` along `ModelParam.convexComb w θ' θ`. -/
theorem hasDerivAt_trajProb_convexComb {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ' θ : ModelParam N T) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool)
    (x : Fin T → Fin N → Bool) (w : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ trajProb Γ (ModelParam.convexComb r θ' θ) z x0 x)
      (trajProb Γ (ModelParam.convexComb w θ' θ) z x0 x *
        ∑ t : Fin T, stepCenteredScore Γ (ModelParam.convexComb w θ' θ) (θ.sub θ') z t
          (prevState x0 x t) (x t)) w := by
  simpa only [← convexComb_eq_add_smul] using hasDerivAt_trajProb_line Γ θ' (θ.sub θ') z x0 x w

section MarkovPeelingHelpers

private def lastPrev {T : ℕ} {S : Type*} (x0 : S) (y : Fin T → S) : S :=
  if h : T = 0 then x0 else y ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩

private lemma prevState_snoc_castSucc_eq {T : ℕ} {S : Type*} (x0 : S) (y : Fin T → S) (u : S)
    (t : Fin T) : prevState x0 (Fin.snoc (α := fun _ ↦ S) y u) t.castSucc = prevState x0 y t := by
  simp only [prevState_def, Fin.val_castSucc]; split_ifs
  · rfl
  · exact Fin.snoc_castSucc (α := fun _ ↦ S) u y ⟨t.val - 1, by omega⟩

private lemma prevState_snoc_last_eq {T : ℕ} {S : Type*} (x0 : S) (y : Fin T → S) (u : S) :
    prevState x0 (Fin.snoc (α := fun _ ↦ S) y u) (Fin.last T) = lastPrev x0 y := by
  simp only [prevState_def, Fin.val_last, lastPrev]; split_ifs with h
  · rfl
  · exact Fin.snoc_castSucc (α := fun _ ↦ S) u y ⟨T - 1, by omega⟩

private lemma markovTrajProb_snoc_eq {T : ℕ} {S : Type*} (x0 : S)
    (step : Fin (T + 1) → S → S → ℝ) (y : Fin T → S) (u : S) :
    markovTrajProb x0 step (Fin.snoc (α := fun _ ↦ S) y u) =
      markovTrajProb x0 (fun r ↦ step r.castSucc) y * step (Fin.last T) (lastPrev x0 y) u := by
  rw [markovTrajProb_def, markovTrajProb_def, Fin.prod_univ_castSucc,
    prevState_snoc_last_eq, Fin.snoc_last]
  exact congrArg (· * _) (Finset.prod_congr rfl fun r _ ↦ by
    rw [prevState_snoc_castSucc_eq, Fin.snoc_castSucc])

private lemma sum_markovTrajProb_snoc_prefix {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    {step : Fin (T + 1) → S → S → ℝ} (hsum : ∀ r prev, ∑ u, step r prev u = 1)
    {F : (Fin (T + 1) → S) → ℝ} {G : (Fin T → S) → ℝ}
    (hFG : ∀ y u, F (Fin.snoc (α := fun _ ↦ S) y u) = G y) :
    ∑ x : Fin (T + 1) → S, markovTrajProb x0 step x * F x =
      ∑ y : Fin T → S, markovTrajProb x0 (fun r ↦ step r.castSucc) y * G y := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 1) ↦ S))]
  simp only [Fin.snocEquiv_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : ∀ u : S, markovTrajProb x0 step (Fin.snoc (α := fun _ ↦ S) y u) *
      F (Fin.snoc (α := fun _ ↦ S) y u) =
      (markovTrajProb x0 (fun r ↦ step r.castSucc) y * G y) *
        step (Fin.last T) (lastPrev x0 y) u := fun u ↦ by rw [markovTrajProb_snoc_eq, hFG]; ring
  simp_rw [h1, ← Finset.mul_sum, hsum, mul_one]

private lemma sum_markovTrajProb_snoc_cond {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    (step : Fin (T + 1) → S → S → ℝ) {F : (Fin (T + 1) → S) → ℝ}
    {G : (Fin T → S) → ℝ} {H : S → S → ℝ}
    (hFG : ∀ y u, F (Fin.snoc (α := fun _ ↦ S) y u) = G y * H (lastPrev x0 y) u) :
    ∑ x : Fin (T + 1) → S, markovTrajProb x0 step x * F x =
      ∑ y : Fin T → S, markovTrajProb x0 (fun r ↦ step r.castSucc) y *
        (G y * ∑ u : S, step (Fin.last T) (lastPrev x0 y) u * H (lastPrev x0 y) u) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 1) ↦ S))]
  simp only [Fin.snocEquiv_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : ∀ u : S, markovTrajProb x0 step (Fin.snoc (α := fun _ ↦ S) y u) *
      F (Fin.snoc (α := fun _ ↦ S) y u) =
      markovTrajProb x0 (fun r ↦ step r.castSucc) y *
        (G y * (step (Fin.last T) (lastPrev x0 y) u * H (lastPrev x0 y) u)) := fun u ↦ by
    rw [markovTrajProb_snoc_eq, hFG]; ring
  simp_rw [h1, ← Finset.mul_sum]

private lemma sum_markovTrajProb_step_cond {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    {step : Fin T → S → S → ℝ} (hsum : ∀ r prev, ∑ u, step r prev u = 1)
    (t : Fin T) (K : S → S → ℝ) :
    ∑ x : Fin T → S, markovTrajProb x0 step x * K (prevState x0 x t) (x t) =
      ∑ x : Fin T → S, markovTrajProb x0 step x *
        (∑ u : S, step t (prevState x0 x t) u * K (prevState x0 x t) u) := by
  induction T with
  | zero => exact t.elim0
  | succ T ih =>
    rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
    · rw [sum_markovTrajProb_snoc_prefix x0 hsum (G := fun y ↦ K (prevState x0 y t') (y t'))
          (fun y u ↦ by rw [prevState_snoc_castSucc_eq, Fin.snoc_castSucc]),
        sum_markovTrajProb_snoc_prefix x0 hsum
          (G := fun y ↦ ∑ u, step t'.castSucc (prevState x0 y t') u * K (prevState x0 y t') u)
          (fun y u ↦ by rw [prevState_snoc_castSucc_eq])]
      exact ih (fun r ↦ hsum r.castSucc) t'
    · rw [sum_markovTrajProb_snoc_cond x0 step (G := fun _ ↦ 1) (H := K)
          (fun y u ↦ by rw [prevState_snoc_last_eq, Fin.snoc_last, one_mul]),
        sum_markovTrajProb_snoc_prefix x0 hsum
          (G := fun y ↦ 1 * ∑ u, step (Fin.last T) (lastPrev x0 y) u * K (lastPrev x0 y) u)
          (fun y u ↦ by rw [prevState_snoc_last_eq, one_mul])]

private lemma sum_markovTrajProb_future_zero {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    {step : Fin T → S → S → ℝ} (hsum : ∀ r prev, ∑ u, step r prev u = 1)
    {s t : Fin T} (hst : s < t) (φ : S → ℝ) {H : S → S → ℝ}
    (hzero : ∀ prev, ∑ u, step t prev u * H prev u = 0) :
    ∑ x : Fin T → S, markovTrajProb x0 step x * (φ (x s) * H (prevState x0 x t) (x t)) = 0 := by
  induction T with
  | zero => exact s.elim0
  | succ T ih =>
    rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
      · rw [sum_markovTrajProb_snoc_prefix x0 hsum
          (G := fun y ↦ φ (y s') * H (prevState x0 y t') (y t'))
          (fun y u ↦ by rw [Fin.snoc_castSucc, Fin.snoc_castSucc, prevState_snoc_castSucc_eq])]
        exact ih (fun r ↦ hsum r.castSucc) (Fin.castSucc_lt_castSucc_iff.mp hst) hzero
      · exact absurd hst (not_lt_of_ge (Fin.le_last _))
    · rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
      · rw [sum_markovTrajProb_snoc_cond x0 step (G := fun y ↦ φ (y s')) (H := H)
          (fun y u ↦ by rw [Fin.snoc_castSucc, prevState_snoc_last_eq, Fin.snoc_last])]
        simp [hzero]
      · exact absurd hst (lt_irrefl _)

private lemma markovFutureAux_castSucc {T : ℕ} {S : Type*} [Fintype S]
    (step : Fin (T + 1) → S → S → ℝ) (φ : S → ℝ) :
    ∀ (d t : ℕ) (htd : t + d < T),
      markovFutureAux (fun r : Fin T ↦ step r.castSucc) φ d t htd =
        markovFutureAux step φ d t (Nat.lt_succ_of_lt htd)
  | 0, _, _ => rfl
  | d + 1, t, htd => by
    ext x; simp only [markovFutureAux]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [markovFutureAux_castSucc step φ d (t + 1) (by omega)]; rfl

private lemma markovFutureAux_snoc_step {T : ℕ} {S : Type*} [Fintype S]
    (step : Fin (T + 1) → S → S → ℝ) (φ : S → ℝ) :
    ∀ (d r : ℕ) (hr : r + d + 1 = T),
      markovFutureAux (fun q : Fin T ↦ step q.castSucc)
          (fun v ↦ ∑ u : S, step (Fin.last T) v u * φ u) d r (by omega) =
        markovFutureAux step φ (d + 1) r (by omega)
  | 0, r, hr => by
    ext v; simp only [markovFutureAux]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfin : (⟨r + 1, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext (by simpa using hr)
    rw [hfin]
  | d + 1, r, hr => by
    ext v; simp only [markovFutureAux]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [markovFutureAux_snoc_step step φ d (r + 1) (by omega)]; rfl

private lemma sum_markovTrajProb_past_cond {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    {step : Fin T → S → S → ℝ} (hsum : ∀ r prev, ∑ u, step r prev u = 1)
    {s t : Fin T} (hts : t.val ≤ s.val) (φ : S → ℝ) (H : S → S → ℝ) :
    ∑ x : Fin T → S, markovTrajProb x0 step x * (φ (x s) * H (prevState x0 x t) (x t)) =
      ∑ x : Fin T → S, markovTrajProb x0 step x *
        (markovFutureAux step φ (s.val - t.val) t.val (by have := s.isLt; omega) (x t) *
          H (prevState x0 x t) (x t)) := by
  induction T generalizing φ with
  | zero => exact s.elim0
  | succ T ih =>
    rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
      · have hts' : t'.val ≤ s'.val := hts
        rw [sum_markovTrajProb_snoc_prefix x0 hsum
            (G := fun y ↦ φ (y s') * H (prevState x0 y t') (y t'))
            (fun y u ↦ by rw [Fin.snoc_castSucc, Fin.snoc_castSucc, prevState_snoc_castSucc_eq]),
          ih (fun r ↦ hsum r.castSucc) hts' φ,
          sum_markovTrajProb_snoc_prefix x0 hsum
            (G := fun y ↦ markovFutureAux step φ (s'.val - t'.val) t'.val
              (by have := s'.isLt; omega) (y t') * H (prevState x0 y t') (y t'))
            (fun y u ↦ by
              simp only [Fin.val_castSucc, Fin.snoc_castSucc, prevState_snoc_castSucc_eq])]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [markovFutureAux_castSucc step φ (s'.val - t'.val) t'.val (by have := s'.isLt; omega)]
      · exfalso; have := s'.isLt; simp only [Fin.val_last, Fin.val_castSucc] at hts; omega
    · rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
      · have hTpos : 0 < T := Nat.zero_lt_of_lt t'.isLt
        let sPrev : Fin T := ⟨T - 1, Nat.sub_lt hTpos Nat.one_pos⟩
        have hlast : ∀ y : Fin T → S, lastPrev x0 y = y sPrev := fun y ↦ by
          simp [lastPrev, hTpos.ne', sPrev]
        rw [sum_markovTrajProb_snoc_cond x0 step
          (G := fun y ↦ H (prevState x0 y t') (y t')) (H := fun _ u ↦ φ u)
          (fun y u ↦ by rw [Fin.snoc_last, prevState_snoc_castSucc_eq, Fin.snoc_castSucc]; ring)]
        have hswap : ∀ y : Fin T → S, H (prevState x0 y t') (y t') *
              (∑ u : S, step (Fin.last T) (lastPrev x0 y) u * φ u) =
            (∑ u : S, step (Fin.last T) (y sPrev) u * φ u) *
              H (prevState x0 y t') (y t') := fun y ↦ by rw [hlast]; ring
        simp_rw [hswap]
        have hts' : t'.val ≤ sPrev.val := by have := t'.isLt; dsimp [sPrev]; omega
        rw [ih (fun r ↦ hsum r.castSucc) hts' (fun v ↦ ∑ u : S, step (Fin.last T) v u * φ u),
          sum_markovTrajProb_snoc_prefix x0 hsum
            (G := fun y ↦ markovFutureAux step φ (T - t'.val) t'.val (by omega) (y t') *
              H (prevState x0 y t') (y t'))
            (fun y u ↦ by
              simp only [Fin.val_last, Fin.val_castSucc, Fin.snoc_castSucc,
                prevState_snoc_castSucc_eq])]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hstep := markovFutureAux_snoc_step step φ (sPrev.val - t'.val) t'.val
          (by have := t'.isLt; dsimp [sPrev]; omega)
        have hd : sPrev.val - t'.val + 1 = T - t'.val := by have := t'.isLt; dsimp [sPrev]; omega
        rw [hstep, markovFutureAux_congr step φ hd]
      · simp [markovFutureAux]

end MarkovPeelingHelpers

private lemma sum_trajProb_siteMeanSpin_mul_score {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ δ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) (s t : Fin T) :
    ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
        (siteMeanSpin (x s) * stepCenteredScore Γ θ δ z t (prevState x0 x t) (x t)) =
      if hts : t.val ≤ s.val then
        ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
          stepCondCov Γ θ z t (prevState x0 x t)
            (condFutureMean Γ θ z s t.val hts) (stepDirStat Γ δ z t (prevState x0 x t))
      else 0 := by
  have hsum := fun r prev ↦ stepProb_sum_eq_one Γ θ z r prev
  simp only [trajProb_def]; split_ifs with hts
  · rw [sum_markovTrajProb_past_cond x0 hsum hts siteMeanSpin
      (fun prev u ↦ stepCenteredScore Γ θ δ z t prev u)]
    have hcf : markovFutureAux (stepProb Γ θ z) siteMeanSpin (s.val - t.val) t.val
        (by have := s.isLt; omega) = condFutureMean Γ θ z s t.val hts := rfl
    rw [hcf, sum_markovTrajProb_step_cond x0 hsum t
      (fun prev u ↦ condFutureMean Γ θ z s t.val hts u * stepCenteredScore Γ θ δ z t prev u)]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (markovTrajProb x0 (stepProb Γ θ z) x * ·) ?_
    set prev := prevState x0 x t; set f := condFutureMean Γ θ z s t.val hts
    set g := stepDirStat Γ δ z t prev
    rw [stepCondCov_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [stepCenteredScore_def]; ring
  · exact sum_markovTrajProb_future_zero x0 hsum (Fin.lt_def.mpr (by omega)) siteMeanSpin
      fun prev ↦ sum_stepProb_mul_stepCenteredScore_eq_zero Γ θ δ z t prev

/-- Markovian conditional-covariance decomposition of the directional derivative of `meanOutcome`
along `r ↦ θ₀ + r • δ`. -/
theorem hasDerivAt_meanOutcome_line {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₀ δ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) (w : ℝ) :
    HasDerivAt (fun r : ℝ ↦ meanOutcome Γ (θ₀.add (ModelParam.smul r δ)) x0 z)
      (let θ := θ₀.add (ModelParam.smul w δ)
       (∑ s : Fin T, ∑ t : Fin T,
          if hts : t.val ≤ s.val then
            ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
              stepCondCov Γ θ z t (prevState x0 x t)
                (condFutureMean Γ θ z s t.val hts) (stepDirStat Γ δ z t (prevState x0 x t))
          else 0) / (T : ℝ)) w := by
  let line : ℝ → ModelParam N T := fun r ↦ θ₀.add (ModelParam.smul r δ)
  have hrew : (fun r : ℝ ↦ meanOutcome Γ (line r) x0 z) = fun r ↦
      (∑ x : Fin T → Fin N → Bool, trajProb Γ (line r) z x0 x *
        ∑ s : Fin T, siteMeanSpin (x s)) / (T : ℝ) := by
    ext r; rw [meanOutcome_def, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [siteMeanSpin_def, ← Finset.sum_div]; ring
  rw [hrew]
  have hd_sum := HasDerivAt.fun_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin T → Fin N → Bool))) ↦
    (hasDerivAt_trajProb_line Γ θ₀ δ z x0 x w).mul_const (∑ s : Fin T, siteMeanSpin (x s))
  refine (hd_sum.div_const (T : ℝ)).congr_deriv ?_
  set θ := θ₀.add (ModelParam.smul w δ); congr 1
  have hswap : (∑ x : Fin T → Fin N → Bool,
        (trajProb Γ θ z x0 x * ∑ t : Fin T, stepCenteredScore Γ θ δ z t (prevState x0 x t) (x t)) *
          ∑ s : Fin T, siteMeanSpin (x s)) =
      ∑ s : Fin T, ∑ t : Fin T, ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
        (siteMeanSpin (x s) * stepCenteredScore Γ θ δ z t (prevState x0 x t) (x t)) := by
    calc _ = ∑ x : Fin T → Fin N → Bool, ∑ s : Fin T, ∑ t : Fin T, trajProb Γ θ z x0 x *
            (siteMeanSpin (x s) * stepCenteredScore Γ θ δ z t (prevState x0 x t) (x t)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  rw [hswap]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
    sum_trajProb_siteMeanSpin_mul_score Γ θ δ x0 z s t

/-- Markovian conditional-covariance decomposition of the derivative of `meanOutcome` along
`ModelParam.convexComb w θ' θ`. -/
theorem hasDerivAt_meanOutcome_convexComb {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ' θ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) (w : ℝ) :
    HasDerivAt (fun r : ℝ ↦ meanOutcome Γ (ModelParam.convexComb r θ' θ) x0 z)
      (let θw := ModelParam.convexComb w θ' θ
       (∑ s : Fin T, ∑ t : Fin T,
          if hts : t.val ≤ s.val then
            ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
              stepCondCov Γ θw z t (prevState x0 x t)
                (condFutureMean Γ θw z s t.val hts)
                (stepDirStat Γ (θ.sub θ') z t (prevState x0 x t))
          else 0) / (T : ℝ)) w := by
  simpa only [← convexComb_eq_add_smul] using hasDerivAt_meanOutcome_line Γ θ' (θ.sub θ') x0 z w

/-- Partial derivative decomposition of `meanOutcome` with respect to `β`. -/
theorem deriv_meanOutcome_beta {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    deriv (fun b : ℝ ↦ meanOutcome Γ { θ with beta := b } x0 z) θ.beta =
      (∑ s : Fin T, ∑ t : Fin T,
        if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
            stepCondCov Γ θ z t (prevState x0 x t)
              (condFutureMean Γ θ z s t.val hts) (stepStatBeta z t)
        else 0) / (T : ℝ) := by
  let θ₀ : ModelParam N T := { θ with beta := 0 }; let δ : ModelParam N T := ⟨0, 1, 0, 0⟩
  have hline : (fun b : ℝ ↦ meanOutcome Γ { θ with beta := b } x0 z) =
      fun b ↦ meanOutcome Γ (θ₀.add (ModelParam.smul b δ)) x0 z := by
    ext b; congr 1; ext <;> simp [θ₀, δ]
  have hθ : θ₀.add (ModelParam.smul θ.beta δ) = θ := by ext <;> simp [θ₀, δ]
  have hstat : ∀ t xPrev, stepDirStat Γ δ z t xPrev = stepStatBeta z t := fun _ _ ↦ by
    ext xCurr; simp [stepDirStat_def, δ]
  rw [hline, (hasDerivAt_meanOutcome_line Γ θ₀ δ x0 z θ.beta).deriv]; simp only [hθ, hstat]

/-- Partial derivative decomposition of `meanOutcome` with respect to `ξ`. -/
theorem deriv_meanOutcome_xi {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    deriv (fun x : ℝ ↦ meanOutcome Γ { θ with xi := x } x0 z) θ.xi =
      (∑ s : Fin T, ∑ t : Fin T,
        if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
            stepCondCov Γ θ z t (prevState x0 x t)
              (condFutureMean Γ θ z s t.val hts) (stepStatXi Γ)
        else 0) / (T : ℝ) := by
  let θ₀ : ModelParam N T := { θ with xi := 0 }; let δ : ModelParam N T := ⟨0, 0, 1, 0⟩
  have hline : (fun x : ℝ ↦ meanOutcome Γ { θ with xi := x } x0 z) =
      fun x ↦ meanOutcome Γ (θ₀.add (ModelParam.smul x δ)) x0 z := by
    ext x; congr 1; ext <;> simp [θ₀, δ]
  have hθ : θ₀.add (ModelParam.smul θ.xi δ) = θ := by ext <;> simp [θ₀, δ]
  have hstat : ∀ t xPrev, stepDirStat Γ δ z t xPrev = stepStatXi Γ := fun _ _ ↦ by
    ext xCurr; simp [stepDirStat_def, δ]
  rw [hline, (hasDerivAt_meanOutcome_line Γ θ₀ δ x0 z θ.xi).deriv]; simp only [hθ, hstat]

/-- Partial derivative decomposition of `meanOutcome` with respect to `η`. -/
theorem deriv_meanOutcome_eta {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    deriv (fun e : ℝ ↦ meanOutcome Γ { θ with eta := e } x0 z) θ.eta =
      (∑ s : Fin T, ∑ t : Fin T,
        if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
            stepCondCov Γ θ z t (prevState x0 x t)
              (condFutureMean Γ θ z s t.val hts) (stepStatEta (prevState x0 x t))
        else 0) / (T : ℝ) := by
  let θ₀ : ModelParam N T := { θ with eta := 0 }; let δ : ModelParam N T := ⟨0, 0, 0, 1⟩
  have hline : (fun e : ℝ ↦ meanOutcome Γ { θ with eta := e } x0 z) =
      fun e ↦ meanOutcome Γ (θ₀.add (ModelParam.smul e δ)) x0 z := by
    ext e; congr 1; ext <;> simp [θ₀, δ]
  have hθ : θ₀.add (ModelParam.smul θ.eta δ) = θ := by ext <;> simp [θ₀, δ]
  have hstat : ∀ t xPrev, stepDirStat Γ δ z t xPrev = stepStatEta xPrev := fun _ _ ↦ by
    ext xCurr; simp [stepDirStat_def, δ]
  rw [hline, (hasDerivAt_meanOutcome_line Γ θ₀ δ x0 z θ.eta).deriv]; simp only [hθ, hstat]

/-- Partial derivative decomposition of `meanOutcome` with respect to latent entry `α_{i, t}`. -/
theorem deriv_meanOutcome_latent {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool)
    (i : Fin N) (t : Fin T) :
    deriv (fun a : ℝ ↦ meanOutcome Γ
        { θ with latents := Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θ.latents i' t' }
        x0 z) (θ.latents i t) =
      (∑ s : Fin T,
        if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
            stepCondCov Γ θ z t (prevState x0 x t)
              (condFutureMean Γ θ z s t.val hts) (stepStatAlpha i)
        else 0) / (T : ℝ) := by
  let θ₀ : ModelParam N T :=
    { θ with latents := Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then 0 else θ.latents i' t' }
  let δ : ModelParam N T := ⟨Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then 1 else 0, 0, 0, 0⟩
  have hline : (fun a : ℝ ↦ meanOutcome Γ
        { θ with latents := Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θ.latents i' t' }
        x0 z) = fun a ↦ meanOutcome Γ (θ₀.add (ModelParam.smul a δ)) x0 z := by
    ext a; congr 1; ext i' t'
    · by_cases h : i' = i ∧ t' = t <;> simp [θ₀, δ, h]
    all_goals simp [θ₀, δ]
  have hθ : θ₀.add (ModelParam.smul (θ.latents i t) δ) = θ := by
    ext i' t'
    · by_cases h : i' = i ∧ t' = t
      · rcases h with ⟨rfl, rfl⟩; simp [θ₀, δ]
      · simp [θ₀, δ, h]
    all_goals simp [θ₀, δ]
  rw [hline, (hasDerivAt_meanOutcome_line Γ θ₀ δ x0 z (θ.latents i t)).deriv]; simp only [hθ]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_eq_single t]
  · have hstat : ∀ xPrev, stepDirStat Γ δ z t xPrev = stepStatAlpha i := fun _ ↦ by
      ext xCurr; simp only [stepDirStat_def, δ, Matrix.of_apply, zero_mul, add_zero]
      rw [Fintype.sum_eq_single i (fun i' hi' ↦ by simp [hi'])]; simp
    simp only [hstat]
  · intro t' ht'
    have hstat0 : ∀ xPrev, stepDirStat Γ δ z t' xPrev = fun _ ↦ 0 := fun _ ↦ by
      ext xCurr; simp [stepDirStat_def, δ, ht']
    split_ifs with hts <;> [simp [hstat0, stepCondCov_def]; rfl]

end GradientDecomposition

end Papers.arxiv_2607_14940
