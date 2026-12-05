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

public import PaperLib.Probability.StatisticalMechanics.IsingAntiConcentration
public import PaperLib.Probability.StatisticalMechanics.IsingQuadraticConcentration
public import Papers.arxiv_2607_14940.Model

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Auxiliary Ising Anti-Concentration, Tail Subroutines, and Sequential Martingale Bounds

Model-specialized anti-concentration and concentration subroutines for single-step Dobrushin Ising
transitions (`stepProb`), conditional expectation lower bounds for the Taylor score and Hessian
terms, and trajectory-level self-normalized martingale concentration via Bernstein/sub-Gaussian
tail-to-MGF conversion and dyadic variance peeling for Paschalidis, Daskalakis, and Shah
(`arXiv:2607.14940v1`).

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

- Appendix C.1 (`L1322–1369`): `\label{lem:anti-concentration}` (`stepProb_linear_variance_ge`),
  `\label{lem:ising_model_conc}` (`scoreTerm_eq_zero_of_condRadiusSq_eq_zero`,
  `stepProb_score_concentration`), `\label{lem:quadr_conc}`
  (`hessianLower_sub_condExpect_eq_zero_of_xi_eq`, `stepProb_hessian_concentration`),
  `\label{lem:affine_conc}` (`stepProb_affine_concentration`).
- Section B.1 & Appendix C.2 (`L956–977`, `L1445–1551`): `\label{eq:score_mean}`
  (`condExpect_scoreTerm_eq_zero`), `\label{lem:cond_means_lb}`
  (`condExpect_hessianLower_ge_condRadiusSq`, `sum_condExpect_score_add_hessian_ge_randDist`),
  `\label{lem:martingale_conc}` (`martingale_conc_score_add_hessian`).
-/

public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 1. Structural, matrix-operator, and hyperbolic helpers on `stepProb` -/
section Helpers

private lemma smul_isSymm {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : Γ.IsSymm) (c : ℝ) :
    (c • Γ).IsSymm := by ext i j; simp [hΓ.apply i j]

private lemma smul_diag_eq_zero {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i, Γ i i = 0) (c : ℝ) (i : Fin N) : (c • Γ) i i = 0 := by simp [hΓ i]

private lemma smul_row_abs_sum_le {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) {c α : ℝ} (hc : |c| ≤ α) (i : Fin N) :
    ∑ j : Fin N, |(c • Γ) i j| ≤ α := by
  have h1 : ∑ j : Fin N, |(c • Γ) i j| = |c| * ∑ j : Fin N, |Γ i j| := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  exact h1.trans_le ((mul_le_mul_of_nonneg_left
    (hΓ_inf ▸ row_abs_sum_le_matrixInfNorm Γ i) (abs_nonneg c)).trans (by linarith))

private lemma abs_extField_le_three_mul {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar : ModelParam N T} {B : ℝ} (hBound : HasBoundedInteraction Γ θStar B)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) (i : Fin N) :
    |extField θStar z t xPrev i| ≤ 3 * B := by
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨_, _, _, _, _, hlat, hbeta, heta⟩
  rw [extField_def]
  have h1 := abs_add_le (θStar.latents i t + θStar.beta * isingSpin (z t i))
    (θStar.eta * isingSpin (xPrev i))
  have h2 := abs_add_le (θStar.latents i t) (θStar.beta * isingSpin (z t i))
  rw [abs_mul, abs_isingSpin, mul_one] at h1 h2; linarith [hlat i t, hbeta, heta]

private lemma exp_neg_mul (a b : ℝ) : Real.exp (-a * b) = (Real.exp (a * b))⁻¹ := by
  rw [show -a * b = -(a * b) by ring, Real.exp_neg]

private lemma exp_neg_le_inv_cosh {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (Real.cosh x)⁻¹ := by
  have hcosh_le : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]
  simpa only [Real.exp_neg] using inv_anti₀ (Real.cosh_pos x) hcosh_le

private lemma exp_neg_le_const_mul_exp_neg {γ c₀ B : ℝ} (hγ : 0 < γ) (hB : 1 ≤ B) :
    Real.exp (-(c₀ + max 0 (-Real.log γ)) * B) ≤ γ * Real.exp (-c₀ * B) := by
  set m : ℝ := max 0 (-Real.log γ)
  have hlog : -m * B ≤ Real.log γ := by
    nlinarith [le_max_left 0 (-Real.log γ), le_max_right 0 (-Real.log γ)]
  exact (by rw [← Real.exp_add]; congr 1; ring :
    Real.exp (-(c₀ + m) * B) = Real.exp (-m * B) * Real.exp (-c₀ * B)).trans_le
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le).trans_eq
      (by rw [Real.exp_log hγ]))

private lemma inv_const_mul_exp_ge_exp_neg {C₀ c₀ B : ℝ} (hC₀ : 0 < C₀) (hB : 1 ≤ B) :
    Real.exp (-(3 * c₀ + max 0 (Real.log C₀)) * B) ≤ (C₀ * Real.exp (c₀ * (3 * B)))⁻¹ := by
  set m : ℝ := max 0 (Real.log C₀)
  have hC_le : C₀ ≤ Real.exp (m * B) := by
    rw [← Real.exp_log hC₀]; refine Real.exp_le_exp.mpr ?_
    nlinarith [le_max_left 0 (Real.log C₀), le_max_right 0 (Real.log C₀)]
  have hprod : C₀ * Real.exp (c₀ * (3 * B)) ≤ Real.exp ((3 * c₀ + m) * B) :=
    (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  rw [exp_neg_mul]; exact inv_anti₀ (mul_pos hC₀ (Real.exp_pos _)) hprod

private lemma smul_frobSq {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, ((c • Γ) i j) ^ 2) = c ^ 2 * matrixFrobSq Γ := by
  rw [matrixFrobSq_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring

private lemma smul_l2Op_le_min_one_sqrt_frob {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_inf : matrixInfNorm Γ = 1) (c : ℝ) (w : Fin N → ℝ) :
    let L_op := |c| * min 1 (Real.sqrt (matrixFrobSq Γ))
    ∑ i : Fin N, (∑ j : Fin N, (c • Γ) i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j : Fin N, w j ^ 2 := by
  intro L_op; rcases le_total 1 (Real.sqrt (matrixFrobSq Γ)) with hle | hle
  · rw [show L_op = |c| by simp [L_op, min_eq_left hle]]
    exact matrix_l2Op_le_of_symm_row_sum (smul_isSymm hΓ_symm c)
      (smul_row_abs_sum_le hΓ_inf le_rfl) (abs_nonneg c) w
  · rw [show L_op ^ 2 = c ^ 2 * matrixFrobSq Γ by
      simp [L_op, min_eq_right hle, mul_pow, sq_abs, Real.sq_sqrt (matrixFrobSq_nonneg Γ)],
      ← smul_frobSq Γ c]
    exact matrix_l2Op_le_frob (c • Γ) w

private lemma siteLocalField_sub_eq_extField_of_xi_eq {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    {θStar θ : ModelParam N T} (hxi_eq : θ.xi = θStar.xi) (z : Fin T → Fin N → Bool)
    (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) :
    siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i = extField (θ.sub θStar) z t xPrev i := by
  rw [siteLocalField_def, isingLocalField_def, ModelParam.sub_xi, hxi_eq, sub_self, zero_smul]; simp

private lemma condRadiusSq_eq_ising_R_sq {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    let A := (θ.xi - θStar.xi) • Γ
    let b := extField (θ.sub θStar) z t xPrev
    (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2) +
      (∑ i : Fin N, (∑ σ : Fin N → Bool, isingGibbsVec 1 (θStar.xi • Γ)
        (extField θStar z t xPrev) σ * (∑ j : Fin N, A i j * isingSpin (σ j) + b i)) ^ 2) =
      condRadiusSq Γ θStar θ z t xPrev := by
  intro A b; rw [condRadiusSq_def, smul_frobSq Γ (θ.xi - θStar.xi), add_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_)
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [stepProb_def, siteLocalField_def, isingLocalField_def, ModelParam.sub_xi]

private lemma condRadiusSq_nonneg {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    0 ≤ condRadiusSq Γ θStar θ z t xPrev := by
  rw [condRadiusSq_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (matrixFrobSq_nonneg Γ))

private lemma randDist_nonneg {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool)
    (x : Fin T → Fin N → Bool) : 0 ≤ randDist Γ θStar θ z x0 x := by
  rw [randDist_def]
  exact Finset.sum_nonneg fun t _ ↦ condRadiusSq_nonneg Γ θStar θ z t (prevState x0 x t)

private lemma condRadiusSq_pos_of_xi_ne {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) {θStar θ : ModelParam N T} (hxi_ne : θ.xi ≠ θStar.xi)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    0 < condRadiusSq Γ θStar θ z t xPrev := by
  rw [condRadiusSq_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (∑ xCurr : Fin N → Bool,
      stepProb Γ θStar z t xPrev xCurr * siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i),
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxi_ne)) (frobSq_pos_of_infNorm_eq_one hΓ_inf)]

end Helpers

/-! ### 2. Single-step Dobrushin Ising subroutines (Lemmas 11–14) -/
section StepSubroutines

/-- Lemma 11 (`\label{lem:anti-concentration}`): linear spin functional variance lower bound under
`stepProb Γ θStar z t xPrev` when `HasBoundedInteraction Γ θStar B` and `|θStar.xi| ≤ α < 1`. -/
theorem stepProb_linear_variance_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c > 0, ∀ {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar : ModelParam N T) (B : ℝ)
      (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) (a : Fin N → ℝ),
      HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
      Real.exp (-c * B) * ∑ i : Fin N, a i ^ 2 ≤
        ∑ σ : Fin N → Bool,
            stepProb Γ θStar z t xPrev σ * (∑ i : Fin N, a i * isingSpin (σ i)) ^ 2 -
          (∑ σ : Fin N → Bool,
            stepProb Γ θStar z t xPrev σ * ∑ i : Fin N, a i * isingSpin (σ i)) ^ 2 := by
  set γ : ℝ := (1 - α) / (1 + α) ^ 2
  have hγ_pos : 0 < γ := div_pos (by linarith) (sq_pos_of_pos (by linarith))
  refine ⟨16 + max 0 (-Real.log γ), by positivity, ?_⟩
  intro N T Γ θStar B z t xPrev a hBound hxi
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  rw [stepProb_def]
  have hvar := ising_linear_variance_ge (smul_isSymm hΓ_symm θStar.xi)
    (smul_diag_eq_zero hΓ_diag θStar.xi) (extField θStar z t xPrev) hα0 hα1
    (smul_row_abs_sum_le hΓ_inf hxi) (abs_extField_le_three_mul hBound z t xPrev) a
  refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hvar
  have hle_cosh : Real.cosh (α + 3 * B) ≤ Real.cosh (4 * B) := Real.cosh_le_cosh.mpr
    (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  have h1 : Real.exp (-(4 * B)) ≤ (Real.cosh (α + 3 * B))⁻¹ :=
    (exp_neg_le_inv_cosh (by linarith)).trans (inv_anti₀ (Real.cosh_pos _) hle_cosh)
  have hcosh_ge : Real.exp (-16 * B) ≤ (Real.cosh (α + 3 * B))⁻¹ ^ 4 := by
    rw [show -16 * B = ((4 : ℕ) : ℝ) * -(4 * B) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 4
  exact (exp_neg_le_const_mul_exp_neg (c₀ := 16) hγ_pos hB1).trans
    (mul_le_mul_of_nonneg_left hcosh_ge hγ_pos.le)

/-- Degenerate zero-radius vanishing lemma: when `matrixInfNorm Γ = 1` and
`condRadiusSq Γ θStar θ z t xPrev = 0`, both `scoreTerm` and `hessianLower` vanish identically. -/
theorem scoreTerm_eq_zero_of_condRadiusSq_eq_zero {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) {θStar θ : ModelParam N T} (B : ℝ)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool)
    (hR0 : condRadiusSq Γ θStar θ z t xPrev = 0) :
    θ.xi = θStar.xi ∧ (∀ σ, scoreTerm Γ θStar θ z t xPrev σ = 0) ∧
      ∀ σ, hessianLower Γ θStar θ B z t xPrev σ = 0 := by
  rw [condRadiusSq_def] at hR0
  have hsum_nn : 0 ≤ ∑ i : Fin N, (∑ xCurr : Fin N → Bool,
      stepProb Γ θStar z t xPrev xCurr * siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hxi_prod : (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ = 0 := by
    linarith [mul_nonneg (sq_nonneg (θ.xi - θStar.xi)) (matrixFrobSq_nonneg Γ)]
  have hxi_eq : θ.xi = θStar.xi := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hxi_prod).resolve_right (frobSq_pos_of_infNorm_eq_one hΓ_inf).ne'))
  have hsum_zero : ∑ i : Fin N, (∑ xCurr : Fin N → Bool,
      stepProb Γ θStar z t xPrev xCurr * siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i) ^ 2 =
      0 := by linarith
  have hlf_zero (σ : Fin N → Bool) (i : Fin N) :
      siteLocalField Γ (θ.sub θStar) z t xPrev σ i = 0 := by
    have hi := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum_zero i (Finset.mem_univ i))
    simp_rw [siteLocalField_sub_eq_extField_of_xi_eq Γ hxi_eq, ← Finset.sum_mul,
      stepProb_sum_eq_one, one_mul] at hi
    rw [siteLocalField_sub_eq_extField_of_xi_eq Γ hxi_eq, hi]
  exact ⟨hxi_eq, fun σ ↦ by rw [scoreTerm_def]; simp [hlf_zero σ],
    fun σ ↦ by rw [hessianLower_def]; simp [hlf_zero σ]⟩

/-- Lemma 12 (`\label{lem:ising_model_conc}`): repaired single-step tail concentration for
`scoreTerm` under `stepProb`, covering both `θ.xi ≠ θStar.xi` (Bernstein tail with operator norm
`L_op = |θ.xi - θStar.xi| * min 1 √‖Γ‖_F^2`) and `θ.xi = θStar.xi` (sub-Gaussian tail). -/
theorem stepProb_score_concentration {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c > 0, ∀ {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) (B : ℝ)
      (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool),
      HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
      0 < condRadiusSq Γ θStar θ z t xPrev →
      let L_op := |θ.xi - θStar.xi| * min 1 (Real.sqrt (matrixFrobSq Γ))
      ∀ u : ℝ, 0 ≤ u →
        finProb (stepProb Γ θStar z t xPrev)
          {σ | u ≤ |scoreTerm Γ θStar θ z t xPrev σ|} ≤
          2 * Real.exp (-Real.exp (-c * B) *
            if θ.xi = θStar.xi then u ^ 2 / condRadiusSq Γ θStar θ z t xPrev
            else min (u ^ 2 / condRadiusSq Γ θStar θ z t xPrev) (u / L_op)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hsc⟩ := ising_score_concentration.{0} hα0 hα1
  obtain ⟨c₂, hc₂, C₂, hC₂, hsc0⟩ := ising_score_concentration_zero.{0} hα0 hα1
  set c_a : ℝ := 3 * c₁ + max 0 (Real.log C₁); set c_b : ℝ := 3 * c₂ + max 0 (Real.log C₂)
  refine ⟨max c_a c_b, lt_max_of_lt_left (by positivity), ?_⟩
  intro N T Γ θStar θ B z t xPrev hBound hxi hR_pos L_op u hu; classical
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  by_cases hxi_eq : θ.xi = θStar.xi
  · simp only [hxi_eq, ↓reduceIte]
    set b : Fin N → ℝ := extField (θ.sub θStar) z t xPrev
    have hR_eq : condRadiusSq Γ θStar θ z t xPrev = ∑ i : Fin N, b i ^ 2 := by
      rw [condRadiusSq_def, hxi_eq, sub_self, zero_pow two_ne_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [siteLocalField_sub_eq_extField_of_xi_eq Γ hxi_eq, ← Finset.sum_mul,
        stepProb_sum_eq_one, one_mul, b]
    have hscore_abs (σ : Fin N → Bool) : |scoreTerm Γ θStar θ z t xPrev σ| =
        |∑ i : Fin N, b i * (isingSpin (σ i) -
          Real.tanh (isingLocalField (θStar.xi • Γ) (extField θStar z t xPrev) i σ))| := by
      rw [scoreTerm_def, ← abs_neg, ← Finset.sum_neg_distrib]
      refine congrArg abs (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [siteLocalField_sub_eq_extField_of_xi_eq Γ hxi_eq, siteLocalField_def]; ring
    rw [finProb_eq_sum_filter]; simp only [Set.mem_ofPred_eq, hscore_abs, stepProb_def]
    have h0 := hsc0 (θStar.xi • Γ) (extField θStar z t xPrev) (3 * B) (by linarith)
      (smul_isSymm hΓ_symm θStar.xi) (smul_diag_eq_zero hΓ_diag θStar.xi)
      (smul_row_abs_sum_le hΓ_inf hxi) (abs_extField_le_three_mul hBound z t xPrev)
      b (hR_eq ▸ hR_pos) u hu
    refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [← hR_eq]
    have hinv := (Real.exp_le_exp.mpr (by nlinarith [le_max_right c_a c_b] :
      -max c_a c_b * B ≤ -c_b * B)).trans (inv_const_mul_exp_ge_exp_neg hC₂ hB1)
    nlinarith [div_nonneg (sq_nonneg u) hR_pos.le]
  · simp only [hxi_eq, ↓reduceIte]
    set A : Matrix (Fin N) (Fin N) ℝ := (θ.xi - θStar.xi) • Γ
    set b : Fin N → ℝ := extField (θ.sub θStar) z t xPrev
    have hL_pos : 0 < L_op := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hxi_eq))
      (lt_min zero_lt_one (Real.sqrt_pos.mpr (frobSq_pos_of_infNorm_eq_one hΓ_inf)))
    have hR_eq := condRadiusSq_eq_ising_R_sq Γ θStar θ z t xPrev
    have hscore_abs (σ : Fin N → Bool) : |scoreTerm Γ θStar θ z t xPrev σ| =
        |∑ i : Fin N, (∑ j : Fin N, A i j * isingSpin (σ j) + b i) *
          (isingSpin (σ i) - Real.tanh (isingLocalField (θStar.xi • Γ)
            (extField θStar z t xPrev) i σ))| := by
      rw [scoreTerm_def, ← abs_neg, ← Finset.sum_neg_distrib]
      refine congrArg abs (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [siteLocalField_def, isingLocalField_def, ModelParam.sub_xi, A, b]; ring
    rw [finProb_eq_sum_filter]; simp only [Set.mem_ofPred_eq, hscore_abs, stepProb_def]
    have h0 := hsc (θStar.xi • Γ) (extField θStar z t xPrev) (3 * B) (by linarith)
      (smul_isSymm hΓ_symm θStar.xi) (smul_diag_eq_zero hΓ_diag θStar.xi)
      (smul_row_abs_sum_le hΓ_inf hxi) (abs_extField_le_three_mul hBound z t xPrev)
      A b L_op (smul_isSymm hΓ_symm _) (smul_diag_eq_zero hΓ_diag _) hL_pos
      (smul_l2Op_le_min_one_sqrt_frob hΓ_symm hΓ_inf _) (hR_eq.symm ▸ hR_pos) u hu
    rw [hR_eq] at h0
    refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hinv := (Real.exp_le_exp.mpr (by nlinarith [le_max_left c_a c_b] :
      -max c_a c_b * B ≤ -c_a * B)).trans (inv_const_mul_exp_ge_exp_neg hC₁ hB1)
    nlinarith [le_min (div_nonneg (sq_nonneg u) hR_pos.le) (div_nonneg hu hL_pos.le)]

/-- Exact vanishing of the centered Hessian term when `θ.xi = θStar.xi` (since `siteLocalField`
for `θ - θStar` reduces to `extField`, independent of the current configuration `σ`). -/
theorem hessianLower_sub_condExpect_eq_zero_of_xi_eq {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    {θStar θ : ModelParam N T} (hxi_eq : θ.xi = θStar.xi) (B : ℝ)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev σ : Fin N → Bool) :
    hessianLower Γ θStar θ B z t xPrev σ -
      ∑ τ : Fin N → Bool, stepProb Γ θStar z t xPrev τ *
        hessianLower Γ θStar θ B z t xPrev τ = 0 := by
  have hconst (τ : Fin N → Bool) : hessianLower Γ θStar θ B z t xPrev τ =
      (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 *
        ∑ i : Fin N, (extField (θ.sub θStar) z t xPrev i) ^ 2 := by
    rw [hessianLower_def]; simp_rw [siteLocalField_sub_eq_extField_of_xi_eq Γ hxi_eq]
  simp_rw [hconst, ← Finset.sum_mul, stepProb_sum_eq_one, one_mul, sub_self]

/-- Lemma 13 (`\label{lem:quadr_conc}`): repaired single-step Bernstein tail concentration for
the centered quadratic Hessian term `hessianLower - E[hessianLower]` under `stepProb` when
`θ.xi ≠ θStar.xi` (with `L_op = |θ.xi - θStar.xi| * min 1 √‖Γ‖_F^2 > 0`). -/
theorem stepProb_hessian_concentration {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c > 0, ∀ {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) (B : ℝ)
      (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool),
      HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α → θ.xi ≠ θStar.xi →
      let L_op := |θ.xi - θStar.xi| * min 1 (Real.sqrt (matrixFrobSq Γ))
      ∀ u : ℝ, 0 ≤ u →
        finProb (stepProb Γ θStar z t xPrev)
          {σ | u ≤ |hessianLower Γ θStar θ B z t xPrev σ -
            ∑ τ : Fin N → Bool, stepProb Γ θStar z t xPrev τ *
              hessianLower Γ θStar θ B z t xPrev τ|} ≤
          2 * Real.exp (-Real.exp (-c * B) *
            min (u ^ 2 / (L_op ^ 2 * condRadiusSq Γ θStar θ z t xPrev)) (u / L_op ^ 2)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hquad⟩ := ising_quadratic_concentration.{0} hα0 hα1
  refine ⟨3 * c₁ + max 0 (Real.log C₁), by positivity, ?_⟩
  intro N T Γ θStar θ B z t xPrev hBound hxi hxi_ne L_op u hu; classical
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  have hR_pos := condRadiusSq_pos_of_xi_ne hΓ_inf hxi_ne z t xPrev
  have hL_pos : 0 < L_op := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hxi_ne))
    (lt_min zero_lt_one (Real.sqrt_pos.mpr (frobSq_pos_of_infNorm_eq_one hΓ_inf)))
  set A : Matrix (Fin N) (Fin N) ℝ := (θ.xi - θStar.xi) • Γ
  set b : Fin N → ℝ := extField (θ.sub θStar) z t xPrev
  let Q : (Fin N → Bool) → ℝ :=
    fun σ ↦ ∑ i : Fin N, (∑ j : Fin N, A i j * isingSpin (σ j) + b i) ^ 2
  set μ := stepProb Γ θStar z t xPrev
  have hQ_eq (σ : Fin N → Bool) :
      hessianLower Γ θStar θ B z t xPrev σ = (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 * Q σ := by
    simp only [hessianLower_def, siteLocalField_def, isingLocalField_def,
      ModelParam.sub_xi, Q, A, b]
  have hκ_le_one : (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 ≤ 1 := by
    nlinarith [inv_le_one_of_one_le₀ (Real.one_le_cosh (4 * B)),
      inv_nonneg.mpr (Real.cosh_pos (4 * B)).le]
  have hsub : {σ : Fin N → Bool | u ≤ |hessianLower Γ θStar θ B z t xPrev σ -
        ∑ τ : Fin N → Bool, μ τ * hessianLower Γ θStar θ B z t xPrev τ|} ⊆
      {σ : Fin N → Bool | u ≤ |Q σ - ∑ τ : Fin N → Bool, μ τ * Q τ|} := fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq, hQ_eq] at hσ ⊢
    have hmean_eq : ∑ τ : Fin N → Bool, μ τ * ((1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 * Q τ) =
        (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 * ∑ τ : Fin N → Bool, μ τ * Q τ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmean_eq, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))] at hσ
    exact hσ.trans (mul_le_of_le_one_left (abs_nonneg _) hκ_le_one)
  refine (finProb_mono (stepProb_nonneg Γ θStar z t xPrev) hsub).trans ?_
  rw [finProb_eq_sum_filter]; simp only [Set.mem_ofPred_eq, μ, stepProb_def]
  have hR_eq := condRadiusSq_eq_ising_R_sq Γ θStar θ z t xPrev
  have h0 := hquad (θStar.xi • Γ) (extField θStar z t xPrev) (3 * B) (by linarith)
    (smul_isSymm hΓ_symm θStar.xi) (smul_diag_eq_zero hΓ_diag θStar.xi)
    (smul_row_abs_sum_le hΓ_inf hxi) (abs_extField_le_three_mul hBound z t xPrev)
    A b L_op (smul_isSymm hΓ_symm _) (smul_diag_eq_zero hΓ_diag _) hL_pos
    (smul_l2Op_le_min_one_sqrt_frob hΓ_symm hΓ_inf _) (hR_eq.symm ▸ hR_pos) u hu
  rw [hR_eq] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hinv := inv_const_mul_exp_ge_exp_neg (c₀ := c₁) hC₁ hB1
  nlinarith [le_min (div_nonneg (sq_nonneg u)
    (by positivity : 0 ≤ L_op ^ 2 * condRadiusSq Γ θStar θ z t xPrev))
    (div_nonneg hu (sq_nonneg L_op))]

/-- Lemma 14 (`\label{lem:affine_conc}`): Chatterjee sub-Gaussian tail concentration for any
non-constant affine spin functional under `stepProb Γ θStar z t xPrev`. -/
theorem stepProb_affine_concentration {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar : ModelParam N T} {B α : ℝ} (hα1 : α < 1)
    (hBound : HasBoundedInteraction Γ θStar B) (hxi : |θStar.xi| ≤ α)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool)
    (a : Fin N → ℝ) (b : ℝ) (ha : 0 < ∑ i : Fin N, a i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    finProb (stepProb Γ θStar z t xPrev)
      {σ | u ≤ |(∑ i : Fin N, a i * isingSpin (σ i) + b) -
        ∑ τ : Fin N → Bool, stepProb Γ θStar z t xPrev τ *
          (∑ i : Fin N, a i * isingSpin (τ i) + b)|} ≤
      2 * Real.exp (-((1 - α) / 4) * (u ^ 2 / ∑ i : Fin N, a i ^ 2)) := by
  classical
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨hΓ_symm, hΓ_diag, hΓ_inf, _⟩
  rw [finProb_eq_sum_filter]; simp only [Set.mem_ofPred_eq, stepProb_def]
  exact (ising_affine_concentration (smul_isSymm hΓ_symm θStar.xi)
    (smul_diag_eq_zero hΓ_diag θStar.xi) (extField θStar z t xPrev) hα1
    (smul_row_abs_sum_le hΓ_inf hxi) a b ha hu).trans_eq (by congr 2; field_simp [ha.ne'])

end StepSubroutines

/-! ### 3. Conditional expectation identities and lower bounds (Lemma 4) -/
section ConditionalExpectations

/-- Equation (13) (`\label{eq:score_mean}`): the single-step score term `scoreTerm` has conditional
expectation zero under `stepProb Γ θStar z t xPrev` whenever `Γ` is symmetric with zero diagonal. -/
theorem condExpect_scoreTerm_eq_zero {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t xPrev xCurr *
      scoreTerm Γ θStar θ z t xPrev xCurr = 0 := by
  set J : Matrix (Fin N) (Fin N) ℝ := θStar.xi • Γ
  set h : Fin N → ℝ := extField θStar z t xPrev
  set μ : (Fin N → Bool) → ℝ := isingGibbsVec 1 J h
  have hJ_symm : J.IsSymm := smul_isSymm hΓ_symm θStar.xi
  have hJ_diag : ∀ i, J i i = 0 := smul_diag_eq_zero hΓ_diag θStar.xi
  have hμ_pos : ∀ σ, 0 < μ σ := isingGibbsVec_pos 1 J h
  simp_rw [stepProb_def, scoreTerm_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let φ : (Fin N → Bool) → ℝ := fun σ ↦
    (Real.tanh (siteLocalField Γ θStar z t xPrev σ i) - isingSpin (σ i)) *
      siteLocalField Γ (θ.sub θStar) z t xPrev σ i
  have hinv : ∑ σ : Fin N → Bool, μ σ * (heatBathSite μ i *ᵥ φ) σ =
      ∑ σ : Fin N → Bool, μ σ * φ σ := by
    have h1 := l2Inner_mulVec_eq (isReversibleMeasure_heatBathSite μ i) (fun _ ↦ 1) φ
    have hrow (σ : Fin N → Bool) : (heatBathSite μ i *ᵥ fun _ ↦ 1) σ = 1 := by
      rw [heatBathSite_mulVec]; simpa only [mul_one] using sum_siteCondDist hμ_pos i σ
    simpa only [l2Inner_def, hrow, one_mul] using h1.symm
  change ∑ σ : Fin N → Bool, μ σ * φ σ = 0; rw [← hinv]
  refine Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_
  rw [heatBathSite_mulVec]
  have hlf1 (u : Bool) : siteLocalField Γ θStar z t xPrev (Function.update σ i u) i =
      isingLocalField J h i σ := by rw [siteLocalField_def, isingLocalField_update_self (hJ_diag i)]
  have hlf2 (u : Bool) : siteLocalField Γ (θ.sub θStar) z t xPrev (Function.update σ i u) i =
      siteLocalField Γ (θ.sub θStar) z t xPrev σ i := by
    simp only [siteLocalField_def,
      isingLocalField_update_self (smul_diag_eq_zero hΓ_diag (θ.sub θStar).xi i)]
  have he : ∑ u : Bool, siteCondDist μ i σ u * isingSpin u = Real.tanh (isingLocalField J h i σ) :=
    ising_cond_expect_spin_eq_tanh hJ_symm (hJ_diag i) h σ
  have hcond : ∑ u : Bool, siteCondDist μ i σ u *
      (Real.tanh (isingLocalField J h i σ) - isingSpin u) = 0 := by
    rw [show ∑ u : Bool, siteCondDist μ i σ u *
          (Real.tanh (isingLocalField J h i σ) - isingSpin u) =
        (∑ u : Bool, siteCondDist μ i σ u) * Real.tanh (isingLocalField J h i σ) -
          ∑ u : Bool, siteCondDist μ i σ u * isingSpin u by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul],
      sum_siteCondDist hμ_pos i σ, one_mul, he, sub_self]
  rw [show (∑ u : Bool, siteCondDist μ i σ u * φ (Function.update σ i u)) =
      siteLocalField Γ (θ.sub θStar) z t xPrev σ i * ∑ u : Bool, siteCondDist μ i σ u *
        (Real.tanh (isingLocalField J h i σ) - isingSpin u) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [φ, hlf1 u, hlf2 u, Function.update_self]; ring, hcond, mul_zero]

/-- Single-step conditional Hessian expectation lower bound:
`exp (-c₄ * B) * condRadiusSq ≤ E[hessianLower | G_{t-1}]` uniformly for `|θStar.xi| ≤ α < 1`. -/
theorem condExpect_hessianLower_ge_condRadiusSq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₄ > 0, ∀ {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) (B : ℝ)
      (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool),
      HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
      Real.exp (-c₄ * B) * condRadiusSq Γ θStar θ z t xPrev ≤
        ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t xPrev xCurr *
          hessianLower Γ θStar θ B z t xPrev xCurr := by
  obtain ⟨c_ac, hc_ac, hvar⟩ := stepProb_linear_variance_ge hα0 hα1
  refine ⟨c_ac + 9, by positivity, ?_⟩
  intro N T Γ θStar θ B z t xPrev hBound hxi
  have hB1 : 1 ≤ B := ((hasBoundedInteraction_iff Γ θStar B).mp hBound).2.2.2.1
  set μ := stepProb Γ θStar z t xPrev
  have hμ1 : ∑ σ : Fin N → Bool, μ σ = 1 := stepProb_sum_eq_one Γ θStar z t xPrev
  have hκ_ge : Real.exp (-9 * B) ≤ (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hhalf : Real.exp (-B) ≤ (1 / 2 : ℝ) := (Real.exp_le_exp.mpr (by linarith : -B ≤ -1)).trans
      (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he1)
    have hsech : Real.exp (-8 * B) ≤ (Real.cosh (4 * B))⁻¹ ^ 2 := by
      rw [show -8 * B = ((2 : ℕ) : ℝ) * -(4 * B) by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_inv_cosh (by linarith)) 2
    exact (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (-9 * B) = Real.exp (-B) * Real.exp (-8 * B)).trans_le
      (mul_le_mul hhalf hsech (Real.exp_pos _).le (by norm_num))
  have hsum_v_ge : Real.exp (-c_ac * B) * condRadiusSq Γ θStar θ z t xPrev ≤
      ∑ σ : Fin N → Bool, μ σ *
        ∑ i : Fin N, (siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 := by
    rw [show ∑ σ : Fin N → Bool, μ σ *
          ∑ i : Fin N, (siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 =
        ∑ i : Fin N, ∑ σ : Fin N → Bool,
          μ σ * (siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm, condRadiusSq_def, mul_add]
    have h1 : Real.exp (-c_ac * B) * (∑ i : Fin N, (∑ σ : Fin N → Bool,
          μ σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2) ≤
        ∑ i : Fin N, (∑ σ : Fin N → Bool,
          μ σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have h2 : Real.exp (-c_ac * B) * ((θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ) =
        ∑ i : Fin N, Real.exp (-c_ac * B) * ∑ j : Fin N, ((θ.xi - θStar.xi) * Γ i j) ^ 2 := by
      rw [← Finset.mul_sum, matrixFrobSq_def]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine (add_le_add h1 le_rfl).trans ?_; rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let l : (Fin N → Bool) → ℝ :=
      fun σ ↦ ∑ j : Fin N, ((θ.xi - θStar.xi) * Γ i j) * isingSpin (σ j)
    set bi : ℝ := extField (θ.sub θStar) z t xPrev i
    have hlf (σ : Fin N → Bool) : siteLocalField Γ (θ.sub θStar) z t xPrev σ i = l σ + bi := by
      simp only [siteLocalField_def, isingLocalField_def, ModelParam.sub_xi, Matrix.smul_apply,
        smul_eq_mul, l, bi]
    have hm : ∑ σ : Fin N → Bool, μ σ * (l σ + bi) = (∑ σ : Fin N → Bool, μ σ * l σ) + bi := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul]
    have hsq : ∑ σ : Fin N → Bool, μ σ * (l σ + bi) ^ 2 =
        (∑ σ : Fin N → Bool, μ σ * (l σ) ^ 2) +
          2 * bi * (∑ σ : Fin N → Bool, μ σ * l σ) + bi ^ 2 := by
      rw [show ∑ σ : Fin N → Bool, μ σ * (l σ + bi) ^ 2 = (∑ σ : Fin N → Bool, μ σ * (l σ) ^ 2) +
          (∑ σ : Fin N → Bool, μ σ * (2 * bi * l σ)) + ∑ σ : Fin N → Bool, μ σ * bi ^ 2 by
        simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ← Finset.sum_mul, hμ1, one_mul, show ∑ σ : Fin N → Bool, μ σ * (2 * bi * l σ) =
          2 * bi * ∑ σ : Fin N → Bool, μ σ * l σ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [hlf]
    linarith [hvar Γ θStar B z t xPrev (fun j ↦ (θ.xi - θStar.xi) * Γ i j) hBound hxi,
      show (∑ σ : Fin N → Bool, μ σ * (l σ + bi) ^ 2) - (∑ σ : Fin N → Bool, μ σ * (l σ + bi)) ^ 2 =
        (∑ σ : Fin N → Bool, μ σ * (l σ) ^ 2) - (∑ σ : Fin N → Bool, μ σ * l σ) ^ 2 by
          rw [hsq, hm]; ring]
  have hrhs_eq : ∑ σ : Fin N → Bool, μ σ * hessianLower Γ θStar θ B z t xPrev σ =
      ((1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2) * ∑ σ : Fin N → Bool, μ σ *
        ∑ i : Fin N, (siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 := by
    simp_rw [hessianLower_def]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs_eq, show -(c_ac + 9) * B = -9 * B + -c_ac * B by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul hκ_ge hsum_v_ge
    (mul_nonneg (Real.exp_pos _).le (condRadiusSq_nonneg Γ θStar θ z t xPrev)) (by positivity)

/-- Lemma 4 (`\label{lem:cond_means_lb}`): trajectory-summed conditional expectation lower bound
`exp (-c₄ * B) * randDist ≤ ∑_t E[scoreTerm + hessianLower | G_{t-1}]`. -/
theorem sum_condExpect_score_add_hessian_ge_randDist {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₄ > 0, ∀ {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) (B : ℝ)
      (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool),
      HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
      Real.exp (-c₄ * B) * randDist Γ θStar θ z x0 x ≤
        ∑ t : Fin T, ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
          (scoreTerm Γ θStar θ z t (prevState x0 x t) xCurr +
            hessianLower Γ θStar θ B z t (prevState x0 x t) xCurr) := by
  obtain ⟨c₄, hc₄, hhess⟩ := condExpect_hessianLower_ge_condRadiusSq hα0 hα1
  refine ⟨c₄, hc₄, fun Γ θStar θ B z x0 x hBound hxi ↦ ?_⟩
  have hB' := (hasBoundedInteraction_iff Γ θStar B).mp hBound
  rw [randDist_def, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
  simp_rw [mul_add, Finset.sum_add_distrib,
    condExpect_scoreTerm_eq_zero hB'.1 hB'.2.1 θStar θ z t (prevState x0 x t), zero_add]
  exact hhess Γ θStar θ B z t (prevState x0 x t) hBound hxi

end ConditionalExpectations

/-! ### 4. Trajectory martingale concentration with dyadic variance peeling (Lemma 5) -/
section MartingaleConcentration

private lemma sqrt_randDist_le_nine_mul {N T k : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar θ : ModelParam N T} {B : ℝ} (hΓ_inf : matrixInfNorm Γ = 1) (hB1 : 1 ≤ B)
    (hθStar : θStar ∈ paramSpace N T k B) (hθ : θ ∈ paramSpace N T k B)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    Real.sqrt (randDist Γ θStar θ z x0 x) ≤ 9 * B * Real.sqrt ((N : ℝ) * (T : ℝ)) := by
  have hB_nn : 0 ≤ B := by linarith
  have hstep (t : Fin T) :
      condRadiusSq Γ θStar θ z t (prevState x0 x t) ≤ 81 * B ^ 2 * (N : ℝ) := by
    set xPrev := prevState x0 x t
    have hmean_le (i : Fin N) : (∑ σ : Fin N → Bool,
        stepProb Γ θStar z t xPrev σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 ≤
        64 * B ^ 2 := by
      have habs : |∑ σ : Fin N → Bool,
          stepProb Γ θStar z t xPrev σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i| ≤ 8 * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, stepProb_sum_eq_one Γ θStar z t xPrev, one_mul]))
        rw [abs_mul, abs_of_nonneg (stepProb_nonneg Γ θStar z t xPrev σ)]
        refine mul_le_mul_of_nonneg_left ?_ (stepProb_nonneg Γ θStar z t xPrev σ)
        rw [siteLocalField_sub Γ θ θStar z t xPrev σ i]
        linarith [abs_sub (siteLocalField Γ θ z t xPrev σ i) (siteLocalField Γ θStar z t xPrev σ i),
          abs_siteLocalField_le hΓ_inf hθ z t xPrev σ i,
          abs_siteLocalField_le hΓ_inf hθStar z t xPrev σ i]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq; linarith
    have hsum_le : ∑ i : Fin N, (∑ σ : Fin N → Bool,
        stepProb Γ θStar z t xPrev σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 ≤
        64 * B ^ 2 * (N : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hmean_le i).trans_eq (by simp [nsmul_eq_mul]; ring)
    have hxi_abs : |θ.xi - θStar.xi| ≤ 2 * B := by
      linarith [abs_sub θ.xi θStar.xi, (mem_paramSpace_iff.mp hθ).2.2.1,
        (mem_paramSpace_iff.mp hθStar).2.2.1]
    have hxi_sq : (θ.xi - θStar.xi) ^ 2 ≤ 4 * B ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hxi_abs 2; rw [sq_abs] at h1; linarith
    have hxi_le : (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ ≤ 4 * B ^ 2 * (N : ℝ) :=
      (mul_le_mul hxi_sq (frobSq_le_card_of_infNorm_eq_one hΓ_inf)
        (matrixFrobSq_nonneg Γ) (by positivity)).trans_eq (by ring)
    rw [condRadiusSq_def]; linarith [show (0 : ℝ) ≤ B ^ 2 * (N : ℝ) by positivity]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 9 * B * Real.sqrt ((N : ℝ) * (T : ℝ))), randDist_def]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ) * (T : ℝ))]; ring

private lemma bernstein_exponent_le {w A₀ b₀ A₁ b₁ c : ℝ} (hw : 0 ≤ w) (hA₀ : 0 < A₀)
    (hb₀ : 0 < b₀) (hA : Real.exp c * A₀ ≤ A₁) (hb : Real.exp c * b₀ ≤ b₁) :
    (1 / 4 : ℝ) * min (w ^ 2 / A₁) (w / b₁) ≤
      Real.exp (-c) * min ((w / 2) ^ 2 / A₀) ((w / 2) / b₀) := by
  have hA₁ : 0 < A₁ := lt_of_lt_of_le (by positivity) hA
  have hb₁ : 0 < b₁ := lt_of_lt_of_le (by positivity) hb
  have ha : (1 / 4 : ℝ) * (w ^ 2 / A₁) ≤ Real.exp (-c) * ((w / 2) ^ 2 / A₀) := by
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg w) (mul_pos (Real.exp_pos c) hA₀) hA
    refine (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
    rw [Real.exp_neg]; field_simp [hA₀.ne', (Real.exp_pos c).ne']; ring
  have hb' : (1 / 4 : ℝ) * (w / b₁) ≤ Real.exp (-c) * ((w / 2) / b₀) := by
    have hdiv := div_le_div_of_nonneg_left hw (mul_pos (Real.exp_pos c) hb₀) hb
    have hhalf : (1 / 4 : ℝ) * (w / b₁) ≤ (1 / 2 : ℝ) * (w / b₁) := by
      linarith [div_nonneg hw hb₁.le]
    refine hhalf.trans ((mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq ?_)
    rw [Real.exp_neg]; field_simp [hb₀.ne', (Real.exp_pos c).ne']
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  exact min_le_min ha hb'

private lemma log_peeling_factor_le {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) :
    (Real.log (9 * Real.sqrt ((N : ℝ) * (T : ℝ))) / Real.log 2 + 2) * 2 ≤
      (14 / Real.log 2) * Real.log ((N : ℝ) * (T : ℝ)) := by
  have hM_ge2 : (2 : ℝ) ≤ (N : ℝ) * (T : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ N * T)
  set M : ℝ := (N : ℝ) * (T : ℝ)
  have hM_pos : 0 < M := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM_ge2
  have hsqrt_le : Real.sqrt M ≤ M :=
    (Real.sqrt_le_sqrt (by nlinarith : M ≤ M ^ 2)).trans_eq (Real.sqrt_sq hM_pos.le)
  have hM4 : (16 : ℝ) ≤ M ^ 4 :=
    (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hM_ge2 4)
  have h9_le : 9 * Real.sqrt M ≤ M ^ 5 :=
    (by nlinarith [Real.sqrt_nonneg M] : 9 * Real.sqrt M ≤ 16 * M).trans
      ((mul_le_mul_of_nonneg_right hM4 hM_pos.le).trans_eq (by ring))
  have hlog_le : Real.log (9 * Real.sqrt M) ≤ 5 * Real.log M :=
    (Real.log_le_log (by positivity) h9_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hdiv1 : Real.log (9 * Real.sqrt M) / Real.log 2 ≤ (5 / Real.log 2) * Real.log M :=
    (div_le_div_of_nonneg_right hlog_le hlog2_pos.le).trans_eq (by ring)
  have hdiv2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log M := by
    have h1 : (1 : ℝ) ≤ Real.log M / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
    linarith [show (2 / Real.log 2) * Real.log M = 2 * (Real.log M / Real.log 2) by ring]
  linarith [show (14 / Real.log 2) * Real.log M =
    ((5 / Real.log 2) * Real.log M + (2 / Real.log 2) * Real.log M) * 2 by ring]

private noncomputable def centeredScoreHessian {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev σ : Fin N → Bool) : ℝ :=
  scoreTerm Γ θStar θ z t xPrev σ + hessianLower Γ θStar θ B z t xPrev σ -
    ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t xPrev xCurr *
      (scoreTerm Γ θStar θ z t xPrev xCurr + hessianLower Γ θStar θ B z t xPrev xCurr)

private lemma stepProb_centered_mgf_exists {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c_tail > 0, ∃ C_all > 0,
      ∀ {N T k : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) (B : ℝ)
        (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool),
        HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        θStar ∈ paramSpace N T k B → θ ∈ paramSpace N T k B →
        ∀ μ : ℝ, |μ| ≤ 1 / (8 * Real.exp ((c_tail + 4) * B)) →
          ∑ σ : Fin N → Bool, stepProb Γ θStar z t xPrev σ *
              Real.exp (μ * centeredScoreHessian Γ θStar θ B z t xPrev σ) ≤
            Real.exp (C_all * μ ^ 2 *
              (Real.exp ((2 * c_tail + 4) * B) * condRadiusSq Γ θStar θ z t xPrev)) := by
  obtain ⟨c_sc, hc_sc, hsc⟩ := stepProb_score_concentration hα0 hα1
  obtain ⟨c_hs, hc_hs, hhs⟩ := stepProb_hessian_concentration hα0 hα1
  let c_tail : ℝ := max c_sc c_hs
  have hc_sc_le : c_sc ≤ c_tail := le_max_left c_sc c_hs
  have hc_hs_le : c_hs ≤ c_tail := le_max_right c_sc c_hs
  have hc_tail : 0 < c_tail := lt_of_lt_of_le hc_sc hc_sc_le
  let C_all : ℝ := max (bernsteinMgfConst 4 (1 / 4)) (subgaussianMgfConst 2 1)
  have hC_bern : bernsteinMgfConst 4 (1 / 4) ≤ C_all := le_max_left _ _
  have hC_subg : subgaussianMgfConst 2 1 ≤ C_all := le_max_right _ _
  have hC_all : 0 < C_all :=
    lt_of_lt_of_le (bernsteinMgfConst_pos (by norm_num) (by norm_num)) hC_bern
  refine ⟨c_tail, hc_tail, C_all, hC_all, ?_⟩
  intro N T k Γ θStar θ B z t xPrev hBound hxi hθStar hθ μ hμ
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let A_eff : ℝ := Real.exp ((2 * c_tail + 4) * B) * condRadiusSq Γ θStar θ z t xPrev
  have hD_simp (σ : Fin N → Bool) :
      centeredScoreHessian Γ θStar θ B z t xPrev σ = scoreTerm Γ θStar θ z t xPrev σ +
        (hessianLower Γ θStar θ B z t xPrev σ -
          ∑ τ : Fin N → Bool, stepProb Γ θStar z t xPrev τ *
            hessianLower Γ θStar θ B z t xPrev τ) := by
    rw [centeredScoreHessian]; simp_rw [mul_add, Finset.sum_add_distrib,
      condExpect_scoreTerm_eq_zero hΓ_symm hΓ_diag θStar θ z t xPrev, zero_add]; ring
  have hD_mean : ∑ σ : Fin N → Bool,
      stepProb Γ θStar z t xPrev σ * centeredScoreHessian Γ θStar θ B z t xPrev σ = 0 := by
    simp_rw [hD_simp, mul_add, Finset.sum_add_distrib,
      condExpect_scoreTerm_eq_zero hΓ_symm hΓ_diag θStar θ z t xPrev, zero_add,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      stepProb_sum_eq_one Γ θStar z t xPrev, one_mul, sub_self]
  by_cases hxi_eq : θ.xi = θStar.xi
  · have hD_sc (σ : Fin N → Bool) :
        centeredScoreHessian Γ θStar θ B z t xPrev σ = scoreTerm Γ θStar θ z t xPrev σ := by
      rw [hD_simp, hessianLower_sub_condExpect_eq_zero_of_xi_eq Γ hxi_eq, add_zero]
    have hA_nn : 0 ≤ A_eff :=
      mul_nonneg (Real.exp_pos _).le (condRadiusSq_nonneg Γ θStar θ z t xPrev)
    have hstep := tail_to_mgf_subgaussian_of_nonneg (stepProb Γ θStar z t xPrev)
      (centeredScoreHessian Γ θStar θ B z t xPrev) (C := 2) (c := 1) (A := A_eff) μ
      (stepProb_nonneg Γ θStar z t xPrev) (stepProb_sum_eq_one Γ θStar z t xPrev)
      hD_mean (by norm_num) (by norm_num) hA_nn
      (fun hA0 σ _ ↦ by
        rw [hD_sc]; exact (scoreTerm_eq_zero_of_condRadiusSq_eq_zero hΓ_inf B z t xPrev
          ((mul_eq_zero.mp hA0).resolve_left (Real.exp_pos _).ne')).2.1 σ)
      (fun hA_pos w hw ↦ by
        have hR_pos := pos_of_mul_pos_right hA_pos (Real.exp_pos _).le
        simp_rw [hD_sc]
        have h0 := hsc Γ θStar θ B z t xPrev hBound hxi hR_pos w hw
        simp only [hxi_eq, ↓reduceIte] at h0
        refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hexp_le : c_sc * B ≤ (2 * c_tail + 4) * B :=
          mul_le_mul_of_nonneg_right (by linarith [hc_sc_le, hc_tail]) hB_pos.le
        have hA_ge : Real.exp (c_sc * B) * condRadiusSq Γ θStar θ z t xPrev ≤ A_eff :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hR_pos.le
        have hdiv : w ^ 2 / A_eff ≤
            Real.exp (-c_sc * B) * (w ^ 2 / condRadiusSq Γ θStar θ z t xPrev) :=
          (div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) hA_ge).trans_eq
            (by rw [exp_neg_mul]; field_simp [hR_pos.ne', (Real.exp_pos (c_sc * B)).ne'])
        linarith)
    exact hstep.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_subg (sq_nonneg μ)) hA_nn))
  · let L_op : ℝ := |θ.xi - θStar.xi| * min 1 (Real.sqrt (matrixFrobSq Γ))
    let b_eff : ℝ := Real.exp ((c_tail + 2) * B) * L_op
    let R_sq : ℝ := condRadiusSq Γ θStar θ z t xPrev
    have hR_pos : 0 < R_sq := condRadiusSq_pos_of_xi_ne hΓ_inf hxi_eq z t xPrev
    have hL_pos : 0 < L_op := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hxi_eq))
      (lt_min zero_lt_one (Real.sqrt_pos.mpr (frobSq_pos_of_infNorm_eq_one hΓ_inf)))
    have hxi_abs : |θ.xi - θStar.xi| ≤ 2 * B := by
      have h1 := (mem_paramSpace_iff.mp hθ).2.2.1
      have h2 := (mem_paramSpace_iff.mp hθStar).2.2.1
      linarith [abs_sub θ.xi θStar.xi]
    have hL_le_exp : L_op ≤ Real.exp (2 * B) := by
      have hmin : min 1 (Real.sqrt (matrixFrobSq Γ)) ≤ 1 := min_le_left _ _
      have h1 : L_op ≤ |θ.xi - θStar.xi| * 1 :=
        mul_le_mul_of_nonneg_left hmin (abs_nonneg _)
      linarith [Real.add_one_le_exp (2 * B)]
    have hL_sq_le_exp : L_op ^ 2 ≤ Real.exp (4 * B) :=
      (pow_le_pow_left₀ hL_pos.le hL_le_exp 2).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    have hL_le_R : L_op ^ 2 ≤ R_sq := by
      have h1 : L_op ^ 2 ≤ (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ := by
        dsimp only [L_op]; rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (le_min zero_le_one (Real.sqrt_nonneg _)) (min_le_right _ _) 2
            ).trans_eq (Real.sq_sqrt (matrixFrobSq_nonneg Γ))) (sq_nonneg _)
      dsimp only [R_sq]; rw [condRadiusSq_def]
      have hnn : 0 ≤ ∑ i : Fin N, (∑ σ : Fin N → Bool,
          stepProb Γ θStar z t xPrev σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hb_sq_le : b_eff ^ 2 ≤ A_eff := by
      dsimp only [b_eff, A_eff]; rw [mul_pow, ← Real.exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * ((c_tail + 2) * B) = (2 * c_tail + 4) * B by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hL_le_R (Real.exp_pos _).le
    have hb_eff_le_peel : b_eff ≤ Real.exp ((c_tail + 4) * B) :=
      (mul_le_mul_of_nonneg_left hL_le_exp (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hμ_le : |μ| ≤ (1 / 4 : ℝ) / (2 * b_eff) := by
      refine hμ.trans ?_
      rw [show (1 / 4 : ℝ) / (2 * b_eff) = 1 / (8 * b_eff) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hbtail (w : ℝ) (hw : 0 ≤ w) :
        finProb (stepProb Γ θStar z t xPrev)
          {σ | w ≤ |centeredScoreHessian Γ θStar θ B z t xPrev σ|} ≤
          4 * Real.exp (-(1 / 4 : ℝ) * min (w ^ 2 / A_eff) (w / b_eff)) := by
      have h0_sc := hsc Γ θStar θ B z t xPrev hBound hxi hR_pos (w / 2) (by linarith)
      simp only [hxi_eq, ↓reduceIte] at h0_sc
      have h0_hs := hhs Γ θStar θ B z t xPrev hBound hxi hxi_eq (w / 2) (by linarith)
      clear hsc hhs
      let S := scoreTerm Γ θStar θ z t xPrev
      let Hc : (Fin N → Bool) → ℝ := fun σ ↦ hessianLower Γ θStar θ B z t xPrev σ -
        ∑ τ : Fin N → Bool, stepProb Γ θStar z t xPrev τ * hessianLower Γ θStar θ B z t xPrev τ
      have hp_nn := stepProb_nonneg Γ θStar z t xPrev
      have hsub : {σ : Fin N → Bool | w ≤ |centeredScoreHessian Γ θStar θ B z t xPrev σ|} ⊆
          {σ | w / 2 ≤ |S σ|} ∪ {σ | w / 2 ≤ |Hc σ|} := fun σ hσ ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, hD_simp] at hσ ⊢
        by_contra hnot; push Not at hnot; linarith [abs_add_le (S σ) (Hc σ), hnot.1, hnot.2]
      have h1 : finProb (stepProb Γ θStar z t xPrev) {σ | w / 2 ≤ |S σ|} ≤
          2 * Real.exp (-(1 / 4 : ℝ) * min (w ^ 2 / A_eff) (w / b_eff)) := by
        refine h0_sc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have he1 : c_sc * B ≤ (2 * c_tail + 4) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
        have he2 : c_sc * B ≤ (c_tail + 2) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
        have hle := bernstein_exponent_le (A₁ := A_eff) (b₁ := b_eff)
          (c := c_sc * B) hw hR_pos hL_pos
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he1) hR_pos.le)
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he2) hL_pos.le)
        rw [show -(c_sc * B) = -c_sc * B by ring] at hle; linarith
      have h2 : finProb (stepProb Γ θStar z t xPrev) {σ | w / 2 ≤ |Hc σ|} ≤
          2 * Real.exp (-(1 / 4 : ℝ) * min (w ^ 2 / A_eff) (w / b_eff)) := by
        refine h0_hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have he1 : (c_hs + 4) * B ≤ (2 * c_tail + 4) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
        have he2 : (c_hs + 2) * B ≤ (c_tail + 2) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
        have hA_ge : Real.exp (c_hs * B) * (L_op ^ 2 * R_sq) ≤ A_eff := by
          have hexp : Real.exp (c_hs * B) * L_op ^ 2 ≤ Real.exp ((2 * c_tail + 4) * B) :=
            (mul_le_mul_of_nonneg_left hL_sq_le_exp (Real.exp_pos _).le).trans
              ((by rw [← Real.exp_add]; congr 1; ring :
                Real.exp (c_hs * B) * Real.exp (4 * B) = Real.exp ((c_hs + 4) * B)).trans_le
                (Real.exp_le_exp.mpr he1))
          exact (by ring : Real.exp (c_hs * B) * (L_op ^ 2 * R_sq) =
            (Real.exp (c_hs * B) * L_op ^ 2) * R_sq).trans_le
            (mul_le_mul_of_nonneg_right hexp hR_pos.le)
        have hb_ge : Real.exp (c_hs * B) * L_op ^ 2 ≤ b_eff := by
          have hexp : Real.exp (c_hs * B) * L_op ≤ Real.exp ((c_tail + 2) * B) :=
            (mul_le_mul_of_nonneg_left hL_le_exp (Real.exp_pos _).le).trans
              ((by rw [← Real.exp_add]; congr 1; ring :
                Real.exp (c_hs * B) * Real.exp (2 * B) = Real.exp ((c_hs + 2) * B)).trans_le
                (Real.exp_le_exp.mpr he2))
          exact (by ring : Real.exp (c_hs * B) * L_op ^ 2 =
            (Real.exp (c_hs * B) * L_op) * L_op).trans_le
            (mul_le_mul_of_nonneg_right hexp hL_pos.le)
        have hle := bernstein_exponent_le (A₁ := A_eff) (b₁ := b_eff)
          (c := c_hs * B) hw (by positivity) (by positivity) hA_ge hb_ge
        rw [show -(c_hs * B) = -c_hs * B by ring] at hle; linarith
      linarith [(finProb_mono hp_nn hsub).trans
        ((finProb_union_le hp_nn _ _).trans (add_le_add h1 h2))]
    have hstep := tail_to_mgf_bernstein (stepProb Γ θStar z t xPrev)
      (centeredScoreHessian Γ θStar θ B z t xPrev)
      (C := 4) (c := 1 / 4) (A := A_eff) (b := b_eff) (lam := μ)
      (stepProb_nonneg Γ θStar z t xPrev) (stepProb_sum_eq_one Γ θStar z t xPrev)
      hD_mean (by norm_num) (by norm_num) (by positivity) (by positivity) hb_sq_le
      hbtail hμ_le
    exact hstep.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_bern (sq_nonneg μ)) (by positivity)))

/-- Lemma 5 (`\label{lem:martingale_conc}`): high-probability self-normalized martingale
concentration of `∑_t (scoreTerm + hessianLower - E[scoreTerm + hessianLower | G_{t-1}])` at
radius `√randDist`, with constants `c₅, c₅', C₅ > 0` depending only on the Dobrushin margin
`α < 1` (independent of `B, N, T`). -/
theorem martingale_conc_score_add_hessian {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₅ > 0, ∃ c₅' > 0, ∃ C₅ > 0,
      ∀ {N T k : ℕ}, 1 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar θ : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        θStar ∈ paramSpace N T k B → θ ∈ paramSpace N T k B →
        ∀ u₅ : ℝ, 0 ≤ u₅ →
          1 - C₅ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-c₅' * u₅ ^ 2) ≤
            finProb (trajProb Γ θStar z x0)
              {x | |∑ t : Fin T,
                  (scoreTerm Γ θStar θ z t (prevState x0 x t) (x t) +
                    hessianLower Γ θStar θ B z t (prevState x0 x t) (x t) -
                    ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
                      (scoreTerm Γ θStar θ z t (prevState x0 x t) xCurr +
                        hessianLower Γ θStar θ B z t (prevState x0 x t) xCurr))| ≤
                Real.exp (c₅ * B) *
                  max (u₅ * Real.sqrt (randDist Γ θStar θ z x0 x)) (u₅ ^ 2)} := by
  obtain ⟨c_tail, hc_tail, C_all, hC_all, hmgf_step⟩ := stepProb_centered_mgf_exists hα0 hα1
  let c_pre : ℝ := min (1 / (4 * C_all)) (1 / 16)
  have hc_pre : 0 < c_pre := lt_min (by positivity) (by norm_num)
  let c₅ : ℝ := c_tail + 4; let c₅' : ℝ := c_pre / 4
  have hc₅' : 0 < c₅' := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₅ : ℝ := max ((Real.log 2)⁻¹ * Real.exp c₅') (14 / Real.log 2)
  have hC₅_pos : 0 < C₅ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c₅, by positivity, c₅', hc₅', C₅, hC₅_pos, ?_⟩
  intro N T k hT Γ θStar θ B z x0 hBound hxi hθStar hθ u₅ hu₅
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨_, hΓ_diag, hΓ_inf, hB1, _⟩
  have hN2 : 2 ≤ N := two_le_of_diag_zero_of_infNorm_eq_one hΓ_diag hΓ_inf
  have hNT2 : (2 : ℝ) ≤ (N : ℝ) * (T : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ N * T)
  have hlog_ge : Real.log 2 ≤ Real.log ((N : ℝ) * (T : ℝ)) := Real.log_le_log (by norm_num) hNT2
  by_cases hu1 : u₅ ≤ 1
  · have hexp_ge : Real.exp (-c₅') ≤ Real.exp (-c₅' * u₅ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [show u₅ ^ 2 ≤ 1 by nlinarith])
    have hC₅_1 : (Real.log 2)⁻¹ * Real.exp c₅' ≤ C₅ := le_max_left _ _
    have hprod_ge1 : 1 ≤ C₅ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-c₅' * u₅ ^ 2) := by
      have hbase : 1 = ((Real.log 2)⁻¹ * Real.exp c₅') * Real.log 2 * Real.exp (-c₅') := by
        rw [show ((Real.log 2)⁻¹ * Real.exp c₅') * Real.log 2 * Real.exp (-c₅') =
            ((Real.log 2)⁻¹ * Real.log 2) * (Real.exp c₅' * Real.exp (-c₅')) by ring,
          inv_mul_cancel₀ hlog2_pos.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact hbase.trans_le (mul_le_mul (mul_le_mul hC₅_1 hlog_ge hlog2_pos.le hC₅_pos.le)
        hexp_ge (Real.exp_pos _).le (mul_nonneg hC₅_pos.le (hlog2_pos.le.trans hlog_ge)))
    linarith [finProb_nonneg (trajProb_nonneg Γ θStar z x0)
      {x | |∑ t : Fin T, (scoreTerm Γ θStar θ z t (prevState x0 x t) (x t) +
          hessianLower Γ θStar θ B z t (prevState x0 x t) (x t) -
          ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
            (scoreTerm Γ θStar θ z t (prevState x0 x t) xCurr +
              hessianLower Γ θStar θ B z t (prevState x0 x t) xCurr))| ≤
        Real.exp (c₅ * B) * max (u₅ * Real.sqrt (randDist Γ θStar θ z x0 x)) (u₅ ^ 2)}]
  · push Not at hu1
    let D : Fin T → (Fin N → Bool) → (Fin N → Bool) → ℝ :=
      centeredScoreHessian Γ θStar θ B z
    let A_eff : Fin T → (Fin N → Bool) → ℝ := fun t xPrev ↦
      Real.exp ((2 * c_tail + 4) * B) * condRadiusSq Γ θStar θ z t xPrev
    let b_peel : ℝ := Real.exp (c₅ * B)
    have hb_peel_pos : 0 < b_peel := Real.exp_pos _
    let lam_max : ℝ := 1 / (8 * b_peel)
    let S_val : (Fin T → Fin N → Bool) → ℝ := fun x ↦ ∑ t : Fin T, D t (prevState x0 x t) (x t)
    let V_val : (Fin T → Fin N → Bool) → ℝ := fun x ↦ ∑ t : Fin T, A_eff t (prevState x0 x t)
    have hV_eq (x : Fin T → Fin N → Bool) :
        V_val x = Real.exp ((2 * c_tail + 4) * B) * randDist Γ θStar θ z x0 x := by
      simp only [V_val, A_eff, ← Finset.mul_sum, randDist_def]
    have hsqrt_V (x : Fin T → Fin N → Bool) :
        Real.sqrt (V_val x) =
          Real.exp ((c_tail + 2) * B) * Real.sqrt (randDist Γ θStar θ z x0 x) := by
      rw [hV_eq, Real.sqrt_mul (Real.exp_pos _).le,
        show (2 * c_tail + 4) * B = (2 : ℕ) * ((c_tail + 2) * B) by push_cast; ring,
        Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le]
    let v₀ : ℝ := Real.exp ((c_tail + 2) * B) * B
    let J : ℝ := Real.exp ((c_tail + 2) * B) * (9 * B * Real.sqrt ((N : ℝ) * (T : ℝ)))
    have hJ_ge : v₀ ≤ J := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hsqrt_ge1 : 1 ≤ Real.sqrt ((N : ℝ) * (T : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hfloor : v₀ ≤ b_peel * u₅ := by
      have hB_le : B ≤ Real.exp (2 * B) := by linarith [Real.add_one_le_exp (2 * B)]
      have hv₀_le_b : v₀ ≤ b_peel := (mul_le_mul_of_nonneg_left hB_le (Real.exp_pos _).le).trans_eq
        (by dsimp only [b_peel, c₅]; rw [← Real.exp_add]; congr 1; ring)
      exact hv₀_le_b.trans (le_mul_of_one_le_right hb_peel_pos.le hu1.le)
    have hpeel := martingale_mgf_peeling_log (trajProb Γ θStar z x0) S_val V_val
      (v₀ := v₀) (J := J) (b := b_peel) (K := 2) (c := c_pre) (u := u₅)
      (trajProb_nonneg Γ θStar z x0)
      (fun x ↦ by rw [hV_eq]; exact mul_nonneg (Real.exp_pos _).le (randDist_nonneg _ _ _ _ _ _))
      (fun x ↦ by
        rw [hsqrt_V]
        exact mul_le_mul_of_nonneg_left
          (sqrt_randDist_le_nine_mul hΓ_inf hB1 hθStar hθ z x0 x) (Real.exp_pos _).le)
      (by positivity) hJ_ge hb_peel_pos.le (by norm_num) hc_pre.le (by linarith) hfloor
      (fun u' hu' v hv ↦ by
        rw [trajProb_def]
        have hpre := martingale_bernstein_pre_peeling x0 (stepProb Γ θStar z) D A_eff
          (C := C_all) (lam_max := lam_max) (b := b_peel) (u := u') (v := v)
          (fun t _ _ ↦ stepProb_nonneg Γ θStar z t _ _) hC_all (by positivity)
          hb_peel_pos hu'.le hv
          (fun μ hμ t xPrev ↦ hmgf_step Γ θStar θ B z t xPrev hBound hxi hθStar hθ μ hμ)
        rwa [show lam_max * b_peel / 2 = 1 / 16 by
          dsimp only [lam_max]; field_simp [hb_peel_pos.ne']; norm_num] at hpre)
    rw [show J / v₀ = 9 * Real.sqrt ((N : ℝ) * (T : ℝ)) by
      dsimp only [J, v₀]; field_simp [(Real.exp_pos ((c_tail + 2) * B)).ne', (by linarith : B ≠ 0)]]
      at hpeel
    let G : Set (Fin T → Fin N → Bool) := {x | |S_val x| ≤
      Real.exp (c₅ * B) * max (u₅ * Real.sqrt (randDist Γ θStar θ z x0 x)) (u₅ ^ 2)}
    have hcompl_sub : Gᶜ ⊆ {x | max (u₅ * Real.sqrt (V_val x)) (b_peel * u₅ ^ 2) ≤ |S_val x|} := by
      intro x hx; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      refine le_trans ?_ hx.le; rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      refine max_le_max ?_ le_rfl; rw [hsqrt_V, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp only [c₅]; linarith))
        (mul_nonneg hu₅ (Real.sqrt_nonneg _))
    have hbad_le : finProb (trajProb Γ θStar z x0) Gᶜ ≤
        C₅ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-c₅' * u₅ ^ 2) := by
      refine (finProb_mono (trajProb_nonneg Γ θStar z x0) hcompl_sub).trans (hpeel.trans ?_)
      exact mul_le_mul_of_nonneg_right ((log_peeling_factor_le hN2 hT).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hlog2_pos.le.trans hlog_ge)))
        (Real.exp_pos _).le
    change _ ≤ finProb (trajProb Γ θStar z x0) G
    linarith [finProb_compl (trajProb_sum_eq_one Γ θStar z x0) G]

end MartingaleConcentration

end Papers.arxiv_2607_14940
