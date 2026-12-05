module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12069.CodingScheme

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Stochastic Corollary, ARMA(1,1) Maximal DARE, and Joint Non-Vacuity Witness

Formalizes the probabilistic `m_i = 0` almost-surely corollary of Theorem 1,
uniqueness and maximality of the zero filtering DARE solution for minimum-phase $\mathrm{ARMA}(1,1)$
channels (Section II-D Example 1), and a concrete joint non-vacuity witness verifying that all
standing assumptions (`IsSchurStable`, PSD disturbance covariance, `IsMaximalFilteringDARE`,
`IsNonWhiteObserver`, `IsOptimalPair`, tight Riccati LMI, vanishing $M = 0$, positive rate below
capacity, and `exists_doubly_exponential_sk_scheme`) are jointly inhabited on a non-degenerate
$\mathrm{ARMA}(1,1)$ channel ($\alpha = 1/2$, $\beta = 0$, $P = 81/400$, $\Gamma = 27/100$,
$\widehat{\Sigma} = 9/25$).

## Main declarations

- `Papers.arxiv_2609_12069.stationaryInputLaw_ae_eq_of_isOptimalPair`.
- `Papers.arxiv_2609_12069.isMaximalFilteringDARE_zero_arma11`.
- `Papers.arxiv_2609_12069.arma11_ex_isOptimalPair`,
  `Papers.arxiv_2609_12069.arma11_joint_nonvacuity_and_sk_scheme`.

## Source correspondence

- Section III Theorem 1 (`\label{thm:main}`, `\eqref{eq:policy_M0}`):
  `stationaryInputLaw_ae_eq_of_isOptimalPair`.
- Section II-D Example 1 & Section III-A Proposition 1:
  `isMaximalFilteringDARE_zero_arma11`, `arma11_ex_isOptimalPair`,
  `arma11_joint_nonvacuity_and_sk_scheme`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2609_12069

/-- If a zero-mean Gaussian random variable `m` has variance `feedbackIndepVar P Γ Sigmahat` at an
optimal pair `(Γ, Sigmahat)`, then `m = 0` almost surely and `stationaryInputLaw` reduces almost
surely to the purely feedback-driven policy. -/
theorem stationaryInputLaw_ae_eq_of_isOptimalPair {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hnw : IsNonWhiteObserver F H Kp) (hΨ : 0 < Ψ)
    (hopt : IsOptimalPair F H Kp Ψ P Γ Sigmahat)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω} {m : Ω → ℝ}
    (hM_nn : 0 ≤ feedbackIndepVar P Γ Sigmahat)
    (hm : HasLaw m (gaussianReal 0 ⟨feedbackIndepVar P Γ Sigmahat, hM_nn⟩) Prob)
    (shat shathat : Ω → Fin d → ℝ) :
    (m =ᵐ[Prob] 0) ∧
      (∀ᵐ ω ∂Prob, stationaryInputLaw Γ Sigmahat (shat ω) (shathat ω) (m ω) =
        ((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ (shat ω - shathat ω)) 0) := by
  have : IsProbabilityMeasure (gaussianReal 0 ⟨feedbackIndepVar P Γ Sigmahat, hM_nn⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨feedbackIndepVar P Γ Sigmahat, hM_nn⟩
  have : IsProbabilityMeasure Prob := hm.isProbabilityMeasure
  have hM : feedbackIndepVar P Γ Sigmahat = 0 :=
    feedbackIndepVar_eq_zero_of_isOptimalPair hF hnw hΨ hopt
  have hvar : (⟨feedbackIndepVar P Γ Sigmahat, hM_nn⟩ : ℝ≥0) = 0 := NNReal.eq hM
  have hm' : HasLaw m (gaussianReal 0 0) Prob :=
    (congrArg (fun v : ℝ≥0 ↦ HasLaw m (gaussianReal 0 v) Prob) hvar).mp hm
  rw [gaussianReal_zero_var, hasLaw_dirac_iff] at hm'
  refine ⟨hm', hm'.mono fun ω hω ↦ ?_⟩
  change m ω = 0 at hω
  rw [stationaryInputLaw_def, hω, add_zero]

/-- For every minimum-phase $\mathrm{ARMA}(1,1)$ noise model ($|\alpha| < 1$), $\Sigma = 0$ is the
unique (hence maximal) positive-semidefinite solution to the filtering DARE. -/
theorem isMaximalFilteringDARE_zero_arma11 {α β : ℝ} (hα : |α| < 1) :
    IsMaximalFilteringDARE (arma11F β) arma11G (arma11H α β) (RMat 1) (RMat 1) 1 0 := by
  refine ⟨isFilteringDARE_zero_of_psd_realization _ _ _ one_ne_zero,
    fun Sigma' ⟨hS_psd, hS_eq⟩ ↦ ?_⟩
  set s : ℝ := Sigma' 0 0
  have hs_nn : 0 ≤ s := hS_psd.diag_nonneg
  have hstep := congrFun (congrFun hS_eq 0) 0
  simp only [filteringRiccatiStep_def, kalmanGainP_def, kalmanPsi_def] at hstep
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    transpose_apply, arma11F_apply, arma11G_apply, arma11H_apply, RMat_apply, Fin.sum_univ_one,
    smul_eq_mul, mul_one] at hstep
  change (-β * s * -β + 1 - ((α - β) * s * (α - β) + 1) *
    ((((α - β) * s * (α - β) + 1)⁻¹ * (-β * s * (α - β) + 1)) *
      (((α - β) * s * (α - β) + 1)⁻¹ * (-β * s * (α - β) + 1)))) = s at hstep
  have hden_pos : 0 < (α - β) * s * (α - β) + 1 := by nlinarith [sq_nonneg (α - β)]
  have hden_ne : (α - β) * s * (α - β) + 1 ≠ 0 := hden_pos.ne'
  have hpoly : s * ((α - β) ^ 2 * s + (1 - α ^ 2)) = 0 := by
    have hmul := congrArg (· * ((α - β) * s * (α - β) + 1)) hstep
    field_simp [hden_ne] at hmul
    nlinarith
  have hfac_pos : 0 < (α - β) ^ 2 * s + (1 - α ^ 2) := by
    have hα_lt := abs_lt.mp hα
    nlinarith [sq_nonneg (α - β)]
  have hs0 : s = 0 := (mul_eq_zero.mp hpoly).resolve_right hfac_pos.ne'
  have hS0 : Sigma' = 0 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact hs0
  rw [hS0, sub_zero]
  exact PosSemidef.zero

/-- On the $\mathrm{ARMA}(1,1)$ channel ($\alpha = 1/2$, $\beta = 0$) at power $P = 81/400$, the
pair $(\Gamma, \widehat{\Sigma}) = (27/100, 9/25)$ is optimal for the feedback-capacity convex
program, achieves tight Schur LMI $\mathrm{Schur}(\mathcal{L}(Q)) = 0$, has vanishing
feedback-independent variance $M = 0$, and attains capacity $\log(5/4)$. -/
theorem arma11_ex_isOptimalPair :
    let F := arma11F 0; let G := arma11G; let H := arma11H (1 / 2) 0
    let Kp := kalmanGainP F G H (RMat 1) 1 0; let Ψ := kalmanPsi H 1 0
    let P : ℝ := 81 / 400; let Γ := RMat (27 / 100); let Sigmahat := RMat (9 / 25)
    IsOptimalPair F H Kp Ψ P Γ Sigmahat ∧
      schurLMI F H Kp Ψ P Γ Sigmahat = 0 ∧
      feedbackIndepVar P Γ Sigmahat = 0 ∧
      capacityObj H Ψ P Γ Sigmahat = Real.log (5 / 4) := by
  intro F G H Kp Ψ P Γ Sigmahat
  have hKp : Kp = RMat 1 := by
    dsimp only [Kp, G]; rw [kalmanGainP_zero_of_psd_realization F arma11G H one_ne_zero]
    ext i j; simp
  have hΨ : Ψ = 1 := kalmanPsi_zero H 1
  have hF : F = 0 := by ext i j; simp [F]
  have hH : H = RMat (1 / 2) := by ext i j; simp [H]
  have hM0 : feedbackIndepVar P Γ Sigmahat = 0 := by
    rw [feedbackIndepVar_def, schurQ_def,
      show Sigmahat.hermitianPseudoInverse = RMat (25 / 9) by
        rw [hermitianPseudoInverse_RMat_of_pos (by norm_num : (0 : ℝ) < 9 / 25)]; norm_num]
    dsimp only [P, Γ]; simp only [RMat_mul_RMat]; norm_num
  have hQ_psd : (decisionMatrix P Γ Sigmahat).PosSemidef := by
    rw [posSemidef_decisionMatrix_iff]
    refine ⟨posSemidef_RMat_iff.mpr (by norm_num), ?_, by rw [← feedbackIndepVar_def, hM0]⟩
    rw [show Sigmahat.hermitianPseudoInverse = RMat (25 / 9) by
      rw [hermitianPseudoInverse_RMat_of_pos (by norm_num : (0 : ℝ) < 9 / 25)]; norm_num]
    dsimp only [Γ, Sigmahat]; rw [RMat_mul_RMat]; ext i j; simp
  have hpsiY_val : psiY H Ψ P Γ Sigmahat = 25 / 16 := by
    rw [psiY_def, hH, hΨ]; dsimp only [P, Γ, Sigmahat]; simp; norm_num
  have hschur_zero : schurLMI F H Kp Ψ P Γ Sigmahat = 0 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [schurLMI_def, gainY_def, hpsiY_val, hF, hKp, hΨ, hH]
    dsimp only [Γ, Sigmahat]; simp; norm_num
  have hLMI_psd : (riccatiLMI F H Kp Ψ P Γ Sigmahat).PosSemidef := by
    rw [posSemidef_riccatiLMI_iff_posSemidef_schurLMI (isSymm_RMat _) (by rw [hpsiY_val]; norm_num),
      hschur_zero]
    exact PosSemidef.zero
  have hmax : ∀ (Γ' : Matrix (Fin 1) (Fin 1) ℝ) (Sigmahat' : Matrix (Fin 1) (Fin 1) ℝ),
      IsFeasiblePair F H Kp Ψ P Γ' Sigmahat' →
        psiY H Ψ P Γ' Sigmahat' ≤ psiY H Ψ P Γ Sigmahat := by
    intro Γ' Sigmahat' ⟨hQ', hLMI'⟩
    set γ' : ℝ := Γ' 0 0; set σ' : ℝ := Sigmahat' 0 0
    have hGamma' : Γ' = RMat γ' := eq_RMat Γ'
    have hSigmahat' : Sigmahat' = RMat σ' := eq_RMat Sigmahat'
    rw [hGamma', hSigmahat'] at hQ' hLMI'
    have hQ'_parts := posSemidef_decisionMatrix_iff.mp hQ'
    have hσ'_nn : 0 ≤ σ' := posSemidef_RMat_iff.mp hQ'_parts.1
    have hγ'_sq : γ' ^ 2 ≤ (81 / 400 : ℝ) * σ' := by
      rcases eq_or_lt_of_le hσ'_nn with h0 | hpos
      · have hker0 : RMat γ' = 0 := by
          simpa [← h0, hermitianPseudoInverse_zero] using hQ'_parts.2.1
        have hγ0 : γ' = 0 := by simpa using congrFun (congrFun hker0 0) 0
        rw [← h0, hγ0]; norm_num
      · have hsq_nn := hQ'_parts.2.2
        rw [schurQ_def, hermitianPseudoInverse_RMat_of_pos hpos, transpose_RMat, RMat_mul_RMat,
          RMat_mul_RMat, RMat_apply] at hsq_nn
        dsimp only [P] at hsq_nn
        have h1 := mul_le_mul_of_nonneg_right hsq_nn hpos.le
        field_simp [hpos.ne'] at h1
        linarith
    have hψ'_pos : 0 < psiY H Ψ P (RMat γ') (RMat σ') :=
      psiY_pos H hQ' (by rw [hΨ]; exact zero_lt_one)
    have hschur' : (schurLMI F H Kp Ψ P (RMat γ') (RMat σ')).PosSemidef :=
      (posSemidef_riccatiLMI_iff_posSemidef_schurLMI (isSymm_RMat σ') hψ'_pos).mp hLMI'
    have hdiag' : 0 ≤ (schurLMI F H Kp Ψ P (RMat γ') (RMat σ')) 0 0 := hschur'.diag_nonneg
    have hψ'_eq : psiY H Ψ P (RMat γ') (RMat σ') = 481 / 400 + σ' / 4 + γ' := by
      rw [psiY_def, hH, hΨ]; simp [P]; ring
    have hLMI_ineq : 1 ≤ (1 - σ') * (481 / 400 + σ' / 4 + γ') := by
      rw [schurLMI_def, gainY_def, hF, hKp, hΨ] at hdiag'
      simp only [zero_mul, transpose_zero, zero_add, RMat_one, one_mul, mul_one, transpose_one,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        transpose_apply, RMat_apply, Fin.sum_univ_one, smul_eq_mul] at hdiag'
      have hψ'_pos1 : 0 < psiY H 1 P (RMat γ') (RMat σ') := hΨ ▸ hψ'_pos
      have h1 := mul_le_mul_of_nonneg_right hdiag' hψ'_pos1.le
      field_simp [hψ'_pos1.ne'] at h1
      rw [hΨ] at hψ'_eq
      rw [hψ'_eq] at h1
      linarith
    have hσ'_lt1 : σ' < 1 := by
      by_contra hge; push Not at hge
      nlinarith
    rw [hpsiY_val, hGamma', hSigmahat', hψ'_eq]
    rcases le_or_gt σ' (9 / 25) with hle | hgt
    · have hγ'_le : γ' ≤ 27 / 100 := by
        nlinarith [show γ' ^ 2 ≤ (27 / 100 : ℝ) ^ 2 by nlinarith]
      linarith
    · exfalso
      set x : ℝ := σ' - 9 / 25
      have hx_pos : 0 < x := sub_pos.mpr hgt
      have h1σ_pos : 0 < 1 - σ' := sub_pos.mpr hσ'_lt1
      have hR_def : 1 - (1 - σ') * (481 / 400 + σ' / 4) =
          1728 / 10000 + (453 / 400) * x + x ^ 2 / 4 := by
        dsimp only [x]; ring
      have hR_pos : 0 < 1 - (1 - σ') * (481 / 400 + σ' / 4) := by rw [hR_def]; positivity
      have hprod_le : 1 - (1 - σ') * (481 / 400 + σ' / 4) ≤ (1 - σ') * γ' := by linarith
      have hsq1 : (1 - (1 - σ') * (481 / 400 + σ' / 4)) ^ 2 ≤ ((1 - σ') * γ') ^ 2 :=
        pow_le_pow_left₀ hR_pos.le hprod_le 2
      have hsq2 : ((1 - σ') * γ') ^ 2 ≤ (1 - σ') ^ 2 * ((81 / 400 : ℝ) * σ') := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hγ'_sq (sq_nonneg _)
      have hpoly_pos : 0 < (1 - (1 - σ') * (481 / 400 + σ' / 4)) ^ 2 -
          (1 - σ') ^ 2 * ((81 / 400 : ℝ) * σ') := by
        have hid : (1 - (1 - σ') * (481 / 400 + σ' / 4)) ^ 2 -
            (1 - σ') ^ 2 * ((81 / 400 : ℝ) * σ') =
            x * (50000 * x ^ 3 + 291000 * x ^ 2 + 1244205 * x + 321408) / 800000 := by
          dsimp only [x]; ring
        rw [hid]; positivity
      linarith
  refine ⟨⟨⟨hQ_psd, hLMI_psd⟩, hmax⟩, hschur_zero, hM0, ?_⟩
  rw [capacityObj_def, hpsiY_val, hΨ, div_one, show (25 / 16 : ℝ) = (5 / 4 : ℝ) ^ 2 by norm_num,
    Real.log_pow]
  ring

/-- Joint non-vacuity witness on the $\mathrm{ARMA}(1,1)$ channel ($\alpha = 1/2$, $\beta = 0$,
$P = 81/400$, $R = 1/10$): all standing hypotheses of the optimal-input-law and
capacity-achieving coding theorems hold jointly, $1/10 < C_{\mathrm{FB}}(P)$, and the
generalized Schalkwijk–Kailath coding scheme attains rate $\ge 1/10$ with doubly-exponential
error decay and power bound $\le P$. -/
theorem arma11_joint_nonvacuity_and_sk_scheme :
    let F := arma11F 0; let G := arma11G; let H := arma11H (1 / 2) 0
    let U : Matrix (Fin 1) (Fin 1) ℝ := RMat 1; let L : Matrix (Fin 1) (Fin 1) ℝ := RMat 1
    let R_noise : ℝ := 1; let Sigma_star : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Kp := kalmanGainP F G H L R_noise Sigma_star; let Ψ := kalmanPsi H R_noise Sigma_star
    let P : ℝ := 81 / 400; let Γ := RMat (27 / 100); let Sigmahat₀ := RMat (9 / 25)
    let R : ℝ := 1 / 10
    F.IsSchurStable ∧ (noiseCovMatrix U L R_noise).PosSemidef ∧ 0 < R_noise ∧
      IsMaximalFilteringDARE F G H U L R_noise Sigma_star ∧ IsNonWhiteObserver F H Kp ∧
      IsOptimalPair F H Kp Ψ P Γ Sigmahat₀ ∧ R < capacityObj H Ψ P Γ Sigmahat₀ ∧
      ∃ (r : ℕ) (R_vec : Fin r → ℝ) (W : Matrix (Fin 1) (Fin r) ℝ)
        (J : Matrix (Fin r) (Fin r) ℝ) (KY : Matrix (Fin 1) (Fin 1) ℝ)
        (Sigmahat : Matrix (Fin 1) (Fin 1) ℝ) (a b c K : ℝ) (N₀ : ℕ),
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 ≤ K ∧ 2 ≤ N₀ ∧
        (∀ n : ℕ, 2 ≤ n → R ≤ (1 / (n : ℝ)) *
            Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ)) ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} {e : ℕ → Ω → ℝ},
          iIndepFun e Prob → (∀ m : ℕ, HasLaw (e m)
            (gaussianReal 0 ⟨Ψ, (kalmanPsi_pos H PosSemidef.zero zero_lt_one).le⟩) Prob) →
          ∀ (n : ℕ), N₀ ≤ n → ∀ (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)),
            let y := fun ω ↦ skClosedLoopOutputs F H Kp KY Γ Sigmahat W (pamVector R_vec n θ)
              (fun m ↦ e m ω)
            Prob.real {ω : Ω | skAlgorithm1Decode F H Kp KY W J R_vec n (y ω) ≠ θ} ≤
              a * Real.exp (-b * (2 : ℝ) ^ (c * (n : ℝ)))) ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} {e : ℕ → Ω → ℝ},
          iIndepFun e Prob → (∀ m : ℕ, HasLaw (e m)
            (gaussianReal 0 ⟨Ψ, (kalmanPsi_pos H PosSemidef.zero zero_lt_one).le⟩) Prob) →
          ∀ (n : ℕ), 2 ≤ n → ∀ (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)),
            let a_msg := pamVector R_vec n θ; let E_tot :=
              (∑ t : Fin 1, (embeddingInput F H Kp W a_msg t) ^ 2) +
              (∑ m ∈ Finset.range (n - 1), ∫ ω, (((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ
                  skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (1 + s) ω) m) 0) ^ 2
                  ∂Prob)
            E_tot ≤ ((n - 1 : ℕ) : ℝ) * P + K ∧
            (N₀ ≤ n → let n_tot := n + ⌈K / P⌉₊; R ≤ (1 / (n_tot : ℝ)) *
                Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ) ∧
              (1 / (n_tot : ℝ)) * E_tot ≤ P)) := by
  intro F G H U L R_noise Sigma_star Kp Ψ P Γ Sigmahat₀ R
  have hF : F.IsSchurStable := isSchurStable_arma11F (by norm_num)
  have hcov : (noiseCovMatrix U L R_noise).PosSemidef :=
    posSemidef_noiseCovMatrix_of_psd_realization zero_le_one
  have hmax : IsMaximalFilteringDARE F G H U L R_noise Sigma_star :=
    isMaximalFilteringDARE_zero_arma11 (by norm_num)
  have hnw : IsNonWhiteObserver F H Kp := by
    have h1 := isNonWhiteObserver_arma11 (α := 1 / 2) (β := 0) (by norm_num)
    rwa [show Kp = arma11G from kalmanGainP_zero_of_psd_realization F arma11G H one_ne_zero]
  obtain ⟨hopt, _, _, hcap⟩ := arma11_ex_isOptimalPair
  have hR : R < capacityObj H Ψ P Γ Sigmahat₀ := by
    rw [hcap]
    have hlog : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at h
      exact h
    dsimp only [R]; linarith
  obtain ⟨r, R_vec, W, J, KY, Sigmahat, a, b, c, K, N₀, ha, hb, hc, hK, hN₀, hrate, herr,
      hpwr⟩ := exists_doubly_exponential_sk_scheme hF hcov zero_lt_one hmax hnw hopt hR
  exact ⟨hF, hcov, zero_lt_one, hmax, hnw, hopt, hR,
    r, R_vec, W, J, KY, Sigmahat, a, b, c, K, N₀, ha, hb, hc, hK, hN₀, hrate, herr,
    fun he_indep he_law n hn θ ↦ ⟨(hpwr he_indep he_law n hn θ).1,
      fun hn₀ ↦ (hpwr he_indep he_law n hn θ).2 (by norm_num) hn₀⟩⟩

end Papers.arxiv_2609_12069
