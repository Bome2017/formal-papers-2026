module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit,
Efe C. Balta, and John Lygeros, "A Unified Control-Theoretic Framework for Saddle-Point
Dynamics in Constrained Optimization", arXiv:2604.09252 (v2),
https://arxiv.org/abs/2604.09252. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_09252.AffineConvergence

/-!
# Subspace-Refined Rate Tightening for Affine-Constrained PID Saddle-Point Flows

Companion module to `Papers.arxiv_2604_09252.AffineConvergence` establishing the comparison
between the literal Theorem 4.2 parameters (`affinePIDAlpha`, `affinePIDRate`, $m_{\min} = 1$)
and the subspace-refined parameters (`affinePIDAlphaSharp`, `affinePIDRateSharp`,
$m_{\min} = 1 + k_d a_{\min}$), together with `affine_pid_contractivity_sharp`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2604_09252

section SharpTightening

variable {n m : ℕ}

/-- `affinePIDAlpha` is dominated by `affinePIDAlphaSharp` whenever `0 < L + kp * aMax`,
`0 ≤ aMin`, and `0 ≤ kd`. -/
lemma affinePIDAlpha_le_affinePIDAlphaSharp {ρ L aMin aMax kp ki kd : ℝ}
    (hL : 0 < L + kp * aMax) (haMin : 0 ≤ aMin) (hkd : 0 ≤ kd) :
    affinePIDAlpha ρ L aMax kp ki ≤ affinePIDAlphaSharp ρ L aMin aMax kp ki kd := by
  simp only [affinePIDAlpha_apply, affinePIDAlphaSharp_apply]
  exact mul_le_mul_of_nonneg_left
    (min_le_min_right _ (div_le_div_of_nonneg_right (by linarith [mul_nonneg hkd haMin]) hL.le))
    (by norm_num)

/-- `affinePIDRate` is dominated by `affinePIDRateSharp` under admissible parameters. -/
lemma affinePIDRate_le_affinePIDRateSharp {ρ L aMin aMax kp ki kd : ℝ}
    (hL : 0 < L + kp * aMax) (haMin : 0 < aMin) (haMax : 0 ≤ aMax) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    affinePIDRate ρ L aMin aMax kp ki kd ≤ affinePIDRateSharp ρ L aMin aMax kp ki kd := by
  simp only [affinePIDRate_apply, affinePIDRateSharp_apply]
  have hden : 0 < 1 + kd * aMax := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (affinePIDAlpha_le_affinePIDAlphaSharp hL haMin.le hkd) (by norm_num))
      hki.le)
    (div_nonneg haMin.le hden.le)

/-- **Subspace-refined global contraction**: sharpened variant of `affine_pid_contractivity` using
`affinePIDAlphaSharp` (`1 + kd * aMin`) and `affinePIDRateSharp`. -/
theorem affine_pid_contractivity_sharp [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (let α := affinePIDAlphaSharp ρ L aMin aMax kp ki kd
     let c := affinePIDRateSharp ρ L aMin aMax kp ki kd
     let P := affinePIDLyapunovMatrix A α ki kd
     ∃ hP : P.PosDef, 0 < c ∧
       (let _ : Fact P.PosDef := ⟨hP⟩
        (∀ w, DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w →
           (fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w).logNorm ≤ -c) ∧
        (∀ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
           ContinuousOn z₁ (Ici 0) → ContinuousOn z₂ (Ici 0) →
           (∀ t ≥ 0, HasDerivWithinAt z₁
             (affinePIDSaddleVectorField f A b kp ki kd (z₁ t)) (Ici t) t) →
           (∀ t ≥ 0, HasDerivWithinAt z₂
             (affinePIDSaddleVectorField f A b kp ki kd (z₂ t)) (Ici t) t) →
           ∀ t ≥ 0, ‖primalDualToWeighted P (z₁ t - z₂ t)‖ ≤
             Real.exp (-c * t) * ‖primalDualToWeighted P (z₁ 0 - z₂ 0)‖))) := by
  intro α c P
  have hP := posDef_affinePIDLyapunovMatrix_sharp hρ hf_sc hf_diff hf_lip haMin haMax hA_low hA_up
    hkp hki hkd
  have hbMax_pos : 0 < L + kp * aMax := add_pos_of_pos_of_nonneg hL (mul_nonneg hkp haMax.le)
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [affinePIDRateSharp_def]
    exact saddleRate_pos (by positivity) (by positivity) hρ hbMax_pos haMin haMax (inv_pos.mpr hki)
  have hAtA_up := transpose_mul_self_le_of_mul_transpose_le haMax.le hA_up
  let _ : Fact P.PosDef := ⟨hP⟩
  have hlog : ∀ w, DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w →
      (fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w).logNorm ≤ -c := fun w hw ↦ by
    have hg := (differentiableAt_affinePIDSaddleWeightedField_iff P A b kp ki hkd w).mp hw
    obtain ⟨hH_low, hH_up⟩ := hessianMatrix_bounds hf_sc hf_diff hf_lip hg
    have hB_low : ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        hessianMatrix f ((primalDualToWeighted P).symm w).1 + kp • (Aᵀ * A) := by
      have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ kp • (Aᵀ * A) := by
        rw [Matrix.le_iff, sub_zero]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self A).smul hkp
      simpa only [add_zero] using add_le_add hH_low h0
    have hB_up : hessianMatrix f ((primalDualToWeighted P).symm w).1 + kp • (Aᵀ * A) ≤
        (L + kp * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [add_smul]
      exact add_le_add hH_up
        (by simpa only [smul_smul] using smul_le_smul_of_nonneg_left hAtA_up hkp)
    rw [fderiv_affinePIDSaddleWeightedField P A b kp ki kd hg, ← hP.weightedLogNorm_eq_logNorm]
    have hPeq : P = saddleLyapunovMatrix (1 + kd • (Aᵀ * A)) A
        (saddleAlpha (1 + kd * aMin) ρ (L + kp * aMax) aMax ki⁻¹) ki⁻¹ := by
      dsimp only [α, P]; rw [affinePIDLyapunovMatrix_def, affinePIDAlphaSharp_def]
    have hwl := (weightedLogNorm_scaledSaddleMatrix_one_add_smul_le
      hkd hρ hbMax_pos haMin haMax (inv_pos.mpr hki) hB_low hB_up hA_low hA_up).1
    have hsub : ∀ {Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} (hQ : Q.PosDef),
        Q = saddleLyapunovMatrix (1 + kd • (Aᵀ * A)) A
          (saddleAlpha (1 + kd * aMin) ρ (L + kp * aMax) aMax ki⁻¹) ki⁻¹ →
        hQ.weightedLogNorm (scaledSaddleMatrix (1 + kd • (Aᵀ * A))
          (hessianMatrix f ((primalDualToWeighted P).symm w).1 + kp • (Aᵀ * A)) A ki⁻¹) ≤
          -c := by
      rintro Q hQ rfl
      simpa only [c, affinePIDRateSharp_def] using hwl
    exact hsub hP hPeq
  obtain ⟨K, hK_lip⟩ :=
    exists_lipschitzWith_affinePIDSaddleWeightedField P A b kp ki kd hL.le hf_lip
  refine ⟨hP, hc_pos, hlog, fun z₁ z₂ hz₁_c hz₂_c hz₁_d hz₂_d t ht ↦ ?_⟩
  have hd₁ : ∀ s ≥ 0, HasDerivWithinAt (⇑(primalDualToWeighted P) ∘ z₁)
      (affinePIDSaddleWeightedField P f A b kp ki kd
        ((⇑(primalDualToWeighted P) ∘ z₁) s)) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      affinePIDSaddleWeightedField_apply, ContinuousLinearEquiv.symm_apply_apply] using
      (primalDualToWeighted P).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
        (hz₁_d s hs)
  have hd₂ : ∀ s ≥ 0, HasDerivWithinAt (⇑(primalDualToWeighted P) ∘ z₂)
      (affinePIDSaddleWeightedField P f A b kp ki kd
        ((⇑(primalDualToWeighted P) ∘ z₂) s)) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      affinePIDSaddleWeightedField_apply, ContinuousLinearEquiv.symm_apply_apply] using
      (primalDualToWeighted P).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
        (hz₂_d s hs)
  have htr := ODE.norm_sub_le_exp_mul_of_lipschitzWith_fderiv_logNorm_le
    (f := fun _ w ↦ affinePIDSaddleWeightedField P f A b kp ki kd w) (K := fun _ ↦ K)
    (t₀ := 0) (c := c) (fun _ _ ↦ hK_lip) (fun _ _ ↦ hlog)
    ((primalDualToWeighted P).continuous.comp_continuousOn hz₁_c)
    ((primalDualToWeighted P).continuous.comp_continuousOn hz₂_c) hd₁ hd₂ ht
  simpa only [Function.comp_apply, sub_zero, ← map_sub] using htr

end SharpTightening

end Papers.arxiv_2604_09252
