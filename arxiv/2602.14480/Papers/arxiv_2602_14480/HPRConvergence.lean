module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import Papers.arxiv_2602_14480.HPRAlgorithm
public import Papers.arxiv_2602_14480.Model

/-!
# Global Convergence and Non-Ergodic `O(1/k)` Rate of Algorithm 1

This module formalizes the non-ergodic `O(1/k)` convergence rates for the KKT residual and
primal objective gap (`Theorem 3`) and global convergence of Algorithm 1 to a KKT point
(`Theorem 2`) from Section 4.1 (lines 636–751 of
`GGFL_arxiv.tex`) of `arXiv:2602.14480v1`. Practical restart
acceleration (`Algorithm 2`), the normalized KKT residual `\eta_{\mathrm{KKT}}`, and the
`2 × 2` active convergence witness live in `Papers.arxiv_2602_14480.PracticalHPR`.

## Main declarations

* **Theorem 3 (`O(1/k)` non-ergodic rate)**: `norm_kktResidual_hprBarSeq_le`,
  `objGap_hprBarSeq_bounds`.
* **Theorem 2 (`\label{thm:thm-convergence-1}`, global convergence)**:
  `tendsto_hprBarSeq_isMultiGGFLKKT`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`:
* Theorem 2 `\label{thm:thm-convergence-1}` (lines 636–676): `tendsto_hprBarSeq_isMultiGGFLKKT`.
* Theorem 3 (lines 722–751): `norm_kktResidual_hprBarSeq_le`, `objGap_hprBarSeq_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter

/-! ### 1. Primal Residual Identity and Subgradient Optimality of `hprBarState` -/

private lemma uk_sub_drOp_eq_primalRes {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (lam1 lam2 lamt lamg : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (H : HPRState t m G) :
    let Hbar := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H;
    drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H) =
      mkSlack (tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1)
        (spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1)
        (Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2) := by
  intro Hbar
  rw [← drVar_hprBarState_eq]
  apply WithLp.ofLp_injective; apply Prod.ext
  · change H.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • H.ofLp.2.ofLp.2.ofLp.1 -
        (Hbar.ofLp.2.ofLp.1.ofLp.1 -
          σ⁻¹ • (H.ofLp.2.ofLp.2.ofLp.1 +
            σ • (tempDiffOp t s m Hbar.ofLp.1 - H.ofLp.2.ofLp.1.ofLp.1))) =
      tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel
  · apply WithLp.ofLp_injective; apply Prod.ext
    · change H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 -
          (Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
            σ⁻¹ • (H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
              σ • (spatialDiffOp G t m Hbar.ofLp.1 - H.ofLp.2.ofLp.1.ofLp.2.ofLp.1))) =
        spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1
      rw [smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel
    · change H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 -
          (Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
            σ⁻¹ • (H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 +
              σ • (Hbar.ofLp.1 - H.ofLp.2.ofLp.1.ofLp.2.ofLp.2))) =
        Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2
      rw [smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel

private lemma scaled_proximalOp_subgrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {σ : ℝ} (hσ : 0 < σ) (Sbar v Wbar : E)
    (hprox : VariationalAnalysis.proximalOp (fun x : E ↦ (((1 / σ) * f x : ℝ) : EReal)) 1
      (v + σ⁻¹ • Sbar) = Wbar) (W' : E) :
    f Wbar + ⟪Sbar + σ • (v - Wbar), W' - Wbar⟫_ℝ ≤ f W' := by
  have hconv_s : ConvexOn ℝ Set.univ (fun x : E ↦ (1 / σ) * f x) := by
    simpa only [smul_eq_mul] using hf_conv.smul (by positivity : 0 ≤ 1 / σ)
  rw [proximalOp_coe_eq_iff hconv_s (continuous_const.mul hf_cont)] at hprox
  have hsub := hprox W'
  have harg : (v + σ⁻¹ • Sbar) - Wbar = σ⁻¹ • (Sbar + σ • (v - Wbar)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel
  rw [harg, real_inner_smul_left] at hsub
  have hm := mul_le_mul_of_nonneg_left hsub hσ.le
  have h1 : σ * ((1 / σ) * f Wbar) = f Wbar := by field_simp [hσ.ne']
  have h2 : σ * ((1 / σ) * f W') = f W' := by field_simp [hσ.ne']
  have h3 : σ * (σ⁻¹ * ⟪Sbar + σ • (v - Wbar), W' - Wbar⟫_ℝ) =
      ⟪Sbar + σ • (v - Wbar), W' - Wbar⟫_ℝ := by field_simp [hσ.ne']
  linarith

private lemma hprBarState_prox_subgrad {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) (H : HPRState t m G) :
    let Hbar := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H;
    let Θb := Hbar.ofLp.1;
    let Wb := Hbar.ofLp.2.ofLp.1.ofLp.1;
    let Zb := Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1;
    let Ub := Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2;
    let Sb := Hbar.ofLp.2.ofLp.2.ofLp.1;
    let Tb := Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1;
    let Rb := Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2;
    (∀ W', tempReg p lamt Wb + ⟪Sb + σ • (tempDiffOp t s m Θb - Wb), W' - Wb⟫_ℝ ≤
      tempReg p lamt W') ∧
    (∀ Z', spatialReg q G w lamg Zb + ⟪Tb + σ • (spatialDiffOp G t m Θb - Zb), Z' - Zb⟫_ℝ ≤
      spatialReg q G w lamg Z') ∧
    (∀ U', sparseGroupReg lam1 lam2 Ub + ⟪Rb + σ • (Θb - Ub), U' - Ub⟫_ℝ ≤
      sparseGroupReg lam1 lam2 U') := by
  intro Hbar Θb Wb Zb Ub Sb Tb Rb
  refine ⟨fun W' ↦ scaled_proximalOp_subgrad (convexOn_tempReg p hlamt)
      (continuous_tempReg p lamt) hσ Sb (tempDiffOp t s m Θb) Wb rfl W',
    fun Z' ↦ scaled_proximalOp_subgrad (convexOn_spatialReg q G w hlamg hw)
      (continuous_spatialReg q G w lamg) hσ Tb (spatialDiffOp G t m Θb) Zb rfl Z',
    fun U' ↦ scaled_proximalOp_subgrad (convexOn_sparseGroupReg hlam1 hlam2)
      (continuous_sparseGroupReg lam1 lam2) hσ Rb Θb Ub rfl U'⟩

/-! ### 2. Theorem 3 (`O(1/k)` Non-Ergodic Convergence Rate) -/

private lemma prox_subgrad_lip_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (Wb Sb dW : E)
    (hsub : ∀ W' : E, f Wb + ⟪Sb + σ • dW, W' - Wb⟫_ℝ ≤ f W') :
    ‖Wb - VariationalAnalysis.proximalOp (fun z : E ↦ (f z : EReal)) 1 (Wb + Sb)‖ ≤ σ * ‖dW‖ := by
  have hprox : Wb =
      VariationalAnalysis.proximalOp (fun z : E ↦ (f z : EReal)) 1 (Wb + (Sb + σ • dW)) := by
    symm
    rw [proximalOp_coe_eq_iff hf_conv hf_cont]
    intro W'
    simp only [add_sub_cancel_left]
    exact hsub W'
  have hfirm := isFirmlyNonexpansive_proximalOp_coe (E := E) (h := f) hf_conv hf_cont
  have hnonexp :=
    (MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr hfirm).isMetricNonexpansive
      ContinuousLinearMap.isPositive_id (Wb + (Sb + σ • dW)) (Wb + Sb)
  rw [← hprox, MonotoneOperator.metricNorm_id, MonotoneOperator.metricNorm_id] at hnonexp
  have hdiff : (Wb + (Sb + σ • dW)) - (Wb + Sb) = σ • dW := by abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hσ.le] at hnonexp
  exact hnonexp

private lemma norm_kktResidual_of_hprBarState {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) (H Hbar : HPRState t m G)
    (hHbar : Hbar = hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H) :
    ‖kktResidual p q G w X y lam1 lam2 lamt lamg Hbar‖ ≤
      (σ + 1) * ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ := by
  have hres0 : Hbar.ofLp.1 - VariationalAnalysis.proximalOp (fun z ↦ (quadLoss X y z : EReal)) 1
      (Hbar.ofLp.1 - ((tempDiffOp t s m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.1 +
        (spatialDiffOp G t m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
        Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2)) = 0 := by
    have hg0 : gradQuadLoss X y Hbar.ofLp.1 +
        ((tempDiffOp t s m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.1 +
          (spatialDiffOp G t m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
          Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2) = 0 := by
      rw [hHbar]
      simpa only [add_assoc] using
        gradQuadLoss_hprBarState_eq_zero p q G w X y lam1 lam2 lamt lamg σ hσ H
    rw [proximalOp_quadLoss_eq_self_of_grad_eq X y _ _ hg0, sub_self]
  obtain ⟨hW_sub, hZ_sub, hU_sub⟩ :=
    hprBarState_prox_subgrad p q G w X y hlam1 hlam2 hlamt hlamg hw hσ H
  rw [← hHbar] at hW_sub hZ_sub hU_sub
  have hW_lip := prox_subgrad_lip_bound (convexOn_tempReg p hlamt) (continuous_tempReg p lamt)
    hσ Hbar.ofLp.2.ofLp.1.ofLp.1 Hbar.ofLp.2.ofLp.2.ofLp.1
    (tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1) hW_sub
  have hZ_lip := prox_subgrad_lip_bound (convexOn_spatialReg q G w hlamg hw)
    (continuous_spatialReg q G w lamg) hσ
    Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1
    (spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1) hZ_sub
  have hU_lip := prox_subgrad_lip_bound (convexOn_sparseGroupReg hlam1 hlam2)
    (continuous_sparseGroupReg lam1 lam2) hσ
    Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2
    (Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2) hU_sub
  have hP_eq : drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H) =
      mkSlack (tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1)
        (spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1)
        (Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2) := by
    have h := uk_sub_drOp_eq_primalRes p q G w X y lam1 lam2 lamt lamg hσ H
    dsimp only at h
    rwa [← hHbar] at h
  have hP_sq : ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 =
      ‖tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1‖ ^ 2 +
      (‖spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1‖ ^ 2 +
        ‖Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2‖ ^ 2) := by
    rw [hP_eq, mkSlack_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  have hW_sq := pow_le_pow_left₀ (norm_nonneg _) hW_lip 2
  have hZ_sq := pow_le_pow_left₀ (norm_nonneg _) hZ_lip 2
  have hU_sq := pow_le_pow_left₀ (norm_nonneg _) hU_lip 2
  have hres_sq : ‖kktResidual p q G w X y lam1 lam2 lamt lamg Hbar‖ ^ 2 =
      ‖Hbar.ofLp.2.ofLp.1.ofLp.1 -
          VariationalAnalysis.proximalOp (fun z ↦ (tempReg p lamt z : EReal)) 1
            (Hbar.ofLp.2.ofLp.1.ofLp.1 + Hbar.ofLp.2.ofLp.2.ofLp.1)‖ ^ 2 +
        (‖Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
            VariationalAnalysis.proximalOp (fun z ↦ (spatialReg q G w lamg z : EReal)) 1
              (Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 + Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1)‖ ^ 2 +
          ‖Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
            VariationalAnalysis.proximalOp (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1
              (Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 + Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2)‖ ^ 2) +
        ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 := by
    rw [hP_sq]
    simp only [kktResidual_def, mkHPRState_def, mkSlack_def, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hres0, norm_zero, sq, zero_mul, zero_add]
  have hsum_sq :
      (σ * ‖tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1‖) ^ 2 +
        ((σ * ‖spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1‖) ^ 2 +
          (σ * ‖Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2‖) ^ 2) =
      σ ^ 2 * ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 := by
    rw [hP_sq]; ring
  have hσ2 : 0 ≤ 2 * σ *
      ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 := by positivity
  have hnorm_sq : ‖kktResidual p q G w X y lam1 lam2 lamt lamg Hbar‖ ^ 2 ≤
      ((σ + 1) * ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖) ^ 2 := by
    have hadd := add_le_add hW_sq (add_le_add hZ_sq hU_sq)
    linarith [hres_sq, hsum_sq, show ((σ + 1) *
        ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖) ^ 2 =
      σ ^ 2 * ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 +
        ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 +
        2 * σ * ‖drVar σ H - drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H)‖ ^ 2 by ring]
  have h1 := sq_le_sq.mp hnorm_sq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))] at h1

/-- **Theorem 3 (KKT residual `O(1/k)` rate, line 731 of `GGFL_arxiv.tex`)**:
`‖ℛ(H̄_{k+1})‖_F ≤ c (1 + 1 / σ) / (k + 1)` for all `k ≥ 0`. -/
theorem norm_kktResidual_hprBarSeq_le {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) (H₀ Hstar : HPRState t m G)
    (hKKT : IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg Hstar) (k : ℕ) :
    ‖kktResidual p q G w X y lam1 lam2 lamt lamg
        (hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)‖ ≤
      hprInitDistConst σ H₀ Hstar * (1 + 1 / σ) / (k + 1 : ℝ) := by
  have hres_le := norm_kktResidual_of_hprBarState p q G w X y hlam1 hlam2 hlamt hlamg hw hσ
    (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)
    (hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)
    (hprBarSeq_def p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)
  have hT_firm : IsFirmlyNonexpansive (drOp p q G w X y lam1 lam2 lamt lamg σ hσ) :=
    isFirmlyNonexpansive_drOp p q G w X y hlam1 hlam2 hlamt hlamg hw hσ
  have hfix : drVar σ Hstar ∈ Function.fixedPoints (drOp p q G w X y lam1 lam2 lamt lamg σ hσ) :=
    drVar_mem_fixedPoints_drOp_of_kkt p q G w X y hlam1 hlam2 hlamt hlamg hw hσ hKKT
  have hrate : ‖drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) -
      drOp p q G w X y lam1 lam2 lamt lamg σ hσ
        (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k))‖ ≤
      ‖drVar σ H₀ - drVar σ Hstar‖ / (k + 1 : ℝ) := by
    have h1 := MonotoneOperator.norm_sub_reflectedHalpernIter_le hT_firm hfix (drVar σ H₀) k
    have h2 : MonotoneOperator.reflectedHalpernIter (drOp p q G w X y lam1 lam2 lamt lamg σ hσ)
        (drVar σ H₀) k = drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) :=
      (drVar_hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k).symm
    rwa [h2] at h1
  have hfinal : (σ + 1) * ‖drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) -
      drOp p q G w X y lam1 lam2 lamt lamg σ hσ
        (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k))‖ ≤
      hprInitDistConst σ H₀ Hstar * (1 + 1 / σ) / (k + 1 : ℝ) := by
    rw [hprInitDistConst_eq_mul_norm_drVar hσ]
    have hmul := mul_le_mul_of_nonneg_left hrate (show 0 ≤ σ + 1 by positivity)
    have hident : (σ + 1) * (‖drVar σ H₀ - drVar σ Hstar‖ / (k + 1 : ℝ)) =
        σ * ‖drVar σ H₀ - drVar σ Hstar‖ * (1 + 1 / σ) / (k + 1 : ℝ) := by
      field_simp [hσ.ne']
    exact hmul.trans_eq hident
  exact hres_le.trans hfinal

private lemma norm_drVar_hprSeq_sub_fixed_le {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) (H₀ : HPRState t m G)
    {ustar : SlackSpace t m G}
    (hfix : ustar ∈ Function.fixedPoints (drOp p q G w X y lam1 lam2 lamt lamg σ hσ))
    (k : ℕ) :
    ‖drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) - ustar‖ ≤
      ‖drVar σ H₀ - ustar‖ := by
  let T := drOp p q G w X y lam1 lam2 lamt lamg σ hσ
  let N := MonotoneOperator.reflectedOp T
  have hN_lip : LipschitzWith 1 N :=
    lipschitzWith_one_reflected_drOp p q G w X y hlam1 hlam2 hlamt hlamg hw hσ
  have hN_fix : N ustar = ustar := by
    dsimp only [N]
    rw [MonotoneOperator.reflectedOp_apply, show T ustar = ustar from hfix, two_smul,
      add_sub_cancel_right]
  induction k with
  | zero => simp only [hprSeq_zero, le_rfl]
  | succ k ih =>
    rw [drVar_hprSeq, MonotoneOperator.halpernIter_succ]
    have ha : 0 ≤ (1 / (k + 2 : ℝ)) := by positivity
    have hb : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by positivity
    have hab : ((k + 1 : ℝ) / (k + 2 : ℝ)) + (1 / (k + 2 : ℝ)) = 1 := by field_simp; ring
    have hsplit : ((k + 1 : ℝ) / (k + 2 : ℝ)) •
          MonotoneOperator.reflectedOp T
            (MonotoneOperator.halpernIter (MonotoneOperator.reflectedOp T) (drVar σ H₀) k) +
        (1 / (k + 2 : ℝ)) • drVar σ H₀ - ustar =
        ((k + 1 : ℝ) / (k + 2 : ℝ)) •
          (MonotoneOperator.reflectedOp T
            (MonotoneOperator.halpernIter (MonotoneOperator.reflectedOp T) (drVar σ H₀) k) -
            ustar) +
        (1 / (k + 2 : ℝ)) • (drVar σ H₀ - ustar) := by
      calc ((k + 1 : ℝ) / (k + 2 : ℝ)) •
            MonotoneOperator.reflectedOp T
              (MonotoneOperator.halpernIter (MonotoneOperator.reflectedOp T) (drVar σ H₀) k) +
          (1 / (k + 2 : ℝ)) • drVar σ H₀ - ustar
          = ((k + 1 : ℝ) / (k + 2 : ℝ)) •
            MonotoneOperator.reflectedOp T
              (MonotoneOperator.halpernIter (MonotoneOperator.reflectedOp T) (drVar σ H₀) k) +
          (1 / (k + 2 : ℝ)) • drVar σ H₀ -
          (((k + 1 : ℝ) / (k + 2 : ℝ)) + (1 / (k + 2 : ℝ))) • ustar := by
            rw [hab, one_smul]
        _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) •
            (MonotoneOperator.reflectedOp T
              (MonotoneOperator.halpernIter (MonotoneOperator.reflectedOp T) (drVar σ H₀) k) -
              ustar) +
          (1 / (k + 2 : ℝ)) • (drVar σ H₀ - ustar) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [← drVar_hprSeq] at hsplit ⊢
    rw [hsplit]
    have hN_le : ‖N (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)) - ustar‖ ≤
        ‖drVar σ H₀ - ustar‖ := by
      have h1 := hN_lip.norm_sub_le
        (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)) ustar
      rw [hN_fix, NNReal.coe_one, one_mul] at h1
      exact h1.trans ih
    calc ‖((k + 1 : ℝ) / (k + 2 : ℝ)) •
            (N (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)) - ustar) +
          (1 / (k + 2 : ℝ)) • (drVar σ H₀ - ustar)‖
        ≤ ‖((k + 1 : ℝ) / (k + 2 : ℝ)) •
            (N (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)) - ustar)‖ +
          ‖(1 / (k + 2 : ℝ)) • (drVar σ H₀ - ustar)‖ := norm_add_le _ _
      _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) *
            ‖N (drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)) - ustar‖ +
          (1 / (k + 2 : ℝ)) * ‖drVar σ H₀ - ustar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha]
      _ ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * ‖drVar σ H₀ - ustar‖ +
          (1 / (k + 2 : ℝ)) * ‖drVar σ H₀ - ustar‖ := by gcongr
      _ = ‖drVar σ H₀ - ustar‖ := by rw [← add_mul, hab, one_mul]

/-- **Theorem 3 (Objective-value `O(1/k)` bounds, line 735 of `GGFL_arxiv.tex`)**:
`-c d / (σ (k + 1)) ≤ ΔF(Θ̄_{k+1}, W̄_{k+1}, Z̄_{k+1}, Ū_{k+1}) ≤ (3c + d) c / (σ (k + 1))`. -/
theorem objGap_hprBarSeq_bounds {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) (H₀ Hstar : HPRState t m G)
    (hKKT : IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg Hstar) (k : ℕ) :
    let Hbar := hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k;
    let ΔF := multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg
        Hbar.ofLp.1 Hbar.ofLp.2.ofLp.1.ofLp.1
        Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
      multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg
        Hstar.ofLp.1 Hstar.ofLp.2.ofLp.1.ofLp.1
        Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2;
    let c := hprInitDistConst σ H₀ Hstar;
    let d := optMultiplierNorm Hstar;
    -(c * d / σ) * (1 / (k + 1 : ℝ)) ≤ ΔF ∧
      ΔF ≤ ((3 * c + d) * c / σ) * (1 / (k + 1 : ℝ)) := by
  intro Hbar ΔF c d
  let T := drOp p q G w X y lam1 lam2 lamt lamg σ hσ
  let Hk := hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k
  let uk := drVar σ Hk
  let ustar := drVar σ Hstar
  let P_res : SlackSpace t m G :=
    mkSlack (tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1)
      (spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1)
      (Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2)
  have hP_eq : P_res = uk - T uk :=
    (uk_sub_drOp_eq_primalRes p q G w X y lam1 lam2 lamt lamg hσ Hk).symm
  have hT_firm : IsFirmlyNonexpansive T :=
    isFirmlyNonexpansive_drOp p q G w X y hlam1 hlam2 hlamt hlamg hw hσ
  have hfix : ustar ∈ Function.fixedPoints T :=
    drVar_mem_fixedPoints_drOp_of_kkt p q G w X y hlam1 hlam2 hlamt hlamg hw hσ hKKT
  have hrate : ‖P_res‖ ≤ (c / σ) / (k + 1 : ℝ) := by
    rw [hP_eq]
    have h1 := MonotoneOperator.norm_sub_reflectedHalpernIter_le hT_firm hfix (drVar σ H₀) k
    have h2 : MonotoneOperator.reflectedHalpernIter T (drVar σ H₀) k = uk :=
      (drVar_hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k).symm
    rw [h2] at h1
    have hc_eq : c / σ = ‖drVar σ H₀ - ustar‖ := by
      dsimp [c, ustar]; rw [hprInitDistConst_eq_mul_norm_drVar hσ]; field_simp [hσ.ne']
    rwa [hc_eq]
  constructor
  · have hsad := kkt_saddle_lower_bound p q G w X y lam1 lam2 lamt lamg hKKT
      Hbar.ofLp.1 Hbar.ofLp.2.ofLp.1.ofLp.1
      Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2
    dsimp only at hsad
    have hinner : ⟪Hstar.ofLp.2.ofLp.2, P_res⟫_ℝ =
        ⟪Hstar.ofLp.2.ofLp.2.ofLp.1, tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1⟫_ℝ +
        ⟪Hstar.ofLp.2.ofLp.2.ofLp.2.ofLp.1,
          spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1⟫_ℝ +
        ⟪Hstar.ofLp.2.ofLp.2.ofLp.2.ofLp.2, Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2⟫_ℝ := by
      simp only [P_res, mkSlack_def, WithLp.prod_inner_apply]; ring
    have hcs := abs_real_inner_le_norm Hstar.ofLp.2.ofLp.2 P_res
    rw [abs_le] at hcs
    have hmul : ‖Hstar.ofLp.2.ofLp.2‖ * ‖P_res‖ ≤ d * ((c / σ) / (k + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrate (norm_nonneg _)
    have hcalc : -(c * d / σ) * (1 / (k + 1 : ℝ)) = -(d * ((c / σ) / (k + 1 : ℝ))) := by ring
    dsimp only [ΔF]; linarith [hcs.2]
  · have hg0 := gradQuadLoss_hprBarState_eq_zero p q G w X y lam1 lam2 lamt lamg σ hσ Hk
    obtain ⟨hW_sub, hZ_sub, hU_sub⟩ :=
      hprBarState_prox_subgrad p q G w X y hlam1 hlam2 hlamt hlamg hw hσ Hk
    have hHbar_eq : Hbar = hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ Hk :=
      hprBarSeq_def p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k
    rw [← hHbar_eq] at hW_sub hZ_sub hU_sub
    have hl_ineq : quadLoss X y Hbar.ofLp.1 +
        ⟪gradQuadLoss X y Hbar.ofLp.1, Hstar.ofLp.1 - Hbar.ofLp.1⟫_ℝ ≤
        quadLoss X y Hstar.ofLp.1 :=
      quadLoss_subgrad_ineq X y Hbar.ofLp.1 Hstar.ofLp.1
    have hgrad_assoc : gradQuadLoss X y Hbar.ofLp.1 +
        ((tempDiffOp t s m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.1 +
          (spatialDiffOp G t m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
          Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2) = 0 := by
      rw [hHbar_eq]
      simpa only [add_assoc] using hg0
    have hgrad_eq : gradQuadLoss X y Hbar.ofLp.1 =
        -((tempDiffOp t s m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.1 +
          (spatialDiffOp G t m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
          Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2) :=
      eq_neg_of_add_eq_zero_left hgrad_assoc
    have hadj_S : ⟪(tempDiffOp t s m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.1,
        Hstar.ofLp.1 - Hbar.ofLp.1⟫_ℝ =
        ⟪Hbar.ofLp.2.ofLp.2.ofLp.1, tempDiffOp t s m (Hstar.ofLp.1 - Hbar.ofLp.1)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have hadj_T : ⟪(spatialDiffOp G t m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1,
        Hstar.ofLp.1 - Hbar.ofLp.1⟫_ℝ =
        ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1, spatialDiffOp G t m (Hstar.ofLp.1 - Hbar.ofLp.1)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hgrad_eq, inner_neg_left, inner_add_left, inner_add_left, hadj_S, hadj_T] at hl_ineq
    obtain ⟨_, _, _, _, hPW, hQZ, hΘU⟩ := hKKT
    have hW_eq : tempDiffOp t s m Hstar.ofLp.1 = Hstar.ofLp.2.ofLp.1.ofLp.1 := sub_eq_zero.mp hPW
    have hZ_eq : spatialDiffOp G t m Hstar.ofLp.1 = Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 :=
      sub_eq_zero.mp hQZ
    have hU_eq : Hstar.ofLp.1 = Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 := sub_eq_zero.mp hΘU
    have h1 := hW_sub Hstar.ofLp.2.ofLp.1.ofLp.1
    have h2 := hZ_sub Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1
    have h3 := hU_sub Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2
    rw [inner_add_left, real_inner_smul_left] at h1 h2 h3
    have hΔF_le : ΔF ≤ -⟪Hbar.ofLp.2.ofLp.2, P_res⟫_ℝ +
        σ * ⟪P_res, Hbar.ofLp.2.ofLp.1 - Hstar.ofLp.2.ofLp.1⟫_ℝ := by
      have hid1 : ⟪Hbar.ofLp.2.ofLp.2, P_res⟫_ℝ =
          ⟪Hbar.ofLp.2.ofLp.2.ofLp.1, tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1⟫_ℝ +
          ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1,
            spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1⟫_ℝ +
          ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2, Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2⟫_ℝ := by
        simp only [P_res, mkSlack_def, WithLp.prod_inner_apply]; ring
      have hid2_mul : σ * ⟪P_res, Hbar.ofLp.2.ofLp.1 - Hstar.ofLp.2.ofLp.1⟫_ℝ =
          -(σ * ⟪tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1,
              Hstar.ofLp.2.ofLp.1.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1⟫_ℝ +
            σ * ⟪spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1,
              Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1⟫_ℝ +
            σ * ⟪Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2,
              Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2⟫_ℝ) := by
        simp only [P_res, mkSlack_def, WithLp.prod_inner_apply, inner_sub_right]; ring
      simp only [map_sub, inner_sub_right] at hl_ineq hid1
      simp only [inner_sub_right] at hid2_mul h1 h2 h3
      have h_inner_U : ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2, Hstar.ofLp.1⟫_ℝ =
          ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2, Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2⟫_ℝ := by
        rw [hU_eq]
      rw [hW_eq, hZ_eq, h_inner_U] at hl_ineq
      dsimp only [ΔF]
      rw [multiGgflConstrainedObj_def, multiGgflConstrainedObj_def, hid1, inner_sub_right,
        hid2_mul]
      linarith
    have hy_split : Hbar.ofLp.2.ofLp.1 - Hstar.ofLp.2.ofLp.1 =
        (T uk - ustar) + σ⁻¹ • (Hbar.ofLp.2.ofLp.2 - Hstar.ofLp.2.ofLp.2) := by
      have hTuk : T uk = drVar σ Hbar :=
        (drVar_hprBarState_eq p q G w X y lam1 lam2 lamt lamg σ hσ Hk).symm
      rw [hTuk]; dsimp only [ustar]; rw [drVar_def, drVar_def, smul_sub]; abel
    have hcancel : -⟪Hbar.ofLp.2.ofLp.2, P_res⟫_ℝ +
        σ * ⟪P_res, Hbar.ofLp.2.ofLp.1 - Hstar.ofLp.2.ofLp.1⟫_ℝ =
        σ * ⟪P_res, T uk - ustar⟫_ℝ - ⟪P_res, Hstar.ofLp.2.ofLp.2⟫_ℝ := by
      rw [hy_split, inner_add_right, real_inner_smul_right,
        real_inner_comm P_res Hbar.ofLp.2.ofLp.2, inner_sub_right, inner_sub_right]
      have h1 : σ * (⟪P_res, T uk⟫_ℝ - ⟪P_res, ustar⟫_ℝ +
          σ⁻¹ * (⟪P_res, Hbar.ofLp.2.ofLp.2⟫_ℝ - ⟪P_res, Hstar.ofLp.2.ofLp.2⟫_ℝ)) =
          σ * (⟪P_res, T uk⟫_ℝ - ⟪P_res, ustar⟫_ℝ) + ⟪P_res, Hbar.ofLp.2.ofLp.2⟫_ℝ -
            ⟪P_res, Hstar.ofLp.2.ofLp.2⟫_ℝ := by
        field_simp [hσ.ne']; ring
      linarith
    have hc_nn : 0 ≤ c := norm_nonneg _
    have hTuk_le : ‖T uk - ustar‖ ≤ c / σ := by
      have hnonexp : LipschitzWith 1 T :=
        MonotoneOperator.isMetricNonexpansive_id_iff.mp
          ((MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr hT_firm).isMetricNonexpansive
            ContinuousLinearMap.isPositive_id)
      have h1 := hnonexp.norm_sub_le uk ustar
      rw [hfix, NNReal.coe_one, one_mul] at h1
      have huk_le :=
        norm_drVar_hprSeq_sub_fixed_le p q G w X y hlam1 hlam2 hlamt hlamg hw hσ H₀ hfix k
      have hc_eq : c / σ = ‖drVar σ H₀ - ustar‖ := by
        dsimp [c, ustar]; rw [hprInitDistConst_eq_mul_norm_drVar hσ]; field_simp [hσ.ne']
      rw [hc_eq]; exact h1.trans huk_le
    have hcs1 := (abs_real_inner_le_norm P_res (T uk - ustar)).trans
      (mul_le_mul_of_nonneg_left hTuk_le (norm_nonneg _))
    have hcs2 := abs_real_inner_le_norm P_res Hstar.ofLp.2.ofLp.2
    rw [abs_le] at hcs1 hcs2
    have hm1 : ‖P_res‖ * (c / σ) ≤ ((c / σ) / (k + 1 : ℝ)) * (c / σ) :=
      mul_le_mul_of_nonneg_right hrate (by positivity)
    have hm2 : ‖P_res‖ * ‖Hstar.ofLp.2.ofLp.2‖ ≤ ((c / σ) / (k + 1 : ℝ)) * d :=
      mul_le_mul_of_nonneg_right hrate (norm_nonneg _)
    have hm1' : σ * ⟪P_res, T uk - ustar⟫_ℝ ≤ σ * (((c / σ) / (k + 1 : ℝ)) * (c / σ)) :=
      mul_le_mul_of_nonneg_left (hcs1.2.trans hm1) hσ.le
    have hk_pos : 0 < (k + 1 : ℝ) := by positivity
    have hfinal : σ * (((c / σ) / (k + 1 : ℝ)) * (c / σ)) + ((c / σ) / (k + 1 : ℝ)) * d ≤
        ((3 * c + d) * c / σ) * (1 / (k + 1 : ℝ)) := by
      have hid : σ * (((c / σ) / (k + 1 : ℝ)) * (c / σ)) + ((c / σ) / (k + 1 : ℝ)) * d =
          ((c + d) * c / σ) * (1 / (k + 1 : ℝ)) := by
        field_simp [hσ.ne', hk_pos.ne']
      rw [hid]
      have hdiff : ((3 * c + d) * c / σ) * (1 / (k + 1 : ℝ)) -
          ((c + d) * c / σ) * (1 / (k + 1 : ℝ)) =
          (2 * c ^ 2) / (σ * (k + 1 : ℝ)) := by
        field_simp [hσ.ne', hk_pos.ne']; ring
      have hnonneg : 0 ≤ (2 * c ^ 2) / (σ * (k + 1 : ℝ)) := by positivity
      linarith
    linarith [hm1', hcs2.1]

/-! ### 3. Theorem 2 (`\label{thm:thm-convergence-1}`, Global Convergence of Algorithm 1) -/

private noncomputable def liftDrVarToHPRState {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (u : SlackSpace t m G) : HPRState t m G :=
  let Θbar : MultiTensor t s m :=
    WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
      ((predOp X).adjoint (y r) +
        (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
        (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
        (σ • u.ofLp.2.ofLp.2 r))
  let Sbar : MultiTensor (t - 1) s m := σ • (tempDiffOp t s m Θbar - u.ofLp.1)
  let Tbar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
    σ • (spatialDiffOp G t m Θbar - u.ofLp.2.ofLp.1)
  let Rbar : MultiTensor t s m := σ • (Θbar - u.ofLp.2.ofLp.2)
  let Wbar : MultiTensor (t - 1) s m :=
    VariationalAnalysis.proximalOp
      (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1
      (tempDiffOp t s m Θbar + σ⁻¹ • Sbar)
  let Zbar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
    VariationalAnalysis.proximalOp
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1
      (spatialDiffOp G t m Θbar + σ⁻¹ • Tbar)
  let Ubar : MultiTensor t s m :=
    VariationalAnalysis.proximalOp
      (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1
      (Θbar + σ⁻¹ • Rbar)
  mkHPRState Θbar Wbar Zbar Ubar Sbar Tbar Rbar

private lemma hprBarState_eq_liftDrVar {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) :
    hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H =
      liftDrVarToHPRState p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H) := by
  have h1 : ∀ r : Fin m, σ • (drVar σ H).ofLp.1 r =
      σ • H.ofLp.2.ofLp.1.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.1 r := fun r ↦ by
    change σ • (H.ofLp.2.ofLp.1.ofLp.1 r - σ⁻¹ • H.ofLp.2.ofLp.2.ofLp.1 r) =
      σ • H.ofLp.2.ofLp.1.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.1 r
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have h2 : ∀ r : Fin m, σ • (drVar σ H).ofLp.2.ofLp.1 r =
      σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 r := fun r ↦ by
    change σ • (H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 r - σ⁻¹ • H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 r) =
      σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 r
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have h3 : ∀ r : Fin m, σ • (drVar σ H).ofLp.2.ofLp.2 r =
      σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 r := fun r ↦ by
    change σ • (H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 r - σ⁻¹ • H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 r) =
      σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 r
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hΘ : (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ H r)) =
      WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        ((predOp X).adjoint (y r) +
          (tempDiffMatrix t)ᵀ * (σ • (drVar σ H).ofLp.1 r) +
          (σ • (drVar σ H).ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
          (σ • (drVar σ H).ofLp.2.ofLp.2 r)) := by
    ext r; congr 1; simp only [step1RhsSlice_def, h1, h2, h3]
  have hS (Θb : MultiTensor t s m) :
      H.ofLp.2.ofLp.2.ofLp.1 + σ • (tempDiffOp t s m Θb - H.ofLp.2.ofLp.1.ofLp.1) =
        σ • (tempDiffOp t s m Θb - (drVar σ H).ofLp.1) := by
    ext r i j
    have h := congr_arg (fun M : Matrix (Fin (t - 1)) (Fin s) ℝ ↦ M i j) (h1 r)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
  have hT (Θb : MultiTensor t s m) :
      H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
        σ • (spatialDiffOp G t m Θb - H.ofLp.2.ofLp.1.ofLp.2.ofLp.1) =
        σ • (spatialDiffOp G t m Θb - (drVar σ H).ofLp.2.ofLp.1) := by
    ext r i idx
    have h := congr_arg
      (fun M : Matrix (Fin t) (Fin (Fintype.card (SpatialEdge G))) ℝ ↦ M i idx) (h2 r)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
  have hR (Θb : MultiTensor t s m) :
      H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 + σ • (Θb - H.ofLp.2.ofLp.1.ofLp.2.ofLp.2) =
        σ • (Θb - (drVar σ H).ofLp.2.ofLp.2) := by
    ext r i j
    have h := congr_arg (fun M : Matrix (Fin t) (Fin s) ℝ ↦ M i j) (h3 r)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
  rw [hprBarState_def]
  unfold liftDrVarToHPRState
  dsimp only
  rw [hΘ, hS, hT, hR]

private lemma continuous_liftDrVarToHPRState {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) :
    Continuous (liftDrVarToHPRState p q G w X y lam1 lam2 lamt lamg σ hσ) := by
  have hsub : ∀ {a b : ℕ} {f g : SlackSpace t m G → MultiTensor a b m},
      Continuous f → Continuous g → Continuous fun u ↦ σ • (f u - g u) :=
    fun {a b f g} hf hg ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ Matrix (Fin a) (Fin b) ℝ) r).comp hf).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ Matrix (Fin a) (Fin b) ℝ) r).comp hg)).const_smul
        σ)
  have hadd : ∀ {a b : ℕ} {f g : SlackSpace t m G → MultiTensor a b m},
      Continuous f → Continuous g → Continuous fun u ↦ f u + σ⁻¹ • g u :=
    fun {a b f g} hf hg ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ Matrix (Fin a) (Fin b) ℝ) r).comp hf).add
        (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ Matrix (Fin a) (Fin b) ℝ) r).comp hg).const_smul
          σ⁻¹))
  have hu1 : Continuous (fun u : SlackSpace t m G ↦ (u.ofLp.1 : MultiTensor (t - 1) s m)) :=
    continuous_fst.comp continuous_induced_dom
  have hu2 : Continuous (fun u : SlackSpace t m G ↦
      (u.ofLp.2.ofLp.1 : MultiTensor t (Fintype.card (SpatialEdge G)) m)) :=
    continuous_fst.comp (continuous_induced_dom.comp (continuous_snd.comp continuous_induced_dom))
  have hu3 : Continuous (fun u : SlackSpace t m G ↦ (u.ofLp.2.ofLp.2 : MultiTensor t s m)) :=
    continuous_snd.comp (continuous_induced_dom.comp (continuous_snd.comp continuous_induced_dom))
  have hΘ : Continuous (fun u : SlackSpace t m G ↦
      (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        ((predOp X).adjoint (y r) +
          (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
          (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
          (σ • u.ofLp.2.ofLp.2 r)) : MultiTensor t s m)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
      (step1LinEquiv G X hσ).symm.continuous.comp ?_)
    have hr1 : Continuous (fun u : SlackSpace t m G ↦ u.ofLp.1 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ Matrix (Fin (t - 1)) (Fin s) ℝ) r).comp hu1
    have hr2 : Continuous (fun u : SlackSpace t m G ↦ u.ofLp.2.ofLp.1 r) :=
      (PiLp.continuous_apply 2
        (fun _ : Fin m ↦ Matrix (Fin t) (Fin (Fintype.card (SpatialEdge G))) ℝ) r).comp hu2
    have hr3 : Continuous (fun u : SlackSpace t m G ↦ u.ofLp.2.ofLp.2 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ Matrix (Fin t) (Fin s) ℝ) r).comp hu3
    have hc1 : Continuous (fun u : SlackSpace t m G ↦ (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r)) :=
      continuous_const.matrix_mul (hr1.const_smul σ)
    have hc2 : Continuous (fun u : SlackSpace t m G ↦
        (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ) :=
      (hr2.const_smul σ).matrix_mul continuous_const
    have hc3 : Continuous (fun u : SlackSpace t m G ↦ σ • u.ofLp.2.ofLp.2 r) :=
      hr3.const_smul σ
    exact ((continuous_const.add hc1).add hc2).add hc3
  have hS : Continuous (fun u : SlackSpace t m G ↦
      σ • (tempDiffOp t s m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        ((predOp X).adjoint (y r) +
          (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
          (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
          (σ • u.ofLp.2.ofLp.2 r))) - u.ofLp.1)) :=
    hsub ((tempDiffOp t s m).continuous.comp hΘ) hu1
  have hT : Continuous (fun u : SlackSpace t m G ↦
      σ • (spatialDiffOp G t m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        ((predOp X).adjoint (y r) +
          (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
          (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
          (σ • u.ofLp.2.ofLp.2 r))) - u.ofLp.2.ofLp.1)) :=
    hsub ((spatialDiffOp G t m).continuous.comp hΘ) hu2
  have hR : Continuous (fun u : SlackSpace t m G ↦
      σ • ((WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        ((predOp X).adjoint (y r) +
          (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
          (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
          (σ • u.ofLp.2.ofLp.2 r))) - u.ofLp.2.ofLp.2)) :=
    hsub hΘ hu3
  have hconvW : ConvexOn ℝ Set.univ (fun W' : MultiTensor (t - 1) s m ↦
      (1 / σ) * tempReg p lamt W') := by
    simpa only [smul_eq_mul] using (convexOn_tempReg p hlamt).smul (by positivity : 0 ≤ 1 / σ)
  have hconvZ : ConvexOn ℝ Set.univ
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (1 / σ) * spatialReg q G w lamg Z') := by
    simpa only [smul_eq_mul] using
      (convexOn_spatialReg q G w hlamg hw).smul (by positivity : 0 ≤ 1 / σ)
  have hconvU : ConvexOn ℝ Set.univ (fun U' : MultiTensor t s m ↦
      (1 / σ) * sparseGroupReg lam1 lam2 U') := by
    simpa only [smul_eq_mul] using (convexOn_sparseGroupReg hlam1 hlam2).smul
      (by positivity : 0 ≤ 1 / σ)
  have hproxW : Continuous
      (VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1) :=
    (MonotoneOperator.isMetricNonexpansive_id_iff.mp
      ((MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr
        (isFirmlyNonexpansive_proximalOp_coe (E := MultiTensor (t - 1) s m)
          (h := fun W' ↦ (1 / σ) * tempReg p lamt W') hconvW
          (continuous_const.mul (continuous_tempReg p lamt)))).isMetricNonexpansive
        ContinuousLinearMap.isPositive_id)).continuous
  have hproxZ : Continuous (VariationalAnalysis.proximalOp
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1) :=
    (MonotoneOperator.isMetricNonexpansive_id_iff.mp
      ((MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr
        (isFirmlyNonexpansive_proximalOp_coe
          (E := MultiTensor t (Fintype.card (SpatialEdge G)) m)
          (h := fun Z' ↦ (1 / σ) * spatialReg q G w lamg Z') hconvZ
          (continuous_const.mul (continuous_spatialReg q G w lamg)))).isMetricNonexpansive
        ContinuousLinearMap.isPositive_id)).continuous
  have hproxU : Continuous (VariationalAnalysis.proximalOp
      (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1) :=
    (MonotoneOperator.isMetricNonexpansive_id_iff.mp
      ((MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr
        (isFirmlyNonexpansive_proximalOp_coe (E := MultiTensor t s m)
          (h := fun U' ↦ (1 / σ) * sparseGroupReg lam1 lam2 U') hconvU
          (continuous_const.mul (continuous_sparseGroupReg lam1 lam2)))).isMetricNonexpansive
        ContinuousLinearMap.isPositive_id)).continuous
  have hW : Continuous (fun u : SlackSpace t m G ↦
      VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1
        (tempDiffOp t s m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
          ((predOp X).adjoint (y r) +
            (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
            (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
            (σ • u.ofLp.2.ofLp.2 r))) +
          σ⁻¹ • (σ • (tempDiffOp t s m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
            ((predOp X).adjoint (y r) +
              (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
              (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
              (σ • u.ofLp.2.ofLp.2 r))) - u.ofLp.1)))) :=
    hproxW.comp (hadd ((tempDiffOp t s m).continuous.comp hΘ) hS)
  have hZ : Continuous (fun u : SlackSpace t m G ↦
      VariationalAnalysis.proximalOp
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1
        (spatialDiffOp G t m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
          ((predOp X).adjoint (y r) +
            (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
            (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
            (σ • u.ofLp.2.ofLp.2 r))) +
          σ⁻¹ • (σ • (spatialDiffOp G t m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
            ((predOp X).adjoint (y r) +
              (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
              (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
              (σ • u.ofLp.2.ofLp.2 r))) - u.ofLp.2.ofLp.1)))) :=
    hproxZ.comp (hadd ((spatialDiffOp G t m).continuous.comp hΘ) hT)
  have hU : Continuous (fun u : SlackSpace t m G ↦
      VariationalAnalysis.proximalOp
        (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1
        ((WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
          ((predOp X).adjoint (y r) +
            (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
            (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
            (σ • u.ofLp.2.ofLp.2 r))) +
          σ⁻¹ • (σ • ((WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
            ((predOp X).adjoint (y r) +
              (tempDiffMatrix t)ᵀ * (σ • u.ofLp.1 r) +
              (σ • u.ofLp.2.ofLp.1 r) * (incidenceMatrix G)ᵀ +
              (σ • u.ofLp.2.ofLp.2 r))) - u.ofLp.2.ofLp.2)))) :=
    hproxU.comp (hadd hΘ hR)
  exact continuous_induced_rng.mpr (hΘ.prodMk
    (continuous_induced_rng.mpr
      ((continuous_induced_rng.mpr
        (hW.prodMk (continuous_induced_rng.mpr (hZ.prodMk hU)))).prodMk
        (continuous_induced_rng.mpr
          (hS.prodMk (continuous_induced_rng.mpr (hT.prodMk hR)))))))

private lemma halpern_reflected_tendsto_fixed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {T : E → E}
    (hT_firm : IsFirmlyNonexpansive T) {ustar : E} (hfix_star : ustar ∈ Function.fixedPoints T)
    (u₀ : E) :
    ∃ ubar ∈ Function.fixedPoints T,
      Tendsto (MonotoneOperator.reflectedHalpernIter T u₀) atTop (𝓝 ubar) := by
  let N := MonotoneOperator.reflectedOp T
  let u : ℕ → E := MonotoneOperator.reflectedHalpernIter T u₀
  have hT_lip : LipschitzWith 1 T :=
    MonotoneOperator.isMetricNonexpansive_id_iff.mp
      ((MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr hT_firm).isMetricNonexpansive
        ContinuousLinearMap.isPositive_id)
  have hN_lip : LipschitzWith 1 N :=
    MonotoneOperator.isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp hT_firm
  have hfix_closed : IsClosed (Function.fixedPoints T) :=
    isClosed_eq hT_lip.continuous continuous_id
  have hfix_conv : Convex ℝ (Function.fixedPoints T) := by
    intro x hx y' hy a b ha hb hab
    change T x = x at hx
    change T y' = y' at hy
    have hNx : N x = x := by
      dsimp only [N]; rw [MonotoneOperator.reflectedOp_apply, hx, two_smul, add_sub_cancel_right]
    have hNy : N y' = y' := by
      dsimp only [N]; rw [MonotoneOperator.reflectedOp_apply, hy, two_smul, add_sub_cancel_right]
    let z := a • x + b • y'
    have hzx : z - x = b • (y' - x) := by
      calc z - x = a • x + b • y' - (a + b) • x := by dsimp [z]; rw [hab, one_smul]
        _ = b • (y' - x) := by rw [add_smul, smul_sub]; abel
    have hzy : z - y' = -(a • (y' - x)) := by
      calc z - y' = a • x + b • y' - (a + b) • y' := by dsimp [z]; rw [hab, one_smul]
        _ = -(a • (y' - x)) := by rw [add_smul, smul_sub]; abel
    have hNzx : ‖N z - x‖ ≤ b * ‖y' - x‖ := by
      have h1 := hN_lip.norm_sub_le z x
      rw [hNx, NNReal.coe_one, one_mul, hzx, norm_smul, Real.norm_of_nonneg hb] at h1; exact h1
    have hNzy : ‖N z - y'‖ ≤ a * ‖y' - x‖ := by
      have h1 := hN_lip.norm_sub_le z y'
      rw [hNy, NNReal.coe_one, one_mul, hzy, norm_neg, norm_smul, Real.norm_of_nonneg ha] at h1
      exact h1
    have hNzz1 : ‖N z - z‖ ^ 2 =
        ‖N z - x‖ ^ 2 - 2 * b * ⟪N z - x, y' - x⟫_ℝ + b ^ 2 * ‖y' - x‖ ^ 2 := by
      rw [show N z - z = (N z - x) - b • (y' - x) by rw [← hzx]; abel,
        norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb]; ring
    have hNzz2 : ‖N z - y'‖ ^ 2 =
        ‖N z - x‖ ^ 2 - 2 * ⟪N z - x, y' - x⟫_ℝ + ‖y' - x‖ ^ 2 := by
      rw [show N z - y' = (N z - x) - (y' - x) by abel, norm_sub_sq_real]
    have hsq1 : ‖N z - x‖ ^ 2 ≤ (b * ‖y' - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNzx 2
    have hsq2 : ‖N z - y'‖ ^ 2 ≤ (a * ‖y' - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNzy 2
    have hNzz_zero : ‖N z - z‖ ^ 2 = 0 := by
      have ha_eq : a = 1 - b := by linarith
      have hcomb : ‖N z - z‖ ^ 2 =
          a * ‖N z - x‖ ^ 2 + b * ‖N z - y'‖ ^ 2 - a * b * ‖y' - x‖ ^ 2 := by
        calc ‖N z - z‖ ^ 2
            = (1 - b) * ‖N z - x‖ ^ 2 + b * ‖N z - y'‖ ^ 2 - (1 - b) * b * ‖y' - x‖ ^ 2 := by
              rw [hNzz1, hNzz2]; ring
          _ = a * ‖N z - x‖ ^ 2 + b * ‖N z - y'‖ ^ 2 - a * b * ‖y' - x‖ ^ 2 := by rw [← ha_eq]
      have hub : a * ‖N z - x‖ ^ 2 + b * ‖N z - y'‖ ^ 2 - a * b * ‖y' - x‖ ^ 2 ≤ 0 := by
        have h1m := mul_le_mul_of_nonneg_left hsq1 ha
        have h2m := mul_le_mul_of_nonneg_left hsq2 hb
        have hid : a * (b * ‖y' - x‖) ^ 2 + b * (a * ‖y' - x‖) ^ 2 - a * b * ‖y' - x‖ ^ 2 =
            a * b * (a + b - 1) * ‖y' - x‖ ^ 2 := by ring
        rw [hab] at hid; linarith
      nlinarith [sq_nonneg ‖N z - z‖]
    have hNz_eq : N z = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hNzz_zero))
    change T z = z
    have h2T : (2 : ℝ) • T z - z = z := hNz_eq
    have h2T' : (2 : ℝ) • T z = (2 : ℝ) • z := by
      calc (2 : ℝ) • T z = ((2 : ℝ) • T z - z) + z := by abel
        _ = z + z := by rw [h2T]
        _ = (2 : ℝ) • z := (two_smul ℝ z).symm
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h2T'
  let S_ball : Set E :=
    Function.fixedPoints T ∩ Metric.closedBall ustar (2 * ‖u₀ - ustar‖ + 1)
  have hS_compact : IsCompact S_ball :=
    (isCompact_closedBall ustar (2 * ‖u₀ - ustar‖ + 1)).of_isClosed_subset
      (hfix_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hS_nonempty : S_ball.Nonempty :=
    ⟨ustar, hfix_star, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨ubar, hubar_S, hubar_minS⟩ :=
    hS_compact.exists_isMinOn hS_nonempty (continuous_const.sub continuous_id).norm.continuousOn
  have hubar_mem : ubar ∈ Function.fixedPoints T := hubar_S.1
  have hubar_min : ∀ z ∈ Function.fixedPoints T, ‖u₀ - ubar‖ ≤ ‖u₀ - z‖ := by
    intro z hz
    by_cases hzb : z ∈ Metric.closedBall ustar (2 * ‖u₀ - ustar‖ + 1)
    · exact hubar_minS ⟨hz, hzb⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzb
      have h1 : ‖u₀ - ubar‖ ≤ ‖u₀ - ustar‖ :=
        hubar_minS ⟨hfix_star, Metric.mem_closedBall_self (by positivity)⟩
      change ‖u₀ - ubar‖ ≤ ‖u₀ - ustar‖ at h1
      have h2 : ‖z - ustar‖ ≤ ‖u₀ - ustar‖ + ‖u₀ - z‖ := by
        calc ‖z - ustar‖ = ‖(u₀ - ustar) - (u₀ - z)‖ := by congr 1; abel
          _ ≤ ‖u₀ - ustar‖ + ‖u₀ - z‖ := norm_sub_le _ _
      linarith
  have hubar_proj : ∀ z ∈ Function.fixedPoints T, ⟪u₀ - ubar, z - ubar⟫_ℝ ≤ 0 := by
    intro z hz
    by_cases hzeq : z = ubar
    · simp [hzeq]
    · have hdz_pos : 0 < ‖z - ubar‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzeq))
      by_contra hpos
      push Not at hpos
      let s := min 1 (⟪u₀ - ubar, z - ubar⟫_ℝ / ‖z - ubar‖ ^ 2)
      have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hpos hdz_pos)
      have hs_le1 : s ≤ 1 := min_le_left _ _
      have hs_le2 : s * ‖z - ubar‖ ^ 2 ≤ ⟪u₀ - ubar, z - ubar⟫_ℝ :=
        (le_div_iff₀ hdz_pos).mp (min_le_right _ _)
      have hcomb_mem : (1 - s) • ubar + s • z ∈ Function.fixedPoints T :=
        hfix_conv hubar_mem hz (sub_nonneg.mpr hs_le1) hs_pos.le (by ring)
      have hnorm_ge : ‖u₀ - ubar‖ ^ 2 ≤ ‖u₀ - ((1 - s) • ubar + s • z)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hubar_min _ hcomb_mem) 2
      have hsplit : u₀ - ((1 - s) • ubar + s • z) = (u₀ - ubar) - s • (z - ubar) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hnorm_rhs : ‖u₀ - ((1 - s) • ubar + s • z)‖ ^ 2 =
          ‖u₀ - ubar‖ ^ 2 - 2 * (s * ⟪u₀ - ubar, z - ubar⟫_ℝ) + (s * ‖z - ubar‖) ^ 2 := by
        rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hs_pos.le]
      rw [hnorm_rhs] at hnorm_ge
      nlinarith
  have hubar_N : N ubar = ubar := by
    dsimp only [N]
    rw [MonotoneOperator.reflectedOp_apply, hubar_mem, two_smul, add_sub_cancel_right]
  have huk_bound : ∀ k, ‖u k - ustar‖ ≤ ‖u₀ - ustar‖ := by
    intro k
    induction k with
    | zero => simp [u]
    | succ k ih =>
      dsimp only [u]
      rw [MonotoneOperator.reflectedHalpernIter_succ, ← MonotoneOperator.reflectedOp_apply]
      have ha : 0 ≤ (1 / (k + 2 : ℝ)) := by positivity
      have hb : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by positivity
      have hab : ((k + 1 : ℝ) / (k + 2 : ℝ)) + (1 / (k + 2 : ℝ)) = 1 := by field_simp; ring
      have hsplit : ((k + 1 : ℝ) / (k + 2 : ℝ)) •
            MonotoneOperator.reflectedOp T (MonotoneOperator.reflectedHalpernIter T u₀ k) +
          (1 / (k + 2 : ℝ)) • u₀ - ustar =
          ((k + 1 : ℝ) / (k + 2 : ℝ)) •
            (MonotoneOperator.reflectedOp T (MonotoneOperator.reflectedHalpernIter T u₀ k) -
              ustar) +
          (1 / (k + 2 : ℝ)) • (u₀ - ustar) := by
        calc ((k + 1 : ℝ) / (k + 2 : ℝ)) •
              MonotoneOperator.reflectedOp T (MonotoneOperator.reflectedHalpernIter T u₀ k) +
            (1 / (k + 2 : ℝ)) • u₀ - ustar
            = ((k + 1 : ℝ) / (k + 2 : ℝ)) •
              MonotoneOperator.reflectedOp T (MonotoneOperator.reflectedHalpernIter T u₀ k) +
            (1 / (k + 2 : ℝ)) • u₀ -
            (((k + 1 : ℝ) / (k + 2 : ℝ)) + (1 / (k + 2 : ℝ))) • ustar := by
              rw [hab, one_smul]
          _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) •
              (MonotoneOperator.reflectedOp T (MonotoneOperator.reflectedHalpernIter T u₀ k) -
                ustar) +
            (1 / (k + 2 : ℝ)) • (u₀ - ustar) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsplit]
      have hN_fix : N ustar = ustar := by
        dsimp only [N]
        rw [MonotoneOperator.reflectedOp_apply, hfix_star, two_smul, add_sub_cancel_right]
      have hN_le : ‖N (u k) - ustar‖ ≤ ‖u₀ - ustar‖ := by
        have h1 := hN_lip.norm_sub_le (u k) ustar
        rw [hN_fix, NNReal.coe_one, one_mul] at h1
        exact h1.trans ih
      calc ‖((k + 1 : ℝ) / (k + 2 : ℝ)) • (N (u k) - ustar) +
            (1 / (k + 2 : ℝ)) • (u₀ - ustar)‖
          ≤ ‖((k + 1 : ℝ) / (k + 2 : ℝ)) • (N (u k) - ustar)‖ +
            ‖(1 / (k + 2 : ℝ)) • (u₀ - ustar)‖ := norm_add_le _ _
        _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) * ‖N (u k) - ustar‖ +
            (1 / (k + 2 : ℝ)) * ‖u₀ - ustar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha]
        _ ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * ‖u₀ - ustar‖ +
            (1 / (k + 2 : ℝ)) * ‖u₀ - ustar‖ := by gcongr
        _ = ‖u₀ - ustar‖ := by rw [← add_mul, hab, one_mul]
  have hu_rate : ∀ k, ‖u k - T (u k)‖ ≤ ‖u₀ - ustar‖ / (k + 1 : ℝ) := fun k ↦
    MonotoneOperator.norm_sub_reflectedHalpernIter_le hT_firm hfix_star u₀ k
  have hlimsup : ∀ ε > 0, ∀ᶠ k in atTop, ⟪u₀ - ubar, u k - ubar⟫_ℝ ≤ ε := by
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_gt⟩ := Filter.extraction_of_frequently_atTop hnot
    have hmem_ball : ∀ n, u (φ n) ∈ Metric.closedBall ustar ‖u₀ - ustar‖ := fun n ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact huk_bound (φ n)
    obtain ⟨z, _, ψ, hψ_mono, hz_lim⟩ :=
      (isCompact_closedBall ustar ‖u₀ - ustar‖).tendsto_subseq hmem_ball
    have hsub_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hres_lim : Tendsto (fun n ↦ u (φ (ψ n)) - T (u (φ (ψ n)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hu_rate (φ (ψ n))) ?_
      have hnat : Tendsto (fun n : ℕ ↦ (φ (ψ n) : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop)
      simpa using tendsto_const_nhds.div_atTop hnat
    have hz_fix : z ∈ Function.fixedPoints T := by
      change T z = z
      have hlim1 : Tendsto (fun n ↦ u (φ (ψ n)) - T (u (φ (ψ n)))) atTop (𝓝 (z - T z)) :=
        hz_lim.sub (hT_lip.continuous.tendsto z |>.comp hz_lim)
      exact (sub_eq_zero.mp (tendsto_nhds_unique hlim1 hres_lim)).symm
    have hge : ε ≤ ⟪u₀ - ubar, z - ubar⟫_ℝ := by
      have hinner_lim : Tendsto (fun n ↦ ⟪u₀ - ubar, u (φ (ψ n)) - ubar⟫_ℝ) atTop
          (𝓝 ⟪u₀ - ubar, z - ubar⟫_ℝ) :=
        (continuous_const.inner (continuous_id.sub continuous_const)).tendsto z |>.comp hz_lim
      exact ge_of_tendsto hinner_lim
        (Eventually.of_forall fun n ↦ le_of_lt (not_le.mp (hφ_gt (ψ n))))
    linarith [hubar_proj z hz_fix]
  refine ⟨ubar, hubar_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε := δ ^ 2 / 32
  have hε : 0 < ε := by positivity
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hlimsup ε hε)
  have hres_tend : Tendsto (fun k ↦ ‖u k - T (u k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hu_rate ?_
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hnat
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hres_tend
    (ε / (4 * (‖u₀ - ubar‖ + 1))) (by positivity)
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (‖u₀ - ubar‖ ^ 2 / ε)
  let K := max K₁ (max K₂ K₃)
  have hrec : ∀ k ≥ K,
      ‖u (k + 1) - ubar‖ ^ 2 ≤
        (1 - 1 / (k + 2 : ℝ)) * ‖u k - ubar‖ ^ 2 + (1 / (k + 2 : ℝ)) * (5 * ε) := by
    intro k hk
    let α := 1 / (k + 2 : ℝ)
    have hα_pos : 0 < α := by positivity
    have h1α_pos : 0 < 1 - α := by
      have : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; linarith
      linarith
    have hsplit : u (k + 1) - ubar = α • (u₀ - ubar) + (1 - α) • (N (u k) - ubar) := by
      have hu1 : u (k + 1) = α • u₀ + (1 - α) • N (u k) := by
        dsimp only [u, N, α]
        rw [MonotoneOperator.reflectedHalpernIter_succ, ← MonotoneOperator.reflectedOp_apply]
        have h1 : 1 - 1 / (k + 2 : ℝ) = (k + 1 : ℝ) / (k + 2 : ℝ) := by field_simp; ring
        rw [h1]; abel
      rw [hu1]
      calc α • u₀ + (1 - α) • N (u k) - ubar
          = α • u₀ + (1 - α) • N (u k) - (1 : ℝ) • ubar := by rw [one_smul]
        _ = α • u₀ + (1 - α) • N (u k) - (α + (1 - α)) • ubar := by ring_nf
        _ = α • (u₀ - ubar) + (1 - α) • (N (u k) - ubar) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    have hexp : ‖u (k + 1) - ubar‖ ^ 2 =
        (1 - α) ^ 2 * ‖N (u k) - ubar‖ ^ 2 +
        2 * α * (1 - α) * ⟪u₀ - ubar, N (u k) - ubar⟫_ℝ +
        α ^ 2 * ‖u₀ - ubar‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg h1α_pos.le,
        real_inner_smul_left, real_inner_smul_right]; ring
    have hN_le : ‖N (u k) - ubar‖ ^ 2 ≤ ‖u k - ubar‖ ^ 2 := by
      have h1 := hN_lip.norm_sub_le (u k) ubar
      rw [hubar_N, NNReal.coe_one, one_mul] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hN_diff : N (u k) - ubar = (u k - ubar) - (2 : ℝ) • (u k - T (u k)) := by
      dsimp only [N]; rw [MonotoneOperator.reflectedOp_apply, two_smul]; module
    have hinner_N : ⟪u₀ - ubar, N (u k) - ubar⟫_ℝ ≤ 2 * ε := by
      rw [hN_diff, inner_sub_right, real_inner_smul_right]
      have h1 : ⟪u₀ - ubar, u k - ubar⟫_ℝ ≤ ε := hK₁ k (le_trans (le_max_left _ _) hk)
      have h2 : ‖u k - T (u k)‖ < ε / (4 * (‖u₀ - ubar‖ + 1)) := by
        simpa [Real.dist_eq] using
          hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
      have h3 := abs_real_inner_le_norm (u₀ - ubar) (u k - T (u k))
      rw [abs_le] at h3
      have h4 : 2 * (‖u₀ - ubar‖ * ‖u k - T (u k)‖) ≤ ε := by
        have hb1 : ‖u₀ - ubar‖ * ‖u k - T (u k)‖ ≤
            (‖u₀ - ubar‖ + 1) * (ε / (4 * (‖u₀ - ubar‖ + 1))) := by
          gcongr; linarith
        have hb2 : (‖u₀ - ubar‖ + 1) * (ε / (4 * (‖u₀ - ubar‖ + 1))) = ε / 4 := by
          field_simp [show ‖u₀ - ubar‖ + 1 ≠ 0 by positivity]
        linarith
      linarith [h3.1]
    have hα_bound : α * ‖u₀ - ubar‖ ^ 2 ≤ ε := by
      have hk3 : (K₃ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
      have hdiv : ‖u₀ - ubar‖ ^ 2 / ε < k + 2 := by linarith
      have hmul := (div_lt_iff₀ hε).mp hdiv
      dsimp [α]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have h1α_sq : (1 - α) ^ 2 ≤ 1 - α := by nlinarith
    have hmul_sq : (1 - α) ^ 2 * ‖N (u k) - ubar‖ ^ 2 ≤ (1 - α) * ‖u k - ubar‖ ^ 2 := by
      calc (1 - α) ^ 2 * ‖N (u k) - ubar‖ ^ 2 ≤ (1 - α) ^ 2 * ‖u k - ubar‖ ^ 2 := by gcongr
        _ ≤ (1 - α) * ‖u k - ubar‖ ^ 2 := by gcongr
    have hmul_in : 2 * α * (1 - α) * ⟪u₀ - ubar, N (u k) - ubar⟫_ℝ ≤ α * (4 * ε) := by
      calc 2 * α * (1 - α) * ⟪u₀ - ubar, N (u k) - ubar⟫_ℝ
          ≤ 2 * α * (1 - α) * (2 * ε) := by gcongr
        _ ≤ (2 * α * 1) * (2 * ε) := by gcongr; linarith
        _ = α * (4 * ε) := by ring
    nlinarith [show α ^ 2 * ‖u₀ - ubar‖ ^ 2 = α * (α * ‖u₀ - ubar‖ ^ 2) by ring]
  have hind : ∀ n : ℕ, ‖u (K + n) - ubar‖ ^ 2 ≤
      ((K + 1 : ℝ) / (K + 1 + n : ℝ)) * ‖u K - ubar‖ ^ 2 + 5 * ε := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hd : (K + 1 : ℝ) ≠ 0 := by positivity
      rw [div_self hd, one_mul]
      linarith [show 0 ≤ 5 * ε by positivity]
    | succ n ihn =>
      have hstep := hrec (K + n) (Nat.le_add_right K n)
      have h1α : 1 - 1 / ((K + n : ℕ) + 2 : ℝ) =
          (K + 1 + n : ℝ) / (K + 1 + (n + 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_add]; field_simp; ring
      have hα : 1 / ((K + n : ℕ) + 2 : ℝ) =
          1 / (K + 1 + (n + 1 : ℕ) : ℝ) := by push_cast [Nat.cast_add]; ring
      have h1α_nn : 0 ≤ 1 - 1 / ((K + n : ℕ) + 2 : ℝ) := by rw [h1α]; positivity
      rw [show K + (n + 1) = (K + n) + 1 by omega] at *
      rw [h1α] at hstep
      have hm := mul_le_mul_of_nonneg_left ihn h1α_nn
      rw [h1α] at hm
      have hprod : ((K + 1 + n : ℝ) / (K + 1 + (n + 1 : ℕ) : ℝ)) *
          (((K + 1 : ℝ) / (K + 1 + n : ℝ)) * ‖u K - ubar‖ ^ 2 + 5 * ε) +
          (1 / ((K + n : ℕ) + 2 : ℝ)) * (5 * ε) =
          ((K + 1 : ℝ) / (K + 1 + (n + 1 : ℕ) : ℝ)) * ‖u K - ubar‖ ^ 2 + 5 * ε := by
        rw [hα]
        have hd1 : (K + 1 + n : ℝ) ≠ 0 := by positivity
        have hd2 : (K + 1 + (n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast [Nat.cast_add]; field_simp [hd1, hd2]; ring
      linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K + 1 : ℝ) * ‖u K - ubar‖ ^ 2 / ε)
  refine ⟨K + N₀, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hn_ge : (N₀ : ℝ) ≤ ((N₀ + n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N₀ n)
  have hterm : ((K + 1 : ℝ) / (K + 1 + (N₀ + n : ℕ) : ℝ)) * ‖u K - ubar‖ ^ 2 ≤ ε := by
    have hdiv : (K + 1 : ℝ) * ‖u K - ubar‖ ^ 2 / ε < (K + 1 + (N₀ + n : ℕ) : ℝ) := by linarith
    have hmul := (div_lt_iff₀ hε).mp hdiv
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hsq := hind (N₀ + n)
  have hlt : ‖u (K + (N₀ + n)) - ubar‖ ^ 2 < δ ^ 2 := by
    have hδ2 : 6 * ε < δ ^ 2 := by dsimp [ε]; nlinarith
    linarith
  rw [dist_eq_norm, show K + N₀ + n = K + (N₀ + n) by omega]
  change ‖u (K + (N₀ + n)) - ubar‖ < δ
  have h1 := sq_lt_sq.mp hlt
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hδ.le] at h1

/-- **Theorem 2 (Global convergence of Algorithm 1,
line 662 of `GGFL_arxiv.tex`)**: whenever `0 < λ₁` or `predOp X` is injective, the sequence
`\{\overline{H}_{k+1}\}` generated by Algorithm 1 converges to a KKT point `H*` of
`\label{prob-multi-refor}`. -/
theorem tendsto_hprBarSeq_isMultiGGFLKKT {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ)
    (hcoerc : 0 < lam1 ∨ Function.Injective (predOp X)) (H₀ : HPRState t m G) :
    ∃ Hlim : HPRState t m G,
      IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg Hlim ∧
      Tendsto (hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀) atTop (𝓝 Hlim) := by
  obtain ⟨Hstar, hKKT⟩ := exists_isMultiGGFLKKT p q G w X y hlam1 hlam2 hlamt hlamg hw hcoerc
  obtain ⟨ubar, hubar_mem, hu_lim⟩ := halpern_reflected_tendsto_fixed
    (isFirmlyNonexpansive_drOp p q G w X y hlam1 hlam2 hlamt hlamg hw hσ)
    (drVar_mem_fixedPoints_drOp_of_kkt p q G w X y hlam1 hlam2 hlamt hlamg hw hσ hKKT)
    (drVar σ H₀)
  let Hlim : HPRState t m G := liftDrVarToHPRState p q G w X y lam1 lam2 lamt lamg σ hσ ubar
  have hlim_tend : Tendsto (hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀) atTop (𝓝 Hlim) := by
    have hfn : hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ =
        liftDrVarToHPRState p q G w X y lam1 lam2 lamt lamg σ hσ ∘
          MonotoneOperator.reflectedHalpernIter
            (drOp p q G w X y lam1 lam2 lamt lamg σ hσ) (drVar σ H₀) := by
      ext k
      change hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k =
        liftDrVarToHPRState p q G w X y lam1 lam2 lamt lamg σ hσ
          (MonotoneOperator.halpernIter
            (MonotoneOperator.reflectedOp (drOp p q G w X y lam1 lam2 lamt lamg σ hσ))
            (drVar σ H₀) k)
      rw [← drVar_hprSeq]
      exact hprBarState_eq_liftDrVar p q G w X y lam1 lam2 lamt lamg σ hσ _
    rw [hfn]
    exact ((continuous_liftDrVarToHPRState p q G w X y hlam1 hlam2 hlamt hlamg hw hσ).tendsto
      ubar).comp hu_lim
  let Hdummy : HPRState t m G :=
    mkHPRState 0 ubar.ofLp.1 ubar.ofLp.2.ofLp.1 ubar.ofLp.2.ofLp.2 0 0 0
  have hdummy_dr : drVar σ Hdummy = ubar := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · change ubar.ofLp.1 - σ⁻¹ • (0 : MultiTensor (t - 1) s m) = ubar.ofLp.1
      rw [smul_zero, sub_zero]
    · apply WithLp.ofLp_injective; apply Prod.ext
      · change ubar.ofLp.2.ofLp.1 -
            σ⁻¹ • (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) = ubar.ofLp.2.ofLp.1
        rw [smul_zero, sub_zero]
      · change ubar.ofLp.2.ofLp.2 - σ⁻¹ • (0 : MultiTensor t s m) = ubar.ofLp.2.ofLp.2
        rw [smul_zero, sub_zero]
  have hlim_eq : hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ Hdummy = Hlim := by
    rw [hprBarState_eq_liftDrVar, hdummy_dr]
  have hgrad_lim := gradQuadLoss_hprBarState_eq_zero p q G w X y lam1 lam2 lamt lamg σ hσ Hdummy
  obtain ⟨hW_lim, hZ_lim, hU_lim⟩ :=
    hprBarState_prox_subgrad p q G w X y hlam1 hlam2 hlamt hlamg hw hσ Hdummy
  rw [hlim_eq] at hgrad_lim hW_lim hZ_lim hU_lim
  have hdr_lim : drVar σ Hlim = ubar := by
    rw [← hlim_eq, drVar_hprBarState_eq, hdummy_dr]
    exact hubar_mem
  have hPW0 : tempDiffOp t s m Hlim.ofLp.1 - Hlim.ofLp.2.ofLp.1.ofLp.1 = 0 := by
    have hd1 : Hlim.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • Hlim.ofLp.2.ofLp.2.ofLp.1 = ubar.ofLp.1 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.1) hdr_lim
    have hS_def :
        Hlim.ofLp.2.ofLp.2.ofLp.1 = σ • (tempDiffOp t s m Hlim.ofLp.1 - ubar.ofLp.1) := rfl
    rw [hS_def, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul] at hd1
    calc tempDiffOp t s m Hlim.ofLp.1 - Hlim.ofLp.2.ofLp.1.ofLp.1
        = -(Hlim.ofLp.2.ofLp.1.ofLp.1 - (tempDiffOp t s m Hlim.ofLp.1 - ubar.ofLp.1) -
            ubar.ofLp.1) := by abel
      _ = -(ubar.ofLp.1 - ubar.ofLp.1) := by rw [hd1]
      _ = 0 := by simp
  have hQZ0 : spatialDiffOp G t m Hlim.ofLp.1 - Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.1 = 0 := by
    have hd2 : Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • Hlim.ofLp.2.ofLp.2.ofLp.2.ofLp.1 =
        ubar.ofLp.2.ofLp.1 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.2.ofLp.1) hdr_lim
    have hT_def : Hlim.ofLp.2.ofLp.2.ofLp.2.ofLp.1 =
        σ • (spatialDiffOp G t m Hlim.ofLp.1 - ubar.ofLp.2.ofLp.1) := rfl
    rw [hT_def, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul] at hd2
    calc spatialDiffOp G t m Hlim.ofLp.1 - Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.1
        = -(Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
            (spatialDiffOp G t m Hlim.ofLp.1 - ubar.ofLp.2.ofLp.1) - ubar.ofLp.2.ofLp.1) := by
          abel
      _ = -(ubar.ofLp.2.ofLp.1 - ubar.ofLp.2.ofLp.1) := by rw [hd2]
      _ = 0 := by simp
  have hΘU0 : Hlim.ofLp.1 - Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.2 = 0 := by
    have hd3 : Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • Hlim.ofLp.2.ofLp.2.ofLp.2.ofLp.2 =
        ubar.ofLp.2.ofLp.2 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.2.ofLp.2) hdr_lim
    have hR_def : Hlim.ofLp.2.ofLp.2.ofLp.2.ofLp.2 =
        σ • (Hlim.ofLp.1 - ubar.ofLp.2.ofLp.2) := rfl
    rw [hR_def, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul] at hd3
    calc Hlim.ofLp.1 - Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.2
        = -(Hlim.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
            (Hlim.ofLp.1 - ubar.ofLp.2.ofLp.2) - ubar.ofLp.2.ofLp.2) := by
          abel
      _ = -(ubar.ofLp.2.ofLp.2 - ubar.ofLp.2.ofLp.2) := by rw [hd3]
      _ = 0 := by simp
  rw [hPW0, smul_zero, add_zero] at hW_lim
  rw [hQZ0, smul_zero, add_zero] at hZ_lim
  rw [hΘU0, smul_zero, add_zero] at hU_lim
  exact ⟨Hlim, ⟨hgrad_lim, hW_lim, hZ_lim, hU_lim, hPW0, hQZ0, hΘU0⟩, hlim_tend⟩

end Papers.arxiv_2602_14480
