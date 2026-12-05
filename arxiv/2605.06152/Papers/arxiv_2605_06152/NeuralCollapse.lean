module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian
   Zhou, "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes",
   arXiv:2605.06152 (v5), https://arxiv.org/abs/2605.06152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06152.FloatingPointSoftmax
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Collapse Geometry, Classifier Calculus, Weight Drift, and Feature Drift Force

This module formalizes the classifier-layer calculus, Neural Collapse geometry, global-mean
orthogonality, global weight drift, and feature-gradient drift force results from
"Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes" (`arXiv:2605.06152v5`)
under standard Lean axioms:

1. **Classifier-layer Fréchet calculus and zero-sum breakdown** (Section 3.2 Eq. (4),
   Appendix A.1.3 Eqs. (9)–(10), Appendix C.1.2–C.1.3 Eqs. (13)–(17), Appendix C.2 Eq. (26)):
   Fréchet derivatives of `crossEntropyLoss` with respect to classifier weights `W`, biases `b`,
   and feature vectors `h`, proving exact gradient formulas `∇_{W_k} L = (ŷ_k - y_k) • h`,
   `∇_{b_k} L = ŷ_k - y_k`, and `∇_h L = ∑_k (ŷ_k - y_k) • W_k`, weight-vs-bias norm scaling,
   exact zero-sum conservation, and Softmax Collapse zero-sum breakdown
   `∑_k ∇_{W_k}^{SC} L = ε • h`.
2. **Neural Collapse geometry and global-mean orthogonality** (Section 3.1 Definition 3.3,
   Section 3.2 Definition 3.5, Appendix C.1.4 Eqs. (18)–(20), Appendix C.3.1 Lemma C.1
   Eqs. (35)–(37)):
   global mean, centered vectors, Simplex ETF (`IsSimplexETF`), pairwise orthogonal ReLU class
   means, orthogonality `μ_G ⊥ span{μ_k^*}` (`lemma_orthogonality`), drifted Neural Collapse
   (`IsDriftedNCState`), and exact ETF residual mass
   `ε = (K - 1) exp(-(K / (K - 1)) ‖W^*‖ ‖μ^*‖)`.
3. **Global weight drift and feature-gradient drift force** (Section 3.2 Theorem 3.4,
   Proposition 3.6, Eqs. (3) and (5), Appendix C.1.5 Eqs. (21)–(25), Appendix C.2 Eqs. (26)–(34),
   Appendix C.3.3 Eqs. (50)–(53), Appendix A.4 Eq. (12)):
   class-balanced batch weight drift `E_B[Δ W_G] = -(η ε / K) μ_G` for general batch size
   `B = K * m` (`thm_weight_drift`, `thm_weight_drift_of_isDriftedNCState`), orthogonal projection
   `orthProj` bridged to Mathlib's `Submodule.starProjection`, feature-gradient projection
   `Proj_{W_G}(∇_h^{SC} L) = ε W_G` (`thm_nfc_force`, `thm_nfc_force_ne_zero`), exact ETF
   parallel-to-perpendicular update ratio, class-balanced batch cancellation of perpendicular
   feature gradients (`batchMean_scFeatureGrad_eq`), and the four-term output logit expansion.
4. **Joint intended-domain non-vacuity witness**:
   a concrete `K = 3` ReLU-orthant configuration in `EuclideanSpace ℝ (Fin 3)` simultaneously
   satisfying Lemma C.1, `IsDriftedNCState`, IEEE-754 `float32` round-to-nearest Softmax Collapse
   (`rnLogSumExp 24 ... = z r`), Theorem 3.4, Proposition 3.6 with strictly nonzero drift force,
   and exact batch cancellation.

## Main declarations

- `Papers.arxiv_2605_06152.classifierLogit`,
  `Papers.arxiv_2605_06152.affineClassifierLogit`,
  `Papers.arxiv_2605_06152.exactWeightGrad`,
  `Papers.arxiv_2605_06152.exactBiasGrad`,
  `Papers.arxiv_2605_06152.scWeightGrad`,
  `Papers.arxiv_2605_06152.hasFDerivAt_crossEntropyLoss_weights`,
  `Papers.arxiv_2605_06152.hasFDerivAt_crossEntropyLoss_bias`,
  `Papers.arxiv_2605_06152.hasFDerivAt_crossEntropyLoss_feature`,
  `Papers.arxiv_2605_06152.norm_exactWeightGrad_eq_abs_exactBiasGrad_mul_norm`,
  `Papers.arxiv_2605_06152.sum_exactWeightGrad_eq_zero`,
  `Papers.arxiv_2605_06152.sum_scWeightGrad_eq_residualMass_smul`.
- `Papers.arxiv_2605_06152.globalMean`,
  `Papers.arxiv_2605_06152.centeredVec`,
  `Papers.arxiv_2605_06152.IsSimplexETF`,
  `Papers.arxiv_2605_06152.lemma_orthogonality`,
  `Papers.arxiv_2605_06152.isSimplexETF_centeredVec_of_pairwise_orthogonal`,
  `Papers.arxiv_2605_06152.IsDriftedNCState`,
  `Papers.arxiv_2605_06152.nc_residualMass_eq`,
  `Papers.arxiv_2605_06152.thm_weight_drift`,
  `Papers.arxiv_2605_06152.thm_weight_drift_of_isDriftedNCState`.
- `Papers.arxiv_2605_06152.orthProj`,
  `Papers.arxiv_2605_06152.orthProj_eq_starProjection`,
  `Papers.arxiv_2605_06152.exactFeatureGrad`,
  `Papers.arxiv_2605_06152.scFeatureGrad`,
  `Papers.arxiv_2605_06152.thm_nfc_force`,
  `Papers.arxiv_2605_06152.thm_nfc_force_ne_zero`,
  `Papers.arxiv_2605_06152.norm_scFeatureGrad_par_div_perp`,
  `Papers.arxiv_2605_06152.batchMean_scFeatureGrad_eq`,
  `Papers.arxiv_2605_06152.logit_decomposition_eq`,
  `Papers.arxiv_2605_06152.neuralCollapse_nonvacuity_fin3`.

## Source correspondence

- Section 3.1 Definition 3.3 and Section 3.2 Definition 3.5 ($\mathrm{NC3}'$): `globalMean`,
  `centeredVec`, `IsSimplexETF`, `IsDriftedNCState`, `isDriftedNCState_of_selfDuality`.
- Section 3.2 Theorem 3.4 (`\label{thm:weight_drift}`), Eqs. (3)–(4), and Appendix C.1
  (Eqs. (13)–(25)): `hasFDerivAt_crossEntropyLoss_weights`, `sum_exactWeightGrad_eq_zero`,
  `sum_scWeightGrad_eq_residualMass_smul`, `nc_logit_sub_eq`, `nc_scProb_of_ne_eq`,
  `nc_residualMass_eq`, `classBalancedFeatureSum_eq`, `thm_weight_drift`,
  `thm_weight_drift_of_isDriftedNCState`.
- Section 3.2 Proposition 3.6 (`\label{thm:nfc_force}`), Eq. (5), Appendix C.2 (Eqs. (26)–(34)),
  and Appendix C.3.3 (Eqs. (50)–(53)): `hasFDerivAt_crossEntropyLoss_feature`, `orthProj`,
  `orthProj_eq_starProjection`, `scFeatureGrad`, `thm_nfc_force`, `thm_nfc_force_ne_zero`,
  `scFeatureGrad_perp_eq_of_uniform_incorrect`, `norm_scFeatureGrad_par_div_perp`,
  `batchMean_scFeatureGrad_eq`.
- Appendix A.1.3 (Eqs. (9)–(10)) and Appendix A.4 (Eq. (12)):
  `hasFDerivAt_crossEntropyLoss_bias`, `norm_exactWeightGrad_eq_abs_exactBiasGrad_mul_norm`,
  `logit_decomposition_eq`, `mean_logit_decomposition_eq`.
- Appendix C.3.1 Lemma C.1 (`\label{lemma:orthogonality}`, Eqs. (35)–(37)):
  `norm_sq_globalMean_of_pairwise_orthogonal`, `inner_globalMean_of_pairwise_orthogonal`,
  `inner_globalMean_centeredVec_eq_zero`, `lemma_orthogonality`,
  `isSimplexETF_centeredVec_of_pairwise_orthogonal`.
-/

public section

namespace Papers.arxiv_2605_06152

open scoped RealInnerProductSpace

section ClassifierCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear classifier output logit `z_k = ⟪W_k, h⟫` for class `k` and feature vector `h`. -/
noncomputable def classifierLogit {K : ℕ} (W : Fin K → E) (h : E) (k : Fin K) : ℝ :=
  ⟪W k, h⟫

theorem classifierLogit_def {K : ℕ} (W : Fin K → E) (h : E) (k : Fin K) :
    classifierLogit W h k = ⟪W k, h⟫ := by rfl

/-- Affine classifier output logit `z_k = ⟪W_k, h⟫ + b_k` with bias `b : Fin K → ℝ`. -/
noncomputable def affineClassifierLogit {K : ℕ} (W : Fin K → E) (b : Fin K → ℝ)
    (h : E) (k : Fin K) : ℝ :=
  ⟪W k, h⟫ + b k

theorem affineClassifierLogit_def {K : ℕ} (W : Fin K → E) (b : Fin K → ℝ) (h : E) (k : Fin K) :
    affineClassifierLogit W b h k = ⟪W k, h⟫ + b k := by rfl

/-- Exact cross-entropy classifier weight gradient `∇_{W_k} L = (ŷ_k - y_k) • h` for a sample
with feature vector `h : E` and ground-truth label `r : Fin K`. -/
def exactWeightGrad {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) (k : Fin K) : E :=
  (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • h

theorem exactWeightGrad_def {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) (k : Fin K) :
    exactWeightGrad yHat r h k =
      (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • h := by rfl

/-- Exact cross-entropy classifier bias gradient `∇_{b_k} L = ŷ_k - y_k`. -/
def exactBiasGrad {K : ℕ} (yHat : Fin K → ℝ) (r k : Fin K) : ℝ :=
  yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k

theorem exactBiasGrad_def {K : ℕ} (yHat : Fin K → ℝ) (r k : Fin K) :
    exactBiasGrad yHat r k = yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k := by rfl

/-- Exact feature gradient `∇_h L = ∑ k, (ŷ_k - y_k) • W_k`. -/
def exactFeatureGrad {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ) (r : Fin K) : E :=
  ∑ k : Fin K, (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • W k

theorem exactFeatureGrad_def {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ) (r : Fin K) :
    exactFeatureGrad W yHat r =
      ∑ k : Fin K, (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • W k := by rfl

/-- Fréchet derivative of cross-entropy loss with respect to the classifier weight family `W`:
the directional derivative along `δW : Fin K → E` equals
`∑ k, ⟪exactWeightGrad (softmax z) r h k, δW k⟫`, confirming `∇_{W_k} L = (ŷ_k - y_k) • h`. -/
theorem hasFDerivAt_crossEntropyLoss_weights {K : ℕ} [NeZero K] (W : Fin K → E)
    (b : Fin K → ℝ) (h : E) (r : Fin K) :
    let z := affineClassifierLogit W b h
    HasFDerivAt (fun W' : Fin K → E ↦
        crossEntropyLoss (Pi.single r (1 : ℝ)) (affineClassifierLogit W' b h))
      (∑ k : Fin K,
        (Finset.univ.softmax z k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) •
          ((innerSL ℝ h).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ E) k))) W := by
  intro z
  let L_W : (Fin K → E) →L[ℝ] (Fin K → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin K ↦
      (innerSL ℝ h).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ E) k)
  have hlog : HasFDerivAt (fun W' : Fin K → E ↦ affineClassifierLogit W' b h) L_W W := by
    have hadd : (fun W' : Fin K → E ↦ affineClassifierLogit W' b h) =
        fun W' ↦ L_W W' + b := by
      ext W' k
      simp [L_W, affineClassifierLogit_def, real_inner_comm]
    rw [hadd]
    exact L_W.hasFDerivAt.add_const b
  have hcomp := (hasFDerivAt_crossEntropyLoss (Pi.single r (1 : ℝ)) z).comp W hlog
  refine hcomp.congr_fderiv ?_
  ext δW
  simp [L_W, z]

/-- Evaluating the Fréchet derivative of cross-entropy loss with respect to `W` recovers
`∑ k, ⟪exactWeightGrad (softmax z) r h k, δW k⟫`. -/
theorem fderiv_crossEntropyLoss_weights_apply {K : ℕ} [NeZero K] (W δW : Fin K → E)
    (b : Fin K → ℝ) (h : E) (r : Fin K) :
    fderiv ℝ (fun W' : Fin K → E ↦
        crossEntropyLoss (Pi.single r (1 : ℝ)) (affineClassifierLogit W' b h)) W δW =
      ∑ k : Fin K,
        ⟪exactWeightGrad (Finset.univ.softmax (affineClassifierLogit W b h)) r h k, δW k⟫ := by
  rw [(hasFDerivAt_crossEntropyLoss_weights W b h r).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, exactWeightGrad_def,
    inner_smul_left, RCLike.conj_to_real]

/-- Fréchet derivative of cross-entropy loss with respect to the bias vector `b`:
the directional derivative along `δb : Fin K → ℝ` equals
`∑ k, exactBiasGrad (softmax z) r k * δb k`, confirming `∇_{b_k} L = ŷ_k - y_k`. -/
theorem hasFDerivAt_crossEntropyLoss_bias {K : ℕ} [NeZero K] (W : Fin K → E)
    (b : Fin K → ℝ) (h : E) (r : Fin K) :
    let z := affineClassifierLogit W b h
    HasFDerivAt (fun b' : Fin K → ℝ ↦
        crossEntropyLoss (Pi.single r (1 : ℝ)) (affineClassifierLogit W b' h))
      (∑ k : Fin K,
        exactBiasGrad (Finset.univ.softmax z) r k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) b := by
  intro z
  have hlog : HasFDerivAt (fun b' : Fin K → ℝ ↦ affineClassifierLogit W b' h)
      (ContinuousLinearMap.id ℝ (Fin K → ℝ)) b := by
    have hadd : (fun b' : Fin K → ℝ ↦ affineClassifierLogit W b' h) =
        fun b' ↦ (fun k ↦ ⟪W k, h⟫) + b' := by
      ext b' k; rfl
    rw [hadd]
    exact (hasFDerivAt_id b).const_add (fun k ↦ ⟪W k, h⟫)
  have hcomp := (hasFDerivAt_crossEntropyLoss (Pi.single r (1 : ℝ)) z).comp b hlog
  refine hcomp.congr_fderiv ?_
  ext δb
  simp [z, exactBiasGrad_def]

/-- Fréchet derivative of cross-entropy loss with respect to the feature vector `h`:
the directional derivative along `δh : E` equals
`⟪exactFeatureGrad W (softmax z) r, δh⟫`, confirming `∇_h L = ∑_k (ŷ_k - y_k) • W_k`. -/
theorem hasFDerivAt_crossEntropyLoss_feature {K : ℕ} [NeZero K] (W : Fin K → E)
    (b : Fin K → ℝ) (h : E) (r : Fin K) :
    let z := affineClassifierLogit W b h
    HasFDerivAt (fun h' : E ↦
        crossEntropyLoss (Pi.single r (1 : ℝ)) (affineClassifierLogit W b h'))
      (innerSL ℝ (exactFeatureGrad W (Finset.univ.softmax z) r)) h := by
  intro z
  let L_h : E →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.pi fun k : Fin K ↦ innerSL ℝ (W k)
  have hlog : HasFDerivAt (fun h' : E ↦ affineClassifierLogit W b h') L_h h := by
    have hadd : (fun h' : E ↦ affineClassifierLogit W b h') = fun h' ↦ L_h h' + b := by
      ext h' k; rfl
    rw [hadd]
    exact L_h.hasFDerivAt.add_const b
  have hcomp := (hasFDerivAt_crossEntropyLoss (Pi.single r (1 : ℝ)) z).comp h hlog
  refine hcomp.congr_fderiv ?_
  ext δh
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, innerSL_apply_apply,
    smul_eq_mul, exactFeatureGrad_def, sum_inner, inner_smul_left, RCLike.conj_to_real, L_h, z]

/-- Scale discrepancy between weight and bias gradients (Appendix A.1.3 Eqs. (9)–(10)):
`‖∇_{W_k} L‖ = |∇_{b_k} L| * ‖h‖`. -/
theorem norm_exactWeightGrad_eq_abs_exactBiasGrad_mul_norm {K : ℕ} (yHat : Fin K → ℝ)
    (r : Fin K) (h : E) (k : Fin K) :
    ‖exactWeightGrad yHat r h k‖ = |exactBiasGrad yHat r k| * ‖h‖ := by
  rw [exactWeightGrad_def, exactBiasGrad_def, norm_smul, Real.norm_eq_abs]

/-- **Ideal zero-sum constraint on classifier weight gradients** (Eq. (4)): when `∑ k, ŷ_k = 1`,
`∑ k, ∇_{W_k} L = 0`. -/
theorem sum_exactWeightGrad_eq_zero {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E)
    (hy : ∑ k : Fin K, yHat k = 1) :
    ∑ k : Fin K, exactWeightGrad yHat r h k = 0 := by
  have hsingle : ∑ k : Fin K, (Pi.single r (1 : ℝ) : Fin K → ℝ) k = 1 := by simp
  simp_rw [exactWeightGrad_def, ← Finset.sum_smul, Finset.sum_sub_distrib, hy, hsingle,
    sub_self, zero_smul]

/-- Classifier weight gradient `∇_{W_k}^{SC} L = scGradCoeff yHat r k • h` under Softmax
Collapse. -/
def scWeightGrad {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) (k : Fin K) : E :=
  scGradCoeff yHat r k • h

theorem scWeightGrad_def {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) (k : Fin K) :
    scWeightGrad yHat r h k = scGradCoeff yHat r k • h := by rfl

@[simp, grind =]
theorem scWeightGrad_self {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) :
    scWeightGrad yHat r h r = 0 := by
  simp [scWeightGrad_def]

theorem scWeightGrad_of_ne {K : ℕ} (yHat : Fin K → ℝ) {r k : Fin K} (h : E) (hkr : k ≠ r) :
    scWeightGrad yHat r h k = yHat k • h := by
  rw [scWeightGrad_def, scGradCoeff_of_ne yHat hkr]

/-- **Breakdown of the zero-sum constraint under Softmax Collapse** (Appendix C.1.3 Eqs. (15)–(17)):
`∑ k, ∇_{W_k}^{SC} L = (∑_{k ≠ r} ŷ_k) • h = ε • h`. -/
theorem sum_scWeightGrad_eq_residualMass_smul {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) :
    ∑ k : Fin K, scWeightGrad yHat r h k = residualMass yHat r • h := by
  simp_rw [scWeightGrad_def, ← Finset.sum_smul, sum_scGradCoeff_eq_residualMass]

end ClassifierCalculus

/-! ### 2. Neural Collapse Geometry, Orthogonality, Weight Drift, and Feature Drift Force -/

section NeuralCollapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global mean vector `v_G = K⁻¹ • ∑ k, v k` of a `K`-class family `v : Fin K → E`. -/
noncomputable def globalMean {K : ℕ} (v : Fin K → E) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, v k

theorem globalMean_def {K : ℕ} (v : Fin K → E) :
    globalMean v = (K : ℝ)⁻¹ • ∑ k : Fin K, v k := by rfl

/-- Centered vector `v_k^* = v_k - v_G` for class `k : Fin K`. -/
noncomputable def centeredVec {K : ℕ} (v : Fin K → E) (k : Fin K) : E :=
  v k - globalMean v

theorem centeredVec_def {K : ℕ} (v : Fin K → E) (k : Fin K) :
    centeredVec v k = v k - globalMean v := by rfl

/-- Decomposition `v k = globalMean v + centeredVec v k`. -/
theorem eq_globalMean_add_centeredVec {K : ℕ} (v : Fin K → E) (k : Fin K) :
    v k = globalMean v + centeredVec v k := by
  rw [centeredVec_def, add_sub_cancel]

/-- The sum of centered vectors `∑ k, (v k - globalMean v)` vanishes for any nonempty class set. -/
theorem sum_centeredVec_eq_zero {K : ℕ} [NeZero K] (v : Fin K → E) :
    ∑ k : Fin K, centeredVec v k = 0 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp_rw [centeredVec_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, globalMean_def, smul_inv_smul₀ hK, sub_self]

/-- The global mean of centered vectors is zero. -/
theorem globalMean_centeredVec_eq_zero {K : ℕ} [NeZero K] (v : Fin K → E) :
    globalMean (centeredVec v) = 0 := by
  rw [globalMean_def, sum_centeredVec_eq_zero, smul_zero]

/-- **Simplex Equiangular Tight Frame (Simplex ETF)** of radius `R ≥ 0` for a `K`-class family
`u : Fin K → E`: zero-sum, equal norms `‖u k‖ = R`, and uniform negative off-diagonal inner
products `⟪u p, u q⟫ = -(1 / (K - 1)) * R ^ 2` for `p ≠ q`. -/
structure IsSimplexETF {K : ℕ} (u : Fin K → E) (R : ℝ) : Prop where
  radius_nonneg : 0 ≤ R
  sum_eq_zero : ∑ k : Fin K, u k = 0
  norm_eq : ∀ k : Fin K, ‖u k‖ = R
  inner_ne : ∀ ⦃p q : Fin K⦄, p ≠ q → ⟪u p, u q⟫ = -(1 / ((K : ℝ) - 1)) * R ^ 2

theorem IsSimplexETF.inner_self {K : ℕ} {u : Fin K → E} {R : ℝ}
    (h : IsSimplexETF u R) (k : Fin K) : ⟪u k, u k⟫ = R ^ 2 := by
  rw [real_inner_self_eq_norm_sq, h.norm_eq k]

private lemma inner_sum_of_pairwise_orthogonal {K : ℕ} {μ : Fin K → E} {R : ℝ}
    (hnorm : ∀ k : Fin K, ‖μ k‖ = R)
    (horth : Pairwise (fun p q ↦ ⟪μ p, μ q⟫ = 0)) (k : Fin K) :
    ⟪∑ j : Fin K, μ j, μ k⟫ = R ^ 2 := by
  rw [sum_inner, Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, hnorm k]
  · intro j _ hjk
    exact horth hjk
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Squared norm of the global feature mean for pairwise orthogonal class means of equal norm `R`
(Appendix C.3.1 Eq. (35)): `‖globalMean μ‖ ^ 2 = R ^ 2 / K`. -/
theorem norm_sq_globalMean_of_pairwise_orthogonal {K : ℕ} [NeZero K] {μ : Fin K → E} {R : ℝ}
    (hnorm : ∀ k : Fin K, ‖μ k‖ = R)
    (horth : Pairwise (fun p q ↦ ⟪μ p, μ q⟫ = 0)) :
    ‖globalMean μ‖ ^ 2 = R ^ 2 / (K : ℝ) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [← real_inner_self_eq_norm_sq, globalMean_def, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_sum]
  simp_rw [inner_sum_of_pairwise_orthogonal hnorm horth, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK]

/-- Projection of a class mean onto the global mean (Appendix C.3.1 Eq. (36)):
`⟪globalMean μ, μ k⟫ = R ^ 2 / K`. -/
theorem inner_globalMean_of_pairwise_orthogonal {K : ℕ} {μ : Fin K → E} {R : ℝ}
    (hnorm : ∀ k : Fin K, ‖μ k‖ = R)
    (horth : Pairwise (fun p q ↦ ⟪μ p, μ q⟫ = 0)) (k : Fin K) :
    ⟪globalMean μ, μ k⟫ = R ^ 2 / (K : ℝ) := by
  rw [globalMean_def, inner_smul_left, RCLike.conj_to_real,
    inner_sum_of_pairwise_orthogonal hnorm horth, inv_mul_eq_div]

/-- Orthogonality of the global mean to each centered class mean (Appendix C.3.1 Eq. (37)):
`⟪globalMean μ, centeredVec μ k⟫ = 0`. -/
theorem inner_globalMean_centeredVec_eq_zero {K : ℕ} [NeZero K] {μ : Fin K → E} {R : ℝ}
    (hnorm : ∀ k : Fin K, ‖μ k‖ = R)
    (horth : Pairwise (fun p q ↦ ⟪μ p, μ q⟫ = 0)) (k : Fin K) :
    ⟪globalMean μ, centeredVec μ k⟫ = 0 := by
  rw [centeredVec_def, inner_sub_right, inner_globalMean_of_pairwise_orthogonal hnorm horth k,
    real_inner_self_eq_norm_sq, norm_sq_globalMean_of_pairwise_orthogonal hnorm horth, sub_self]

/-- **Orthogonality of Global Mean (`lemma:orthogonality`)**: for pairwise orthogonal uncentered
class means `μ : Fin K → E` of equal norm `R`, the global mean `μ_G = globalMean μ` is orthogonal
to every vector in the centered class-mean subspace `S_NC = span ℝ (range (centeredVec μ))`. -/
theorem lemma_orthogonality {K : ℕ} [NeZero K] {μ : Fin K → E} {R : ℝ}
    (hnorm : ∀ k : Fin K, ‖μ k‖ = R)
    (horth : Pairwise (fun p q ↦ ⟪μ p, μ q⟫ = 0))
    {v : E} (hv : v ∈ Submodule.span ℝ (Set.range (centeredVec μ))) :
    ⟪globalMean μ, v⟫ = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩
    exact inner_globalMean_centeredVec_eq_zero hnorm horth k
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_right, hx, mul_zero]

/-- Pairwise orthogonal uncentered class means `μ : Fin K → E` of equal norm `R ≥ 0` (`2 ≤ K`)
have centered class means forming a Simplex ETF of radius `sqrt ((K - 1) / K) * R`. -/
theorem isSimplexETF_centeredVec_of_pairwise_orthogonal {K : ℕ} (hK : 2 ≤ K)
    {μ : Fin K → E} {R : ℝ} (hR : 0 ≤ R)
    (hnorm : ∀ k : Fin K, ‖μ k‖ = R)
    (horth : Pairwise (fun p q ↦ ⟪μ p, μ q⟫ = 0)) :
    IsSimplexETF (centeredVec μ) (Real.sqrt (((K : ℝ) - 1) / (K : ℝ)) * R) := by
  have : NeZero K := ⟨by omega⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK1pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  have hfrac_nonneg : 0 ≤ ((K : ℝ) - 1) / (K : ℝ) := div_nonneg hK1pos.le hKpos.le
  have hrad_sq : (Real.sqrt (((K : ℝ) - 1) / (K : ℝ)) * R) ^ 2 =
      (((K : ℝ) - 1) / (K : ℝ)) * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hfrac_nonneg]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hR, sum_centeredVec_eq_zero μ, ?_, ?_⟩
  · intro k
    have hsq : ‖centeredVec μ k‖ ^ 2 =
        (Real.sqrt (((K : ℝ) - 1) / (K : ℝ)) * R) ^ 2 := by
      rw [hrad_sq, ← real_inner_self_eq_norm_sq, centeredVec_def, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, hnorm k,
        real_inner_comm (globalMean μ) (μ k),
        inner_globalMean_of_pairwise_orthogonal hnorm horth k,
        real_inner_self_eq_norm_sq, norm_sq_globalMean_of_pairwise_orthogonal hnorm horth]
      field_simp [hKpos.ne']
      ring
    have hrad_nn : 0 ≤ Real.sqrt (((K : ℝ) - 1) / (K : ℝ)) * R :=
      mul_nonneg (Real.sqrt_nonneg _) hR
    nlinarith [norm_nonneg (centeredVec μ k)]
  · intro p q hpq
    rw [hrad_sq, centeredVec_def, centeredVec_def, inner_sub_left, inner_sub_right,
      inner_sub_right, horth hpq, real_inner_comm (globalMean μ) (μ p),
      inner_globalMean_of_pairwise_orthogonal hnorm horth p,
      inner_globalMean_of_pairwise_orthogonal hnorm horth q,
      real_inner_self_eq_norm_sq, norm_sq_globalMean_of_pairwise_orthogonal hnorm horth]
    field_simp [hKpos.ne', hK1pos.ne']
    ring

/-- **Drifted Neural Collapse state (`NC1` + `NC2` + `NC3'`)**:
centered class means `μ_k^*` and centered classifier weights `W_k^*` form aligned Simplex ETFs
orthogonal to the global means `μ_G` and `W_G`. -/
structure IsDriftedNCState {K : ℕ} (W μ : Fin K → E) (wStar rStar : ℝ) : Prop where
  etf_mu : IsSimplexETF (centeredVec μ) rStar
  etf_W : IsSimplexETF (centeredVec W) wStar
  align : ∀ k : Fin K, ⟪centeredVec W k, centeredVec μ k⟫ = wStar * rStar
  align_ne : ∀ ⦃p q : Fin K⦄, p ≠ q →
    ⟪centeredVec W p, centeredVec μ q⟫ = -(1 / ((K : ℝ) - 1)) * (wStar * rStar)
  orth_W_mu : ∀ k : Fin K, ⟪centeredVec W k, globalMean μ⟫ = 0
  orth_WG_mu : ∀ k : Fin K, ⟪globalMean W, centeredVec μ k⟫ = 0

/-- Constructing `IsDriftedNCState` from exact self-duality `centeredVec W k = c • centeredVec μ k`
with `c ≥ 0`. -/
theorem isDriftedNCState_of_selfDuality {K : ℕ} {W μ : Fin K → E} {c rStar : ℝ}
    (hc : 0 ≤ c) (hetf : IsSimplexETF (centeredVec μ) rStar)
    (hduality : ∀ k : Fin K, centeredVec W k = c • centeredVec μ k)
    (horth_mu : ∀ k : Fin K, ⟪centeredVec μ k, globalMean μ⟫ = 0)
    (horth_WG : ∀ k : Fin K, ⟪globalMean W, centeredVec μ k⟫ = 0) :
    IsDriftedNCState W μ (c * rStar) rStar where
  etf_mu := hetf
  etf_W := {
    radius_nonneg := mul_nonneg hc hetf.radius_nonneg
    sum_eq_zero := by
      simp_rw [hduality, ← Finset.smul_sum, hetf.sum_eq_zero, smul_zero]
    norm_eq := fun k ↦ by
      rw [hduality k, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hetf.norm_eq k]
    inner_ne := fun p q hpq ↦ by
      rw [hduality p, hduality q, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hetf.inner_ne hpq]
      ring
  }
  align := fun k ↦ by
    rw [hduality k, inner_smul_left, RCLike.conj_to_real, hetf.inner_self k]
    ring
  align_ne := fun p q hpq ↦ by
    rw [hduality p, inner_smul_left, RCLike.conj_to_real, hetf.inner_ne hpq]
    ring
  orth_W_mu := fun k ↦ by
    rw [hduality k, inner_smul_left, RCLike.conj_to_real, horth_mu k, mul_zero]
  orth_WG_mu := horth_WG

/-- Under `IsDriftedNCState W μ wStar rStar`, the logit of class `k` on class-`r` mean feature
`μ r` decomposes into `⟪W_G, μ_G⟫ + ⟪W_k^*, μ_r^*⟫`. -/
theorem nc_classifierLogit_eq {K : ℕ} {W μ : Fin K → E} {wStar rStar : ℝ}
    (hnc : IsDriftedNCState W μ wStar rStar) (r k : Fin K) :
    classifierLogit W (μ r) k =
      ⟪globalMean W, globalMean μ⟫ + ⟪centeredVec W k, centeredVec μ r⟫ := by
  rw [classifierLogit_def, eq_globalMean_add_centeredVec W k, eq_globalMean_add_centeredVec μ r,
    inner_add_left, inner_add_right, inner_add_right, hnc.orth_WG_mu r, hnc.orth_W_mu k,
    add_zero, zero_add]

/-- **Logit margin in Drifted Neural Collapse**: for any `k ≠ r`,
`z_k - z_r = -(K / (K - 1)) * (wStar * rStar)`. -/
theorem nc_logit_sub_eq {K : ℕ} (hK : 2 ≤ K) {W μ : Fin K → E} {wStar rStar : ℝ}
    (hnc : IsDriftedNCState W μ wStar rStar) {r k : Fin K} (hkr : k ≠ r) :
    classifierLogit W (μ r) k - classifierLogit W (μ r) r =
      -((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar) := by
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  rw [nc_classifierLogit_eq hnc r k, nc_classifierLogit_eq hnc r r, hnc.align_ne hkr,
    hnc.align r]
  field_simp [hK1]
  ring

/-- **Incorrect-class Softmax Collapse probability in Neural Collapse** (Appendix C.1.4
Eqs. (18)–(19)): `scProb (classifierLogit W (μ r)) r k = exp(-(K / (K - 1)) * (wStar * rStar))`
for `k ≠ r`. -/
theorem nc_scProb_of_ne_eq {K : ℕ} (hK : 2 ≤ K) {W μ : Fin K → E} {wStar rStar : ℝ}
    (hnc : IsDriftedNCState W μ wStar rStar) {r k : Fin K} (hkr : k ≠ r) :
    scProb (classifierLogit W (μ r)) r k =
      Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar)) := by
  rw [scProb_def, nc_logit_sub_eq hK hnc hkr]

/-- **Closed-form residual probability mass `ε` in Neural Collapse** (Appendix C.1.4 Eq. (20)):
`ε = (K - 1) * exp(-(K / (K - 1)) * (wStar * rStar))`, independent of class `r`. -/
theorem nc_residualMass_eq {K : ℕ} (hK : 2 ≤ K) {W μ : Fin K → E} {wStar rStar : ℝ}
    (hnc : IsDriftedNCState W μ wStar rStar) (r : Fin K) :
    residualMass (scProb (classifierLogit W (μ r)) r) r =
      ((K : ℝ) - 1) * Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar)) := by
  rw [residualMass_def]
  have hcongr : ∑ k ∈ Finset.univ.erase r, scProb (classifierLogit W (μ r)) r k =
      ∑ _k ∈ Finset.univ.erase r,
        Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar)) :=
    Finset.sum_congr rfl fun k hk ↦
      nc_scProb_of_ne_eq hK hnc (Finset.ne_of_mem_erase hk)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]

/-! #### Theorem 3.4: Global Classifier Weight Drift under Softmax Collapse -/

/-- Single-sample gradient of the global classifier weight mean `W_G = K⁻¹ • ∑ k, W_k` under
Softmax Collapse: `K⁻¹ • ∑ k, ∇_{W_k}^{SC} L = (ε / K) • h`. -/
theorem singleSample_globalWeightGrad_eq {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) (h : E) :
    (K : ℝ)⁻¹ • ∑ k : Fin K, scWeightGrad yHat r h k =
      (residualMass yHat r / (K : ℝ)) • h := by
  rw [sum_scWeightGrad_eq_residualMass_smul, smul_smul, inv_mul_eq_div]

/-- For a class-balanced batch of size `B = K * m` (`m` samples per class `r : Fin K`) under NC1
(`h_{r,i} = μ_r`), the sum of all batch feature vectors equals `B • globalMean μ`. -/
theorem classBalancedFeatureSum_eq {K : ℕ} [NeZero K] (μ : Fin K → E) (m : ℕ) :
    (∑ r : Fin K, ∑ _i : Fin m, μ r) = ((K * m : ℕ) : ℝ) • globalMean μ := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Finset.smul_sum, globalMean_def, smul_smul, Nat.cast_mul]
  congr 1
  field_simp [hK]

/-- **Global Classifier Weight Drift (`thm:weight_drift`)** for a general class-balanced batch of
size `B = K * m` (`m ≠ 0` samples per class): under NC1 (`h_{r,i} = μ_r`) and Softmax Collapse
with uniform residual mass `ε`, the mean-reduced gradient descent update to `W_G` is
`Δ W_G = -(η * ε / K) • globalMean μ`. -/
theorem thm_weight_drift {K m : ℕ} [NeZero m] (μ : Fin K → E) (yHat : Fin K → Fin K → ℝ)
    (η ε : ℝ) (hε : ∀ r : Fin K, residualMass (yHat r) r = ε) :
    -(η * ((K * m : ℕ) : ℝ)⁻¹) •
        ∑ r : Fin K, ∑ _i : Fin m, ((K : ℝ)⁻¹ • ∑ k : Fin K, scWeightGrad (yHat r) r (μ r) k) =
      -(η * ε / (K : ℝ)) • globalMean μ := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp_rw [singleSample_globalWeightGrad_eq, hε, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, globalMean_def, smul_smul,
    Nat.cast_mul]
  congr 1
  by_cases hK : (K : ℝ) = 0
  · simp [hK]
  · field_simp [hK, hm]

/-- Direct end-to-end corollary of Theorem 3.4 under `IsDriftedNCState W μ wStar rStar`: for
`2 ≤ K` and `m ≥ 1` samples per class, the class-balanced batch Softmax Collapse update to `W_G`
equals `-(η * ε / K) • globalMean μ` with the closed-form ETF residual mass
`ε = (K - 1) * exp(-(K / (K - 1)) * (wStar * rStar))`. -/
theorem thm_weight_drift_of_isDriftedNCState {K m : ℕ} (hK : 2 ≤ K) [NeZero m]
    {W μ : Fin K → E} {wStar rStar : ℝ} (hnc : IsDriftedNCState W μ wStar rStar) (η : ℝ) :
    let ε := ((K : ℝ) - 1) * Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar));
    -(η * ((K * m : ℕ) : ℝ)⁻¹) •
        ∑ r : Fin K, ∑ _i : Fin m,
          ((K : ℝ)⁻¹ • ∑ k : Fin K, scWeightGrad (scProb (classifierLogit W (μ r)) r) r (μ r) k) =
      -(η * ε / (K : ℝ)) • globalMean μ :=
  thm_weight_drift μ (fun r ↦ scProb (classifierLogit W (μ r)) r) η _ (nc_residualMass_eq hK hnc)

/-! #### Proposition 3.6: Feature Gradient Projection onto the Drift Direction -/

/-- Orthogonal projection `Proj_w(v) = (⟪v, w⟫ / ‖w‖ ^ 2) • w` of `v : E` onto the line spanned by
`w : E`. -/
noncomputable def orthProj (w v : E) : E :=
  (⟪v, w⟫ / ‖w‖ ^ 2) • w

theorem orthProj_def (w v : E) :
    orthProj w v = (⟪v, w⟫ / ‖w‖ ^ 2) • w := by rfl

/-- Bridge to Mathlib's canonical orthogonal projection `Submodule.starProjection`:
`orthProj w v` coincides with `(Submodule.span ℝ {w}).starProjection v`. -/
theorem orthProj_eq_starProjection (w v : E) :
    orthProj w v = (Submodule.span ℝ ({w} : Set E)).starProjection v := by
  by_cases hw : w = 0
  · subst hw
    simp [orthProj_def]
  · have hmem : orthProj w v ∈ Submodule.span ℝ ({w} : Set E) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
    have horth : v - orthProj w v ∈ (Submodule.span ℝ ({w} : Set E))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      have hnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      rw [inner_sub_right, orthProj_def, inner_smul_left, inner_smul_right, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm w v]
      field_simp [hnorm]
      ring
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp horth u hu).symm

/-- In exact arithmetic (`∑ k, ŷ_k = 1`), the global mean `W_G` cancels out of
`exactFeatureGrad`. -/
theorem exactFeatureGrad_eq_sum_centeredVec {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ)
    (r : Fin K) (hy : ∑ k : Fin K, yHat k = 1) :
    exactFeatureGrad W yHat r =
      ∑ k : Fin K, (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • centeredVec W k := by
  have hsingle : ∑ k : Fin K, (Pi.single r (1 : ℝ) : Fin K → ℝ) k = 1 := by simp
  rw [exactFeatureGrad_def]
  have hdecomp : ∀ k : Fin K,
      (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • W k =
        (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • globalMean W +
          (yHat k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k) • centeredVec W k := by
    intro k
    rw [← smul_add, ← eq_globalMean_add_centeredVec]
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_sub_distrib, hy,
    hsingle, sub_self, zero_smul, zero_add]

/-- In exact arithmetic (`∑ k, ŷ_k = 1`), when `W_G ⊥ span{W_k^*}`, the projection of the exact
feature gradient onto `W_G` vanishes identically. -/
theorem orthProj_exactFeatureGrad_eq_zero {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ)
    (r : Fin K) (hy : ∑ k : Fin K, yHat k = 1)
    (horth : ∀ k : Fin K, ⟪centeredVec W k, globalMean W⟫ = 0) :
    orthProj (globalMean W) (exactFeatureGrad W yHat r) = 0 := by
  rw [orthProj_def, exactFeatureGrad_eq_sum_centeredVec W yHat r hy, sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero, Finset.sum_const_zero,
    zero_div, zero_smul]

/-- Feature gradient `∇_h^{SC} L = ∑ k, scGradCoeff yHat r k • W_k` under Softmax Collapse. -/
def scFeatureGrad {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ) (r : Fin K) : E :=
  ∑ k : Fin K, scGradCoeff yHat r k • W k

theorem scFeatureGrad_def {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ) (r : Fin K) :
    scFeatureGrad W yHat r = ∑ k : Fin K, scGradCoeff yHat r k • W k := by rfl

/-- **Decomposition of the Softmax Collapse feature gradient** (Appendix C.2 Eq. (29)):
`∇_h^{SC} L = ε • W_G + ∑_{k ≠ r} ŷ_k • W_k^*`. -/
theorem scFeatureGrad_eq_residualMass_smul_add {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ)
    (r : Fin K) :
    scFeatureGrad W yHat r =
      residualMass yHat r • globalMean W +
        ∑ k ∈ Finset.univ.erase r, yHat k • centeredVec W k := by
  rw [scFeatureGrad_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), scGradCoeff_self,
    zero_smul, zero_add]
  have hcongr : ∑ k ∈ Finset.univ.erase r, scGradCoeff yHat r k • W k =
      ∑ k ∈ Finset.univ.erase r, (yHat k • globalMean W + yHat k • centeredVec W k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [scGradCoeff_of_ne yHat (Finset.ne_of_mem_erase hk), ← smul_add,
      ← eq_globalMean_add_centeredVec]
  rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_smul, ← residualMass_def]

/-- Inner product of the Softmax Collapse feature gradient with `W_G` (Appendix C.2 Eq. (33)):
when `W_G ⊥ span{W_k^*}`, `⟪∇_h^{SC} L, W_G⟫ = ε * ‖W_G‖ ^ 2`. -/
theorem inner_scFeatureGrad_globalMean {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ) (r : Fin K)
    (horth : ∀ k : Fin K, ⟪centeredVec W k, globalMean W⟫ = 0) :
    ⟪scFeatureGrad W yHat r, globalMean W⟫ =
      residualMass yHat r * ‖globalMean W‖ ^ 2 := by
  rw [scFeatureGrad_eq_residualMass_smul_add, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Feature Gradient Drift Force (`thm:nfc_force`)**: when `W_G ≠ 0` is orthogonal to the
centered classification subspace (`∀ k, ⟪W_k^*, W_G⟫ = 0`), the orthogonal projection of
`∇_h^{SC} L` onto `W_G` is `Proj_{W_G}(∇_h^{SC} L) = ε • W_G`. -/
theorem thm_nfc_force {K : ℕ} (W : Fin K → E) (yHat : Fin K → ℝ) (r : Fin K)
    (hWG : globalMean W ≠ 0)
    (horth : ∀ k : Fin K, ⟪centeredVec W k, globalMean W⟫ = 0) :
    orthProj (globalMean W) (scFeatureGrad W yHat r) =
      residualMass yHat r • globalMean W := by
  have hnorm : ‖globalMean W‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hWG)
  rw [orthProj_def, inner_scFeatureGrad_globalMean W yHat r horth,
    mul_div_cancel_right₀ _ hnorm]

/-- Non-vanishing of the parallel feature-gradient drift force in Proposition 3.6: when `2 ≤ K`,
`W_G ≠ 0`, `W_G ⊥ span{W_k^*}`, and `yHat = scProb z r`, the projection
`Proj_{W_G}(∇_h^{SC} L)` is strictly nonzero. -/
theorem thm_nfc_force_ne_zero {K : ℕ} (hK : 2 ≤ K) (W : Fin K → E) (z : Fin K → ℝ) (r : Fin K)
    (hWG : globalMean W ≠ 0)
    (horth : ∀ k : Fin K, ⟪centeredVec W k, globalMean W⟫ = 0) :
    orthProj (globalMean W) (scFeatureGrad W (scProb z r) r) ≠ 0 := by
  rw [thm_nfc_force W (scProb z r) r hWG horth]
  have hε : 0 < residualMass (scProb z r) r :=
    residualMass_pos_of_pos hK (scProb z r) r fun k _ ↦ scProb_pos z r k
  exact smul_ne_zero hε.ne' hWG

/-- Perpendicular ETF component of the Softmax Collapse feature gradient: when all `K - 1`
incorrect classes share uniform probability `ŷ_k = ε / (K - 1)`,
`∑_{k ≠ r} ŷ_k • W_k^* = -(ε / (K - 1)) • W_r^*`. -/
theorem scFeatureGrad_perp_eq_of_uniform_incorrect {K : ℕ} [NeZero K] (W : Fin K → E)
    (yHat : Fin K → ℝ) (r : Fin K) (ε : ℝ)
    (hunif : ∀ k ≠ r, yHat k = ε / ((K : ℝ) - 1)) :
    ∑ k ∈ Finset.univ.erase r, yHat k • centeredVec W k =
      -(ε / ((K : ℝ) - 1)) • centeredVec W r := by
  have hcongr : ∑ k ∈ Finset.univ.erase r, yHat k • centeredVec W k =
      ∑ k ∈ Finset.univ.erase r, (ε / ((K : ℝ) - 1)) • centeredVec W k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hunif k (Finset.ne_of_mem_erase hk)]
  rw [hcongr, ← Finset.smul_sum]
  have hsum : ∑ k ∈ Finset.univ.erase r, centeredVec W k = -centeredVec W r := by
    have htot := sum_centeredVec_eq_zero W
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at htot
    exact eq_neg_of_add_eq_zero_right htot
  rw [hsum, smul_neg, neg_smul]

/-- **Exact ETF parallel-to-perpendicular feature-gradient norm ratio** (Appendix C.3.3 Eq. (53)):
under `IsDriftedNCState W μ wStar rStar` (`2 ≤ K`, `wStar > 0`), for class `r` the ratio of the
parallel drift gradient norm `‖ε • W_G‖` to the perpendicular ETF gradient norm
`‖∑_{k ≠ r} ŷ_k • W_k^*‖` equals `(K - 1) * (‖W_G‖ / wStar)`. -/
theorem norm_scFeatureGrad_par_div_perp {K : ℕ} (hK : 2 ≤ K) {W μ : Fin K → E} {wStar rStar : ℝ}
    (hnc : IsDriftedNCState W μ wStar rStar) (hwStar : 0 < wStar) (r : Fin K) :
    let yHat := scProb (classifierLogit W (μ r)) r
    ‖residualMass yHat r • globalMean W‖ /
        ‖∑ k ∈ Finset.univ.erase r, yHat k • centeredVec W k‖ =
      ((K : ℝ) - 1) * (‖globalMean W‖ / wStar) := by
  intro yHat
  have : NeZero K := ⟨by omega⟩
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  have hε_eq : residualMass yHat r =
      ((K : ℝ) - 1) * Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar)) :=
    nc_residualMass_eq hK hnc r
  have hε_pos : 0 < residualMass yHat r := by
    rw [hε_eq]; positivity
  have hunif : ∀ k ≠ r, yHat k = residualMass yHat r / ((K : ℝ) - 1) := by
    intro k hkr
    rw [hε_eq, mul_div_cancel_left₀ _ hK1_pos.ne']
    exact nc_scProb_of_ne_eq hK hnc hkr
  rw [scFeatureGrad_perp_eq_of_uniform_incorrect W yHat r (residualMass yHat r) hunif,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos hε_pos, abs_of_pos (div_pos hε_pos hK1_pos), hnc.etf_W.norm_eq r]
  field_simp [hε_pos.ne', hK1_pos.ne', hwStar.ne']

/-- **Exact class-balanced cancellation of perpendicular feature gradients** (Appendix C.3.2
Eq. (39)): under `IsDriftedNCState W μ wStar rStar` (`2 ≤ K`), averaging the Softmax Collapse
feature gradient `scFeatureGrad W (scProb (classifierLogit W (μ r)) r) r` across all `K` classes
eliminates the centered ETF terms `W_r^*` identically, yielding `ε • W_G`. -/
theorem batchMean_scFeatureGrad_eq {K : ℕ} (hK : 2 ≤ K) {W μ : Fin K → E} {wStar rStar : ℝ}
    (hnc : IsDriftedNCState W μ wStar rStar) :
    let ε := ((K : ℝ) - 1) * Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar))
    (K : ℝ)⁻¹ • ∑ r : Fin K, scFeatureGrad W (scProb (classifierLogit W (μ r)) r) r =
      ε • globalMean W := by
  intro ε
  have : NeZero K := ⟨by omega⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  have hterm : ∀ r : Fin K,
      scFeatureGrad W (scProb (classifierLogit W (μ r)) r) r =
        ε • globalMean W + -(ε / ((K : ℝ) - 1)) • centeredVec W r := by
    intro r
    rw [scFeatureGrad_eq_residualMass_smul_add, nc_residualMass_eq hK hnc r]
    congr 1
    refine scFeatureGrad_perp_eq_of_uniform_incorrect W _ r ε fun k hkr ↦ ?_
    rw [nc_scProb_of_ne_eq hK hnc hkr]
    dsimp only [ε]
    rw [mul_div_cancel_left₀ _ hK1_pos.ne']
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, sum_centeredVec_eq_zero, smul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  field_simp [hKpos.ne']

/-- **Four-term output logit decomposition** (Appendix A.4 Eq. (12)):
`z_k = ⟪W_G, μ_G⟫ + ⟪W_G, h^*⟫ + ⟪W_k^*, μ_G⟫ + ⟪W_k^*, h^*⟫`. -/
theorem logit_decomposition_eq {K : ℕ} (W : Fin K → E) (μG hStar : E) (k : Fin K) :
    classifierLogit W (μG + hStar) k =
      ⟪globalMean W, μG⟫ + ⟪globalMean W, hStar⟫ +
        ⟪centeredVec W k, μG⟫ + ⟪centeredVec W k, hStar⟫ := by
  rw [classifierLogit_def, eq_globalMean_add_centeredVec W k, inner_add_left, inner_add_right,
    inner_add_right]
  ring

/-- Averaging the output logit `z_k = ⟪W_k, μ_G + h^*⟫` across all `K` classes leaves
`K⁻¹ * ∑ k, z_k = ⟪W_G, μ_G⟫ + ⟪W_G, h^*⟫`. -/
theorem mean_logit_decomposition_eq {K : ℕ} (W : Fin K → E) (μG hStar : E) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, classifierLogit W (μG + hStar) k =
      ⟪globalMean W, μG⟫ + ⟪globalMean W, hStar⟫ := by
  simp_rw [classifierLogit_def, ← sum_inner, ← inner_add_right, globalMean_def,
    inner_smul_left, RCLike.conj_to_real]

end NeuralCollapse

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witness in `EuclideanSpace ℝ (Fin 3)` -/

/-- Concrete `K = 3` uncentered class means in the first orthant of `EuclideanSpace ℝ (Fin 3)`:
`μ_k = R • e_k`. -/
noncomputable def orthantClassMeans3 (R : ℝ) (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  R • EuclideanSpace.single k (1 : ℝ)

/-- Concrete `K = 3` drifted classifier weights in `EuclideanSpace ℝ (Fin 3)` with anti-parallel
global drift `W_G = -α • μ_G` and self-dual centered weights `W_k^* = c • μ_k^*`. -/
noncomputable def driftedWeights3 (R c α : ℝ) (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  -(α • globalMean (orthantClassMeans3 R)) + c • centeredVec (orthantClassMeans3 R) k

theorem norm_orthantClassMeans3 {R : ℝ} (hR : 0 ≤ R) (k : Fin 3) :
    ‖orthantClassMeans3 R k‖ = R := by
  have hsq : ‖orthantClassMeans3 R k‖ ^ 2 = R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, orthantClassMeans3, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, EuclideanSpace.inner_single_right]
    simp [EuclideanSpace.single]
    ring
  nlinarith [norm_nonneg (orthantClassMeans3 R k)]

theorem pairwise_orthogonal_orthantClassMeans3 (R : ℝ) :
    Pairwise (fun p q : Fin 3 ↦ ⟪orthantClassMeans3 R p, orthantClassMeans3 R q⟫ = 0) := by
  intro p q hpq
  rw [orthantClassMeans3, orthantClassMeans3, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, EuclideanSpace.inner_single_right]
  simp [EuclideanSpace.single, hpq.symm]

theorem globalMean_orthantClassMeans3_ne_zero {R : ℝ} (hR : 0 < R) :
    globalMean (orthantClassMeans3 R) ≠ 0 := by
  have hsq := norm_sq_globalMean_of_pairwise_orthogonal
    (norm_orthantClassMeans3 hR.le) (pairwise_orthogonal_orthantClassMeans3 R)
  have hpos : 0 < ‖globalMean (orthantClassMeans3 R)‖ ^ 2 := by
    rw [hsq]; positivity
  intro h0
  rw [h0, norm_zero] at hpos
  norm_num at hpos

theorem globalMean_driftedWeights3 (R c α : ℝ) :
    globalMean (driftedWeights3 R c α) = -(α • globalMean (orthantClassMeans3 R)) := by
  rw [globalMean_def]
  simp_rw [driftedWeights3, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_centeredVec_eq_zero, smul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, smul_smul]
  congr 1
  congr 1
  ring

theorem centeredVec_driftedWeights3 (R c α : ℝ) (k : Fin 3) :
    centeredVec (driftedWeights3 R c α) k = c • centeredVec (orthantClassMeans3 R) k := by
  rw [centeredVec_def, globalMean_driftedWeights3, driftedWeights3, add_sub_cancel_left]

/-- **Joint Intended-Domain Non-Vacuity Theorem**: for `K = 3` classes in
`EuclideanSpace ℝ (Fin 3)` with `R = 4`, `c = 2`, `α = 1`, the concrete ReLU-orthant class means
`μ = orthantClassMeans3 4` and drifted weights `W = driftedWeights3 4 2 1` simultaneously satisfy:
1. Non-zero global means `μ_G ≠ 0`, `W_G ≠ 0` and `IsDriftedNCState W μ wStar rStar` with
   `wStar > 0`, `rStar > 0`, and `ε > 0`.
2. Genuine IEEE-754 `float32` round-to-nearest Softmax Collapse absorption:
   `rnLogSumExp float32Precision (classifierLogit W (μ r)) r = classifierLogit W (μ r) r`.
3. Non-zero global weight drift (Theorem 3.4), strictly nonzero feature drift force
   (Proposition 3.6), and exact batch cancellation of perpendicular feature gradients. -/
theorem neuralCollapse_nonvacuity_fin3 :
    let R : ℝ := 4
    let c : ℝ := 2
    let α : ℝ := 1
    let μ := orthantClassMeans3 R
    let W := driftedWeights3 R c α
    let rStar := Real.sqrt (((3 : ℝ) - 1) / (3 : ℝ)) * R
    let wStar := c * rStar
    let yHat : Fin 3 → Fin 3 → ℝ := fun r k ↦ scProb (classifierLogit W (μ r)) r k
    let ε := ((3 : ℝ) - 1) * Real.exp (-((3 : ℝ) / ((3 : ℝ) - 1)) * (wStar * rStar))
    globalMean μ ≠ 0 ∧
      globalMean W ≠ 0 ∧
      0 < ε ∧
      IsDriftedNCState W μ wStar rStar ∧
      (∀ r : Fin 3,
        rnLogSumExp float32Precision (classifierLogit W (μ r)) r = classifierLogit W (μ r) r) ∧
      (∀ r : Fin 3, residualMass (yHat r) r = ε) ∧
      (-(1 * ((3 * 1 : ℕ) : ℝ)⁻¹) • ∑ r : Fin 3, ∑ _i : Fin 1,
          ((3 : ℝ)⁻¹ • ∑ k : Fin 3, scWeightGrad (yHat r) r (μ r) k) =
        -(1 * ε / (3 : ℝ)) • globalMean μ) ∧
      (∀ r : Fin 3,
        orthProj (globalMean W) (scFeatureGrad W (yHat r) r) = ε • globalMean W ∧
        orthProj (globalMean W) (scFeatureGrad W (yHat r) r) ≠ 0) ∧
      ((3 : ℝ)⁻¹ • ∑ r : Fin 3, scFeatureGrad W (yHat r) r = ε • globalMean W) := by
  intro R c α μ W rStar wStar yHat ε
  have hR : (0 : ℝ) < R := by positivity
  have hc : (0 : ℝ) < c := by positivity
  have hα : (0 : ℝ) < α := by positivity
  have hnorm : ∀ k : Fin 3, ‖μ k‖ = R := norm_orthantClassMeans3 hR.le
  have horth : Pairwise (fun p q : Fin 3 ↦ ⟪μ p, μ q⟫ = 0) :=
    pairwise_orthogonal_orthantClassMeans3 R
  have hmuG_ne : globalMean μ ≠ 0 := globalMean_orthantClassMeans3_ne_zero hR
  have hWG_eq : globalMean W = -(α • globalMean μ) := globalMean_driftedWeights3 R c α
  have hWG_ne : globalMean W ≠ 0 := by
    rw [hWG_eq, neg_ne_zero, smul_ne_zero_iff]
    exact ⟨hα.ne', hmuG_ne⟩
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Real.exp_pos _)
  have hetf_mu : IsSimplexETF (centeredVec μ) rStar :=
    isSimplexETF_centeredVec_of_pairwise_orthogonal (by decide) hR.le hnorm horth
  have horth_mu : ∀ k : Fin 3, ⟪centeredVec μ k, globalMean μ⟫ = 0 := fun k ↦ by
    rw [real_inner_comm]
    exact inner_globalMean_centeredVec_eq_zero hnorm horth k
  have horth_WG_mu : ∀ k : Fin 3, ⟪globalMean W, centeredVec μ k⟫ = 0 := fun k ↦ by
    rw [hWG_eq, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
      inner_globalMean_centeredVec_eq_zero hnorm horth k, mul_zero, neg_zero]
  have hnc : IsDriftedNCState W μ wStar rStar :=
    isDriftedNCState_of_selfDuality hc.le hetf_mu (centeredVec_driftedWeights3 R c α)
      horth_mu horth_WG_mu
  have hres : ∀ r : Fin 3, residualMass (yHat r) r = ε :=
    nc_residualMass_eq (by decide) hnc
  have horth_W_WG : ∀ k : Fin 3, ⟪centeredVec W k, globalMean W⟫ = 0 := fun k ↦ by
    rw [centeredVec_driftedWeights3, inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      horth_WG_mu k, mul_zero]
  have hrn : ∀ r : Fin 3,
      rnLogSumExp float32Precision (classifierLogit W (μ r)) r = classifierLogit W (μ r) r := by
    intro r
    refine rnLogSumExp_eq_of_residualMass_le (by rw [float32Precision_def]; decide) _ r ?_
    change residualMass (yHat r) r ≤ FloatingPoint.unitRoundoff float32Precision
    rw [hres r, float32Precision_def, FloatingPoint.unitRoundoff_def]
    have hwr : wStar * rStar = 64 / 3 := by
      dsimp only [wStar, rStar, c, R]
      have hsq : Real.sqrt (((3 : ℝ) - 1) / (3 : ℝ)) ^ 2 = ((3 : ℝ) - 1) / (3 : ℝ) :=
        Real.sq_sqrt (by norm_num)
      nlinarith
    have hε_val : ε = 2 * Real.exp (-32) := by
      dsimp only [ε]
      rw [hwr]
      norm_num
    rw [hε_val]
    have hlog2 : Real.log 2 < 1 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp1
    have hexp_le : Real.exp (-32) ≤ (2 : ℝ) ^ (-25 : ℤ) := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [← Real.rpow_intCast (2 : ℝ) (-25 : ℤ), Real.rpow_def_of_pos h2pos]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-25 : ℤ) = (2 : ℝ) ^ (-(24 : ℕ) : ℤ) := by norm_num
    linarith
  refine ⟨hmuG_ne, hWG_ne, hε_pos, hnc, hrn, hres, ?_, ?_, ?_⟩
  · exact thm_weight_drift_of_isDriftedNCState (m := 1) (by decide) hnc 1
  · intro r
    refine ⟨?_, thm_nfc_force_ne_zero (by decide) W (classifierLogit W (μ r)) r hWG_ne horth_W_WG⟩
    rw [thm_nfc_force W (yHat r) r hWG_ne horth_W_WG, hres r]
  · exact batchMean_scFeatureGrad_eq (by decide) hnc

end Papers.arxiv_2605_06152
