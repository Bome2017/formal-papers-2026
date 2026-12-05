module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13767.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.Frobenius
import PaperLib.Probability.LogSobolev.Entropy
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Gaussian Prior and Shifted-Truncated Posterior for PAC-Bayes Analysis

Centered i.i.d. Gaussian prior over `LayerWeights L d`, spectral-norm concentration via Gaussian
matrix tail bounds, and shifted-truncated Gaussian posterior with explicit relative entropy bound
for `arXiv:2606.13767v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2606.13767».gaussianWeightsPrior`: centered i.i.d. Gaussian prior on
  `LayerWeights L d` with coordinate standard deviation `ω`.
* `Papers.«arxiv-2606.13767».gaussianWeightsPrior_spectralNorm_ball_ge`: concentration lower bound
  `1 / 2 ≤ P₀.real {U | ∀ i, Matrix.spectralNorm (U i) ≤ t}`.
* `Papers.«arxiv-2606.13767».shiftedTruncatedPosterior`: shifted Gaussian posterior centered at
  `ΔW` and truncated to `{W | ∀ i, Matrix.spectralNorm (W i - ΔW i) ≤ t}`.
* `Papers.«arxiv-2606.13767».klDiv_shiftedTruncatedPosterior_eq`: explicit KL divergence identity
  `klDiv Q̃ P₀ = ENNReal.ofReal ((∑ i, ‖ΔW i‖ ^ 2) / (2 * ω ^ 2) - Real.log (P₀.real B))`.

## Source correspondence

* `Sections/6-Appendix.tex` (`\label{theorem:PAC-Bayes}`), adapting Li & Zhang (2021, Thm. 4.1).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators Matrix ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2606_13767

/-! ### 1. Measurable Flattening of Layer Weights and Frobenius Identities -/

section WeightCoordinates

private abbrev ParamIdx {L : ℕ} (d : Fin (L + 1) → ℕ) : Type :=
  (i : Fin L) × (Fin (d i.succ) × Fin (d i.castSucc))

private noncomputable def weightsEquiv (L : ℕ) (d : Fin (L + 1) → ℕ) :
    LayerWeights L d ≃ᵐ (ParamIdx d → ℝ) where
  toFun W p := W p.1 p.2.1 p.2.2
  invFun v i r c := v ⟨i, (r, c)⟩
  left_inv W := by ext i r c; rfl
  right_inv v := by ext ⟨i, r, c⟩; rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    exact (measurable_pi_apply p.1).eval_matrix
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ Measurable.of_eval_matrix _ fun r c ↦ ?_
    exact measurable_pi_apply (⟨i, (r, c)⟩ : ParamIdx d)

private theorem weightsEquiv_sub (L : ℕ) (d : Fin (L + 1) → ℕ) (U V : LayerWeights L d) :
    weightsEquiv L d (U - V) = weightsEquiv L d U - weightsEquiv L d V := by
  ext ⟨i, r, c⟩
  rfl

private theorem sum_frobenius_inner_eq_sum_param {L : ℕ} {d : Fin (L + 1) → ℕ}
    (U V : LayerWeights L d) :
    ∑ i : Fin L, ⟪U i, V i⟫_ℝ = ∑ p : ParamIdx d, weightsEquiv L d U p * weightsEquiv L d V p := by
  simp_rw [Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private theorem sum_frobenius_norm_sq_eq_sum_param {L : ℕ} {d : Fin (L + 1) → ℕ}
    (U : LayerWeights L d) :
    ∑ i : Fin L, ‖U i‖ ^ 2 = ∑ p : ParamIdx d, (weightsEquiv L d U p) ^ 2 := by
  have hsq : ∀ i : Fin L, ‖U i‖ ^ 2 = ⟪U i, U i⟫_ℝ := fun i ↦
    (real_inner_self_eq_norm_sq (U i)).symm
  simp_rw [hsq, sum_frobenius_inner_eq_sum_param, sq]

private theorem continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_spectralNorm_matrix {m n : ℕ} :
    Continuous (Matrix.spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  refine continuous_iff_continuousAt.mpr fun A ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hnorm_cont : Continuous (fun B : Matrix (Fin m) (Fin n) ℝ ↦ ‖B - A‖) := by
    have h_eq : (fun B : Matrix (Fin m) (Fin n) ℝ ↦ ‖B - A‖) =
        fun B ↦ (∑ r : Fin m, ∑ c : Fin n, ‖B r c - A r c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      ext B
      rw [Matrix.frobenius_norm_def]
      simp only [Matrix.sub_apply]
    rw [h_eq]
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by norm_num))
    refine continuous_finset_sum_aux _ fun r _ ↦ continuous_finset_sum_aux _ fun c _ ↦ ?_
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by norm_num))
    have helem : Continuous (fun B : Matrix (Fin m) (Fin n) ℝ ↦ B r c) :=
      (continuous_apply c).comp
        (continuous_apply r : Continuous fun B : Matrix (Fin m) (Fin n) ℝ ↦ B r)
    exact (helem.sub continuous_const).norm
  have htend : Filter.Tendsto (fun B : Matrix (Fin m) (Fin n) ℝ ↦ ‖B - A‖) (𝓝 A) (𝓝 0) := by
    have h0 : ContinuousAt (fun B : Matrix (Fin m) (Fin n) ℝ ↦ ‖B - A‖) A :=
      hnorm_cont.continuousAt
    simpa using h0.tendsto
  filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with B hB
  rw [Real.dist_eq] at hB ⊢
  have h1 : Matrix.spectralNorm B ≤ Matrix.spectralNorm A + Matrix.spectralNorm (B - A) := by
    simpa only [add_sub_cancel] using Matrix.spectralNorm_add_le A (B - A)
  have h2 : Matrix.spectralNorm A ≤ Matrix.spectralNorm B + Matrix.spectralNorm (B - A) := by
    have hadd := Matrix.spectralNorm_add_le B (A - B)
    rw [Matrix.spectralNorm_sub_rev] at hadd
    simpa only [add_sub_cancel] using hadd
  have hle : |Matrix.spectralNorm B - Matrix.spectralNorm A| ≤ ‖B - A‖ :=
    (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans (Matrix.spectralNorm_le_frobenius_norm _)
  rw [sub_zero, abs_of_nonneg (norm_nonneg _)] at hB
  exact lt_of_le_of_lt hle hB

private theorem measurable_spectralNorm_matrix {m n : ℕ} :
    Measurable (Matrix.spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) :=
  continuous_spectralNorm_matrix.measurable

private theorem measurableSet_spectralNormBall (L : ℕ) (d : Fin (L + 1) → ℕ) (t : ℝ) :
    MeasurableSet {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t} := by
  have heq : {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t} =
      ⋂ i : Fin L, {U : LayerWeights L d | Matrix.spectralNorm (U i) ≤ t} := by
    ext U; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (measurable_spectralNorm_matrix.comp (measurable_pi_apply i)) measurable_const

end WeightCoordinates

/-! ### 2. Centered Gaussian Prior and Spectral-Norm Concentration -/

section PriorAndConcentration

private noncomputable def nnSq (ω : ℝ) : ℝ≥0 :=
  ⟨ω ^ 2, sq_nonneg ω⟩

private noncomputable def paramGaussian (L : ℕ) (d : Fin (L + 1) → ℕ) (v : ℝ≥0) :
    Measure (ParamIdx d → ℝ) :=
  Measure.pi fun _ : ParamIdx d ↦ gaussianReal 0 v

private instance instIsProbabilityMeasureParamGaussian (L : ℕ) (d : Fin (L + 1) → ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (paramGaussian L d v) := by
  dsimp only [paramGaussian]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Centered i.i.d. Gaussian prior over `LayerWeights L d` with coordinate variance `ω ^ 2`. -/
noncomputable def gaussianWeightsPrior (L : ℕ) (d : Fin (L + 1) → ℕ) (ω : ℝ) :
    Measure (LayerWeights L d) :=
  (paramGaussian L d (nnSq ω)).map (weightsEquiv L d).symm

/-- Definitional unfolding of `gaussianWeightsPrior`. -/
theorem gaussianWeightsPrior_def (L : ℕ) (d : Fin (L + 1) → ℕ) (ω : ℝ) :
    gaussianWeightsPrior L d ω =
      (Measure.pi fun _ : (i : Fin L) × (Fin (d i.succ) × Fin (d i.castSucc)) ↦
        gaussianReal 0 ⟨ω ^ 2, sq_nonneg ω⟩).map
        (fun v i r c ↦ v ⟨i, (r, c)⟩) := (rfl)

/-- `gaussianWeightsPrior L d ω` is a probability measure. -/
instance instIsProbabilityMeasureGaussianWeightsPrior (L : ℕ) (d : Fin (L + 1) → ℕ) (ω : ℝ) :
    IsProbabilityMeasure (gaussianWeightsPrior L d ω) := by
  refine ⟨?_⟩
  dsimp only [gaussianWeightsPrior]
  rw [Measure.map_apply (weightsEquiv L d).symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem measurePreserving_weightsEquiv (L : ℕ) (d : Fin (L + 1) → ℕ) (ω : ℝ) :
    MeasurePreserving (weightsEquiv L d) (gaussianWeightsPrior L d ω)
      (paramGaussian L d (nnSq ω)) := by
  refine ⟨(weightsEquiv L d).measurable, ?_⟩
  dsimp only [gaussianWeightsPrior]
  rw [Measure.map_map (weightsEquiv L d).measurable (weightsEquiv L d).symm.measurable]
  simp

private theorem map_eval_gaussianWeightsPrior (L : ℕ) (d : Fin (L + 1) → ℕ) (ω : ℝ) (i : Fin L) :
    (gaussianWeightsPrior L d ω).map (fun W : LayerWeights L d ↦ W i) =
      (TauCeti.Probability.stdGaussianMatrix (d i.succ) (d i.castSucc)).map (fun G ↦ ω • G) := by
  let e : (Fin (d i.succ) × Fin (d i.castSucc)) ↪ ParamIdx d :=
    { toFun := fun rc ↦ ⟨i, rc⟩
      inj' := fun a b hab ↦ by cases hab; rfl }
  have hpi_scale :
      (paramGaussian L d 1).map (fun (u : ParamIdx d → ℝ) p ↦ ω * u p) =
        paramGaussian L d (nnSq ω) := by
    have hsf : ∀ p : ParamIdx d,
        SigmaFinite ((gaussianReal 0 (1 : ℝ≥0)).map (fun x ↦ ω * x)) :=
      fun _ ↦ inferInstance
    dsimp only [paramGaussian]
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_const_mul ω).aemeasurable)]
    congr 1
    funext p
    have hmul := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) ω
    rw [mul_zero, mul_one] at hmul
    rw [hmul]
    rfl
  have h_emb :
      (paramGaussian L d 1).map (fun (u : ParamIdx d → ℝ) rc ↦ u (e rc)) =
        Measure.pi (fun _ : Fin (d i.succ) × Fin (d i.castSucc) ↦ gaussianReal 0 1) := by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : ParamIdx d ↦ gaussianReal 0 (1 : ℝ≥0)) e
    simpa [paramGaussian] using hmp.map_eq
  have h_mat :
      (Measure.pi (fun _ : Fin (d i.succ) × Fin (d i.castSucc) ↦ gaussianReal 0 1)).map
        (fun x ↦ Matrix.of fun r c ↦ x (r, c)) =
        TauCeti.Probability.stdGaussianMatrix (d i.succ) (d i.castSucc) :=
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix (d i.succ) (d i.castSucc)).map_eq
  have hm_scale : Measurable (fun (u : ParamIdx d → ℝ) p ↦ ω * u p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have h_comp1 :
      (gaussianWeightsPrior L d ω).map (fun W : LayerWeights L d ↦ W i) =
        (paramGaussian L d 1).map (fun (u : ParamIdx d → ℝ) ↦
          ω • Matrix.of fun r c ↦ u (e (r, c))) := by
    dsimp only [gaussianWeightsPrior]
    rw [← hpi_scale]
    rw [Measure.map_map (measurable_pi_apply i) (weightsEquiv L d).symm.measurable]
    rw [Measure.map_map ((measurable_pi_apply i).comp (weightsEquiv L d).symm.measurable) hm_scale]
    congr 1
  rw [h_comp1]
  have h_factor :
      (fun u : ParamIdx d → ℝ ↦ ω • Matrix.of fun r c ↦ u (e (r, c))) =
        (fun G : Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ ↦ ω • G) ∘
          (fun x : Fin (d i.succ) × Fin (d i.castSucc) → ℝ ↦ Matrix.of fun r c ↦ x (r, c)) ∘
            (fun (u : ParamIdx d → ℝ) rc ↦ u (e rc)) := rfl
  rw [h_factor]
  have hm1 : Measurable (fun (u : ParamIdx d → ℝ) rc ↦ u (e rc)) :=
    measurable_pi_iff.mpr fun rc ↦ measurable_pi_apply (e rc)
  have hm2 : Measurable (fun x : Fin (d i.succ) × Fin (d i.castSucc) → ℝ ↦
      Matrix.of fun r c ↦ x (r, c)) :=
    Measurable.of_eval_matrix _ fun r c ↦ measurable_pi_apply (r, c)
  have hm3 : Measurable (fun G : Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ ↦ ω • G) :=
    (continuous_const_smul ω).measurable
  rw [← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, h_emb, h_mat]

private theorem measureReal_spectralNorm_gt_stdGaussianMatrix_le (m k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (TauCeti.Probability.stdGaussianMatrix m k).real
        {G | Real.sqrt (k : ℝ) + Real.sqrt (m : ℝ) + u < Matrix.spectralNorm G} ≤
      Real.exp (-u ^ 2 / 2) := by
  let T : Matrix (Fin m) (Fin m) ℝ := 1
  let S : Matrix (Fin k) (Fin k) ℝ := 1
  have hT_op : ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
    have hid : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
      ext r
      change ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) r j * x.ofLp j = x.ofLp r
      simp [Matrix.one_apply]
    rw [hid, one_mul]
  have hS_op : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
    have hid : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x = x := by
      ext r
      change ∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) ℝ) r j * x.ofLp j = x.ofLp r
      simp [Matrix.one_apply]
    rw [hid, one_mul]
  have hT_tr : (Tᵀ * T).trace = (m : ℝ) := by simp [T, Matrix.trace, Matrix.diag]
  have hS_tr : (Sᵀ * S).trace = (k : ℝ) := by simp [S, Matrix.trace, Matrix.diag]
  have hsub :
      {G : Matrix (Fin m) (Fin k) ℝ |
          Real.sqrt (k : ℝ) + Real.sqrt (m : ℝ) + u < Matrix.spectralNorm G} ⊆
        {G | ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
            Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
            u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
              ‖S.toEuclideanLin.toContinuousLinearMap‖ <
          ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have hmul_eq : T * G * S = G := by simp [T, S]
    rw [hmul_eq, hT_tr, hS_tr, ← Matrix.spectralNorm_def G]
    have h1 : ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hT_op
    have h2 : Real.sqrt (m : ℝ) * ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (m : ℝ) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hS_op
    have h3 : u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
        ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ u := by
      calc u * ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖S.toEuclideanLin.toContinuousLinearMap‖
          ≤ u * 1 * ‖S.toEuclideanLin.toContinuousLinearMap‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_op hu) (norm_nonneg _)
        _ = u * ‖S.toEuclideanLin.toContinuousLinearMap‖ := by rw [mul_one]
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left hS_op hu
        _ = u := mul_one u
    linarith
  exact (measureReal_mono hsub).trans
    (TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le T S hu)

/-- Under the centered Gaussian prior `gaussianWeightsPrior L d ω`, the spectral-norm ball
`{U | ∀ i, Matrix.spectralNorm (U i) ≤ t}` has probability at least `1 / 2` whenever every layer
satisfies `ω * (√(d i.castSucc) + √(d i.succ) + u) ≤ t` and `exp (-u^2 / 2) ≤ (2 * L)⁻¹`. -/
theorem gaussianWeightsPrior_spectralNorm_ball_ge {L : ℕ} (hL : 0 < L)
    (d : Fin (L + 1) → ℕ) {ω t u : ℝ} (hω : 0 < ω) (hu : 0 ≤ u)
    (hle : ∀ i : Fin L, ω * (Real.sqrt (d i.castSucc) + Real.sqrt (d i.succ) + u) ≤ t)
    (hexp : Real.exp (-u ^ 2 / 2) ≤ (2 * (L : ℝ))⁻¹) :
    1 / 2 ≤ (gaussianWeightsPrior L d ω).real
      {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t} := by
  let P₀ := gaussianWeightsPrior L d ω
  let B : Set (LayerWeights L d) :=
    {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t}
  have hB_meas : MeasurableSet B := measurableSet_spectralNormBall L d t
  have hlayer : ∀ i : Fin L,
      P₀.real {U : LayerWeights L d | t < Matrix.spectralNorm (U i)} ≤ (2 * (L : ℝ))⁻¹ := by
    intro i
    let E_mat : Set (Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ) :=
      {M | t < Matrix.spectralNorm M}
    have hE_meas : MeasurableSet E_mat :=
      measurableSet_lt measurable_const measurable_spectralNorm_matrix
    have hmap_real : P₀.real {U : LayerWeights L d | t < Matrix.spectralNorm (U i)} =
        (P₀.map (fun W : LayerWeights L d ↦ W i)).real E_mat := by
      rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_apply i) hE_meas]
      rfl
    rw [hmap_real, map_eval_gaussianWeightsPrior]
    have hscale_real :
        ((TauCeti.Probability.stdGaussianMatrix (d i.succ) (d i.castSucc)).map
            (fun G ↦ ω • G)).real E_mat =
          (TauCeti.Probability.stdGaussianMatrix (d i.succ) (d i.castSucc)).real
            {G | t < ω * Matrix.spectralNorm G} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (continuous_const_smul ω).measurable hE_meas]
      congr 2
      ext G
      simp [E_mat, Matrix.spectralNorm_smul, abs_of_pos hω]
    rw [hscale_real]
    have hsub_G : {G : Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ |
          t < ω * Matrix.spectralNorm G} ⊆
        {G | Real.sqrt (d i.castSucc : ℝ) + Real.sqrt (d i.succ : ℝ) + u <
          Matrix.spectralNorm G} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hlt : ω * (Real.sqrt (d i.castSucc : ℝ) + Real.sqrt (d i.succ : ℝ) + u) <
          ω * Matrix.spectralNorm G := lt_of_le_of_lt (hle i) hG
      exact lt_of_mul_lt_mul_left hlt hω.le
    exact (measureReal_mono hsub_G).trans
      ((measureReal_spectralNorm_gt_stdGaussianMatrix_le (d i.succ) (d i.castSucc) hu).trans hexp)
  have hcompl_eq : Bᶜ = ⋃ i : Fin L, {U : LayerWeights L d | t < Matrix.spectralNorm (U i)} := by
    ext U
    simp [B]
  have hcompl_le : P₀.real Bᶜ ≤ 1 / 2 := by
    rw [hcompl_eq]
    have hunion : P₀.real (⋃ i : Fin L, {U : LayerWeights L d | t < Matrix.spectralNorm (U i)}) ≤
        ∑ i : Fin L, P₀.real {U : LayerWeights L d | t < Matrix.spectralNorm (U i)} :=
      measureReal_iUnion_fintype_le _
    calc P₀.real (⋃ i : Fin L, {U : LayerWeights L d | t < Matrix.spectralNorm (U i)})
        ≤ ∑ i : Fin L, P₀.real {U : LayerWeights L d | t < Matrix.spectralNorm (U i)} := hunion
      _ ≤ ∑ _i : Fin L, (2 * (L : ℝ))⁻¹ := Finset.sum_le_sum fun i _ ↦ hlayer i
      _ = (L : ℝ) * (2 * (L : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = 1 / 2 := by
          have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
          field_simp
  have hsum := measureReal_add_measureReal_compl (μ := P₀) hB_meas
  rw [probReal_univ] at hsum
  linarith

end PriorAndConcentration

/-! ### 3. Shifted-Truncated Posterior and Relative Entropy Bound -/

section ShiftedPosterior

private lemma gaussianPDFReal_eq_zero_mean_mul_exp (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x =
      gaussianPDFReal 0 v x * Real.exp ((2 * x * μ - μ ^ 2) / (2 * (v : ℝ))) := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    rw [sub_zero]
    have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
    field_simp
    ring

private lemma gaussianReal_eq_withDensity_exp (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v =
      (gaussianReal 0 v).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp ((2 * x * μ - μ ^ 2) / (2 * (v : ℝ))))) := by
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianReal_of_var_ne_zero 0 hv]
  have hdens :
      gaussianPDF μ v = fun x ↦ gaussianPDF 0 v x *
        ENNReal.ofReal (Real.exp ((2 * x * μ - μ ^ 2) / (2 * (v : ℝ)))) := by
    ext x
    rw [gaussianPDF_def, gaussianPDF_def]
    dsimp only
    rw [gaussianPDFReal_eq_zero_mean_mul_exp μ v x,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
  rw [hdens, ← withDensity_mul _ (measurable_gaussianPDF 0 v) (by fun_prop)]
  rfl

private noncomputable def shiftRatio {L : ℕ} {d : Fin (L + 1) → ℕ} (v : ℝ≥0)
    (Δ w : ParamIdx d → ℝ) : ℝ :=
  Real.exp ((2 * (∑ p : ParamIdx d, w p * Δ p) - ∑ p : ParamIdx d, (Δ p) ^ 2) / (2 * (v : ℝ)))

private lemma shiftRatio_pos {L : ℕ} {d : Fin (L + 1) → ℕ} (v : ℝ≥0)
    (Δ w : ParamIdx d → ℝ) : 0 < shiftRatio v Δ w :=
  Real.exp_pos _

private lemma measurable_shiftRatio {L : ℕ} {d : Fin (L + 1) → ℕ} (v : ℝ≥0)
    (Δ : ParamIdx d → ℝ) : Measurable (shiftRatio v Δ) := by
  unfold shiftRatio
  refine Measurable.exp (Measurable.div_const ?_ _)
  refine Measurable.sub (Measurable.const_mul ?_ 2) measurable_const
  exact Finset.measurable_sum _ fun p _ ↦ (measurable_pi_apply p).mul measurable_const

private lemma map_add_paramGaussian_eq_withDensity {L : ℕ} (d : Fin (L + 1) → ℕ)
    {v : ℝ≥0} (hv : v ≠ 0) (Δ : ParamIdx d → ℝ) :
    (paramGaussian L d v).map (fun u ↦ u + Δ) =
      (paramGaussian L d v).withDensity (fun w ↦ ENNReal.ofReal (shiftRatio v Δ w)) := by
  have hpi :
      (paramGaussian L d v).map (fun u ↦ u + Δ) =
        Measure.pi (fun p : ParamIdx d ↦ gaussianReal (Δ p) v) := by
    have hsf : ∀ p : ParamIdx d, SigmaFinite ((gaussianReal 0 v).map (· + Δ p)) :=
      fun _ ↦ inferInstance
    have hmap := Measure.pi_map_pi (μ := fun _ : ParamIdx d ↦ gaussianReal 0 v)
      (f := fun p x ↦ x + Δ p) (fun p ↦ (measurable_add_const (Δ p)).aemeasurable)
    have heq : (Measure.pi fun p : ParamIdx d ↦ (gaussianReal 0 v).map (· + Δ p)) =
        Measure.pi fun p : ParamIdx d ↦ gaussianReal (Δ p) v := by
      congr 1
      funext p
      simpa using (gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) (Δ p))
    rw [← heq]
    exact hmap
  rw [hpi]
  have hdens_fac :
      Measure.pi (fun p : ParamIdx d ↦ gaussianReal (Δ p) v) =
        Measure.pi (fun p : ParamIdx d ↦ (gaussianReal 0 v).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp ((2 * x * Δ p - (Δ p) ^ 2) / (2 * (v : ℝ)))))) := by
    congr 1
    funext p
    exact gaussianReal_eq_withDensity_exp (Δ p) hv
  have hsf2 : ∀ p : ParamIdx d, SigmaFinite ((gaussianReal 0 v).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp ((2 * x * Δ p - (Δ p) ^ 2) / (2 * (v : ℝ)))))) := by
    intro p
    rw [← gaussianReal_eq_withDensity_exp (Δ p) hv]
    infer_instance
  rw [hdens_fac, TauCeti.pi_withDensity (fun _ ↦ gaussianReal 0 v) (fun p ↦ by fun_prop)]
  dsimp only [paramGaussian]
  congr 1
  ext w
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp_rw [mul_assoc (2 : ℝ), ← Finset.mul_sum]

private noncomputable def postDensityParam {L : ℕ} (d : Fin (L + 1) → ℕ) (v : ℝ≥0)
    (B₀ : Set (ParamIdx d → ℝ)) (Δ w : ParamIdx d → ℝ) : ℝ :=
  @ite ℝ (w - Δ ∈ B₀) (Classical.propDecidable _)
    (((paramGaussian L d v).real B₀)⁻¹ * shiftRatio v Δ w) 0

private lemma measurable_postDensityParam {L : ℕ} (d : Fin (L + 1) → ℕ) (v : ℝ≥0)
    {B₀ : Set (ParamIdx d → ℝ)} (hB₀ : MeasurableSet B₀) (Δ : ParamIdx d → ℝ) :
    Measurable (postDensityParam d v B₀ Δ) := by
  classical
  unfold postDensityParam
  refine Measurable.ite ((measurable_sub_const Δ) hB₀) ?_ measurable_const
  exact (measurable_shiftRatio v Δ).const_mul _

private lemma postDensityParam_nonneg {L : ℕ} (d : Fin (L + 1) → ℕ) (v : ℝ≥0)
    (B₀ : Set (ParamIdx d → ℝ)) (Δ w : ParamIdx d → ℝ) :
    0 ≤ postDensityParam d v B₀ Δ w := by
  classical
  unfold postDensityParam
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (shiftRatio_pos v Δ w).le
  · exact le_rfl

private lemma withDensity_postDensityParam_eq {L : ℕ} (d : Fin (L + 1) → ℕ) {v : ℝ≥0}
    (hv : v ≠ 0) {B₀ : Set (ParamIdx d → ℝ)} (hB₀ : MeasurableSet B₀) (Δ : ParamIdx d → ℝ) :
    (paramGaussian L d v).withDensity (fun w ↦ ENNReal.ofReal (postDensityParam d v B₀ Δ w)) =
      ENNReal.ofReal ((paramGaussian L d v).real B₀)⁻¹ •
        (((paramGaussian L d v).restrict B₀).map (fun u ↦ u + Δ)) := by
  classical
  let μ₀ := paramGaussian L d v
  let c : ℝ≥0∞ := ENNReal.ofReal (μ₀.real B₀)⁻¹
  ext S hS
  have hsub_meas : MeasurableSet {w : ParamIdx d → ℝ | w - Δ ∈ B₀} :=
    (measurable_sub_const Δ) hB₀
  have h1 :
      (μ₀.withDensity (fun w ↦ ENNReal.ofReal (postDensityParam d v B₀ Δ w))) S =
        c * ∫⁻ w in S ∩ {w | w - Δ ∈ B₀}, ENNReal.ofReal (shiftRatio v Δ w) ∂μ₀ := by
    rw [withDensity_apply _ hS]
    have hfun : ∀ w, ENNReal.ofReal (postDensityParam d v B₀ Δ w) =
        c * Set.indicator {w | w - Δ ∈ B₀} (fun w ↦ ENNReal.ofReal (shiftRatio v Δ w)) w := by
      intro w
      unfold postDensityParam
      split_ifs with hw
      · simp [c, μ₀, Set.indicator, hw, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg)]
      · simp [Set.indicator, hw]
    simp_rw [hfun,
      lintegral_const_mul _ ((measurable_shiftRatio v Δ).ennreal_ofReal.indicator hsub_meas)]
    congr 1
    rw [lintegral_indicator hsub_meas, Measure.restrict_restrict hsub_meas, Set.inter_comm]
  have h2 :
      ∫⁻ w in S ∩ {w | w - Δ ∈ B₀}, ENNReal.ofReal (shiftRatio v Δ w) ∂μ₀ =
        (μ₀.withDensity (fun w ↦ ENNReal.ofReal (shiftRatio v Δ w))) (S ∩ {w | w - Δ ∈ B₀}) := by
    rw [withDensity_apply _ (hS.inter hsub_meas)]
  have h3 :
      (μ₀.map (fun u ↦ u + Δ)) (S ∩ {w | w - Δ ∈ B₀}) =
        ((μ₀.restrict B₀).map (fun u ↦ u + Δ)) S := by
    rw [Measure.map_apply (measurable_add_const Δ) (hS.inter hsub_meas),
      Measure.map_apply (measurable_add_const Δ) hS, Measure.restrict_apply' hB₀]
    congr 1
    ext u
    simp [add_sub_cancel_right, and_comm]
  rw [h1, h2, ← map_add_paramGaussian_eq_withDensity d hv Δ, h3, smul_apply, smul_eq_mul]

private lemma integral_postDensityParam_eq_one {L : ℕ} (d : Fin (L + 1) → ℕ) {v : ℝ≥0}
    (hv : v ≠ 0) {B₀ : Set (ParamIdx d → ℝ)} (hB₀ : MeasurableSet B₀)
    (hB₀pos : 0 < (paramGaussian L d v).real B₀) (Δ : ParamIdx d → ℝ) :
    Integrable (postDensityParam d v B₀ Δ) (paramGaussian L d v) ∧
      ∫ w, postDensityParam d v B₀ Δ w ∂(paramGaussian L d v) = 1 := by
  let μ₀ := paramGaussian L d v
  let g := postDensityParam d v B₀ Δ
  have hlin : ∫⁻ w, ENNReal.ofReal (g w) ∂μ₀ = 1 := by
    have heq : ∫⁻ w, ENNReal.ofReal (g w) ∂μ₀ =
        (μ₀.withDensity (fun w ↦ ENNReal.ofReal (g w))) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [heq, withDensity_postDensityParam_eq d hv hB₀ Δ, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_add_const Δ) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    change ENNReal.ofReal (μ₀.real B₀)⁻¹ * μ₀ B₀ = 1
    rw [ENNReal.ofReal_inv_of_pos hB₀pos, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ₀ B₀),
      ENNReal.inv_mul_cancel (by
        intro h0
        have : μ₀.real B₀ = 0 := by simp [measureReal_def, h0]
        linarith) (measure_ne_top μ₀ B₀)]
  have hg_meas : Measurable g := measurable_postDensityParam d v hB₀ Δ
  have hg_nonneg : 0 ≤ᵐ[μ₀] g := ae_of_all _ (postDensityParam_nonneg d v B₀ Δ)
  have hg_int : Integrable g μ₀ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm : (fun w ↦ ‖g w‖ₑ) = fun w ↦ ENNReal.ofReal (g w) := by
      ext w
      rw [Real.eNorm_of_nonneg (postDensityParam_nonneg d v B₀ Δ w)]
    rw [hnorm, hlin]
    exact ENNReal.one_lt_top
  refine ⟨hg_int, ?_⟩
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg
  dsimp only [g, μ₀] at h_ofReal
  rw [hlin, ← ENNReal.ofReal_one] at h_ofReal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (postDensityParam_nonneg d v B₀ Δ))
    zero_le_one).mp h_ofReal

private lemma integrable_coord_paramGaussian {L : ℕ} (d : Fin (L + 1) → ℕ) (v : ℝ≥0)
    (p : ParamIdx d) :
    Integrable (fun u : ParamIdx d → ℝ ↦ u p) (paramGaussian L d v) := by
  have hmp := measurePreserving_eval (fun _ : ParamIdx d ↦ gaussianReal 0 v) p
  have hid : Integrable id (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  dsimp only [paramGaussian]
  exact (hmp.integrable_comp hid.aestronglyMeasurable).mpr hid

private lemma map_neg_paramGaussian {L : ℕ} (d : Fin (L + 1) → ℕ) (v : ℝ≥0) :
    (paramGaussian L d v).map (fun u : ParamIdx d → ℝ ↦ -u) = paramGaussian L d v := by
  change (Measure.pi fun _ : ParamIdx d ↦ gaussianReal 0 v).map (fun x p ↦ -x p) =
    Measure.pi fun _ : ParamIdx d ↦ gaussianReal 0 v
  rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
  congr 1
  funext p
  simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))

private lemma integral_coord_restrict_eq_zero {L : ℕ} (d : Fin (L + 1) → ℕ) (v : ℝ≥0)
    {B₀ : Set (ParamIdx d → ℝ)} (hB₀ : MeasurableSet B₀)
    (hB₀sym : ∀ u : ParamIdx d → ℝ, -u ∈ B₀ ↔ u ∈ B₀) (p : ParamIdx d) :
    ∫ u in B₀, u p ∂(paramGaussian L d v) = 0 := by
  let μ₀ := paramGaussian L d v
  let negEquiv : (ParamIdx d → ℝ) ≃ᵐ (ParamIdx d → ℝ) :=
    (Homeomorph.neg (ParamIdx d → ℝ)).toMeasurableEquiv
  have hmap : (μ₀.restrict B₀).map negEquiv = μ₀.restrict B₀ := by
    ext S hS
    rw [Measure.map_apply negEquiv.measurable hS,
      Measure.restrict_apply (negEquiv.measurable hS), Measure.restrict_apply hS]
    have hpre : (negEquiv ⁻¹' S) ∩ B₀ = negEquiv ⁻¹' (S ∩ B₀) := by
      ext u
      simp [negEquiv, hB₀sym u]
    rw [hpre, ← Measure.map_apply negEquiv.measurable (hS.inter hB₀)]
    exact congrArg (· (S ∩ B₀)) (map_neg_paramGaussian d v)
  have hint_eq : ∫ u in B₀, u p ∂μ₀ = ∫ u in B₀, (-u p) ∂μ₀ := by
    have hmp : MeasurePreserving negEquiv (μ₀.restrict B₀) (μ₀.restrict B₀) :=
      ⟨negEquiv.measurable, hmap⟩
    have h1 := hmp.integral_comp negEquiv.measurableEmbedding (fun u : ParamIdx d → ℝ ↦ u p)
    simp only [negEquiv, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_neg,
      Pi.neg_apply] at h1
    exact h1.symm
  rw [integral_neg] at hint_eq
  linarith

private lemma integrable_finset_sum_param {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_param {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_param s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma entropy_postDensityParam_eq {L : ℕ} (d : Fin (L + 1) → ℕ) {v : ℝ≥0}
    (hv : v ≠ 0) {B₀ : Set (ParamIdx d → ℝ)} (hB₀ : MeasurableSet B₀)
    (hB₀sym : ∀ u : ParamIdx d → ℝ, -u ∈ B₀ ↔ u ∈ B₀)
    (hB₀pos : 0 < (paramGaussian L d v).real B₀) (Δ : ParamIdx d → ℝ) :
    Integrable (fun w ↦ postDensityParam d v B₀ Δ w *
        Real.log (postDensityParam d v B₀ Δ w)) (paramGaussian L d v) ∧
      (paramGaussian L d v).entropy (postDensityParam d v B₀ Δ) =
        (∑ p : ParamIdx d, (Δ p) ^ 2) / (2 * (v : ℝ)) -
          Real.log ((paramGaussian L d v).real B₀) := by
  classical
  let μ₀ := paramGaussian L d v
  let g := postDensityParam d v B₀ Δ
  let ν₀ := μ₀.withDensity (fun w ↦ ENNReal.ofReal (g w))
  let h : (ParamIdx d → ℝ) → ℝ := fun w ↦
    -Real.log (μ₀.real B₀) +
      (2 * (∑ p : ParamIdx d, w p * Δ p) - ∑ p : ParamIdx d, (Δ p) ^ 2) / (2 * (v : ℝ))
  have hg_one := integral_postDensityParam_eq_one d hv hB₀ hB₀pos Δ
  have hglog_eq : (fun w ↦ g w * Real.log (g w)) = fun w ↦ h w * g w := by
    ext w
    unfold g postDensityParam shiftRatio
    split_ifs with hw
    · rw [Real.log_mul (inv_ne_zero hB₀pos.ne') (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      dsimp only [h]
      ring
    · simp
  have hg_lt_top : ∀ᵐ w ∂μ₀, ENNReal.ofReal (g w) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hg_meas : Measurable g := measurable_postDensityParam d v hB₀ Δ
  have hh_meas : Measurable h := by
    refine Measurable.add measurable_const (Measurable.div_const ?_ _)
    refine Measurable.sub (Measurable.const_mul ?_ 2) measurable_const
    exact Finset.measurable_sum _ fun p _ ↦ (measurable_pi_apply p).mul measurable_const
  have hh_shift_eq : (fun u : ParamIdx d → ℝ ↦ h (u + Δ)) = fun u ↦
      (-Real.log (μ₀.real B₀) + (∑ p : ParamIdx d, (Δ p) ^ 2) / (2 * (v : ℝ))) +
        ∑ p : ParamIdx d, ((Δ p) / (v : ℝ)) * u p := by
    ext u
    dsimp only [h]
    have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
    have hsum : ∑ p : ParamIdx d, (u p + Δ p) * Δ p =
        (∑ p : ParamIdx d, u p * Δ p) + ∑ p : ParamIdx d, (Δ p) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    simp only [Pi.add_apply]
    rw [hsum]
    have hdiv : (2 * (∑ p : ParamIdx d, u p * Δ p)) / (2 * (v : ℝ)) =
        ∑ p : ParamIdx d, ((Δ p) / (v : ℝ)) * u p := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      field_simp
    calc -Real.log (μ₀.real B₀) +
          (2 * ((∑ p, u p * Δ p) + ∑ p, (Δ p) ^ 2) - ∑ p, (Δ p) ^ 2) / (2 * (v : ℝ))
        = -Real.log (μ₀.real B₀) + (∑ p, (Δ p) ^ 2) / (2 * (v : ℝ)) +
            (2 * ∑ p, u p * Δ p) / (2 * (v : ℝ)) := by ring
      _ = -Real.log (μ₀.real B₀) + (∑ p, (Δ p) ^ 2) / (2 * (v : ℝ)) +
            ∑ p, ((Δ p) / (v : ℝ)) * u p := by rw [hdiv]
  have hh_shift_int : Integrable (fun u ↦ h (u + Δ)) (μ₀.restrict B₀) := by
    rw [hh_shift_eq]
    refine Integrable.add (integrable_const _) ?_
    refine integrable_finset_sum_param Finset.univ fun p _ ↦ ?_
    exact ((integrable_coord_paramGaussian d v p).restrict).const_mul _
  have hν_eq := withDensity_postDensityParam_eq d hv hB₀ Δ
  have hh_int_map : Integrable h ((μ₀.restrict B₀).map (fun u ↦ u + Δ)) :=
    (integrable_map_measure hh_meas.aestronglyMeasurable
      (measurable_add_const Δ).aemeasurable).mpr hh_shift_int
  have hh_int_ν : Integrable h ν₀ := by
    rw [show ν₀ = ENNReal.ofReal (μ₀.real B₀)⁻¹ • ((μ₀.restrict B₀).map (fun u ↦ u + Δ)) from
      hν_eq]
    exact hh_int_map.smul_measure ENNReal.ofReal_lt_top.ne
  have hof_meas : Measurable (fun w ↦ ENNReal.ofReal (g w)) := hg_meas.ennreal_ofReal
  have hglog_int : Integrable (fun w ↦ g w * Real.log (g w)) μ₀ := by
    rw [hglog_eq]
    have htoReal : (fun w ↦ h w * (ENNReal.ofReal (g w)).toReal) = fun w ↦ h w * g w := by
      ext w
      rw [ENNReal.toReal_ofReal (postDensityParam_nonneg d v B₀ Δ w)]
    rw [← htoReal]
    exact (integrable_withDensity_iff hof_meas hg_lt_top).mp hh_int_ν
  refine ⟨hglog_int, ?_⟩
  rw [Measure.entropy_def, hg_one.2, Real.log_one, mul_zero, sub_zero]
  have hint_ν : ∫ w, g w * Real.log (g w) ∂μ₀ = ∫ w, h w ∂ν₀ := by
    rw [hglog_eq]
    have hwd := integral_withDensity_eq_integral_toReal_smul hof_meas hg_lt_top (g := h)
    dsimp only [ν₀]
    rw [hwd]
    congr 1
    ext w
    rw [ENNReal.toReal_ofReal (postDensityParam_nonneg d v B₀ Δ w), smul_eq_mul, mul_comm]
  dsimp only [ν₀] at hint_ν
  rw [hint_ν, hν_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hB₀pos.le),
    smul_eq_mul, integral_map (measurable_add_const Δ).aemeasurable hh_meas.aestronglyMeasurable]
  have hint_shift : ∫ u in B₀, h (u + Δ) ∂μ₀ =
      (-Real.log (μ₀.real B₀) + (∑ p : ParamIdx d, (Δ p) ^ 2) / (2 * (v : ℝ))) *
        μ₀.real B₀ := by
    rw [hh_shift_eq, integral_add (integrable_const _)
      (integrable_finset_sum_param Finset.univ fun p _ ↦
        ((integrable_coord_paramGaussian d v p).restrict).const_mul _)]
    have hsum_zero : ∫ u in B₀, ∑ p : ParamIdx d, ((Δ p) / (v : ℝ)) * u p ∂μ₀ = 0 := by
      rw [integral_finset_sum_param Finset.univ fun p _ ↦
        ((integrable_coord_paramGaussian d v p).restrict).const_mul _]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_const_mul, integral_coord_restrict_eq_zero d v hB₀ hB₀sym p, mul_zero]
    rw [hsum_zero, add_zero, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  rw [hint_shift]
  have hne : μ₀.real B₀ ≠ 0 := hB₀pos.ne'
  field_simp
  ring

private noncomputable def shiftedPosteriorDensity {L : ℕ} (d : Fin (L + 1) → ℕ) (ω t : ℝ)
    (ΔW W : LayerWeights L d) : ℝ :=
  let P₀ := gaussianWeightsPrior L d ω
  let B : Set (LayerWeights L d) :=
    {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t}
  if ∀ i : Fin L, Matrix.spectralNorm (W i - ΔW i) ≤ t then
    (P₀.real B)⁻¹ *
      Real.exp ((2 * (∑ i : Fin L, ⟪W i, ΔW i⟫_ℝ) - ∑ i : Fin L, ‖ΔW i‖ ^ 2) / (2 * ω ^ 2))
  else 0

/-- Shifted Gaussian posterior centered at `ΔW` and truncated to the spectral-norm ball
`{W | ∀ i, Matrix.spectralNorm (W i - ΔW i) ≤ t}` around `ΔW`. -/
noncomputable def shiftedTruncatedPosterior (L : ℕ) (d : Fin (L + 1) → ℕ) (ω t : ℝ)
    (ΔW : LayerWeights L d) : Measure (LayerWeights L d) :=
  (gaussianWeightsPrior L d ω).withDensity
    (fun W ↦ ENNReal.ofReal (shiftedPosteriorDensity d ω t ΔW W))

private lemma shiftedPosteriorDensity_eq_comp {L : ℕ} (d : Fin (L + 1) → ℕ) (ω t : ℝ)
    (ΔW : LayerWeights L d) :
    shiftedPosteriorDensity d ω t ΔW =
      (postDensityParam d (nnSq ω)
        ((weightsEquiv L d).symm ⁻¹'
          {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t})
        (weightsEquiv L d ΔW)) ∘ (weightsEquiv L d) := by
  classical
  ext W
  let B : Set (LayerWeights L d) :=
    {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t}
  let B₀ : Set (ParamIdx d → ℝ) := (weightsEquiv L d).symm ⁻¹' B
  have hP₀_eq : (gaussianWeightsPrior L d ω).real B =
      (paramGaussian L d (nnSq ω)).real B₀ := by
    dsimp only [gaussianWeightsPrior]
    rw [measureReal_def,
      Measure.map_apply (weightsEquiv L d).symm.measurable (measurableSet_spectralNormBall L d t)]
    rfl
  have hmem : (∀ i : Fin L, Matrix.spectralNorm (W i - ΔW i) ≤ t) ↔
      weightsEquiv L d W - weightsEquiv L d ΔW ∈ B₀ := by
    rw [← weightsEquiv_sub L d W ΔW]
    change W - ΔW ∈ B ↔ (weightsEquiv L d).symm (weightsEquiv L d (W - ΔW)) ∈ B
    rw [MeasurableEquiv.symm_apply_apply]
  dsimp only [Function.comp_def, shiftedPosteriorDensity, postDensityParam, shiftRatio]
  rw [hP₀_eq, sum_frobenius_inner_eq_sum_param, sum_frobenius_norm_sq_eq_sum_param]
  by_cases h1 : ∀ i : Fin L, Matrix.spectralNorm (W i - ΔW i) ≤ t
  · have h2 : weightsEquiv L d W - weightsEquiv L d ΔW ∈ B₀ := hmem.mp h1
    dsimp only [B₀, B] at h2
    split_ifs
    rfl
  · have h2 : ¬(weightsEquiv L d W - weightsEquiv L d ΔW ∈ B₀) := fun h' ↦ h1 (hmem.mpr h')
    dsimp only [B₀, B] at h2
    split_ifs
    rfl

/-- `shiftedTruncatedPosterior L d ω t ΔW` is a probability measure whenever `0 < ω` and the
spectral-norm ball `B` has positive prior probability. -/
theorem isProbabilityMeasure_shiftedTruncatedPosterior {L : ℕ} (d : Fin (L + 1) → ℕ)
    {ω t : ℝ} (hω : 0 < ω)
    (hB_pos : 0 < (gaussianWeightsPrior L d ω).real
      {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t})
    (ΔW : LayerWeights L d) :
    IsProbabilityMeasure (shiftedTruncatedPosterior L d ω t ΔW) := by
  let B : Set (LayerWeights L d) :=
    {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t}
  let B₀ : Set (ParamIdx d → ℝ) := (weightsEquiv L d).symm ⁻¹' B
  have hB_meas : MeasurableSet B := measurableSet_spectralNormBall L d t
  have hB₀_meas : MeasurableSet B₀ := hB_meas.preimage (weightsEquiv L d).symm.measurable
  have hB₀_pos : 0 < (paramGaussian L d (nnSq ω)).real B₀ := by
    dsimp only [gaussianWeightsPrior] at hB_pos
    rw [measureReal_def, Measure.map_apply (weightsEquiv L d).symm.measurable hB_meas] at hB_pos
    exact hB_pos
  have hv : nnSq ω ≠ 0 := by
    intro h
    have : ω ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hmp := measurePreserving_weightsEquiv L d ω
  have h_one := integral_postDensityParam_eq_one d hv hB₀_meas hB₀_pos (weightsEquiv L d ΔW)
  have hcomp_eq : shiftedPosteriorDensity d ω t ΔW =
      postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW) ∘ (weightsEquiv L d) :=
    shiftedPosteriorDensity_eq_comp d ω t ΔW
  have hg_nonneg : 0 ≤ᵐ[gaussianWeightsPrior L d ω] shiftedPosteriorDensity d ω t ΔW :=
    ae_of_all _ fun W ↦ by
      rw [hcomp_eq]
      exact postDensityParam_nonneg _ _ _ _ _
  have hg_int : Integrable (shiftedPosteriorDensity d ω t ΔW) (gaussianWeightsPrior L d ω) := by
    rw [hcomp_eq]
    exact (hmp.integrable_comp h_one.1.aestronglyMeasurable).mpr h_one.1
  have hg_integral : ∫ W, shiftedPosteriorDensity d ω t ΔW W ∂(gaussianWeightsPrior L d ω) = 1 := by
    rw [hcomp_eq]
    have hcomp_int := hmp.integral_comp (weightsEquiv L d).measurableEmbedding
      (postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW))
    exact hcomp_int.trans h_one.2
  refine ⟨?_⟩
  rw [shiftedTruncatedPosterior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg, hg_integral, ENNReal.ofReal_one]

/-- Almost every draw `W` from `shiftedTruncatedPosterior L d ω t ΔW` satisfies
`∀ i, Matrix.spectralNorm (W i - ΔW i) ≤ t`. -/
theorem ae_mem_ball_shiftedTruncatedPosterior {L : ℕ} (d : Fin (L + 1) → ℕ)
    (ω t : ℝ) (ΔW : LayerWeights L d) :
    ∀ᵐ W ∂(shiftedTruncatedPosterior L d ω t ΔW),
      ∀ i : Fin L, Matrix.spectralNorm (W i - ΔW i) ≤ t := by
  let S : Set (LayerWeights L d) :=
    {W : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (W i - ΔW i) ≤ t}
  have hS_meas : MeasurableSet S := by
    have hpre : S = (fun W : LayerWeights L d ↦ W - ΔW) ⁻¹'
        {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t} := by
      ext W; rfl
    rw [hpre]
    exact (measurableSet_spectralNormBall L d t).preimage (measurable_sub_const ΔW)
  rw [ae_iff]
  change (shiftedTruncatedPosterior L d ω t ΔW) Sᶜ = 0
  rw [shiftedTruncatedPosterior, withDensity_apply _ hS_meas.compl]
  refine setLIntegral_eq_zero_iff' hS_meas.compl ?_ |>.mpr ?_
  · have hcomp := shiftedPosteriorDensity_eq_comp d ω t ΔW
    let B₀ : Set (ParamIdx d → ℝ) := (weightsEquiv L d).symm ⁻¹'
      {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t}
    have hB₀_meas : MeasurableSet B₀ :=
      (measurableSet_spectralNormBall L d t).preimage (weightsEquiv L d).symm.measurable
    exact (((measurable_postDensityParam d (nnSq ω) hB₀_meas
      (weightsEquiv L d ΔW)).comp (weightsEquiv L d).measurable).ennreal_ofReal.aemeasurable.congr
      (ae_of_all _ fun W ↦ by rw [← hcomp])).restrict
  · refine ae_of_all _ fun W hW ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S] at hW
    simp [shiftedPosteriorDensity, hW]

/-- Exact KL divergence formula for `shiftedTruncatedPosterior L d ω t ΔW` relative to
`gaussianWeightsPrior L d ω`. -/
theorem klDiv_shiftedTruncatedPosterior_eq {L : ℕ} (d : Fin (L + 1) → ℕ)
    {ω t : ℝ} (hω : 0 < ω)
    (hB_pos : 0 < (gaussianWeightsPrior L d ω).real
      {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t})
    (ΔW : LayerWeights L d) :
    klDiv (shiftedTruncatedPosterior L d ω t ΔW) (gaussianWeightsPrior L d ω) =
      ENNReal.ofReal ((∑ i : Fin L, ‖ΔW i‖ ^ 2) / (2 * ω ^ 2) -
        Real.log ((gaussianWeightsPrior L d ω).real
          {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t})) := by
  let P₀ := gaussianWeightsPrior L d ω
  let B : Set (LayerWeights L d) :=
    {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t}
  let B₀ : Set (ParamIdx d → ℝ) := (weightsEquiv L d).symm ⁻¹' B
  have hB_meas : MeasurableSet B := measurableSet_spectralNormBall L d t
  have hB₀_meas : MeasurableSet B₀ := hB_meas.preimage (weightsEquiv L d).symm.measurable
  have hB₀_sym : ∀ u : ParamIdx d → ℝ, -u ∈ B₀ ↔ u ∈ B₀ := by
    intro u
    change (∀ i : Fin L, Matrix.spectralNorm (((weightsEquiv L d).symm (-u)) i) ≤ t) ↔
      ∀ i : Fin L, Matrix.spectralNorm (((weightsEquiv L d).symm u) i) ≤ t
    have hneg : ∀ i : Fin L, ((weightsEquiv L d).symm (-u)) i = -((weightsEquiv L d).symm u) i := by
      intro i; ext r c; rfl
    simp_rw [hneg, Matrix.spectralNorm_neg]
  have hB₀_pos : 0 < (paramGaussian L d (nnSq ω)).real B₀ := by
    dsimp only [gaussianWeightsPrior] at hB_pos
    rw [measureReal_def, Measure.map_apply (weightsEquiv L d).symm.measurable hB_meas] at hB_pos
    exact hB_pos
  have hv : nnSq ω ≠ 0 := by
    intro h
    have : ω ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hmp := measurePreserving_weightsEquiv L d ω
  have h_one := integral_postDensityParam_eq_one d hv hB₀_meas hB₀_pos (weightsEquiv L d ΔW)
  have h_ent := entropy_postDensityParam_eq d hv hB₀_meas hB₀_sym hB₀_pos (weightsEquiv L d ΔW)
  have hcomp_eq : shiftedPosteriorDensity d ω t ΔW =
      postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW) ∘ (weightsEquiv L d) :=
    shiftedPosteriorDensity_eq_comp d ω t ΔW
  have hg_nonneg : 0 ≤ᵐ[P₀] shiftedPosteriorDensity d ω t ΔW :=
    ae_of_all _ fun W ↦ by
      rw [hcomp_eq]
      exact postDensityParam_nonneg _ _ _ _ _
  have hg_int : Integrable (shiftedPosteriorDensity d ω t ΔW) P₀ := by
    rw [hcomp_eq]
    exact (hmp.integrable_comp h_one.1.aestronglyMeasurable).mpr h_one.1
  have hglog_int : Integrable (fun W ↦ shiftedPosteriorDensity d ω t ΔW W *
      Real.log (shiftedPosteriorDensity d ω t ΔW W)) P₀ := by
    have hcomp_log : (fun W ↦ shiftedPosteriorDensity d ω t ΔW W *
        Real.log (shiftedPosteriorDensity d ω t ΔW W)) =
        (fun w ↦ postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW) w *
          Real.log (postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW) w)) ∘
        (weightsEquiv L d) := by
      ext W; rw [hcomp_eq]; rfl
    rw [hcomp_log]
    exact (hmp.integrable_comp h_ent.1.aestronglyMeasurable).mpr h_ent.1
  have hg_integral : ∫ W, shiftedPosteriorDensity d ω t ΔW W ∂P₀ = 1 := by
    rw [hcomp_eq]
    have hcomp_int := hmp.integral_comp (weightsEquiv L d).measurableEmbedding
      (postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW))
    exact hcomp_int.trans h_one.2
  have h_ent_eq : P₀.entropy (shiftedPosteriorDensity d ω t ΔW) =
      (paramGaussian L d (nnSq ω)).entropy
        (postDensityParam d (nnSq ω) B₀ (weightsEquiv L d ΔW)) := by
    rw [hcomp_eq]
    exact hmp.entropy_comp h_one.1.aestronglyMeasurable h_ent.1.aestronglyMeasurable
  rw [shiftedTruncatedPosterior]
  rw [Measure.klDiv_withDensity_eq_ofReal_entropy hg_nonneg hg_int hglog_int hg_integral,
    h_ent_eq, h_ent.2]
  have hP₀_eq : P₀.real B = (paramGaussian L d (nnSq ω)).real B₀ := by
    dsimp only [P₀, gaussianWeightsPrior]
    rw [measureReal_def, Measure.map_apply (weightsEquiv L d).symm.measurable hB_meas]
    rfl
  rw [sum_frobenius_norm_sq_eq_sum_param, hP₀_eq]
  rfl

end ShiftedPosterior

end Papers.arxiv_2606_13767
