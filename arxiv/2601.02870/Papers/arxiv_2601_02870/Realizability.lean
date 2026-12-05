module

public import Papers.arxiv_2601_02870.BanditLemmas
public import Papers.arxiv_2601_02870.QNTKConcentration

import PaperLib.Probability.SelfNormalized.ConfidenceEllipsoid
import PaperLib.Probability.SelfNormalized.PredictableDesign

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqi Huang, Vincent Y. F Tan, Sharu Theresa
   Jose, "Quantum-Enhanced Neural Contextual Bandit Algorithms", arXiv:2601.02870 (v1),
   https://arxiv.org/abs/2601.02870v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# High-Probability Quantum Linear Realizability and Confidence Ellipsoids

Formalizes the probabilistic realizability and self-normalized confidence ellipsoid bounds for
QNTK-UCB from *Quantum-Enhanced Neural Contextual Bandit Algorithms* (`arXiv:2601.02870v1`):

1. **Probabilistic quantum linear realizability** (`lemma_realizable_measure`, `lemma_realizable`).
2. **Probabilistic self-normalized confidence ellipsoid**
   (`lem_selfnorm`, `lem_selfnorm_half_delta`).

## Main declarations

- `Papers.arxiv_2601_02870.lemma_realizable`
- `Papers.arxiv_2601_02870.lemma_realizable_measure`
- `Papers.arxiv_2601_02870.lem_selfnorm`
- `Papers.arxiv_2601_02870.lem_selfnorm_half_delta`

## Source correspondence

- `sn-article.tex`: `\label{lemma:realizable}` (lines 1111–1163)
  and `\label{lem:selfnorm}` (lines 1178–1205).

## Proof repairs

- `lem:selfnorm` (`sn-article.tex:1178-1205`): the paper proof applies QNTK matrix concentration
  and the self-normalized martingale bound at the same failure probability `δ`; `lem_selfnorm`
  makes the union-bound split `(delta_conc, delta_alg)` explicit, and `lem_selfnorm_half_delta`
  instantiates the symmetric `δ / 2 + δ / 2` split.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02870

open Filter MeasureTheory ProbabilityTheory QuantumInformation Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

section RealizabilityProb

private lemma measurableSet_gram_sub_le {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (bound : ℝ) :
    MeasurableSet {θ : Fin (arch.numParams m) → ℝ |
      ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ ≤ bound} := by
  have heq : (fun θ : Fin (arch.numParams m) → ℝ ↦
      ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖) =
      fun θ ↦ (∑ i : Fin T × Fin K, ∑ j : Fin T × Fin K,
        ‖qnnEmpiricalGram arch m contexts θ i j -
          kernelGramMatrix kLim contexts i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    ext θ
    rw [Matrix.frobenius_norm_def]
    simp [Matrix.sub_apply]
  have hmeas : Measurable fun θ : Fin (arch.numParams m) → ℝ ↦
      ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ := by
    rw [heq]
    refine (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_).pow_const _
    have hk : Measurable fun θ : Fin (arch.numParams m) → ℝ ↦
        qnnEmpiricalGram arch m contexts θ i j := by
      simp only [qnnEmpiricalGram_def, kernelGramMatrix_apply, qnnEmpiricalKernel_def]
      exact measurable_empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
        (arch.circuit m (contexts i.1 i.2)) (arch.circuit m (contexts j.1 j.2))
        (harch.obs_symmetric m)
    exact (hk.sub measurable_const).norm.pow_const 2
  exact hmeas measurableSet_Iic

private lemma prob_gram_sub_le_of_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch) (m : ℕ)
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} (hθ₀ : Measurable θ₀)
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2) :
    MeasurableSet {ω : Ω |
        ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
          ((T * K : ℕ) : ℝ) * ε} ∧
      1 - δ ≤ P.real {ω : Ω |
        ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
          ((T * K : ℕ) : ℝ) * ε} := by
  let E₀ : Set (Fin (arch.numParams m) → ℝ) := {θ |
    ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ ≤
      ((T * K : ℕ) : ℝ) * ε}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_gram_sub_le harch m contexts kLim (((T * K : ℕ) : ℝ) * ε)
  have hE_meas : MeasurableSet (θ₀ ⁻¹' E₀) := hE₀_meas.preimage hθ₀
  have hprob : 1 - δ ≤ P.real (θ₀ ⁻¹' E₀) := by
    have hconc := lemma_conc_mtx_error harch hcone m contexts kLim hε hδ hscale hdet
    change 1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real E₀ at hconc
    rwa [← hlaw, Measure.real_def, Measure.map_apply hθ₀ hE₀_meas] at hconc
  exact ⟨hE_meas, hprob⟩

/-- **High-probability quantum linear realizability** (`sn-article.tex`, Lemma `lemma:realizable`)
over any probability space pushing forward to `qnnInitMeasure (arch.numParams m)`. -/
theorem lemma_realizable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K)
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} (hθ₀ : Measurable θ₀)
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {δ : ℝ} (hδ : 0 < δ)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      (lam0 / (2 * ((T * K : ℕ) : ℝ))) ^ 2 * (arch.kernelNorm m) ^ 2 *
        (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤
        (lam0 / (2 * ((T * K : ℕ) : ℝ))) / 2) :
    1 - δ ≤ P.real {ω : Ω | ∃ θStar : Fin (arch.numParams m) → ℝ,
      (∀ t a, ⟪qnnModelGrad arch m (contexts t a) (θ₀ ω),
          WithLp.toLp 2 (θStar - θ₀ ω)⟫_ℝ = h (contexts t a)) ∧
      (∀ t a, ⟪qnnInitFeatureMap arch m (contexts t a) (θ₀ ω),
          Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀ ω)⟫_ℝ =
        h (contexts t a)) ∧
      arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 ≤
        2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
          (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2))} := by
  have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hε_pos : 0 < lam0 / (2 * ((T * K : ℕ) : ℝ)) :=
    div_pos hk.lam0_pos (mul_pos zero_lt_two hTK_pos)
  obtain ⟨_, hprob⟩ := prob_gram_sub_le_of_map harch m hcone contexts kLim hθ₀ hlaw hε_pos hδ
    hscale hdet
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hgram : ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
      lam0 / 2 := by
    have hmul : ((T * K : ℕ) : ℝ) * (lam0 / (2 * ((T * K : ℕ) : ℝ))) = lam0 / 2 := by
      field_simp [hTK_pos.ne']
    exact hω.trans_eq hmul
  exact lemma_realizable_det harch hm hk h (θ₀ ω) hgram

/-- **High-probability quantum linear realizability** (`sn-article.tex`, Lemma `lemma:realizable`)
directly under the uniform random initialization measure `qnnInitMeasure (arch.numParams m)`. -/
theorem lemma_realizable_measure {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K)
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      (lam0 / (2 * ((T * K : ℕ) : ℝ))) ^ 2 * (arch.kernelNorm m) ^ 2 *
        (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤
        (lam0 / (2 * ((T * K : ℕ) : ℝ))) / 2) :
    1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
      {θ₀ : Fin (arch.numParams m) → ℝ | ∃ θStar : Fin (arch.numParams m) → ℝ,
        (∀ t a, ⟪qnnModelGrad arch m (contexts t a) θ₀,
            WithLp.toLp 2 (θStar - θ₀)⟫_ℝ = h (contexts t a)) ∧
        (∀ t a, ⟪qnnInitFeatureMap arch m (contexts t a) θ₀,
            Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀)⟫_ℝ =
          h (contexts t a)) ∧
        arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀)‖ ^ 2 ≤
          2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
            (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2))} :=
  lemma_realizable harch hm hT hK hcone hk h measurable_id Measure.map_id hδ hscale hdet

end RealizabilityProb

section SelfNormConfidence

/-- **Self-normalized confidence ellipsoid for QNTK-UCB** (`sn-article.tex`, Lemma `lem:selfnorm`)
with asymmetric union-bound failure probabilities `(delta_conc, delta_alg)`: combines
`lemma_conc_mtx_error` at tolerance `ε_conc` (`TK * ε_conc ≤ λ₀ / 2`) with
`lem_selfnorm_on_goodEvent` via `Measure.map θ₀ P = qnnInitMeasure (arch.numParams m)`. -/
theorem lem_selfnorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t))
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S : ℝ} (hS : 0 ≤ S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    {ε_conc delta_conc delta_alg : ℝ} (hε_conc : 0 < ε_conc)
    (hε_le : ((T * K : ℕ) : ℝ) * ε_conc ≤ lam0 / 2)
    (hdelta_conc : 0 < delta_conc) (hdelta_alg : 0 < delta_alg)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / delta_conc)) 0 ≤
      ε_conc ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε_conc / 2) :
    1 - (delta_conc + delta_alg) ≤ P.real {ω | ∃ θStar : Fin (arch.numParams m) → ℝ,
      (∀ t a, ⟪qnnModelGrad arch m (contexts t a) (θ₀ ω),
          WithLp.toLp 2 (θStar - θ₀ ω)⟫_ℝ = h (contexts t a)) ∧
      arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 ≤ S ^ 2 ∧
      ∀ t : ℕ, t ≤ T →
        Real.sqrt (selfNormPrimalNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)
          (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω -
            Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀ ω))) ≤
          qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S t ω} := by
  have hθ₀ : Measurable θ₀ := hmodel.theta0_measurable.mono (ℱ.le 0) le_rfl
  obtain ⟨_, hprob⟩ := prob_gram_sub_le_of_map harch m hcone contexts kLim hθ₀ hlaw
    hε_conc hdelta_conc hscale hdet
  exact lem_selfnorm_on_goodEvent harch hm hlam hmodel hact hk hS hS_ge hdelta_alg
    {ω | ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
      ((T * K : ℕ) : ℝ) * ε_conc}
    (fun _ hω ↦ hω.trans hε_le) hprob

/-- **Self-normalized confidence ellipsoid with symmetric `δ / 2` union bound** (`lem:selfnorm`,
`sn-article.tex:1178-1205`): splitting `δ = δ / 2 + δ / 2` yields total probability at least
`1 - δ` with confidence radius parameter `δ / 2` (`2 log(2 / δ)`). -/
theorem lem_selfnorm_half_delta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t))
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S : ℝ} (hS : 0 ≤ S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    {ε_conc delta : ℝ} (hε_conc : 0 < ε_conc)
    (hε_le : ((T * K : ℕ) : ℝ) * ε_conc ≤ lam0 / 2) (hdelta : 0 < delta)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / (delta / 2))) 0 ≤
      ε_conc ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε_conc / 2) :
    1 - delta ≤ P.real {ω | ∃ θStar : Fin (arch.numParams m) → ℝ,
      (∀ t a, ⟪qnnModelGrad arch m (contexts t a) (θ₀ ω),
          WithLp.toLp 2 (θStar - θ₀ ω)⟫_ℝ = h (contexts t a)) ∧
      arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 ≤ S ^ 2 ∧
      ∀ t : ℕ, t ≤ T →
        Real.sqrt (selfNormPrimalNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)
          (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω -
            Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀ ω))) ≤
          qntkUCBRadius arch m contexts actions θ₀ lam nu (delta / 2) S t ω} := by
  have hhalf := lem_selfnorm harch hm hlam hmodel hact hlaw hcone hk hS hS_ge hε_conc hε_le
    (half_pos hdelta) (half_pos hdelta) hscale hdet
  rwa [add_halves] at hhalf

end SelfNormConfidence

end Papers.arxiv_2601_02870

end
