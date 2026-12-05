module

public import Papers.arxiv_2601_02870.BanditLemmas
public import Papers.arxiv_2601_02870.QNTKConcentration
public import Papers.arxiv_2601_02870.Realizability

import PaperLib.LinearAlgebra.QuantumInformation.CyclicNNCircuit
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
# High-Probability Regret Bounds for QNTK-UCB

Formalizes the deterministic regret assembly and high-probability regret bounds (`thm:regret`) for
*Quantum-Enhanced Neural Contextual Bandit Algorithms* (`arXiv:2601.02870v1`), together with the
instantiation on `cyclicNNArchitecture`.

## Main declarations

- `Papers.arxiv_2601_02870.thm_regret_det`
- `Papers.arxiv_2601_02870.thm_regret_half_delta`
- `Papers.arxiv_2601_02870.thm_regret`
- `Papers.arxiv_2601_02870.thm_regret_cyclicNN`

## Source correspondence

- `sn-article.tex`: `\label{thm:regret}` (lines 589–601,
  1422–1452).

## Proof repairs

- `thm:regret` (`sn-article.tex:589-601`, `1422-1452`): the paper proof reuses the total failure
  probability `δ` simultaneously for QNTK matrix concentration and the self-normalized martingale
  confidence ellipsoid. We provide both the symmetric `δ / 2` union-bound split
  (`thm_regret_half_delta`, giving `2 log(2 / δ)`) and the asymmetric
  `(exp(-1/16) * δ, (1 - exp(-1/16)) * δ)` split together with `‖Δ‖_F ≤ (7 / 8) * λ / √(TK)`
  (`thm_regret`, `thm_regret_cyclicNN`), recovering the exact literal Theorem 2 bound
  (`1 + 2 log(1 / δ)` and prefactor `3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02870

open Filter MeasureTheory ProbabilityTheory QuantumInformation Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

section DeterministicRegret

/-- **Deterministic regret assembly** (`sn-article.tex`, Proof of Theorem `thm:regret`, lines
1428–1448): on any sample path `ω` admitting a linearizing scaled parameter vector inside the
confidence ellipsoid for all `t : Fin T`, cumulative regret is bounded in terms of `β_T`,
`quantumEffectiveDim`, and `‖qnnEmpiricalGram - kernelGramMatrix kLim contexts‖`. -/
theorem thm_regret_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K)
    {lam nu delta S : ℝ} (hlam : 0 < lam) (hnu : 0 ≤ nu) (hS : 0 < S)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {actions : Ω → Fin T → Fin K} {θ₀ : Ω → Fin (arch.numParams m) → ℝ}
    {rewards : ℕ → Ω → ℝ} (optArm : Fin T → Fin K)
    (hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions θ₀ rewards lam nu delta S)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hKpsd : (kernelGramMatrix kLim contexts).PosSemidef) (ω : Ω)
    (hconf : ∃ θStarScaled : EuclideanSpace ℝ (Fin (arch.numParams m)),
      (∀ (t : Fin T) (a : Fin K), h (contexts t a) =
        ⟪qnnInitFeatureMap arch m (contexts t a) (θ₀ ω), θStarScaled⟫_ℝ) ∧
      ∀ t : Fin T,
        Real.sqrt (selfNormPrimalNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
          (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t.val ω -
            θStarScaled)) ≤
          qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t.val ω) :
    cumulativeRegret h contexts optArm actions ω ≤
      2 * qntkUCBRadius arch m contexts actions θ₀ lam nu delta S T ω *
        Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
          (Real.sqrt ((T * K : ℕ) : ℝ) / lam) *
            ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖)) := by
  obtain ⟨θStarScaled, hreal, hell⟩ := hconf
  set βT := qntkUCBRadius arch m contexts actions θ₀ lam nu delta S T ω
  let s : Fin T → ℝ := fun t ↦ Real.sqrt (selfNormDesignNormSq
    (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
    (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω)))
  have hs_nn : ∀ t : Fin T, 0 ≤ s t := fun _ ↦ Real.sqrt_nonneg _
  have hβT_nn : 0 ≤ βT := by
    dsimp only [βT]
    rw [qntkUCBRadius_def]
    exact selfNormConfidenceRadius_nonneg nu delta (by positivity) _ _
  have hsum_inst : cumulativeRegret h contexts optArm actions ω ≤
      2 * βT * ∑ t : Fin T, min (s t) 1 := by
    rw [cumulativeRegret_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hinst := lem_inst hlam hnu hS hlam_ge hh optArm hpolicy t ω
      ⟨θStarScaled, hreal t, hell t⟩
    have hmono : qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t.val ω ≤ βT :=
      qntkUCBRadius_mono arch m contexts actions θ₀ hlam nu delta S t.isLt.le ω
    have hm_nn : 0 ≤ min (s t) 1 := le_min (hs_nn t) zero_le_one
    calc h (contexts t (optArm t)) - h (contexts t (actions ω t))
        ≤ 2 * qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t.val ω * min (s t) 1 :=
          hinst
      _ ≤ 2 * βT * min (s t) 1 := by gcongr
  have hsq_min : ∀ t : Fin T, (min (s t) 1) ^ 2 = min (selfNormDesignNormSq
      (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
      (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) 1 := fun t ↦ by
    have hZ_psd : (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω).PosSemidef := by
      rw [qntkUCBDesignMatrix_def]
      exact selfNormDesignMatrix_posSemidef (Matrix.PosDef.one.smul hlam).posSemidef _ _ _
    have hu_nn : 0 ≤ selfNormDesignNormSq
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
        (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω)) :=
      selfNormDesignNormSq_nonneg hZ_psd _
    rcases le_total (s t) 1 with hle | hge
    · rw [min_eq_left hle, show (s t) ^ 2 = _ from Real.sq_sqrt hu_nn]
      have hu1 : selfNormDesignNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
          (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω)) ≤ 1 := by
        calc _ = (s t) ^ 2 := (Real.sq_sqrt hu_nn).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (hs_nn t) hle 2
          _ = 1 := one_pow 2
      rw [min_eq_left hu1]
    · rw [min_eq_right hge, one_pow]
      have hu1 : 1 ≤ selfNormDesignNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
          (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω)) := by
        calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
          _ ≤ (s t) ^ 2 := pow_le_pow_left₀ zero_le_one hge 2
          _ = _ := Real.sq_sqrt hu_nn
      rw [min_eq_right hu1]
  have hcs : ∑ t : Fin T, min (s t) 1 ≤
      Real.sqrt ((T : ℝ) * ∑ t : Fin T, min (selfNormDesignNormSq
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
        (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) 1) := by
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
      (fun _ : Fin T ↦ (1 : ℝ)) (fun t : Fin T ↦ min (s t) 1)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsq_min] at hcs_sq
    have hsum_nn : 0 ≤ ∑ t : Fin T, min (s t) 1 :=
      Finset.sum_nonneg fun t _ ↦ le_min (hs_nn t) zero_le_one
    have hsqrt := Real.sqrt_le_sqrt hcs_sq
    rwa [Real.sqrt_sq hsum_nn] at hsqrt
  have hellip := lem_elliptical arch m contexts actions θ₀ hlam ω
  have hlogdet := lem_logdet_qntk harch hm hT hK hlam hKpsd actions θ₀ ω
  have hinner :
      (T : ℝ) * ∑ t : Fin T, min (selfNormDesignNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
          (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) 1 ≤
        2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
          (Real.sqrt ((T * K : ℕ) : ℝ) / lam) *
            ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖) := by
    calc (T : ℝ) * ∑ t : Fin T, min (selfNormDesignNormSq
            (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
            (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) 1
        ≤ (T : ℝ) * (2 * Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
            (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det)) :=
          mul_le_mul_of_nonneg_left hellip (Nat.cast_nonneg T)
      _ ≤ (T : ℝ) * (2 * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) *
              ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogdet zero_le_two) (Nat.cast_nonneg T)
      _ = _ := by ring
  exact hsum_inst.trans (mul_le_mul_of_nonneg_left
    (hcs.trans (Real.sqrt_le_sqrt hinner)) (by positivity))

end DeterministicRegret

section RegretTheorems

private lemma measurableSet_gram_sub_le' {d T K : ℕ} {arch : QNNArchitecture d}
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

private lemma prob_gram_sub_le_of_map' {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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
    measurableSet_gram_sub_le' harch m contexts kLim (((T * K : ℕ) : ℝ) * ε)
  have hE_meas : MeasurableSet (θ₀ ⁻¹' E₀) := hE₀_meas.preimage hθ₀
  have hprob : 1 - δ ≤ P.real (θ₀ ⁻¹' E₀) := by
    have hconc := lemma_conc_mtx_error harch hcone m contexts kLim hε hδ hscale hdet
    change 1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real E₀ at hconc
    rwa [← hlaw, Measure.real_def, Measure.map_apply hθ₀ hE₀_meas] at hconc
  exact ⟨hE_meas, hprob⟩

private lemma measureReal_inter_ge_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {a b : ℝ}
    (ha : P.real Aᶜ ≤ a) (hb : P.real Bᶜ ≤ b) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have huniv : (1 : ℝ) ≤ P.real (A ∩ B) + P.real (Aᶜ ∪ Bᶜ) := by
    have hset : (A ∩ B) ∪ (Aᶜ ∪ Bᶜ) = Set.univ := by
      ext ω; simp [or_iff_not_imp_left, not_and]
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real ((A ∩ B) ∪ (Aᶜ ∪ Bᶜ)) := by rw [hset]
      _ ≤ P.real (A ∩ B) + P.real (Aᶜ ∪ Bᶜ) := measureReal_union_le _ _
  have hcompl : P.real (Aᶜ ∪ Bᶜ) ≤ a + b :=
    (measureReal_union_le Aᶜ Bᶜ).trans (add_le_add ha hb)
  linarith

private lemma regret_prob_ge_of_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S : ℝ} (hS : 0 < S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam)
    {ε_conc delta_conc delta_alg : ℝ} (hε_conc : 0 < ε_conc)
    (hε_le : ((T * K : ℕ) : ℝ) * ε_conc ≤ lam0 / 2)
    (hdelta_conc : 0 < delta_conc) (hdelta_alg : 0 < delta_alg)
    (hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions θ₀ rewards lam nu delta_alg S)
    (optArm : Fin T → Fin K)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / delta_conc)) 0 ≤
      ε_conc ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε_conc / 2) :
    1 - (delta_conc + delta_alg) ≤ P.real {ω |
      cumulativeRegret h contexts optArm actions ω ≤
        2 * qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω *
          Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε_conc))) ∧
        ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
          ((T * K : ℕ) : ℝ) * ε_conc ∧
        Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
            (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) ≤
          quantumEffectiveDim kLim contexts lam * Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε_conc)} := by
  have hθ₀ : Measurable θ₀ := hmodel.theta0_measurable.mono (ℱ.le 0) le_rfl
  obtain ⟨hE_meas, _⟩ := prob_gram_sub_le_of_map' harch m hcone contexts kLim hθ₀ hlaw
    hε_conc hdelta_conc hscale hdet
  set E := {ω : Ω |
    ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
      ((T * K : ℕ) : ℝ) * ε_conc}
  have hEc : P.real Eᶜ ≤ delta_conc := by
    rw [probReal_compl_eq_one_sub hE_meas]
    linarith
  set V : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ := lam • 1
  have hV : V.PosDef := Matrix.PosDef.one.smul hlam
  set X := banditFeatureSeq arch m contexts actions θ₀
  have hX : StronglyAdapted ℱ X :=
    stronglyAdapted_banditFeatureSeq harch m contexts
      hmodel.theta0_measurable hpolicy.actions_adapted
  set G₀ : Set Ω := {ω | ∀ n : ℕ,
    Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
      (selfNormWeightedSum X noise n ω)) ≤
      selfNormConfidenceRadius nu delta_alg 0 V (selfNormDesignMatrix V X n ω)}
  have hG₀c : P.real G₀ᶜ ≤ delta_alg := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hmodel.noise_subgaussian hdelta_alg)
    simp only [G₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨n, hn⟩ := hω
    rw [← selfNormConfidenceRadius_eq_sqrt_add nu delta_alg 0 hV.det_pos
      (selfNormDesignMatrix_det_pos hV X n ω) hdelta_alg, add_zero] at hn
    refine ⟨n, ?_⟩
    by_contra! hle
    exact hn.not_ge (Real.sqrt_le_sqrt hle)
  refine (measureReal_inter_ge_of_compl_le hEc hG₀c).trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hE_ω, hG₀_ω⟩
  have hgram_lam0 : ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
      lam0 / 2 := hE_ω.trans hε_le
  obtain ⟨θStar, _, hfeat, hnorm⟩ := lemma_realizable_det harch hm hk h (θ₀ ω) hgram_lam0
  have hNK_pos : 0 < arch.kernelNorm m := harch.kernelNorm_pos m hm
  set θStarScaled : EuclideanSpace ℝ (Fin (arch.numParams m)) :=
    Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀ ω)
  have hscaled_norm : ‖θStarScaled‖ ≤ S := by
    have hnorm_S : arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 ≤ S ^ 2 :=
      hnorm.trans hS_ge
    have hsq : ‖θStarScaled‖ ^ 2 = arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hNK_pos.le]
    have hsqrt := Real.sqrt_le_sqrt (hsq.trans_le hnorm_S)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hS.le] at hsqrt
  have hell : ∀ t : Fin T, Real.sqrt (selfNormPrimalNormSq
      (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
      (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t.val ω - θStarScaled)) ≤
      qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S t.val ω := by
    intro t
    have hY : ∀ i < t.val, rewards i ω = ⟪θStarScaled, X i ω⟫_ℝ + noise i ω := fun i hi ↦ by
      have hiT : i < T := lt_trans hi t.isLt
      have hX_eq : X i ω = qnnInitFeatureMap arch m (contexts ⟨i, hiT⟩ (actions ω ⟨i, hiT⟩))
          (θ₀ ω) :=
        banditFeatureSeq_of_lt arch m contexts actions θ₀ hiT ω
      rw [hX_eq, real_inner_comm, hfeat ⟨i, hiT⟩ (actions ω ⟨i, hiT⟩)]
      exact hmodel.reward_eq ⟨i, hiT⟩ ω
    have hdet_r := sqrt_selfNormPrimalNormSq_ridgeEstimate_smul_one_sub_le hlam X rewards noise
      t.val ω θStarScaled hY
    have hG₀_t := hG₀_ω t.val
    simp only [selfNormConfidenceRadius_apply, add_zero] at hG₀_t
    dsimp only [V, X] at hG₀_t
    dsimp only [X] at hdet_r
    have hB : Real.sqrt lam * ‖θStarScaled‖ ≤ Real.sqrt lam * S :=
      mul_le_mul_of_nonneg_left hscaled_norm (Real.sqrt_nonneg _)
    rw [qntkUCBRadius_def, selfNormConfidenceRadius_apply, qntkUCBDesignMatrix_def,
      qntkUCBEstimateOffset_def]
    exact hdet_r.trans (add_le_add hG₀_t hB)
  have hdet_bd := thm_regret_det harch hm hT hK hlam hmodel.noise_nonneg hS hlam_ge
    hmodel.reward_range optArm hpolicy hk.posDef.posSemidef ω
    ⟨θStarScaled, fun t a ↦ (hfeat t a).symm, hell⟩
  have hlogdet := lem_logdet_qntk harch hm hT hK hlam hk.posDef.posSemidef actions θ₀ ω
  have hβ_nn : 0 ≤ qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω := by
    rw [qntkUCBRadius_def]
    exact selfNormConfidenceRadius_nonneg nu delta_alg (by positivity) _ _
  have hE_ω' : ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤
      ((T * K : ℕ) : ℝ) * ε_conc := hE_ω
  have hreg_bd : cumulativeRegret h contexts optArm actions ω ≤
      2 * qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω *
        Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
          (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε_conc))) := by
    refine hdet_bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    gcongr
  have hlog_bd :
      Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
          (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) ≤
        quantumEffectiveDim kLim contexts lam * Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
          (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε_conc) := by
    refine hlogdet.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left hE_ω' (by positivity)
  exact ⟨hreg_bd, hE_ω', hlog_bd⟩

private lemma two_mul_sqrt_two_le_three : (2 : ℝ) * Real.sqrt 2 ≤ 3 := by
  have h8 : (2 : ℝ) * Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have h9 : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h8, h9]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- **High-probability QNTK-UCB regret bound with `δ / 2` union bound** (`thm:regret`,
`sn-article.tex:589-601, 1422-1452`): splitting `δ = δ / 2 + δ / 2` and choosing
`ε = min (λ₀ / (2TK), λ / (TK √(TK)))` achieves cumulative regret
`≤ 3 √T √(d̃_q log(1 + TK/λ) + 1) (ν √(d̃_q log(1 + TK/λ) + 1 + 2 log(2/δ)) + √λ S)`
with probability at least `1 - δ`. -/
theorem thm_regret_half_delta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S delta : ℝ} (hS : 0 < S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam) (hdelta : 0 < delta)
    (hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions θ₀ rewards lam nu (delta / 2) S)
    (optArm : Fin T → Fin K)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / (delta / 2))) 0 ≤
      (min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
        (lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))) ^ 2 *
        (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤
        min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
          (lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ))) / 2) :
    1 - delta ≤ P.real {ω | cumulativeRegret h contexts optArm actions ω ≤
      3 * Real.sqrt (T : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (2 / delta)) +
          Real.sqrt lam * S)} := by
  let ε := min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
    (lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))
  have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hsqrtTK_pos : 0 < Real.sqrt ((T * K : ℕ) : ℝ) := Real.sqrt_pos.mpr hTK_pos
  have hε_pos : 0 < ε := lt_min
    (div_pos hk.lam0_pos (mul_pos zero_lt_two hTK_pos))
    (div_pos hlam (mul_pos hTK_pos hsqrtTK_pos))
  have hε_lam0 : ((T * K : ℕ) : ℝ) * ε ≤ lam0 / 2 := by
    calc ((T * K : ℕ) : ℝ) * ε
        ≤ ((T * K : ℕ) : ℝ) * (lam0 / (2 * ((T * K : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hTK_pos.le
      _ = lam0 / 2 := by field_simp [hTK_pos.ne']
  have hsplit := regret_prob_ge_of_split harch hm hT hK hlam hmodel hlaw hcone hk hS hS_ge
    hlam_ge hε_pos hε_lam0 (half_pos hdelta) (half_pos hdelta) hpolicy optArm hscale hdet
  rw [add_halves] at hsplit
  refine hsplit.trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hreg_bd, _, hlog_bd⟩
  have hL_nn : 0 ≤ quantumEffectiveDim kLim contexts lam *
      Real.log (1 + ((T * K : ℕ) : ℝ) / lam) := by
    have hq := quantumEffectiveDim_nonneg hT hK hlam kLim contexts hk.posDef.posSemidef
    have hl := Real.log_nonneg (by linarith [div_pos hTK_pos hlam] :
      1 ≤ 1 + ((T * K : ℕ) : ℝ) / lam)
    exact mul_nonneg hq hl
  have hε_err : (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε) ≤ 1 := by
    calc (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)
        ≤ (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) *
            (lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hTK_pos.le)
            (by positivity)
      _ = 1 := by field_simp [hTK_pos.ne', hlam.ne', hsqrtTK_pos.ne']
  have hβ_bd : qntkUCBRadius arch m contexts actions θ₀ lam nu (delta / 2) S T ω ≤
      nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (2 / delta)) +
        Real.sqrt lam * S := by
    rw [qntkUCBRadius_eq arch m contexts actions θ₀ lam hmodel.noise_nonneg (delta / 2) S T ω,
      one_div_div]
    have harg : Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
          (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) +
          2 * Real.log (2 / delta) ≤
        quantumEffectiveDim kLim contexts lam * Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 +
          2 * Real.log (2 / delta) := by
      linarith
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hmodel.noise_nonneg) le_rfl
  have houter_bd : 2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
        (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε))) ≤
      3 * Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) := by
    have hL1_nn : 0 ≤ quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 := by linarith
    calc 2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)))
        ≤ 2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) := by
          gcongr
      _ = (2 * Real.sqrt 2) *
          (Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
          ring
      _ ≤ 3 * (Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) := by
          exact mul_le_mul_of_nonneg_right two_mul_sqrt_two_le_three (by positivity)
      _ = _ := by ring
  have hβ_nn : 0 ≤ qntkUCBRadius arch m contexts actions θ₀ lam nu (delta / 2) S T ω := by
    rw [qntkUCBRadius_def]
    exact selfNormConfidenceRadius_nonneg nu (delta / 2) (by positivity) _ _
  calc cumulativeRegret h contexts optArm actions ω
      ≤ (2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)))) *
          qntkUCBRadius arch m contexts actions θ₀ lam nu (delta / 2) S T ω := by
        linarith [show 2 * qntkUCBRadius arch m contexts actions θ₀ lam nu (delta / 2) S T ω *
            Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
              (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε))) =
            (2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
              (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)))) *
              qntkUCBRadius arch m contexts actions θ₀ lam nu (delta / 2) S T ω from by ring]
    _ ≤ (3 * Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) *
          (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (2 / delta)) +
            Real.sqrt lam * S) :=
        mul_le_mul houter_bd hβ_bd hβ_nn (by positivity)

/-- **Main high-probability regret bound for QNTK-UCB** (`thm:regret`, `sn-article.tex:589-601`,
`1422-1452`): using the asymmetric union bound `δ = (1 - exp(-1/16)) δ + exp(-1/16) δ` and
matrix error tolerance `‖Δ‖_F ≤ min(λ₀ / 2, (7 / 8) λ / √(TK))`, recovers the exact literal
Theorem 2 bound with `1 + 2 log(1 / δ)` and prefactor `3` at probability at least `1 - δ`. -/
theorem thm_regret {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S delta : ℝ} (hS : 0 < S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam) (hdelta : 0 < delta)
    (hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions θ₀ rewards lam nu
      (Real.exp (-1 / 16) * delta) S)
    (optArm : Fin T → Fin K)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 *
        max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / ((1 - Real.exp (-1 / 16)) * delta))) 0 ≤
      (min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
        ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))) ^ 2 *
        (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤
        min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
          ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ))) / 2) :
    1 - delta ≤ P.real {ω | cumulativeRegret h contexts optArm actions ω ≤
      3 * Real.sqrt (T : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (1 / delta)) +
          Real.sqrt lam * S)} := by
  let ε := min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
    ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))
  let delta_alg := Real.exp (-1 / 16) * delta
  let delta_conc := (1 - Real.exp (-1 / 16)) * delta
  have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hsqrtTK_pos : 0 < Real.sqrt ((T * K : ℕ) : ℝ) := Real.sqrt_pos.mpr hTK_pos
  have hε_pos : 0 < ε := lt_min
    (div_pos hk.lam0_pos (mul_pos zero_lt_two hTK_pos))
    (div_pos (mul_pos (by norm_num) hlam) (mul_pos hTK_pos hsqrtTK_pos))
  have hε_lam0 : ((T * K : ℕ) : ℝ) * ε ≤ lam0 / 2 := by
    calc ((T * K : ℕ) : ℝ) * ε
        ≤ ((T * K : ℕ) : ℝ) * (lam0 / (2 * ((T * K : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hTK_pos.le
      _ = lam0 / 2 := by field_simp [hTK_pos.ne']
  have hexp_lt : Real.exp (-1 / 16) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdelta_alg_pos : 0 < delta_alg := mul_pos (Real.exp_pos _) hdelta
  have hdelta_conc_pos : 0 < delta_conc := mul_pos (sub_pos.mpr hexp_lt) hdelta
  have hdelta_sum : delta_conc + delta_alg = delta := by
    dsimp only [delta_conc, delta_alg]; ring
  have hsplit := regret_prob_ge_of_split harch hm hT hK hlam hmodel hlaw hcone hk hS hS_ge
    hlam_ge hε_pos hε_lam0 hdelta_conc_pos hdelta_alg_pos hpolicy optArm hscale hdet
  rw [hdelta_sum] at hsplit
  refine hsplit.trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hreg_bd, _, hlog_bd⟩
  have hL_nn : 0 ≤ quantumEffectiveDim kLim contexts lam *
      Real.log (1 + ((T * K : ℕ) : ℝ) / lam) := by
    have hq := quantumEffectiveDim_nonneg hT hK hlam kLim contexts hk.posDef.posSemidef
    have hl := Real.log_nonneg (by linarith [div_pos hTK_pos hlam] :
      1 ≤ 1 + ((T * K : ℕ) : ℝ) / lam)
    exact mul_nonneg hq hl
  have hε_err : (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε) ≤ 7 / 8 := by
    calc (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)
        ≤ (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) *
            ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hTK_pos.le)
            (by positivity)
      _ = 7 / 8 := by field_simp [hTK_pos.ne', hlam.ne', hsqrtTK_pos.ne']
  have hlog_delta : 2 * Real.log (1 / delta_alg) = 1 / 8 + 2 * Real.log (1 / delta) := by
    have heq : 1 / delta_alg = Real.exp (1 / 16) * (1 / delta) := by
      dsimp only [delta_alg]
      rw [show (-1 / 16 : ℝ) = -(1 / 16 : ℝ) by ring, Real.exp_neg]
      field_simp [hdelta.ne', (Real.exp_pos (1 / 16 : ℝ)).ne']
    rw [heq, Real.log_mul (Real.exp_pos _).ne' (one_div_pos.mpr hdelta).ne', Real.log_exp]
    ring
  have hβ_bd : qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω ≤
      nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (1 / delta)) +
        Real.sqrt lam * S := by
    rw [qntkUCBRadius_eq arch m contexts actions θ₀ lam hmodel.noise_nonneg delta_alg S T ω,
      hlog_delta]
    have harg : Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
          (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) +
          (1 / 8 + 2 * Real.log (1 / delta)) ≤
        quantumEffectiveDim kLim contexts lam * Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 +
          2 * Real.log (1 / delta) := by
      linarith
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hmodel.noise_nonneg) le_rfl
  have houter_bd : 2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
        (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε))) ≤
      3 * Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) := by
    have hL1_nn : 0 ≤ quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 := by linarith
    have h78 : (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε) ≤ 1 :=
      hε_err.trans (by norm_num)
    calc 2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)))
        ≤ 2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) := by
          gcongr
      _ = (2 * Real.sqrt 2) *
          (Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
          ring
      _ ≤ 3 * (Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) := by
          exact mul_le_mul_of_nonneg_right two_mul_sqrt_two_le_three (by positivity)
      _ = _ := by ring
  have hβ_nn : 0 ≤ qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω := by
    rw [qntkUCBRadius_def]
    exact selfNormConfidenceRadius_nonneg nu delta_alg (by positivity) _ _
  calc cumulativeRegret h contexts optArm actions ω
      ≤ (2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
            (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)))) *
          qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω := by
        linarith [show 2 * qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω *
            Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
              (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε))) =
            (2 * Real.sqrt (2 * (T : ℝ) * (quantumEffectiveDim kLim contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
              (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * (((T * K : ℕ) : ℝ) * ε)))) *
              qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S T ω from by ring]
    _ ≤ (3 * Real.sqrt (T : ℝ) * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1)) *
          (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (1 / delta)) +
            Real.sqrt lam * S) :=
        mul_le_mul houter_bd hβ_bd hβ_nn (by positivity)

/-- **QNTK-UCB regret bound instantiated on `cyclicNNArchitecture`** (`thm:regret`,
`sn-article.tex:589-601, 1449-1451`): produces an explicit width threshold `M₀ > 0` independent of
the probability space `(Ω, P)`, initialization map `θ₀`, noise/reward processes, and policy
actions, above which `thm_regret` holds with probability at least `1 - δ`. -/
theorem thm_regret_cyclicNN {d T K : ℕ} (hd : 0 < d) (hT : 0 < T) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef cyclicNNLimitingQNTK contexts lam0)
    {S delta : ℝ} (hS : 0 < S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix cyclicNNLimitingQNTK contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam) (hdelta : 0 < delta) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {actions : Ω → Fin T → Fin K}
        {θ₀ : Ω → Fin ((cyclicNNArchitecture hd).numParams m) → ℝ}
        {noise rewards : ℕ → Ω → ℝ} {nu : ℝ},
        IsBanditRewardModel ℱ P (cyclicNNArchitecture hd) m contexts h actions θ₀ noise rewards nu →
        Measure.map θ₀ P = qnnInitMeasure ((cyclicNNArchitecture hd).numParams m) →
        IsQNTKUCBPolicy ℱ (cyclicNNArchitecture hd) m contexts actions θ₀ rewards lam nu
          (Real.exp (-1 / 16) * delta) S →
        ∀ optArm : Fin T → Fin K,
          1 - delta ≤ P.real {ω | cumulativeRegret h contexts optArm actions ω ≤
            3 * Real.sqrt (T : ℝ) *
              Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts lam *
                Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
              (nu * Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts lam *
                  Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (1 / delta)) +
                Real.sqrt lam * S)} := by
  let ε := min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
    ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))
  let delta_conc := (1 - Real.exp (-1 / 16)) * delta
  have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hsqrtTK_pos : 0 < Real.sqrt ((T * K : ℕ) : ℝ) := Real.sqrt_pos.mpr hTK_pos
  have hε_pos : 0 < ε := lt_min
    (div_pos hk.lam0_pos (mul_pos zero_lt_two hTK_pos))
    (div_pos (mul_pos (by norm_num) hlam) (mul_pos hTK_pos hsqrtTK_pos))
  have hdelta_conc_pos : 0 < delta_conc :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) hdelta
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := lemma_qnn_structure hd contexts hε_pos hdelta_conc_pos
  refine ⟨M₀, hM₀_pos, fun m hm {Ω} {mΩ} {ℱ} {P} _ {actions} {θ₀} {noise} {rewards} {nu}
      hmodel hlaw hpolicy optArm ↦ ?_⟩
  obtain ⟨hscale, hdet, _⟩ := hM₀ m hm
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀_pos hm
  have hscale' : 512 * ((cyclicNNArchitecture hd).depth m : ℝ) * (m : ℝ) * ((1 : ℕ) : ℝ) ^ 4 *
      ((3 : ℕ) : ℝ) ^ 4 * ((3 : ℕ) : ℝ) ^ 2 *
      max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / delta_conc)) 0 ≤
      ε ^ 2 * ((cyclicNNArchitecture hd).kernelNorm m) ^ 2 *
        ((cyclicNNArchitecture hd).outputNorm m) ^ 4 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hscale
  exact thm_regret (isValidQNNArchitecture_cyclicNNArchitecture hd) hm_pos hT hK hlam
    hmodel hlaw (hasCircuitLightConeBounds_cyclicNNArchitecture hd) hk hS hS_ge hlam_ge hdelta
    hpolicy optArm hscale' fun i j ↦ hdet (contexts i.1 i.2) (contexts j.1 j.2)

end RegretTheorems

end Papers.arxiv_2601_02870

end
