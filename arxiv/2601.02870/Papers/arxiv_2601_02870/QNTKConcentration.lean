module

public import Papers.arxiv_2601_02870.Defs

import PaperLib.LinearAlgebra.QuantumInformation.CyclicNNCircuit
import PaperLib.LinearAlgebra.QuantumInformation.QuantumTangentKernel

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
# QNTK Concentration, Matrix Error Bounds, and Cyclic NN Instantiation

Formalizes the quantum neural tangent kernel (QNTK) concentration theory, repairs, sharpness
counterexamples, and finite-width architecture instantiation for
*Quantum-Enhanced Neural Contextual Bandit Algorithms* (`arXiv:2601.02870v1`).

## Main declarations

- `thm_cvgQNTK_nonasymptotic`, `thm_cvgQNTK_asymptotic`: non-asymptotic McDiarmid tail bound
  (explicit constant `1 / 128`, two-sided prefactor `2`) and asymptotic convergence in probability
  of the empirical QNTK to the analytic QNTK (`thm:cvgQNTK`).
- `thm_cvgQNTK_unit_prefactor_counterexample`, `thm_cvgQNTK_unbounded_kernelNorm_counterexample`:
  witnesses establishing necessity of the two-sided prefactor `2` for general independent parameter
  distributions and of the uniform lower bound `0 < c_K ≤ |N_K(m)|` under light-cone scaling.
- `lemma_a1_of_architecture`, `lemma_a1`: simultaneous entrywise concentration of the empirical
  QNTK Gram matrix around the limiting QNTK (`lemma:a1`), instantiated on `cyclicNNArchitecture`.
- `lemma_conc_mtx_error_entrywise`, `lemma_conc_mtx_error`, `lemma_conc_mtx_error_div`,
  `lemma_conc_mtx_error_of_limit`: simultaneous entrywise and Frobenius-norm matrix concentration
  under the repaired scaling hypothesis (`512`, `log (2 * (TK)^2 / δ)`) and uniform deterministic
  analytic-to-limiting error `≤ ε / 2` (`lemma:conc_mtx_error`).
- `lemma_qnn_structure`: cyclic nearest-neighbor instantiation achieving the scaling,
  deterministic error, and Frobenius concentration bounds (`lemma:qnn_structure`).

## Source correspondence

- `sn-article.tex` (`\label{thm:cvgQNTK}`, lines 368–377;
  `\label{lemma:a1}`, lines 1034–1060; `\label{lemma:conc_mtx_error}`, lines 1066–1097;
  `\label{lemma:qnn_structure}`, lines 1101–1107).

## Proof repairs

- `lemma:conc_mtx_error` (`sn-article.tex:1066-1097`): the non-asymptotic scaling inequality
  tracks the split deviation `(ε / 2)^2 / 128 = ε^2 / 512` and two-sided factor `2` inside
  `max (Real.log (2 * (TK)^2 / δ)) 0`.
- `lemma:qnn_structure` (`sn-article.tex:1101-1107`): the width threshold `M₀` accounts for both
  the stochastic concentration term `ε⁻² log(2(TK)²/δ)` and the deterministic bias term `d / ε`.

## Formalization Notes

- `thm:cvgQNTK` (`sn-article.tex:368-377`): the non-asymptotic bound omits the two-sided
  exponential prefactor `2` (refuted for general independent parameters by
  `thm_cvgQNTK_unit_prefactor_counterexample`), and the asymptotic convergence claim omits a uniform
  positive lower bound `0 < c_K ≤ |N_K(m)|` (refuted by
  `thm_cvgQNTK_unbounded_kernelNorm_counterexample`).
-/

public section

namespace Papers.arxiv_2601_02870

open Filter MeasureTheory ProbabilityTheory QuantumInformation Set Topology
open scoped BigOperators Matrix.Norms.Frobenius

section Helpers

private lemma qnnAnalyticKernel_eq_analyticQNTKOf {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    qnnAnalyticKernel arch m x x' =
      analyticQNTKOf (fun _ ↦ TauCeti.Probability.uniformMeasure 0 Real.pi)
        (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
        (arch.circuit m x) (arch.circuit m x') (arch.obs m) := by
  rw [qnnAnalyticKernel_def, analyticQNTK_def, qnnInitMeasure_def, ← analyticQNTKOf_def]

private lemma empiricalQNTK_abs_scale_eq {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    empiricalQNTK |N| |N_K| ψ₀ circuit₁ circuit₂ O θ =
      (if 0 ≤ N_K then (1 : ℝ) else -1) *
        empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ := by
  rw [empiricalQNTK_eq_sum, empiricalQNTK_eq_sum]
  have hterm : ∀ i : Fin p,
      qnnPartialDeriv |N| ψ₀ circuit₁ O θ i * qnnPartialDeriv |N| ψ₀ circuit₂ O θ i =
        qnnPartialDeriv N ψ₀ circuit₁ O θ i * qnnPartialDeriv N ψ₀ circuit₂ O θ i := by
    intro i
    simp only [qnnPartialDeriv_apply]
    have hsq : |N| * |N| = N * N := by rw [← sq, sq_abs, sq]
    calc ((1 / |N|) * ∑ k : Fin κ, deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₁ (O k)
            (Function.update θ i t)) (θ i)) *
          ((1 / |N|) * ∑ k : Fin κ, deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₂ (O k)
            (Function.update θ i t)) (θ i))
        = (1 / (|N| * |N|)) * ((∑ k : Fin κ, deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₁
            (O k) (Function.update θ i t)) (θ i)) *
          (∑ k : Fin κ, deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₂ (O k)
            (Function.update θ i t)) (θ i))) := by ring
      _ = (1 / (N * N)) * _ := by rw [hsq]
      _ = _ := by ring
  simp_rw [hterm]
  by_cases hNK : 0 ≤ N_K
  · simp [hNK, abs_of_nonneg hNK]
  · simp [hNK, abs_of_neg (lt_of_not_ge hNK)]

private lemma measurableSet_entrywise_qnnEmpiricalKernel_sub_le {d T K : ℕ}
    (arch : QNNArchitecture d) (harch : IsValidQNNArchitecture arch) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    MeasurableSet {θ : Fin (arch.numParams m) → ℝ |
      ∀ i j : Fin T × Fin K,
        |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
          kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε} := by
  have heq : {θ : Fin (arch.numParams m) → ℝ | ∀ i j : Fin T × Fin K,
        |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
          kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε} =
      ⋂ p : (Fin T × Fin K) × (Fin T × Fin K),
        {θ | |qnnEmpiricalKernel arch m (contexts p.1.1 p.1.2) (contexts p.2.1 p.2.2) θ -
          kLim (contexts p.1.1 p.1.2) (contexts p.2.1 p.2.2)| ≤ ε} := by
    ext θ; simp [Prod.forall]
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  have hcont : Continuous fun θ : Fin (arch.numParams m) → ℝ ↦
      |qnnEmpiricalKernel arch m (contexts p.1.1 p.1.2) (contexts p.2.1 p.2.2) θ -
        kLim (contexts p.1.1 p.1.2) (contexts p.2.1 p.2.2)| := by
    simp_rw [qnnEmpiricalKernel_def]
    exact ((continuous_empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
      (arch.circuit m (contexts p.1.1 p.1.2)) (arch.circuit m (contexts p.2.1 p.2.2))
      (harch.obs_symmetric m)).sub continuous_const).abs
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma entrywise_prob_ge_of_pairwise_tail {d T K : ℕ} (arch : QNNArchitecture d)
    (harch : IsValidQNNArchitecture arch) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ε δ : ℝ} (_hε : 0 < ε) (_hδ : 0 < δ)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2)
    (hstoc : 0 < T → 0 < K → ∀ i j : Fin T × Fin K,
      (qnnInitMeasure (arch.numParams m)).real {θ | ε / 2 ≤
          |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
            qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2)|} ≤
        δ / ((T * K : ℕ) : ℝ) ^ 2) :
    1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
      {θ | ∀ i j : Fin T × Fin K,
        |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
          kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε} := by
  let Good : Set (Fin (arch.numParams m) → ℝ) := {θ | ∀ i j : Fin T × Fin K,
    |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
      kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε}
  by_cases hTK : T = 0 ∨ K = 0
  · have : IsEmpty (Fin T × Fin K) := by
      rcases hTK with rfl | rfl <;> infer_instance
    have huniv : Good = Set.univ := by ext θ; simp [Good]
    change 1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real Good
    rw [huniv, probReal_univ]
    linarith
  · push Not at hTK
    obtain ⟨hT_ne, hK_ne⟩ := hTK
    have hT_pos : 0 < T := Nat.pos_of_ne_zero hT_ne
    have hK_pos : 0 < K := Nat.pos_of_ne_zero hK_ne
    have hstoc' := hstoc hT_pos hK_pos
    let Bad : (Fin T × Fin K) × (Fin T × Fin K) → Set (Fin (arch.numParams m) → ℝ) := fun p ↦
      {θ | ε / 2 ≤ |qnnEmpiricalKernel arch m (contexts p.1.1 p.1.2) (contexts p.2.1 p.2.2) θ -
        qnnAnalyticKernel arch m (contexts p.1.1 p.1.2) (contexts p.2.1 p.2.2)|}
    have hsub : Goodᶜ ⊆
        ⋃ p ∈ (Finset.univ : Finset ((Fin T × Fin K) × (Fin T × Fin K))), Bad p := by
      intro θ hθ
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hθ
      obtain ⟨i, j, hij⟩ := hθ
      refine Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      have htri :
          |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
              kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤
            |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
              qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2)| +
            |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
              kLim (contexts i.1 i.2) (contexts j.1 j.2)| := by
        simpa using abs_sub_le
          (qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ)
          (qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2))
          (kLim (contexts i.1 i.2) (contexts j.1 j.2))
      have hd := hdet i j
      change ε / 2 ≤ _
      linarith
    have hbad_le : (qnnInitMeasure (arch.numParams m)).real Goodᶜ ≤ δ := by
      calc (qnnInitMeasure (arch.numParams m)).real Goodᶜ
          ≤ (qnnInitMeasure (arch.numParams m)).real
              (⋃ p ∈ (Finset.univ : Finset ((Fin T × Fin K) × (Fin T × Fin K))), Bad p) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ p ∈ (Finset.univ : Finset ((Fin T × Fin K) × (Fin T × Fin K))),
              (qnnInitMeasure (arch.numParams m)).real (Bad p) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ (Finset.univ : Finset ((Fin T × Fin K) × (Fin T × Fin K))),
              δ / ((T * K : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ hstoc' p.1 p.2
        _ = ((T * K : ℕ) : ℝ) ^ 2 * (δ / ((T * K : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ = δ := by
            have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) ^ 2 := by positivity
            field_simp [hTK_pos.ne']
    have hmeas : MeasurableSet Good :=
      measurableSet_entrywise_qnnEmpiricalKernel_sub_le arch harch m contexts kLim ε
    have hcompl : (qnnInitMeasure (arch.numParams m)).real Goodᶜ =
        1 - (qnnInitMeasure (arch.numParams m)).real Good := probReal_compl_eq_one_sub hmeas
    change 1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real Good
    linarith

private lemma frobenius_norm_gram_sub_le_of_entrywise {d T K : ℕ}
    (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : Fin (arch.numParams m) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hent : ∀ i j : Fin T × Fin K,
      |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε) :
    ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ ≤
      ((T * K : ℕ) : ℝ) * ε := by
  let A : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ :=
    qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts
  change ‖A‖ ≤ ((T * K : ℕ) : ℝ) * ε
  rw [Matrix.frobenius_norm_def]
  have hsum_le : ∑ i : Fin T × Fin K, ∑ j : Fin T × Fin K, ‖A i j‖ ^ (2 : ℝ) ≤
      (((T * K : ℕ) : ℝ) * ε) ^ (2 : ℝ) := by
    calc ∑ i : Fin T × Fin K, ∑ j : Fin T × Fin K, ‖A i j‖ ^ (2 : ℝ)
        ≤ ∑ _i : Fin T × Fin K, ∑ _j : Fin T × Fin K, ε ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hij : ‖A i j‖ ≤ ε := by
            simpa only [A, Matrix.sub_apply, qnnEmpiricalGram_def, kernelGramMatrix_apply,
              Real.norm_eq_abs] using hent i j
          rw [Real.rpow_two, Real.rpow_two]
          exact pow_le_pow_left₀ (norm_nonneg _) hij 2
      _ = (((T * K : ℕ) : ℝ) * ε) ^ (2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Real.rpow_two]
          push_cast; ring
  calc (∑ i : Fin T × Fin K, ∑ j : Fin T × Fin K, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((((T * K : ℕ) : ℝ) * ε) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) hsum_le (by positivity)
    _ = ((T * K : ℕ) : ℝ) * ε := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ ((T * K : ℕ) : ℝ) * ε)]
        norm_num

private lemma exists_scaling_threshold_of_limit {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hscaling : HasLightConeScaling arch M_cone N_cone)
    (hNK : HasUniformKernelNormLowerBound arch)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlim : HasLimitingQNTK arch X kLim)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (hctx : ∀ t a, contexts t a ∈ X) {ε δ : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
        ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 ∧
      (∀ i j : Fin T × Fin K,
        |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
          kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2) := by
  have hNK' : ∃ c_K : ℝ, 0 < c_K ∧ ∀ m : ℕ, 0 < m → c_K ≤ |arch.kernelNorm m| := hNK
  obtain ⟨c_K, hc_K, hNK_lb⟩ := hNK'
  let Llog : ℝ := max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0
  let thresh : ℝ := ε ^ 2 * c_K ^ 2 / (512 * ((C_use : ℝ) ^ 4 + 1) * (Llog + 1))
  have hthresh_pos : 0 < thresh := by positivity
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hscaling thresh hthresh_pos
  obtain ⟨M₂, hM₂⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨max 1 (max M₁ M₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hm)
  have hm₁ : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm₂ : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hN_pos : 0 < arch.outputNorm m := harch.outputNorm_pos m hm_pos
  have hNK_sq : c_K ^ 2 ≤ (arch.kernelNorm m) ^ 2 := by
    rw [← sq_abs (arch.kernelNorm m)]
    exact pow_le_pow_left₀ hc_K.le (hNK_lb m hm_pos) 2
  have hr_nonneg : 0 ≤ ((arch.depth m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 *
      (N_cone m : ℝ) ^ 2) / (arch.outputNorm m) ^ 4 := by positivity
  have hr_lt : ((arch.depth m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 *
      (N_cone m : ℝ) ^ 2) / (arch.outputNorm m) ^ 4 < thresh := by
    have hdist := hM₁ m hm₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hr_nonneg] at hdist
  have hmul_out : (arch.depth m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2 ≤
      thresh * (arch.outputNorm m) ^ 4 := by
    exact (div_lt_iff₀ (pow_pos hN_pos 4)).mp hr_lt |>.le
  have hcoef_le : 512 * (C_use : ℝ) ^ 4 * Llog ≤
      512 * ((C_use : ℝ) ^ 4 + 1) * (Llog + 1) := by
    have hL : 0 ≤ Llog := le_max_right _ _
    gcongr <;> linarith
  have hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
      (N_cone m : ℝ) ^ 2 * Llog ≤ ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 := by
    calc 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2 * Llog
        = (512 * (C_use : ℝ) ^ 4 * Llog) *
            ((arch.depth m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) := by ring
      _ ≤ (512 * ((C_use : ℝ) ^ 4 + 1) * (Llog + 1)) * (thresh * (arch.outputNorm m) ^ 4) := by
          exact mul_le_mul hcoef_le hmul_out (by positivity) (by positivity)
      _ = ε ^ 2 * c_K ^ 2 * (arch.outputNorm m) ^ 4 := by
          dsimp only [thresh]
          have hden1 : (C_use : ℝ) ^ 4 + 1 ≠ 0 := by positivity
          have hden2 : Llog + 1 ≠ 0 := by positivity
          field_simp [hden1, hden2]
      _ ≤ ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 := by
          gcongr
  refine ⟨hscale, fun i j ↦ ?_⟩
  exact hM₂ m hm₂ (contexts i.1 i.2) (hctx i.1 i.2) (contexts j.1 j.2) (hctx j.1 j.2)

end Helpers

section TheoremCvgQNTK

/-- **Non-asymptotic McDiarmid QNTK concentration** (`thm:cvgQNTK`, `sn-article.tex:368-377`):
for any valid QNN architecture with parameter-count and causal light-cone bounds, the empirical
QNTK concentrates around the analytic QNTK with two-sided prefactor `2` and universal exponent
constant `1 / 128`. -/
theorem thm_cvgQNTK_nonasymptotic {d : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    (qnnInitMeasure (arch.numParams m)).real
        {θ | ε ≤ |qnnEmpiricalKernel arch m x x' θ - qnnAnalyticKernel arch m x x'|} ≤
      2 * Real.exp (-((1 / 128 : ℝ) * ε ^ 2 * (arch.kernelNorm m) ^ 2 *
          (arch.outputNorm m) ^ 4 /
        ((arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2))) := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  have hact : (Finset.univ.filter fun i : Fin (arch.numParams m) ↦
      (circuitFutureLightCone (arch.circuit m x) (arch.obsSupp m) i).Nonempty ∨
      (circuitFutureLightCone (arch.circuit m x') (arch.obsSupp m) i).Nonempty).card ≤
      arch.depth m * m :=
    (Finset.card_filter_le _ _).trans (by simpa using hcone.numParams_le m)
  have hbound := measureReal_abs_empiricalQNTK_sub_analyticQNTKOf_ge_le
    (fun _ : Fin (arch.numParams m) ↦ TauCeti.Probability.uniformMeasure 0 Real.pi)
    (arch.outputNorm m) (arch.kernelNorm m) (harch.initState_normalized m)
    (arch.circuit m x) (arch.circuit m x') (arch.obsSupp m)
    (harch.obs_supported m) (harch.obs_symmetric m) (harch.obs_norm_le m)
    (hcone.paramCount_le m x) (hcone.paramCount_le m x')
    (hcone.pastLightCone_le m x) (hcone.pastLightCone_le m x')
    (hcone.futureLightCone_le m x) (hcone.futureLightCone_le m x') hact hε
  simp_rw [qnnEmpiricalKernel_def, qnnAnalyticKernel_eq_analyticQNTKOf, qnnInitMeasure_def]
  simpa only [Nat.cast_mul] using hbound

/-- **Asymptotic convergence in probability of the empirical QNTK** (`thm:cvgQNTK`,
`sn-article.tex:368-377`): under light-cone scaling and a uniform positive lower bound on
`|kernelNorm m|`, `qnnEmpiricalKernel` converges in probability to `qnnAnalyticKernel` as
`m → ∞`. -/
theorem thm_cvgQNTK_asymptotic {d : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    (hNK : HasUniformKernelNormLowerBound arch)
    (hscaling : HasLightConeScaling arch M_cone N_cone)
    (x x' : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ (qnnInitMeasure (arch.numParams m)).real
        {θ | ε ≤ |qnnEmpiricalKernel arch m x x' θ - qnnAnalyticKernel arch m x x'|})
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  have hNK' : ∃ c_K : ℝ, 0 < c_K ∧ ∀ m : ℕ, 0 < m → c_K ≤ |arch.kernelNorm m| := hNK
  obtain ⟨c_K, hc_K, hNK_lb⟩ := hNK'
  let N_K' : ℕ → ℝ := fun m ↦ if 0 < m then arch.kernelNorm m else c_K
  have hNK_all : ∀ m : ℕ, c_K ≤ |N_K' m| := fun m ↦ by
    dsimp only [N_K']
    split_ifs with hm
    · exact hNK_lb m hm
    · rw [abs_of_pos hc_K]
  have htend := tendsto_measureReal_abs_empiricalQNTK_sub_analyticQNTK_zero
    (p := arch.numParams) (κ := arch.numObs) (L := arch.depth)
    (M_cone := M_cone) (N_cone := N_cone)
    (μ := fun _ _ ↦ TauCeti.Probability.uniformMeasure 0 Real.pi)
    (N := arch.outputNorm) (N_K := N_K') (ψ₀ := arch.initState) harch.initState_normalized
    (fun m ↦ arch.circuit m x) (fun m ↦ arch.circuit m x') arch.obsSupp (O := arch.obs)
    harch.obs_supported harch.obs_symmetric harch.obs_norm_le
    (fun m ↦ hcone.paramCount_le m x) (fun m ↦ hcone.paramCount_le m x')
    (fun m ↦ hcone.pastLightCone_le m x) (fun m ↦ hcone.pastLightCone_le m x')
    (fun m ↦ hcone.futureLightCone_le m x) (fun m ↦ hcone.futureLightCone_le m x')
    hcone.numParams_le hc_K hNK_all hscaling hε
  have hev : (fun m : ℕ ↦ (qnnInitMeasure (arch.numParams m)).real
        {θ | ε ≤ |qnnEmpiricalKernel arch m x x' θ - qnnAnalyticKernel arch m x x'|})
      =ᶠ[atTop] fun m : ℕ ↦ (Measure.pi fun _ : Fin (arch.numParams m) ↦
          TauCeti.Probability.uniformMeasure 0 Real.pi).real
        {θ | ε ≤ |empiricalQNTK (arch.outputNorm m) (N_K' m) (arch.initState m)
            (arch.circuit m x) (arch.circuit m x') (arch.obs m) θ -
          analyticQNTKOf (fun _ ↦ TauCeti.Probability.uniformMeasure 0 Real.pi)
            (arch.outputNorm m) (N_K' m) (arch.initState m)
            (arch.circuit m x) (arch.circuit m x') (arch.obs m)|} := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : 0 < m := hm
    have hNK_eq : N_K' m = arch.kernelNorm m := by simp [N_K', hm_pos]
    simp_rw [qnnEmpiricalKernel_def, qnnAnalyticKernel_eq_analyticQNTKOf, qnnInitMeasure_def,
      hNK_eq]
  exact htend.congr' hev.symm

/-- **Counterexample to unit exponential prefactor** (`thm:cvgQNTK`, `sn-article.tex:373`):
for general independent parameter distributions, a valid 1-qubit architecture satisfying
`HasCircuitLightConeBounds` (`C_use = M_cone = N_cone = 1`), `HasLightConeScaling`, and
`HasUniformKernelNormLowerBound` satisfies `P(|K̂ - E[K̂]| > ε) = 1 > exp(-c * ε^2 * ...)` for
every `ε ∈ (0, 2)` and every `c > 0`, refuting the literal strict-tail unit-prefactor inequality. -/
theorem thm_cvgQNTK_unit_prefactor_counterexample :
    ∃ (arch : QNNArchitecture 1) (μ : Fin (arch.numParams 1) → Measure ℝ)
      (_ : ∀ i, IsProbabilityMeasure (μ i)) (x : EuclideanSpace ℝ (Fin 1)),
      arch.numParams 1 = 1 ∧ arch.depth 1 = 1 ∧
      IsValidQNNArchitecture arch ∧
      HasCircuitLightConeBounds arch 1 (fun _ ↦ 1) (fun _ ↦ 1) ∧
      HasLightConeScaling arch (fun _ ↦ 1) (fun _ ↦ 1) ∧
      HasUniformKernelNormLowerBound arch ∧
      (∫ θ, qnnEmpiricalKernel arch 1 x x θ ∂Measure.pi μ) = 2 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 2,
        (Measure.pi μ).real {θ | ε < |qnnEmpiricalKernel arch 1 x x θ -
            ∫ θ', qnnEmpiricalKernel arch 1 x x θ' ∂Measure.pi μ|} = 1 ∧
        ∀ c : ℝ, 0 < c →
          Real.exp (-(c * ε ^ 2 * (arch.kernelNorm 1) ^ 2 * (arch.outputNorm 1) ^ 4 /
            ((arch.depth 1 : ℝ) * (1 : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2))) <
          (Measure.pi μ).real {θ | ε < |qnnEmpiricalKernel arch 1 x x θ -
            ∫ θ', qnnEmpiricalKernel arch 1 x x θ' ∂Measure.pi μ|} := by
  obtain ⟨μ, hμ, ψ₀, circuit, obsSupp, O, hψ₀, hOsupp, hOsymm, hOnorm, hcnt, hN, hM,
    han, hprob, _⟩ := exists_discrete_empiricalQNTK_violating_unit_exp_prefactor
  let arch : QNNArchitecture 1 :=
    { numParams := id
      depth := fun _ ↦ 1
      numObs := fun _ ↦ 1
      initState := fun m ↦ if hm : m = 1 then hm ▸ ψ₀ else ket fun _ ↦ false
      circuit := fun m _ ↦ if hm : m = 1 then hm ▸ circuit else []
      obs := fun m ↦ if hm : m = 1 then hm ▸ O else fun _ ↦ LinearMap.id
      obsSupp := fun m ↦ if hm : m = 1 then hm ▸ obsSupp else fun _ ↦ ∅
      outputNorm := fun m ↦ (m : ℝ)
      kernelNorm := fun _ ↦ 1 }
  have harch : IsValidQNNArchitecture arch :=
    { initState_normalized := fun m ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hψ₀
        · exact (isValidQNNArchitecture_cyclicNNArchitecture (d := 1)
            zero_lt_one).initState_normalized m
      obs_supported := fun m k ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hOsupp k
        · exact hasQubitSupport_id ∅
      obs_symmetric := fun m k ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hOsymm k
        · intro ψ φ; rfl
      obs_norm_le := fun m k ψ ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hOnorm k ψ
        · simp
      outputNorm_pos := fun m hm ↦ Nat.cast_pos.mpr hm
      kernelNorm_pos := fun _ _ ↦ zero_lt_one }
  have hcone : HasCircuitLightConeBounds arch 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { paramCount_le := fun m _ i ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hcnt i
        · simp
      pastLightCone_le := fun m _ k ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hN k
        · simp
      futureLightCone_le := fun m _ i ↦ by
        dsimp only [arch]; split_ifs with hm
        · subst hm; exact hM i
        · simp [circuitFutureLightCone_def]
      numParams_le := fun m ↦ by simp [arch] }
  have hscale : HasLightConeScaling arch (fun _ ↦ 1) (fun _ ↦ 1) := by
    have hev : (fun m : ℕ ↦ ((arch.depth m : ℝ) * (m : ℝ) * ((1 : ℕ) : ℝ) ^ 4 *
          ((1 : ℕ) : ℝ) ^ 2) / (arch.outputNorm m) ^ 4) =ᶠ[atTop]
        fun m : ℕ ↦ ((m : ℝ) ^ 3)⁻¹ := by
      refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      dsimp only [arch]
      simp only [Nat.cast_one]
      field_simp [hm_pos.ne']
    have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))).comp
        tendsto_natCast_atTop_atTop
    rw [hasLightConeScaling_iff]
    exact htend.congr' hev.symm
  have hNK_lb : HasUniformKernelNormLowerBound arch :=
    ⟨1, zero_lt_one, fun _ _ ↦ by simp [arch]⟩
  have heq_emp : ∀ θ : Fin 1 → ℝ,
      qnnEmpiricalKernel arch 1 0 0 θ = empiricalQNTK 1 1 ψ₀ circuit circuit O θ :=
    fun θ ↦ by
    rw [qnnEmpiricalKernel_def]
    dsimp only [arch]
    simp only [↓reduceDIte, Nat.cast_one]
  have heq_int :
      (∫ θ : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ ∂Measure.pi μ) =
        analyticQNTKOf μ 1 1 ψ₀ circuit circuit O := by
    simp_rw [heq_emp]
    rw [← analyticQNTKOf_def]
  have heq_set :
      {θ : Fin 1 → ℝ | (2 : ℝ) ≤ |qnnEmpiricalKernel arch 1 0 0 θ -
          ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|} =
        {θ : Fin 1 → ℝ | (2 : ℝ) ≤ |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
          analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    rw [heq_emp θ, heq_int]
  refine ⟨arch, μ, hμ, 0, rfl, rfl, harch, hcone, hscale, hNK_lb, ?_, ?_⟩
  · change (∫ θ : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ ∂Measure.pi μ) = 2
    rw [heq_int, han]
  · intro ε hε
    have hprob_gt : (Measure.pi μ).real {θ : Fin 1 → ℝ | ε < |qnnEmpiricalKernel arch 1 0 0 θ -
          ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|} = 1 := by
      have hsub : {θ : Fin 1 → ℝ | (2 : ℝ) ≤ |qnnEmpiricalKernel arch 1 0 0 θ -
            ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|} ⊆
          {θ : Fin 1 → ℝ | ε < |qnnEmpiricalKernel arch 1 0 0 θ -
            ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|} :=
        fun θ hθ ↦ lt_of_lt_of_le hε.2 hθ
      have h1 : (1 : ℝ) ≤ (Measure.pi μ).real {θ : Fin 1 → ℝ | ε <
          |qnnEmpiricalKernel arch 1 0 0 θ -
            ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|} := by
        calc (1 : ℝ) = (Measure.pi μ).real {θ : Fin 1 → ℝ | (2 : ℝ) ≤
              |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
                analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|} := hprob.symm
          _ = (Measure.pi μ).real {θ : Fin 1 → ℝ | (2 : ℝ) ≤ |qnnEmpiricalKernel arch 1 0 0 θ -
              ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|} := by
              rw [heq_set]
          _ ≤ _ := measureReal_mono hsub
      exact le_antisymm measureReal_le_one h1
    refine ⟨hprob_gt, fun c hc ↦ ?_⟩
    change Real.exp (-(c * ε ^ 2 * (arch.kernelNorm 1) ^ 2 * (arch.outputNorm 1) ^ 4 /
        ((arch.depth 1 : ℝ) * (1 : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2))) <
      (Measure.pi μ).real {θ : Fin 1 → ℝ | ε < |qnnEmpiricalKernel arch 1 0 0 θ -
        ∫ θ' : Fin 1 → ℝ, qnnEmpiricalKernel arch 1 0 0 θ' ∂Measure.pi μ|}
    rw [hprob_gt, Real.exp_lt_one_iff]
    have hpos : 0 < c * ε ^ 2 * (arch.kernelNorm 1) ^ 2 * (arch.outputNorm 1) ^ 4 /
        ((arch.depth 1 : ℝ) * (1 : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) := by
      have hε_pos : 0 < ε := hε.1
      dsimp only [arch]
      positivity
    linarith

/-- **Counterexample to convergence without uniform `kernelNorm` lower bound** (`thm:cvgQNTK`,
`sn-article.tex:369-373, 381`): light-cone scaling `HasLightConeScaling` alone does not imply
convergence in probability of `qnnEmpiricalKernel` to `qnnAnalyticKernel` when
`kernelNorm m → 0`. -/
theorem thm_cvgQNTK_unbounded_kernelNorm_counterexample :
    ∃ (arch : QNNArchitecture 1) (x : EuclideanSpace ℝ (Fin 1)),
      IsValidQNNArchitecture arch ∧
      HasCircuitLightConeBounds arch 1 (fun _ ↦ 1) (fun _ ↦ 1) ∧
      HasLightConeScaling arch (fun _ ↦ 1) (fun _ ↦ 1) ∧
      Tendsto arch.kernelNorm atTop (𝓝 0) ∧
      ¬ HasUniformKernelNormLowerBound arch ∧
      (∀ m : ℕ, 1 ≤ m →
        (1 / 16 : ℝ) ≤ (qnnInitMeasure (arch.numParams m)).real
          {θ | (1 : ℝ) ≤ |qnnEmpiricalKernel arch m x x θ - qnnAnalyticKernel arch m x x|}) ∧
      ¬ Tendsto (fun m : ℕ ↦ (qnnInitMeasure (arch.numParams m)).real
          {θ | (1 : ℝ) ≤ |qnnEmpiricalKernel arch m x x θ - qnnAnalyticKernel arch m x x|})
        atTop (𝓝 0) := by
  obtain ⟨N, N_K, ψ₀, circuit, obsSupp, O, hψ₀, hOsupp, hOsymm, hOnorm, hcnt, hN, hM,
    hscaling, hNK_zero, hprob, hnot⟩ :=
      exists_unbounded_empiricalQNTK_failing_convergence_of_inv_norm
  have hnonzero : ∀ m : ℕ, 1 ≤ m → N m ≠ 0 ∧ N_K m ≠ 0 := by
    intro m hm
    have hp := hprob m hm
    have hfalse_zero : ∀ {a b : ℝ},
        (1 / 16 : ℝ) ≤ (qnnInitMeasure m).real
          {θ | (1 : ℝ) ≤ |empiricalQNTK a b (ψ₀ m) (circuit m) (circuit m) (O m) θ -
            analyticQNTK a b (ψ₀ m) (circuit m) (circuit m) (O m)|} →
        (∀ θ, empiricalQNTK a b (ψ₀ m) (circuit m) (circuit m) (O m) θ = 0) → False := by
      intro a b hp_ab hab
      have han : analyticQNTK a b (ψ₀ m) (circuit m) (circuit m) (O m) = 0 := by
        simp_rw [analyticQNTK_def, hab, integral_zero]
      have hset : {θ | (1 : ℝ) ≤ |empiricalQNTK a b (ψ₀ m) (circuit m) (circuit m) (O m) θ -
          analyticQNTK a b (ψ₀ m) (circuit m) (circuit m) (O m)|} = ∅ := by
        ext θ; simp [hab, han]
      rw [hset, measureReal_empty] at hp_ab
      linarith
    constructor
    · intro hN0
      refine hfalse_zero hp fun θ ↦ ?_
      rw [empiricalQNTK_eq_sum]
      simp [qnnPartialDeriv_apply, hN0]
    · intro hNK0
      refine hfalse_zero hp fun θ ↦ ?_
      rw [empiricalQNTK_eq_sum]
      simp [hNK0]
  let arch : QNNArchitecture 1 :=
    { numParams := id
      depth := fun _ ↦ 1
      numObs := id
      initState := ψ₀
      circuit := fun m _ ↦ circuit m
      obs := O
      obsSupp := obsSupp
      outputNorm := fun m ↦ |N m|
      kernelNorm := fun m ↦ |N_K m| }
  have harch : IsValidQNNArchitecture arch :=
    { initState_normalized := hψ₀
      obs_supported := hOsupp
      obs_symmetric := hOsymm
      obs_norm_le := hOnorm
      outputNorm_pos := fun m hm ↦ abs_pos.mpr (hnonzero m hm).1
      kernelNorm_pos := fun m hm ↦ abs_pos.mpr (hnonzero m hm).2 }
  have hcone : HasCircuitLightConeBounds arch 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { paramCount_le := fun m _ i ↦ hcnt m i
      pastLightCone_le := fun m _ k ↦ hN m k
      futureLightCone_le := fun m _ i ↦ hM m i
      numParams_le := fun m ↦ by simp [arch] }
  have hscale_arch : HasLightConeScaling arch (fun _ ↦ 1) (fun _ ↦ 1) := by
    have heq : (fun m : ℕ ↦ ((arch.depth m : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) /
          (arch.outputNorm m) ^ 4) =
        fun m : ℕ ↦ ((1 : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) / (N m) ^ 4 := by
      funext m
      have h4 : |N m| ^ 4 = (N m) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
      simp [arch, h4]
    rw [hasLightConeScaling_iff]
    simpa only [Nat.cast_one, heq] using hscaling
  have hker_zero : Tendsto arch.kernelNorm atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hNK_zero
  have hnot_lb : ¬ HasUniformKernelNormLowerBound arch := by
    intro hlb
    have hlb' : ∃ c_K : ℝ, 0 < c_K ∧ ∀ m : ℕ, 0 < m → c_K ≤ |arch.kernelNorm m| := hlb
    obtain ⟨c_K, hc_K, hlb''⟩ := hlb'
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hker_zero (c_K / 2) (half_pos hc_K)
    have h1 := hM (max M 1) (le_max_left M 1)
    have h2 := hlb'' (max M 1) (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h1
    dsimp only [arch] at h2
    rw [abs_abs] at h2
    linarith
  have heq_abs : ∀ m θ,
      |qnnEmpiricalKernel arch m 0 0 θ - qnnAnalyticKernel arch m 0 0| =
        |empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ -
          analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m)| := by
    intro m θ
    let s : ℝ := if 0 ≤ N_K m then 1 else -1
    have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hemp : qnnEmpiricalKernel arch m 0 0 θ =
        s * empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ := by
      rw [qnnEmpiricalKernel_def]
      exact empiricalQNTK_abs_scale_eq (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ
    have hana : qnnAnalyticKernel arch m 0 0 =
        s * analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) := by
      rw [qnnAnalyticKernel_def, analyticQNTK_def, analyticQNTK_def]
      change (∫ θ' : Fin m → ℝ, empiricalQNTK |N m| |N_K m| (ψ₀ m) (circuit m) (circuit m)
          (O m) θ' ∂qnnInitMeasure m) =
        s * ∫ θ' : Fin m → ℝ, empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m)
          (O m) θ' ∂qnnInitMeasure m
      simp_rw [empiricalQNTK_abs_scale_eq (N m) (N_K m), integral_const_mul]
      rfl
    rw [hemp, hana, ← mul_sub, abs_mul, hs_abs, one_mul]
  refine ⟨arch, 0, harch, hcone, hscale_arch, hker_zero, hnot_lb, ?_, ?_⟩
  · intro m hm
    simpa only [heq_abs, arch, id_eq] using hprob m hm
  · simpa only [heq_abs, arch, id_eq] using hnot

end TheoremCvgQNTK

section LemmaConcMtxError

private lemma stochastic_entry_tail_le_of_scaling {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hT : 0 < T) (hK : 0 < K)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4) :
    (qnnInitMeasure (arch.numParams m)).real {θ | ε / 2 ≤
        |qnnEmpiricalKernel arch m x x' θ - qnnAnalyticKernel arch m x x'|} ≤
      δ / ((T * K : ℕ) : ℝ) ^ 2 := by
  let denom : ℝ := (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 *
    (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2
  by_cases hdenom : denom = 0
  · have hdeg : arch.depth m = 0 ∨ m = 0 ∨ C_use = 0 ∨ M_cone m = 0 ∨ N_cone m = 0 := by
      dsimp only [denom] at hdenom
      rcases mul_eq_zero.mp hdenom with h1 | hN0
      · rcases mul_eq_zero.mp h1 with h2 | hM0
        · rcases mul_eq_zero.mp h2 with h3 | hC0
          · rcases mul_eq_zero.mp h3 with hL0 | hm0
            · exact Or.inl (Nat.cast_eq_zero.mp hL0)
            · exact Or.inr (Or.inl (Nat.cast_eq_zero.mp hm0))
          · exact Or.inr (Or.inr (Or.inl (by
              by_contra h; exact absurd hC0 (pow_ne_zero 4 (Nat.cast_ne_zero.mpr h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by
            by_contra h; exact absurd hM0 (pow_ne_zero 4 (Nat.cast_ne_zero.mpr h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by
          by_contra h; exact absurd hN0 (pow_ne_zero 2 (Nat.cast_ne_zero.mpr h))))))
    let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
    have hbd := hasBoundedDifferences_empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m)
      (harch.initState_normalized m) (arch.circuit m x) (arch.circuit m x') (arch.obsSupp m)
      (harch.obs_supported m) (harch.obs_symmetric m) (harch.obs_norm_le m)
      (hcone.paramCount_le m x) (hcone.paramCount_le m x')
      (hcone.pastLightCone_le m x) (hcone.pastLightCone_le m x')
      (hcone.futureLightCone_le m x) (hcone.futureLightCone_le m x')
    have hbd0 : ProbabilityTheory.HasBoundedDifferences
        (empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
          (arch.circuit m x) (arch.circuit m x') (arch.obs m)) 0 := by
      refine hbd.mono fun i ↦ ?_
      split_ifs
      · rw [qntkBoundedDiffConst_def]
        rcases hdeg with hL0 | hm0 | hC0 | hM0 | hN0
        · have hp0 : arch.numParams m = 0 :=
            Nat.le_zero.mp (by simpa [hL0] using hcone.numParams_le m)
          exact Fin.elim0 (hp0 ▸ i)
        · have hp0 : arch.numParams m = 0 :=
            Nat.le_zero.mp (by simpa [hm0] using hcone.numParams_le m)
          exact Fin.elim0 (hp0 ▸ i)
        · simp [hC0]
        · simp [hM0]
        · simp [hN0]
      · rfl
    have hz := hbd0.measureReal_abs_sub_integral_ge_eq_zero
      (fun _ : Fin (arch.numParams m) ↦ TauCeti.Probability.uniformMeasure 0 Real.pi)
      (by simp) (half_pos hε)
    have hprob0 : (qnnInitMeasure (arch.numParams m)).real {θ | ε / 2 ≤
        |qnnEmpiricalKernel arch m x x' θ - qnnAnalyticKernel arch m x x'|} = 0 := by
      simpa only [qnnEmpiricalKernel_def, qnnAnalyticKernel_def, analyticQNTK_def,
        qnnInitMeasure_def] using hz
    rw [hprob0]
    positivity
  · have hdenom_pos : 0 < denom := lt_of_le_of_ne (by positivity) (Ne.symm hdenom)
    have hconc := thm_cvgQNTK_nonasymptotic harch hcone m x x' (half_pos hε).le
    have hexp_ge : Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ) ≤
        (1 / 128 : ℝ) * (ε / 2) ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 /
          denom := by
      have hlog_le : Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ) ≤
          max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 := le_max_left _ _
      have h512 : 0 < 512 * denom := by positivity
      have hdiv : max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
          (ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4) / (512 * denom) := by
        rw [le_div_iff₀ h512]
        refine hscale.trans_eq' ?_
        dsimp only [denom]; ring
      refine hlog_le.trans (hdiv.trans_eq ?_)
      ring
    have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) ^ 2 := by
      have : 0 < T * K := Nat.mul_pos hT hK
      positivity
    have hlog_eq : -Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ) =
        Real.log (δ / (2 * ((T * K : ℕ) : ℝ) ^ 2)) := by
      rw [← Real.log_inv, inv_div]
    have hneg : -((1 / 128 : ℝ) * (ε / 2) ^ 2 * (arch.kernelNorm m) ^ 2 *
          (arch.outputNorm m) ^ 4 / denom) ≤ Real.log (δ / (2 * ((T * K : ℕ) : ℝ) ^ 2)) := by
      rw [← hlog_eq]
      exact neg_le_neg hexp_ge
    have hexp_le : 2 * Real.exp (-((1 / 128 : ℝ) * (ε / 2) ^ 2 * (arch.kernelNorm m) ^ 2 *
          (arch.outputNorm m) ^ 4 / denom)) ≤ δ / ((T * K : ℕ) : ℝ) ^ 2 := by
      calc 2 * Real.exp (-((1 / 128 : ℝ) * (ε / 2) ^ 2 * (arch.kernelNorm m) ^ 2 *
              (arch.outputNorm m) ^ 4 / denom))
          ≤ 2 * Real.exp (Real.log (δ / (2 * ((T * K : ℕ) : ℝ) ^ 2))) := by gcongr
        _ = 2 * (δ / (2 * ((T * K : ℕ) : ℝ) ^ 2)) := by
            rw [Real.exp_log (by positivity)]
        _ = δ / ((T * K : ℕ) : ℝ) ^ 2 := by ring
    exact hconc.trans hexp_le

/-- **Non-asymptotic simultaneous entrywise QNTK concentration** (`lemma:conc_mtx_error`,
`sn-article.tex:1066-1097`): under the repaired exact scaling hypothesis (tracking `ε / 2` and
two-sided union-bound factor `2`) and uniform analytic-to-limiting error `≤ ε / 2`, all `(TK)^2`
empirical QNTK Gram entries lie simultaneously within `ε` of `kLim` with probability `≥ 1 - δ`. -/
theorem lemma_conc_mtx_error_entrywise {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2) :
    1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
      {θ | ∀ i j : Fin T × Fin K,
        |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
          kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε} :=
  entrywise_prob_ge_of_pairwise_tail arch harch m contexts kLim hε hδ hdet
    fun hT hK i j ↦ stochastic_entry_tail_le_of_scaling harch hcone m
      (contexts i.1 i.2) (contexts j.1 j.2) hε hδ hT hK hscale

/-- **Non-asymptotic Frobenius-norm QNTK matrix concentration** (`lemma:conc_mtx_error`,
`sn-article.tex:1066-1097`): under the repaired exact scaling hypothesis and uniform
analytic-to-limiting error `≤ ε / 2`, the empirical Gram matrix concentrates within `TK * ε` of
`kernelGramMatrix kLim contexts` in Frobenius norm with probability at least `1 - δ`. -/
theorem lemma_conc_mtx_error {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2) :
    1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
      {θ | ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ ≤
        ((T * K : ℕ) : ℝ) * ε} := by
  refine (lemma_conc_mtx_error_entrywise harch hcone m contexts kLim hε hδ hscale hdet).trans ?_
  exact measureReal_mono fun θ hθ ↦
    frobenius_norm_gram_sub_le_of_entrywise arch m contexts kLim θ hε.le hθ

/-- **Division-form Frobenius-norm QNTK concentration** (`lemma:conc_mtx_error`,
`sn-article.tex:1068`): corollary of `lemma_conc_mtx_error` stated directly with the inverse
light-cone ratio when the light-cone denominator is strictly positive. -/
theorem lemma_conc_mtx_error_div {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hden_pos : 0 < (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
      (N_cone m : ℝ) ^ 2)
    (hscale_div : 512 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 / ε ^ 2 ≤
      ((arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4) /
        ((arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2))
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2) :
    1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
      {θ | ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ ≤
        ((T * K : ℕ) : ℝ) * ε} := by
  have hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
      (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 := by
    let D : ℝ := (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
      (N_cone m : ℝ) ^ 2
    have hmul := mul_le_mul_of_nonneg_left hscale_div (by positivity : 0 ≤ ε ^ 2 * D)
    have hL : (ε ^ 2 * D) * (512 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 / ε ^ 2) =
        512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 := by
      rw [mul_comm (ε ^ 2) D, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]
      dsimp only [D]; ring
    have hR : (ε ^ 2 * D) * ((arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 / D) =
        ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4 := by
      rw [mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
      ring
    rw [hL, hR] at hmul
    exact hmul
  exact lemma_conc_mtx_error harch hcone m contexts kLim hε hδ hscale hdet

/-- **Asymptotic Frobenius-norm QNTK matrix concentration** (`lemma:conc_mtx_error`,
`sn-article.tex:1066-1097`): under `HasLightConeScaling`, `HasUniformKernelNormLowerBound`, and
`HasLimitingQNTK`, there exists a threshold `M₀ > 0` above which the repaired scaling condition,
deterministic `ε / 2` approximation, and Frobenius concentration `‖K̂ - K̄‖ ≤ TK * ε` all hold. -/
theorem lemma_conc_mtx_error_of_limit {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    (hscaling : HasLightConeScaling arch M_cone N_cone)
    (hNK : HasUniformKernelNormLowerBound arch)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlim : HasLimitingQNTK arch X kLim)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (hctx : ∀ t a, contexts t a ∈ X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      (512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
        ε ^ 2 * (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4) ∧
      (∀ i j : Fin T × Fin K,
        |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
          kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε / 2) ∧
      1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
        {θ | ‖qnnEmpiricalGram arch m contexts θ - kernelGramMatrix kLim contexts‖ ≤
          ((T * K : ℕ) : ℝ) * ε} := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_scaling_threshold_of_limit (C_use := C_use) (δ := δ)
    harch hscaling hNK hlim contexts hctx hε
  refine ⟨M₀, hM₀_pos, fun m hm ↦ ?_⟩
  obtain ⟨hscale, hdet⟩ := hM₀ m hm
  exact ⟨hscale, hdet, lemma_conc_mtx_error harch hcone m contexts kLim hε hδ hscale hdet⟩

end LemmaConcMtxError

section LemmaA1

/-- **Simultaneous entrywise QNTK concentration for an arbitrary valid architecture** (`lemma:a1`,
`sn-article.tex:1034-1060`): under `HasCircuitLightConeBounds`, `HasLightConeScaling`,
`HasUniformKernelNormLowerBound`, and `HasLimitingQNTK`, there exists `m₀ > 0` such that for all
`m ≥ m₀`, all `(TK)^2` entries of the empirical QNTK Gram matrix lie within `ε` of `kLim` with
probability at least `1 - δ`. -/
theorem lemma_a1_of_architecture {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    (hscaling : HasLightConeScaling arch M_cone N_cone)
    (hNK : HasUniformKernelNormLowerBound arch)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlim : HasLimitingQNTK arch X kLim)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (hctx : ∀ t a, contexts t a ∈ X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
        {θ | ∀ i j : Fin T × Fin K,
          |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
            kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε} := by
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := exists_scaling_threshold_of_limit (C_use := C_use) (δ := δ)
    harch hscaling hNK hlim contexts hctx hε
  refine ⟨m₀, hm₀_pos, fun m hm ↦ ?_⟩
  obtain ⟨hscale, hdet⟩ := hm₀ m hm
  exact lemma_conc_mtx_error_entrywise harch hcone m contexts kLim hε hδ hscale hdet

/-- **Existential QNTK entrywise concentration on the cyclic nearest-neighbor ansatz**
(`lemma:a1`, `sn-article.tex:1034-1038`): for any positive context dimension `d`, horizon `T`, arm
count `K`, and tolerances `ε > 0`, `δ > 0`, there exist a width threshold `m₀ > 0` and a valid
QNN architecture (witnessed by `cyclicNNArchitecture hd`) whose empirical QNTK concentrates
simultaneously within `ε` of `cyclicNNLimitingQNTK` over all context pairs with probability at
least `1 - δ`. -/
theorem lemma_a1 {d T K : ℕ} (hd : 0 < d)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (m₀ : ℕ) (arch : QNNArchitecture d),
      0 < m₀ ∧ IsValidQNNArchitecture arch ∧
      HasCircuitLightConeBounds arch 1 (fun _ ↦ 3) (fun _ ↦ 3) ∧
      HasLightConeScaling arch (fun _ ↦ 3) (fun _ ↦ 3) ∧
      HasUniformKernelNormLowerBound arch ∧
      HasLimitingQNTK arch Set.univ cyclicNNLimitingQNTK ∧
      ∀ m : ℕ, m₀ ≤ m →
        1 - δ ≤ (qnnInitMeasure (arch.numParams m)).real
          {θ | ∀ i j : Fin T × Fin K,
            |qnnEmpiricalKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) θ -
              cyclicNNLimitingQNTK (contexts i.1 i.2) (contexts j.1 j.2)| ≤ ε} := by
  let arch := cyclicNNArchitecture hd
  have harch := isValidQNNArchitecture_cyclicNNArchitecture hd
  have hcone := hasCircuitLightConeBounds_cyclicNNArchitecture hd
  have hsc := hasLightConeScaling_cyclicNNArchitecture hd
  have hNK := hasUniformKernelNormLowerBound_cyclicNNArchitecture hd
  have hlim := hasLimitingQNTK_cyclicNNArchitecture hd
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := lemma_a1_of_architecture harch hcone hsc hNK hlim contexts
    (fun _ _ ↦ Set.mem_univ _) hε hδ
  exact ⟨m₀, arch, hm₀_pos, harch, hcone, hsc, hNK, hlim, hm₀⟩

end LemmaA1

section LemmaQNNStructure

/-- **Achievability of matrix-concentration conditions on `cyclicNNArchitecture`**
(`lemma:qnn_structure`, `sn-article.tex:1101-1107`): for any `d > 0`, `T`, `K`, `contexts`,
`ε > 0`, and `δ > 0`, there exists an explicit threshold `M₀ > 0` (`O(ε⁻² log(2(TK)²/δ) + d/ε)`)
above which `cyclicNNArchitecture hd` (`C_use = 1`, `M_cone = 3`, `N_cone = 3`) achieves the
scaling inequality of `lemma_conc_mtx_error`, uniform deterministic error `≤ ε / 2` against
`cyclicNNLimitingQNTK`, and Frobenius-norm concentration `‖K̂ - K̄‖ ≤ TK * ε` with probability at
least `1 - δ`. -/
theorem lemma_qnn_structure {d T K : ℕ} (hd : 0 < d)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      512 * ((cyclicNNArchitecture hd).depth m : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 *
          (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2 *
          max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
        ε ^ 2 * ((cyclicNNArchitecture hd).kernelNorm m) ^ 2 *
          ((cyclicNNArchitecture hd).outputNorm m) ^ 4 ∧
      (∀ x x' : EuclideanSpace ℝ (Fin d),
        |qnnAnalyticKernel (cyclicNNArchitecture hd) m x x' -
          cyclicNNLimitingQNTK x x'| ≤ ε / 2) ∧
      1 - δ ≤ (qnnInitMeasure m).real
        {θ | ‖qnnEmpiricalGram (cyclicNNArchitecture hd) m contexts θ -
            kernelGramMatrix cyclicNNLimitingQNTK contexts‖ ≤
          ((T * K : ℕ) : ℝ) * ε} := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_cyclicNNCircuit_concentration_threshold hd
    (B := ((T * K : ℕ) : ℝ) ^ 2) hε hδ
  refine ⟨M₀, hM₀_pos, fun m hm ↦ ?_⟩
  obtain ⟨hscale_raw, hdet_raw, _⟩ := hM₀ m hm
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀_pos hm
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hL_le : max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      max (Real.log (2 * max (((T * K : ℕ) : ℝ) ^ 2) 1 / δ)) 1 := by
    refine max_le ?_ (le_trans zero_le_one (le_max_right _ _))
    by_cases hTK0 : T * K = 0
    · simp only [hTK0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, Real.log_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · have hTK_ge : (1 : ℝ) ≤ ((T * K : ℕ) : ℝ) ^ 2 := by
        have : 1 ≤ T * K := Nat.pos_of_ne_zero hTK0
        have : (1 : ℝ) ≤ ((T * K : ℕ) : ℝ) := by exact_mod_cast this
        nlinarith
      rw [max_eq_left hTK_ge]
      exact le_max_left _ _
  have hL_pos : 0 < max (Real.log (2 * max (((T * K : ℕ) : ℝ) ^ 2) 1 / δ)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsqrt_pos : 0 < (Real.sqrt (m : ℝ)) ^ 4 := pow_pos (Real.sqrt_pos.mpr hm_real) 4
  have hscale_full : 512 * (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) *
      max (Real.log (2 * max (((T * K : ℕ) : ℝ) ^ 2) 1 / δ)) 1 ≤
      ε ^ 2 * (Real.sqrt (m : ℝ)) ^ 4 := by
    let Lmax : ℝ := max (Real.log (2 * max (((T * K : ℕ) : ℝ) ^ 2) 1 / δ)) 1
    have hmul := mul_le_mul_of_nonneg_left hscale_raw
      (by positivity : 0 ≤ 512 * Lmax * (Real.sqrt (m : ℝ)) ^ 4)
    have hL : (512 * Lmax * (Real.sqrt (m : ℝ)) ^ 4) *
          ((1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) / (Real.sqrt (m : ℝ)) ^ 4) =
        512 * (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) * Lmax := by
      rw [mul_assoc, mul_div_cancel₀ _ hsqrt_pos.ne']
      ring
    have hR : (512 * Lmax * (Real.sqrt (m : ℝ)) ^ 4) * (ε ^ 2 / (512 * Lmax)) =
        ε ^ 2 * (Real.sqrt (m : ℝ)) ^ 4 := by
      rw [mul_comm (512 * Lmax), mul_assoc, mul_div_cancel₀ _ (by positivity : 512 * Lmax ≠ 0)]
      ring
    rw [hL, hR] at hmul
    exact hmul
  have hscale : 512 * ((cyclicNNArchitecture hd).depth m : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 *
      (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2 * max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * ((cyclicNNArchitecture hd).kernelNorm m) ^ 2 *
        ((cyclicNNArchitecture hd).outputNorm m) ^ 4 := by
    change 512 * ((1 : ℕ) : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2 *
          max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
        ε ^ 2 * (1 : ℝ) ^ 2 * (Real.sqrt (m : ℝ)) ^ 4
    calc 512 * ((1 : ℕ) : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2 *
          max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0
        ≤ 512 * (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) *
            max (Real.log (2 * max (((T * K : ℕ) : ℝ) ^ 2) 1 / δ)) 1 := by
          have h1 : 512 * ((1 : ℕ) : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2 =
              512 * (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) := by
            simp only [Nat.cast_one]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ ≤ ε ^ 2 * (Real.sqrt (m : ℝ)) ^ 4 := hscale_full
      _ = ε ^ 2 * (1 : ℝ) ^ 2 * (Real.sqrt (m : ℝ)) ^ 4 := by ring
  have hdet : ∀ x x' : EuclideanSpace ℝ (Fin d),
      |qnnAnalyticKernel (cyclicNNArchitecture hd) m x x' - cyclicNNLimitingQNTK x x'| ≤
        ε / 2 := fun x x' ↦ by
    rw [qnnAnalyticKernel_def]
    exact hdet_raw x x'
  refine ⟨hscale, hdet, ?_⟩
  have hscale' : 512 * ((cyclicNNArchitecture hd).depth m : ℝ) * (m : ℝ) * ((1 : ℕ) : ℝ) ^ 4 *
      ((3 : ℕ) : ℝ) ^ 4 * ((3 : ℕ) : ℝ) ^ 2 *
      max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 / δ)) 0 ≤
      ε ^ 2 * ((cyclicNNArchitecture hd).kernelNorm m) ^ 2 *
        ((cyclicNNArchitecture hd).outputNorm m) ^ 4 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hscale
  exact lemma_conc_mtx_error (isValidQNNArchitecture_cyclicNNArchitecture hd)
    (hasCircuitLightConeBounds_cyclicNNArchitecture hd) m contexts cyclicNNLimitingQNTK hε hδ
    hscale' fun i j ↦ hdet (contexts i.1 i.2) (contexts j.1 j.2)

end LemmaQNNStructure

end Papers.arxiv_2601_02870

end
