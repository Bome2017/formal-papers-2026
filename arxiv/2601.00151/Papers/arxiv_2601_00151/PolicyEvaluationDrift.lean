module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.PolicyEvaluationOperator

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# TD(0) Drift (`helpful_lem`), Coercivity, and Linear SA Reduction

Formalizes the TD(0) drift Lemma 5 (`helpful_lem`), coercivity of the stationary TD(0) mean
matrix, fixed-point uniqueness, and the algebraic reduction `tdZeroIter_eq_linearSAIter` from
Section 2.4 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.4
  (`\label{pol_eval_conv_sec}`, `\label{helpful_lem}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 2.4: TD(0) Drift (`helpful_lem`), Coercivity, and Linear SA Reduction -/

section TDZeroDriftAndCoercivity

/-- Matrix-valued TD(0) linear stochastic approximation kernel
$A(z) := \Phi(S_0)\Phi(S_0)^\intercal - \beta \Phi(S_0)\Phi(S_1)^\intercal$ on
$z = (S_1, S_0, C_0, U_0)$. -/
def tdMatrixFn {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (β : ℝ)
    (z : S × S × ℝ × U) : Matrix (Fin d) (Fin d) ℝ :=
  outerProd (featureVec φ z.2.1) (featureVec φ z.2.1) -
    β • outerProd (featureVec φ z.2.1) (featureVec φ z.1)

theorem tdMatrixFn_def {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (β : ℝ) :
    tdMatrixFn (U := U) φ β = fun z ↦
      outerProd (featureVec φ z.2.1) (featureVec φ z.2.1) -
        β • outerProd (featureVec φ z.2.1) (featureVec φ z.1) := by rfl

@[simp]
theorem tdMatrixFn_apply {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (β : ℝ)
    (z : S × S × ℝ × U) :
    tdMatrixFn φ β z =
      outerProd (featureVec φ z.2.1) (featureVec φ z.2.1) -
        β • outerProd (featureVec φ z.2.1) (featureVec φ z.1) := by rfl

/-- Vector-valued TD(0) linear stochastic approximation kernel $b(z) := C_0 \Phi(S_0)$ on
$z = (S_1, S_0, C_0, U_0)$. -/
def tdVecFn {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ)
    (z : S × S × ℝ × U) : EuclideanSpace ℝ (Fin d) :=
  z.2.2.1 • featureVec φ z.2.1

theorem tdVecFn_def {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) :
    tdVecFn (U := U) φ = fun z ↦ z.2.2.1 • featureVec φ z.2.1 := by rfl

@[simp]
theorem tdVecFn_apply {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ)
    (z : S × S × ℝ × U) : tdVecFn φ z = z.2.2.1 • featureVec φ z.2.1 := by rfl

/-- Exact algebraic equivalence between the TD(0) recursion `tdZeroIter` and the linear stochastic
approximation recursion `linearSAIter` driven by `tdMatrixFn` and `tdVecFn` on `jointProcess`. -/
theorem tdZeroIter_eq_linearSAIter {Ω S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (β : ℝ)
    (αSeq : ℕ → ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ) (uProc : ℕ → Ω → U) :
    tdZeroIter φ β αSeq θ₀ sProc cProc =
      linearSAIter (tdMatrixFn φ β) (tdVecFn φ) αSeq θ₀
        (jointProcess sProc cProc uProc) := by
  funext t ω
  induction t with
  | zero => simp only [tdZeroIter_zero, linearSAIter_zero]
  | succ t ih =>
    ext i
    simp only [tdZeroIter_succ, linearSAIter_succ, jointProcess_apply, tdMatrixFn_apply,
      tdVecFn_apply, ih, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_outerProd, linearApprox_apply, real_inner_comm (featureVec φ _),
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring

private lemma inner_tdResidual_eq_inner_bellman_sub {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (v θ : EuclideanSpace ℝ (Fin d)) :
    ⟪v, ∫ z, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
        featureVec φ z.2.1 ∂π⟫ =
      ⟪featureToLp (statStateMarginal π) hφ v,
        statPolicyBellmanLp hcons hc_bdd β (featureToLp (statStateMarginal π) hφ θ) -
          featureToLp (statStateMarginal π) hφ θ⟫ := by
  obtain ⟨M, hM⟩ := hc_bdd
  have : (ae π).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero π)
  obtain ⟨z₀, hz₀⟩ := hM.exists
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans hz₀
  let X : S × S × ℝ × U → S × U := fun z ↦ (z.2.1, z.2.2.2)
  have hX : Measurable X := (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hC_meas : Measurable (fun z : S × S × ℝ × U ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hS1_meas : Measurable (fun z : S × S × ℝ × U ↦ z.1) := measurable_fst
  have hS0_meas : Measurable (fun z : S × S × ℝ × U ↦ z.2.1) :=
    measurable_fst.comp measurable_snd
  let Kθ : ℝ := ∑ i : Fin d, |θ.ofLp i|
  let Kv : ℝ := ∑ i : Fin d, |v.ofLp i|
  have hres_int : Integrable (fun z : S × S × ℝ × U ↦
      (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
        featureVec φ z.2.1) π := by
    refine Integrable.mono' (integrable_const ((M + |β| * Kθ + Kθ) * √(d : ℝ)))
      (((hC_meas.add (((measurable_linearApprox hφ θ).comp hS1_meas).const_mul β)).sub
        ((measurable_linearApprox hφ θ).comp hS0_meas)).aestronglyMeasurable.smul
        ((measurable_featureVec hφ).comp hS0_meas).aestronglyMeasurable) ?_
    filter_upwards [hM] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (norm_featureVec_le hφ z.2.1) (norm_nonneg _) (by positivity)
    have h1 := abs_sub (z.2.2.1 + β * linearApprox φ θ z.1) (linearApprox φ θ z.2.1)
    have h2 := abs_add_le z.2.2.1 (β * linearApprox φ θ z.1)
    rw [abs_mul] at h2
    have h3 : |β| * |linearApprox φ θ z.1| ≤ |β| * Kθ :=
      mul_le_mul_of_nonneg_left (abs_linearApprox_le hφ θ z.1) (abs_nonneg β)
    linarith [abs_linearApprox_le hφ θ z.2.1]
  rw [← integral_inner hres_int v]
  have hinner_eq : (fun z : S × S × ℝ × U ↦
      ⟪v, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
        featureVec φ z.2.1⟫) =
      fun z ↦ linearApprox φ v z.2.1 * z.2.2.1 +
        β * (linearApprox φ v z.2.1 * linearApprox φ θ z.1) -
        linearApprox φ v z.2.1 * linearApprox φ θ z.2.1 := by
    ext z; rw [inner_smul_right, ← linearApprox_apply]; ring
  rw [hinner_eq]
  have hInt1 : Integrable (fun z : S × S × ℝ × U ↦ linearApprox φ v z.2.1 * z.2.2.1) π := by
    refine Integrable.mono' (integrable_const (Kv * M))
      (((measurable_linearApprox hφ v).comp hS0_meas).mul hC_meas).aestronglyMeasurable ?_
    filter_upwards [hM] with z hz
    change |linearApprox φ v z.2.1 * z.2.2.1| ≤ Kv * M
    rw [abs_mul]
    exact mul_le_mul (abs_linearApprox_le hφ v z.2.1) hz (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hInt2_base : Integrable (fun z : S × S × ℝ × U ↦
      linearApprox φ v z.2.1 * linearApprox φ θ z.1) π :=
    Integrable.mono' (integrable_const (Kv * Kθ))
      (((measurable_linearApprox hφ v).comp hS0_meas).mul
        ((measurable_linearApprox hφ θ).comp hS1_meas)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change |linearApprox φ v z.2.1 * linearApprox φ θ z.1| ≤ Kv * Kθ
        rw [abs_mul]
        exact mul_le_mul (abs_linearApprox_le hφ v z.2.1) (abs_linearApprox_le hφ θ z.1)
          (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hInt2 := hInt2_base.const_mul β
  have hInt3 : Integrable (fun z : S × S × ℝ × U ↦
      linearApprox φ v z.2.1 * linearApprox φ θ z.2.1) π :=
    Integrable.mono' (integrable_const (Kv * Kθ))
      (((measurable_linearApprox hφ v).comp hS0_meas).mul
        ((measurable_linearApprox hφ θ).comp hS0_meas)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change |linearApprox φ v z.2.1 * linearApprox φ θ z.2.1| ≤ Kv * Kθ
        rw [abs_mul]
        exact mul_le_mul (abs_linearApprox_le hφ v z.2.1) (abs_linearApprox_le hφ θ z.2.1)
          (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hInt12 : Integrable (fun z : S × S × ℝ × U ↦
      linearApprox φ v z.2.1 * z.2.2.1 +
        β * (linearApprox φ v z.2.1 * linearApprox φ θ z.1)) π := hInt1.add hInt2
  rw [integral_sub hInt12 hInt3, integral_add hInt1 hInt2, integral_const_mul]
  have hTerm1 : ∫ z, linearApprox φ v z.2.1 * z.2.2.1 ∂π =
      ∫ s, linearApprox φ v s * (∫ u, statStageCost π s u ∂(γ s)) ∂(statStateMarginal π) := by
    let fC : (S × U) × ℝ → ℝ := fun p ↦ linearApprox φ v p.1.1 * p.2
    have hfC_meas : Measurable fC :=
      ((measurable_linearApprox hφ v).comp (measurable_fst.comp measurable_fst)).mul measurable_snd
    have hfC_int_map : Integrable fC (π.map fun z ↦ (X z, z.2.2.1)) :=
      (integrable_map_measure hfC_meas.aestronglyMeasurable
        (hX.prodMk hC_meas).aemeasurable).mpr hInt1
    rw [show ∫ z, linearApprox φ v z.2.1 * z.2.2.1 ∂π = ∫ p, fC p ∂(π.map fun z ↦ (X z, z.2.2.1))
        from (integral_map (hX.prodMk hC_meas).aemeasurable hfC_meas.aestronglyMeasurable).symm,
      ← compProd_map_condDistrib hX.aemeasurable hC_meas.aemeasurable,
      Measure.integral_compProd (by
        rwa [compProd_map_condDistrib hX.aemeasurable hC_meas.aemeasurable])]
    have hpull : (fun su : S × U ↦
        ∫ r : ℝ, fC (su, r) ∂(condDistrib (fun z ↦ z.2.2.1) X π su)) =
        fun su ↦ linearApprox φ v su.1 * statStageCost π su.1 su.2 := by
      ext ⟨s, u⟩; dsimp only [fC, X]; rw [integral_const_mul, statStageCost_def]
    have hcons' := isStationaryPolicyConsistent_iff.mp hcons
    rw [hpull, ← statStateActionMarginal_def, hcons'.1]
    have hsu_int : Integrable (fun su : S × U ↦ linearApprox φ v su.1 * statStageCost π su.1 su.2)
        ((statStateMarginal π) ⊗ₘ γ) := by
      rw [← hcons'.1, statStateActionMarginal_def, ← hpull]
      exact hfC_int_map.integral_condDistrib_map hX.aemeasurable hC_meas.aemeasurable
    rw [Measure.integral_compProd hsu_int]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      change ∫ u, linearApprox φ v s * statStageCost π s u ∂(γ s) = _
      exact integral_const_mul _ _)
  have hTerm2 : ∫ z, linearApprox φ v z.2.1 * linearApprox φ θ z.1 ∂π =
      ∫ s, linearApprox φ v s *
        (∫ u, (∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u))) ∂(γ s))
          ∂(statStateMarginal π) := by
    let fS : (S × U) × S → ℝ := fun p ↦ linearApprox φ v p.1.1 * linearApprox φ θ p.2
    have hfS_meas : Measurable fS :=
      ((measurable_linearApprox hφ v).comp (measurable_fst.comp measurable_fst)).mul
        ((measurable_linearApprox hφ θ).comp measurable_snd)
    have hfS_int_map : Integrable fS (π.map fun z ↦ (X z, z.1)) :=
      (integrable_map_measure hfS_meas.aestronglyMeasurable
        (hX.prodMk hS1_meas).aemeasurable).mpr hInt2_base
    rw [show ∫ z, linearApprox φ v z.2.1 * linearApprox φ θ z.1 ∂π =
        ∫ p, fS p ∂(π.map fun z ↦ (X z, z.1)) from
        (integral_map (hX.prodMk hS1_meas).aemeasurable hfS_meas.aestronglyMeasurable).symm,
      ← compProd_map_condDistrib hX.aemeasurable hS1_meas.aemeasurable,
      Measure.integral_compProd (by
        rwa [compProd_map_condDistrib hX.aemeasurable hS1_meas.aemeasurable])]
    have hpull : (fun su : S × U ↦
        ∫ s₁ : S, fS (su, s₁) ∂(condDistrib (fun z ↦ z.1) X π su)) =
        fun su ↦ linearApprox φ v su.1 * ∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π su) := by
      ext ⟨s, u⟩; dsimp only [fS, X]; rw [integral_const_mul, statTransKernel_def]
    have hcons' := isStationaryPolicyConsistent_iff.mp hcons
    rw [hpull, ← statStateActionMarginal_def, hcons'.1]
    have hsu_int : Integrable (fun su : S × U ↦
        linearApprox φ v su.1 * ∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π su))
        ((statStateMarginal π) ⊗ₘ γ) := by
      rw [← hcons'.1, statStateActionMarginal_def, ← hpull]
      exact hfS_int_map.integral_condDistrib_map hX.aemeasurable hS1_meas.aemeasurable
    rw [Measure.integral_compProd hsu_int]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      change ∫ u, linearApprox φ v s *
        ∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u)) ∂(γ s) = _
      exact integral_const_mul _ _)
  have hTerm3 : ∫ z, linearApprox φ v z.2.1 * linearApprox φ θ z.2.1 ∂π =
      ∫ s, linearApprox φ v s * linearApprox φ θ s ∂(statStateMarginal π) := by
    rw [statStateMarginal_def]
    exact (integral_map hS0_meas.aemeasurable (f := fun s ↦ linearApprox φ v s * linearApprox φ θ s)
      ((measurable_linearApprox hφ v).mul (measurable_linearApprox hφ θ)).aestronglyMeasurable).symm
  rw [hTerm1, hTerm2, hTerm3, L2.inner_def]
  have hcoe_θ := (memLp_two_linearApprox (μ := statStateMarginal π) hφ θ).coeFn_toLp
  have hcoe_v := (memLp_two_linearApprox (μ := statStateMarginal π) hφ v).coeFn_toLp
  have hθ_ae_su : ∀ᵐ su ∂((statStateMarginal π) ⊗ₘ γ),
      ∫ s₁, (featureToLp (statStateMarginal π) hφ θ) s₁ ∂(statTransKernel π su) =
        ∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π su) := by
    have hae : (featureToLp (statStateMarginal π) hφ θ : S → ℝ) =ᵐ[
        statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)] linearApprox φ θ := by
      rw [statTransKernel_comp_compProd_eq hcons]
      exact hcoe_θ.mono fun s hs ↦ by rw [featureToLp_apply]; exact hs
    filter_upwards [Measure.ae_ae_of_ae_comp hae] with su hsu; exact integral_congr_ae hsu
  have hθ_ae_s : ∀ᵐ s ∂(statStateMarginal π),
      ∫ u, (∫ s₁, (featureToLp (statStateMarginal π) hφ θ) s₁ ∂(statTransKernel π (s, u)))
          ∂(γ s) =
        ∫ u, (∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u))) ∂(γ s) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hθ_ae_su] with s hs; exact integral_congr_ae hs
  have hrhs_ae : (fun s ↦ ⟪(featureToLp (statStateMarginal π) hφ v) s,
      (statPolicyBellmanLp hcons ⟨M, hM⟩ β (featureToLp (statStateMarginal π) hφ θ) -
        featureToLp (statStateMarginal π) hφ θ) s⟫) =ᵐ[statStateMarginal π]
      fun s ↦ linearApprox φ v s * (∫ u, statStageCost π s u ∂(γ s)) +
        β * (linearApprox φ v s *
          ∫ u, (∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u))) ∂(γ s)) -
        linearApprox φ v s * linearApprox φ θ s := by
    filter_upwards [hcoe_v, hcoe_θ,
      Lp.coeFn_sub (statPolicyBellmanLp hcons ⟨M, hM⟩ β (featureToLp (statStateMarginal π) hφ θ))
        (featureToLp (statStateMarginal π) hφ θ),
      statPolicyBellmanLp_coeFn hcons ⟨M, hM⟩ β (featureToLp (statStateMarginal π) hφ θ),
      policyBellmanFun_stat_ae_eq_decomp hcons ⟨M, hM⟩ β
        (Lp.memLp (featureToLp (statStateMarginal π) hφ θ)), hθ_ae_s] with
      s hv hθ hsub hT hdec hTs
    rw [Pi.sub_apply] at hsub
    rw [featureToLp_apply, hv, hsub, hT, hdec, hTs, featureToLp_apply, hθ,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hrhs_ae]
  obtain ⟨_, hae_c⟩ := ae_abs_statStageCost_le hcons hM
  have hI1 : Integrable (fun s ↦ linearApprox φ v s * ∫ u, statStageCost π s u ∂(γ s))
      (statStateMarginal π) := by
    refine Integrable.mono' (integrable_const (Kv * M))
      ((measurable_linearApprox hφ v).aestronglyMeasurable.mul
        (stronglyMeasurable_statStageCost π).integral_kernel_prod_right.aestronglyMeasurable) ?_
    filter_upwards [hae_c] with s hs
    change |linearApprox φ v s * ∫ u, statStageCost π s u ∂(γ s)| ≤ Kv * M
    rw [abs_mul]
    exact mul_le_mul (abs_linearApprox_le hφ v s) (abs_integral_le_of_ae_le hs) (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hI2 : Integrable (fun s ↦ linearApprox φ v s *
      ∫ u, (∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u))) ∂(γ s))
      (statStateMarginal π) := by
    refine Integrable.mono' (integrable_const (Kv * Kθ))
      ((measurable_linearApprox hφ v).aestronglyMeasurable.mul
        ((memLp_two_transOp hcons (memLp_two_linearApprox hφ θ)).1.aestronglyMeasurable))
      (ae_of_all _ fun s ↦ ?_)
    change |linearApprox φ v s * _| ≤ Kv * Kθ
    rw [abs_mul]
    exact mul_le_mul (abs_linearApprox_le hφ v s)
      (abs_integral_le_of_ae_le (ae_of_all _ fun u ↦
        abs_integral_le_of_ae_le (ae_of_all _ fun s₁ ↦ abs_linearApprox_le hφ θ s₁)))
      (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hI3 : Integrable (fun s ↦ linearApprox φ v s * linearApprox φ θ s)
      (statStateMarginal π) :=
    Integrable.mono' (integrable_const (Kv * Kθ))
      ((measurable_linearApprox hφ v).mul (measurable_linearApprox hφ θ)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        change |linearApprox φ v s * linearApprox φ θ s| ≤ Kv * Kθ
        rw [abs_mul]
        exact mul_le_mul (abs_linearApprox_le hφ v s) (abs_linearApprox_le hφ θ s)
          (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hI2β : Integrable (fun s ↦
      β * (linearApprox φ v s *
        ∫ u, (∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u))) ∂(γ s)))
      (statStateMarginal π) := hI2.const_mul β
  have hI12 : Integrable (fun s ↦ linearApprox φ v s * (∫ u, statStageCost π s u ∂(γ s)) +
      β * (linearApprox φ v s *
        ∫ u, (∫ s₁, linearApprox φ θ s₁ ∂(statTransKernel π (s, u))) ∂(γ s)))
      (statStateMarginal π) := hI1.add hI2β
  symm
  rw [integral_sub hI12 hI3, integral_add hI1 hI2β, integral_const_mul]

/-- **TD(0) Negative Drift Lemma** (`\label{helpful_lem}`): for $\theta^*$ solving
$\Pi T^\gamma(\theta^{*\intercal}\Phi) = \theta^{*\intercal}\Phi$ and any $\theta \neq \theta^*$,
the stationary TD(0) expected drift satisfies
$(\theta - \theta^*)^\intercal E^\pi[\Phi(S)(C + \beta \theta^\intercal\Phi(S_1) -
\theta^\intercal\Phi(S))] \le (\beta - 1) \|(\theta - \theta^*)^\intercal \Phi\|_{L^2(\pi_S)}^2
< 0$. -/
theorem helpful_lem {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hfix : projectedPolicyBellmanLp hφ hcons hc_bdd β
      (featureToLp (statStateMarginal π) hφ θStar) =
        featureToLp (statStateMarginal π) hφ θStar) :
    ⟪θ - θStar, ∫ z, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
        featureVec φ z.2.1 ∂π⟫ ≤
      (β - 1) * ‖featureToLp (statStateMarginal π) hφ (θ - θStar)‖ ^ 2 ∧
    (θ ≠ θStar →
      ⟪θ - θStar, ∫ z, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
        featureVec φ z.2.1 ∂π⟫ < 0) := by
  let μS := statStateMarginal π
  let emb := featureToLp μS hφ
  let T := statPolicyBellmanLp hcons hc_bdd β
  let P_T := projectedPolicyBellmanLp hφ hcons hc_bdd β
  have hortho : ⟪emb (θ - θStar), T (emb θ) - P_T (emb θ)⟫ = 0 := by
    rw [inner_eq_zero_symm]
    dsimp only [P_T, μS]
    rw [projectedPolicyBellmanLp_apply, featureProj_def]
    exact (featureSubspace μS hφ).starProjection_inner_eq_zero (T (emb θ)) (emb (θ - θStar))
      (by rw [featureSubspace_def]; exact ⟨θ - θStar, rfl⟩)
  have h1 : ⟪θ - θStar, ∫ z, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
      featureVec φ z.2.1 ∂π⟫ =
      ⟪emb (θ - θStar), P_T (emb θ) - emb θStar⟫ - ‖emb (θ - θStar)‖ ^ 2 := by
    rw [inner_tdResidual_eq_inner_bellman_sub hφ hcons hc_bdd β (θ - θStar) θ]
    have hsplit : T (emb θ) - emb θ =
        (T (emb θ) - P_T (emb θ)) + (P_T (emb θ) - emb θStar) - (emb θ - emb θStar) := by abel
    rw [hsplit, inner_sub_right, inner_add_right, hortho, zero_add, ← map_sub emb θ θStar,
      real_inner_self_eq_norm_sq]
  have hcontr : ContractingWith ⟨β, hβ₀⟩ (projectedPolicyBellmanLp hφ hcons hc_bdd β) :=
    (comp_contr hφ hcons hc_bdd hβ₀ hβ₁).1
  have hlip : ‖P_T (emb θ) - emb θStar‖ ≤ β * ‖emb (θ - θStar)‖ := by
    have h := lipschitzWith_iff_norm_sub_le.mp hcontr.toLipschitzWith (emb θ) (emb θStar)
    change ‖P_T (emb θ) - P_T (emb θStar)‖ ≤ β * ‖emb θ - emb θStar‖ at h
    simpa only [P_T, emb, μS, hfix,
      ← map_sub (featureToLp (statStateMarginal π) hφ) θ θStar] using h
  have hbound : ⟪θ - θStar, ∫ z, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
      featureVec φ z.2.1 ∂π⟫ ≤ (β - 1) * ‖emb (θ - θStar)‖ ^ 2 := by
    rw [h1]
    have hcs : ⟪emb (θ - θStar), P_T (emb θ) - emb θStar⟫ ≤
        ‖emb (θ - θStar)‖ * ‖P_T (emb θ) - emb θStar‖ := real_inner_le_norm _ _
    have h2 : ‖emb (θ - θStar)‖ * ‖P_T (emb θ) - emb θStar‖ ≤ β * ‖emb (θ - θStar)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hlip (norm_nonneg _)).trans_eq (by ring)
    linarith
  refine ⟨hbound, fun hne ↦ hbound.trans_lt ?_⟩
  have hemb_ne : emb (θ - θStar) ≠ 0 := fun h ↦
    hne (sub_eq_zero.mp (featureToLp_injective hφ hind (h.trans (map_zero _).symm)))
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hβ₁) (sq_pos_of_pos (norm_pos_iff.mpr hemb_ne))

private lemma tdMeanVec_sub_tdMeanMatrix_apply {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] {d : ℕ} {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    statMeanVec π (tdVecFn φ) - (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θ =
      ∫ z, (z.2.2.1 + β * linearApprox φ θ z.1 - linearApprox φ θ z.2.1) •
        featureVec φ z.2.1 ∂π := by
  obtain ⟨M, hM⟩ := hc_bdd
  have : (ae π).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero π)
  obtain ⟨z₀, hz₀⟩ := hM.exists
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans hz₀
  have hφ' := isUnitBoundedBasis_iff.mp hφ
  have hS1_meas : Measurable (fun z : S × S × ℝ × U ↦ z.1) := measurable_fst
  have hS0_meas : Measurable (fun z : S × S × ℝ × U ↦ z.2.1) :=
    measurable_fst.comp measurable_snd
  have hC_meas : Measurable (fun z : S × S × ℝ × U ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  let Kθ : ℝ := ∑ i : Fin d, |θ.ofLp i|
  have hb_int : Integrable (tdVecFn φ) π := by
    refine Integrable.mono' (integrable_const (M * √(d : ℝ)))
      (hC_meas.aestronglyMeasurable.smul
        ((measurable_featureVec hφ).comp hS0_meas).aestronglyMeasurable) ?_
    filter_upwards [hM] with z hz
    rw [tdVecFn_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hz (norm_featureVec_le hφ z.2.1) (norm_nonneg _) hM_nn
  have hA_int : Integrable (fun z ↦ (tdMatrixFn φ β z).toEuclideanLin θ) π := by
    have heq : (fun z : S × S × ℝ × U ↦ (tdMatrixFn φ β z).toEuclideanLin θ) =
        fun z ↦ (linearApprox φ θ z.2.1 - β * linearApprox φ θ z.1) • featureVec φ z.2.1 := by
      ext z i
      simp only [tdMatrixFn_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_outerProd, linearApprox_apply, real_inner_comm (featureVec φ _),
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    refine Integrable.mono' (integrable_const ((Kθ + |β| * Kθ) * √(d : ℝ)))
      ((((measurable_linearApprox hφ θ).comp hS0_meas).sub
        (((measurable_linearApprox hφ θ).comp hS1_meas).const_mul β)).aestronglyMeasurable.smul
        ((measurable_featureVec hφ).comp hS0_meas).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (norm_featureVec_le hφ z.2.1) (norm_nonneg _) (by positivity)
    have h1 := abs_sub (linearApprox φ θ z.2.1) (β * linearApprox φ θ z.1)
    rw [abs_mul] at h1
    have h2 : |β| * |linearApprox φ θ z.1| ≤ |β| * Kθ :=
      mul_le_mul_of_nonneg_left (abs_linearApprox_le hφ θ z.1) (abs_nonneg β)
    linarith [abs_linearApprox_le hφ θ z.2.1]
  have hA_eval : (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θ =
      ∫ z, (tdMatrixFn φ β z).toEuclideanLin θ ∂π := by
    refine ext_inner_left ℝ fun e ↦ ?_
    rw [← integral_inner hA_int e]
    have hEntry_int : ∀ i j : Fin d, Integrable (fun z ↦ tdMatrixFn φ β z i j) π := fun i j ↦ by
      have hm : Measurable (fun z : S × S × ℝ × U ↦ tdMatrixFn φ β z i j) := by
        have : (fun z : S × S × ℝ × U ↦ tdMatrixFn φ β z i j) =
            fun z ↦ φ i z.2.1 * φ j z.2.1 - β * (φ i z.2.1 * φ j z.1) := by
          ext z; simp [tdMatrixFn_apply, outerProd_apply]
        rw [this]
        exact (((hφ'.1 i).comp hS0_meas).mul ((hφ'.1 j).comp hS0_meas)).sub
          ((((hφ'.1 i).comp hS0_meas).mul ((hφ'.1 j).comp hS1_meas)).const_mul β)
      refine Integrable.mono' (integrable_const (1 + |β|)) hm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, tdMatrixFn_apply, Matrix.sub_apply, Matrix.smul_apply,
        outerProd_apply, outerProd_apply, featureVec_ofLp, featureVec_ofLp, featureVec_ofLp,
        smul_eq_mul]
      have h1 : |φ i z.2.1 * φ j z.2.1| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hφ'.2 i z.2.1) (hφ'.2 j z.2.1) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      have h2 : |φ i z.2.1 * φ j z.1| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hφ'.2 i z.2.1) (hφ'.2 j z.1) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      have h3 : |φ i z.2.1 * φ j z.2.1 - β * (φ i z.2.1 * φ j z.1)| ≤
          |φ i z.2.1 * φ j z.2.1| + |β| * |φ i z.2.1 * φ j z.1| :=
        (abs_sub _ _).trans_eq (by simp [abs_mul])
      exact h3.trans (by linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg β)])
    have hsum_eq : (fun z : S × S × ℝ × U ↦ ⟪e, (tdMatrixFn φ β z).toEuclideanLin θ⟫) =
        fun z ↦ ∑ i : Fin d, ∑ j : Fin d, (e.ofLp i * θ.ofLp j) * tdMatrixFn φ β z i j := by
      ext z; exact inner_toEuclideanLin_eq_sum (tdMatrixFn φ β z) e θ
    rw [hsum_eq, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hEntry_int i j).const_mul _]
    have h1 : (∑ i : Fin d, ∫ z, ∑ j : Fin d, (e.ofLp i * θ.ofLp j) * tdMatrixFn φ β z i j ∂π) =
        ∑ i : Fin d, ∑ j : Fin d, (e.ofLp i * θ.ofLp j) * ∫ z, tdMatrixFn φ β z i j ∂π := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hEntry_int i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [h1, inner_toEuclideanLin_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [statMeanMatrix_apply]
  rw [statMeanVec_def, hA_eval, ← integral_sub hb_int hA_int]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  ext i
  simp only [tdVecFn_apply, tdMatrixFn_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_outerProd, linearApprox_apply,
    real_inner_comm (featureVec φ _), PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Characterization of the stationary TD(0) linear equation $A \theta' = b$: a parameter $\theta'$
satisfies $A \theta' = b$ if and only if $\theta'^\intercal \Phi$ is the fixed point of
$\Pi T^\gamma$. -/
theorem tdMeanMatrix_mul_eq_tdMeanVec_iff {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (θ' : EuclideanSpace ℝ (Fin d)) :
    (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θ' = statMeanVec π (tdVecFn φ) ↔
      projectedPolicyBellmanLp hφ hcons hc_bdd β
        (featureToLp (statStateMarginal π) hφ θ') =
          featureToLp (statStateMarginal π) hφ θ' := by
  let μS := statStateMarginal π
  let emb := featureToLp μS hφ
  let T := statPolicyBellmanLp hcons hc_bdd β
  have hortho_iff : (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θ' =
      statMeanVec π (tdVecFn φ) ↔
      ∀ v : EuclideanSpace ℝ (Fin d), ⟪emb v, T (emb θ') - emb θ'⟫ = 0 := by
    constructor
    · intro h v
      have h0 : statMeanVec π (tdVecFn φ) -
          (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θ' = 0 := sub_eq_zero.mpr h.symm
      rw [← inner_tdResidual_eq_inner_bellman_sub hφ hcons hc_bdd β v θ',
        ← tdMeanVec_sub_tdMeanMatrix_apply hφ hc_bdd β θ', h0, inner_zero_right]
    · intro h
      refine (sub_eq_zero.mp (ext_inner_left ℝ fun v ↦ ?_)).symm
      rw [inner_zero_right, tdMeanVec_sub_tdMeanMatrix_apply hφ hc_bdd β θ',
        inner_tdResidual_eq_inner_bellman_sub hφ hcons hc_bdd β v θ', h v]
  rw [hortho_iff]
  constructor
  · intro h
    rw [projectedPolicyBellmanLp_apply, featureProj_def]
    refine (featureSubspace μS hφ).eq_starProjection_of_mem_of_inner_eq_zero
      (by rw [featureSubspace_def]; exact ⟨θ', rfl⟩) fun w hw ↦ ?_
    rw [featureSubspace_def] at hw
    obtain ⟨v, rfl⟩ := hw
    rw [real_inner_comm]; exact h v
  · intro h v
    rw [projectedPolicyBellmanLp_apply, featureProj_def] at h
    have hortho := (featureSubspace μS hφ).starProjection_inner_eq_zero (T (emb θ')) (emb v)
      (by rw [featureSubspace_def]; exact ⟨v, rfl⟩)
    rw [h] at hortho
    rw [real_inner_comm]; exact hortho

/-- Coercivity (`IsCoerciveMatrix`) of the stationary TD(0) matrix
$A = E^\pi[\Phi(S_0)\Phi(S_0)^\intercal - \beta \Phi(S_0)\Phi(S_1)^\intercal]$ under
`IsBasisL2Independent` and $0 \le \beta < 1$. -/
theorem isCoerciveMatrix_tdMeanMatrix {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsCoerciveMatrix (statMeanMatrix π (tdMatrixFn φ β)) := by
  obtain ⟨θStar, hfix, _⟩ := existsUnique_tdFixedPointParam hφ hind hcons hc_bdd hβ₀ hβ₁
  have hAθStar : (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θStar =
      statMeanVec π (tdVecFn φ) :=
    (tdMeanMatrix_mul_eq_tdMeanVec_iff hφ hcons hc_bdd β θStar).mpr hfix
  rw [isCoerciveMatrix_iff]
  intro v hv
  let θ := θStar + v
  have hθ_ne : θ ≠ θStar := fun h ↦ hv (by simpa [θ] using congrArg (· - θStar) h)
  have hneg := (helpful_lem hφ hind hcons hc_bdd hβ₀ hβ₁ hfix).2 hθ_ne
  rw [← tdMeanVec_sub_tdMeanMatrix_apply hφ hc_bdd β θ, ← hAθStar, ← map_sub] at hneg
  have hsub1 : θ - θStar = v := add_sub_cancel_left θStar v
  have hsub2 : θStar - θ = -v := by simp [θ]
  rw [hsub1, hsub2, map_neg, inner_neg_right] at hneg
  linarith

/-- Unique solution characterization for $A \theta' = b$: under `IsBasisL2Independent` and
$0 \le \beta < 1$, $(A \theta' = b) \iff (\theta' = \theta^*)$. -/
theorem tdMeanMatrix_mul_eq_tdMeanVec_iff_eq_fixedPoint {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hfix : projectedPolicyBellmanLp hφ hcons hc_bdd β
      (featureToLp (statStateMarginal π) hφ θStar) =
        featureToLp (statStateMarginal π) hφ θStar)
    (θ' : EuclideanSpace ℝ (Fin d)) :
    (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θ' = statMeanVec π (tdVecFn φ) ↔
      θ' = θStar := by
  rw [tdMeanMatrix_mul_eq_tdMeanVec_iff hφ hcons hc_bdd β θ']
  constructor
  · intro h
    obtain ⟨_, _, huniq⟩ := existsUnique_tdFixedPointParam hφ hind hcons hc_bdd hβ₀ hβ₁
    exact (huniq θ' h).trans (huniq θStar hfix).symm
  · rintro rfl; exact hfix

end TDZeroDriftAndCoercivity

end Papers.arxiv_2601_00151
