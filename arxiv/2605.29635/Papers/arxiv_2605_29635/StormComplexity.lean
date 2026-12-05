module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635 (v1), https://arxiv.org/abs/2605.29635.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_29635.AuxiliaryExpectation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Oracle Complexity of MoSSP-R (STORM) (`arXiv:2605.29635v1`)

This module formalizes the mean-squared smoothness Jensen implication, prefix measurability and
independence along **MoSSP-R**, initial batch variance, and Lemmas C.10–C.11 from Section 3.3 and
Appendix C.5 of Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop
Stochastic Penalty Method for Nonconvex Constrained DC-Regularized Optimization"*
(`arXiv:2605.29635v1`), under standard Lean axioms. Lemma C.12 is formalized in
`Papers.arxiv_2605_29635.StormSchedule`, and Theorem 3.2 and Corollary 3.2 are formalized in
`Papers.arxiv_2605_29635.StormMain`.

## Main declarations

- `Papers.arxiv_2605_29635.lip_grad_of_isMeanSquaredSmoothOracle`,
  `Papers.arxiv_2605_29635.exists_smooth_not_meanSquaredSmooth`: Jensen implication of
  Assumption 3.1 and strictness counterexample.
- `Papers.arxiv_2605_29635.measurable_memLp_mosspR`,
  `Papers.arxiv_2605_29635.integrable_mosspR_step_quantities`,
  `Papers.arxiv_2605_29635.expected_norm_mosspRError_zero_le`: trajectory measurability, `L²`
  integrability, and initial-batch variance bound.
- `Papers.arxiv_2605_29635.expected_norm_mosspRError_succ_le`: Lemma C.10 one-step STORM error
  recursion.
- `Papers.arxiv_2605_29635.avg_weighted_expected_norm_mosspRError_sq_le`,
  `Papers.arxiv_2605_29635.avg_expected_norm_mosspRError_sq_le_const`: Lemma C.11 weighted and
  constant-parameter cumulative error bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory ProbabilityTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### 1. Mean-Squared Smoothness Jensen Implication (`Ass: the expected smoothness of f`) -/

section MeanSquaredSmoothness

private lemma sq_integral_le_integral_sq' {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {φ : Ξ → ℝ}
    (hφ : Integrable φ ν) (hφ2 : Integrable (fun ξ ↦ φ ξ ^ 2) ν) :
    (∫ ξ, φ ξ ∂ν) ^ 2 ≤ ∫ ξ, φ ξ ^ 2 ∂ν := by
  let m : ℝ := ∫ ξ, φ ξ ∂ν
  have hnn : 0 ≤ ∫ ξ, (φ ξ - m) ^ 2 ∂ν := integral_nonneg (μ := ν) fun _ ↦ sq_nonneg _
  have heq : ∀ ξ, (φ ξ - m) ^ 2 = (φ ξ ^ 2 - 2 * m * φ ξ) + m ^ 2 := fun ξ ↦ by ring
  have h1 : Integrable (fun ξ ↦ φ ξ ^ 2 - 2 * m * φ ξ) ν := hφ2.sub (hφ.const_mul (2 * m))
  simp_rw [heq] at hnn
  rw [integral_add h1 (integrable_const (m ^ 2)), integral_sub hφ2 (hφ.const_mul (2 * m)),
    integral_const_mul, integral_const] at hnn
  simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hnn
  dsimp [m] at hnn; linarith

/-- Under `IsUnbiasedBoundedVarOracle` and `IsMeanSquaredSmoothOracle`, `f` is `L_f`-smooth. -/
theorem lip_grad_of_isMeanSquaredSmoothOracle {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {tf : PrimalSpace n → Ξ → ℝ} {f : PrimalSpace n → ℝ} {σ L_f : ℝ}
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f) :
    ∀ x y : PrimalSpace n, ‖∇ f x - ∇ f y‖ ≤ L_f * ‖x - y‖ := by
  intro x y
  let G : Ξ → PrimalSpace n := fun ξ ↦ ∇ (fun z ↦ tf z ξ) x - ∇ (fun z ↦ tf z ξ) y
  have hGx := (hOracle.memLp_grad x).integrable one_le_two
  have hGy := (hOracle.memLp_grad y).integrable one_le_two
  have hdiff : ∇ f x - ∇ f y = ∫ ξ, G ξ ∂ν := by
    rw [← hOracle.unbiased x, ← hOracle.unbiased y, ← integral_sub hGx hGy]
  have hnorm_le : ‖∇ f x - ∇ f y‖ ≤ ∫ ξ, ‖G ξ‖ ∂ν := by
    rw [hdiff]; exact norm_integral_le_integral_norm G
  have hsq_le := sq_integral_le_integral_sq' ν (hGx.sub hGy).norm (hMSS.integrable_diff_sq x y)
  have hG_nn : 0 ≤ ∫ ξ, ‖G ξ‖ ∂ν := integral_nonneg (μ := ν) fun ξ ↦ norm_nonneg (G ξ)
  have hsq_bound : ‖∇ f x - ∇ f y‖ ^ 2 ≤ (L_f * ‖x - y‖) ^ 2 := calc
    ‖∇ f x - ∇ f y‖ ^ 2 ≤ (∫ ξ, ‖G ξ‖ ∂ν) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∇ f x - ∇ f y), hG_nn]) hnorm_le
    _ ≤ ∫ ξ, ‖G ξ‖ ^ 2 ∂ν := hsq_le
    _ ≤ L_f ^ 2 * ‖x - y‖ ^ 2 := hMSS.mean_sq_lip x y
    _ = (L_f * ‖x - y‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ L_f * ‖x - y‖ := mul_nonneg hMSS.nonneg_Lf (norm_nonneg _)
  rwa [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hrhs_nn, ← sq_le_sq]

private def smseE0 : PrimalSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- The converse of `lip_grad_of_isMeanSquaredSmoothOracle` fails in general: an `L_f`-smooth
objective `f = 𝔼_ξ[f̃(·, ξ)]` with `f̃(·, ξ)` almost surely differentiable and an unbiased
bounded-variance oracle need not satisfy `IsMeanSquaredSmoothOracle ν tf L_f`. -/
theorem exists_smooth_not_meanSquaredSmooth :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (f : PrimalSpace 1 → ℝ) (tf : PrimalSpace 1 → Ξ → ℝ) (L_f σ : ℝ),
      0 ≤ L_f ∧ Differentiable ℝ f ∧ (∀ x y, ‖∇ f x - ∇ f y‖ ≤ L_f * ‖x - y‖) ∧
        (∀ᵐ ξ ∂ν, Differentiable ℝ (fun x ↦ tf x ξ)) ∧
        (∀ x, Integrable (fun ξ ↦ tf x ξ) ν ∧ f x = ∫ ξ, tf x ξ ∂ν) ∧
        IsUnbiasedBoundedVarOracle ν tf f σ ∧
        (∀ x y, Integrable (fun ξ ↦ ‖∇ (fun z ↦ tf z ξ) x - ∇ (fun z ↦ tf z ξ) y‖ ^ 2) ν) ∧
        (∃ x y, L_f ^ 2 * ‖x - y‖ ^ 2 <
          ∫ ξ, ‖∇ (fun z ↦ tf z ξ) x - ∇ (fun z ↦ tf z ξ) y‖ ^ 2 ∂ν) ∧
        ¬ IsMeanSquaredSmoothOracle ν tf L_f := by
  let ν : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  have hprob : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨0, Set.mem_univ _⟩
  let f : PrimalSpace 1 → ℝ := fun _ ↦ 0
  let tf : PrimalSpace 1 → Fin 2 → ℝ :=
    fun x i ↦ (if i = 0 then (1 : ℝ) else -1) * Real.sin (2 * x 0)
  have hnorm_smul : ∀ r : ℝ, ‖r • smseE0‖ = |r| := fun r ↦ by
    rw [norm_smul, show ‖smseE0‖ = 1 by simp [smseE0], mul_one, Real.norm_eq_abs]
  have hproj : ∀ x : PrimalSpace 1,
      HasFDerivAt (fun y : PrimalSpace 1 ↦ y 0) (innerSL ℝ smseE0) x := fun x ↦ by
    rw [show (fun y : PrimalSpace 1 ↦ y 0) = innerSL ℝ smseE0 from
      funext fun y ↦ by simp [smseE0, innerSL_apply_apply, EuclideanSpace.inner_single_left]]
    exact (innerSL ℝ smseE0).hasFDerivAt
  have hgradAt_tf : ∀ (x : PrimalSpace 1) (i : Fin 2),
      HasGradientAt (fun y ↦ tf y i)
        (((if i = 0 then (1 : ℝ) else -1) * (2 * Real.cos (2 * x 0))) • smseE0) x := fun x i ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x 0) * 2) (x 0) := by
      simpa using ((hasDerivAt_id (x 0)).const_mul (2 : ℝ)).sin
    have hc := (hs.comp_hasFDerivAt x (hproj x)).const_mul (if i = 0 then (1 : ℝ) else -1)
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul,
      innerSL_apply_apply]; ring
  have hgrad_tf : ∀ (x : PrimalSpace 1) (i : Fin 2),
      ∇ (fun y ↦ tf y i) x = ((if i = 0 then (1 : ℝ) else -1) * (2 * Real.cos (2 * x 0))) •
        smseE0 := fun x i ↦ (hgradAt_tf x i).gradient
  have htf_diff : ∀ᵐ i ∂ν, Differentiable ℝ (fun x ↦ tf x i) :=
    Filter.Eventually.of_forall fun i x ↦ (hgradAt_tf x i).differentiableAt
  have hf_diff : Differentiable ℝ f := differentiable_const 0
  have hf_grad : ∀ x, ∇ f x = 0 := fun x ↦ by
    change ∇ (fun _ : PrimalSpace 1 ↦ (0 : ℝ)) x = 0; simp
  have hν_real : ∀ i : Fin 2, ν.real {i} = (2 : ℝ)⁻¹ := fun i ↦ by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
  have htf_int_mean : ∀ x, Integrable (fun i ↦ tf x i) ν ∧ f x = ∫ i, tf x i ∂ν := fun x ↦ by
    refine ⟨Integrable.of_finite, ?_⟩
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_two, hν_real, f, tf]
  have hmeas_grad : Measurable (Function.uncurry fun x (i : Fin 2) ↦ ∇ (fun y ↦ tf y i) x) := by
    have heq : (Function.uncurry fun x (i : Fin 2) ↦ ∇ (fun y ↦ tf y i) x) =
        fun p : PrimalSpace 1 × Fin 2 ↦ if p.2 = 0 then (2 * Real.cos (2 * p.1 0)) • smseE0
          else (-(2 * Real.cos (2 * p.1 0))) • smseE0 := by
      ext ⟨x, i⟩; dsimp; rw [hgrad_tf]; split_ifs <;> simp
    rw [heq]
    have hx0 : Continuous fun x : PrimalSpace 1 ↦ 2 * Real.cos (2 * x 0) :=
      continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)))
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      ((hx0.smul continuous_const).measurable.comp measurable_fst)
      ((hx0.neg.smul continuous_const).measurable.comp measurable_fst)
  have hOracle : IsUnbiasedBoundedVarOracle ν tf f 2 :=
    { pos_sigma := zero_lt_two, measurable_grad := hmeas_grad
      memLp_grad := fun _ ↦ MemLp.of_discrete
      unbiased := fun x ↦ by
        rw [MeasureTheory.integral_fintype Integrable.of_finite]
        simp [Fin.sum_univ_two, hν_real, hgrad_tf, hf_grad]
      var_le := fun x ↦ by
        rw [MeasureTheory.integral_fintype Integrable.of_finite]
        simp only [Fin.sum_univ_two, hν_real, hf_grad, sub_zero, smul_eq_mul]
        have hbd : |2 * Real.cos (2 * x 0)| ^ 2 ≤ 4 := by
          have h := Real.abs_cos_le_one (2 * x 0)
          rw [abs_mul, abs_of_pos two_pos]; nlinarith [abs_nonneg (Real.cos (2 * x 0))]
        have hn0 : ‖∇ (fun y ↦ tf y 0) x‖ ^ 2 ≤ 4 := by
          rw [hgrad_tf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, hnorm_smul]; exact hbd
        have hn1 : ‖∇ (fun y ↦ tf y 1) x‖ ^ 2 ≤ 4 := by
          rw [hgrad_tf, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            neg_one_mul, hnorm_smul, abs_neg]; exact hbd
        linarith }
  have hviol : ∃ x y, (1 : ℝ) ^ 2 * ‖x - y‖ ^ 2 <
      ∫ i, ‖∇ (fun z ↦ tf z i) x - ∇ (fun z ↦ tf z i) y‖ ^ 2 ∂ν := by
    let x : PrimalSpace 1 := 0; let y : PrimalSpace 1 := (Real.pi / 2) • smseE0
    have hxy_sq : ‖x - y‖ ^ 2 = (Real.pi / 2) ^ 2 := by
      rw [show x - y = (-(Real.pi / 2)) • smseE0 by simp [x, y], hnorm_smul, sq_abs, neg_sq]
    have hdiff_sq : ∀ i : Fin 2,
        ‖∇ (fun z ↦ tf z i) x - ∇ (fun z ↦ tf z i) y‖ ^ 2 = 16 := fun i ↦ by
      rw [hgrad_tf x i, hgrad_tf y i, show x 0 = 0 from rfl,
        show y 0 = Real.pi / 2 by simp [y, smseE0], mul_zero, Real.cos_zero,
        show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, ← sub_smul, hnorm_smul]
      fin_cases i <;> norm_num
    have hint_eq : ∫ i, ‖∇ (fun z ↦ tf z i) x - ∇ (fun z ↦ tf z i) y‖ ^ 2 ∂ν = 16 := by
      rw [MeasureTheory.integral_fintype Integrable.of_finite]
      simp only [Fin.sum_univ_two, hν_real, hdiff_sq, smul_eq_mul]; norm_num
    refine ⟨x, y, ?_⟩
    rw [hint_eq, hxy_sq, one_pow, one_mul]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hno : ¬ IsMeanSquaredSmoothOracle ν tf 1 := fun hMSS ↦ by
    rcases hviol with ⟨x, y, hlt⟩
    exact not_le_of_gt hlt (hMSS.mean_sq_lip x y)
  exact ⟨Fin 2, inferInstance, ν, hprob, f, tf, 1, 2, zero_le_one, hf_diff,
    fun x y ↦ by simp [hf_grad x, hf_grad y], htf_diff, htf_int_mean, hOracle,
    fun _ _ ↦ Integrable.of_finite, hviol, hno⟩

end MeanSquaredSmoothness

/-! ### 2. MoSSP-R Prefix Measurability, Independence, `L²` Integrability & Initial Variance -/

section PrefixAndIntegrability

private def stormPrefixSample {b₀ : ℕ} {Ω Ξ : Type*}
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : (Fin b₀ ⊕ Fin k) → Ξ :=
  Sum.elim (fun j ↦ ξ₀ j ω) (fun j ↦ ξ (j.val + 1) ω)

private def stormStepFn {n m : ℕ} {Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ_k μ_k α_k β : ℝ) (p : JointSpace n × PrimalSpace n) (ζ : Ξ) :
    JointSpace n × PrimalSpace n :=
  let D_k := p.2 + ρ_k • constraintAdjoint c p.1.fst (c p.1.fst)
  let wNext := mosspJointStep h g μ_k β p.1 D_k
  (wNext, ∇ (fun y ↦ tf y ζ) wNext.fst + (1 - α_k) • (p.2 - ∇ (fun y ↦ tf y ζ) p.1.fst))

private def stormRecPrefix {n m b₀ : ℕ} {Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) :
    (k : ℕ) → ((Fin b₀ ⊕ Fin k) → Ξ) → JointSpace n × PrimalSpace n
  | 0, z => (w₀, (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, ∇ (fun y ↦ tf y (z (Sum.inl j))) w₀.fst)
  | k + 1, z =>
      let zPrev : (Fin b₀ ⊕ Fin k) → Ξ :=
        Sum.elim (fun j ↦ z (Sum.inl j)) (fun j ↦ z (Sum.inr j.castSucc))
      stormStepFn tf c h g (ρ k) (μ k) (α k) β
        (stormRecPrefix tf c h g ρ μ α β w₀ k zPrev) (z (Sum.inr (Fin.last k)))

private lemma stormRecPrefix_eq_mosspR {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stormRecPrefix tf c h g ρ μ α β w₀ k (stormPrefixSample ξ₀ ξ k ω) =
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω,
        stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω) := by
  induction k with
  | zero =>
      ext1 <;> simp [stormRecPrefix, stormPrefixSample, mosspRIter_zero, stormMomentum_zero]
  | succ k ih =>
      have hzPrev : Sum.elim (fun j ↦ stormPrefixSample ξ₀ ξ (k + 1) ω (Sum.inl j))
          (fun j : Fin k ↦ stormPrefixSample ξ₀ ξ (k + 1) ω (Sum.inr j.castSucc)) =
          stormPrefixSample ξ₀ ξ k ω := by
        ext (j | j) <;> simp [stormPrefixSample]
      change stormStepFn tf c h g (ρ k) (μ k) (α k) β
        (stormRecPrefix tf c h g ρ μ α β w₀ k _)
        (stormPrefixSample ξ₀ ξ (k + 1) ω (Sum.inr (Fin.last k))) = _
      rw [hzPrev, ih, show stormPrefixSample ξ₀ ξ (k + 1) ω (Sum.inr (Fin.last k)) =
        ξ (k + 1) ω by simp [stormPrefixSample]]
      dsimp [stormStepFn]; rw [← stormPenaltyEst_def, ← mosspRIter_succ, ← stormMomentum_succ]

private lemma measurable_joint_fst' {n : ℕ} : Measurable (fun w : JointSpace n ↦ w.fst) :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n))).measurable

private lemma measurable_stormRecPrefix {n m b₀ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G : ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hgrad_meas : Measurable (Function.uncurry fun x ζ ↦ ∇ (fun y ↦ tf y ζ) x))
    (ρ μ α : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n) :
    ∀ k, Measurable (stormRecPrefix (b₀ := b₀) tf c h g ρ μ α β w₀ k) := fun k ↦ by
  induction k with
  | zero =>
      have hsum : Measurable (fun z : (Fin b₀ ⊕ Fin 0) → Ξ ↦
          ∑ j : Fin b₀, ∇ (fun y ↦ tf y (z (Sum.inl j))) w₀.fst) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          hgrad_meas.comp (measurable_const.prodMk (measurable_pi_apply (Sum.inl j)))
      exact measurable_const.prodMk (hsum.const_smul (b₀ : ℝ)⁻¹)
  | succ k ih =>
      have hzPrev : Measurable (fun (z : (Fin b₀ ⊕ Fin (k + 1)) → Ξ) (i : Fin b₀ ⊕ Fin k) ↦
          Sum.elim (fun j ↦ z (Sum.inl j)) (fun j : Fin k ↦ z (Sum.inr j.castSucc)) i) :=
        measurable_pi_iff.2 fun i ↦ by rcases i with j | j <;> exact measurable_pi_apply _
      have hw := (ih.comp hzPrev).fst; have hd := (ih.comp hzPrev).snd
      have hx := measurable_joint_fst'.comp hw
      have hD := hd.add (((continuous_constraintAdjoint_self hAss).measurable.comp hx).const_smul
        (ρ k))
      have hwNext := (continuous_mosspJointStep hAss (hμ k) β).measurable.comp (hw.prodMk hD)
      have hζ : Measurable (fun z : (Fin b₀ ⊕ Fin (k + 1)) → Ξ ↦ z (Sum.inr (Fin.last k))) :=
        measurable_pi_apply _
      exact hwNext.prodMk ((hgrad_meas.comp ((measurable_joint_fst'.comp hwNext).prodMk hζ)).add
        ((hd.sub (hgrad_meas.comp (hx.prodMk hζ))).const_smul (1 - α k)))

private lemma indepFun_stormTriple_step {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G : ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hgrad_meas : Measurable (Function.uncurry fun x ζ ↦ ∇ (fun y ↦ tf y ζ) x))
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (ρ μ α : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    IndepFun
      (fun ω ↦ ((mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst,
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst,
        stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω))
      (fun ω ↦ ξ (k + 1) ω) P := by
  let Z : Fin b₀ ⊕ ℕ → Ω → Ξ := Sum.elim ξ₀ (fun j ↦ ξ (j + 1))
  let S : Set (Fin b₀ ⊕ ℕ) := Sum.inl '' Set.univ ∪ Sum.inr '' Set.Iio k
  let T : Set (Fin b₀ ⊕ ℕ) := {Sum.inr k}
  have hST : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    rintro (⟨_, _, hEq⟩ | ⟨j, hj, hEq⟩)
    · cases hEq
    · exact ne_of_lt hj (Sum.inr.inj hEq)
  let Φ : ((Fin b₀ ⊕ Fin k) → Ξ) → PrimalSpace n × PrimalSpace n × PrimalSpace n := fun z ↦
    let p := stormRecPrefix tf c h g ρ μ α β w₀ k z
    ((mosspJointStep h g (μ k) β p.1
      (p.2 + ρ k • constraintAdjoint c p.1.fst (c p.1.fst))).fst, p.1.fst, p.2)
  have hΦ : Measurable Φ := by
    have hp := measurable_stormRecPrefix hAss hgrad_meas ρ μ α hμ β w₀ k (b₀ := b₀)
    have hx := measurable_joint_fst'.comp hp.fst
    have hD := hp.snd.add (((continuous_constraintAdjoint_self hAss).measurable.comp hx).const_smul
      (ρ k))
    exact (measurable_joint_fst'.comp ((continuous_mosspJointStep hAss (hμ k) β).measurable.comp
      (hp.fst.prodMk hD))).prodMk (hx.prodMk hp.snd)
  have hsam_block : @Measurable Ω ((Fin b₀ ⊕ Fin k) → Ξ)
      (TauCeti.Probability.blockSigma Z S) MeasurableSpace.pi (stormPrefixSample ξ₀ ξ k) := by
    refine (@measurable_pi_iff Ω (Fin b₀ ⊕ Fin k) (fun _ ↦ Ξ)
      (TauCeti.Probability.blockSigma Z S) (fun _ ↦ inferInstance) _).2 fun i ↦ ?_
    rcases i with j | j
    · exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S)
        (Or.inl ⟨j, Set.mem_univ j, rfl⟩)
    · exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S)
        (Or.inr ⟨j.val, j.isLt, rfl⟩)
  have hInd := TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hIID.indep.precomp Subtype.coe_injective)
    (fun i _ ↦ Sum.rec hIID.measurable_init hIID.measurable_step i) hST (hΦ.comp hsam_block)
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := T)
      (Set.mem_singleton (Sum.inr k)))
  have hU_eq : (fun ω ↦ Φ (stormPrefixSample ξ₀ ξ k ω)) =
      fun ω ↦ ((mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst,
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst,
        stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω) := by
    funext ω; dsimp only [Φ]; rw [stormRecPrefix_eq_mosspR]; dsimp only
    rw [← stormPenaltyEst_def, ← mosspRIter_succ]
  rwa [← hU_eq]

private lemma norm_sq_grad_tf_integral_le {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ} {G σ : ℝ}
    (hbd_f : ∀ x, ‖∇ f x‖ ≤ G) (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (x : PrimalSpace n) :
    ∫ ξ, ‖∇ (fun y ↦ tf y ξ) x‖ ^ 2 ∂ν ≤ 2 * σ ^ 2 + 2 * G ^ 2 := by
  have hmem := hOracle.memLp_grad x
  have hgrad_sq : Integrable (fun ξ ↦ ‖∇ (fun y ↦ tf y ξ) x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have herr_sq : Integrable (fun ξ ↦ ‖∇ (fun y ↦ tf y ξ) x - ∇ f x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hmem.sub (memLp_const _)).aestronglyMeasurable).mp
      (hmem.sub (memLp_const _))
  have hpt : ∀ ξ, ‖∇ (fun y ↦ tf y ξ) x‖ ^ 2 ≤
      2 * ‖∇ (fun y ↦ tf y ξ) x - ∇ f x‖ ^ 2 + 2 * G ^ 2 := fun ξ ↦ by
    have htri : ‖∇ (fun y ↦ tf y ξ) x‖ ≤ ‖∇ (fun y ↦ tf y ξ) x - ∇ f x‖ + G := by
      have h1 := norm_add_le (∇ (fun y ↦ tf y ξ) x - ∇ f x) (∇ f x)
      rw [sub_add_cancel] at h1; exact h1.trans (add_le_add le_rfl (hbd_f x))
    have hnn : 0 ≤ ‖∇ (fun y ↦ tf y ξ) x - ∇ f x‖ + G :=
      add_nonneg (norm_nonneg _) ((norm_nonneg (∇ f x)).trans (hbd_f x))
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∇ (fun y ↦ tf y ξ) x), hnn]) htri
    nlinarith [sq_nonneg (‖∇ (fun y ↦ tf y ξ) x - ∇ f x‖ - G)]
  have hint := integral_mono hgrad_sq ((herr_sq.const_mul 2).add (integrable_const (2 * G ^ 2))) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (herr_sq.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at hint
  simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
  linarith [hOracle.var_le x]

private lemma memLp_grad_tf_comp_of_indep {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ} {G σ : ℝ}
    (hbd_f : ∀ x, ‖∇ f x‖ ≤ G) (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {X : Ω → PrimalSpace n} {ζ : Ω → Ξ} (hX : Measurable X) (hζ : Measurable ζ)
    (hInd : IndepFun X ζ P) (hmap : P.map ζ = ν) :
    Measurable (fun ω ↦ ∇ (fun y ↦ tf y (ζ ω)) (X ω)) ∧
      MemLp (fun ω ↦ ∇ (fun y ↦ tf y (ζ ω)) (X ω)) 2 P := by
  have hm : Measurable (fun ω ↦ ∇ (fun y ↦ tf y (ζ ω)) (X ω)) :=
    hOracle.measurable_grad.comp (hX.prodMk hζ)
  refine ⟨hm, (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_⟩
  have hprod_meas : P.map (fun ω ↦ (X ω, ζ ω)) = (P.map X).prod ν := by
    rw [hInd.map_prod_eq_prod_map_map hX.aemeasurable hζ.aemeasurable, hmap]
  let g_fn : PrimalSpace n × Ξ → ℝ := fun p ↦ ‖∇ (fun y ↦ tf y p.2) p.1‖ ^ 2
  let F : PrimalSpace n × Ξ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (g_fn p)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (hOracle.measurable_grad.norm.pow_const 2)
  have hfin : HasFiniteIntegral (fun ω ↦ g_fn (X ω, ζ ω)) P := by
    rw [hasFiniteIntegral_def]
    have hnn_eq : (fun ω ↦ ‖g_fn (X ω, ζ ω)‖ₑ) = fun ω ↦ F (X ω, ζ ω) := funext fun ω ↦ by
      dsimp only [F]; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnn_eq, ← lintegral_map hF_meas (hX.prodMk hζ), hprod_meas,
      MeasureTheory.lintegral_prod _ hF_meas.aemeasurable]
    have hinner : ∀ x : PrimalSpace n,
        ∫⁻ ξ, F (x, ξ) ∂ν ≤ ENNReal.ofReal (2 * σ ^ 2 + 2 * G ^ 2) := fun x ↦ by
      have hint_x : Integrable (fun ξ ↦ g_fn (x, ξ)) ν :=
        (memLp_two_iff_integrable_sq_norm (hOracle.memLp_grad x).aestronglyMeasurable).mp
          (hOracle.memLp_grad x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sq_grad_tf_integral_le hbd_f hOracle x)
    have hprob_X : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
    calc ∫⁻ x, ∫⁻ z, F (x, z) ∂ν ∂(P.map X)
        ≤ ∫⁻ _x, ENNReal.ofReal (2 * σ ^ 2 + 2 * G ^ 2) ∂(P.map X) := lintegral_mono hinner
      _ = ENNReal.ofReal (2 * σ ^ 2 + 2 * G ^ 2) := by simp [MeasureTheory.lintegral_const]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨(hOracle.measurable_grad.norm.pow_const 2 |>.comp (hX.prodMk hζ)).aestronglyMeasurable,
    hfin⟩

private lemma measurable_memLp_stormPenaltyEst_of_mom {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G : ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ)
    (hw_m : Measurable (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k))
    (hd_m : Measurable (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k))
    (hd_mem : MemLp (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k) 2 P) :
    Measurable (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k) ∧
      MemLp (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k) 2 P := by
  have hx := measurable_joint_fst'.comp hw_m
  have hadj_m : Measurable (fun ω ↦ ρ k • constraintAdjoint c
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst
      (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst)) :=
    ((continuous_constraintAdjoint_self hAss).measurable.comp hx).const_smul (ρ k)
  have hadj_mem : MemLp (fun ω ↦ ρ k • constraintAdjoint c
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst
      (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst)) 2 P :=
    MemLp.of_bound hadj_m.aestronglyMeasurable (|ρ k| * (G * C))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_constraintAdjoint_self_le hAss _) (abs_nonneg _))
  rw [show stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k =
    fun ω ↦ stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω +
      ρ k • constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst
        (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) from
    funext (stormPenaltyEst_def tf c h g ρ μ α β w₀ ξ₀ ξ k)]
  exact ⟨hd_m.add hadj_m, hd_mem.add hadj_mem⟩

/-- Measurability and `L²` integrability of all **MoSSP-R** iterates `mosspRIter ... k` and
momentum estimators `stormMomentum ... k`. -/
theorem measurable_memLp_mosspR {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ : ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (ρ μ α : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n) :
    ∀ k, Measurable (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k) ∧
      MemLp (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k) 2 P ∧
      Measurable (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k) ∧
      MemLp (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k) 2 P := by
  have hm_all : ∀ k, Measurable (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k) ∧
      Measurable (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k) := fun k ↦ by
    have hpair : (fun ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω,
        stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω)) =
        fun ω ↦ stormRecPrefix tf c h g ρ μ α β w₀ k (stormPrefixSample ξ₀ ξ k ω) :=
      funext fun ω ↦ (stormRecPrefix_eq_mosspR tf c h g ρ μ α β w₀ ξ₀ ξ k ω).symm
    have hsam : Measurable (stormPrefixSample ξ₀ ξ k) := measurable_pi_iff.2 fun i ↦ by
      rcases i with j | j
      · exact hIID.measurable_init j
      · exact hIID.measurable_step j.val
    have hmeas := (measurable_stormRecPrefix hAss hOracle.measurable_grad ρ μ α hμ β w₀ k
      (b₀ := b₀)).comp hsam
    change Measurable (fun ω ↦ stormRecPrefix tf c h g ρ μ α β w₀ k
      (stormPrefixSample ξ₀ ξ k ω)) at hmeas
    rw [← hpair] at hmeas; exact ⟨hmeas.fst, hmeas.snd⟩
  have hmom_mem : ∀ k, MemLp (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k) 2 P := fun k ↦ by
    induction k with
    | zero =>
        rw [show stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ 0 =
          fun ω ↦ (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst from
          funext (stormMomentum_zero tf c h g ρ μ α β w₀ ξ₀ ξ)]
        refine MemLp.const_smul (memLp_finsetSum (f := fun j ω ↦ ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst)
          (Finset.univ : Finset (Fin b₀)) fun j _ ↦ ?_) ((b₀ : ℝ)⁻¹)
        have hmem_map : MemLp (fun ζ ↦ ∇ (fun y ↦ tf y ζ) w₀.fst) 2 (P.map (ξ₀ j)) := by
          rw [hIID.map_init j]; exact hOracle.memLp_grad w₀.fst
        exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable
          (hIID.measurable_init j).aemeasurable).mp hmem_map
    | succ k ih =>
        have hInd := indepFun_stormTriple_step hAss hOracle.measurable_grad hIID ρ μ α hμ β w₀ k
        have hL1 := (memLp_grad_tf_comp_of_indep hAss.bound_grad_f hOracle
          (measurable_joint_fst'.comp (hm_all (k + 1)).1) (hIID.measurable_step k)
          (hInd.comp measurable_fst measurable_id) (hIID.map_step k)).2
        have hL0 := (memLp_grad_tf_comp_of_indep hAss.bound_grad_f hOracle
          (measurable_joint_fst'.comp (hm_all k).1) (hIID.measurable_step k)
          (hInd.comp (measurable_fst.comp measurable_snd) measurable_id) (hIID.map_step k)).2
        rw [show stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) =
          fun ω ↦ ∇ (fun y ↦ tf y (ξ (k + 1) ω))
              (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst +
            (1 - α k) • (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω -
              ∇ (fun y ↦ tf y (ξ (k + 1) ω))
                (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) from
          funext (stormMomentum_succ tf c h g ρ μ α β w₀ ξ₀ ξ k)]
        exact hL1.add ((ih.sub hL0).const_smul (1 - α k))
  have hD_all := fun k ↦ measurable_memLp_stormPenaltyEst_of_mom hAss ρ μ α β w₀ ξ₀ ξ k
    (hm_all k).1 (hm_all k).2 (hmom_mem k)
  have hw_all := measurable_wSeq_and_memLp hAss hμ β w₀
    (mosspRIter_zero tf c h g ρ μ α β w₀ ξ₀ ξ) (mosspRIter_succ tf c h g ρ μ α β w₀ ξ₀ ξ)
    (fun k ↦ (hD_all k).1) (fun k ↦ (hD_all k).2)
  exact fun k ↦ ⟨(hw_all k).1, (hw_all k).2, (hm_all k).2, hmom_mem k⟩

/-- Trajectory integrability bundle for **MoSSP-R** iterates, potential values, smoothing drift,
gradient error, criticality residual, proximal difference, constraint norm, and adjoint residual. -/
theorem integrable_mosspR_step_quantities {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (w₀ : JointSpace n)
    (hw₀ : h w₀.fst ≠ ⊤) :
    (∀ k, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k)
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω)) P) ∧
    (∀ k, Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω)) P) ∧
    (∀ k, Integrable (fun ω ↦ ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2) P) ∧
    (∀ k, Integrable (fun ω ↦ ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2) P) ∧
    (∀ k, Integrable (fun ω ↦ ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst -
      proxOp (μ k) (realToEReal g) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd‖ ^ 2) P) ∧
    (∀ k, Integrable (fun ω ↦ ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst‖ ^ 2) P) ∧
    (∀ k, Integrable (fun ω ↦ ‖constraintAdjoint c
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst
      (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst)‖ ^ 2) P) := by
  have hw := measurable_memLp_mosspR (P := P) hAss hOracle hIID ρ μ α hb.pos_mu β w₀
  have hD := fun k ↦ measurable_memLp_stormPenaltyEst_of_mom hAss ρ μ α β w₀ ξ₀ ξ k
    (hw k).1 (hw k).2.2.1 (hw k).2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact integrable_potentialVal_of_step hAss hb w₀ hw₀
      (mosspRIter_zero tf c h g ρ μ α β w₀ ξ₀ ξ) (mosspRIter_succ tf c h g ρ μ α β w₀ ξ₀ ξ)
      (fun k ↦ (hD k).1) (fun k ↦ (hD k).2)
  · exact fun k ↦ integrable_smoothingDrift_of_step C (hw (k + 1)).1 (hw (k + 1)).2.1
  · exact fun k ↦ (integrable_norm_grad_error_sq_of_step hAss (P := P)
      (hb.pos_rho0.trans_le (hb.rho0_le k)).le (hw k).1 (hD k).1 (hD k).2).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspRError_def])
  · exact fun k ↦ (integrable_norm_unifiedResidual_sq_of_step hAss (P := P)
      (hb.pos_rho0.trans_le (hb.rho0_le k)).le (hb.pos_mu k)
      (hw k).1 (hw k).2.1 (hw (k + 1)).1 (hw (k + 1)).2.1 (hD k).1 (hD k).2).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspRResidual_def])
  · exact fun k ↦ integrable_norm_prox_diff_sq_of_step hAss (P := P) (hb.pos_mu k)
      (hw k).1 (hw k).2.1 (hw (k + 1)).1 (hw (k + 1)).2.1
  · exact fun k ↦ integrable_norm_c_sq_of_step hAss (P := P) (hw (k + 1)).1
  · exact fun k ↦ integrable_norm_constraintAdjoint_self_sq_of_step hAss (P := P) (hw (k + 1)).1

/-- Initial batch variance bound `𝔼[‖e⁰‖²] ≤ σ² / b₀` for **MoSSP-R** when `0 < b₀`. -/
theorem expected_norm_mosspRError_zero_le {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {σ : ℝ} (hf : Differentiable ℝ f) (hc : Differentiable ℝ c)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (hb₀ : 0 < b₀) :
    ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P ≤ σ ^ 2 / b₀ := by
  let X : Fin b₀ → Ω → PrimalSpace n :=
    fun j ω ↦ ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst - ∇ f w₀.fst
  have hb₀_ne : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₀.ne'
  have herr_eq : ∀ ω, mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω =
      (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, X j ω := fun ω ↦ by
    rw [mosspRError_def, stormPenaltyEst_def, mosspRIter_zero, stormMomentum_zero,
      gradient_quadPenalty hf hc]
    have hsum_const : (b₀ : ℝ)⁻¹ • ∑ _j : Fin b₀, ∇ f w₀.fst = ∇ f w₀.fst := by
      rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hb₀_ne, one_smul]
    calc (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst +
          ρ 0 • constraintAdjoint c w₀.fst (c w₀.fst) -
          (∇ f w₀.fst + ρ 0 • constraintAdjoint c w₀.fst (c w₀.fst))
        = (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst -
          (b₀ : ℝ)⁻¹ • ∑ _j : Fin b₀, ∇ f w₀.fst := by rw [hsum_const]; abel
      _ = (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, X j ω := by rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hX_meas : ∀ j : Fin b₀, Measurable (X j) := fun j ↦
    (hOracle.measurable_grad.comp (measurable_const.prodMk (hIID.measurable_init j))).sub
      measurable_const
  have hG_mem : ∀ j : Fin b₀, MemLp (fun ω ↦ ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst) 2 P := fun j ↦ by
    have hmem_map : MemLp (fun ζ ↦ ∇ (fun y ↦ tf y ζ) w₀.fst) 2 (P.map (ξ₀ j)) := by
      rw [hIID.map_init j]; exact hOracle.memLp_grad w₀.fst
    exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable
      (hIID.measurable_init j).aemeasurable).mp hmem_map
  have hX_mem : ∀ j : Fin b₀, MemLp (X j) 2 P := fun j ↦ (hG_mem j).sub (memLp_const _)
  have hX_mean : ∀ j : Fin b₀, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    have h1 : ∫ ω, ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst ∂P = ∇ f w₀.fst := by
      have hm : Measurable (fun ζ ↦ ∇ (fun y ↦ tf y ζ) w₀.fst) :=
        hOracle.measurable_grad.comp (measurable_const.prodMk measurable_id)
      rw [← integral_map (hIID.measurable_init j).aemeasurable hm.aestronglyMeasurable,
        hIID.map_init j]; exact hOracle.unbiased w₀.fst
    rw [integral_sub ((hG_mem j).integrable one_le_two) (integrable_const _), integral_const, h1]
    simp
  have hX_var : ∀ j : Fin b₀, ∫ ω, ‖X j ω‖ ^ 2 ∂P ≤ σ ^ 2 := fun j ↦ by
    have hm : Measurable (fun ζ ↦ ‖∇ (fun y ↦ tf y ζ) w₀.fst - ∇ f w₀.fst‖ ^ 2) :=
      ((hOracle.measurable_grad.comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).norm.pow_const 2
    rw [← integral_map (hIID.measurable_init j).aemeasurable hm.aestronglyMeasurable,
      hIID.map_init j]; exact hOracle.var_le w₀.fst
  have hX_sq_int : ∀ j : Fin b₀, Integrable (fun ω ↦ ‖X j ω‖ ^ 2) P := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hX_meas j).aestronglyMeasurable).mp (hX_mem j)
  have hX_inner_int : ∀ i j : Fin b₀, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫) P := fun i j ↦
    (((hX_sq_int i).add (hX_sq_int j)).const_mul (1 / 2)).mono'
      ((hX_meas i).aestronglyMeasurable.inner (hX_meas j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (X i ω) (X j ω)
        nlinarith [sq_nonneg (‖X i ω‖ - ‖X j ω‖)])
  have hX_orth : ∀ i j : Fin b₀, i ≠ j → ∫ ω, ⟪X i ω, X j ω⟫ ∂P = 0 := fun i j hij ↦ by
    have hInd0 : IndepFun (ξ₀ i) (ξ₀ j) P :=
      hIID.indep.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [hij])
    have hm : Measurable (fun ζ ↦ ∇ (fun y ↦ tf y ζ) w₀.fst - ∇ f w₀.fst) :=
      (hOracle.measurable_grad.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    have hb := (hInd0.comp hm hm).integral_bilin ((hX_mem i).integrable one_le_two)
      ((hX_mem j).integrable one_le_two) (innerSL ℝ)
    change ∫ ω, ⟪X i ω, X j ω⟫ ∂P = ⟪∫ ω, X i ω ∂P, ∫ ω, X j ω ∂P⟫ at hb
    rw [hb, hX_mean i, hX_mean j, inner_zero_left]
  have hnorm_exp : ∀ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 =
      (b₀ : ℝ)⁻¹ ^ 2 * ∑ i : Fin b₀, ∑ j : Fin b₀, ⟪X i ω, X j ω⟫ := fun ω ↦ by
    rw [herr_eq ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  simp_rw [hnorm_exp]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hX_inner_int i j]
  have hsum_eq : ∑ i : Fin b₀, ∫ ω, (∑ j : Fin b₀, ⟪X i ω, X j ω⟫) ∂P =
      ∑ i : Fin b₀, ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hX_inner_int i j]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ hX_orth i j hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hsum_eq]
  have hsum_le : ∑ i : Fin b₀, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ (b₀ : ℝ) * σ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hX_var i).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  calc (b₀ : ℝ)⁻¹ ^ 2 * ∑ i : Fin b₀, ∫ ω, ‖X i ω‖ ^ 2 ∂P
      ≤ (b₀ : ℝ)⁻¹ ^ 2 * ((b₀ : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / b₀ := by field_simp

end PrefixAndIntegrability

/-! ### 3. Lemma C.10: Recursive Bound on STORM Gradient Error -/

section LemmaC10

private lemma integral_indep_prod_eq {Ω γ Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {U : Ω → γ} {V : Ω → Ξ}
    (hU : Measurable U) (hV : Measurable V) (hInd : IndepFun U V P) (hmap : P.map V = ν)
    {φ : γ × Ξ → ℝ} (hφ_meas : Measurable φ) (hInt : Integrable (fun ω ↦ φ (U ω, V ω)) P) :
    Integrable (fun u ↦ ∫ ζ, φ (u, ζ) ∂ν) (P.map U) ∧
      ∫ ω, φ (U ω, V ω) ∂P = ∫ u, (∫ ζ, φ (u, ζ) ∂ν) ∂(P.map U) := by
  have hUV_prod : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod ν := by
    rw [hInd.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, hmap]
  have hprob_U : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hprod_int : Integrable φ ((P.map U).prod ν) := by
    rw [← hUV_prod]
    exact (integrable_map_measure hφ_meas.stronglyMeasurable.aestronglyMeasurable
      (hU.prodMk hV).aemeasurable).mpr hInt
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  rw [← integral_map (hU.prodMk hV).aemeasurable hφ_meas.stronglyMeasurable.aestronglyMeasurable,
    hUV_prod, MeasureTheory.integral_prod _ hprod_int]

/-- **Lemma C.10**:
one-step recursion for `𝔼[‖e^{k+1}‖²]` in **MoSSP-R**. -/
theorem expected_norm_mosspRError_succ_le {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ : ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (ρ μ α : ℕ → ℝ) (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) {k : ℕ}
    (hα_pos : 0 < α k) (hα_le : α k ≤ 1) :
    ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω‖ ^ 2 ∂P ≤
      (1 - α k) * ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P +
        2 * L_f ^ 2 * ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
          mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P +
        2 * α k ^ 2 * σ ^ 2 := by
  let xSeq : ℕ → Ω → PrimalSpace n := fun j ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ j ω).fst
  let dSeq : ℕ → Ω → PrimalSpace n := stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ
  let eSeq : ℕ → Ω → PrimalSpace n := mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ
  have hw_all := measurable_memLp_mosspR (P := P) hAss hOracle hIID ρ μ α hμ β w₀
  have hgrad_f_meas : Measurable (fun x ↦ ∇ f x) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal L_f hAss.nonneg_Lf, dist_eq_norm, dist_eq_norm]
      exact hAss.lip_grad_f x y).continuous.measurable
  have he_eq_d : ∀ j ω, eSeq j ω = dSeq j ω - ∇ f (xSeq j ω) := fun j ω ↦ by
    dsimp [eSeq, dSeq, xSeq]
    rw [mosspRError_def, stormPenaltyEst_def, gradient_quadPenalty hAss.diff_f hAss.diff_c]; abel
  have hInd := indepFun_stormTriple_step hAss hOracle.measurable_grad hIID ρ μ α hμ β w₀ k
  let U : Ω → PrimalSpace n × PrimalSpace n × PrimalSpace n :=
    fun ω ↦ (xSeq (k + 1) ω, xSeq k ω, dSeq k ω)
  let V : Ω → Ξ := fun ω ↦ ξ (k + 1) ω
  have hx1_meas := measurable_joint_fst'.comp (hw_all (k + 1)).1
  have hx0_meas := measurable_joint_fst'.comp (hw_all k).1
  have hU_meas : Measurable U := hx1_meas.prodMk (hx0_meas.prodMk (hw_all k).2.2.1)
  have hV_meas : Measurable V := hIID.measurable_step k
  let Y_fn : PrimalSpace n × PrimalSpace n × PrimalSpace n → Ξ → PrimalSpace n := fun u ζ ↦
    (∇ (fun y ↦ tf y ζ) u.1 - ∇ f u.1) + (1 - α k) • (∇ f u.2.1 - ∇ (fun y ↦ tf y ζ) u.2.1)
  let Y : Ω → PrimalSpace n := fun ω ↦ Y_fn (U ω) (V ω)
  have he_rec : ∀ ω, eSeq (k + 1) ω = (1 - α k) • eSeq k ω + Y ω := fun ω ↦ by
    rw [he_eq_d (k + 1) ω, he_eq_d k ω]
    dsimp [dSeq, Y, Y_fn, U, V, xSeq]; rw [stormMomentum_succ]; simp only [smul_sub]; abel
  obtain ⟨hg1_meas, hg1_mem⟩ := memLp_grad_tf_comp_of_indep hAss.bound_grad_f hOracle hx1_meas
    hV_meas (hInd.comp measurable_fst measurable_id) (hIID.map_step k)
  obtain ⟨hg0_meas, hg0_mem⟩ := memLp_grad_tf_comp_of_indep hAss.bound_grad_f hOracle hx0_meas
    hV_meas (hInd.comp (measurable_fst.comp measurable_snd) measurable_id) (hIID.map_step k)
  have hfx1_meas := hgrad_f_meas.comp hx1_meas; have hfx0_meas := hgrad_f_meas.comp hx0_meas
  have hfx1_mem : MemLp (fun ω ↦ ∇ f (xSeq (k + 1) ω)) 2 P :=
    MemLp.of_bound hfx1_meas.aestronglyMeasurable G
      (Filter.Eventually.of_forall fun _ ↦ hAss.bound_grad_f _)
  have hfx0_mem : MemLp (fun ω ↦ ∇ f (xSeq k ω)) 2 P :=
    MemLp.of_bound hfx0_meas.aestronglyMeasurable G
      (Filter.Eventually.of_forall fun _ ↦ hAss.bound_grad_f _)
  have he_meas : Measurable (eSeq k) := by
    rw [show eSeq k = fun ω ↦ dSeq k ω - ∇ f (xSeq k ω) from funext (he_eq_d k)]
    exact (hw_all k).2.2.1.sub hfx0_meas
  have he_mem : MemLp (eSeq k) 2 P := by
    rw [show eSeq k = fun ω ↦ dSeq k ω - ∇ f (xSeq k ω) from funext (he_eq_d k)]
    exact (hw_all k).2.2.2.sub hfx0_mem
  have hY_meas : Measurable Y :=
    (hg1_meas.sub hfx1_meas).add ((hfx0_meas.sub hg0_meas).const_smul (1 - α k))
  have hY_mem : MemLp Y 2 P :=
    (hg1_mem.sub hfx1_mem).add ((hfx0_mem.sub hg0_mem).const_smul (1 - α k))
  have he_sq_int := (memLp_two_iff_integrable_sq_norm he_meas.aestronglyMeasurable).mp he_mem
  have hY_sq_int := (memLp_two_iff_integrable_sq_norm hY_meas.aestronglyMeasurable).mp hY_mem
  have hinner_int : Integrable (fun ω ↦ ⟪eSeq k ω, Y ω⟫) P :=
    ((he_sq_int.add hY_sq_int).const_mul (1 / 2)).mono'
      (he_meas.aestronglyMeasurable.inner hY_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (eSeq k ω) (Y ω)
        nlinarith [sq_nonneg (‖eSeq k ω‖ - ‖Y ω‖)])
  have hm_u1 : Measurable (fun p : (PrimalSpace n × PrimalSpace n × PrimalSpace n) × Ξ ↦
      p.1.1) := measurable_fst.comp measurable_fst
  have hm_u0 : Measurable (fun p : (PrimalSpace n × PrimalSpace n × PrimalSpace n) × Ξ ↦
      p.1.2.1) := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hm_g1 := hOracle.measurable_grad.comp (hm_u1.prodMk measurable_snd)
  have hm_g0 := hOracle.measurable_grad.comp (hm_u0.prodMk measurable_snd)
  have hm_f1 := hgrad_f_meas.comp hm_u1; have hm_f0 := hgrad_f_meas.comp hm_u0
  have hinner_zero : ∫ ω, ⟪eSeq k ω, Y ω⟫ ∂P = 0 := by
    let φ : (PrimalSpace n × PrimalSpace n × PrimalSpace n) × Ξ → ℝ :=
      fun p ↦ ⟪p.1.2.2 - ∇ f p.1.2.1, Y_fn p.1 p.2⟫
    have hφ_meas : Measurable φ :=
      continuous_inner.measurable.comp
        (((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub hm_f0).prodMk
          ((hm_g1.sub hm_f1).add ((hm_f0.sub hm_g0).const_smul (1 - α k))))
    have hφ_eq : (fun ω ↦ φ (U ω, V ω)) = fun ω ↦ ⟪eSeq k ω, Y ω⟫ :=
      funext fun ω ↦ by dsimp [φ, U, V, Y]; rw [← he_eq_d k ω]
    rw [← hφ_eq, (integral_indep_prod_eq hU_meas hV_meas hInd (hIID.map_step k) hφ_meas
      (hφ_eq ▸ hinner_int)).2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have h1 := (hOracle.memLp_grad u.1).integrable one_le_two
    have h0 := (hOracle.memLp_grad u.2.1).integrable one_le_two
    let f₁ : Ξ → PrimalSpace n := fun ζ ↦ ∇ (fun y ↦ tf y ζ) u.1 - ∇ f u.1
    let f₂ : Ξ → PrimalSpace n := fun ζ ↦ (1 - α k) • (∇ f u.2.1 - ∇ (fun y ↦ tf y ζ) u.2.1)
    have hf₁ : Integrable f₁ ν := h1.sub (integrable_const _)
    have hf₂ : Integrable f₂ ν := ((integrable_const _).sub h0).smul (1 - α k)
    have hY_int_u : Integrable (fun ζ ↦ Y_fn u ζ) ν := hf₁.add hf₂
    change ∫ ζ, ⟪u.2.2 - ∇ f u.2.1, Y_fn u ζ⟫ ∂ν = 0
    rw [integral_inner hY_int_u]
    have hY_mean : ∫ ζ, Y_fn u ζ ∂ν = 0 := by
      change ∫ ζ, f₁ ζ + f₂ ζ ∂ν = 0
      rw [integral_add hf₁ hf₂]
      have hf₁_eq : ∫ ζ, f₁ ζ ∂ν = 0 := by
        dsimp [f₁]; rw [integral_sub h1 (integrable_const _), integral_const, hOracle.unbiased u.1]
        simp
      have hf₂_eq : ∫ ζ, f₂ ζ ∂ν = 0 := by
        dsimp [f₂]; rw [integral_smul, integral_sub (integrable_const _) h0, integral_const,
          hOracle.unbiased u.2.1]; simp
      rw [hf₁_eq, hf₂_eq, add_zero]
    rw [hY_mean, inner_zero_right]
  have hprob_U : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have hvar_bd : ∫ ω, ‖∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ f (xSeq (k + 1) ω)‖ ^ 2 ∂P ≤
      σ ^ 2 := by
    let ψ₁ : (PrimalSpace n × PrimalSpace n × PrimalSpace n) × Ξ → ℝ :=
      fun p ↦ ‖∇ (fun y ↦ tf y p.2) p.1.1 - ∇ f p.1.1‖ ^ 2
    have hψ₁_meas : Measurable ψ₁ := (hm_g1.sub hm_f1).norm.pow_const 2
    have hP_int := (memLp_two_iff_integrable_sq_norm
      (hg1_meas.sub hfx1_meas).aestronglyMeasurable).mp (hg1_mem.sub hfx1_mem)
    have hres := integral_indep_prod_eq hU_meas hV_meas hInd (hIID.map_step k) hψ₁_meas hP_int
    change ∫ ω, ψ₁ (U ω, V ω) ∂P ≤ σ ^ 2; rw [hres.2]
    calc ∫ u, ∫ ζ, ψ₁ (u, ζ) ∂ν ∂(P.map U)
        ≤ ∫ _, σ ^ 2 ∂(P.map U) :=
          integral_mono hres.1 (integrable_const _) fun u ↦ hOracle.var_le u.1
      _ = σ ^ 2 := by simp
  have hxdiff_int : Integrable (fun ω ↦ ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm
        ((hw_all (k + 1)).1.sub (hw_all k).1).aestronglyMeasurable).mp
      ((hw_all (k + 1)).2.1.sub (hw_all k).2.1)).mono'
      ((hx1_meas.sub hx0_meas).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.sub_apply, Real.norm_of_nonneg (sq_nonneg _)]
        rw [norm_sub_joint_sq]
        exact le_add_of_nonneg_right (sq_nonneg _))
  have hmss_bd : ∫ ω, ‖(∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
      (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ (fun y ↦ tf y (V ω)) (xSeq k ω))‖ ^ 2 ∂P ≤
      L_f ^ 2 * ∫ ω, ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2 ∂P := by
    let ψ₂ : (PrimalSpace n × PrimalSpace n × PrimalSpace n) × Ξ → ℝ := fun p ↦
      ‖(∇ f p.1.2.1 - ∇ f p.1.1) +
        (∇ (fun y ↦ tf y p.2) p.1.1 - ∇ (fun y ↦ tf y p.2) p.1.2.1)‖ ^ 2
    have hψ₂_meas : Measurable ψ₂ := ((hm_f0.sub hm_f1).add (hm_g1.sub hm_g0)).norm.pow_const 2
    have hP_int₂ := (memLp_two_iff_integrable_sq_norm
      ((hfx0_meas.sub hfx1_meas).add (hg1_meas.sub hg0_meas)).aestronglyMeasurable).mp
      ((hfx0_mem.sub hfx1_mem).add (hg1_mem.sub hg0_mem))
    have hres := integral_indep_prod_eq hU_meas hV_meas hInd (hIID.map_step k) hψ₂_meas hP_int₂
    have hψ₃_meas : Measurable (fun u : PrimalSpace n × PrimalSpace n × PrimalSpace n ↦
        L_f ^ 2 * ‖u.1 - u.2.1‖ ^ 2) :=
      ((measurable_fst.sub (measurable_fst.comp measurable_snd)).norm.pow_const 2).const_mul _
    have hInt_U₃ := (integrable_map_measure hψ₃_meas.stronglyMeasurable.aestronglyMeasurable
      hU_meas.aemeasurable).mpr (hxdiff_int.const_mul (L_f ^ 2))
    have hle_u : ∀ u : PrimalSpace n × PrimalSpace n × PrimalSpace n,
        ∫ ζ, ψ₂ (u, ζ) ∂ν ≤ L_f ^ 2 * ‖u.1 - u.2.1‖ ^ 2 := fun u ↦ by
      let Z : Ξ → PrimalSpace n := fun ζ ↦ ∇ (fun y ↦ tf y ζ) u.1 - ∇ (fun y ↦ tf y ζ) u.2.1
      let m_u : PrimalSpace n := ∇ f u.1 - ∇ f u.2.1
      have hZ_int : Integrable Z ν := ((hOracle.memLp_grad u.1).integrable one_le_two).sub
        ((hOracle.memLp_grad u.2.1).integrable one_le_two)
      have hZ_sq : Integrable (fun ζ ↦ ‖Z ζ‖ ^ 2) ν := hMSS.integrable_diff_sq u.1 u.2.1
      have hZ_mean : ∫ ζ, Z ζ ∂ν = m_u := by
        dsimp [Z, m_u]
        rw [integral_sub ((hOracle.memLp_grad u.1).integrable one_le_two)
            ((hOracle.memLp_grad u.2.1).integrable one_le_two),
          hOracle.unbiased u.1, hOracle.unbiased u.2.1]
      have hvar_id : ∫ ζ, ‖Z ζ - m_u‖ ^ 2 ∂ν ≤ ∫ ζ, ‖Z ζ‖ ^ 2 ∂ν := by
        have hcross : Integrable (fun ζ ↦ ⟪Z ζ, m_u⟫) ν :=
          (hZ_int.norm.const_mul ‖m_u‖).mono'
            (hZ_int.aestronglyMeasurable.inner aestronglyMeasurable_const)
            (Filter.Eventually.of_forall fun ζ ↦ by
              rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm (Z ζ) m_u)
        have hZ1 : Integrable (fun ζ ↦ ‖Z ζ‖ ^ 2 - 2 * ⟪Z ζ, m_u⟫) ν :=
          hZ_sq.sub (hcross.const_mul 2)
        have hexp : ∀ ζ, ‖Z ζ - m_u‖ ^ 2 = (‖Z ζ‖ ^ 2 - 2 * ⟪Z ζ, m_u⟫) + ‖m_u‖ ^ 2 :=
          fun ζ ↦ norm_sub_sq_real (Z ζ) m_u
        simp_rw [hexp]
        rw [integral_add hZ1 (integrable_const _), integral_sub hZ_sq (hcross.const_mul 2),
          integral_const_mul, integral_const]
        have hinner_m : ∫ ζ, ⟪Z ζ, m_u⟫ ∂ν = ‖m_u‖ ^ 2 := by
          rw [show (fun ζ ↦ ⟪Z ζ, m_u⟫) = fun ζ ↦ ⟪m_u, Z ζ⟫ from
            funext fun ζ ↦ (real_inner_comm (Z ζ) m_u).symm,
            integral_inner hZ_int m_u, hZ_mean, real_inner_self_eq_norm_sq]
        simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        rw [hinner_m]; linarith [sq_nonneg ‖m_u‖]
      simp_rw [fun ζ ↦ show ψ₂ (u, ζ) = ‖Z ζ - m_u‖ ^ 2 by
        dsimp [ψ₂, Z, m_u]; exact congrArg (· ^ 2) (by abel_nf)]
      exact hvar_id.trans (hMSS.mean_sq_lip u.1 u.2.1)
    change ∫ ω, ψ₂ (U ω, V ω) ∂P ≤ L_f ^ 2 * ∫ ω, ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2 ∂P
    rw [hres.2, ← integral_const_mul,
      ← integral_map hU_meas.aemeasurable hψ₃_meas.stronglyMeasurable.aestronglyMeasurable]
    exact integral_mono hres.1 hInt_U₃ hle_u
  have hY_sq_le : ∀ ω, ‖Y ω‖ ^ 2 ≤
      2 * α k ^ 2 * ‖∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ f (xSeq (k + 1) ω)‖ ^ 2 +
        2 * (1 - α k) ^ 2 * ‖(∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
          (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) -
            ∇ (fun y ↦ tf y (V ω)) (xSeq k ω))‖ ^ 2 := fun ω ↦ by
    set A := α k • (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ f (xSeq (k + 1) ω))
    set B := (1 - α k) • ((∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
      (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ (fun y ↦ tf y (V ω)) (xSeq k ω)))
    have hsplit : Y ω = A + B := by
      dsimp [Y, Y_fn, U, V, A, B]; simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
    rw [hsplit]
    have hnn : 0 ≤ ‖A‖ + ‖B‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith [norm_nonneg (A + B), hnn]) (norm_add_le A B)
    have ha : ‖A‖ ^ 2 = α k ^ 2 * ‖∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) -
        ∇ f (xSeq (k + 1) ω)‖ ^ 2 := by
      dsimp [A]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hb : ‖B‖ ^ 2 = (1 - α k) ^ 2 * ‖(∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
        (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ (fun y ↦ tf y (V ω)) (xSeq k ω))‖ ^ 2 := by
      dsimp [B]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  have hY_int : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤
      2 * α k ^ 2 * σ ^ 2 + 2 * L_f ^ 2 * ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
        mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P := by
    have ht1_int : Integrable (fun ω ↦ 2 * α k ^ 2 *
        ‖∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ f (xSeq (k + 1) ω)‖ ^ 2) P :=
      ((memLp_two_iff_integrable_sq_norm (hg1_meas.sub hfx1_meas).aestronglyMeasurable).mp
        (hg1_mem.sub hfx1_mem)).const_mul (2 * α k ^ 2)
    have ht2_int : Integrable (fun ω ↦ 2 * (1 - α k) ^ 2 *
        ‖(∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
          (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) - ∇ (fun y ↦ tf y (V ω)) (xSeq k ω))‖ ^ 2) P :=
      ((memLp_two_iff_integrable_sq_norm
        ((hfx0_meas.sub hfx1_meas).add (hg1_meas.sub hg0_meas)).aestronglyMeasurable).mp
        ((hfx0_mem.sub hfx1_mem).add (hg1_mem.sub hg0_mem))).const_mul (2 * (1 - α k) ^ 2)
    have hint := integral_mono hY_sq_int (ht1_int.add ht2_int) hY_sq_le
    simp only [Pi.add_apply] at hint
    rw [integral_add ht1_int ht2_int, integral_const_mul, integral_const_mul] at hint
    have hx_le_w : ∫ ω, ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
          mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P := by
      have hwdiff_int := (memLp_two_iff_integrable_sq_norm
        ((hw_all (k + 1)).1.sub (hw_all k).1).aestronglyMeasurable).mp
        ((hw_all (k + 1)).2.1.sub (hw_all k).2.1)
      refine integral_mono hxdiff_int hwdiff_int fun ω ↦ ?_
      dsimp [xSeq]; rw [norm_sub_joint_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hvar_bd (by positivity : 0 ≤ 2 * α k ^ 2)
    have hm2_nn : 0 ≤ ∫ ω, ‖(∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
        (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) -
          ∇ (fun y ↦ tf y (V ω)) (xSeq k ω))‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hm2 : 2 * (1 - α k) ^ 2 * ∫ ω, ‖(∇ f (xSeq k ω) - ∇ f (xSeq (k + 1) ω)) +
        (∇ (fun y ↦ tf y (V ω)) (xSeq (k + 1) ω) -
          ∇ (fun y ↦ tf y (V ω)) (xSeq k ω))‖ ^ 2 ∂P ≤
        2 * L_f ^ 2 * ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
          mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P := by
      have h1a2 : (1 - α k) ^ 2 ≤ 1 := by nlinarith
      calc 2 * (1 - α k) ^ 2 * ∫ ω, _ ∂P
          ≤ 2 * 1 * ∫ ω, _ ∂P := mul_le_mul_of_nonneg_right (by linarith) hm2_nn
        _ ≤ 2 * (L_f ^ 2 * ∫ ω, ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2 ∂P) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hmss_bd zero_le_two
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_le_w (sq_nonneg _))
              zero_le_two
    linarith
  have hexp_sq : ∀ ω, ‖eSeq (k + 1) ω‖ ^ 2 =
      ((1 - α k) ^ 2 * ‖eSeq k ω‖ ^ 2 + 2 * (1 - α k) * ⟪eSeq k ω, Y ω⟫) + ‖Y ω‖ ^ 2 := fun ω ↦ by
    rw [he_rec ω, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]; ring
  have h_e2 : Integrable (fun ω ↦ (1 - α k) ^ 2 * ‖eSeq k ω‖ ^ 2) P := he_sq_int.const_mul _
  have h_c2 : Integrable (fun ω ↦ 2 * (1 - α k) * ⟪eSeq k ω, Y ω⟫) P := hinner_int.const_mul _
  have h_12 : Integrable (fun ω ↦ (1 - α k) ^ 2 * ‖eSeq k ω‖ ^ 2 +
      2 * (1 - α k) * ⟪eSeq k ω, Y ω⟫) P := h_e2.add h_c2
  change ∫ ω, ‖eSeq (k + 1) ω‖ ^ 2 ∂P ≤ _
  simp_rw [hexp_sq]
  rw [integral_add h_12 hY_sq_int, integral_add h_e2 h_c2,
    integral_const_mul, integral_const_mul, hinner_zero, mul_zero, add_zero]
  have h1a_int : (1 - α k) ^ 2 * ∫ ω, ‖eSeq k ω‖ ^ 2 ∂P ≤
      (1 - α k) * ∫ ω, ‖eSeq k ω‖ ^ 2 ∂P :=
    mul_le_mul_of_nonneg_right (by nlinarith : (1 - α k) ^ 2 ≤ 1 - α k)
      (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (‖eSeq k ω‖))
  have h1a_int' : (1 - α k) ^ 2 * ∫ ω, ‖eSeq k ω‖ ^ 2 ∂P ≤
      (1 - α k) * ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P := h1a_int
  linarith

end LemmaC10

/-! ### 4. Lemma C.11: Weighted Error Accumulation of STORM -/

section LemmaC11

private lemma abel_sum_anti_le {μ a : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k)
    (hμ_anti : ∀ k, μ (k + 1) ≤ μ k) (ha_nn : ∀ k, 0 ≤ a k) :
    ∀ {K : ℕ}, 0 < K →
      ∑ k ∈ Finset.range K, μ k * (a k - a (k + 1)) ≤ μ 0 * a 0 := by
  suffices hstrong : ∀ K : ℕ, 0 < K →
      ∑ k ∈ Finset.range K, μ k * (a k - a (k + 1)) ≤ μ 0 * a 0 - μ (K - 1) * a K by
    intro K hK; exact (hstrong K hK).trans (sub_le_self _ (mul_nonneg (hμ_nn (K - 1)) (ha_nn K)))
  intro K hK
  induction K with
  | zero => exact absurd hK (lt_irrefl 0)
  | succ K ih =>
      rcases Nat.eq_zero_or_pos K with rfl | hK_pos
      · simp; linarith
      · rw [Finset.sum_range_succ, Nat.succ_sub_one]
        have ih' := ih hK_pos
        have hstep : μ K ≤ μ (K - 1) := by
          have := hμ_anti (K - 1); rwa [Nat.sub_add_cancel hK_pos] at this
        linarith [mul_le_mul_of_nonneg_right hstep (ha_nn K)]

/-- **Lemma C.11** (`\label{Lemma: Weighted error accumulation of storm}`,
`Eq: weighted cumulative error bound for storm`): weighted cumulative error bound for **MoSSP-R**
under general nonincreasing `μ_k`, proved via Abel summation. -/
theorem avg_weighted_expected_norm_mosspRError_sq_le {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hs : HasStormCoupling μ α L_f)
    {K : ℕ} (hK : 0 < K) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        α k * ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P ≤
      32 * μ 0 * L_f ^ 2 *
          (potentialVal f c h g (ρ 0) (μ 0) w₀ - potentialLowerBound f h g G (μ 0)) / K +
        2 * (∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P) / K +
        32 * μ 0 * L_f ^ 2 / K * ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω) ∂P) +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, 4 * α k ^ 2 * σ ^ 2 := by
  have hw_all := measurable_memLp_mosspR (P := P) hAss hOracle hIID ρ μ α hb.pos_mu β w₀
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  have hdom_all := apply_wSeq_fst_ne_top hAss.proper_h hAss.lsc_h hAss.convex_h hb.pos_mu
    (fun ω ↦ by rw [mosspRIter_zero]; exact hw₀)
    (fun k ω ↦ mosspRIter_succ tf c h g ρ μ α β w₀ ξ₀ ξ k ω)
  let Lval : ℕ → ℝ := fun k ↦
    ∫ ω, potentialVal f c h g (ρ k) (μ k) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω) ∂P
  let Lstar : ℝ := potentialLowerBound f h g G (μ 0)
  let Drift : ℕ → ℝ := fun k ↦ (ρ (k + 1) - ρ k) / 2 * C ^ 2 +
    ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω) ∂P
  let E : ℕ → ℝ := fun k ↦ ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P
  have hstep : ∀ k : ℕ, (α k / 2) * E k ≤ (E k - E (k + 1)) +
      16 * L_f ^ 2 * (μ k * ((Lval k - Lstar) - (Lval (k + 1) - Lstar))) +
      16 * μ 0 * L_f ^ 2 * Drift k + 2 * α k ^ 2 * σ ^ 2 := fun k ↦ by
    have hc10 := expected_norm_mosspRError_succ_le (P := P) hAss hOracle hMSS hIID ρ μ α
      hb.pos_mu β w₀ (hs.pos_alpha k) (hs.alpha_le_one k)
    let P_k := fun ω ↦ potentialVal f c h g (ρ k) (μ k) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω)
    let P_next := fun ω ↦
      potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω)
    let D_k := fun ω ↦
      smoothingDrift (μ k) (μ (k + 1)) C (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω)
    let d_k := (ρ (k + 1) - ρ k) / 2 * C ^ 2
    let E_k := fun ω ↦ ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2
    have hpt_w : ∀ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
        mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ≤
        8 * μ k * (P_k ω - P_next ω + D_k ω + d_k + μ k * E_k ω) := fun ω ↦ by
      dsimp [P_k, P_next, D_k, d_k, E_k]; rw [mosspRIter_succ, mosspRError_def]
      exact norm_jointStep_sub_sq_le_eight_mul hAss (hdom_all k ω) hb.pos_rho0 (hb.rho0_le k)
        (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k) (hb.mu_mul_smooth_le k)
        hb.pos_beta hb.beta_le_one _
    have hw_diff_int := (memLp_two_iff_integrable_sq_norm
      ((hw_all (k + 1)).1.sub (hw_all k).1).aestronglyMeasurable).mp
      ((hw_all (k + 1)).2.1.sub (hw_all k).2.1)
    have h1 : Integrable (fun ω ↦ P_k ω - P_next ω) P := (hInt.1 k).sub (hInt.1 (k + 1))
    have h2 : Integrable (fun ω ↦ P_k ω - P_next ω + D_k ω) P := h1.add (hInt.2.1 k)
    have h3 : Integrable (fun ω ↦ P_k ω - P_next ω + D_k ω + d_k) P := h2.add (integrable_const _)
    have h4 : Integrable (fun ω ↦ P_k ω - P_next ω + D_k ω + d_k + μ k * E_k ω) P :=
      h3.add ((hInt.2.2.1 k).const_mul _)
    have hw_int := integral_mono hw_diff_int (h4.const_mul (8 * μ k)) hpt_w
    change ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
        mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P ≤ _ at hw_int
    rw [integral_const_mul (8 * μ k), integral_add h3 ((hInt.2.2.1 k).const_mul _),
      integral_add h2 (integrable_const _), integral_add h1 (hInt.2.1 k),
      integral_sub (hInt.1 k) (hInt.1 (k + 1)), integral_const_mul (μ k), integral_const] at hw_int
    simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hw_int
    have hdrift_nn : 0 ≤ Drift k := add_nonneg
      (mul_nonneg (div_nonneg (sub_nonneg.mpr (hb.mono_rho k)) zero_le_two) (sq_nonneg C))
      (integral_nonneg fun ω ↦ by
        rw [smoothingDrift_def]
        exact mul_nonneg (div_nonneg (abs_nonneg _) (by positivity))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hμ_le : μ k ≤ μ 0 := antitone_nat_of_succ_le hb.anti_mu (Nat.zero_le k)
    have h16_drift : 16 * μ k * L_f ^ 2 * Drift k ≤ 16 * μ 0 * L_f ^ 2 * Drift k := by gcongr
    have hcoup : 16 * μ k ^ 2 * L_f ^ 2 * E k ≤ (α k / 2) * E k := by
      have hsq := hs.sq_mu_le_alpha k
      have hE_nn : 0 ≤ E k := integral_nonneg fun _ ↦ sq_nonneg _; nlinarith
    rw [show (Lval k - Lstar) - (Lval (k + 1) - Lstar) = Lval k - Lval (k + 1) by ring]
    have hc10' : α k * E k ≤ (E k - E (k + 1)) +
        2 * L_f ^ 2 * ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
          mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P + 2 * α k ^ 2 * σ ^ 2 := by
      dsimp [E] at hc10 ⊢; linarith
    have h2L : 2 * L_f ^ 2 * ∫ ω, ‖mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω -
          mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P ≤
        16 * L_f ^ 2 * (μ k * (Lval k - Lval (k + 1))) +
          16 * μ k * L_f ^ 2 * Drift k + 16 * μ k ^ 2 * L_f ^ 2 * E k := by
      refine (mul_le_mul_of_nonneg_left hw_int (by positivity : 0 ≤ 2 * L_f ^ 2)).trans_eq ?_
      dsimp [Lval, Drift, E, P_k, P_next, D_k, d_k, E_k]; ring
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htele_E : ∑ k ∈ Finset.range K, (E k - E (k + 1)) ≤ E 0 := by
    have htele : ∀ N, ∑ k ∈ Finset.range N, (E k - E (k + 1)) = E 0 - E N := fun N ↦ by
      induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele K]
    linarith [integral_nonneg (μ := P) fun ω ↦
      sq_nonneg (‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ K ω‖)]
  have hL_nn : ∀ k, 0 ≤ Lval k - Lstar := fun k ↦ by
    have hanti := antitone_nat_of_succ_le hb.anti_mu (Nat.zero_le k)
    have hlow : Lstar ≤ Lval k := by
      simpa [Lval] using integral_mono (integrable_const Lstar) (hInt.1 k) fun ω ↦
        potentialVal_ge_potentialLowerBound hAss
          (hb.pos_rho0.trans_le (hb.rho0_le k)).le (hb.pos_mu k) hanti (hdom_all k ω)
    linarith
  have habel := mul_le_mul_of_nonneg_left
    (abel_sum_anti_le (fun k ↦ (hb.pos_mu k).le) hb.anti_mu hL_nn hK)
    (by positivity : 0 ≤ 16 * L_f ^ 2)
  have hL0 : Lval 0 = potentialVal f c h g (ρ 0) (μ 0) w₀ := by
    dsimp [Lval]; simp_rw [mosspRIter_zero]; simp
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hcomb : ∑ k ∈ Finset.range K, (α k / 2) * E k ≤
      16 * μ 0 * L_f ^ 2 * (potentialVal f c h g (ρ 0) (μ 0) w₀ - Lstar) + E 0 +
        16 * μ 0 * L_f ^ 2 * ∑ k ∈ Finset.range K, Drift k +
        ∑ k ∈ Finset.range K, 2 * α k ^ 2 * σ ^ 2 := by rw [hL0] at habel; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * (K : ℝ)⁻¹)
  have hlhs : 2 * (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (α k / 2) * E k =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, α k * E k := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : 2 * (K : ℝ)⁻¹ * (16 * μ 0 * L_f ^ 2 * (potentialVal f c h g (ρ 0) (μ 0) w₀ - Lstar) +
      E 0 + 16 * μ 0 * L_f ^ 2 * ∑ k ∈ Finset.range K, Drift k +
      ∑ k ∈ Finset.range K, 2 * α k ^ 2 * σ ^ 2) =
      32 * μ 0 * L_f ^ 2 * (potentialVal f c h g (ρ 0) (μ 0) w₀ - Lstar) / K +
        2 * E 0 / K + 32 * μ 0 * L_f ^ 2 / K * ∑ k ∈ Finset.range K, Drift k +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, 4 * α k ^ 2 * σ ^ 2 := by
    rw [mul_add, mul_add, mul_add]
    congr 1
    · congr 1
      · congr 1 <;> ring
      · ring
    · rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, hrhs] at hmul; exact hmul

/-- **Lemma C.11** (`\label{Lemma: Weighted error accumulation of storm}`,
`Eq: weighted cumulative error bound under constant parameters for storm`): constant-parameter
cumulative error bound for **MoSSP-R**. -/
theorem avg_expected_norm_mosspRError_sq_le_const {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ β ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hs : HasStormCoupling μ α L_f)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst) {K : ℕ} (hK : 0 < K) (w₀ : JointSpace n)
    (hw₀ : h w₀.fst ≠ ⊤) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P ≤
      32 * μConst * L_f ^ 2 *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) /
          (αConst * K) +
        2 * (∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P) / (αConst * K) +
        4 * αConst * σ ^ 2 := by
  have hw := avg_weighted_expected_norm_mosspRError_sq_le (P := P) hAss hOracle hMSS hIID hb hs hK
    w₀ hw₀
  have hα_pos : 0 < αConst := hα_const 0 ▸ hs.pos_alpha 0
  have hdrift0 : ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
      ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hρ_const (k + 1), hρ_const k, hμ_const (k + 1), hμ_const k, sub_self, zero_div, zero_mul,
      zero_add]; simp [smoothingDrift_self]
  have hsum_α : ∑ k ∈ Finset.range K, 4 * α k ^ 2 * σ ^ 2 = (K : ℝ) * (4 * αConst ^ 2 * σ ^ 2) := by
    have hcongr : ∑ k ∈ Finset.range K, 4 * α k ^ 2 * σ ^ 2 =
        ∑ _k ∈ Finset.range K, 4 * αConst ^ 2 * σ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hα_const k]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlhs_eq : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        α k * ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P =
      αConst * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P) := by
    have hcongr : ∑ k ∈ Finset.range K,
          α k * ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P =
        ∑ k ∈ Finset.range K,
          αConst * ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hα_const k]
    rw [hcongr, ← Finset.mul_sum]; ring
  rw [hlhs_eq, hρ_const 0, hμ_const 0, hdrift0, mul_zero, add_zero, hsum_α] at hw
  have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hα_pos.le)
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hα_ne : αConst ≠ 0 := hα_pos.ne'
  exact (hmul.trans_eq' (by field_simp)).trans_eq (by field_simp)

end LemmaC11

end Papers.arxiv_2605_29635

end
