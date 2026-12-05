module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2605_24939.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Dynamic Programming Principle, Performance Difference, and Sandwich Inequality

Entropy-regularized optimal Bellman operator, Banach contraction fixed point `optimalValueFun`,
optimal action-value function `optimalQFun`, optimal softmax policy `optimalPolicy`, the dynamic
programming principle, the regularized performance difference identity, proximal Boltzmann
policies, and the KL-regularized sandwich inequality for `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.bellmanOptOp`, `contractingWith_bellmanOptOp`, `optimalValueFun`,
  `optimalQFun`, `optimalPolicy`, `optimalValueRho`: optimal regularized Bellman operator, its
  Banach contraction fixed point, optimal action-value function, and optimal softmax policy.
- `Papers.arxiv_2605_24939.optimalValueFun_bellman`, `optimalValueFun_unique`,
  `optimalValueFun_eq_valueFun_optimalPolicy`, `optimalValueFun_le_valueFun`,
  `optimalValueFun_le_markovPolicy`: dynamic programming principle and global optimality.
- `Papers.arxiv_2605_24939.performance_diff_state`, `performance_diff`: entropy-regularized
  performance difference identity.
- `Papers.arxiv_2605_24939.proximalLogit`, `proximalPolicy`, `sandwich_general_bound`,
  `valueGap_eq_klDiv_optimal`, `sandwich_inequality`: proximal Boltzmann policy and KL sandwich
  inequality.

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `\label{thm:app:dpp}` (`L1741–1758`): `bellmanOptOp`, `contractingWith_bellmanOptOp`,
  `optimalValueFun`, `optimalQFun`, `optimalPolicy`, `optimalPolicy_is_softmax`,
  `optimalValueFun_bellman`, `optimalValueFun_unique`, `optimalValueFun_eq_valueFun_optimalPolicy`,
  `optimalValueFun_le_valueFun`, `optimalValueFun_le_markovPolicy`.
- `\label{lem:app:mdp:performance_diff}` (`L635–642`): `performance_diff_state`, `performance_diff`.
- `\label{eq:app:mdp:proximal_policy}` & `\label{lem:sandwich-inequality}` (`L645–938`):
  `softmaxPolicy_add_stateFun`, `proximalLogit`, `proximalPolicy`, `proximalPolicy_density`,
  `sandwich_general_bound`, `valueGap_eq_klDiv_optimal`, `sandwich_inequality`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_24939

section Helpers

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private lemma abs_coe_le_norm {X : Type*} [MeasurableSpace X] (f : BoundedBorelMap X ℝ) (x : X) :
    |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x

private lemma isFiniteMeasure_occupancyMeasure (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsFiniteMeasure ρ]
    (π : Kernel S A) [IsMarkovKernel π] : IsFiniteMeasure (occupancyMeasure P γ ρ π) := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  refine ⟨?_⟩
  rw [occupancyMeasure_def, Measure.bind_apply .univ (occupancyKernel P γ π).aemeasurable]
  simp [measure_lt_top]

private lemma integrable_slice (g : BoundedBorelMap (S × A) ℝ) (s : S)
    (m : Measure A) [IsFiniteMeasure m] : Integrable (fun a ↦ g (s, a)) m :=
  ((BoundedBorelMap.compL (fun a ↦ (s, a))
    (measurable_const.prodMk measurable_id) g).integrable m).congr (.of_forall fun _ ↦ by simp)

private lemma integrable_exp_slice (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) : Integrable (fun a ↦ Real.exp (f (s, a))) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp
    (f.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (Real.exp ‖f‖) (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_coe_le_norm f (s, a))))

private lemma abs_integral_bounded_le {β : Type*} [MeasurableSpace β]
    (m : Measure β) [IsProbabilityMeasure m] (V : BoundedBorelMap β ℝ) : |∫ y, V y ∂m| ≤ ‖V‖ :=
  (abs_integral_le_integral_abs.trans
    (integral_mono (V.integrable m).abs (integrable_const _) (abs_coe_le_norm V))).trans (by simp)

private def kernelIntegralBB {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (V : BoundedBorelMap β ℝ) : BoundedBorelMap α ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ ∫ y, V y ∂κ x)
    (MeasureTheory.StronglyMeasurable.integral_kernel V.measurable.stronglyMeasurable).measurable
    ⟨‖V‖, norm_nonneg V, fun x ↦ by simpa [Real.norm_eq_abs] using abs_integral_bounded_le (κ x) V⟩

@[simp] private lemma kernelIntegralBB_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (V : BoundedBorelMap β ℝ) (x : α) :
    kernelIntegralBB κ V x = ∫ y, V y ∂κ x := BoundedBorelMap.ofFunction_apply _ _ _ x

private lemma kernelIntegralBB_prod_id (π : Kernel S A) [IsMarkovKernel π]
    (g : BoundedBorelMap (S × A) ℝ) (s : S) :
    kernelIntegralBB (Kernel.id ×ₖ π) g s = ∫ a, g (s, a) ∂(π s) := by
  rw [kernelIntegralBB_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  exact MeasureTheory.integral_map (by fun_prop : Measurable (Prod.mk s)).aemeasurable
    g.measurable.aestronglyMeasurable

private def stepBackup (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    BoundedBorelMap (S × A) ℝ := c + γ • kernelIntegralBB P V

@[simp] private lemma stepBackup_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) (a : A) :
    stepBackup P c γ V (s, a) = c (s, a) + γ * ∫ s', V s' ∂P (s, a) := by simp [stepBackup]

private def toReal_klDiv_softmaxPolicy_bounded (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) : BoundedBorelMap S ℝ :=
  kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f) (logSoftmaxDensity μ f - logSoftmaxDensity μ h)

private lemma toReal_klDiv_softmaxPolicy_bounded_apply (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) :
    toReal_klDiv_softmaxPolicy_bounded μ f h s =
      (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal := by
  rw [toReal_klDiv_softmaxPolicy_bounded, kernelIntegralBB_prod_id,
    toReal_klDiv_softmaxPolicy_softmaxPolicy]
  exact integral_congr_ae (.of_forall fun _ ↦ rfl)

private lemma gibbs_variational_step (μ : Measure A) [IsProbabilityMeasure μ]
    (Q : BoundedBorelMap (S × A) ℝ) {τ : ℝ} (hτ : 0 < τ) (s : S) :
    (∀ (m : Measure A) [IsProbabilityMeasure m], klDiv m μ ≠ ∞ →
        -τ * Real.log (∫ a, Real.exp (-Q (s, a) / τ) ∂μ) ≤
          ∫ a, Q (s, a) ∂m + τ * (klDiv m μ).toReal) ∧
      -τ * Real.log (∫ a, Real.exp (-Q (s, a) / τ) ∂μ) =
        ∫ a, Q (s, a) ∂(softmaxPolicy μ (-(τ⁻¹) • Q) s) +
          τ * (klDiv (softmaxPolicy μ (-(τ⁻¹) • Q) s) μ).toReal := by
  let Φ : A → ℝ := fun a ↦ Q (s, a) / τ
  have hΦ_meas : AEMeasurable Φ μ :=
    ((Q.measurable.comp (measurable_const.prodMk measurable_id)).div_const τ).aemeasurable
  have hΦ_bdd : ∃ M : ℝ, ∀ᵐ a ∂μ, M ≤ Φ a := ⟨-‖Q‖ / τ, .of_forall fun a ↦
    div_le_div_of_nonneg_right (neg_le_of_abs_le (abs_coe_le_norm Q (s, a))) hτ.le⟩
  have hZ : gibbsPartition μ Φ = ∫ a, Real.exp (-Q (s, a) / τ) ∂μ :=
    (gibbsPartition_eq_integral μ Φ).trans (integral_congr_ae (.of_forall fun _ ↦ by
      simp [Φ, neg_div]))
  have hpol : softmaxPolicy μ (-(τ⁻¹) • Q) s = gibbsPosterior μ Φ := by
    have hZ' : softmaxPartition μ (-(τ⁻¹) • Q) s = gibbsPartition μ Φ := by
      rw [softmaxPartition_def, hZ]; refine integral_congr_ae (.of_forall fun a ↦ ?_)
      dsimp only; rw [BoundedBorelMap.smul_apply, smul_eq_mul]; congr 1; ring
    rw [softmaxPolicy_apply, gibbsPosterior_def, weightedGibbsPosterior_def]; congr 1; ext a
    rw [weightedGibbsDensity_apply, ← gibbsPartition_def, ← hZ', weightedGibbsLikelihood_apply,
      one_mul, softmaxDensity_def, BoundedBorelMap.smul_apply, smul_eq_mul, neg_mul]
    congr 3; ring
  have hscale : ∀ x y : ℝ, τ * (x + τ⁻¹ * y) = y + τ * x := fun x y ↦ by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul, add_comm]
  refine ⟨fun m _ hm ↦ ?_, ?_⟩
  · have hΦ_int : Integrable Φ m := by
      simpa [Φ, div_eq_mul_inv] using (integrable_slice Q s m).mul_const τ⁻¹
    have hle : -Real.log (∫ a, Real.exp (-Q (s, a) / τ) ∂μ) ≤
        (klDiv m μ).toReal + τ⁻¹ * ∫ a, Q (s, a) ∂m := by
      have hle0 := InformationTheory.neg_log_gibbsPartition_le_toReal_klDiv_add_integral
        hΦ_meas hΦ_bdd hΦ_int hm
      rw [hZ] at hle0
      simpa [Φ, div_eq_inv_mul, integral_const_mul] using hle0
    linarith [mul_le_mul_of_nonneg_left hle hτ.le, hscale (klDiv m μ).toReal (∫ a, Q (s, a) ∂m)]
  · have hg : (klDiv (softmaxPolicy μ (-(τ⁻¹) • Q) s) μ).toReal +
        τ⁻¹ * ∫ a, Q (s, a) ∂(softmaxPolicy μ (-(τ⁻¹) • Q) s) =
        -Real.log (∫ a, Real.exp (-Q (s, a) / τ) ∂μ) := by
      have hg0 := InformationTheory.toReal_klDiv_gibbsPosterior_add_integral hΦ_meas hΦ_bdd
      rw [← hpol, hZ] at hg0; simpa [Φ, div_eq_inv_mul, integral_const_mul] using hg0
    linarith [congrArg (τ * ·) hg, hscale (klDiv (softmaxPolicy μ (-(τ⁻¹) • Q) s) μ).toReal
      (∫ a, Q (s, a) ∂(softmaxPolicy μ (-(τ⁻¹) • Q) s))]

private lemma summable_discounted_kernelIntegral (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (W : BoundedBorelMap S ℝ) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t * ∫ s', W s' ∂((policyTransition P π ^ t) s)) := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ γ ^ t * ‖W‖)
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖W‖) fun t ↦ ?_
  have := isMarkovKernel_policyTransition_pow P π t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_integral_bounded_le _ W) (pow_nonneg hγ₀ t)

private lemma discounted_telescoping_tsum (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (G ψ V : BoundedBorelMap S ℝ)
    (hG : ∀ s, G s = ψ s - (V s - γ * ∫ s', V s' ∂policyTransition P π s)) (s₀ : S) :
    (1 - γ)⁻¹ * ∫ s, G s ∂(occupancyKernel P γ π s₀) =
      (∑' t : ℕ, γ ^ t * ∫ s, ψ s ∂((policyTransition P π ^ t) s₀)) - V s₀ := by
  let κ := policyTransition P π
  let a : ℕ → ℝ := fun t ↦ γ ^ t * ∫ s, V s ∂((κ ^ t) s₀)
  rw [integral_occupancyKernel P hγ₀ hγ₁ π s₀ G, ← mul_assoc,
    inv_mul_cancel₀ (sub_pos.mpr hγ₁).ne', one_mul]
  have hterm : ∀ t : ℕ, γ ^ t * ∫ s, G s ∂((κ ^ t) s₀) =
      γ ^ t * ∫ s, ψ s ∂((κ ^ t) s₀) - (a t - a (t + 1)) := fun t ↦ by
    have := isMarkovKernel_policyTransition_pow P π t
    have := isMarkovKernel_policyTransition_pow P π (t + 1)
    have hκ_int : Integrable (fun s' ↦ γ * ∫ s'', V s'' ∂κ s') ((κ ^ t) s₀) :=
      ((γ • kernelIntegralBB κ V).integrable _).congr (.of_forall fun _ ↦ by simp)
    rw [integral_congr_ae (.of_forall hG), integral_sub (ψ.integrable _)
      (((V - γ • kernelIntegralBB κ V).integrable _).congr (.of_forall fun _ ↦ by simp [κ])),
      mul_sub, integral_sub (V.integrable _) hκ_int, integral_const_mul]
    dsimp only [a]; rw [show κ ^ (t + 1) = κ ∘ₖ (κ ^ t) from _root_.pow_succ' κ t,
      Kernel.integral_comp (V.integrable _), _root_.pow_succ' γ t]; ring
  have hs_ψ := summable_discounted_kernelIntegral P π hγ₀ hγ₁ ψ s₀
  have hsV : Summable a := summable_discounted_kernelIntegral P π hγ₀ hγ₁ V s₀
  have hshift : Summable (fun t ↦ a (t + 1)) := hsV.comp_injective fun _ _ h ↦ Nat.succ.inj h
  rw [tsum_congr hterm, hs_ψ.tsum_sub (hsV.sub hshift), hsV.tsum_sub hshift,
    hsV.tsum_eq_zero_add, add_sub_cancel_right]
  simp [a, κ, pow_zero, show (1 : Kernel S S) s₀ = Measure.dirac s₀ from Kernel.id_apply s₀,
    MeasureTheory.integral_dirac' _ s₀ V.measurable.stronglyMeasurable]

end Helpers

/-! ### Dynamic Programming Principle -/

section DPP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (P : Kernel (S × A) S) [IsMarkovKernel P]
  (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ)

section BellmanOp

variable (hτ : 0 < τ) (μ : Measure A) [IsProbabilityMeasure μ]

/-- Entropy-regularized Bellman optimality operator on `BoundedBorelMap S ℝ`. -/
def bellmanOptOp (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  let f := -(τ⁻¹) • stepBackup P c γ V
  BoundedBorelMap.ofFunction (fun s ↦ -τ * Real.log (softmaxPartition μ f s))
    ((Real.measurable_log.comp (measurable_softmaxPartition μ f)).const_mul (-τ))
    ⟨‖c‖ + γ * ‖V‖, add_nonneg (norm_nonneg c) (mul_nonneg hγ₀ (norm_nonneg V)), fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hτ]
      have hf : ‖f‖ ≤ τ⁻¹ * (‖c‖ + γ * ‖V‖) := by
        refine (BoundedBorelMap.norm_le (mul_nonneg (inv_nonneg.mpr hτ.le)
          (add_nonneg (norm_nonneg c) (mul_nonneg hγ₀ (norm_nonneg V))))).mpr fun ⟨s', a'⟩ ↦ ?_
        rw [Real.norm_eq_abs, BoundedBorelMap.smul_apply, stepBackup_apply, smul_eq_mul, abs_mul,
          abs_neg, abs_of_pos (inv_pos.mpr hτ)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (inv_nonneg.mpr hτ.le)
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (abs_coe_le_norm c (s', a'))
          (mul_le_mul_of_nonneg_left (abs_integral_bounded_le (P (s', a')) V) hγ₀)
      exact (mul_le_mul_of_nonneg_left ((abs_log_softmaxPartition_le μ f s).trans hf)
        hτ.le).trans_eq (by rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul])⟩

@[simp] theorem bellmanOptOp_apply (V : BoundedBorelMap S ℝ) (s : S) :
    bellmanOptOp P c γ τ hγ₀ hτ μ V s =
      -τ * Real.log (∫ a, Real.exp (-(c (s, a) + γ * ∫ s', V s' ∂P (s, a)) / τ) ∂μ) := by
  change BoundedBorelMap.ofFunction _ _ _ s = _
  rw [BoundedBorelMap.ofFunction_apply, softmaxPartition_def]
  congr 2; refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only; rw [BoundedBorelMap.smul_apply, stepBackup_apply, smul_eq_mul]; congr 1; ring

/-- Pointwise monotonicity of `bellmanOptOp`. -/
theorem bellmanOptOp_mono {V W : BoundedBorelMap S ℝ} (hVW : ∀ s, V s ≤ W s) (s : S) :
    bellmanOptOp P c γ τ hγ₀ hτ μ V s ≤ bellmanOptOp P c γ τ hγ₀ hτ μ W s := by
  let fV := -(τ⁻¹) • stepBackup P c γ V
  let fW := -(τ⁻¹) • stepBackup P c γ W
  have hle : softmaxPartition μ fW s ≤ softmaxPartition μ fV s := by
    rw [softmaxPartition_def, softmaxPartition_def]
    refine integral_mono (integrable_exp_slice μ fW s) (integrable_exp_slice μ fV s) fun a ↦
      Real.exp_le_exp.mpr ?_
    simp only [fW, fV, BoundedBorelMap.smul_apply, stepBackup_apply, smul_eq_mul, neg_mul,
      neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hτ.le)
    linarith [mul_le_mul_of_nonneg_left
      (integral_mono (V.integrable (P (s, a))) (W.integrable (P (s, a))) hVW) hγ₀]
  have hEq : ∀ X, bellmanOptOp P c γ τ hγ₀ hτ μ X s =
      -τ * Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ X) s) :=
    fun X ↦ BoundedBorelMap.ofFunction_apply _ _ _ s
  rw [hEq V, hEq W]; nlinarith [Real.log_le_log (softmaxPartition_pos μ fW s) hle, hτ]

/-- Supremum-norm Lipschitz bound `‖T^* V - T^* W‖ ≤ γ * ‖V - W‖` for `bellmanOptOp`. -/
theorem norm_bellmanOptOp_sub_le (V W : BoundedBorelMap S ℝ) :
    ‖bellmanOptOp P c γ τ hγ₀ hτ μ V - bellmanOptOp P c γ τ hγ₀ hτ μ W‖ ≤ γ * ‖V - W‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
  have hEq : ∀ X, bellmanOptOp P c γ τ hγ₀ hτ μ X s =
      -τ * Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ X) s) :=
    fun X ↦ BoundedBorelMap.ofFunction_apply _ _ _ s
  rw [hEq V, hEq W]
  have hstep : ∀ X Y : BoundedBorelMap S ℝ, ‖Y - X‖ = ‖V - W‖ →
      Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ X) s) ≤
        γ * ‖V - W‖ / τ + Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ Y) s) := by
    intro X Y hnorm
    let fX := -(τ⁻¹) • stepBackup P c γ X
    let fY := -(τ⁻¹) • stepBackup P c γ Y
    have hpart_le : softmaxPartition μ fX s ≤
        Real.exp (γ * ‖V - W‖ / τ) * softmaxPartition μ fY s := by
      rw [softmaxPartition_def, softmaxPartition_def, ← integral_const_mul]
      refine integral_mono (integrable_exp_slice μ fX s)
        ((integrable_exp_slice μ fY s).const_mul _) fun a ↦ ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hd : stepBackup P c γ Y (s, a) - stepBackup P c γ X (s, a) ≤ γ * ‖V - W‖ := by
        have hsub : ∫ s', (Y - X) s' ∂P (s, a) = ∫ s', Y s' ∂P (s, a) - ∫ s', X s' ∂P (s, a) :=
          integral_sub (Y.integrable (P (s, a))) (X.integrable (P (s, a)))
        have heq : stepBackup P c γ Y (s, a) - stepBackup P c γ X (s, a) =
            γ * ∫ s', (Y - X) s' ∂P (s, a) := by
          rw [stepBackup_apply, stepBackup_apply]; linarith [congrArg (γ * ·) hsub]
        rw [heq, ← hnorm]
        exact (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg hγ₀]
          exact mul_le_mul_of_nonneg_left (abs_integral_bounded_le _ (Y - X)) hγ₀)
      have hmul := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hτ.le)
      simp only [fX, fY, BoundedBorelMap.smul_apply, smul_eq_mul, neg_mul, div_eq_inv_mul]
      linarith
    have hlog := Real.log_le_log (softmaxPartition_pos μ fX s) hpart_le
    rwa [Real.log_mul (Real.exp_pos _).ne' (softmaxPartition_pos μ fY s).ne', Real.log_exp] at hlog
  have h1 := hstep V W (norm_sub_rev W V)
  have h2 := hstep W V rfl
  rw [show -τ * Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ V) s) -
      -τ * Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ W) s) =
      τ * (Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ W) s) -
        Real.log (softmaxPartition μ (-(τ⁻¹) • stepBackup P c γ V) s)) by ring,
    abs_mul, abs_of_pos hτ]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hτ.le).trans_eq
    (mul_div_cancel₀ _ hτ.ne')

/-- Variational Bellman characterization of `bellmanOptOp V` via Gibbs duality. -/
theorem isLeast_bellmanOptOp (V : BoundedBorelMap S ℝ) (s : S) :
    IsLeast ((fun m : Measure A ↦
        ∫ a, (c (s, a) + γ * ∫ s', V s' ∂P (s, a)) ∂m + τ * (klDiv m μ).toReal) ''
      {m : Measure A | IsProbabilityMeasure m ∧ klDiv m μ ≠ ∞})
      (bellmanOptOp P c γ τ hγ₀ hτ μ V s) := by
  let Q := stepBackup P c γ V
  have hg := gibbs_variational_step μ Q hτ s
  have hlog : -τ * Real.log (∫ a, Real.exp (-Q (s, a) / τ) ∂μ) =
      bellmanOptOp P c γ τ hγ₀ hτ μ V s := by
    rw [bellmanOptOp_apply]; congr 2; exact integral_congr_ae (.of_forall fun _ ↦ by simp [Q])
  rw [← hlog]
  refine ⟨⟨softmaxPolicy μ (-(τ⁻¹) • Q) s, ⟨inferInstance, klDiv_softmaxPolicy_mu_ne_top μ _ s⟩,
    ?_⟩, ?_⟩
  · dsimp only; rw [hg.2]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp [Q])
  · rintro _ ⟨m, ⟨_, hm_kl⟩, rfl⟩
    exact (hg.1 m hm_kl).trans_eq (by
      congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp [Q]))

end BellmanOp

variable (hγ₁ : γ < 1) (hτ : 0 < τ) (μ : Measure A) [IsProbabilityMeasure μ]

include P c γ τ hγ₀ hγ₁ hτ μ in
/-- For `γ ∈ [0, 1)` and `τ > 0`, `bellmanOptOp` is a `γ`-contraction on `BoundedBorelMap S ℝ`. -/
theorem contractingWith_bellmanOptOp :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (bellmanOptOp P c γ τ hγ₀ hτ μ) :=
  ⟨Subtype.coe_lt_coe.mp hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun V W ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_bellmanOptOp_sub_le P c γ τ hγ₀ hτ μ V W⟩

/-- Optimal regularized value function `V_τ^*` as the Banach fixed point of `bellmanOptOp`. -/
def optimalValueFun : BoundedBorelMap S ℝ :=
  (contractingWith_bellmanOptOp P c γ τ hγ₀ hγ₁ hτ μ).fixedPoint (bellmanOptOp P c γ τ hγ₀ hτ μ)

@[simp] theorem bellmanOptOp_optimalValueFun :
    bellmanOptOp P c γ τ hγ₀ hτ μ (optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ) =
      optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ :=
  (contractingWith_bellmanOptOp P c γ τ hγ₀ hγ₁ hτ μ).fixedPoint_isFixedPt

/-- Any fixed point of `bellmanOptOp` in `BoundedBorelMap S ℝ` equals `optimalValueFun`. -/
theorem optimalValueFun_eq_of_isFixedPt {V : BoundedBorelMap S ℝ}
    (hV : bellmanOptOp P c γ τ hγ₀ hτ μ V = V) : V = optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ :=
  (contractingWith_bellmanOptOp P c γ τ hγ₀ hγ₁ hτ μ).fixedPoint_unique hV

/-- Optimal regularized action-value function `Q_τ^*(s, a) = c(s, a) + γ ∫ V_τ^*(s') P(ds'|s,a)`. -/
def optimalQFun : BoundedBorelMap (S × A) ℝ :=
  stepBackup P c γ (optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ)

@[simp] theorem optimalQFun_apply (s : S) (a : A) :
    optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a) =
      c (s, a) + γ * ∫ s', optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s' ∂P (s, a) :=
  stepBackup_apply P c γ (optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ) s a

/-- Optimal softmax policy `π_τ^* = softmaxPolicy μ (-(τ⁻¹) • Q_τ^*)`. -/
def optimalPolicy : Kernel S A :=
  softmaxPolicy μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)

theorem optimalPolicy_def :
    optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ =
      softmaxPolicy μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) := by rfl

/-- `optimalPolicy` is a Markov kernel. -/
instance instIsMarkovKernelOptimalPolicy :
    IsMarkovKernel (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ) := by rw [optimalPolicy_def]; infer_instance

/-- Expected optimal value `V_τ^*(ρ) = ∫ V_τ^*(s) ∂ρ` under initial distribution `ρ`. -/
def optimalValueRho (ρ : Measure S) : ℝ :=
  ∫ s, optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s ∂ρ

theorem optimalValueRho_def (ρ : Measure S) :
    optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ =
      ∫ s, optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s ∂ρ := by rfl

/-- Radon–Nikodym density `exp(-(Q_τ^*(s,a) - V_τ^*(s))/τ)` of `optimalPolicy` w.r.t. `μ`. -/
theorem softmaxDensity_optimalPolicy (s : S) (a : A) :
    softmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) s a =
      Real.exp (-(optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a) -
        optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s) / τ) := by
  have hbell := congrArg (fun V : BoundedBorelMap S ℝ ↦ V s)
    (bellmanOptOp_optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ)
  rw [show bellmanOptOp P c γ τ hγ₀ hτ μ (optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ) s =
      -τ * Real.log (softmaxPartition μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) s) from
    BoundedBorelMap.ofFunction_apply _ _ _ s] at hbell
  have hdiv : -optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s / τ =
      Real.log (softmaxPartition μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) s) := by
    rw [← hbell]; field_simp [hτ.ne']
  rw [softmaxDensity_def, show softmaxPartition μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) s =
    Real.exp (-optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s / τ) by
      rw [hdiv, Real.exp_log (softmaxPartition_pos μ _ s)], ← Real.exp_neg, ← Real.exp_add]
  congr 1; simp only [BoundedBorelMap.smul_apply, smul_eq_mul]; field_simp [hτ.ne']; ring

/-- Log-density `-(Q_τ^*(s,a) - V_τ^*(s))/τ` of `optimalPolicy` w.r.t. `μ`. -/
theorem logSoftmaxDensity_optimalPolicy (s : S) (a : A) :
    logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) (s, a) =
      -(optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a) -
        optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s) / τ := by
  rw [← log_softmaxDensity_eq, softmaxDensity_optimalPolicy, Real.log_exp]

/-- Explicit exponential-tilting representation `π_τ^*(da|s) = exp(-(Q^* - V^*)/τ) μ(da)`. -/
theorem optimalPolicy_is_softmax (s : S) :
    optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s =
      μ.withDensity (fun a ↦ ENNReal.ofReal (Real.exp
        (-(optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a) -
          optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s) / τ))) := by
  rw [optimalPolicy_def, softmaxPolicy_apply]; congr 1; ext a; rw [softmaxDensity_optimalPolicy]

/-- **Dynamic programming principle**: `V_τ^*` satisfies the log-partition Bellman equation,
lower-bounds every probability kernel step cost plus KL penalty, and achieves equality at
`optimalPolicy`. -/
theorem optimalValueFun_bellman (s : S) :
    optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s =
        -τ * Real.log (∫ a, Real.exp (-optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a) / τ) ∂μ) ∧
      (∀ (m : Measure A) [IsProbabilityMeasure m], klDiv m μ ≠ ∞ →
        optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s ≤
          ∫ a, (c (s, a) + γ * ∫ s', optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s' ∂P (s, a)) ∂m +
            τ * (klDiv m μ).toReal) ∧
      optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s =
        ∫ a, (c (s, a) + γ * ∫ s', optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s' ∂P (s, a))
            ∂(optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s) +
          τ * (klDiv (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s) μ).toReal := by
  let QStar := optimalQFun P c γ τ hγ₀ hγ₁ hτ μ
  have hbell := congrArg (fun V : BoundedBorelMap S ℝ ↦ V s)
    (bellmanOptOp_optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ)
  rw [bellmanOptOp_apply] at hbell
  have heq : optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s =
      -τ * Real.log (∫ a, Real.exp (-QStar (s, a) / τ) ∂μ) := by
    rw [← hbell]; congr 2; exact integral_congr_ae (.of_forall fun _ ↦ by simp [QStar])
  have hg := gibbs_variational_step μ QStar hτ s
  refine ⟨heq, fun m _ hm ↦ (heq.trans_le (hg.1 m hm)).trans_eq ?_,
    heq.trans (hg.2.trans ?_)⟩
  · congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp [QStar])
  · rw [← optimalPolicy_def]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp [QStar])

/-- Uniqueness of `optimalValueFun` among bounded Borel solutions of the variational Bellman
equation. -/
theorem optimalValueFun_unique {V : BoundedBorelMap S ℝ}
    (hV : ∀ s, V s = sInf ((fun m : Measure A ↦
        ∫ a, (c (s, a) + γ * ∫ s', V s' ∂P (s, a)) ∂m + τ * (klDiv m μ).toReal) ''
      {m : Measure A | IsProbabilityMeasure m ∧ klDiv m μ ≠ ∞})) :
    V = optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ := by
  refine optimalValueFun_eq_of_isFixedPt P c γ τ hγ₀ hγ₁ hτ μ ?_
  ext s; rw [← (isLeast_bellmanOptOp P c γ τ hγ₀ hτ μ V s).csInf_eq, ← hV s]

/-- The value function of `optimalPolicy` coincides with `optimalValueFun`. -/
theorem optimalValueFun_eq_valueFun_optimalPolicy :
    optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ =
      valueFun P c γ τ hγ₀ hγ₁ μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) := by
  let fStar := -(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ
  let VStar := optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ
  have hstep : ∀ s, (0 : BoundedBorelMap S ℝ) s = policyExpectedStepCost c τ μ fStar s -
      (VStar s - γ * ∫ s', VStar s' ∂policyTransition P (softmaxPolicy μ fStar) s) := fun s ↦ by
    have hlog : ∀ a, c (s, a) + τ * logSoftmaxDensity μ fStar (s, a) =
        VStar s - γ * ∫ s', VStar s' ∂P (s, a) := fun a ↦ by
      rw [logSoftmaxDensity_optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s a, optimalQFun_apply]
      field_simp [hτ.ne']; ring
    have hintV : Integrable (fun a ↦ γ * ∫ s', VStar s' ∂P (s, a)) (softmaxPolicy μ fStar s) :=
      (integrable_slice (γ • kernelIntegralBB P VStar) s _).congr (.of_forall fun _ ↦ by simp)
    rw [BoundedBorelMap.zero_apply, policyExpectedStepCost_apply,
      integral_congr_ae (.of_forall hlog), integral_sub (integrable_const _) hintV, integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      ← integral_policyTransition P (softmaxPolicy μ fStar) s (VStar.integrable _), sub_self]
  ext s
  have htel := discounted_telescoping_tsum P (softmaxPolicy μ fStar) hγ₀ hγ₁ 0
    (policyExpectedStepCost c τ μ fStar) VStar hstep s
  simp only [BoundedBorelMap.zero_apply, integral_zero, mul_zero] at htel
  rw [valueFun_eq_tsum]; exact (sub_eq_zero.mp htel.symm).symm

theorem optimalQFun_eq_qValueFun_optimalPolicy :
    optimalQFun P c γ τ hγ₀ hγ₁ hτ μ =
      qValueFun P c γ τ hγ₀ hγ₁ μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) := by
  ext ⟨s, a⟩; rw [optimalQFun_apply, qValueFun_apply, optimalValueFun_eq_valueFun_optimalPolicy]

/-- Expected optimal value equals `valueRho` at `optimalPolicy`. -/
theorem optimalValueRho_eq_valueRho_optimalPolicy (ρ : Measure S) :
    optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ =
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) := by
  rw [optimalValueRho_def, valueRho_def, optimalValueFun_eq_valueFun_optimalPolicy]

/-- Superharmonic verification principle: if `bellmanOptOp ... V ≤ V`, then `V^* ≤ V`. -/
theorem optimalValueFun_le_of_bellman_le {V : BoundedBorelMap S ℝ}
    (hV : ∀ s, bellmanOptOp P c γ τ hγ₀ hτ μ V s ≤ V s) (s : S) :
    optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s ≤ V s := by
  let T := bellmanOptOp P c γ τ hγ₀ hτ μ
  have hiter : ∀ n : ℕ, ∀ s', (T^[n] V) s' ≤ V s' := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih =>
      intro s'; rw [Function.iterate_succ_apply']
      exact (bellmanOptOp_mono P c γ τ hγ₀ hτ μ ih s').trans (hV s')
  have htend := ((BoundedBorelMap.evalCLM (X := S) (E := ℝ) s).continuous.tendsto _).comp
    ((contractingWith_bellmanOptOp P c γ τ hγ₀ hγ₁ hτ μ).tendsto_iterate_fixedPoint V)
  simp only [Function.comp_def, BoundedBorelMap.evalCLM_apply] at htend
  exact le_of_tendsto htend (.of_forall fun n ↦ hiter n s)

/-- Global optimality of `optimalValueFun` over all softmax policies `π_f`. -/
theorem optimalValueFun_le_valueFun (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s ≤ valueFun P c γ τ hγ₀ hγ₁ μ f s := by
  refine optimalValueFun_le_of_bellman_le P c γ τ hγ₀ hγ₁ hτ μ (fun s' ↦ ?_) s
  let V := valueFun P c γ τ hγ₀ hγ₁ μ f
  have h1 : Integrable (fun a ↦ c (s', a) + γ * ∫ s'', V s'' ∂P (s', a)) (softmaxPolicy μ f s') :=
    (integrable_slice (stepBackup P c γ V) s' _).congr (.of_forall fun a ↦
      stepBackup_apply P c γ V s' a)
  have h2 : Integrable (fun a ↦ τ * logSoftmaxDensity μ f (s', a)) (softmaxPolicy μ f s') :=
    (integrable_slice (τ • logSoftmaxDensity μ f) s' _).congr (.of_forall fun a ↦ by
      simp only [BoundedBorelMap.smul_apply, smul_eq_mul])
  rw [show V s' = ∫ a, (c (s', a) + γ * ∫ s'', V s'' ∂P (s', a)) ∂(softmaxPolicy μ f s') +
      τ * (klDiv (softmaxPolicy μ f s') μ).toReal by
    rw [valueFun_bellman P c γ τ hγ₀ hγ₁ μ f s', toReal_klDiv_softmaxPolicy_mu,
      ← integral_const_mul, ← integral_add h1 h2]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
  exact (isLeast_bellmanOptOp P c γ τ hγ₀ hτ μ V s').2
    ⟨softmaxPolicy μ f s', ⟨inferInstance, klDiv_softmaxPolicy_mu_ne_top μ f s'⟩, rfl⟩

/-- Global optimality of `optimalValueRho` over all softmax policies `π_f`. -/
theorem optimalValueRho_le_valueRho (ρ : Measure S) [IsFiniteMeasure ρ]
    (f : BoundedBorelMap (S × A) ℝ) :
    optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ f := by
  rw [optimalValueRho_def, valueRho_def]
  exact integral_mono ((optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ).integrable ρ)
    ((valueFun P c γ τ hγ₀ hγ₁ μ f).integrable ρ)
    (optimalValueFun_le_valueFun P c γ τ hγ₀ hγ₁ hτ μ f)

private lemma markovStepCost_eq (π : Kernel S A) [IsMarkovKernel π]
    (hkl : ∀ s', klDiv (π s') μ ≠ ∞) (s' : S) :
    ∫ a, (c (s', a) + τ * llr (π s') μ a) ∂(π s') =
      kernelIntegralBB (Kernel.id ×ₖ π) c s' + τ * (klDiv (π s') μ).toReal := by
  have hne := klDiv_ne_top_iff.mp (hkl s')
  rw [integral_add (integrable_slice c s' (π s')) (hne.2.const_mul τ), integral_const_mul,
    toReal_klDiv_of_measure_eq hne.1 (by simp), kernelIntegralBB_prod_id]

/-- Global optimality of `optimalValueFun` over arbitrary Markov policies `π` with finite KL
divergence `klDiv (π s') μ ≠ ∞` and integrable KL cost under `occupancyKernel`. -/
theorem optimalValueFun_le_markovPolicy (π : Kernel S A) [IsMarkovKernel π]
    (hkl : ∀ s', klDiv (π s') μ ≠ ∞) (s : S)
    (hint : Integrable (fun s' ↦ (klDiv (π s') μ).toReal) (occupancyKernel P γ π s)) :
    optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ s ≤
      (1 - γ)⁻¹ * ∫ s', (∫ a, (c (s', a) + τ * llr (π s') μ a) ∂(π s'))
        ∂(occupancyKernel P γ π s) := by
  let VStar := optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ
  let κ := policyTransition P π
  let stepCost : S → ℝ := fun s' ↦ ∫ a, (c (s', a) + τ * llr (π s') μ a) ∂(π s')
  have hstep_int : Integrable stepCost (occupancyKernel P γ π s) := by
    have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
    exact (((kernelIntegralBB (Kernel.id ×ₖ π) c).integrable _).add
      (hint.const_mul τ)).congr (.of_forall fun s' ↦ (markovStepCost_eq c τ μ π hkl s').symm)
  have hbell_le : ∀ s', VStar s' ≤ stepCost s' + γ * ∫ s'', VStar s'' ∂κ s' := fun s' ↦ by
    have hV := (optimalValueFun_bellman P c γ τ hγ₀ hγ₁ hτ μ s').2.1 (π s') (hkl s')
    have hintV : Integrable (fun a ↦ γ * ∫ s'', VStar s'' ∂P (s', a)) (π s') :=
      (integrable_slice (γ • kernelIntegralBB P VStar) s' _).congr (.of_forall fun _ ↦ by simp)
    change VStar s' ≤ ∫ a, (c (s', a) + γ * ∫ s'', VStar s'' ∂P (s', a)) ∂(π s') +
      τ * (klDiv (π s') μ).toReal at hV
    rw [integral_add (integrable_slice c s' (π s')) hintV, integral_const_mul,
      ← integral_policyTransition P π s' (VStar.integrable _)] at hV
    linarith [(markovStepCost_eq c τ μ π hkl s').trans (by rw [kernelIntegralBB_prod_id])]
  let κs : ℕ → Measure S := fun t ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • ((κ ^ t) s)
  have hocc_eq : occupancyKernel P γ π s = Measure.sum κs := by
    ext E hE; rw [occupancyKernel_apply' P γ π s hE, Measure.sum_apply _ hE]
    exact tsum_congr fun t ↦ by simp [κs, κ]
  rw [hocc_eq] at hstep_int
  have hsum_iff := MeasureTheory.integrable_sum_measure_iff.mp hstep_int
  have hw_nonneg : ∀ t : ℕ, 0 ≤ (1 - γ) * γ ^ t := fun t ↦
    mul_nonneg (sub_pos.mpr hγ₁).le (pow_nonneg hγ₀ t)
  have ht_int : ∀ t : ℕ, γ ^ t ≠ 0 → Integrable stepCost ((κ ^ t) s) := fun t hγt ↦
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hγ₁)
      (lt_of_le_of_ne (pow_nonneg hγ₀ t) hγt.symm))).ne' ENNReal.ofReal_ne_top).mp (hsum_iff.1 t)
  have h_ind : ∀ N : ℕ, VStar s ≤
      (∑ t ∈ Finset.range N, γ ^ t * ∫ s', stepCost s' ∂((κ ^ t) s)) +
        γ ^ N * ∫ s', VStar s' ∂((κ ^ N) s) := fun N ↦ by
    induction N with
    | zero =>
      simp [pow_zero, show (1 : Kernel S S) s = Measure.dirac s from Kernel.id_apply s,
        MeasureTheory.integral_dirac' _ s VStar.measurable.stronglyMeasurable]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hγN : γ ^ N = 0
      · simp only [hγN, show γ ^ (N + 1) = 0 by rw [_root_.pow_succ, hγN, zero_mul],
          zero_mul, add_zero] at ih ⊢
        exact ih
      · have := isMarkovKernel_policyTransition_pow P π N
        have := isMarkovKernel_policyTransition_pow P π (N + 1)
        have hκ_int : Integrable (fun s' ↦ γ * ∫ s'', VStar s'' ∂κ s') ((κ ^ N) s) :=
          ((γ • kernelIntegralBB κ VStar).integrable _).congr (.of_forall fun _ ↦ by simp)
        have hN_step : ∫ s', VStar s' ∂((κ ^ N) s) ≤
            ∫ s', stepCost s' ∂((κ ^ N) s) + γ * ∫ s', VStar s' ∂((κ ^ (N + 1)) s) := by
          rw [show κ ^ (N + 1) = κ ∘ₖ (κ ^ N) from _root_.pow_succ' κ N,
            Kernel.integral_comp (VStar.integrable _), ← integral_const_mul,
            ← integral_add (ht_int N hγN) hκ_int]
          exact integral_mono (VStar.integrable _) ((ht_int N hγN).add hκ_int) hbell_le
        have hpow_le := mul_le_mul_of_nonneg_left hN_step (pow_nonneg hγ₀ N)
        rw [mul_add, ← mul_assoc, ← _root_.pow_succ γ N] at hpow_le; linarith
  have hsum_norm : Summable (fun t : ℕ ↦ ‖(1 - γ) * γ ^ t * ∫ s', stepCost s' ∂((κ ^ t) s)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg t)]
      exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (hw_nonneg t)).trans_eq (by
        simp [κs, integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg t), Real.norm_eq_abs]))
      hsum_iff.2
  have hsumm_term : Summable (fun t : ℕ ↦ γ ^ t * ∫ s', stepCost s' ∂((κ ^ t) s)) := by
    have hs1 : Summable (fun t : ℕ ↦ (1 - γ) * (γ ^ t * ∫ s', stepCost s' ∂((κ ^ t) s))) := by
      simpa only [mul_assoc] using hsum_norm.of_norm
    simpa only [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hγ₁).ne', one_mul] using
      hs1.mul_left (1 - γ)⁻¹
  have h_tsum : (1 - γ)⁻¹ * ∫ s', stepCost s' ∂(occupancyKernel P γ π s) =
      ∑' t : ℕ, γ ^ t * ∫ s', stepCost s' ∂((κ ^ t) s) := by
    rw [hocc_eq, MeasureTheory.integral_sum_measure hstep_int]
    have hterm_eq : ∀ t : ℕ, ∫ s', stepCost s' ∂(κs t) =
        (1 - γ) * (γ ^ t * ∫ s', stepCost s' ∂((κ ^ t) s)) := fun t ↦ by
      simp [κs, integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg t), mul_assoc]
    simp_rw [hterm_eq, tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hγ₁).ne', one_mul]
  have h0 : Tendsto (fun N : ℕ ↦ γ ^ N * ‖VStar‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖VStar‖
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ γ ^ N * ∫ s', VStar s' ∂((κ ^ N) s)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
      have := isMarkovKernel_policyTransition_pow P π N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ N)]
      exact mul_le_mul_of_nonneg_left (abs_integral_bounded_le _ VStar) (pow_nonneg hγ₀ N)) h0)
  have htot := hsumm_term.hasSum.tendsto_sum_nat.add hrem_tendsto
  rw [add_zero] at htot; rw [h_tsum]; exact ge_of_tendsto htot (.of_forall h_ind)

/-- Global optimality of `optimalValueRho` over arbitrary Markov policies `π` with finite KL
divergence `klDiv (π s') μ ≠ ∞` and integrable KL cost under `occupancyMeasure`. -/
theorem optimalValueRho_le_markovPolicy (ρ : Measure S) [IsFiniteMeasure ρ]
    (π : Kernel S A) [IsMarkovKernel π] (hkl : ∀ s', klDiv (π s') μ ≠ ∞)
    (hint : Integrable (fun s' ↦ (klDiv (π s') μ).toReal) (occupancyMeasure P γ ρ π)) :
    optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
      (1 - γ)⁻¹ * ∫ s', (∫ a, (c (s', a) + τ * llr (π s') μ a) ∂(π s'))
        ∂(occupancyMeasure P γ ρ π) := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  have := isFiniteMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  let stepCost : S → ℝ := fun s' ↦ ∫ a, (c (s', a) + τ * llr (π s') μ a) ∂(π s')
  have hstep_int : Integrable stepCost (occupancyMeasure P γ ρ π) :=
    (((kernelIntegralBB (Kernel.id ×ₖ π) c).integrable _).add
      (hint.const_mul τ)).congr (.of_forall fun s' ↦ (markovStepCost_eq c τ μ π hkl s').symm)
  have hint_bind : Integrable (fun s' ↦ (klDiv (π s') μ).toReal) (ρ.bind (occupancyKernel P γ π)) :=
    by rwa [← occupancyMeasure_def]
  have hstep_bind : Integrable stepCost (ρ.bind (occupancyKernel P γ π)) :=
    by rwa [← occupancyMeasure_def]
  have hbind := (Measure.integrable_bind_iff (occupancyKernel P γ π).measurable
    hint_bind.aestronglyMeasurable).mp hint_bind
  rw [optimalValueRho_def, integral_occupancyMeasure P hγ₀ hγ₁ ρ π hstep_int, ← integral_const_mul]
  refine integral_mono_ae ((optimalValueFun P c γ τ hγ₀ hγ₁ hτ μ).integrable ρ)
    ((Measure.integrable_integral_bind (occupancyKernel P γ π).measurable hstep_bind).const_mul _)
    ?_
  filter_upwards [hbind.1] with s₀ hs₀
  exact optimalValueFun_le_markovPolicy P c γ τ hγ₀ hγ₁ hτ μ π hkl s₀ hs₀

end DPP

/-! ### Performance Difference Lemma -/

section PerformanceDifference

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (P : Kernel (S × A) S) [IsMarkovKernel P]
  (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  (μ : Measure A) [IsProbabilityMeasure μ]

/-- Pointwise **performance difference identity** starting at state `s₀`, valid for any `τ : ℝ`. -/
theorem performance_diff_state (f h : BoundedBorelMap (S × A) ℝ) (s₀ : S) :
    valueFun P c γ τ hγ₀ hγ₁ μ f s₀ - valueFun P c γ τ hγ₀ hγ₁ μ h s₀ =
      (1 - γ)⁻¹ * ∫ s,
        ((∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
            ∂(softmaxPolicy μ f s) -
          ∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
            ∂(softmaxPolicy μ h s)) +
          τ * (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal)
        ∂(occupancyKernel P γ (softmaxPolicy μ f) s₀) := by
  let V' := valueFun P c γ τ hγ₀ hγ₁ μ h
  let Q' := qValueFun P c γ τ hγ₀ hγ₁ μ h
  let κ := policyTransition P (softmaxPolicy μ f)
  let G : BoundedBorelMap S ℝ := policyExpectedStepCost c τ μ f + γ • kernelIntegralBB κ V' - V'
  have hG_eq : ∀ s,
      (∫ a, (Q' (s, a) + τ * logSoftmaxDensity μ h (s, a)) ∂(softmaxPolicy μ f s) -
        ∫ a, (Q' (s, a) + τ * logSoftmaxDensity μ h (s, a)) ∂(softmaxPolicy μ h s)) +
        τ * (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal = G s := fun s ↦ by
    have hV'bell : ∫ a, (Q' (s, a) + τ * logSoftmaxDensity μ h (s, a))
        ∂(softmaxPolicy μ h s) = V' s := by
      rw [show V' s = valueFun P c γ τ hγ₀ hγ₁ μ h s from rfl,
        valueFun_bellman P c γ τ hγ₀ hγ₁ μ h s]
      exact integral_congr_ae (.of_forall fun a ↦ by dsimp only [Q']; rw [qValueFun_apply]; ring)
    have h_lin : kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f)
          (Q' + τ • logSoftmaxDensity μ h) s +
        kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f)
          (τ • (logSoftmaxDensity μ f - logSoftmaxDensity μ h)) s =
        kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f) (c + τ • logSoftmaxDensity μ f) s +
        kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f) (γ • kernelIntegralBB P V') s := by
      simp only [kernelIntegralBB_prod_id]
      rw [← integral_add (integrable_slice _ s _) (integrable_slice _ s _),
        ← integral_add (integrable_slice _ s _) (integrable_slice _ s _)]
      exact integral_congr_ae (.of_forall fun a ↦ by
        simp only [BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, BoundedBorelMap.sub_apply,
          kernelIntegralBB_apply, smul_eq_mul, Q', qValueFun_apply]; ring)
    have h_lhs1 : ∫ a, (Q' (s, a) + τ * logSoftmaxDensity μ h (s, a)) ∂(softmaxPolicy μ f s) =
        kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f) (Q' + τ • logSoftmaxDensity μ h) s := by
      rw [kernelIntegralBB_prod_id]; exact integral_congr_ae (.of_forall fun _ ↦ by simp)
    have h_lhs2 : τ * (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal =
        kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f)
          (τ • (logSoftmaxDensity μ f - logSoftmaxDensity μ h)) s := by
      rw [toReal_klDiv_softmaxPolicy_softmaxPolicy, ← integral_const_mul, kernelIntegralBB_prod_id]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp)
    have h_rhs1 : kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f)
        (c + τ • logSoftmaxDensity μ f) s = policyExpectedStepCost c τ μ f s := by
      rw [kernelIntegralBB_prod_id, policyExpectedStepCost_apply]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp)
    have h_rhs2 : kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f) (γ • kernelIntegralBB P V') s =
        γ * ∫ s', V' s' ∂κ s := by
      rw [kernelIntegralBB_prod_id, integral_policyTransition P (softmaxPolicy μ f) s
        (V'.integrable _), ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp)
    rw [hV'bell, h_lhs1, h_lhs2, sub_add_eq_add_sub, h_lin, h_rhs1, h_rhs2]; simp [G]
  change valueFun P c γ τ hγ₀ hγ₁ μ f s₀ - valueFun P c γ τ hγ₀ hγ₁ μ h s₀ =
    (1 - γ)⁻¹ * ∫ s, ((∫ a, (Q' (s, a) + τ * logSoftmaxDensity μ h (s, a)) ∂(softmaxPolicy μ f s) -
      ∫ a, (Q' (s, a) + τ * logSoftmaxDensity μ h (s, a)) ∂(softmaxPolicy μ h s)) +
      τ * (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal)
      ∂(occupancyKernel P γ (softmaxPolicy μ f) s₀)
  rw [integral_congr_ae (.of_forall hG_eq), discounted_telescoping_tsum P (softmaxPolicy μ f)
    hγ₀ hγ₁ G (policyExpectedStepCost c τ μ f) V' (fun s ↦ by
      dsimp only [G]; rw [BoundedBorelMap.sub_apply, BoundedBorelMap.add_apply,
        BoundedBorelMap.smul_apply, smul_eq_mul, kernelIntegralBB_apply]; ring) s₀,
    valueFun_eq_tsum]

/-- **Regularized performance difference lemma**: integrated over an initial finite (in particular,
probability) distribution `ρ`, valid for any `τ : ℝ`. -/
theorem performance_diff (ρ : Measure S) [IsFiniteMeasure ρ] (f h : BoundedBorelMap (S × A) ℝ) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ f - valueRho P c γ τ hγ₀ hγ₁ μ ρ h =
      (1 - γ)⁻¹ * ∫ s,
        ((∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
            ∂(softmaxPolicy μ f s) -
          ∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
            ∂(softmaxPolicy μ h s)) +
          τ * (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal)
        ∂(occupancyMeasure P γ ρ (softmaxPolicy μ f)) := by
  have := isFiniteMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (softmaxPolicy μ f)
  let B := qValueFun P c γ τ hγ₀ hγ₁ μ h + τ • logSoftmaxDensity μ h
  let stepDiff : BoundedBorelMap S ℝ := kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ f) B -
    kernelIntegralBB (Kernel.id ×ₖ softmaxPolicy μ h) B +
    τ • toReal_klDiv_softmaxPolicy_bounded μ f h
  have hstep_apply : ∀ s, stepDiff s =
      (∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
          ∂(softmaxPolicy μ f s) -
        ∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
          ∂(softmaxPolicy μ h s)) +
        τ * (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal := fun s ↦ by
    simp only [stepDiff, B, BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul, kernelIntegralBB_prod_id,
      toReal_klDiv_softmaxPolicy_bounded_apply]
  rw [← integral_congr_ae (.of_forall hstep_apply), valueRho_def, valueRho_def,
    ← integral_sub ((valueFun P c γ τ hγ₀ hγ₁ μ f).integrable ρ)
      ((valueFun P c γ τ hγ₀ hγ₁ μ h).integrable ρ),
    integral_occupancyMeasure P hγ₀ hγ₁ ρ (softmaxPolicy μ f) (stepDiff.integrable _),
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun s₀ ↦ by
    simpa only [hstep_apply] using performance_diff_state P c γ τ hγ₀ hγ₁ μ f h s₀)

end PerformanceDifference

/-! ### Proximal Policy and Sandwich Inequality -/

section SandwichInequality

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Shifting a logit function by any state-only function leaves `softmaxDensity` invariant. -/
theorem softmaxDensity_eq_of_add_stateFun (μ : Measure A)
    {f₁ f₂ : BoundedBorelMap (S × A) ℝ} (φ : S → ℝ) (h : ∀ s a, f₁ (s, a) = f₂ (s, a) + φ s)
    (s : S) (a : A) : softmaxDensity μ f₁ s a = softmaxDensity μ f₂ s a := by
  have hpart : softmaxPartition μ f₁ s = Real.exp (φ s) * softmaxPartition μ f₂ s := by
    rw [softmaxPartition_def, softmaxPartition_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a' ↦ by dsimp only; rw [h s a', Real.exp_add, mul_comm])
  rw [softmaxDensity_def, softmaxDensity_def, hpart, h s a, Real.exp_add, mul_inv]
  field_simp [Real.exp_ne_zero (φ s)]

/-- Adding a bounded Borel state-only function leaves `softmaxPolicy` invariant. -/
theorem softmaxPolicy_add_stateFun (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (φ : BoundedBorelMap S ℝ) :
    softmaxPolicy μ (f + BoundedBorelMap.compL Prod.fst measurable_fst φ) = softmaxPolicy μ f := by
  ext1 s; rw [softmaxPolicy_apply, softmaxPolicy_apply]; congr 1; ext a; congr 1
  exact softmaxDensity_eq_of_add_stateFun μ (f₂ := f) φ (fun s' a' ↦ by simp) s a

variable (P : Kernel (S × A) S) [IsMarkovKernel P]
  (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  (μ : Measure A) [IsProbabilityMeasure μ]

/-- Logit `-(τ⁻¹) • Q_τ^{π_f}` defining the proximal Boltzmann policy `π_{π_f}`. -/
def proximalLogit (f : BoundedBorelMap (S × A) ℝ) : BoundedBorelMap (S × A) ℝ :=
  -(τ⁻¹) • qValueFun P c γ τ hγ₀ hγ₁ μ f

@[simp] theorem proximalLogit_apply (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    proximalLogit P c γ τ hγ₀ hγ₁ μ f (s, a) =
      -(τ⁻¹) * qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a) := by simp [proximalLogit]

/-- Proximal Boltzmann policy `π_{π_f}` associated with `π_f`. -/
def proximalPolicy (f : BoundedBorelMap (S × A) ℝ) : Kernel S A :=
  softmaxPolicy μ (proximalLogit P c γ τ hγ₀ hγ₁ μ f)

theorem proximalPolicy_def (f : BoundedBorelMap (S × A) ℝ) :
    proximalPolicy P c γ τ hγ₀ hγ₁ μ f =
      softmaxPolicy μ (proximalLogit P c γ τ hγ₀ hγ₁ μ f) := by rfl

/-- `proximalPolicy` is a Markov kernel. -/
instance instIsMarkovKernelProximalPolicy (f : BoundedBorelMap (S × A) ℝ) :
    IsMarkovKernel (proximalPolicy P c γ τ hγ₀ hγ₁ μ f) := by
  rw [proximalPolicy_def]; infer_instance

/-- Density identity for `proximalPolicy` with shifted partition normalization. -/
theorem proximalPolicy_density (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    softmaxDensity μ (proximalLogit P c γ τ hγ₀ hγ₁ μ f) s a =
      (∫ a', Real.exp (-(qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a') -
          valueFun P c γ τ hγ₀ hγ₁ μ f s) / τ) ∂μ)⁻¹ *
        Real.exp (-(qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a) -
          valueFun P c γ τ hγ₀ hγ₁ μ f s) / τ) := by
  let V := valueFun P c γ τ hγ₀ hγ₁ μ f
  let shift : BoundedBorelMap (S × A) ℝ := proximalLogit P c γ τ hγ₀ hγ₁ μ f +
    τ⁻¹ • BoundedBorelMap.compL (E := ℝ) Prod.fst measurable_fst V
  rw [← softmaxDensity_eq_of_add_stateFun μ (fun s' ↦ τ⁻¹ * V s')
    (f₁ := shift) (fun s' a' ↦ by simp [shift]) s a, softmaxDensity_def, softmaxPartition_def]
  have hrw : ∀ a', Real.exp (shift (s, a')) =
      Real.exp (-(qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a') -
        valueFun P c γ τ hγ₀ hγ₁ μ f s) / τ) := fun a' ↦ by
    simp only [shift, BoundedBorelMap.add_apply, proximalLogit_apply, BoundedBorelMap.smul_apply,
      smul_eq_mul, BoundedBorelMap.compL_apply, V]; congr 1; ring
  simp_rw [hrw]

@[simp] theorem proximalPolicy_optimal (hτ : 0 < τ) :
    proximalPolicy P c γ τ hγ₀ hγ₁ μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) =
      optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ := by
  rw [proximalPolicy_def, proximalLogit, ← optimalQFun_eq_qValueFun_optimalPolicy,
    ← optimalPolicy_def]

/-- Exact proximal KL identity for `V^{π_f}(ρ) - V^{π_h}(ρ)`, valid for any `τ ≠ 0`. -/
theorem performance_diff_proximal (hτ : τ ≠ 0) (ρ : Measure S) [IsFiniteMeasure ρ]
    (f h : BoundedBorelMap (S × A) ℝ) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ f - valueRho P c γ τ hγ₀ hγ₁ μ ρ h =
      τ * (1 - γ)⁻¹ * ∫ s,
        ((klDiv (softmaxPolicy μ f s) (proximalPolicy P c γ τ hγ₀ hγ₁ μ h s)).toReal -
          (klDiv (softmaxPolicy μ h s) (proximalPolicy P c γ τ hγ₀ hγ₁ μ h s)).toReal)
        ∂(occupancyMeasure P γ ρ (softmaxPolicy μ f)) := by
  rw [performance_diff P c γ τ hγ₀ hγ₁ μ ρ f h, mul_comm τ (1 - γ)⁻¹, mul_assoc,
    ← integral_const_mul (τ : ℝ)]
  congr 1; refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
  let p := proximalLogit P c γ τ hγ₀ hγ₁ μ h
  have hQ : ∀ a, qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) =
      -τ * logSoftmaxDensity μ p (s, a) - τ * Real.log (softmaxPartition μ p s) := fun a ↦ by
    rw [logSoftmaxDensity_apply, proximalLogit_apply]; field_simp [hτ]; ring
  have h_eq : ∀ πf : BoundedBorelMap (S × A) ℝ,
      ∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a))
          ∂(softmaxPolicy μ πf s) =
        τ * ∫ a, (logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ p (s, a))
            ∂(softmaxPolicy μ πf s) - τ * Real.log (softmaxPartition μ p s) := fun πf ↦ by
    have hrw : ∀ a, qValueFun P c γ τ hγ₀ hγ₁ μ h (s, a) + τ * logSoftmaxDensity μ h (s, a) =
        τ * (logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ p (s, a)) -
          τ * Real.log (softmaxPartition μ p s) := fun a ↦ by rw [hQ a]; ring
    simp_rw [hrw]
    have hint : Integrable
        (fun a ↦ τ * (logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ p (s, a)))
        (softmaxPolicy μ πf s) :=
      (integrable_slice (τ • (logSoftmaxDensity μ h - logSoftmaxDensity μ p)) s _).congr
        (.of_forall fun _ ↦ by
          simp only [BoundedBorelMap.smul_apply, BoundedBorelMap.sub_apply, smul_eq_mul])
    rw [integral_sub hint (integrable_const _), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [h_eq f, h_eq h, toReal_klDiv_softmaxPolicy_softmaxPolicy, proximalPolicy_def,
    toReal_klDiv_softmaxPolicy_softmaxPolicy, toReal_klDiv_softmaxPolicy_softmaxPolicy]
  have hint1 : Integrable (fun a ↦ logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ p (s, a))
      (softmaxPolicy μ f s) := (integrable_slice (logSoftmaxDensity μ h - logSoftmaxDensity μ p) s
    _).congr (.of_forall fun _ ↦ BoundedBorelMap.sub_apply _ _ _)
  have hint2 : Integrable (fun a ↦ logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a))
      (softmaxPolicy μ f s) := (integrable_slice (logSoftmaxDensity μ f - logSoftmaxDensity μ h) s
    _).congr (.of_forall fun _ ↦ BoundedBorelMap.sub_apply _ _ _)
  have hadd : ∫ a, (logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ p (s, a))
        ∂(softmaxPolicy μ f s) +
      ∫ a, (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a)) ∂(softmaxPolicy μ f s) =
      ∫ a, (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ p (s, a)) ∂(softmaxPolicy μ f s) :=
    (integral_add hint1 hint2).symm.trans (integral_congr_ae (.of_forall fun _ ↦ by ring))
  change _ = τ * (∫ a, (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ p (s, a))
      ∂(softmaxPolicy μ f s) -
    ∫ a, (logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ p (s, a)) ∂(softmaxPolicy μ h s))
  linarith [congrArg (τ * ·) hadd]

/-- **General KL upper bound**: for any softmax policies `π_f, π_h` and `τ > 0`,
`V^{π_h}(ρ) - V^{π_f}(ρ) ≤ τ (1 - γ)⁻¹ ∫ KL(π_h(·|s) | π_{π_h}(·|s)) d_ρ^{π_f}(ds)`. -/
theorem sandwich_general_bound (hτ : 0 < τ) (ρ : Measure S) [IsFiniteMeasure ρ]
    (f h : BoundedBorelMap (S × A) ℝ) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ h - valueRho P c γ τ hγ₀ hγ₁ μ ρ f ≤
      τ * (1 - γ)⁻¹ * ∫ s,
        (klDiv (softmaxPolicy μ h s) (proximalPolicy P c γ τ hγ₀ hγ₁ μ h s)).toReal
        ∂(occupancyMeasure P γ ρ (softmaxPolicy μ f)) := by
  have := isFiniteMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (softmaxPolicy μ f)
  have hdiff := performance_diff_proximal P c γ τ hγ₀ hγ₁ μ hτ.ne' ρ f h
  let k1 := toReal_klDiv_softmaxPolicy_bounded μ f (proximalLogit P c γ τ hγ₀ hγ₁ μ h)
  let k2 := toReal_klDiv_softmaxPolicy_bounded μ h (proximalLogit P c γ τ hγ₀ hγ₁ μ h)
  have hneg : valueRho P c γ τ hγ₀ hγ₁ μ ρ h - valueRho P c γ τ hγ₀ hγ₁ μ ρ f =
      τ * (1 - γ)⁻¹ * ∫ s, (k2 s - k1 s) ∂(occupancyMeasure P γ ρ (softmaxPolicy μ f)) := by
    rw [show valueRho P c γ τ hγ₀ hγ₁ μ ρ h - valueRho P c γ τ hγ₀ hγ₁ μ ρ f =
        -(valueRho P c γ τ hγ₀ hγ₁ μ ρ f - valueRho P c γ τ hγ₀ hγ₁ μ ρ h) by ring,
      hdiff, ← mul_neg, ← integral_neg (f := fun s ↦
        (klDiv (softmaxPolicy μ f s) (proximalPolicy P c γ τ hγ₀ hγ₁ μ h s)).toReal -
          (klDiv (softmaxPolicy μ h s) (proximalPolicy P c γ τ hγ₀ hγ₁ μ h s)).toReal)]
    congr 1; exact integral_congr_ae (.of_forall fun s ↦ by
      simp [k1, k2, proximalPolicy_def, toReal_klDiv_softmaxPolicy_bounded_apply])
  rw [hneg]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ.le (inv_nonneg.mpr (sub_pos.mpr hγ₁).le))
  refine integral_mono ((k2.integrable _).sub (k1.integrable _))
    ((k2.integrable _).congr (.of_forall fun s ↦ by
      simp [k2, proximalPolicy_def, toReal_klDiv_softmaxPolicy_bounded_apply])) fun s ↦ ?_
  dsimp only
  rw [toReal_klDiv_softmaxPolicy_bounded_apply, toReal_klDiv_softmaxPolicy_bounded_apply,
    proximalPolicy_def]
  linarith [ENNReal.toReal_nonneg (a := klDiv (softmaxPolicy μ f s)
    (softmaxPolicy μ (proximalLogit P c γ τ hγ₀ hγ₁ μ h) s))]

/-- **Exact optimality gap formula**:
`V^{π_f}(ρ) - V^*(ρ) = τ (1 - γ)⁻¹ ∫ KL(π_f(·|s) | π^*(·|s)) d_ρ^{π_f}(ds)`. -/
theorem valueGap_eq_klDiv_optimal (hτ : 0 < τ) (ρ : Measure S) [IsFiniteMeasure ρ]
    (f : BoundedBorelMap (S × A) ℝ) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ f - optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ =
      τ * (1 - γ)⁻¹ * ∫ s,
        (klDiv (softmaxPolicy μ f s) (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s)).toReal
        ∂(occupancyMeasure P γ ρ (softmaxPolicy μ f)) := by
  let fStar := -(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ
  rw [optimalValueRho_eq_valueRho_optimalPolicy,
    performance_diff_proximal P c γ τ hγ₀ hγ₁ μ hτ.ne' ρ f fStar]
  congr 1; refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only [fStar]
  rw [proximalPolicy_optimal, ← optimalPolicy_def, klDiv_self, ENNReal.toReal_zero, sub_zero]

/-- **KL sandwich inequality**: for any softmax policy `π_f` and finite (in particular,
probability) initial distribution `ρ`,
`τ (1 - γ)⁻¹ ∫ KL(π_f | π^*) d_ρ^{π_f} = V^{π_f}(ρ) - V^*(ρ)` and
`V^{π_f}(ρ) - V^*(ρ) ≤ τ (1 - γ)⁻¹ ∫ KL(π_f | π_{π_f}) d_ρ^{π^*}`. -/
theorem sandwich_inequality (hτ : 0 < τ) (ρ : Measure S) [IsFiniteMeasure ρ]
    (f : BoundedBorelMap (S × A) ℝ) :
    τ * (1 - γ)⁻¹ * ∫ s,
        (klDiv (softmaxPolicy μ f s) (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s)).toReal
        ∂(occupancyMeasure P γ ρ (softmaxPolicy μ f)) =
      valueRho P c γ τ hγ₀ hγ₁ μ ρ f - optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
    valueRho P c γ τ hγ₀ hγ₁ μ ρ f - optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
      τ * (1 - γ)⁻¹ * ∫ s,
        (klDiv (softmaxPolicy μ f s) (proximalPolicy P c γ τ hγ₀ hγ₁ μ f s)).toReal
        ∂(occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)) := by
  refine ⟨(valueGap_eq_klDiv_optimal P c γ τ hγ₀ hγ₁ μ hτ ρ f).symm, ?_⟩
  let fStar := -(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ
  have hocc : occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ) =
      occupancyMeasure P γ ρ (softmaxPolicy μ fStar) := by congr 1
  rw [optimalValueRho_eq_valueRho_optimalPolicy, hocc]
  exact sandwich_general_bound P c γ τ hγ₀ hγ₁ μ hτ ρ fStar f

end SandwichInequality

end Papers.arxiv_2605_24939

end
