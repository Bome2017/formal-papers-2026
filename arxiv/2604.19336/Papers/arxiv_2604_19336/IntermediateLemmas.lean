module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_19336.Algorithm
public import Papers.arxiv_2604_19336.StochasticPreliminaries

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Intermediate Regret, Gradient, and Consensus Drift Lemmas for FedSEA

Formalizes the intermediate results in Section 4.1 (and Equation `(20)` in Section 4.2) of the
`FedSEA` analysis:

* `Papers.arxiv_2604_19336.regret_decomposition`: expected regret decomposition into virtual
  centralized regret and expected consensus error (`\label{lemma: regret decomposition}`,
  Equation `(14)`).
* `Papers.arxiv_2604_19336.progress_per_iteration_condExp` and
  `Papers.arxiv_2604_19336.progress_per_iteration`: conditional and unconditional second-moment
  bounds on the averaged stochastic gradient.
* `Papers.arxiv_2604_19336.sum_consensusError_step_seq_le` and
  `Papers.arxiv_2604_19336.consensus_error_const_step`: client drift / consensus error bounds for
  time-varying and constant step sizes (`\label{lemma:bound of V_t}`, Equation `(17)`).
* `Papers.arxiv_2604_19336.sum_instantaneous_error_eq`: decomposition of instantaneous
  online learning error into virtual regret and temporal heterogeneity
  (`\label{split of moving target term}`, Equation `(18)`).
* `Papers.arxiv_2604_19336.one_step_virtual_dist_sq_eq`: expected one-step squared-distance
  identity for the virtual average iterate (`\label{square distance to x^*}`, Equation `(20)`).

## Source correspondence

Corresponds to Section 4.1 (`\label{lemma: regret decomposition}`, and
`\label{split of moving target term}`, Equations `(14)`–`(18)`) and Equation `(20)` in Section
4.2 of `main.tex`
(`arXiv:2604.19336v1`).

## Formalization Notes

See `README.md#formalization-notes` for the unconstrained vs. constrained time-$t$ minimizer
clarification in `\label{lemma:gradient_bound}`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section PaperIntermediateLemmas

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma norm_add_sq_le_two_mul_local {x y : E} :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_add_sq_real x y
  have h2 := norm_sub_sq_real x y
  linarith [sq_nonneg ‖x - y‖]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private lemma norm_sum_sq_le_card_mul_sum_norm_sq_local {ι : Type*} (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have h2 : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsq : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, v i)]
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 - (∑ i ∈ s, ‖v i‖) ^ 2) := by
    have hpt : ∀ i j, (‖v i‖ - ‖v j‖) ^ 2 = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 - 2 * (‖v i‖ * ‖v j‖) :=
      fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma sum_norm_sub_avg_sq_le_local {M : ℕ} [NeZero M] (v : Fin M → E) :
    ∑ m : Fin M, ‖(M : ℝ)⁻¹ • ∑ l : Fin M, v l - v m‖ ^ 2 ≤ ∑ m : Fin M, ‖v m‖ ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  set vBar : E := (M : ℝ)⁻¹ • ∑ l : Fin M, v l
  have hsum_v : ∑ m : Fin M, v m = (M : ℝ) • vBar := by
    simp only [vBar, smul_smul, mul_inv_cancel₀ hM, one_smul]
  have hexp : ∑ m : Fin M, ‖vBar - v m‖ ^ 2 =
      ∑ m : Fin M, ‖v m‖ ^ 2 - (M : ℝ) * ‖vBar‖ ^ 2 := by
    have hpt : ∀ m : Fin M, ‖vBar - v m‖ ^ 2 = ‖vBar‖ ^ 2 - 2 * ⟪vBar, v m⟫ + ‖v m‖ ^ 2 :=
      fun m ↦ norm_sub_sq_real vBar (v m)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum_v,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hexp]
  linarith [mul_nonneg (Nat.cast_nonneg M) (sq_nonneg ‖vBar‖)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma integral_norm_pi_sum_add_const_eq {M : ℕ} (D : Fin M → ProbabilityMeasure Ξ)
    (φ : Fin M → Ξ → E) (B : E) (hφ : ∀ m : Fin M, MemLp (φ m) 2 (D m : Measure Ξ))
    (hmean : ∀ m : Fin M, ∫ y, φ m y ∂(D m : Measure Ξ) = 0) :
    ∫ y : Fin M → Ξ, ‖∑ m : Fin M, φ m (y m) + B‖ ^ 2
        ∂(Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)) =
      ∑ m : Fin M, ∫ y, ‖φ m y‖ ^ 2 ∂(D m : Measure Ξ) + ‖B‖ ^ 2 := by
  let ν := Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)
  have hmem_φ : MemLp (fun y : Fin M → Ξ ↦ ∑ m : Fin M, φ m (y m)) 2 ν :=
    memLp_finsetSum Finset.univ fun m _ ↦
      (hφ m).comp_measurePreserving (measurePreserving_eval _ m)
  have hint_φ_sq : Integrable (fun y : Fin M → Ξ ↦ ‖∑ m : Fin M, φ m (y m)‖ ^ 2) ν :=
    integrable_norm_sq_of_memLp hmem_φ
  have hint_cross : Integrable (fun y : Fin M → Ξ ↦ ⟪∑ m : Fin M, φ m (y m), B⟫) ν :=
    (hmem_φ.integrable one_le_two).inner_const B
  have hcross_zero : ∫ y : Fin M → Ξ, ⟪∑ m : Fin M, φ m (y m), B⟫ ∂ν = 0 := by
    have hcomm : (fun y : Fin M → Ξ ↦ ⟪∑ m : Fin M, φ m (y m), B⟫) =
        (fun y : Fin M → Ξ ↦ ⟪B, ∑ m : Fin M, φ m (y m)⟫) :=
      funext fun y ↦ real_inner_comm _ _
    rw [hcomm, _root_.integral_inner (hmem_φ.integrable one_le_two) B]
    have hzero_sum : ∫ y : Fin M → Ξ, ∑ m : Fin M, φ m (y m) ∂ν = 0 := by
      have hint_m : ∀ m : Fin M, Integrable (fun y : Fin M → Ξ ↦ φ m (y m)) ν :=
        fun m ↦ ((hφ m).comp_measurePreserving (measurePreserving_eval _ m)).integrable one_le_two
      rw [integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [integral_eval_pi D m (hφ m).aestronglyMeasurable, hmean m]
    rw [hzero_sum, inner_zero_right]
  have hexp : ∀ y : Fin M → Ξ, ‖∑ m : Fin M, φ m (y m) + B‖ ^ 2 =
      ‖∑ m : Fin M, φ m (y m)‖ ^ 2 + 2 * ⟪∑ m : Fin M, φ m (y m), B⟫ + ‖B‖ ^ 2 :=
    fun y ↦ norm_add_sq_real _ B
  simp_rw [hexp]
  have hi1 : Integrable (fun y : Fin M → Ξ ↦
      ‖∑ m : Fin M, φ m (y m)‖ ^ 2 + 2 * ⟪∑ m : Fin M, φ m (y m), B⟫) ν :=
    hint_φ_sq.add (hint_cross.const_mul 2)
  rw [integral_add hi1 (integrable_const _), integral_add hint_φ_sq (hint_cross.const_mul 2),
    integral_const_mul, hcross_zero, mul_zero, add_zero, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_norm_sum_pi_centered_eq D φ hφ hmean]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma smooth_global_setup {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) {L : ℝ}
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m))) :
    0 ≤ L ∧
      (∀ t m x y,
        ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖) ∧
      (∀ t, TauCeti.HasLipschitzGrad L
        (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
        (expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D t m)))) :=
  ⟨(hsmooth 0 0).nonneg, fun t m x y ↦ (hsmooth t m).lipschitz x y,
    fun t ↦ hasLipschitzGrad_expectedGlobalLoss fun m ↦ hsmooth t m⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- **Expected regret decomposition:**
under `L`-smooth expected local losses, the expected cumulative network regret over `T` rounds
is bounded by the virtual centralized regret plus `(L / 2)` times the summed expected consensus
error. -/
theorem regret_decomposition {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (xStar : E) (T : ℕ) :
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ (fun t m ω ↦ ω (t, m))
    expectedRegret P (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
        xClient xStar T ≤
      ∑ t ∈ Finset.range T, ∫ ω,
        (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter xClient t ω) -
        expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) xStar) ∂P +
      (L / 2) * ∑ t ∈ Finset.range T, ∫ ω,
        consensusError xClient (fedSeaVirtualIter xClient) t ω ∂P := by
  intro P xClient
  let xVirtual := fedSeaVirtualIter xClient
  let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
  obtain ⟨hL, hlip, hglobal_smooth⟩ := smooth_global_setup f gradF D hsmooth
  have hx_memLp : ∀ t m, MemLp (xClient t m) 2 P :=
    fun t m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : ∀ t, MemLp (xVirtual t) 2 P :=
    fun t ↦ memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hint_c : ∀ t m, Integrable (fun ω ↦ fGlobal t (xClient t m ω)) P :=
    fun t m ↦ integrable_smooth_comp_of_memLp (hglobal_smooth t) (hx_memLp t m)
  have hint_v : ∀ t, Integrable (fun ω ↦ fGlobal t (xVirtual t ω)) P :=
    fun t ↦ integrable_smooth_comp_of_memLp (hglobal_smooth t) (hv_memLp t)
  have hint_ce : ∀ t, Integrable (fun ω ↦ consensusError xClient xVirtual t ω) P :=
    fun t ↦ integrable_consensusError_of_memLp xClient xVirtual t (hx_memLp t) (hv_memLp t)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hpt : ∀ t ω, (M : ℝ)⁻¹ * ∑ m : Fin M, (fGlobal t (xClient t m ω) - fGlobal t xStar) ≤
      (fGlobal t (xVirtual t ω) - fGlobal t xStar) +
        (L / 2) * consensusError xClient xVirtual t ω := by
    intro t ω
    have hdesc : ∀ m : Fin M, fGlobal t (xClient t m ω) - fGlobal t (xVirtual t ω) ≤
        ⟪expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D t j)) (xVirtual t ω),
          xClient t m ω - xVirtual t ω⟫ + (L / 2) * ‖xClient t m ω - xVirtual t ω‖ ^ 2 := by
      intro m
      linarith [(hglobal_smooth t).apply_le_add_inner_add_div_norm_sq
        (xVirtual t ω) (xClient t m ω)]
    have hsum_zero : ∑ m : Fin M,
        ⟪expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D t j)) (xVirtual t ω),
          xClient t m ω - xVirtual t ω⟫ = 0 := by
      rw [← inner_sum]
      have hdiff0 : ∑ m : Fin M, (xClient t m ω - xVirtual t ω) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [xVirtual, fedSeaVirtualIter_def]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul, sub_self]
      rw [hdiff0, inner_zero_right]
    have hsum_ineq : ∑ m : Fin M, (fGlobal t (xClient t m ω) - fGlobal t xStar) ≤
        ∑ m : Fin M, (fGlobal t (xVirtual t ω) - fGlobal t xStar) +
          (L / 2) * ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 := by
      calc ∑ m : Fin M, (fGlobal t (xClient t m ω) - fGlobal t xStar)
          = ∑ m : Fin M, ((fGlobal t (xClient t m ω) - fGlobal t (xVirtual t ω)) +
              (fGlobal t (xVirtual t ω) - fGlobal t xStar)) := by
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ ∑ m : Fin M, (⟪expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D t j))
              (xVirtual t ω), xClient t m ω - xVirtual t ω⟫ +
              (L / 2) * ‖xClient t m ω - xVirtual t ω‖ ^ 2 +
              (fGlobal t (xVirtual t ω) - fGlobal t xStar)) :=
            Finset.sum_le_sum fun m _ ↦ by linarith [hdesc m]
        _ = ∑ m : Fin M, (fGlobal t (xVirtual t ω) - fGlobal t xStar) +
              (L / 2) * ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, zero_add]
            ring
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ineq
    have hmul := mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.mpr hM_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
    simpa [consensusError_def, mul_left_comm, mul_comm] using hmul
  rw [expectedRegret_def]
  have hrhs_int : ∀ t, Integrable (fun ω ↦
      (fGlobal t (xVirtual t ω) - fGlobal t xStar) +
        (L / 2) * consensusError xClient xVirtual t ω) P := fun t ↦
    ((hint_v t).sub (integrable_const _)).add ((hint_ce t).const_mul (L / 2))
  have hlhs_int : ∀ t, Integrable (fun ω ↦
      (M : ℝ)⁻¹ * ∑ m : Fin M, (fGlobal t (xClient t m ω) - fGlobal t xStar)) P := fun t ↦
    (integrable_finsetSum Finset.univ fun m _ ↦ (hint_c t m).sub (integrable_const _)).const_mul
      (M : ℝ)⁻¹
  calc (M : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ m : Fin M,
        (∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t xStar)
      = ∑ t ∈ Finset.range T, ∫ ω,
          (M : ℝ)⁻¹ * ∑ m : Fin M, (fGlobal t (xClient t m ω) - fGlobal t xStar) ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_const_mul]
        have hint_sub : ∀ m : Fin M,
            Integrable (fun ω ↦ fGlobal t (xClient t m ω) - fGlobal t xStar) P :=
          fun m ↦ (hint_c t m).sub (integrable_const _)
        rw [integral_finsetSum Finset.univ fun m _ ↦ hint_sub m]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_sub (hint_c t m) (integrable_const _), integral_const, measureReal_def,
          measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ ∑ t ∈ Finset.range T, ∫ ω, ((fGlobal t (xVirtual t ω) - fGlobal t xStar) +
          (L / 2) * consensusError xClient xVirtual t ω) ∂P :=
        Finset.sum_le_sum fun t _ ↦ integral_mono (hlhs_int t) (hrhs_int t) (hpt t)
    _ = ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P +
          (L / 2) * ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P := by
        have hint_vsub : ∀ t, Integrable (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) P :=
          fun t ↦ (hint_v t).sub (integrable_const _)
        have hpt_int : ∀ t, ∫ ω, ((fGlobal t (xVirtual t ω) - fGlobal t xStar) +
            (L / 2) * consensusError xClient xVirtual t ω) ∂P =
            ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P +
              (L / 2) * ∫ ω, consensusError xClient xVirtual t ω ∂P := fun t ↦ by
          rw [integral_add (hint_vsub t) ((hint_ce t).const_mul (L / 2)), integral_const_mul]
        simp_rw [hpt_int, Finset.sum_add_distrib, ← Finset.mul_sum]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma pi_progress_per_iteration {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : Fin M → ProbabilityMeasure Ξ) (σ : Fin M → ℝ) {L : ℝ}
    (hgradF_memLp : ∀ m x, MemLp (gradF x) 2 (D m : Measure Ξ))
    (hvar : ∀ m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D m) x‖ ^ 2 ∂(D m : Measure Ξ) ≤ (σ m) ^ 2)
    (hsmooth : ∀ m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D m)) (expectedLocalGrad gradF (D m)))
    {xTimeStar : E}
    (hxTimeStar : IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D m)))
      Set.univ xTimeStar)
    (x : Fin M → E) :
    let xBar : E := (M : ℝ)⁻¹ • ∑ m : Fin M, x m
    let fGlobal := expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D m))
    ∫ y : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2
        ∂(Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)) ≤
      (10 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ m) ^ 2) +
        2 * L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) +
        4 * L * (fGlobal xBar - fGlobal xTimeStar) := by
  intro xBar fGlobal
  let ν := Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)
  let gLocal : Fin M → E → E := fun m ↦ expectedLocalGrad gradF (D m)
  let gGlobal : E → E := expectedGlobalGrad gLocal
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsmooth_g : TauCeti.HasLipschitzGrad L fGlobal gGlobal :=
    hasLipschitzGrad_expectedGlobalLoss hsmooth
  have hcomp_memLp : ∀ m z, MemLp (fun y : Fin M → Ξ ↦ gradF z (y m)) 2 ν := fun m z ↦
    (hgradF_memLp m z).comp_measurePreserving
      (measurePreserving_eval (fun j : Fin M ↦ (D j : Measure Ξ)) m)
  have hmem_bar : MemLp (fun y : Fin M → Ξ ↦ ∑ m : Fin M, gradF xBar (y m)) 2 ν :=
    memLp_finsetSum Finset.univ fun m _ ↦ hcomp_memLp m xBar
  have hmem_diff : MemLp (fun y : Fin M → Ξ ↦
      ∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))) 2 ν :=
    memLp_finsetSum Finset.univ fun m _ ↦ (hcomp_memLp m (x m)).sub (hcomp_memLp m xBar)
  have hint_bar : Integrable (fun y : Fin M → Ξ ↦ ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2) ν :=
    integrable_norm_sq_of_memLp hmem_bar
  have hint_diff : Integrable (fun y : Fin M → Ξ ↦
      ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2) ν :=
    integrable_norm_sq_of_memLp hmem_diff
  have hsplit1 : ∫ y : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2 ∂ν ≤
      (2 / (M : ℝ) ^ 2) * ∫ y : Fin M → Ξ, ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2 ∂ν +
        (2 / (M : ℝ) ^ 2) * ∫ y : Fin M → Ξ,
          ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2 ∂ν := by
    have hpt : ∀ y : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2 ≤
        (2 / (M : ℝ) ^ 2) * ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2 +
          (2 / (M : ℝ) ^ 2) * ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2 := by
      intro y
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow, inv_pow]
      have hsum_eq : ∑ m : Fin M, gradF (x m) (y m) =
          ∑ m : Fin M, gradF xBar (y m) +
            ∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by abel
      rw [hsum_eq]
      have h2 := norm_add_sq_le_two_mul_local (x := ∑ m : Fin M, gradF xBar (y m))
        (y := ∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m)))
      ring_nf at h2 ⊢
      nlinarith [inv_nonneg.mpr (sq_nonneg (M : ℝ))]
    have hmem_lhs : MemLp (fun y : Fin M → Ξ ↦
        (M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)) 2 ν :=
      (memLp_finsetSum Finset.univ fun m _ ↦ hcomp_memLp m (x m)).const_smul (M : ℝ)⁻¹
    have hint_lhs : Integrable (fun y : Fin M → Ξ ↦
        ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2) ν :=
      integrable_norm_sq_of_memLp hmem_lhs
    calc ∫ y : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2 ∂ν
        ≤ ∫ y : Fin M → Ξ, ((2 / (M : ℝ) ^ 2) * ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2 +
            (2 / (M : ℝ) ^ 2) *
              ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2) ∂ν :=
          integral_mono hint_lhs ((hint_bar.const_mul _).add (hint_diff.const_mul _)) hpt
      _ = (2 / (M : ℝ) ^ 2) * ∫ y : Fin M → Ξ, ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2 ∂ν +
            (2 / (M : ℝ) ^ 2) * ∫ y : Fin M → Ξ,
              ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2 ∂ν := by
          rw [integral_add (hint_bar.const_mul _) (hint_diff.const_mul _),
            integral_const_mul, integral_const_mul]
  let φ₁ : Fin M → Ξ → E := fun m y ↦ gradF xBar y - gLocal m xBar
  have hφ₁_mem : ∀ m, MemLp (φ₁ m) 2 (D m : Measure Ξ) :=
    fun m ↦ (hgradF_memLp m xBar).sub (memLp_const (E := E) _)
  have hφ₁_mean : ∀ m, ∫ y, φ₁ m y ∂(D m : Measure Ξ) = 0 := by
    intro m
    rw [integral_sub ((hgradF_memLp m xBar).integrable one_le_two) (integrable_const _),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_self _
  have hterm1 : (2 / (M : ℝ) ^ 2) * ∫ y : Fin M → Ξ, ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2 ∂ν ≤
      (2 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 + 4 * L * (fGlobal xBar - fGlobal xTimeStar) := by
    let B₁ : E := (M : ℝ) • gGlobal xBar
    have hB₁_eq : ∑ m : Fin M, gLocal m xBar = B₁ := by
      simp only [B₁, gGlobal, expectedGlobalGrad_def, smul_smul, mul_inv_cancel₀ hM_pos.ne',
        one_smul]
    have hsum1 : ∀ y : Fin M → Ξ, ∑ m : Fin M, gradF xBar (y m) =
        ∑ m : Fin M, φ₁ m (y m) + B₁ := by
      intro y
      rw [← hB₁_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by simp [φ₁]
    have hint_eq1 : ∫ y : Fin M → Ξ, ‖∑ m : Fin M, gradF xBar (y m)‖ ^ 2 ∂ν =
        ∑ m : Fin M, ∫ y, ‖φ₁ m y‖ ^ 2 ∂(D m : Measure Ξ) + ‖B₁‖ ^ 2 := by
      simp_rw [hsum1]
      exact integral_norm_pi_sum_add_const_eq D φ₁ B₁ hφ₁_mem hφ₁_mean
    have hB₁_bound : (2 / (M : ℝ) ^ 2) * ‖B₁‖ ^ 2 ≤ 4 * L * (fGlobal xBar - fGlobal xTimeStar) := by
      have hgrad_sq := hsmooth_g.norm_grad_sq_le_two_mul_sub_of_isMin hxTimeStar xBar
      have hB₁_norm : ‖B₁‖ ^ 2 = (M : ℝ) ^ 2 * ‖gGlobal xBar‖ ^ 2 := by
        simp [B₁, norm_smul, mul_pow]
      rw [hB₁_norm]
      have hcancel : (2 / (M : ℝ) ^ 2) * ((M : ℝ) ^ 2 * ‖gGlobal xBar‖ ^ 2) =
          2 * ‖gGlobal xBar‖ ^ 2 := by
        field_simp [hM_pos.ne']
      rw [hcancel]
      linarith
    rw [hint_eq1, mul_add]
    have hvar_sum : ∑ m : Fin M, ∫ y, ‖φ₁ m y‖ ^ 2 ∂(D m : Measure Ξ) ≤ ∑ m : Fin M, (σ m) ^ 2 :=
      Finset.sum_le_sum fun m _ ↦ hvar m xBar
    have hvar_mul : (2 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∫ y, ‖φ₁ m y‖ ^ 2 ∂(D m : Measure Ξ) ≤
        (2 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 :=
      mul_le_mul_of_nonneg_left hvar_sum (by positivity)
    linarith
  let φ₂ : Fin M → Ξ → E :=
    fun m y ↦ (gradF (x m) y - gLocal m (x m)) - (gradF xBar y - gLocal m xBar)
  have hφ₂_mem : ∀ m, MemLp (φ₂ m) 2 (D m : Measure Ξ) :=
    fun m ↦ ((hgradF_memLp m (x m)).sub (memLp_const (E := E) _)).sub
      ((hgradF_memLp m xBar).sub (memLp_const (E := E) _))
  have hφ₂_mean : ∀ m, ∫ y, φ₂ m y ∂(D m : Measure Ξ) = 0 := by
    intro m
    have ha : Integrable (fun y ↦ gradF (x m) y - gLocal m (x m)) (D m : Measure Ξ) :=
      ((hgradF_memLp m (x m)).integrable one_le_two).sub (integrable_const _)
    have hb : Integrable (fun y ↦ gradF xBar y - gLocal m xBar) (D m : Measure Ξ) :=
      ((hgradF_memLp m xBar).integrable one_le_two).sub (integrable_const _)
    rw [integral_sub ha hb]
    have ha0 : ∫ y, (gradF (x m) y - gLocal m (x m)) ∂(D m : Measure Ξ) = 0 := by
      rw [integral_sub ((hgradF_memLp m (x m)).integrable one_le_two) (integrable_const _),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      exact sub_self _
    rw [ha0, hφ₁_mean m, sub_zero]
  have hterm2 : (2 / (M : ℝ) ^ 2) * ∫ y : Fin M → Ξ,
        ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2 ∂ν ≤
      (8 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 +
        2 * L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) := by
    let B₂ : E := ∑ m : Fin M, (gLocal m (x m) - gLocal m xBar)
    have hsum2 : ∀ y : Fin M → Ξ,
        ∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m)) =
          ∑ m : Fin M, φ₂ m (y m) + B₂ := by
      intro y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by simp [φ₂]; abel
    have hint_eq2 : ∫ y : Fin M → Ξ,
        ‖∑ m : Fin M, (gradF (x m) (y m) - gradF xBar (y m))‖ ^ 2 ∂ν =
        ∑ m : Fin M, ∫ y, ‖φ₂ m y‖ ^ 2 ∂(D m : Measure Ξ) + ‖B₂‖ ^ 2 := by
      simp_rw [hsum2]
      exact integral_norm_pi_sum_add_const_eq D φ₂ B₂ hφ₂_mem hφ₂_mean
    have hφ₂_bound : ∀ m, ∫ y, ‖φ₂ m y‖ ^ 2 ∂(D m : Measure Ξ) ≤ 4 * (σ m) ^ 2 := by
      intro m
      have ha : MemLp (fun y ↦ gradF (x m) y - gLocal m (x m)) 2 (D m : Measure Ξ) :=
        (hgradF_memLp m (x m)).sub (memLp_const (E := E) _)
      have hb : MemLp (fun y ↦ gradF xBar y - gLocal m xBar) 2 (D m : Measure Ξ) :=
        (hgradF_memLp m xBar).sub (memLp_const (E := E) _)
      have hia : Integrable (fun y ↦ ‖gradF (x m) y - gLocal m (x m)‖ ^ 2) (D m : Measure Ξ) :=
        integrable_norm_sq_of_memLp ha
      have hib : Integrable (fun y ↦ ‖gradF xBar y - gLocal m xBar‖ ^ 2) (D m : Measure Ξ) :=
        integrable_norm_sq_of_memLp hb
      have hic : Integrable (fun y ↦ ‖φ₂ m y‖ ^ 2) (D m : Measure Ξ) :=
        integrable_norm_sq_of_memLp (hφ₂_mem m)
      have hpt2 : ∀ y, ‖φ₂ m y‖ ^ 2 ≤
          2 * ‖gradF (x m) y - gLocal m (x m)‖ ^ 2 + 2 * ‖gradF xBar y - gLocal m xBar‖ ^ 2 := by
        intro y
        have hadd := norm_add_sq_le_two_mul_local
          (x := gradF (x m) y - gLocal m (x m)) (y := -(gradF xBar y - gLocal m xBar))
        rw [norm_neg] at hadd
        simpa [φ₂, sub_eq_add_neg] using hadd
      have hmono2 := integral_mono hic ((hia.const_mul 2).add (hib.const_mul 2)) hpt2
      simp only [Pi.add_apply] at hmono2
      rw [integral_add (hia.const_mul 2) (hib.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono2
      linarith [hvar m (x m), hvar m xBar]
    have hB₂_bound : ‖B₂‖ ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, L ^ 2 * ‖x m - xBar‖ ^ 2 := by
      calc ‖B₂‖ ^ 2
          ≤ (Finset.univ.card : ℝ) * ∑ m : Fin M, ‖gLocal m (x m) - gLocal m xBar‖ ^ 2 :=
            norm_sum_sq_le_card_mul_sum_norm_sq_local Finset.univ
              (fun m ↦ gLocal m (x m) - gLocal m xBar)
        _ ≤ (M : ℝ) * ∑ m : Fin M, L ^ 2 * ‖x m - xBar‖ ^ 2 := by
            rw [Finset.card_univ, Fintype.card_fin]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg M)
            have h1 := (hsmooth m).lipschitz (x m) xBar
            have h2 : 0 ≤ L * ‖x m - xBar‖ :=
              mul_nonneg (hsmooth m).nonneg (norm_nonneg (x m - xBar))
            nlinarith [norm_nonneg (gLocal m (x m) - gLocal m xBar)]
    rw [hint_eq2, mul_add]
    have hsum_φ₂ : ∑ m : Fin M, ∫ y, ‖φ₂ m y‖ ^ 2 ∂(D m : Measure Ξ) ≤
        4 * ∑ m : Fin M, (σ m) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ hφ₂_bound m
    have hpart1 : (2 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∫ y, ‖φ₂ m y‖ ^ 2 ∂(D m : Measure Ξ) ≤
        (8 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_φ₂ (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ) ^ 2)
      have heq : (2 / (M : ℝ) ^ 2) * (4 * ∑ m : Fin M, (σ m) ^ 2) =
          (8 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 := by ring
      linarith
    have hpart2 : (2 / (M : ℝ) ^ 2) * ‖B₂‖ ^ 2 ≤
        2 * L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hB₂_bound (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ) ^ 2)
      have heq : (2 / (M : ℝ) ^ 2) * ((M : ℝ) * ∑ m : Fin M, L ^ 2 * ‖x m - xBar‖ ^ 2) =
          2 * L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) := by
        rw [← Finset.mul_sum]
        field_simp [hM_pos.ne']
      linarith
    linarith
  have hcombine : (2 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 +
      (8 / (M : ℝ) ^ 2) * ∑ m : Fin M, (σ m) ^ 2 =
      (10 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ m) ^ 2) := by
    field_simp [hM_pos.ne']
    ring
  linarith

omit [SecondCountableTopology E] in
/-- **Per-iteration gradient second-moment bound (conditional form):**
conditional on `ℱ_t`, the second moment of the averaged stochastic gradient is bounded almost
everywhere by `(10 / M) * σ_t^2 + 2 * L^2 * V_t + 4 * L * (f_t(x_t) - f_t(x_t^*))` when `x_t^*`
minimizes `f_t` globally. -/
theorem progress_per_iteration_condExp {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (t : ℕ) :
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ (fun t m ω ↦ ω (t, m))
    P[fun ω ↦ ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 |
        seaFiltration (Ξ := Ξ) M t] ≤ᵐ[P]
      fun ω ↦ (10 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
        2 * L ^ 2 * consensusError xClient (fedSeaVirtualIter xClient) t ω +
        4 * L * (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter xClient t ω) -
          expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) (xTimeStar t)) := by
  intro P xClient
  let xVirtual := fedSeaVirtualIter xClient
  let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
  obtain ⟨hL, hlip, _⟩ := smooth_global_setup f gradF D hsmooth
  have hce := condExp_norm_sum_pi_ae_eq gradF D σ hL hgradF hgradF_memLp hvar hlip t
    (xClient t)
    (fun m ↦ stronglyMeasurable_fedSeaClientIter gradF η τ x₁ hgradF t m)
    (fun m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m)
  filter_upwards [hce] with ω hω
  rw [hω]
  exact pi_progress_per_iteration f gradF (D t) (σ t) (hgradF_memLp t) (hvar t) (hsmooth t)
    (hxTimeStar t) (fun m ↦ xClient t m ω)

omit [SecondCountableTopology E] in
/-- **Per-iteration gradient second-moment bound (expected form):**
taking total expectation in `progress_per_iteration_condExp` bounds
`E[‖(1 / M) ∑_m g_{t,m}‖^2]` in terms of `σ_t^2`, `E[V_t]`, and `E[f_t(x_t) - f_t(x_t^*)]`. -/
theorem progress_per_iteration {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (t : ℕ) :
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ (fun t m ω ↦ ω (t, m))
    ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 ∂P ≤
      (10 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
        2 * L ^ 2 * ∫ ω, consensusError xClient (fedSeaVirtualIter xClient) t ω ∂P +
        4 * L * ∫ ω, (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter xClient t ω) -
          expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) (xTimeStar t)) ∂P := by
  intro P xClient
  let xVirtual := fedSeaVirtualIter xClient
  let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
  obtain ⟨hL, hlip, hglobal_smooth⟩ := smooth_global_setup f gradF D hsmooth
  have hx_memLp : ∀ m, MemLp (xClient t m) 2 P :=
    fun m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : MemLp (xVirtual t) 2 P :=
    memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hint_ce : Integrable (fun ω ↦ consensusError xClient xVirtual t ω) P :=
    integrable_consensusError_of_memLp xClient xVirtual t hx_memLp hv_memLp
  have hint_f : Integrable (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) P :=
    (integrable_smooth_comp_of_memLp (hglobal_smooth t) hv_memLp).sub (integrable_const _)
  let C₀ : ℝ := (10 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2)
  have hint_rhs : Integrable (fun ω ↦ C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω +
      4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t))) P :=
    ((integrable_const C₀).add (hint_ce.const_mul (2 * L ^ 2))).add (hint_f.const_mul (4 * L))
  have hce_bound := progress_per_iteration_condExp f gradF D σ η τ x₁ hgradF hgradF_memLp hvar
    hsmooth xTimeStar hxTimeStar t
  calc ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 ∂P
      = ∫ ω, P[fun ω ↦ ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 |
          seaFiltration (Ξ := Ξ) M t] ω ∂P :=
        (integral_condExp ((seaFiltration (Ξ := Ξ) M).le t)).symm
    _ ≤ ∫ ω, (C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω +
          4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t))) ∂P :=
        integral_mono_ae integrable_condExp hint_rhs hce_bound
    _ = C₀ + 2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual t ω ∂P +
          4 * L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P := by
        have hi1 : Integrable (fun ω ↦ C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω) P :=
          (integrable_const C₀).add (hint_ce.const_mul (2 * L ^ 2))
        have hi2 : Integrable
            (fun ω ↦ 4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t))) P :=
          hint_f.const_mul (4 * L)
        rw [integral_add hi1 hi2,
          integral_add (integrable_const C₀) (hint_ce.const_mul (2 * L ^ 2)),
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul, integral_const_mul]

private lemma card_syncWindow_for_fixed_t (τ T t : ℕ) (hτ : 1 ≤ τ) :
    ((Finset.range T).filter (fun i ↦ inSyncWindow τ i t)).card ≤ τ - 1 := by
  by_cases h1 : 1 ≤ t
  · by_cases hmod : (t - 1) % τ = 0
    · have hempty : (Finset.range T).filter (fun i ↦ inSyncWindow τ i t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        simp [inSyncWindow_def, hmod]
      simp [hempty]
    · have hsub : (Finset.range T).filter (fun i ↦ inSyncWindow τ i t) ⊆
          Finset.Ico ((t - 1) / τ * τ + 1) t := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hi.2 with ⟨_, _, hle, hlt⟩
        exact Finset.mem_Ico.mpr ⟨hle, hlt⟩
      have hdm : (t - 1) / τ * τ + (t - 1) % τ = t - 1 := by
        rw [mul_comm]
        exact Nat.div_add_mod (t - 1) τ
      have hlt_mod : (t - 1) % τ < τ := Nat.mod_lt (t - 1) hτ
      calc ((Finset.range T).filter (fun i ↦ inSyncWindow τ i t)).card
          ≤ (Finset.Ico ((t - 1) / τ * τ + 1) t).card := Finset.card_le_card hsub
        _ = t - ((t - 1) / τ * τ + 1) := Nat.card_Ico _ _
        _ ≤ τ - 1 := by omega
  · have hempty : (Finset.range T).filter (fun i ↦ inSyncWindow τ i t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      simp [inSyncWindow_def, h1]
    simp [hempty]

/-- **Unified client-drift / consensus-error bound for time-varying step sizes:**
under boundedness of the convex domain `X`, iterate invariance (`x_{t,m} ∈ X` for `t < T`), and
step-size condition `4 * L * (τ - 1) * η_t ≤ 1` for `t < T`, the summed expected consensus error
satisfies
`∑_{t < T} E[V_t] ≤ 4(τ - 1) ∑_{t < T} η_t^2 σ_t^2 + 8(τ - 1)^2 ∑_{t < T} η_t^2 ζ_t^2`. -/
theorem sum_consensusError_step_seq_le {M : ℕ} [NeZero M] (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    {X : Set E} (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF η τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (hη_nonneg : ∀ t < T, 0 ≤ η t) (hη_step : ∀ t < T, 4 * L * ((τ : ℝ) - 1) * η t ≤ 1) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      4 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
      8 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t := by
  intro ξ P xClient xVirtual gradLocal gradGlobal
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp
  let ℱ := seaFiltration (Ξ := Ξ) M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨ξ₀⟩ : Nonempty Ξ := Measure.nonempty_of_neZero (D 0 ⟨0, NeZero.pos M⟩ : Measure Ξ)
  let ω₀ : ℕ × Fin M → Ξ := fun _ ↦ ξ₀
  have hx₁_mem : x₁ ∈ X := hx_mem 0 hT_pos ⟨0, NeZero.pos M⟩ ω₀
  have hx_meas : ∀ t m, StronglyMeasurable[ℱ t] (xClient t m) :=
    fun t m ↦ stronglyMeasurable_fedSeaClientIter gradF η τ x₁ hgradF t m
  have hx_memLp : ∀ t m, MemLp (xClient t m) 2 P :=
    fun t m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : ∀ t, MemLp (xVirtual t) 2 P :=
    fun t ↦ memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hg_memLp : ∀ t m, MemLp (fun ω ↦ gradLocal t m (xClient t m ω)) 2 P :=
    fun t m ↦ memLp_lipschitz_comp_of_memLp hL (hlip t m) (hx_memLp t m)
  have hgrad_memLp : ∀ t m, MemLp (fun ω ↦ gradF (xClient t m ω) (ξ t m ω)) 2 P :=
    fun t m ↦ memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m
      (hx_meas t m) (hx_memLp t m)
  let eps : ℕ → Fin M → (ℕ × Fin M → Ξ) → E :=
    fun t m ω ↦ gradF (xClient t m ω) (ξ t m ω) - gradLocal t m (xClient t m ω)
  have heps_memLp : ∀ t m, MemLp (eps t m) 2 P :=
    fun t m ↦ (hgrad_memLp t m).sub (hg_memLp t m)
  have heps_meas : ∀ t m, StronglyMeasurable[ℱ (t + 1)] (eps t m) := by
    intro t m
    have hx1 : StronglyMeasurable[ℱ (t + 1)] (xClient t m) :=
      (hx_meas t m).mono (ℱ.mono (Nat.le_succ t))
    have hξ1 : Measurable[ℱ (t + 1)] (ξ t m) := seaSample_measurable_succ M t m
    have hg1 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ gradF (xClient t m ω) (ξ t m ω)) :=
      hgradF.comp_measurable (hx1.measurable.prodMk hξ1)
    have hg_cont : Continuous (gradLocal t m) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip t m x y).continuous
    have hg2 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ gradLocal t m (xClient t m ω)) :=
      hg_cont.stronglyMeasurable.comp_measurable hx1.measurable
    exact hg1.sub hg2
  let N : ℕ → Fin M → (ℕ × Fin M → Ξ) → E :=
    fun t m ω ↦ (M : ℝ)⁻¹ • ∑ j : Fin M, eps t j ω - eps t m ω
  let Ddrift : ℕ → Fin M → (ℕ × Fin M → Ξ) → E :=
    fun t m ω ↦ (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal t j (xClient t j ω) -
      gradLocal t m (xClient t m ω)
  have hN_memLp : ∀ t m, MemLp (N t m) 2 P := fun t m ↦
    ((memLp_finsetSum Finset.univ fun j _ ↦ heps_memLp t j).const_smul (M : ℝ)⁻¹).sub
      (heps_memLp t m)
  have hN_meas : ∀ t m, StronglyMeasurable[ℱ (t + 1)] (N t m) := fun t m ↦
    ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ heps_meas t j).const_smul
      (M : ℝ)⁻¹).sub (heps_meas t m)
  have hD_memLp : ∀ t m, MemLp (Ddrift t m) 2 P := fun t m ↦
    ((memLp_finsetSum Finset.univ fun j _ ↦ hg_memLp t j).const_smul (M : ℝ)⁻¹).sub
      (hg_memLp t m)
  have hN_orth : ∀ i j : ℕ, i < j → ∀ m : Fin M,
      ∫ ω, ⟪N i m ω, N j m ω⟫ ∂P = 0 := by
    intro i j hij m
    have hint_j : ∀ l : Fin M, Integrable (fun ω ↦ ⟪N i m ω, eps j l ω⟫) P :=
      fun l ↦ integrable_inner_of_memLp (hN_memLp i m) (heps_memLp j l)
    have hzero_l : ∀ l : Fin M, ∫ ω, ⟪N i m ω, eps j l ω⟫ ∂P = 0 := fun l ↦
      integral_inner_past_stochGradNoise_eq_zero gradF D σ hL hgradF hgradF_memLp hvar hlip hij l
        (hN_meas i m) (hN_memLp i m) (hx_meas j l) (hx_memLp j l)
    have hexp_N : ∀ ω, ⟪N i m ω, N j m ω⟫ =
        (M : ℝ)⁻¹ * ∑ l : Fin M, ⟪N i m ω, eps j l ω⟫ - ⟪N i m ω, eps j m ω⟫ := by
      intro ω
      simp only [N, inner_sub_right, inner_smul_right, inner_sum]
    simp_rw [hexp_N]
    rw [integral_sub ((integrable_finsetSum Finset.univ fun l _ ↦ hint_j l).const_mul (M : ℝ)⁻¹)
      (hint_j m), integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_j l]
    simp [hzero_l]
  have hN_sq_sum : ∀ (S : Finset ℕ) (m : Fin M),
      ∫ ω, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 ∂P = ∑ i ∈ S, (η i) ^ 2 * ∫ ω, ‖N i m ω‖ ^ 2 ∂P := by
    intro S m
    have hint_ij : ∀ i j : ℕ, Integrable (fun ω ↦ (η i * η j) * ⟪N i m ω, N j m ω⟫) P :=
      fun i j ↦ (integrable_inner_of_memLp (hN_memLp i m) (hN_memLp j m)).const_mul (η i * η j)
    have hexp : ∀ ω, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (η i * η j) * ⟪N i m ω, N j m ω⟫ := by
      intro ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, inner_smul_right]
      ring
    simp_rw [hexp]
    rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum S fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsingle : ∑ j ∈ S, ∫ ω, (η i * η j) * ⟪N i m ω, N j m ω⟫ ∂P =
        ∫ ω, (η i * η i) * ⟪N i m ω, N i m ω⟫ ∂P := by
      refine Finset.sum_eq_single_of_mem i hi fun j _ hij ↦ ?_
      rw [integral_const_mul]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [hN_orth i j hlt m, mul_zero]
      · exact False.elim (hij rfl)
      · have hcomm : (fun ω ↦ ⟪N i m ω, N j m ω⟫) = (fun ω ↦ ⟪N j m ω, N i m ω⟫) :=
          funext fun ω ↦ real_inner_comm _ _
        rw [hcomm, hN_orth j i hgt m, mul_zero]
    rw [integral_finsetSum S fun j _ ↦ hint_ij i j, hsingle, integral_const_mul]
    simp [sq]
  have hN_var_avg : ∀ i : ℕ, (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖N i m ω‖ ^ 2 ∂P ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2 := by
    intro i
    have hint_N : ∀ m : Fin M, Integrable (fun ω ↦ ‖N i m ω‖ ^ 2) P :=
      fun m ↦ integrable_norm_sq_of_memLp (hN_memLp i m)
    have hint_eps : ∀ m : Fin M, Integrable (fun ω ↦ ‖eps i m ω‖ ^ 2) P :=
      fun m ↦ integrable_norm_sq_of_memLp (heps_memLp i m)
    have hpt_sum : ∀ ω, ∑ m : Fin M, ‖N i m ω‖ ^ 2 ≤ ∑ m : Fin M, ‖eps i m ω‖ ^ 2 :=
      fun ω ↦ sum_norm_sub_avg_sq_le_local (fun m ↦ eps i m ω)
    have hint_sum : ∑ m : Fin M, ∫ ω, ‖N i m ω‖ ^ 2 ∂P ≤
        ∑ m : Fin M, ∫ ω, ‖eps i m ω‖ ^ 2 ∂P := by
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_N m,
        ← integral_finsetSum Finset.univ fun m _ ↦ hint_eps m]
      exact integral_mono (integrable_finsetSum Finset.univ fun m _ ↦ hint_N m)
        (integrable_finsetSum Finset.univ fun m _ ↦ hint_eps m) hpt_sum
    have heps_bd : ∀ m : Fin M, ∫ ω, ‖eps i m ω‖ ^ 2 ∂P ≤ (σ i m) ^ 2 := by
      intro m
      let fProd : E × Ξ → ℝ := fun p ↦ ‖gradF p.1 p.2 - gradLocal i m p.1‖ ^ 2
      have hg_cont : Continuous (gradLocal i m) :=
        (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
          simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip i m x y).continuous
      have hfProd : StronglyMeasurable fProd :=
        (hgradF.sub (hg_cont.stronglyMeasurable.comp_measurable measurable_fst)).norm.pow 2
      have hprod : P.map (fun ω : ℕ × Fin M → Ξ ↦ (xClient i m ω, ξ i m ω)) =
          (P.map (xClient i m)).prod (D i m : Measure Ξ) := by
        have hr := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
          (ℱ.le i) (hx_meas i m).measurable (measurable_pi_apply (i, m))
          (indep_seaSample_coord D i m) MeasurableSet.univ
        simpa [P, Measure.restrict_univ, seaSample_map_eq M D i m] using hr
      have hmeas_pair : Measurable (fun ω : ℕ × Fin M → Ξ ↦ (xClient i m ω, ξ i m ω)) :=
        ((hx_meas i m).measurable.mono (ℱ.le i) le_rfl).prodMk (measurable_pi_apply (i, m))
      have hint_prod : Integrable fProd ((P.map (xClient i m)).prod (D i m : Measure Ξ)) := by
        rw [← hprod, integrable_map_measure hfProd.aestronglyMeasurable hmeas_pair.aemeasurable]
        exact hint_eps m
      have heq_fub : ∫ ω, ‖eps i m ω‖ ^ 2 ∂P =
          ∫ x, (∫ y, ‖gradF x y - gradLocal i m x‖ ^ 2 ∂(D i m : Measure Ξ))
            ∂(P.map (xClient i m)) := by
        calc ∫ ω, ‖eps i m ω‖ ^ 2 ∂P
            = ∫ p : E × Ξ, fProd p ∂(P.map (fun ω ↦ (xClient i m ω, ξ i m ω))) :=
              (integral_map hmeas_pair.aemeasurable hfProd.aestronglyMeasurable).symm
          _ = ∫ x, (∫ y, ‖gradF x y - gradLocal i m x‖ ^ 2 ∂(D i m : Measure Ξ))
                ∂(P.map (xClient i m)) := by
              rw [hprod, integral_prod fProd hint_prod]
      rw [heq_fub]
      have hint_y : Integrable
          (fun x ↦ ∫ y, ‖gradF x y - gradLocal i m x‖ ^ 2 ∂(D i m : Measure Ξ))
          (P.map (xClient i m)) :=
        hint_prod.integral_prod_left
      have huniv : (P.map (xClient i m)).real Set.univ = 1 := by
        rw [measureReal_def, Measure.map_apply
          ((hx_meas i m).measurable.mono (ℱ.le i) le_rfl) MeasurableSet.univ,
          Set.preimage_univ, measure_univ, ENNReal.toReal_one]
      calc ∫ x, (∫ y, ‖gradF x y - gradLocal i m x‖ ^ 2 ∂(D i m : Measure Ξ))
              ∂(P.map (xClient i m))
          ≤ ∫ _x : E, (σ i m) ^ 2 ∂(P.map (xClient i m)) :=
            integral_mono hint_y (integrable_const _) (hvar i m)
        _ = (σ i m) ^ 2 := by rw [integral_const, huniv, one_smul]
    calc (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖N i m ω‖ ^ 2 ∂P
        ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖eps i m ω‖ ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left hint_sum (inv_nonneg.mpr hM_pos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ heps_bd m)
            (inv_nonneg.mpr hM_pos.le)
  have hD_pt : ∀ i < T, ∀ ω, (M : ℝ)⁻¹ * ∑ m : Fin M, ‖Ddrift i m ω‖ ^ 2 ≤
      2 * L ^ 2 * consensusError xClient xVirtual i ω +
        2 * spatialHeterogeneitySq gradLocal gradGlobal X i := by
    intro i hi ω
    let u : Fin M → E := fun m ↦ gradLocal i m (xClient i m ω) - gradLocal i m (xVirtual i ω)
    let w : Fin M → E := fun m ↦ gradLocal i m (xVirtual i ω) - gradGlobal i (xVirtual i ω)
    have hD_eq : ∀ m : Fin M, Ddrift i m ω =
        ((M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m) - w m := by
      intro m
      have hsub_sum : (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xClient i j ω) =
          (M : ℝ)⁻¹ • ∑ j : Fin M, u j + (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xVirtual i ω) := by
        rw [← smul_add, ← Finset.sum_add_distrib]
        refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp [u]
      have hg_eq : (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xVirtual i ω) =
          gradGlobal i (xVirtual i ω) := rfl
      simp only [Ddrift, u, w]
      rw [hsub_sum, hg_eq]
      abel
    have hpt_D : ∀ m : Fin M, ‖Ddrift i m ω‖ ^ 2 ≤
        2 * ‖(M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m‖ ^ 2 + 2 * ‖w m‖ ^ 2 := by
      intro m
      rw [hD_eq m, sub_eq_add_neg]
      simpa [norm_neg] using norm_add_sq_le_two_mul_local
        (x := (M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m) (y := -w m)
    have hsum_u : ∑ m : Fin M, ‖(M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m‖ ^ 2 ≤
        L ^ 2 * ∑ m : Fin M, ‖xClient i m ω - xVirtual i ω‖ ^ 2 := by
      calc ∑ m : Fin M, ‖(M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m‖ ^ 2
          ≤ ∑ m : Fin M, ‖u m‖ ^ 2 := sum_norm_sub_avg_sq_le_local u
        _ ≤ ∑ m : Fin M, L ^ 2 * ‖xClient i m ω - xVirtual i ω‖ ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hl := hlip i m (xClient i m ω) (xVirtual i ω)
            have h2 : 0 ≤ L * ‖xClient i m ω - xVirtual i ω‖ :=
              mul_nonneg hL (norm_nonneg (xClient i m ω - xVirtual i ω))
            nlinarith [norm_nonneg (u m)]
        _ = L ^ 2 * ∑ m : Fin M, ‖xClient i m ω - xVirtual i ω‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have hv_mem : xVirtual i ω ∈ X :=
      fedSeaVirtualIter_mem_of_mem hX_conv (fun m ↦ hx_mem i hi m ω)
    have hbdd : BddAbove ((fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M,
        ‖gradLocal i m x - gradGlobal i x‖ ^ 2) '' X) :=
      spatialHeterogeneitySq_bddAbove hL gradLocal hX_bdd i fun m ↦
        LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
          simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip i m x y
    have hhet := average_norm_grad_sub_sq_le_spatialHeterogeneitySq gradLocal gradGlobal i hbdd
      hv_mem
    have hsum_D : ∑ m : Fin M, ‖Ddrift i m ω‖ ^ 2 ≤
        2 * (L ^ 2 * ∑ m : Fin M, ‖xClient i m ω - xVirtual i ω‖ ^ 2) +
          2 * ∑ m : Fin M, ‖w m‖ ^ 2 := by
      calc ∑ m : Fin M, ‖Ddrift i m ω‖ ^ 2
          ≤ ∑ m : Fin M, (2 * ‖(M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m‖ ^ 2 + 2 * ‖w m‖ ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ hpt_D m
        _ = 2 * ∑ m : Fin M, ‖(M : ℝ)⁻¹ • ∑ j : Fin M, u j - u m‖ ^ 2 +
              2 * ∑ m : Fin M, ‖w m‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (L ^ 2 * ∑ m : Fin M, ‖xClient i m ω - xVirtual i ω‖ ^ 2) +
              2 * ∑ m : Fin M, ‖w m‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_D (inv_nonneg.mpr hM_pos.le)
    rw [mul_add] at hmul
    have h1 : (M : ℝ)⁻¹ * (2 * (L ^ 2 * ∑ m : Fin M, ‖xClient i m ω - xVirtual i ω‖ ^ 2)) =
        2 * L ^ 2 * consensusError xClient xVirtual i ω := by
      rw [consensusError_def]
      ring
    have h2 : (M : ℝ)⁻¹ * (2 * ∑ m : Fin M, ‖w m‖ ^ 2) ≤
        2 * spatialHeterogeneitySq gradLocal gradGlobal X i := by
      have heq : (M : ℝ)⁻¹ * (2 * ∑ m : Fin M, ‖w m‖ ^ 2) =
          2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖w m‖ ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hhet zero_le_two
    linarith
  have ht_bound : ∀ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      ∑ i ∈ (Finset.range T).filter (fun i ↦ inSyncWindow τ i t),
        (2 * (η i) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
          4 * ((τ : ℝ) - 1) * (η i) ^ 2 *
            (L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
              spatialHeterogeneitySq gradLocal gradGlobal X i)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    let S := (Finset.range T).filter (fun i ↦ inSyncWindow τ i t)
    have hcard_S : (S.card : ℝ) ≤ (τ : ℝ) - 1 := by
      have hc := card_syncWindow_for_fixed_t τ T t hτ
      have hcast : ((S.card : ℕ) : ℝ) ≤ ((τ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc
      rwa [Nat.cast_sub hτ, Nat.cast_one] at hcast
    have hsub_eq : ∀ m ω, xClient t m ω - xVirtual t ω =
        ∑ i ∈ S, η i • N i m ω + ∑ i ∈ S, η i • Ddrift i m ω := by
      intro m ω
      rw [fedSeaClientIter_sub_virtualIter_eq_sum gradF η τ x₁ ξ ht m ω, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_add]
      congr 1
      have hsum_split : (M : ℝ)⁻¹ • ∑ j : Fin M,
          gradF (fedSeaClientIter gradF η τ x₁ ξ i j ω) (ξ i j ω) =
          (M : ℝ)⁻¹ • ∑ j : Fin M, eps i j ω +
            (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xClient i j ω) := by
        rw [← smul_add, ← Finset.sum_add_distrib]
        refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp [eps, xClient, gradLocal]
      have heps_m : gradF (fedSeaClientIter gradF η τ x₁ ξ i m ω) (ξ i m ω) =
          eps i m ω + gradLocal i m (xClient i m ω) := by
        simp [eps, xClient, gradLocal]
      simp only [N, Ddrift]
      rw [hsum_split, heps_m]
      module
    have hmem_Nsum : ∀ m, MemLp (fun ω ↦ ∑ i ∈ S, η i • N i m ω) 2 P :=
      fun m ↦ memLp_finsetSum S fun i _ ↦ (hN_memLp i m).const_smul (η i)
    have hmem_Dsum : ∀ m, MemLp (fun ω ↦ ∑ i ∈ S, η i • Ddrift i m ω) 2 P :=
      fun m ↦ memLp_finsetSum S fun i _ ↦ (hD_memLp i m).const_smul (η i)
    have hint_Nsum : ∀ m, Integrable (fun ω ↦ ‖∑ i ∈ S, η i • N i m ω‖ ^ 2) P :=
      fun m ↦ integrable_norm_sq_of_memLp (hmem_Nsum m)
    have hint_Dsum : ∀ m, Integrable (fun ω ↦ ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2) P :=
      fun m ↦ integrable_norm_sq_of_memLp (hmem_Dsum m)
    have hint_ce_t : Integrable (fun ω ↦ consensusError xClient xVirtual t ω) P :=
      integrable_consensusError_of_memLp xClient xVirtual t (hx_memLp t) (hv_memLp t)
    have hce_le_int : ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
        2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 ∂P) +
          2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 ∂P) := by
      have hpt : ∀ ω, consensusError xClient xVirtual t ω ≤
          2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2) +
            2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2) := by
        intro ω
        rw [consensusError_def]
        have hsum_m : ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 ≤
            2 * ∑ m : Fin M, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 +
              2 * ∑ m : Fin M, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 := by
          calc ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2
              ≤ ∑ m : Fin M, (2 * ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 +
                  2 * ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                rw [hsub_eq m ω]
                exact norm_add_sq_le_two_mul_local
            _ = 2 * ∑ m : Fin M, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 +
                  2 * ∑ m : Fin M, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hmul := mul_le_mul_of_nonneg_left hsum_m (inv_nonneg.mpr hM_pos.le)
        linarith
      have hrhs_int : Integrable (fun ω ↦
          2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2) +
            2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2)) P :=
        ((integrable_finsetSum Finset.univ fun m _ ↦ hint_Nsum m).const_mul (M : ℝ)⁻¹ |>.const_mul
          2).add ((integrable_finsetSum Finset.univ fun m _ ↦ hint_Dsum m).const_mul
          (M : ℝ)⁻¹ |>.const_mul 2)
      calc ∫ ω, consensusError xClient xVirtual t ω ∂P
          ≤ ∫ ω, (2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2) +
              2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2)) ∂P :=
            integral_mono hint_ce_t hrhs_int hpt
        _ = 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 ∂P) +
              2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 ∂P) := by
            rw [integral_add ((integrable_finsetSum Finset.univ fun m _ ↦
                hint_Nsum m).const_mul (M : ℝ)⁻¹ |>.const_mul 2)
              ((integrable_finsetSum Finset.univ fun m _ ↦ hint_Dsum m).const_mul
                (M : ℝ)⁻¹ |>.const_mul 2),
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
              integral_finsetSum Finset.univ fun m _ ↦ hint_Nsum m,
              integral_finsetSum Finset.univ fun m _ ↦ hint_Dsum m]
    have hN_part : 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • N i m ω‖ ^ 2 ∂P) ≤
        ∑ i ∈ S, 2 * (η i) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) := by
      simp_rw [hN_sq_sum S]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left (hN_var_avg i) (by positivity : 0 ≤ 2 * (η i) ^ 2)
      linarith
    have hD_part : 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 ∂P) ≤
        ∑ i ∈ S, 4 * ((τ : ℝ) - 1) * (η i) ^ 2 *
          (L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
            spatialHeterogeneitySq gradLocal gradGlobal X i) := by
      have hpt_CS : ∀ m ω, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 ≤
          ((τ : ℝ) - 1) * ∑ i ∈ S, (η i) ^ 2 * ‖Ddrift i m ω‖ ^ 2 := by
        intro m ω
        have hcs := norm_sum_sq_le_card_mul_sum_norm_sq_local S (fun i ↦ η i • Ddrift i m ω)
        have hsum_nonneg : 0 ≤ ∑ i ∈ S, ‖η i • Ddrift i m ω‖ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hmul_c := mul_le_mul_of_nonneg_right hcard_S hsum_nonneg
        have heq_sq : ∑ i ∈ S, ‖η i • Ddrift i m ω‖ ^ 2 =
            ∑ i ∈ S, (η i) ^ 2 * ‖Ddrift i m ω‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← heq_sq]
        exact hcs.trans hmul_c
      have hint_D_sq : ∀ i m, Integrable (fun ω ↦ ‖Ddrift i m ω‖ ^ 2) P :=
        fun i m ↦ integrable_norm_sq_of_memLp (hD_memLp i m)
      have hD_avg_int : ∀ i < T, (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖Ddrift i m ω‖ ^ 2 ∂P ≤
          2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
            2 * spatialHeterogeneitySq gradLocal gradGlobal X i := by
        intro i hi
        have hint_lhs : Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖Ddrift i m ω‖ ^ 2) P :=
          (integrable_finsetSum Finset.univ fun m _ ↦ hint_D_sq i m).const_mul (M : ℝ)⁻¹
        have hint_ce_i : Integrable (fun ω ↦ consensusError xClient xVirtual i ω) P :=
          integrable_consensusError_of_memLp xClient xVirtual i (hx_memLp i) (hv_memLp i)
        have hint_rhs : Integrable (fun ω ↦ 2 * L ^ 2 * consensusError xClient xVirtual i ω +
            2 * spatialHeterogeneitySq gradLocal gradGlobal X i) P :=
          (hint_ce_i.const_mul (2 * L ^ 2)).add (integrable_const _)
        have hm := integral_mono hint_lhs hint_rhs (hD_pt i hi)
        rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_D_sq i m,
          integral_add (hint_ce_i.const_mul (2 * L ^ 2)) (integrable_const _),
          integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_smul] at hm
        exact hm
      calc 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖∑ i ∈ S, η i • Ddrift i m ω‖ ^ 2 ∂P)
          ≤ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M,
              ∫ ω, ((τ : ℝ) - 1) * ∑ i ∈ S, (η i) ^ 2 * ‖Ddrift i m ω‖ ^ 2 ∂P) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m _ ↦ ?_) (inv_nonneg.mpr hM_pos.le)) zero_le_two
            exact integral_mono (hint_Dsum m)
              ((integrable_finsetSum S fun i _ ↦ (hint_D_sq i m).const_mul _).const_mul _)
              (hpt_CS m)
        _ = ∑ i ∈ S, 2 * ((τ : ℝ) - 1) * (η i) ^ 2 *
              ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖Ddrift i m ω‖ ^ 2 ∂P) := by
            have hswap : ∀ m : Fin M,
                ∫ ω, ((τ : ℝ) - 1) * ∑ i ∈ S, (η i) ^ 2 * ‖Ddrift i m ω‖ ^ 2 ∂P =
                  ∑ i ∈ S, ((τ : ℝ) - 1) * (η i) ^ 2 * ∫ ω, ‖Ddrift i m ω‖ ^ 2 ∂P := by
              intro m
              rw [integral_const_mul,
                integral_finsetSum S fun i _ ↦ (hint_D_sq i m).const_mul _, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [integral_const_mul]
              ring
            simp_rw [hswap]
            rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum]
            ring
        _ ≤ ∑ i ∈ S, 2 * ((τ : ℝ) - 1) * (η i) ^ 2 *
              (2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
                2 * spatialHeterogeneitySq gradLocal gradGlobal X i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiT : i < T := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hτ1_nn : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
            exact mul_le_mul_of_nonneg_left (hD_avg_int i hiT)
              (mul_nonneg (mul_nonneg zero_le_two hτ1_nn) (sq_nonneg (η i)))
        _ = ∑ i ∈ S, 4 * ((τ : ℝ) - 1) * (η i) ^ 2 *
              (L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
                spatialHeterogeneitySq gradLocal gradGlobal X i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_add := add_le_add hN_part hD_part
    rw [← Finset.sum_add_distrib] at hsum_add
    exact hce_le_int.trans hsum_add
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  let gTerm : ℕ → ℝ := fun i ↦
    2 * (η i) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
      4 * ((τ : ℝ) - 1) * (η i) ^ 2 *
        (L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
          spatialHeterogeneitySq gradLocal gradGlobal X i)
  have hgTerm_nn : ∀ i, 0 ≤ gTerm i := by
    intro i
    have hce_nn : 0 ≤ ∫ ω, consensusError xClient xVirtual i ω ∂P :=
      integral_nonneg fun ω ↦ consensusError_nonneg xClient xVirtual i ω
    have hhet_nn : 0 ≤ spatialHeterogeneitySq gradLocal gradGlobal X i :=
      spatialHeterogeneitySq_nonneg gradLocal gradGlobal ⟨x₁, hx₁_mem⟩ i
    positivity
  have hsum_swap : ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      ∑ i ∈ Finset.range T, ((τ : ℝ) - 1) * gTerm i := by
    calc ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P
        ≤ ∑ t ∈ Finset.range T,
            ∑ i ∈ (Finset.range T).filter (fun i ↦ inSyncWindow τ i t), gTerm i :=
          Finset.sum_le_sum ht_bound
      _ = ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range T,
            (if inSyncWindow τ i t then gTerm i else 0) := by
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_filter _ _
      _ = ∑ i ∈ Finset.range T, ∑ t ∈ Finset.range T,
            (if inSyncWindow τ i t then gTerm i else 0) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range T,
            (((Finset.range T).filter (fun t ↦ inSyncWindow τ i t)).card : ℝ) * gTerm i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range T, ((τ : ℝ) - 1) * gTerm i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hc : (((Finset.range T).filter (fun t ↦ inSyncWindow τ i t)).card : ℝ) ≤
              (τ : ℝ) - 1 := by
            have hcast : (((Finset.range T).filter (fun t ↦ inSyncWindow τ i t)).card : ℝ) ≤
                ((τ - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (card_filter_inSyncWindow_le τ i T hτ)
            rwa [Nat.cast_sub hτ, Nat.cast_one] at hcast
          exact mul_le_mul_of_nonneg_right hc (hgTerm_nn i)
  have hhalf_le : ∑ i ∈ Finset.range T,
      (1 / 2 : ℝ) * ∫ ω, consensusError xClient xVirtual i ω ∂P ≤
      2 * ((τ : ℝ) - 1) * ∑ i ∈ Finset.range T,
        (η i) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
      4 * ((τ : ℝ) - 1) ^ 2 * ∑ i ∈ Finset.range T,
        (η i) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X i := by
    have hcoeff : ∀ i ∈ Finset.range T,
        4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * (η i) ^ 2 ≤ 1 / 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hnn : 0 ≤ 4 * L * ((τ : ℝ) - 1) * η i :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hτ1) (hη_nonneg i hi)
      have hstep_i := hη_step i hi
      have hsq1 : (4 * L * ((τ : ℝ) - 1) * η i) ^ 2 ≤ 1 ^ 2 := by nlinarith
      have heq : 4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * (η i) ^ 2 =
          (1 / 4 : ℝ) * (4 * L * ((τ : ℝ) - 1) * η i) ^ 2 := by ring
      rw [heq]
      linarith
    have hpt_half : ∀ i ∈ Finset.range T,
        (1 / 2 : ℝ) * ∫ ω, consensusError xClient xVirtual i ω ∂P ≤
          ∫ ω, consensusError xClient xVirtual i ω ∂P -
            4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * (η i) ^ 2 *
              ∫ ω, consensusError xClient xVirtual i ω ∂P := by
      intro i hi
      have hce_nn : 0 ≤ ∫ ω, consensusError xClient xVirtual i ω ∂P :=
        integral_nonneg fun ω ↦ consensusError_nonneg xClient xVirtual i ω
      have hc := hcoeff i hi
      nlinarith
    have hexp_sum : ∑ i ∈ Finset.range T, ((τ : ℝ) - 1) * gTerm i =
        2 * ((τ : ℝ) - 1) * ∑ i ∈ Finset.range T,
          (η i) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
        4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * ∑ i ∈ Finset.range T,
          (η i) ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
        4 * ((τ : ℝ) - 1) ^ 2 * ∑ i ∈ Finset.range T,
          (η i) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X i := by
      have hpt_g : ∀ i, ((τ : ℝ) - 1) * gTerm i =
          2 * ((τ : ℝ) - 1) * ((η i) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2)) +
            4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 *
              ((η i) ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P) +
            4 * ((τ : ℝ) - 1) ^ 2 *
              ((η i) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X i) := by
        intro i
        dsimp [gTerm]
        ring
      simp_rw [hpt_g, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_half : ∑ i ∈ Finset.range T,
        (1 / 2 : ℝ) * ∫ ω, consensusError xClient xVirtual i ω ∂P ≤
        ∑ i ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual i ω ∂P -
          4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * ∑ i ∈ Finset.range T,
            (η i) ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have := hpt_half i hi
      linarith
    linarith
  rw [← Finset.mul_sum] at hhalf_le
  linarith

/-- **Consensus error bound with constant step size:**
with constant step size `η ≥ 0` satisfying `4 * L * (τ - 1) * η ≤ 1` and iterates remaining inside
`X` over rounds `t < T`, the summed expected consensus error over `T` rounds is bounded by
`4 * η^2 * (τ - 1) * ∑_t (σ_t^2 + 3 * (τ - 1) * ζ_t^2)` plus
`12 * η^2 * (τ - 1)^2 * L * ∑_t E[f_t(x_t) - f_t(x_t^*)]`. -/
theorem consensus_error_const_step {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hη_nonneg : 0 ≤ η) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hη_step : 4 * L * ((τ : ℝ) - 1) * η ≤ 1)
    {X : Set E} (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t)) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      4 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T,
        ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
          3 * ((τ : ℝ) - 1) * spatialHeterogeneitySq gradLocal gradGlobal X t) +
      12 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 * L *
        ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P := by
  intro ξ P xClient xVirtual fGlobal gradLocal gradGlobal
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ t m x y,
      ‖gradLocal t m x - gradLocal t m y‖ ≤ L * ‖x - y‖ :=
    fun t m x y ↦ (hsmooth t m).lipschitz x y
  have hdrift := sum_consensusError_step_seq_le gradF D σ (fun _ ↦ η) τ x₁ hτ hgradF
    hgradF_memLp hvar hL hlip hX_bdd hX_conv T hx_mem (fun _ _ ↦ hη_nonneg) (fun _ _ ↦ hη_step)
  obtain ⟨ξ₀⟩ : Nonempty Ξ := Measure.nonempty_of_neZero (D 0 ⟨0, NeZero.pos M⟩ : Measure Ξ)
  let ω₀ : ℕ × Fin M → Ξ := fun _ ↦ ξ₀
  have hhet_nn : ∀ t, 0 ≤ spatialHeterogeneitySq gradLocal gradGlobal X t :=
    fun t ↦ spatialHeterogeneitySq_nonneg gradLocal gradGlobal
      ⟨x₁, hx_mem 0 hT_pos ⟨0, NeZero.pos M⟩ ω₀⟩ t
  have hinst_nn : 0 ≤ ∑ t ∈ Finset.range T,
      ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P := by
    refine Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ ?_
    exact sub_nonneg.mpr (hxTimeStar t (Set.mem_univ (xVirtual t ω)))
  have hexp_rhs : 4 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T,
        ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
          3 * ((τ : ℝ) - 1) * spatialHeterogeneitySq gradLocal gradGlobal X t) =
      4 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T,
        η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
      12 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hhet_le : 8 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t ≤
      12 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t := by
    have hs : 0 ≤ ∑ t ∈ Finset.range T, η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (sq_nonneg η) (hhet_nn t)
    nlinarith [sq_nonneg ((τ : ℝ) - 1)]
  have hlast_nn : 0 ≤ 12 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 * L *
      ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg η))
      (sq_nonneg ((τ : ℝ) - 1))) hL) hinst_nn
  linarith

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- **Moving-target decomposition:**
splits the summed instantaneous online learning error `∑_t E[f_t(x_t) - f_t(x_t^*)]` into
the virtual centralized regret `∑_t E[f_t(x_t) - f_t(x^*)]` plus the cumulative temporal
heterogeneity `∑_t K_t^2`. -/
theorem sum_instantaneous_error_eq {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (xStar : E) (xTimeStar : ℕ → E) (T : ℕ) :
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ (fun t m ω ↦ ω (t, m))
    ∑ t ∈ Finset.range T, ∫ ω,
        (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter xClient t ω) -
        expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) (xTimeStar t)) ∂P =
      ∑ t ∈ Finset.range T, ∫ ω,
          (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
            (fedSeaVirtualIter xClient t ω) -
          expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) xStar) ∂P +
        ∑ t ∈ Finset.range T, temporalHeterogeneitySq
          (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
          xStar xTimeStar t := by
  intro P xClient
  let xVirtual := fedSeaVirtualIter xClient
  let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
  obtain ⟨hL, hlip, hglobal_smooth⟩ := smooth_global_setup f gradF D hsmooth
  have hv_memLp : ∀ t, MemLp (xVirtual t) 2 P :=
    fun t ↦ memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hint_v : ∀ t, Integrable (fun ω ↦ fGlobal t (xVirtual t ω)) P :=
    fun t ↦ integrable_smooth_comp_of_memLp (hglobal_smooth t) (hv_memLp t)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_sub (hint_v t) (integrable_const _),
    integral_sub (hint_v t) (integrable_const _),
    integral_const, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    temporalHeterogeneitySq_def]
  ring

/-- **Expected one-step virtual distance identity:**
relates `E‖x_{t+1} - x^*‖^2` to `E‖x_t - x^*‖^2`, the second moment of the averaged stochastic
gradient, and the expected inner product with the true local gradients. -/
theorem one_step_virtual_dist_sq_eq {M : ℕ} [NeZero M] (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    {L : ℝ} (hL : 0 ≤ L) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    (xStar : E) (t : ℕ) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let gradLocal := fun s m ↦ expectedLocalGrad gradF (D s m)
    ∫ ω, ‖xVirtual (t + 1) ω - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P +
        (η t) ^ 2 * ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ξ t m ω)‖ ^ 2 ∂P -
        (2 * η t / M) * ∑ m : Fin M,
          ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P := by
  intro ξ P xClient xVirtual gradLocal
  let ℱ := seaFiltration (Ξ := Ξ) M
  have hx_meas : ∀ m, StronglyMeasurable[ℱ t] (xClient t m) :=
    fun m ↦ stronglyMeasurable_fedSeaClientIter gradF η τ x₁ hgradF t m
  have hv_meas : StronglyMeasurable[ℱ t] (xVirtual t) :=
    stronglyMeasurable_fedSeaVirtualIter gradF η τ x₁ hgradF t
  have hx_memLp : ∀ m, MemLp (xClient t m) 2 P :=
    fun m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : MemLp (xVirtual t) 2 P :=
    memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hv1_memLp : MemLp (xVirtual (t + 1)) 2 P :=
    memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip (t + 1)
  have hdiff_meas : StronglyMeasurable[ℱ t] (fun ω ↦ xVirtual t ω - xStar) :=
    hv_meas.sub stronglyMeasurable_const
  have hdiff_memLp : MemLp (fun ω ↦ xVirtual t ω - xStar) 2 P := hv_memLp.sub (memLp_const _)
  have hdiff1_memLp : MemLp (fun ω ↦ xVirtual (t + 1) ω - xStar) 2 P :=
    hv1_memLp.sub (memLp_const _)
  let gAvg : (ℕ × Fin M → Ξ) → E :=
    fun ω ↦ (M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ξ t m ω)
  have hgAvg_memLp : MemLp gAvg 2 P :=
    (memLp_finsetSum Finset.univ fun m _ ↦
      memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m
        (hx_meas m) (hx_memLp m)).const_smul (M : ℝ)⁻¹
  have hg_memLp : ∀ m, MemLp (fun ω ↦ gradLocal t m (xClient t m ω)) 2 P :=
    fun m ↦ memLp_lipschitz_comp_of_memLp hL (hlip t m) (hx_memLp m)
  have hint_v1 : Integrable (fun ω ↦ ‖xVirtual (t + 1) ω - xStar‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hdiff1_memLp
  have hint_v0 : Integrable (fun ω ↦ ‖xVirtual t ω - xStar‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hdiff_memLp
  have hint_g2 : Integrable (fun ω ↦ ‖gAvg ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hgAvg_memLp
  have hint_in : Integrable (fun ω ↦ ⟪gAvg ω, xVirtual t ω - xStar⟫) P :=
    integrable_inner_of_memLp hgAvg_memLp hdiff_memLp
  have hpt_eq : ∀ ω, ‖xVirtual (t + 1) ω - xStar‖ ^ 2 =
      ‖xVirtual t ω - xStar‖ ^ 2 - 2 * η t * ⟪gAvg ω, xVirtual t ω - xStar⟫ +
        (η t) ^ 2 * ‖gAvg ω‖ ^ 2 := by
    intro ω
    have hrec : xVirtual (t + 1) ω - xStar = (xVirtual t ω - xStar) - η t • gAvg ω := by
      have hs := fedSeaVirtualIter_succ gradF η τ x₁ ξ t ω
      simp only [xVirtual, xClient, gAvg] at hs ⊢
      rw [hs, div_eq_mul_inv, mul_comm (η t) (M : ℝ)⁻¹, mul_smul]
      module
    rw [hrec, norm_sub_sq_real, inner_smul_right, real_inner_comm (xVirtual t ω - xStar) (gAvg ω),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt_eq]
  have hi1 : Integrable (fun ω ↦ ‖xVirtual t ω - xStar‖ ^ 2 -
      2 * η t * ⟪gAvg ω, xVirtual t ω - xStar⟫) P :=
    hint_v0.sub (hint_in.const_mul (2 * η t))
  have hi2 : Integrable (fun ω ↦ (η t) ^ 2 * ‖gAvg ω‖ ^ 2) P :=
    hint_g2.const_mul ((η t) ^ 2)
  rw [integral_add hi1 hi2, integral_sub hint_v0 (hint_in.const_mul (2 * η t)),
    integral_const_mul, integral_const_mul]
  have havg_eq := integral_inner_avgGrad_eq gradF D σ hL hgradF hgradF_memLp hvar hlip t
    (xClient t) (fun ω ↦ xVirtual t ω - xStar) hx_meas hx_memLp hdiff_meas hdiff_memLp
  have hint_loc : ∀ m : Fin M,
      Integrable (fun ω ↦ ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) P :=
    fun m ↦ integrable_inner_of_memLp (hg_memLp m) hdiff_memLp
  have hsum_in : ∫ ω, ⟪gAvg ω, xVirtual t ω - xStar⟫ ∂P =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P := by
    rw [havg_eq]
    simp_rw [real_inner_smul_left, sum_inner]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_loc m]
  rw [hsum_in]
  ring

end PaperIntermediateLemmas

end Papers.arxiv_2604_19336
