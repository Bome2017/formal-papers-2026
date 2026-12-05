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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_19336.Algorithm
public import Papers.arxiv_2604_19336.ConvexDriftBounds
public import Papers.arxiv_2604_19336.ConvexStepTuning
public import Papers.arxiv_2604_19336.ConvexVirtualRegret
public import Papers.arxiv_2604_19336.IntermediateLemmas

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2604_19336.StochasticPreliminaries

/-!
# Tuned Regret Bounds and Parallelization Regimes for Smooth Convex FedSEA

Formalizes the tuned cumulative regret bound in Theorem 1 (`\label{theorem 1}`, Equation `(10)`)
and the stationary, linear-speedup, and communication-period tradeoff corollaries in Remarks 1–3
of `FedSEA` under $L$-smooth convex expected local losses on $\mathcal{X}$.

## Main declarations

* `Papers.arxiv_2604_19336.regret_bound_convex_tuned`: tuned cumulative regret bound
  (`\label{theorem 1}`, Equation `(10)` including the spatial-drift cubic-root term).
* `Papers.arxiv_2604_19336.regret_bound_convex_tuned_no_spatial_drift`: specialization when
  spatial heterogeneity vanishes or `τ = 1`.
* `Papers.arxiv_2604_19336.regret_bound_convex_tuned_of_sq_le`: corollary under the literal
  squared-distance hypothesis `‖x₁ - x^*‖ ^ 2 ≤ D`.
* `Papers.arxiv_2604_19336.static_dist_temporalHeterogeneity_eq_zero` and
  `Papers.arxiv_2604_19336.regret_bound_convex_static_dist`: stationary-distribution reduction
  (Remark 1).
* `Papers.arxiv_2604_19336.linear_speedup_convex`: $\mathcal{O}(D\sqrt{T\bar{\sigma}^2/M} +
  LD^2 M\tau^2 + (D^4 T L (\tau - 1)^2 \bar{\zeta}^2)^{1/3})$ linear-speedup regime under mild
  temporal heterogeneity (`\label{rem:linear_speedup}`, Remark 2).
* `Papers.arxiv_2604_19336.communication_period_tradeoff` and
  `Papers.arxiv_2604_19336.tau_le_rpow_iff_mul_sq_le`: $\mathcal{O}(\sqrt{T/M})$ regret under
  communication period $\tau \le T^{1/4} / M^{3/4}$ unconditionally for all $\bar{\zeta}^2 \ge 0$
  (Remark 3).

## Source correspondence

Corresponds to Theorem 1 (`\label{theorem 1}`, Equation `(10)`) and Remarks 1–3 in Section 3.2
of `main.tex`
(`arXiv:2604.19336v1`).

## Formalization Notes

See `README.md#formalization-notes` for the spatial-drift cubic-root term in Equation `(10)`
and the competitor distance convention in `\label{theorem 1}`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section TunedBounds

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

private lemma tight_regret_bound_convex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hη_pos : 0 < η) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hη_step1 : 16 * L * η ≤ 1)
    (hη_step2 : 8 * L * ((τ : ℝ) - 1) * η ≤ 1)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    {D_X : ℝ} (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ≤ D_X) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t)) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    expectedRegret P fGlobal xClient xStar T ≤
      (4 / 7 : ℝ) * (D_X ^ 2 / η) +
      T * η * ((4 / 7 : ℝ) * (avgGradVarianceSq σ T / M) +
        (16 / 7 : ℝ) * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      (512 / 105 : ℝ) * T * η ^ 2 * L * ((τ : ℝ) - 1) * avgGradVarianceSq σ T +
      (256 / 105 : ℝ) * T * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gradLocal gradGlobal X T := by
  intro ξ P xClient fGlobal gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ s m x y, ‖gradLocal s m x - gradLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  have hce := tight_sum_consensusError_le gradF D σ η τ x₁ hτ hη_pos.le hgradF hgradF_memLp hvar
    hL hlip hX_bdd hX_conv T hx_mem hη_step2
  have hvreg := virtual_regret_of_grad_sq_bound f gradF D σ η τ x₁ hτ hη_pos hgradF
    hgradF_memLp hvar hsmooth hconv T hx_mem xStar hxStar xTimeStar hxTimeStar
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 64 / 15)
    (by norm_num : (0 : ℝ) ≤ 32 / 15) (by norm_num : (0 : ℝ) < 7 / 8) (by linarith)
    (fun t ↦ tight_progress_per_iteration f gradF D σ (fun _ ↦ η) τ x₁ hgradF hgradF_memLp
      hvar hsmooth xTimeStar hxTimeStar t) hce
  have h12 : 1 + 2 * η * L ≤ 9 / 8 := by linarith
  rw [show (2 * (7 / 8 : ℝ))⁻¹ = 4 / 7 by norm_num] at hvreg
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hsig_nn : 0 ≤ ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhet_nn : 0 ≤ ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t :=
    Finset.sum_nonneg fun t _ ↦ spatialHeterogeneitySq_nonneg gradLocal gradGlobal ⟨xStar, hxStar⟩ t
  have hsig_v : (4 / 7 : ℝ) * (1 * η / M + (64 / 15 : ℝ) * η ^ 2 * L * (1 + 2 * η * L) *
      ((τ : ℝ) - 1)) ≤ (4 / 7 : ℝ) * η / M + (96 / 35 : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) := by
    have hnn : 0 ≤ η ^ 2 * L * ((τ : ℝ) - 1) := by positivity
    have hm := mul_le_mul_of_nonneg_right
      (by linarith : (4 / 7 : ℝ) * (64 / 15 : ℝ) * (1 + 2 * η * L) ≤ 96 / 35) hnn
    calc (4 / 7 : ℝ) * (1 * η / M + (64 / 15 : ℝ) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1))
        = (4 / 7 : ℝ) * η / M +
            (4 / 7 : ℝ) * (64 / 15 : ℝ) * (1 + 2 * η * L) * (η ^ 2 * L * ((τ : ℝ) - 1)) := by
          ring
      _ ≤ (4 / 7 : ℝ) * η / M + (96 / 35 : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) := by linarith
  have hhet_v : (4 / 7 : ℝ) * ((32 / 15 : ℝ) * η ^ 2 * L * (1 + 2 * η * L) *
      ((τ : ℝ) - 1) ^ 2) ≤ (48 / 35 : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 := by
    have hnn : 0 ≤ η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right
      (by linarith : (4 / 7 : ℝ) * (32 / 15 : ℝ) * (1 + 2 * η * L) ≤ 48 / 35) hnn
    linarith
  have hvreg' : ∑ t ∈ Finset.range T, ∫ ω,
      (fGlobal t (fedSeaVirtualIter xClient t ω) - fGlobal t xStar) ∂P ≤
      (4 / 7 : ℝ) * (‖x₁ - xStar‖ ^ 2 / η) +
      ((4 / 7 : ℝ) * η / M + (96 / 35 : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      (48 / 35 : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      ((16 / 7 : ℝ) * η) * L *
        ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := by
    refine hvreg.trans ?_
    rw [show (4 / 7 : ℝ) * (4 * η * L) = ((16 / 7 : ℝ) * η) * L by ring]
    exact add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hsig_v hsig_nn))
      (mul_le_mul_of_nonneg_right hhet_v hhet_nn)) le_rfl
  exact (regret_bound_from_virtual_aux f gradF D σ η τ x₁ hη_pos hgradF hgradF_memLp
    hvar hsmooth xStar hx₁ xTimeStar T (by norm_num : (0 : ℝ) ≤ 4 / 7) hvreg' hce).trans_eq
    (by ring)

/-- **Tuned cumulative regret bound (smooth convex case):**
under `L`-smooth convex expected local losses on `X` with iterates remaining in `X` over rounds
`t < T`, `‖x₁ - x^*‖ ≤ D_X`, and tuned constant step size `tunedConvexStepSize`, expected
cumulative network regret is bounded by `4 * D_X * √(T * (σ̄^2 / M + L * K̄^2)) +`
`22 * L * D_X^2 * M * τ^2 + 2 * (D_X^4 * T * L * (τ - 1)^2 * ζ̄^2)^(1/3)`. -/
theorem regret_bound_convex_tuned {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hD : 0 < D_X) (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ≤ D_X)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (T : ℕ) (hT : 1 ≤ T)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
        (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
          (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T)
        (avgTemporalHeterogeneitySq
          (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (D s j))) xStar xTimeStar T))
        τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X) :
    let fG := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gL := fun t m ↦ expectedLocalGrad gradF (D t m)
    let η := tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
      (avgSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X T)
      (avgTemporalHeterogeneitySq fG xStar xTimeStar T)
    expectedRegret (seaProductMeasure M D) fG
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      4 * D_X * Real.sqrt (T * (avgGradVarianceSq σ T / M +
        L * avgTemporalHeterogeneitySq fG xStar xTimeStar T)) +
      22 * L * D_X ^ 2 * M * (τ : ℝ) ^ 2 +
      2 * (D_X ^ 4 * (T * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X T)) ^ (1 / 3 : ℝ) := by
  intro fGlobal gradLocal η
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hσ_nn := avgGradVarianceSq_nonneg σ T
  have hζ_nn := avgSpatialHeterogeneitySq_nonneg gradLocal
    (fun t ↦ expectedGlobalGrad (gradLocal t)) ⟨xStar, hxStar⟩ T
  have hK_nn := avgTemporalHeterogeneitySq_nonneg fGlobal xStar xTimeStar hxTimeStar T
  rcases hL.eq_or_lt with hL0 | hL_pos
  · have hglobal_smooth := fun t ↦ hasLipschitzGrad_expectedGlobalLoss fun m ↦ hsmooth t m
    have hfx : ∀ t x, fGlobal t x = fGlobal t (xTimeStar t) := fun t x ↦ by
      have hle := (hglobal_smooth t).sub_le_half_mul_norm_sub_sq_of_isMin (hxTimeStar t) x
      rw [← hL0, zero_div, zero_mul] at hle
      have hge : fGlobal t (xTimeStar t) ≤ fGlobal t x := hxTimeStar t (Set.mem_univ x)
      linarith
    have hreg0 : expectedRegret (seaProductMeasure M D) fGlobal
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ fun t m ω ↦ ω (t, m)) xStar T = 0 := by
      rw [expectedRegret_def]
      have hsum0 : ∑ t ∈ Finset.range T, ∑ m : Fin M,
          (∫ ω, fGlobal t (fedSeaClientIter gradF (fun _ ↦ η) τ x₁
            (fun s j ω' ↦ ω' (s, j)) t m ω) ∂(seaProductMeasure M D) - fGlobal t xStar) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun m _ ↦ by
          have hconst : (fun ω : ℕ × Fin M → Ξ ↦
              fGlobal t (fedSeaClientIter gradF (fun _ ↦ η) τ x₁
                (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω)) =
              fun _ ↦ fGlobal t (xTimeStar t) := funext fun ω ↦ hfx t _
          rw [hconst, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_smul, hfx t xStar, sub_self]
      rw [hsum0, mul_zero]
    rw [hreg0]
    have h1 : 0 ≤ 4 * D_X * Real.sqrt (T * (avgGradVarianceSq σ T / M +
        L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T)) := by positivity
    have h2 : 0 ≤ 22 * L * D_X ^ 2 * M * (τ : ℝ) ^ 2 := by positivity
    have h3 : 0 ≤ 2 * (D_X ^ 4 * (T * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gradLocal
          (fun t ↦ expectedGlobalGrad (gradLocal t)) X T)) ^ (1 / 3 : ℝ) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)
    linarith
  · exact (tight_regret_bound_convex f gradF D σ η τ x₁ hτ
      (tunedConvexStepSize_pos L M τ D_X T _ _ _) hgradF hgradF_memLp hvar hsmooth hconv
      (sixteen_mul_lipschitz_mul_tunedConvexStepSize_le_one hL M hτ D_X T _ _ _)
      (eight_mul_drift_mul_tunedConvexStepSize_le_one hL M hτ D_X T _ _ _)
      hX_bdd hX_conv T hx_mem xStar hxStar hx₁ xTimeStar hxTimeStar).trans
      (tunedConvexStepSize_algebra_bound hL_pos hτ hD hT hσ_nn hζ_nn hK_nn)

/-- Tuned cumulative regret bound for `FedSEA` when spatial drift vanishes (`ζ̄^2 = 0` or
`τ = 1`), recovering the two-term bound without the `T^(1/3)` spatial-drift contribution. -/
theorem regret_bound_convex_tuned_no_spatial_drift {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (τ : ℕ) (x₁ : E) (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hD : 0 < D_X) (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ≤ D_X)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (T : ℕ) (hT : 1 ≤ T)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF
        (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
            (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T)
          (avgTemporalHeterogeneitySq
            (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (D s j)))
            xStar xTimeStar T))
        τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (hno_drift : avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
      (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T = 0 ∨ τ = 1) :
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let η := tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
      (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
        (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T)
      (avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T)
    expectedRegret (seaProductMeasure M D) fGlobal
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      4 * D_X * Real.sqrt (T * (avgGradVarianceSq σ T / M +
        L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T)) +
      22 * L * D_X ^ 2 * M * (τ : ℝ) ^ 2 := by
  have hmain := regret_bound_convex_tuned f gradF D σ τ x₁ hτ hgradF hgradF_memLp hvar
    hsmooth hconv hX_bdd hX_conv hD xStar hxStar hx₁ xTimeStar hxTimeStar T hT hx_mem
  have hzero : D_X ^ 4 * (T * L * ((τ : ℝ) - 1) ^ 2 *
      avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
        (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T) = 0 := by
    rcases hno_drift with hζ | rfl
    · rw [hζ, mul_zero, mul_zero]
    · simp
  dsimp only at hmain ⊢
  rw [hzero, Real.zero_rpow (by norm_num), mul_zero, add_zero] at hmain
  exact hmain

/-- Tuned cumulative regret bound under the literal squared-distance hypothesis
`‖x₁ - x^*‖ ^ 2 ≤ D`. -/
theorem regret_bound_convex_tuned_of_sq_le {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (Dist : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (τ : ℕ) (x₁ : E) (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (Dist t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (Dist t m) x‖ ^ 2 ∂(Dist t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (Dist t m))
        (expectedLocalGrad gradF (Dist t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (Dist t m)))
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D : ℝ} (hD : 0 < D) (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ D)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m)))
      Set.univ (xTimeStar t))
    (T : ℕ) (hT : 1 ≤ T)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF
        (fun _ ↦ tunedConvexStepSize L M τ (Real.sqrt D) T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (Dist s j))
            (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (Dist s j))) X T)
          (avgTemporalHeterogeneitySq
            (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (Dist s j)))
            xStar xTimeStar T))
        τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X) :
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (Dist t m)
    let η := tunedConvexStepSize L M τ (Real.sqrt D) T (avgGradVarianceSq σ T)
      (avgSpatialHeterogeneitySq gradLocal (fun t ↦ expectedGlobalGrad (gradLocal t)) X T)
      (avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T)
    expectedRegret (seaProductMeasure M Dist) fGlobal
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      4 * Real.sqrt D * Real.sqrt (T * (avgGradVarianceSq σ T / M +
        L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T)) +
      22 * L * D * M * (τ : ℝ) ^ 2 +
      2 * (D ^ 2 * (T * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gradLocal
          (fun t ↦ expectedGlobalGrad (gradLocal t)) X T)) ^ (1 / 3 : ℝ) := by
  have hmain := regret_bound_convex_tuned f gradF Dist σ τ x₁ hτ hgradF hgradF_memLp hvar
    hsmooth hconv hX_bdd hX_conv (Real.sqrt_pos.mpr hD) xStar hxStar
    (Real.le_sqrt_of_sq_le hx₁) xTimeStar hxTimeStar T hT hx_mem
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hpow4 : Real.sqrt D ^ 4 = D ^ 2 := by
    calc Real.sqrt D ^ 4 = (Real.sqrt D ^ 2) ^ 2 := by ring
      _ = D ^ 2 := by rw [hsq]
  dsimp only at hmain ⊢
  rw [hsq, hpow4] at hmain
  exact hmain

end TunedBounds

section StationaryAndParallelizationRegimes

/-- Under stationary client data distributions `D t m = D 0 m` and stationary minimizer
`xTimeStar t = xStar`, the time-averaged temporal heterogeneity vanishes identically. -/
theorem static_dist_temporalHeterogeneity_eq_zero {E Ξ : Type*} [MeasurableSpace Ξ]
    {M : ℕ} (f : E → Ξ → ℝ) (D : ℕ → Fin M → ProbabilityMeasure Ξ)
    (hD : ∀ t m, D t m = D 0 m) (xStar : E) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, xTimeStar t = xStar) (T : ℕ) :
    avgTemporalHeterogeneitySq
      (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      xStar xTimeStar T = 0 := by
  rw [avgTemporalHeterogeneitySq_def]
  have hzero : ∑ t ∈ Finset.range T, temporalHeterogeneitySq
      (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      xStar xTimeStar t = 0 := Finset.sum_eq_zero fun t _ ↦ by
    rw [temporalHeterogeneitySq_def, expectedGlobalLoss_def, expectedGlobalLoss_def]
    simp only [hD t, hxTimeStar t, sub_self]
  rw [hzero, mul_zero]

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

/-- **Stationary-distribution regret specialization (smooth convex case):**
when client data distributions are time-invariant (`D t m = D 0 m`) and `xStar` is a global
minimizer of the stationary loss, the temporal-heterogeneity terms vanish from the tuned smooth
convex regret bound. -/
theorem regret_bound_convex_static_dist {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (hD_stat : ∀ t m, D t m = D 0 m)
    (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hD : 0 < D_X) (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ≤ D_X)
    (hxStar_min : IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D 0 m)))
      Set.univ xStar)
    (T : ℕ) (hT : 1 ≤ T)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF
        (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
            (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T) 0)
        τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X) :
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let η := tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
      (avgSpatialHeterogeneitySq gradLocal (fun t ↦ expectedGlobalGrad (gradLocal t)) X T) 0
    expectedRegret (seaProductMeasure M D) fGlobal
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      4 * D_X * Real.sqrt (T * avgGradVarianceSq σ T / M) +
      22 * L * D_X ^ 2 * M * (τ : ℝ) ^ 2 +
      2 * (D_X ^ 4 * (T * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gradLocal
          (fun t ↦ expectedGlobalGrad (gradLocal t)) X T)) ^ (1 / 3 : ℝ) := by
  have hK0 : avgTemporalHeterogeneitySq
      (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      xStar (fun _ ↦ xStar) T = 0 :=
    static_dist_temporalHeterogeneity_eq_zero f D hD_stat xStar (fun _ ↦ xStar) (fun _ ↦ rfl) T
  have hxTimeStar : ∀ t,
      IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))) Set.univ xStar := by
    intro t
    simpa [expectedGlobalLoss_def, hD_stat t] using hxStar_min
  have hmain := regret_bound_convex_tuned f gradF D σ τ x₁ hτ hgradF hgradF_memLp hvar
    hsmooth hconv hX_bdd hX_conv hD xStar hxStar hx₁ (fun _ ↦ xStar) hxTimeStar T hT
    (by simpa [hK0] using hx_mem)
  dsimp only at hmain ⊢
  rw [hK0] at hmain
  rw [mul_zero, add_zero, ← mul_div_assoc] at hmain
  exact hmain

/-- **Linear-speedup regime (smooth convex case):**
under mild temporal heterogeneity `L * K̄^2 ≤ σ̄^2 / M`, expected cumulative regret scales as
`4 √2 D_X √(T σ̄^2 / M) + 22 L D_X^2 M τ^2 + 2 (D_X^4 T L (τ - 1)^2 ζ̄^2)^(1/3)`, exhibiting a
`1 / √M` parallelization speedup in the leading `√T` term for arbitrary spatial heterogeneity. -/
theorem linear_speedup_convex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hD : 0 < D_X) (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ≤ D_X)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (T : ℕ) (hT : 1 ≤ T)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF
        (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
            (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T)
          (avgTemporalHeterogeneitySq
            (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (D s j)))
            xStar xTimeStar T))
        τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (hmild : L * avgTemporalHeterogeneitySq
        (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (D s j))) xStar xTimeStar T ≤
      avgGradVarianceSq σ T / M) :
    let fG := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gL := fun t m ↦ expectedLocalGrad gradF (D t m)
    expectedRegret (seaProductMeasure M D) fG
        (fedSeaClientIter gradF (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X T)
          (avgTemporalHeterogeneitySq fG xStar xTimeStar T)) τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      4 * Real.sqrt 2 * D_X * Real.sqrt (T * avgGradVarianceSq σ T / M) +
      22 * L * D_X ^ 2 * M * (τ : ℝ) ^ 2 +
      2 * (D_X ^ 4 * (T * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X T)) ^ (1 / 3 : ℝ) := by
  have hmain := regret_bound_convex_tuned f gradF D σ τ x₁ hτ hgradF
    hgradF_memLp hvar hsmooth hconv hX_bdd hX_conv hD xStar hxStar hx₁ xTimeStar hxTimeStar
    T hT hx_mem
  have hinner : (T : ℝ) * (avgGradVarianceSq σ T / M +
      L * avgTemporalHeterogeneitySq
        (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
        xStar xTimeStar T) ≤
      2 * ((T : ℝ) * avgGradVarianceSq σ T / M) := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : avgGradVarianceSq σ T / M +
        L * avgTemporalHeterogeneitySq
          (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
          xStar xTimeStar T ≤ 2 * (avgGradVarianceSq σ T / M))
      (Nat.cast_nonneg T)
    rw [mul_div_assoc]
    linarith
  have hsqrt : Real.sqrt ((T : ℝ) * (avgGradVarianceSq σ T / M +
      L * avgTemporalHeterogeneitySq
        (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
        xStar xTimeStar T)) ≤
      Real.sqrt 2 * Real.sqrt ((T : ℝ) * avgGradVarianceSq σ T / M) :=
    (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_mul zero_le_two _)
  have hlead := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 4 * D_X)
  dsimp only at hmain ⊢
  linarith

/-- Equivalence between the communication-period condition `τ ≤ T^(1/4) / M^(3/4)` and
`M * τ^2 ≤ √(T / M)` for positive `M, τ, T`. -/
theorem tau_le_rpow_iff_mul_sq_le {M τ T : ℕ} (hM : 0 < M) (hτ : 0 < τ) (hT : 0 < T) :
    (τ : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ) ^ (3 / 4 : ℝ) ↔
      (M : ℝ) * (τ : ℝ) ^ 2 ≤ Real.sqrt ((T : ℝ) / M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hM_pos _)]
  have hL_iff : (τ : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) ↔
      (τ : ℝ) ^ 4 * (M : ℝ) ^ 3 ≤ (T : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)]
    have hlhs : ((τ : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (τ : ℝ) ^ 4 * (M : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hM_pos.le]
      norm_num
    have hrhs : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (T : ℝ) := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hT_pos.le]
      norm_num
    rw [hlhs, hrhs]
  have hR_iff : (M : ℝ) * (τ : ℝ) ^ 2 ≤ Real.sqrt ((T : ℝ) / M) ↔
      (τ : ℝ) ^ 4 * (M : ℝ) ^ 3 ≤ (T : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0),
      Real.sq_sqrt (div_nonneg hT_pos.le hM_pos.le), le_div_iff₀ hM_pos]
    have hlhs : ((M : ℝ) * (τ : ℝ) ^ 2) ^ 2 * (M : ℝ) = (τ : ℝ) ^ 4 * (M : ℝ) ^ 3 := by ring
    rw [hlhs]
  exact hL_iff.trans hR_iff.symm

/-- **Communication-period tradeoff (smooth convex linear-speedup regime):**
when `L * K̄^2 ≤ σ̄^2 / M` and `M * τ^2 ≤ √(T / M)` (equivalently `τ ≤ T^(1/4) / M^(3/4)`),
both the `M * τ^2` term and the `T^(1/3)` spatial-drift term are absorbed into `√(T / M)`,
yielding `O((D_X √(σ̄^2) + L D_X^2 + (D_X^4 L ζ̄^2)^(1/3)) √(T / M))` unconditionally for all
`ζ̄^2 ≥ 0` and `τ ≥ 1`. -/
theorem communication_period_tradeoff {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hD : 0 < D_X) (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ≤ D_X)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (T : ℕ) (hT : 1 ≤ T)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF
        (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq (fun s j ↦ expectedLocalGrad gradF (D s j))
            (fun s ↦ expectedGlobalGrad (fun j ↦ expectedLocalGrad gradF (D s j))) X T)
          (avgTemporalHeterogeneitySq
            (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (D s j)))
            xStar xTimeStar T))
        τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (hmild : L * avgTemporalHeterogeneitySq
        (fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss f (D s j)))
        xStar xTimeStar T ≤
      avgGradVarianceSq σ T / M)
    (hcomm : (M : ℝ) * (τ : ℝ) ^ 2 ≤ Real.sqrt ((T : ℝ) / M)) :
    let fGl := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gLoc := fun t m ↦ expectedLocalGrad gradF (D t m)
    expectedRegret (seaProductMeasure M D) fGl
        (fedSeaClientIter gradF (fun _ ↦ tunedConvexStepSize L M τ D_X T (avgGradVarianceSq σ T)
          (avgSpatialHeterogeneitySq gLoc (fun t ↦ expectedGlobalGrad (gLoc t)) X T)
          (avgTemporalHeterogeneitySq fGl xStar xTimeStar T)) τ x₁ fun t m ω ↦ ω (t, m))
        xStar T ≤
      (4 * Real.sqrt 2 * D_X * Real.sqrt (avgGradVarianceSq σ T) +
        22 * L * D_X ^ 2 +
        2 * (D_X ^ 4 * L *
          avgSpatialHeterogeneitySq gLoc (fun t ↦ expectedGlobalGrad (gLoc t)) X T) ^ (1 / 3 : ℝ)) *
        Real.sqrt ((T : ℝ) / M) := by
  have hlin := linear_speedup_convex f gradF D σ τ x₁ hτ hgradF hgradF_memLp hvar
    hsmooth hconv hX_bdd hX_conv hD xStar hxStar hx₁ xTimeStar hxTimeStar T hT hx_mem hmild
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hτ1_nn : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hσ_nn := avgGradVarianceSq_nonneg σ T
  have hζ_nn := avgSpatialHeterogeneitySq_nonneg (fun t m ↦ expectedLocalGrad gradF (D t m))
    (fun t ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D t m))) ⟨xStar, hxStar⟩ T
  have hsqrt_eq : Real.sqrt ((T : ℝ) * avgGradVarianceSq σ T / M) =
      Real.sqrt (avgGradVarianceSq σ T) * Real.sqrt ((T : ℝ) / M) := by
    rw [show (T : ℝ) * avgGradVarianceSq σ T / M = avgGradVarianceSq σ T * ((T : ℝ) / M) by ring,
      Real.sqrt_mul hσ_nn]
  have hdrift_le := mul_le_mul_of_nonneg_left hcomm (by positivity : 0 ≤ 22 * L * D_X ^ 2)
  have hcube_factor : ((T : ℝ) * ((τ : ℝ) - 1) ^ 2) ^ (1 / 3 : ℝ) ≤ Real.sqrt ((T : ℝ) / M) := by
    have hpow4 : (τ : ℝ) ^ 4 * (M : ℝ) ^ 3 ≤ (T : ℝ) :=
      (by
        have hsq := pow_le_pow_left₀ (by positivity) hcomm 2
        rw [Real.sq_sqrt (div_nonneg hT_pos.le hM_pos.le), le_div_iff₀ hM_pos] at hsq
        linarith [show ((M : ℝ) * (τ : ℝ) ^ 2) ^ 2 * (M : ℝ) = (τ : ℝ) ^ 4 * (M : ℝ) ^ 3 by ring])
    have h6 : (((T : ℝ) * ((τ : ℝ) - 1) ^ 2) ^ (1 / 3 : ℝ)) ^ 6 ≤
        (Real.sqrt ((T : ℝ) / M)) ^ 6 := by
      have hlhs : (((T : ℝ) * ((τ : ℝ) - 1) ^ 2) ^ (1 / 3 : ℝ)) ^ 6 =
          ((T : ℝ) * ((τ : ℝ) - 1) ^ 2) ^ 2 := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
        norm_num
      have hrhs : (Real.sqrt ((T : ℝ) / M)) ^ 6 = ((T : ℝ) / M) ^ 3 := by
        have hsq : (Real.sqrt ((T : ℝ) / M)) ^ 2 = (T : ℝ) / M :=
          Real.sq_sqrt (div_nonneg hT_pos.le hM_pos.le)
        calc (Real.sqrt ((T : ℝ) / M)) ^ 6 = ((Real.sqrt ((T : ℝ) / M)) ^ 2) ^ 3 := by ring
          _ = ((T : ℝ) / M) ^ 3 := by rw [hsq]
      rw [hlhs, hrhs, div_pow, le_div_iff₀ (pow_pos hM_pos 3)]
      have hτ_sub : ((τ : ℝ) - 1) ^ 4 ≤ (τ : ℝ) ^ 4 :=
        pow_le_pow_left₀ hτ1_nn (by linarith) 4
      calc ((T : ℝ) * ((τ : ℝ) - 1) ^ 2) ^ 2 * (M : ℝ) ^ 3
          = (T : ℝ) ^ 2 * (((τ : ℝ) - 1) ^ 4 * (M : ℝ) ^ 3) := by ring
        _ ≤ (T : ℝ) ^ 2 * ((τ : ℝ) ^ 4 * (M : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hτ_sub (by positivity)) (sq_nonneg _)
        _ ≤ (T : ℝ) ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_left hpow4 (sq_nonneg _)
        _ = (T : ℝ) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
      (by norm_num : 6 ≠ 0)).mp h6
  have hspatial_split :
      (D_X ^ 4 * ((T : ℝ) * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq (fun t m ↦ expectedLocalGrad gradF (D t m))
          (fun t ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D t m))) X T)) ^
          (1 / 3 : ℝ) ≤
      (D_X ^ 4 * L *
        avgSpatialHeterogeneitySq (fun t m ↦ expectedLocalGrad gradF (D t m))
          (fun t ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D t m))) X T) ^
          (1 / 3 : ℝ) * Real.sqrt ((T : ℝ) / M) := by
    have hfac : D_X ^ 4 * ((T : ℝ) * L * ((τ : ℝ) - 1) ^ 2 *
          avgSpatialHeterogeneitySq (fun t m ↦ expectedLocalGrad gradF (D t m))
            (fun t ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D t m))) X T) =
        (D_X ^ 4 * L *
          avgSpatialHeterogeneitySq (fun t m ↦ expectedLocalGrad gradF (D t m))
            (fun t ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D t m))) X T) *
          ((T : ℝ) * ((τ : ℝ) - 1) ^ 2) := by ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hcube_factor (Real.rpow_nonneg (by positivity) _)
  dsimp only at hlin ⊢
  rw [hsqrt_eq] at hlin
  linarith

end StationaryAndParallelizationRegimes

end Papers.arxiv_2604_19336
