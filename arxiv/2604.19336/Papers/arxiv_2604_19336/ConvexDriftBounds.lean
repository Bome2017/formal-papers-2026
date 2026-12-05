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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_19336.Algorithm

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Process.Filtration
import Papers.arxiv_2604_19336.StochasticPreliminaries
import TauCeti.Probability.Independence.CondExp

/-!
# Tight Second-Moment and Consensus-Drift Bounds for Smooth Convex FedSEA

Establishes the sharpened second-moment gradient bound (`tight_progress_per_iteration`, with
leading variance coefficient `1 / M`) and the sharpened constant-step consensus-error bound
(`tight_sum_consensusError_le`, under `8 * L * (τ - 1) * η ≤ 1`) used in the tuned smooth convex
regret analysis of `FedSEA`.

## Main declarations

* `Papers.arxiv_2604_19336.sum_range_eq_mul_avg`,
  `Papers.arxiv_2604_19336.avgGradVarianceSq_nonneg`,
  `Papers.arxiv_2604_19336.avgSpatialHeterogeneitySq_nonneg`,
  `Papers.arxiv_2604_19336.avgTemporalHeterogeneitySq_nonneg`: nonnegativity and summation
  identities for time-averaged variance and heterogeneity quantities.
* `Papers.arxiv_2604_19336.drift_step_le_of_sqrt_six`: step-size comparison between
  `4 * √6 * L * (τ - 1) * η ≤ 1` and `4 * L * (τ - 1) * η ≤ 1`.
* `Papers.arxiv_2604_19336.tight_progress_per_iteration`: sharpened second-moment bound on the
  averaged stochastic gradient with leading `1 / M` variance factor.
* `Papers.arxiv_2604_19336.tight_sum_consensusError_le`: sharpened consensus-error bound under
  `8 * L * (τ - 1) * η ≤ 1`.

## Source correspondence

Refines Lemma 2 and Lemma 3 in
Section 4.1 of `main.tex` (`arXiv:2604.19336v1`) to obtain explicit
constants for the tuned step-size bound in Theorem 1.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section AverageMetricHelpers

/-- Rewrites a finite sum over `Finset.range T` in terms of `T` times its time average. -/
theorem sum_range_eq_mul_avg (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, a t = (T : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, a t) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · exact (mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hT) _).symm

/-- Nonnegativity of `avgGradVarianceSq`. -/
theorem avgGradVarianceSq_nonneg {M : ℕ} (σ : ℕ → Fin M → ℝ) (T : ℕ) :
    0 ≤ avgGradVarianceSq σ T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Nonnegativity of `avgSpatialHeterogeneitySq` on a nonempty domain `X`. -/
theorem avgSpatialHeterogeneitySq_nonneg {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (gradLocal : ℕ → Fin M → E → E) (gradGlobal : ℕ → E → E) {X : Set E}
    (hX : X.Nonempty) (T : ℕ) :
    0 ≤ avgSpatialHeterogeneitySq gradLocal gradGlobal X T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ spatialHeterogeneitySq_nonneg gradLocal gradGlobal hX t)

/-- Nonnegativity of `avgTemporalHeterogeneitySq` when `xTimeStar t` minimizes `fGlobal t`. -/
theorem avgTemporalHeterogeneitySq_nonneg {E : Type*} (fGlobal : ℕ → E → ℝ)
    (xStar : E) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (fGlobal t) Set.univ (xTimeStar t)) (T : ℕ) :
    0 ≤ avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦
      temporalHeterogeneitySq_nonneg fGlobal (Set.mem_univ xStar) hxTimeStar t)

/-- Deduces `4 * L * (τ - 1) * η ≤ 1` from `4 * √6 * L * (τ - 1) * η ≤ 1`. -/
theorem drift_step_le_of_sqrt_six {L τ_m1 η : ℝ} (hL : 0 ≤ L) (hτ1 : 0 ≤ τ_m1)
    (hη : 0 ≤ η) (h : 4 * Real.sqrt 6 * L * τ_m1 * η ≤ 1) : 4 * L * τ_m1 * η ≤ 1 := by
  have h1_le_s6 : (1 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  have hnn : 0 ≤ 4 * L * τ_m1 * η := by positivity
  calc 4 * L * τ_m1 * η = 1 * (4 * L * τ_m1 * η) := (one_mul _).symm
    _ ≤ Real.sqrt 6 * (4 * L * τ_m1 * η) := mul_le_mul_of_nonneg_right h1_le_s6 hnn
    _ = 4 * Real.sqrt 6 * L * τ_m1 * η := by ring
    _ ≤ 1 := h

end AverageMetricHelpers

section TightSecondMomentAndDrift

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma norm_add_sq_le_two_mul_aux {x y : E} :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x - y‖]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma norm_add_sub_sq_le_aux (a b c : E) :
    ‖a + b - c‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 := norm_add_sq_le_two_mul_aux (x := a + b) (y := -c)
  have h2 := norm_add_sq_le_two_mul_aux (x := a) (y := b)
  rw [norm_neg] at h1
  rw [sub_eq_add_neg]
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private lemma norm_sum_sq_le_card_mul_sum_norm_sq_aux {ι : Type*} (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 := norm_sum_le s v
  have h2 : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsq : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, v i)]
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 - (∑ i ∈ s, ‖v i‖) ^ 2) := by
    have hpt : ∀ i j, (‖v i‖ - ‖v j‖) ^ 2 = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 - 2 * (‖v i‖ * ‖v j‖) :=
      fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma sum_norm_sub_avg_sq_le_aux {M : ℕ} [NeZero M] (v : Fin M → E) :
    ∑ m : Fin M, ‖(M : ℝ)⁻¹ • ∑ l : Fin M, v l - v m‖ ^ 2 ≤ ∑ m : Fin M, ‖v m‖ ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  set vBar : E := (M : ℝ)⁻¹ • ∑ l : Fin M, v l
  have hsum_v : ∑ m : Fin M, v m = (M : ℝ) • vBar := by
    simp only [vBar, smul_smul, mul_inv_cancel₀ hM, one_smul]
  have hexp : ∑ m : Fin M, ‖vBar - v m‖ ^ 2 =
      ∑ m : Fin M, ‖v m‖ ^ 2 - (M : ℝ) * ‖vBar‖ ^ 2 := by
    simp_rw [norm_sub_sq_real vBar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← inner_sum, hsum_v, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hexp]
  linarith [mul_nonneg (Nat.cast_nonneg M) (sq_nonneg ‖vBar‖)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma integral_norm_pi_sum_add_const_aux {M : ℕ} (D : Fin M → ProbabilityMeasure Ξ)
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
    rw [show (fun y : Fin M → Ξ ↦ ⟪∑ m : Fin M, φ m (y m), B⟫) =
        fun y ↦ ⟪B, ∑ m : Fin M, φ m (y m)⟫ from funext fun _ ↦ real_inner_comm _ _,
      _root_.integral_inner (hmem_φ.integrable one_le_two) B]
    have hzero_sum : ∫ y : Fin M → Ξ, ∑ m : Fin M, φ m (y m) ∂ν = 0 := by
      have hint_m : ∀ m : Fin M, Integrable (fun y : Fin M → Ξ ↦ φ m (y m)) ν := fun m ↦
        ((hφ m).comp_measurePreserving (measurePreserving_eval _ m)).integrable one_le_two
      rw [integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [integral_eval_pi D m (hφ m).aestronglyMeasurable, hmean m]
    rw [hzero_sum, inner_zero_right]
  simp_rw [fun y : Fin M → Ξ ↦ norm_add_sq_real (∑ m : Fin M, φ m (y m)) B]
  have hi1 : Integrable (fun y : Fin M → Ξ ↦
      ‖∑ m : Fin M, φ m (y m)‖ ^ 2 + 2 * ⟪∑ m : Fin M, φ m (y m), B⟫) ν :=
    hint_φ_sq.add (hint_cross.const_mul 2)
  rw [integral_add hi1 (integrable_const _), integral_add hint_φ_sq (hint_cross.const_mul 2),
    integral_const_mul, hcross_zero, mul_zero, add_zero, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  exact congr_arg (· + ‖B‖ ^ 2) (integral_norm_sum_pi_centered_eq D φ hφ hmean)

omit [SecondCountableTopology E] in
/-- Sharpened second-moment bound on the averaged stochastic gradient with leading variance
coefficient `1 / M` (using the triangle inequality on the drift difference instead of `(a + b)^2 ≤
2a^2 + 2b^2` on the variance term). -/
theorem tight_progress_per_iteration {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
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
      (1 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
        2 * L ^ 2 * ∫ ω, consensusError xClient (fedSeaVirtualIter xClient) t ω ∂P +
        4 * L * ∫ ω, (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter xClient t ω) -
          expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) (xTimeStar t)) ∂P := by
  intro P xClient
  let xVirtual := fedSeaVirtualIter xClient
  let fGlobal := fun s ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D s m))
  let gLocal : ℕ → Fin M → E → E := fun s m ↦ expectedLocalGrad gradF (D s m)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ s m x y, ‖gLocal s m x - gLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  have hglobal_smooth := fun s ↦ hasLipschitzGrad_expectedGlobalLoss fun m ↦ hsmooth s m
  have hx_memLp : ∀ m, MemLp (xClient t m) 2 P :=
    fun m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : MemLp (xVirtual t) 2 P :=
    memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hint_ce := integrable_consensusError_of_memLp xClient xVirtual t hx_memLp hv_memLp
  have hint_f : Integrable (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) P :=
    (integrable_smooth_comp_of_memLp (hglobal_smooth t) hv_memLp).sub (integrable_const _)
  let C₀ : ℝ := (1 / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2)
  have hint_rhs : Integrable (fun ω ↦ C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω +
      4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t))) P :=
    ((integrable_const C₀).add (hint_ce.const_mul (2 * L ^ 2))).add (hint_f.const_mul (4 * L))
  have hpi_bound : ∀ x : Fin M → E,
      let xBar : E := (M : ℝ)⁻¹ • ∑ m : Fin M, x m
      ∫ y : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2
          ∂(Measure.pi fun m : Fin M ↦ (D t m : Measure Ξ)) ≤
        C₀ + 2 * L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) +
          4 * L * (fGlobal t xBar - fGlobal t (xTimeStar t)) := by
    intro x xBar
    let φ : Fin M → Ξ → E := fun m y ↦ gradF (x m) y - gLocal t m (x m)
    have hφ_mean : ∀ m, ∫ y, φ m y ∂(D t m : Measure Ξ) = 0 := fun m ↦ by
      rw [integral_sub ((hgradF_memLp t m (x m)).integrable one_le_two) (integrable_const _),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      exact sub_self _
    let B : E := ∑ m : Fin M, gLocal t m (x m)
    have hsum_eq : ∀ y : Fin M → Ξ, ∑ m : Fin M, gradF (x m) (y m) =
        ∑ m : Fin M, φ m (y m) + B := fun y ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [φ]
    have hint_pi := integral_norm_pi_sum_add_const_aux (D t) φ B
      (fun m ↦ (hgradF_memLp t m (x m)).sub (memLp_const (E := E) _)) hφ_mean
    simp_rw [← hsum_eq] at hint_pi
    have hB_split : (M : ℝ)⁻¹ • B =
        (M : ℝ)⁻¹ • ∑ m : Fin M, (gLocal t m (x m) - gLocal t m xBar) +
          expectedGlobalGrad (gLocal t) xBar := by
      rw [expectedGlobalGrad_def, ← smul_add, ← Finset.sum_add_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun m _ ↦ by simp)
    have hdiff_sq : ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (gLocal t m (x m) - gLocal t m xBar)‖ ^ 2 ≤
        L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq_aux Finset.univ
        (fun m ↦ gLocal t m (x m) - gLocal t m xBar)
      rw [Finset.card_univ, Fintype.card_fin] at hcs
      have hlip_sum : ∑ m : Fin M, ‖gLocal t m (x m) - gLocal t m xBar‖ ^ 2 ≤
          L ^ 2 * ∑ m : Fin M, ‖x m - xBar‖ ^ 2 :=
        (Finset.sum_le_sum fun m _ ↦ by
          have hl := hlip t m (x m) xBar
          have hnn : 0 ≤ L * ‖x m - xBar‖ := mul_nonneg hL (norm_nonneg _)
          nlinarith [norm_nonneg (gLocal t m (x m) - gLocal t m xBar)]).trans_eq
          (Finset.mul_sum _ _ _).symm
      calc (M : ℝ)⁻¹ ^ 2 * ‖∑ m : Fin M, (gLocal t m (x m) - gLocal t m xBar)‖ ^ 2
          ≤ (M : ℝ)⁻¹ ^ 2 * ((M : ℝ) * (L ^ 2 * ∑ m : Fin M, ‖x m - xBar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hlip_sum
              (Nat.cast_nonneg M))) (sq_nonneg _)
        _ = L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) := by field_simp [hM_pos.ne']
    have h2 := norm_add_sq_le_two_mul_aux
      (x := (M : ℝ)⁻¹ • ∑ m : Fin M, (gLocal t m (x m) - gLocal t m xBar))
      (y := expectedGlobalGrad (gLocal t) xBar)
    have hgrad_sq := (hglobal_smooth t).norm_grad_sq_le_two_mul_sub_of_isMin (hxTimeStar t) xBar
    have hB_bound : ‖(M : ℝ)⁻¹ • B‖ ^ 2 ≤
        2 * L ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - xBar‖ ^ 2) +
          4 * L * (fGlobal t xBar - fGlobal t (xTimeStar t)) := by
      rw [hB_split]
      linarith
    have hsmul_eq : (fun y : Fin M → Ξ ↦ ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (x m) (y m)‖ ^ 2) =
        (fun y : Fin M → Ξ ↦ (M : ℝ)⁻¹ ^ 2 * ‖∑ m : Fin M, gradF (x m) (y m)‖ ^ 2) :=
      funext fun y ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow]
    rw [hsmul_eq, integral_const_mul, hint_pi, mul_add]
    have hvar_sum : ∑ m : Fin M, ∫ y, ‖φ m y‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        ∑ m : Fin M, (σ t m) ^ 2 := Finset.sum_le_sum fun m _ ↦ hvar t m (x m)
    have hvar_part : (M : ℝ)⁻¹ ^ 2 * ∑ m : Fin M, ∫ y, ‖φ m y‖ ^ 2 ∂(D t m : Measure Ξ) ≤ C₀ := by
      have hm := mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg (M : ℝ)⁻¹)
      linarith [show (M : ℝ)⁻¹ ^ 2 * ∑ m : Fin M, (σ t m) ^ 2 = C₀ by dsimp [C₀]; ring]
    rw [show (M : ℝ)⁻¹ ^ 2 * ‖B‖ ^ 2 = ‖(M : ℝ)⁻¹ • B‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow]]
    linarith
  have hce_bound : P[fun ω ↦ ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 |
      seaFiltration (Ξ := Ξ) M t] ≤ᵐ[P]
      fun ω ↦ C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω +
        4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) := by
    have hce := condExp_norm_sum_pi_ae_eq gradF D σ hL hgradF hgradF_memLp hvar hlip t
      (xClient t) (fun m ↦ stronglyMeasurable_fedSeaClientIter gradF η τ x₁ hgradF t m) hx_memLp
    filter_upwards [hce] with ω hω
    rw [hω]
    exact hpi_bound (fun m ↦ xClient t m ω)
  calc ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 ∂P
      = ∫ ω, P[fun ω ↦ ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 |
          seaFiltration (Ξ := Ξ) M t] ω ∂P :=
        (integral_condExp ((seaFiltration (Ξ := Ξ) M).le t)).symm
    _ ≤ ∫ ω, (C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω +
          4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t))) ∂P :=
        integral_mono_ae integrable_condExp hint_rhs hce_bound
    _ = C₀ + 2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual t ω ∂P +
          4 * L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P := by
        rw [integral_add
            (f := fun ω ↦ C₀ + 2 * L ^ 2 * consensusError xClient xVirtual t ω)
            (g := fun ω ↦ 4 * L * (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)))
            ((integrable_const C₀).add (hint_ce.const_mul (2 * L ^ 2)))
            (hint_f.const_mul (4 * L)),
          integral_add (f := fun _ ↦ C₀)
            (g := fun ω ↦ 2 * L ^ 2 * consensusError xClient xVirtual t ω)
            (integrable_const C₀) (hint_ce.const_mul (2 * L ^ 2)),
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul, integral_const_mul]

private lemma card_syncWindow_for_fixed_t_aux (τ T t : ℕ) (hτ : 1 ≤ τ) :
    ((Finset.range T).filter (fun i ↦ inSyncWindow τ i t)).card ≤ τ - 1 := by
  by_cases h1 : 1 ≤ t
  · by_cases hmod : (t - 1) % τ = 0
    · have hempty : (Finset.range T).filter (fun i ↦ inSyncWindow τ i t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ h
        rw [inSyncWindow_def] at h
        exact h.2.1 hmod
      simp [hempty]
    · have hsub : (Finset.range T).filter (fun i ↦ inSyncWindow τ i t) ⊆
          Finset.Ico ((t - 1) / τ * τ + 1) t := fun i hi ↦ by
        rw [Finset.mem_filter, inSyncWindow_def] at hi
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
      intro i _ h
      rw [inSyncWindow_def] at h
      exact h1 h.1
    simp [hempty]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma noise_sum_sq_eq_aux {M : ℕ} (P : Measure (ℕ × Fin M → Ξ))
    (N : ℕ → Fin M → (ℕ × Fin M → Ξ) → E) (hN_memLp : ∀ t m, MemLp (N t m) 2 P)
    (hN_orth : ∀ i j : ℕ, i < j → ∀ m : Fin M, ∫ ω, ⟪N i m ω, N j m ω⟫ ∂P = 0)
    (S : Finset ℕ) (m : Fin M) :
    ∫ ω, ‖∑ i ∈ S, N i m ω‖ ^ 2 ∂P = ∑ i ∈ S, ∫ ω, ‖N i m ω‖ ^ 2 ∂P := by
  have hint_ij : ∀ i j : ℕ, Integrable (fun ω ↦ ⟪N i m ω, N j m ω⟫) P :=
    fun i j ↦ integrable_inner_of_memLp (hN_memLp i m) (hN_memLp j m)
  simp_rw [fun ω ↦ show ‖∑ i ∈ S, N i m ω‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, ⟪N i m ω, N j m ω⟫ by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]]
  rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum S fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum S fun j _ ↦ hint_ij i j]
  have hsingle : ∑ j ∈ S, ∫ ω, ⟪N i m ω, N j m ω⟫ ∂P = ∫ ω, ⟪N i m ω, N i m ω⟫ ∂P := by
    refine Finset.sum_eq_single_of_mem i hi fun j _ hij ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hN_orth i j hlt m
    · exact False.elim (hij rfl)
    · rw [show (fun ω ↦ ⟪N i m ω, N j m ω⟫) = fun ω ↦ ⟪N j m ω, N i m ω⟫ from
        funext fun _ ↦ real_inner_comm _ _, hN_orth j i hgt m]
  rw [hsingle]
  simp_rw [real_inner_self_eq_norm_sq]

omit [CompleteSpace E] in
private lemma eps_norm_sq_integral_le_aux {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    (X : ℕ → (ℕ × Fin M → Ξ) → E) (i : ℕ) (m : Fin M)
    (hX_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M i] (X i))
    (hX_memLp : MemLp (X i) 2 (seaProductMeasure M D)) :
    ∫ ω, ‖gradF (X i ω) (ω (i, m)) - expectedLocalGrad gradF (D i m) (X i ω)‖ ^ 2
        ∂(seaProductMeasure M D) ≤
      (σ i m) ^ 2 := by
  let P := seaProductMeasure M D
  let ℱ := seaFiltration (Ξ := Ξ) M
  let gradLocal := fun t j ↦ expectedLocalGrad gradF (D t j)
  let fProd : E × Ξ → ℝ := fun p ↦ ‖gradF p.1 p.2 - gradLocal i m p.1‖ ^ 2
  have hg_cont : Continuous (gradLocal i m) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip i m x y).continuous
  have hfProd : StronglyMeasurable fProd :=
    (hgradF.sub (hg_cont.stronglyMeasurable.comp_measurable measurable_fst)).norm.pow 2
  have hprod : P.map (fun ω : ℕ × Fin M → Ξ ↦ (X i ω, ω (i, m))) =
      (P.map (X i)).prod (D i m : Measure Ξ) := by
    have hr := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      (ℱ.le i) hX_meas.measurable (measurable_pi_apply (i, m))
      (indep_seaSample_coord D i m) MeasurableSet.univ
    simpa [P, Measure.restrict_univ, seaSample_map_eq M D i m] using hr
  have hmeas_pair : Measurable (fun ω : ℕ × Fin M → Ξ ↦ (X i ω, ω (i, m))) :=
    (hX_meas.measurable.mono (ℱ.le i) le_rfl).prodMk (measurable_pi_apply (i, m))
  have hint_prod : Integrable fProd ((P.map (X i)).prod (D i m : Measure Ξ)) := by
    rw [← hprod, integrable_map_measure hfProd.aestronglyMeasurable hmeas_pair.aemeasurable]
    exact integrable_norm_sq_of_memLp
      ((memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m hX_meas
        hX_memLp).sub (memLp_lipschitz_comp_of_memLp hL (hlip i m) hX_memLp))
  have heq_fub : ∫ ω, ‖gradF (X i ω) (ω (i, m)) - gradLocal i m (X i ω)‖ ^ 2 ∂P =
      ∫ x, (∫ y, ‖gradF x y - gradLocal i m x‖ ^ 2 ∂(D i m : Measure Ξ)) ∂(P.map (X i)) := by
    calc ∫ ω, ‖gradF (X i ω) (ω (i, m)) - gradLocal i m (X i ω)‖ ^ 2 ∂P
        = ∫ p : E × Ξ, fProd p ∂(P.map (fun ω ↦ (X i ω, ω (i, m)))) :=
          (integral_map hmeas_pair.aemeasurable hfProd.aestronglyMeasurable).symm
      _ = ∫ x, (∫ y, ‖gradF x y - gradLocal i m x‖ ^ 2 ∂(D i m : Measure Ξ))
            ∂(P.map (X i)) := by rw [hprod, integral_prod fProd hint_prod]
  rw [heq_fub]
  have huniv : (P.map (X i)).real Set.univ = 1 := by
    rw [measureReal_def, Measure.map_apply (hX_meas.measurable.mono (ℱ.le i) le_rfl)
      MeasurableSet.univ, Set.preimage_univ, measure_univ, ENNReal.toReal_one]
  exact (integral_mono hint_prod.integral_prod_left (integrable_const _) (hvar i m)).trans_eq
    (by rw [integral_const, huniv, one_smul])

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private lemma integral_sum_syncWindow_sq_le_aux {M : ℕ} [NeZero M]
    (P : Measure (ℕ × Fin M → Ξ)) (S : Finset ℕ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcard : (S.card : ℝ) ≤ (τ : ℝ) - 1)
    (Z : ℕ → Fin M → (ℕ × Fin M → Ξ) → E) (hZ : ∀ i m, MemLp (Z i m) 2 P)
    (B : ℕ → (ℕ × Fin M → Ξ) → ℝ) (hB_int : ∀ i, Integrable (B i) P)
    (hpt : ∀ i ∈ S, ∀ ω, (M : ℝ)⁻¹ * ∑ m : Fin M, ‖Z i m ω‖ ^ 2 ≤ B i ω) :
    ∫ ω, ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, Z i m ω‖ ^ 2) ∂P ≤
      ∑ i ∈ S, ((τ : ℝ) - 1) * ∫ ω, B i ω ∂P := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hint_lhs : Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, Z i m ω‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun m _ ↦
      integrable_norm_sq_of_memLp (memLp_finsetSum S fun i _ ↦ hZ i m)).const_mul _
  have hpt_sum : ∀ ω, (M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, Z i m ω‖ ^ 2 ≤
      ∑ i ∈ S, ((τ : ℝ) - 1) * B i ω := fun ω ↦ by
    have hcs : ∑ m : Fin M, ‖∑ i ∈ S, Z i m ω‖ ^ 2 ≤
        ((τ : ℝ) - 1) * ∑ i ∈ S, ∑ m : Fin M, ‖Z i m ω‖ ^ 2 :=
      (Finset.sum_le_sum fun m _ ↦ (norm_sum_sq_le_card_mul_sum_norm_sq_aux S _).trans
        (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq
        (by rw [← Finset.mul_sum, Finset.sum_comm])
    calc (M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, Z i m ω‖ ^ 2
        ≤ (M : ℝ)⁻¹ * (((τ : ℝ) - 1) * ∑ i ∈ S, ∑ m : Fin M, ‖Z i m ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hM_pos.le)
      _ = ∑ i ∈ S, ((τ : ℝ) - 1) * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖Z i m ω‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ S, ((τ : ℝ) - 1) * B i ω :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hpt i hi ω) hτ1
  have hm := integral_mono hint_lhs
    (integrable_finsetSum S fun i _ ↦ (hB_int i).const_mul _) hpt_sum
  rw [integral_finsetSum S fun i _ ↦ (hB_int i).const_mul _] at hm
  simpa only [integral_const_mul] using hm

/-- Sharpened constant-step consensus-error bound under `8 * L * (τ - 1) * η ≤ 1`, yielding
explicit constants `(64 / 15)` and `(32 / 15)` on the variance and spatial-drift terms. -/
theorem tight_sum_consensusError_le {M : ℕ} [NeZero M] (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hη_nonneg : 0 ≤ η) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    {X : Set E} (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (hη_step : 8 * L * ((τ : ℝ) - 1) * η ≤ 1) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      (64 / 15 : ℝ) * η ^ 2 * ((τ : ℝ) - 1) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      (32 / 15 : ℝ) * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t := by
  intro ξ P xClient xVirtual gradLocal gradGlobal
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp
  let ℱ := seaFiltration (Ξ := Ξ) M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨ξ₀⟩ : Nonempty Ξ := Measure.nonempty_of_neZero (D 0 ⟨0, NeZero.pos M⟩ : Measure Ξ)
  have hx₁_mem : x₁ ∈ X := hx_mem 0 hT_pos ⟨0, NeZero.pos M⟩ (fun _ ↦ ξ₀)
  have hx_meas : ∀ t m, StronglyMeasurable[ℱ t] (xClient t m) :=
    fun t m ↦ stronglyMeasurable_fedSeaClientIter gradF (fun _ ↦ η) τ x₁ hgradF t m
  have hx_memLp : ∀ t m, MemLp (xClient t m) 2 P :=
    fun t m ↦ memLp_fedSeaClientIter gradF D σ (fun _ ↦ η) τ x₁ hL hgradF hgradF_memLp hvar
      hlip t m
  have hv_memLp : ∀ t, MemLp (xVirtual t) 2 P :=
    fun t ↦ memLp_fedSeaVirtualIter gradF D σ (fun _ ↦ η) τ x₁ hL hgradF hgradF_memLp hvar
      hlip t
  have hg_memLp : ∀ t m, MemLp (fun ω ↦ gradLocal t m (xClient t m ω)) 2 P :=
    fun t m ↦ memLp_lipschitz_comp_of_memLp hL (hlip t m) (hx_memLp t m)
  have hgv_memLp : ∀ t m, MemLp (fun ω ↦ gradLocal t m (xVirtual t ω)) 2 P :=
    fun t m ↦ memLp_lipschitz_comp_of_memLp hL (hlip t m) (hv_memLp t)
  let eps : ℕ → Fin M → (ℕ × Fin M → Ξ) → E :=
    fun t m ω ↦ gradF (xClient t m ω) (ξ t m ω) - gradLocal t m (xClient t m ω)
  have heps_memLp : ∀ t m, MemLp (eps t m) 2 P := fun t m ↦
    (memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m
      (hx_meas t m) (hx_memLp t m)).sub (hg_memLp t m)
  have heps_meas : ∀ t m, StronglyMeasurable[ℱ (t + 1)] (eps t m) := fun t m ↦ by
    have hx1 := (hx_meas t m).mono (ℱ.mono (Nat.le_succ t))
    have hg_cont : Continuous (gradLocal t m) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip t m x y).continuous
    exact (hgradF.comp_measurable (hx1.measurable.prodMk
      (seaSample_measurable_succ M t m))).sub
      (hg_cont.stronglyMeasurable.comp_measurable hx1.measurable)
  let N : ℕ → Fin M → (ℕ × Fin M → Ξ) → E :=
    fun t m ω ↦ (M : ℝ)⁻¹ • ∑ j : Fin M, eps t j ω - eps t m ω
  let U : ℕ → Fin M → (ℕ × Fin M → Ξ) → E := fun t m ω ↦
    (M : ℝ)⁻¹ • ∑ j : Fin M, (gradLocal t j (xClient t j ω) - gradLocal t j (xVirtual t ω)) -
      (gradLocal t m (xClient t m ω) - gradLocal t m (xVirtual t ω))
  let W : ℕ → Fin M → (ℕ × Fin M → Ξ) → E :=
    fun t m ω ↦ gradLocal t m (xVirtual t ω) - gradGlobal t (xVirtual t ω)
  have hN_memLp : ∀ t m, MemLp (N t m) 2 P := fun t m ↦
    ((memLp_finsetSum Finset.univ fun j _ ↦ heps_memLp t j).const_smul (M : ℝ)⁻¹).sub
      (heps_memLp t m)
  have hN_meas : ∀ t m, StronglyMeasurable[ℱ (t + 1)] (N t m) := fun t m ↦
    ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ heps_meas t j).const_smul
      (M : ℝ)⁻¹).sub (heps_meas t m)
  have hU_memLp : ∀ t m, MemLp (U t m) 2 P := fun t m ↦
    ((memLp_finsetSum Finset.univ fun j _ ↦ (hg_memLp t j).sub (hgv_memLp t j)).const_smul
      (M : ℝ)⁻¹).sub ((hg_memLp t m).sub (hgv_memLp t m))
  have hW_memLp : ∀ t m, MemLp (W t m) 2 P := fun t m ↦
    (hgv_memLp t m).sub ((memLp_finsetSum Finset.univ fun j _ ↦ hgv_memLp t j).const_smul (M : ℝ)⁻¹)
  have hN_orth : ∀ i j : ℕ, i < j → ∀ m : Fin M, ∫ ω, ⟪N i m ω, N j m ω⟫ ∂P = 0 :=
    fun i j hij m ↦ by
      have hint_j : ∀ l : Fin M, Integrable (fun ω ↦ ⟪N i m ω, eps j l ω⟫) P :=
        fun l ↦ integrable_inner_of_memLp (hN_memLp i m) (heps_memLp j l)
      have hzero_l : ∀ l : Fin M, ∫ ω, ⟪N i m ω, eps j l ω⟫ ∂P = 0 := fun l ↦
        integral_inner_past_stochGradNoise_eq_zero gradF D σ hL hgradF hgradF_memLp hvar hlip hij
          l (hN_meas i m) (hN_memLp i m) (hx_meas j l) (hx_memLp j l)
      simp_rw [show ∀ ω, ⟪N i m ω, N j m ω⟫ =
        (M : ℝ)⁻¹ * ∑ l : Fin M, ⟪N i m ω, eps j l ω⟫ - ⟪N i m ω, eps j m ω⟫ from fun ω ↦ by
          simp only [N, inner_sub_right, inner_smul_right, inner_sum]]
      rw [integral_sub ((integrable_finsetSum Finset.univ fun l _ ↦ hint_j l).const_mul (M : ℝ)⁻¹)
        (hint_j m), integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_j l]
      simp [hzero_l]
  have hN_var_avg : ∀ i : ℕ, (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ‖N i m ω‖ ^ 2 ∂P ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2 := fun i ↦ by
    have hint_N := fun m ↦ integrable_norm_sq_of_memLp (hN_memLp i m)
    have hint_eps := fun m ↦ integrable_norm_sq_of_memLp (heps_memLp i m)
    have hint_sum : ∑ m : Fin M, ∫ ω, ‖N i m ω‖ ^ 2 ∂P ≤
        ∑ m : Fin M, ∫ ω, ‖eps i m ω‖ ^ 2 ∂P := by
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_N m,
        ← integral_finsetSum Finset.univ fun m _ ↦ hint_eps m]
      exact integral_mono (integrable_finsetSum Finset.univ fun m _ ↦ hint_N m)
        (integrable_finsetSum Finset.univ fun m _ ↦ hint_eps m)
        (fun ω ↦ sum_norm_sub_avg_sq_le_aux (fun m ↦ eps i m ω))
    exact mul_le_mul_of_nonneg_left (hint_sum.trans (Finset.sum_le_sum fun m _ ↦
      eps_norm_sq_integral_le_aux gradF D σ hL hgradF hgradF_memLp hvar hlip
        (fun t ω ↦ xClient t m ω) i m (hx_meas i m) (hx_memLp i m))) (inv_nonneg.mpr hM_pos.le)
  have hU_pt : ∀ i ω, (M : ℝ)⁻¹ * ∑ m : Fin M, ‖U i m ω‖ ^ 2 ≤
      L ^ 2 * consensusError xClient xVirtual i ω := fun i ω ↦ by
    have hsum_u : ∑ m : Fin M, ‖U i m ω‖ ^ 2 ≤
        L ^ 2 * ∑ m : Fin M, ‖xClient i m ω - xVirtual i ω‖ ^ 2 :=
      (sum_norm_sub_avg_sq_le_aux _).trans ((Finset.sum_le_sum fun m _ ↦ by
        have hl := hlip i m (xClient i m ω) (xVirtual i ω)
        have hnn : 0 ≤ L * ‖xClient i m ω - xVirtual i ω‖ := mul_nonneg hL (norm_nonneg _)
        nlinarith [norm_nonneg (gradLocal i m (xClient i m ω) -
          gradLocal i m (xVirtual i ω))]).trans_eq (Finset.mul_sum _ _ _).symm)
    have hmul := mul_le_mul_of_nonneg_left hsum_u (inv_nonneg.mpr hM_pos.le)
    rw [consensusError_def]
    linarith
  have hW_pt : ∀ i < T, ∀ ω, (M : ℝ)⁻¹ * ∑ m : Fin M, ‖W i m ω‖ ^ 2 ≤
      spatialHeterogeneitySq gradLocal gradGlobal X i := fun i hi ω ↦
    average_norm_grad_sub_sq_le_spatialHeterogeneitySq gradLocal gradGlobal i
      (spatialHeterogeneitySq_bddAbove hL gradLocal hX_bdd i fun m ↦
        LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
          simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip i m x y)
      (fedSeaVirtualIter_mem_of_mem hX_conv (fun m ↦ hx_mem i hi m ω))
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have ht_bound : ∀ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      ∑ i ∈ (Finset.range T).filter (fun i ↦ inSyncWindow τ i t),
        (4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
          4 * ((τ : ℝ) - 1) * η ^ 2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
          2 * ((τ : ℝ) - 1) * η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X i) := by
    intro t ht
    rw [Finset.mem_range] at ht
    let S := (Finset.range T).filter (fun i ↦ inSyncWindow τ i t)
    have hcard_S : (S.card : ℝ) ≤ (τ : ℝ) - 1 := by
      have hcast : ((S.card : ℕ) : ℝ) ≤ ((τ - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_syncWindow_for_fixed_t_aux τ T t hτ)
      rwa [Nat.cast_sub hτ, Nat.cast_one] at hcast
    have hsub_eq : ∀ m ω, xClient t m ω - xVirtual t ω =
        η • (∑ i ∈ S, N i m ω + ∑ i ∈ S, U i m ω - ∑ i ∈ S, W i m ω) := fun m ω ↦ by
      rw [fedSeaClientIter_sub_virtualIter_eq_sum gradF (fun _ ↦ η) τ x₁ ξ ht m ω,
        ← Finset.smul_sum]
      refine congr_arg (η • ·) ?_
      dsimp only [S]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_split : (M : ℝ)⁻¹ • ∑ j : Fin M,
          gradF (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ i j ω) (ξ i j ω) =
          (M : ℝ)⁻¹ • ∑ j : Fin M, eps i j ω +
            (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xClient i j ω) := by
        rw [← smul_add, ← Finset.sum_add_distrib]
        exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by simp [eps, xClient, gradLocal])
      have heps_m : gradF (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ i m ω) (ξ i m ω) =
          eps i m ω + gradLocal i m (xClient i m ω) := by simp [eps, xClient, gradLocal]
      have hU_eq : U i m ω =
          ((M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xClient i j ω) -
            (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xVirtual i ω)) -
          (gradLocal i m (xClient i m ω) - gradLocal i m (xVirtual i ω)) := by
        simp only [U, Finset.sum_sub_distrib, smul_sub]
      simp only [N, W]
      rw [hsum_split, heps_m, hU_eq]
      change _ = _ - (gradLocal i m (xVirtual i ω) -
        (M : ℝ)⁻¹ • ∑ j : Fin M, gradLocal i j (xVirtual i ω))
      module
    have hint_N := fun m ↦ integrable_norm_sq_of_memLp (memLp_finsetSum S fun i _ ↦ hN_memLp i m)
    have hint_U := fun m ↦ integrable_norm_sq_of_memLp (memLp_finsetSum S fun i _ ↦ hU_memLp i m)
    have hint_W := fun m ↦ integrable_norm_sq_of_memLp (memLp_finsetSum S fun i _ ↦ hW_memLp i m)
    have hpt_ce : ∀ ω, consensusError xClient xVirtual t ω ≤
        4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, N i m ω‖ ^ 2) +
        4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, U i m ω‖ ^ 2) +
        2 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, W i m ω‖ ^ 2) := fun ω ↦ by
      rw [consensusError_def]
      have hsum_m : ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 ≤
          4 * η ^ 2 * ∑ m : Fin M, ‖∑ i ∈ S, N i m ω‖ ^ 2 +
          4 * η ^ 2 * ∑ m : Fin M, ‖∑ i ∈ S, U i m ω‖ ^ 2 +
          2 * η ^ 2 * ∑ m : Fin M, ‖∑ i ∈ S, W i m ω‖ ^ 2 := by
        calc ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2
            = ∑ m : Fin M, η ^ 2 * ‖∑ i ∈ S, N i m ω + ∑ i ∈ S, U i m ω -
                ∑ i ∈ S, W i m ω‖ ^ 2 := Finset.sum_congr rfl fun m _ ↦ by
                rw [hsub_eq m ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          _ ≤ ∑ m : Fin M, η ^ 2 * (4 * ‖∑ i ∈ S, N i m ω‖ ^ 2 +
                4 * ‖∑ i ∈ S, U i m ω‖ ^ 2 + 2 * ‖∑ i ∈ S, W i m ω‖ ^ 2) :=
              Finset.sum_le_sum fun m _ ↦
                mul_le_mul_of_nonneg_left (norm_add_sub_sq_le_aux _ _ _) (sq_nonneg η)
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
      have hmul := mul_le_mul_of_nonneg_left hsum_m (inv_nonneg.mpr hM_pos.le)
      linarith
    have hiN : Integrable (fun ω ↦
        4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, N i m ω‖ ^ 2)) P :=
      ((integrable_finsetSum Finset.univ fun m _ ↦ hint_N m).const_mul (M : ℝ)⁻¹).const_mul _
    have hiU : Integrable (fun ω ↦
        4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, U i m ω‖ ^ 2)) P :=
      ((integrable_finsetSum Finset.univ fun m _ ↦ hint_U m).const_mul (M : ℝ)⁻¹).const_mul _
    have hiW : Integrable (fun ω ↦
        2 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, W i m ω‖ ^ 2)) P :=
      ((integrable_finsetSum Finset.univ fun m _ ↦ hint_W m).const_mul (M : ℝ)⁻¹).const_mul _
    have hiNU : Integrable (fun ω ↦
        4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, N i m ω‖ ^ 2) +
        4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, U i m ω‖ ^ 2)) P := hiN.add hiU
    have hint_mono := integral_mono
      (integrable_consensusError_of_memLp xClient xVirtual t (hx_memLp t) (hv_memLp t))
      (hiNU.add hiW) hpt_ce
    simp_rw [Pi.add_apply] at hint_mono
    rw [integral_add hiNU hiW, integral_add hiN hiU] at hint_mono
    have hN_part : ∫ ω, 4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, N i m ω‖ ^ 2) ∂P ≤
        ∑ i ∈ S, 4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) := by
      rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_N m]
      simp_rw [noise_sum_sq_eq_aux P N hN_memLp hN_orth S]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (hN_var_avg i) (by positivity)).trans_eq (by ring)
    have hU_part : ∫ ω, 4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, U i m ω‖ ^ 2) ∂P ≤
        ∑ i ∈ S, 4 * ((τ : ℝ) - 1) * η ^ 2 * L ^ 2 *
          ∫ ω, consensusError xClient xVirtual i ω ∂P := by
      rw [integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left
        (integral_sum_syncWindow_sq_le_aux P S hτ hcard_S U hU_memLp
          (fun i ω ↦ L ^ 2 * consensusError xClient xVirtual i ω)
          (fun i ↦ (integrable_consensusError_of_memLp xClient xVirtual i (hx_memLp i)
            (hv_memLp i)).const_mul _) (fun i _ ω ↦ hU_pt i ω)) (by positivity : 0 ≤ 4 * η ^ 2)
      rw [Finset.mul_sum] at hm
      exact hm.trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]; ring)
    have hW_part : ∫ ω, 2 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ i ∈ S, W i m ω‖ ^ 2) ∂P ≤
        ∑ i ∈ S, 2 * ((τ : ℝ) - 1) * η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X i := by
      rw [integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left
        (integral_sum_syncWindow_sq_le_aux P S hτ hcard_S W hW_memLp
          (fun i _ ↦ spatialHeterogeneitySq gradLocal gradGlobal X i)
          (fun _ ↦ integrable_const _)
          (fun i hi ω ↦ hW_pt i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) ω))
        (by positivity : 0 ≤ 2 * η ^ 2)
      rw [Finset.mul_sum] at hm
      exact hm.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        ring)
    have hsum_all := add_le_add (add_le_add hN_part hU_part) hW_part
    simp_rw [← Finset.sum_add_distrib] at hsum_all
    exact hint_mono.trans hsum_all
  let gTerm : ℕ → ℝ := fun i ↦
    4 * η ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
      4 * ((τ : ℝ) - 1) * η ^ 2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual i ω ∂P +
      2 * ((τ : ℝ) - 1) * η ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X i
  have hgTerm_nn : ∀ i, 0 ≤ gTerm i := fun i ↦ by
    have hce_nn : 0 ≤ ∫ ω, consensusError xClient xVirtual i ω ∂P :=
      integral_nonneg fun ω ↦ consensusError_nonneg xClient xVirtual i ω
    have hhet_nn := spatialHeterogeneitySq_nonneg gradLocal gradGlobal ⟨x₁, hx₁_mem⟩ i
    positivity
  have hsum_swap : ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      4 * η ^ 2 * ((τ : ℝ) - 1) * ∑ i ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2 +
      4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * η ^ 2 *
        ∑ i ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual i ω ∂P +
      2 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ i ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X i := by
    calc ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P
        ≤ ∑ t ∈ Finset.range T,
            ∑ i ∈ (Finset.range T).filter (fun i ↦ inSyncWindow τ i t), gTerm i :=
          Finset.sum_le_sum ht_bound
      _ = ∑ i ∈ Finset.range T, ∑ t ∈ Finset.range T,
            (if inSyncWindow τ i t then gTerm i else 0) := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range T, ((τ : ℝ) - 1) * gTerm i := Finset.sum_le_sum fun i _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcast : (((Finset.range T).filter (fun t ↦ inSyncWindow τ i t)).card : ℝ) ≤
              ((τ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (card_filter_inSyncWindow_le τ i T hτ)
          rw [Nat.cast_sub hτ, Nat.cast_one] at hcast
          exact mul_le_mul_of_nonneg_right hcast (hgTerm_nn i)
      _ = _ := by
          have hpt_g : ∀ i, ((τ : ℝ) - 1) * gTerm i =
              4 * η ^ 2 * ((τ : ℝ) - 1) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2) +
                4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * η ^ 2 *
                  ∫ ω, consensusError xClient xVirtual i ω ∂P +
                2 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
                  spatialHeterogeneitySq gradLocal gradGlobal X i := fun i ↦ by dsimp [gTerm]; ring
          simp_rw [hpt_g, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcoeff : 4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * η ^ 2 ≤ 1 / 16 := by
    have hnn : 0 ≤ 8 * L * ((τ : ℝ) - 1) * η :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hτ1) hη_nonneg
    have hsq1 : (8 * L * ((τ : ℝ) - 1) * η) ^ 2 ≤ 1 ^ 2 := by nlinarith
    linarith [show 4 * ((τ : ℝ) - 1) ^ 2 * L ^ 2 * η ^ 2 =
      (1 / 16 : ℝ) * (8 * L * ((τ : ℝ) - 1) * η) ^ 2 by ring]
  have hV_nn : 0 ≤ ∑ i ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual i ω ∂P :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ consensusError_nonneg xClient xVirtual i ω
  have h15 : (15 / 16 : ℝ) * ∑ i ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual i ω ∂P ≤
      4 * η ^ 2 * ((τ : ℝ) - 1) * ∑ i ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ i m) ^ 2 +
      2 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ i ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X i := by nlinarith
  linarith

end TightSecondMomentAndDrift

end Papers.arxiv_2604_19336
