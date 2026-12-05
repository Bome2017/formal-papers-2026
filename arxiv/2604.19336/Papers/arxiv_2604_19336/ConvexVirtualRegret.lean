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
public import Papers.arxiv_2604_19336.ConvexDriftBounds
public import Papers.arxiv_2604_19336.IntermediateLemmas

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2604_19336.StochasticPreliminaries
import TauCeti.Analysis.Convex.Strong

/-!
# Virtual Regret and Explicit Constant-Step Bound for Smooth Convex FedSEA

Formalizes Lemma 4 (`\label{lemma:regret bound of x_t}`, Equation `(19)`) and the explicit
constant-step regret bound in Theorem 1 (`\label{theorem 1}`, Equation `(9)`) for `FedSEA` under
$L$-smooth convex expected local losses on $\mathcal{X}$.

## Main declarations

* `Papers.arxiv_2604_19336.virtual_regret_of_grad_sq_bound` and
  `Papers.arxiv_2604_19336.regret_bound_from_virtual_aux`: parameterized virtual-to-network
  regret assembly lemmas.
* `Papers.arxiv_2604_19336.virtual_regret_convex`: cumulative virtual-iterate regret bound
  (`\label{lemma:regret bound of x_t}`, Equation `(19)`).
* `Papers.arxiv_2604_19336.regret_bound_convex`: explicit constant-step cumulative regret bound
  (`\label{theorem 1}`, Equation `(9)`).
* `Papers.arxiv_2604_19336.regret_bound_convex_of_sq_le`: corollary under the literal
  squared-distance bound `‖x₁ - x^*‖ ^ 2 ≤ D`.

## Source correspondence

Corresponds to Theorem 1 (`\label{theorem 1}`, Equation `(9)`) in Section 3.2 and Lemma 4
(`\label{lemma:regret bound of x_t}`, Equation `(19)`) in Section 4.2 of
`main.tex` (`arXiv:2604.19336v1`).

## Formalization Notes

See `README.md#formalization-notes` for the competitor distance convention in
`\label{theorem 1}`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section VirtualAndExplicitConvexRegret

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma avg_neg_inner_localGrad_le {M : ℕ} [NeZero M] {L : ℝ} {X : Set E}
    {fLoc : Fin M → E → ℝ} {gLoc : Fin M → E → E}
    (hsmooth : ∀ m, TauCeti.HasLipschitzGrad L (fLoc m) (gLoc m))
    (hconv : ∀ m, ConvexOn ℝ X (fLoc m))
    (x : Fin M → E) (hx : ∀ m, x m ∈ X) (y : E) (xStar : E) (hxStar : xStar ∈ X) :
    -(M : ℝ)⁻¹ * ∑ m : Fin M, ⟪gLoc m (x m), y - xStar⟫ ≤
      expectedGlobalLoss fLoc xStar - expectedGlobalLoss fLoc y +
        (L / 2) * ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖x m - y‖ ^ 2) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hpt : ∀ m : Fin M, -⟪gLoc m (x m), y - xStar⟫ ≤
      fLoc m xStar - fLoc m y + (L / 2) * ‖x m - y‖ ^ 2 := fun m ↦ by
    have h1 := (hsmooth m).apply_le_add_inner_add_div_norm_sq (x m) y
    have h2 : fLoc m (x m) + ⟪gLoc m (x m), xStar - x m⟫ ≤ fLoc m xStar := by
      simpa using (strongConvexOn_zero.2 (hconv m)).add_add_le_of_hasFDerivWithinAt
        (hx m) hxStar ((hsmooth m).hasFDerivAt (x m)).hasFDerivWithinAt
    have hin : ⟪gLoc m (x m), xStar - x m⟫ - ⟪gLoc m (x m), y - x m⟫ =
        -⟪gLoc m (x m), y - xStar⟫ := by
      rw [← inner_sub_right, ← inner_neg_right]
      congr 1
      abel
    rw [norm_sub_rev y (x m)] at h1
    linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpt m
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)
  rw [expectedGlobalLoss_def, expectedGlobalLoss_def]
  linarith

omit [CompleteSpace E] in
private lemma integral_avg_neg_inner_localGrad_le {M : ℕ} [NeZero M]
    (f : E → Ξ → ℝ) (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ)
    (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (t : ℕ)
    (hx_mem : ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun s m ω ↦ ω (s, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun s ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D s m))
    let gradLocal := fun s m ↦ expectedLocalGrad gradF (D s m)
    (-(M : ℝ)⁻¹) * ∑ m : Fin M, (∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P) ≤
      -(∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P) +
        (L / 2) * ∫ ω, consensusError xClient xVirtual t ω ∂P := by
  intro ξ P xClient xVirtual fGlobal gradLocal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ s m x y, ‖gradLocal s m x - gradLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  have hx_memLp : ∀ m, MemLp (xClient t m) 2 P :=
    fun m ↦ memLp_fedSeaClientIter gradF D σ (fun _ ↦ η) τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : MemLp (xVirtual t) 2 P :=
    memLp_fedSeaVirtualIter gradF D σ (fun _ ↦ η) τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hint_in : ∀ m,
      Integrable (fun ω ↦ ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) P := fun m ↦
    integrable_inner_of_memLp (memLp_lipschitz_comp_of_memLp hL (hlip t m) (hx_memLp m))
      (hv_memLp.sub (memLp_const _))
  have hint_f : Integrable (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) P :=
    (integrable_smooth_comp_of_memLp
      (hasLipschitzGrad_expectedGlobalLoss fun m ↦ hsmooth t m) hv_memLp).sub (integrable_const _)
  have hint_ce := integrable_consensusError_of_memLp xClient xVirtual t hx_memLp hv_memLp
  have hpt : ∀ ω, -(M : ℝ)⁻¹ * ∑ m : Fin M, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ≤
      -(fGlobal t (xVirtual t ω) - fGlobal t xStar) +
        (L / 2) * consensusError xClient xVirtual t ω := fun ω ↦ by
    have havg := avg_neg_inner_localGrad_le (hsmooth t) (hconv t)
      (fun m ↦ xClient t m ω) (fun m ↦ hx_mem m ω) (xVirtual t ω) xStar hxStar
    rw [consensusError_def]
    linarith
  have hm := integral_mono
    ((integrable_finsetSum Finset.univ fun m _ ↦ hint_in m).const_mul (-(M : ℝ)⁻¹))
    (hint_f.neg.add (hint_ce.const_mul (L / 2))) hpt
  simp_rw [Pi.add_apply] at hm
  rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_in m] at hm
  change -(M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P ≤
      ∫ ω, -(fGlobal t (xVirtual t ω) - fGlobal t xStar) +
        (L / 2) * consensusError xClient xVirtual t ω ∂P at hm
  rw [integral_add (f := fun ω ↦ -(fGlobal t (xVirtual t ω) - fGlobal t xStar))
      (g := fun ω ↦ (L / 2) * consensusError xClient xVirtual t ω)
      hint_f.neg (hint_ce.const_mul (L / 2)),
    integral_neg (f := fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar),
    integral_const_mul] at hm
  exact hm

/-- Parameterized virtual-iterate regret bound from a second-moment gradient bound and a
consensus-error sum bound. -/
theorem virtual_regret_of_grad_sq_bound {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (η : ℝ) (τ : ℕ) (x₁ : E) (hτ : 1 ≤ τ) (hη_pos : 0 < η)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    {cσ cv1 cv2 α : ℝ} (hcσ : 0 ≤ cσ) (hcv1 : 0 ≤ cv1) (hcv2 : 0 ≤ cv2)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 - 2 * η * L)
    (hgrad_sq : ∀ t, ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M,
        gradF (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j)) t m ω)
          (ω (t, m))‖ ^ 2 ∂(seaProductMeasure M D) ≤
      (cσ / (M : ℝ)) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
        2 * L ^ 2 * ∫ ω, consensusError
          (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j)))
          (fedSeaVirtualIter (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j))))
          t ω ∂(seaProductMeasure M D) +
        4 * L * ∫ ω, (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j)))
            t ω) -
          expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) (xTimeStar t))
          ∂(seaProductMeasure M D))
    (hce_sum : ∑ t ∈ Finset.range T, ∫ ω, consensusError
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j)))
        (fedSeaVirtualIter (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j))))
        t ω ∂(seaProductMeasure M D) ≤
      cv1 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      cv2 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq
          (fun s m ↦ expectedLocalGrad gradF (D s m))
          (fun s ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D s m))) X t) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
      (2 * α)⁻¹ * (‖x₁ - xStar‖ ^ 2 / η) +
      (2 * α)⁻¹ * (cσ * η / M + cv1 * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      (2 * α)⁻¹ * (cv2 * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1) ^ 2) *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      (2 * α)⁻¹ * (4 * η * L) *
        ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := by
  intro ξ P xClient xVirtual fGlobal gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ s m x y, ‖gradLocal s m x - gradLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  let d : ℕ → ℝ := fun t ↦ ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P
  let Δ : ℕ → ℝ := fun t ↦ ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P
  let ΔStar : ℕ → ℝ := fun t ↦ ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P
  let v : ℕ → ℝ := fun t ↦ ∫ ω, consensusError xClient xVirtual t ω ∂P
  let sig : ℕ → ℝ := fun t ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2
  have hone_step : ∀ t < T, 2 * η * Δ t ≤ (d t - d (t + 1)) + 4 * η ^ 2 * L * ΔStar t +
      η * L * (1 + 2 * η * L) * v t + (cσ * η ^ 2 / (M : ℝ)) * sig t := fun t ht ↦ by
    have heq := one_step_virtual_dist_sq_eq gradF D σ (fun _ ↦ η) τ x₁ hL hgradF
      hgradF_memLp hvar hlip xStar t
    have hin := mul_le_mul_of_nonneg_left
      (integral_avg_neg_inner_localGrad_le f gradF D σ η τ x₁ hgradF hgradF_memLp hvar
        hsmooth hconv t (hx_mem t ht) xStar hxStar) (by positivity : 0 ≤ 2 * η)
    have hgs := mul_le_mul_of_nonneg_left (hgrad_sq t) (sq_nonneg η)
    change d (t + 1) = d t + η ^ 2 * ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M,
      gradF (xClient t m ω) (ξ t m ω)‖ ^ 2 ∂P - (2 * η / (M : ℝ)) * ∑ m : Fin M,
      ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P at heq
    change 2 * η * ((-(M : ℝ)⁻¹) * ∑ m : Fin M,
      ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P) ≤
      2 * η * (-Δ t + (L / 2) * v t) at hin
    change η ^ 2 * ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ξ t m ω)‖ ^ 2 ∂P ≤
      η ^ 2 * ((cσ / (M : ℝ)) * sig t + 2 * L ^ 2 * v t + 4 * L * ΔStar t) at hgs
    have hin' : 2 * η * ((-(M : ℝ)⁻¹) * ∑ m : Fin M,
        ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P) ≤
        -2 * η * Δ t + η * L * v t := hin.trans_eq (by ring)
    have hgs' : η ^ 2 * ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M,
        gradF (xClient t m ω) (ξ t m ω)‖ ^ 2 ∂P ≤
        (cσ * η ^ 2 / (M : ℝ)) * sig t + 2 * η ^ 2 * L ^ 2 * v t + 4 * η ^ 2 * L * ΔStar t :=
      hgs.trans_eq (by ring)
    have hcross : -(2 * η / (M : ℝ)) * ∑ m : Fin M,
        ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P =
        2 * η * ((-(M : ℝ)⁻¹) * ∑ m : Fin M,
          ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P) := by ring
    linarith
  have hsum_step : 2 * η * ∑ t ∈ Finset.range T, Δ t ≤
      (d 0 - d T) + 4 * η ^ 2 * L * ∑ t ∈ Finset.range T, ΔStar t +
      η * L * (1 + 2 * η * L) * ∑ t ∈ Finset.range T, v t +
      (cσ * η ^ 2 / (M : ℝ)) * ∑ t ∈ Finset.range T, sig t := by
    have hs := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
      hone_step t (Finset.mem_range.mp ht)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' d T] at hs
    exact hs
  have hd0 : d 0 = ‖x₁ - xStar‖ ^ 2 := by
    dsimp [d]
    rw [show (fun ω ↦ ‖xVirtual 0 ω - xStar‖ ^ 2) = fun _ ↦ ‖x₁ - xStar‖ ^ 2 from
      funext fun ω ↦ by simp [xVirtual, xClient], integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hdT : 0 ≤ d T := integral_nonneg fun _ ↦ sq_nonneg _
  have hsplit := sum_instantaneous_error_eq f gradF D σ (fun _ ↦ η) τ x₁ hgradF hgradF_memLp hvar
    hsmooth xStar xTimeStar T
  have h2η_pos : 0 < 2 * η := by positivity
  have hdiv_step : (1 - 2 * η * L) * ∑ t ∈ Finset.range T, Δ t ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * η) +
      (cσ * η / (2 * M) + (cv1 / 2) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, sig t +
      ((cv2 / 2) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1) ^ 2) *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      2 * η * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := by
    have hce_mul := mul_le_mul_of_nonneg_left hce_sum (by positivity : 0 ≤ η * L * (1 + 2 * η * L))
    have hcomb : 2 * η * ∑ t ∈ Finset.range T, Δ t ≤ ‖x₁ - xStar‖ ^ 2 +
        4 * η ^ 2 * L * ∑ t ∈ Finset.range T, Δ t +
        4 * η ^ 2 * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t +
        η * L * (1 + 2 * η * L) * (cv1 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T, sig t +
          cv2 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
            ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t) +
        (cσ * η ^ 2 / (M : ℝ)) * ∑ t ∈ Finset.range T, sig t := by
      change ∑ t ∈ Finset.range T, ΔStar t = ∑ t ∈ Finset.range T, Δ t +
        ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t at hsplit
      rw [hsplit] at hsum_step
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr h2η_pos.le)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hη_ne := hη_pos.ne'
    have hlhs_inv :
        (2 * η)⁻¹ * (2 * η * ∑ t ∈ Finset.range T, Δ t) = ∑ t ∈ Finset.range T, Δ t := by
      field_simp
    have hrhs_inv : (2 * η)⁻¹ * (‖x₁ - xStar‖ ^ 2 + 4 * η ^ 2 * L * ∑ t ∈ Finset.range T, Δ t +
        4 * η ^ 2 * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t +
        η * L * (1 + 2 * η * L) * (cv1 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T, sig t +
          cv2 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
            ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t) +
        (cσ * η ^ 2 / (M : ℝ)) * ∑ t ∈ Finset.range T, sig t) =
        2 * η * L * ∑ t ∈ Finset.range T, Δ t + (‖x₁ - xStar‖ ^ 2 / (2 * η) +
        (cσ * η / (2 * M) + (cv1 / 2) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1)) *
          ∑ t ∈ Finset.range T, sig t +
        ((cv2 / 2) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1) ^ 2) *
          ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
        2 * η * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t) := by
      field_simp
      ring
    rw [hlhs_inv, hrhs_inv] at hdiv
    linarith
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hsig_nn : 0 ≤ ∑ t ∈ Finset.range T, sig t := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhet_nn : 0 ≤ ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t :=
    Finset.sum_nonneg fun t _ ↦ spatialHeterogeneitySq_nonneg gradLocal gradGlobal ⟨xStar, hxStar⟩ t
  have htemp_nn : 0 ≤ ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t :=
    Finset.sum_nonneg fun t _ ↦
      temporalHeterogeneitySq_nonneg fGlobal (Set.mem_univ xStar) hxTimeStar t
  set RHS₀ : ℝ := ‖x₁ - xStar‖ ^ 2 / (2 * η) +
      (cσ * η / (2 * M) + (cv1 / 2) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, sig t +
      ((cv2 / 2) * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1) ^ 2) *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      2 * η * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t
  have hRHS₀_nn : 0 ≤ RHS₀ := by positivity
  have hsum_le_inv : ∑ t ∈ Finset.range T, Δ t ≤ α⁻¹ * RHS₀ := by
    rcases le_total 0 (∑ t ∈ Finset.range T, Δ t) with hnn | hnp
    · have ha2 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hα_le hnn).trans hdiv_step) (inv_nonneg.mpr hα_pos.le)
      rwa [inv_mul_cancel_left₀ hα_pos.ne'] at ha2
    · exact hnp.trans (mul_nonneg (inv_nonneg.mpr hα_pos.le) hRHS₀_nn)
  refine hsum_le_inv.trans_eq ?_
  dsimp only [RHS₀, sig]
  have hα_ne := hα_pos.ne'
  have hη_ne := hη_pos.ne'
  field_simp
  ring

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Assembles expected network regret from a virtual-regret bound and a consensus-error bound. -/
theorem regret_bound_from_virtual_aux {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (η : ℝ) (τ : ℕ) (x₁ : E) (hη_pos : 0 < η)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} {D_X : ℝ} (xStar : E) (hx₁ : ‖x₁ - xStar‖ ≤ D_X) (xTimeStar : ℕ → E)
    (T : ℕ) {a₀ a₁ a₂ a₃ a₄ b₁ b₂ : ℝ} (ha₀ : 0 ≤ a₀)
    (hvreg : ∑ t ∈ Finset.range T, ∫ ω,
        (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
          (fedSeaVirtualIter (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j)))
            t ω) -
          expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)) xStar)
          ∂(seaProductMeasure M D) ≤
      a₀ * (‖x₁ - xStar‖ ^ 2 / η) +
      (a₁ * η / M + a₂ * η ^ 2 * L * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      a₃ * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq
          (fun s m ↦ expectedLocalGrad gradF (D s m))
          (fun s ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D s m))) X t +
      a₄ * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq
        (fun s ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D s m)))
        xStar xTimeStar t)
    (hce : ∑ t ∈ Finset.range T, ∫ ω, consensusError
        (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j)))
        (fedSeaVirtualIter (fedSeaClientIter gradF (fun _ ↦ η) τ x₁ (fun s j ω' ↦ ω' (s, j))))
        t ω ∂(seaProductMeasure M D) ≤
      b₁ * η ^ 2 * ((τ : ℝ) - 1) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      b₂ * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq
          (fun s m ↦ expectedLocalGrad gradF (D s m))
          (fun s ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad gradF (D s m))) X t) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    expectedRegret P fGlobal xClient xStar T ≤
      a₀ * (D_X ^ 2 / η) +
      T * η * (a₁ * avgGradVarianceSq σ T / M) +
      a₄ * T * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T +
      T * η ^ 2 * L * ((τ : ℝ) - 1) * ((a₂ + b₁ / 2) * avgGradVarianceSq σ T +
        (a₃ + b₂ / 2) * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) := by
  intro ξ P xClient fGlobal gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hdecomp := regret_decomposition f gradF D σ (fun _ ↦ η) τ x₁ hgradF hgradF_memLp hvar
    hsmooth xStar T
  have hce_mul := mul_le_mul_of_nonneg_left hce (by positivity : 0 ≤ L / 2)
  have hdist_sq : a₀ * (‖x₁ - xStar‖ ^ 2 / η) ≤ a₀ * (D_X ^ 2 / η) := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (x₁ - xStar)]) hx₁)
      hη_pos.le) ha₀
  have hcomb : expectedRegret P fGlobal xClient xStar T ≤
      a₀ * (D_X ^ 2 / η) +
      (a₁ * η / M + (a₂ + b₁ / 2) * η ^ 2 * L * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      (a₃ + b₂ / 2) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      a₄ * L * ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := by
    linarith
  rw [sum_range_eq_mul_avg _ T, ← avgGradVarianceSq_def,
    sum_range_eq_mul_avg _ T, ← avgSpatialHeterogeneitySq_def,
    sum_range_eq_mul_avg _ T, ← avgTemporalHeterogeneitySq_def] at hcomb
  exact hcomb.trans_eq (by ring)

/-- **Cumulative virtual-iterate regret bound (smooth convex case):**
for `FedSEA` with constant step size `η` satisfying `8 * L * η ≤ 1` and
`4 * √6 * L * (τ - 1) * η ≤ 1` under `L`-smooth convex expected local losses on `X`, with
iterates remaining in `X` over rounds `t < T`. -/
theorem virtual_regret_convex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hη_pos : 0 < η) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hη_step1 : 8 * L * η ≤ 1)
    (hη_step2 : 4 * Real.sqrt 6 * L * ((τ : ℝ) - 1) * η ≤ 1)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t)) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
      ‖x₁ - xStar‖ ^ 2 / η +
      (10 * η / M + 8 * η ^ 2 * L * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      24 * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      (4 * η * L + 24 * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2) *
        ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := by
  intro ξ P xClient xVirtual fGlobal gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ s m x y, ‖gradLocal s m x - gradLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hce := sum_consensusError_step_seq_le gradF D σ (fun _ ↦ η) τ x₁ hτ hgradF
    hgradF_memLp hvar hL hlip hX_bdd hX_conv T hx_mem (fun _ _ ↦ hη_pos.le)
    (fun _ _ ↦ drift_step_le_of_sqrt_six hL hτ1 hη_pos.le hη_step2)
  have hce' : ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      4 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      8 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t := by
    simpa only [← Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] using hce
  have hbase := virtual_regret_of_grad_sq_bound f gradF D σ η τ x₁ hτ hη_pos hgradF
    hgradF_memLp hvar hsmooth hconv T hx_mem xStar hxStar xTimeStar hxTimeStar
    (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 8)
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
    (fun t ↦ progress_per_iteration f gradF D σ (fun _ ↦ η) τ x₁ hgradF hgradF_memLp hvar
      hsmooth xTimeStar hxTimeStar t) hce'
  have h12 : 1 + 2 * η * L ≤ 2 := by linarith
  rw [show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num, one_mul, one_mul, one_mul, one_mul] at hbase
  have hsig_nn : 0 ≤ ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhet_nn : 0 ≤ ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t :=
    Finset.sum_nonneg fun t _ ↦ spatialHeterogeneitySq_nonneg gradLocal gradGlobal ⟨xStar, hxStar⟩ t
  have htemp_nn : 0 ≤ ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t :=
    Finset.sum_nonneg fun t _ ↦
      temporalHeterogeneitySq_nonneg fGlobal (Set.mem_univ xStar) hxTimeStar t
  have hterm_sig : 10 * η / M + 4 * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1) ≤
      10 * η / M + 8 * η ^ 2 * L * ((τ : ℝ) - 1) := by
    have hnn : 0 ≤ η ^ 2 * L * ((τ : ℝ) - 1) := by positivity
    have hm := mul_le_mul_of_nonneg_left h12 hnn
    linarith
  have hterm_het : 8 * η ^ 2 * L * (1 + 2 * η * L) * ((τ : ℝ) - 1) ^ 2 ≤
      24 * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 := by
    have hnn : 0 ≤ η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left h12 hnn
    linarith
  have hterm_temp : 4 * η * L ≤ 4 * η * L + 24 * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 := by
    have hnn : 0 ≤ 24 * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 := by positivity
    linarith
  exact hbase.trans (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hterm_sig hsig_nn)) (mul_le_mul_of_nonneg_right hterm_het hhet_nn))
    (mul_le_mul_of_nonneg_right hterm_temp htemp_nn))

/-- **Explicit constant-step cumulative regret bound (smooth convex case):**
under `L`-smooth convex expected local losses on `X` with iterates remaining in `X` over rounds
`t < T`, `8 * L * η ≤ 1`, `4 * √6 * L * (τ - 1) * η ≤ 1`, and `‖x₁ - x^*‖ ≤ D_X`, bounds
expected cumulative network regret in terms of `D_X`, `η`, `σ̄^2`, `ζ̄^2`, and `K̄^2`. -/
theorem regret_bound_convex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hη_pos : 0 < η) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D t m)))
    (hη_step1 : 8 * L * η ≤ 1)
    (hη_step2 : 4 * Real.sqrt 6 * L * ((τ : ℝ) - 1) * η ≤ 1)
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
      2 * D_X ^ 2 / η +
      T * η * (20 * avgGradVarianceSq σ T / M +
        8 * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      T * η ^ 2 * L * ((τ : ℝ) - 1) * (18 * avgGradVarianceSq σ T +
        54 * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) +
      54 * T * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T := by
  intro ξ P xClient fGlobal gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hlip : ∀ s m x y, ‖gradLocal s m x - gradLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hce := sum_consensusError_step_seq_le gradF D σ (fun _ ↦ η) τ x₁ hτ hgradF
    hgradF_memLp hvar hL hlip hX_bdd hX_conv T hx_mem (fun _ _ ↦ hη_pos.le)
    (fun _ _ ↦ drift_step_le_of_sqrt_six hL hτ1 hη_pos.le hη_step2)
  have hce' : ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient (fedSeaVirtualIter xClient) t ω ∂P ≤
      4 * η ^ 2 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      8 * η ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t := by
    simpa only [← Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] using hce
  have hvreg := virtual_regret_convex f gradF D σ η τ x₁ hτ hη_pos hgradF hgradF_memLp hvar
    hsmooth hconv hη_step1 hη_step2 hX_bdd hX_conv T hx_mem xStar hxStar xTimeStar hxTimeStar
  have hvreg' : ∑ t ∈ Finset.range T, ∫ ω,
      (fGlobal t (fedSeaVirtualIter xClient t ω) - fGlobal t xStar) ∂P ≤
      1 * (‖x₁ - xStar‖ ^ 2 / η) +
      (10 * η / M + 8 * η ^ 2 * L * ((τ : ℝ) - 1)) *
        ∑ t ∈ Finset.range T, (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2 +
      24 * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        ∑ t ∈ Finset.range T, spatialHeterogeneitySq gradLocal gradGlobal X t +
      (4 * η + 24 * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2) * L *
        ∑ t ∈ Finset.range T, temporalHeterogeneitySq fGlobal xStar xTimeStar t := by
    rw [one_mul]
    exact hvreg.trans_eq (by ring)
  have hbase := regret_bound_from_virtual_aux f gradF D σ η τ x₁ hη_pos hgradF hgradF_memLp
    hvar hsmooth xStar hx₁ xTimeStar T zero_le_one hvreg' hce'
  have hσ_nn := avgGradVarianceSq_nonneg σ T
  have hζ_nn := avgSpatialHeterogeneitySq_nonneg gradLocal gradGlobal ⟨xStar, hxStar⟩ T
  have hK_nn := avgTemporalHeterogeneitySq_nonneg fGlobal xStar xTimeStar hxTimeStar T
  have h1 : 0 ≤ D_X ^ 2 / η := div_nonneg (sq_nonneg D_X) hη_pos.le
  have h2 : 0 ≤ (T : ℝ) * η * (avgGradVarianceSq σ T / M) := by positivity
  have h3 : 0 ≤ (T : ℝ) * η * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T := by
    positivity
  have h4 : 0 ≤ (T : ℝ) * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
      avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T := by positivity
  have h5 : 0 ≤ (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * avgGradVarianceSq σ T := by positivity
  have h6 : 0 ≤ (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
      avgSpatialHeterogeneitySq gradLocal gradGlobal X T := by positivity
  have hlhs_eq : 1 * (D_X ^ 2 / η) + (T : ℝ) * η * (10 * avgGradVarianceSq σ T / M) +
      (4 * η + 24 * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2) * (T : ℝ) * L *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T +
      (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * ((8 + 4 / 2) * avgGradVarianceSq σ T +
        (24 + 8 / 2) * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) =
      (D_X ^ 2 / η) + 10 * ((T : ℝ) * η * (avgGradVarianceSq σ T / M)) +
      4 * ((T : ℝ) * η * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      24 * ((T : ℝ) * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      10 * ((T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * avgGradVarianceSq σ T) +
      28 * ((T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gradLocal gradGlobal X T) := by ring
  have hrhs_eq : 2 * D_X ^ 2 / η + (T : ℝ) * η * (20 * avgGradVarianceSq σ T / M +
        8 * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * (18 * avgGradVarianceSq σ T +
        54 * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) +
      54 * (T : ℝ) * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T =
      2 * (D_X ^ 2 / η) + 20 * ((T : ℝ) * η * (avgGradVarianceSq σ T / M)) +
      8 * ((T : ℝ) * η * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      54 * ((T : ℝ) * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      18 * ((T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * avgGradVarianceSq σ T) +
      54 * ((T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 *
        avgSpatialHeterogeneitySq gradLocal gradGlobal X T) := by ring
  have hpoly : 1 * (D_X ^ 2 / η) + (T : ℝ) * η * (10 * avgGradVarianceSq σ T / M) +
      (4 * η + 24 * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2) * (T : ℝ) * L *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T +
      (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * ((8 + 4 / 2) * avgGradVarianceSq σ T +
        (24 + 8 / 2) * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) ≤
      2 * D_X ^ 2 / η + (T : ℝ) * η * (20 * avgGradVarianceSq σ T / M +
        8 * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * (18 * avgGradVarianceSq σ T +
        54 * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) +
      54 * (T : ℝ) * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T := by
    rw [hlhs_eq, hrhs_eq]
    linarith
  exact hbase.trans hpoly

/-- Explicit constant-step cumulative regret bound under the literal squared-distance hypothesis
`‖x₁ - x^*‖ ^ 2 ≤ D` (yielding initial distance term `2 * D / η`). -/
theorem regret_bound_convex_of_sq_le {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D_dist : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hη_pos : 0 < η) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D_dist t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D_dist t m) x‖ ^ 2 ∂(D_dist t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D_dist t m))
        (expectedLocalGrad gradF (D_dist t m)))
    {X : Set E} (hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D_dist t m)))
    (hη_step1 : 8 * L * η ≤ 1)
    (hη_step2 : 4 * Real.sqrt 6 * L * ((τ : ℝ) - 1) * η ≤ 1)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun _ ↦ η) τ x₁
        (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    {D : ℝ} (xStar : E) (hxStar : xStar ∈ X) (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ D) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D_dist t m)))
      Set.univ (xTimeStar t)) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D_dist
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) τ x₁ ξ
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D_dist t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D_dist t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    expectedRegret P fGlobal xClient xStar T ≤
      2 * D / η +
      T * η * (20 * avgGradVarianceSq σ T / M +
        8 * L * avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      T * η ^ 2 * L * ((τ : ℝ) - 1) * (18 * avgGradVarianceSq σ T +
        54 * ((τ : ℝ) - 1) * avgSpatialHeterogeneitySq gradLocal gradGlobal X T) +
      54 * T * η ^ 2 * L ^ 2 * ((τ : ℝ) - 1) ^ 2 *
        avgTemporalHeterogeneitySq fGlobal xStar xTimeStar T := by
  have hx₁_norm : ‖x₁ - xStar‖ ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hx₁
  have hmain := regret_bound_convex f gradF D_dist σ η τ x₁ hτ hη_pos hgradF hgradF_memLp hvar
    hsmooth hconv hη_step1 hη_step2 hX_bdd hX_conv T hx_mem xStar hxStar hx₁_norm xTimeStar
    hxTimeStar
  have hD_nn : 0 ≤ D := le_trans (sq_nonneg _) hx₁
  rw [Real.sq_sqrt hD_nn] at hmain
  exact hmain

end VirtualAndExplicitConvexRegret

end Papers.arxiv_2604_19336
