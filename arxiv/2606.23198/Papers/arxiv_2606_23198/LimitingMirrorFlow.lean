module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.EvolutionaryConvergence
public import Papers.arxiv_2606_23198.MirrorFlow
public import Papers.arxiv_2606_23198.MoscoRecession
public import Papers.arxiv_2606_23198.SubgradientFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Singular-Initialization Limit of Mirror Flows

This module formalizes under standard Lean axioms the singular-initialization limiting theorem
for mirror flows driven by convex quadratic losses, along with its canonical `EuclideanSpace`
matrix specialization, positive-definite primal convergence corollary, and full-affine-hull
criterion.

## Main declarations

* `Papers.arxiv_2606_23198.subdiffDom_fenchelConj_eq_univ_of_effDom_eq_univ`,
  `Papers.arxiv_2606_23198.mem_mirrorFlow_init_of_effDom_eq_univ`: full-domain criterion
  `effDom (fenchelConj h) = Set.univ → subdiffDom (fenchelConj h) = Set.univ` and automatic
  qualification of any initialization.
* `Papers.arxiv_2606_23198.weightedTimeMeasure`,
  `Papers.arxiv_2606_23198.rescaledDual`,
  `Papers.arxiv_2606_23198.rescaledPrimal`: weighted time measure `s ds` on `[0, S]` and
  space-time rescaled dual and primal mirror-flow trajectories.
* `Papers.arxiv_2606_23198.limiting_mirrorFlow_of_scaling`,
  `Papers.arxiv_2606_23198.limiting_mirrorFlow`,
  `Papers.arxiv_2606_23198.limiting_mirrorFlow_euclidean`: limiting mirror-flow theorem
  establishing existence and uniqueness of the limiting indicator mirror flow `w̄`, uniform dual
  convergence `w̄^ε → w̄` on `[0, S]`, weighted `L²([0, S], E, s ds)` gradient convergence,
  weighted `L¹([0, S], ℝ, s ds)` loss convergence to the time-varying variational minimum, and
  almost-everywhere optimality of essential pointwise primal accumulation points.
* `Papers.arxiv_2606_23198.limiting_mirrorFlow_of_ker_eq_bot`,
  `Papers.arxiv_2606_23198.eventually_sub_mem_affineSpan_of_eq_top`: positive-definite
  corollary (`L²(s ds)` primal trajectory convergence and strict uniqueness) and automatic
  affine-hull alignment when `affineSpan ℝ (effDom (supportFun C)) = ⊤`.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{sec:limiting}`, `\label{eq:limit_mirror_flow}` (Section 3.2,
  lines 247–309): `subdiffDom_fenchelConj_eq_univ_of_effDom_eq_univ`,
  `mem_mirrorFlow_init_of_effDom_eq_univ`, `weightedTimeMeasure`, `rescaledDual`,
  `rescaledPrimal`, `limiting_mirrorFlow_of_scaling`, `limiting_mirrorFlow`,
  `limiting_mirrorFlow_euclidean`, `limiting_mirrorFlow_of_ker_eq_bot`,
  `eventually_sub_mem_affineSpan_of_eq_top`.
* `\label{subsec:proof-main}` (Section 5.3.2, lines 780–861): proof of
  `limiting_mirrorFlow_of_scaling`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Section 3.2 preliminaries, weighted time measure, and rescaled trajectories -/

section Preliminaries

/-- When `h ∈ Γ₀(E)` on a finite-dimensional real inner product space has full conjugate domain
`effDom (fenchelConj h) = Set.univ`, the conjugate subdifferential domain is also `Set.univ`. -/
theorem subdiffDom_fenchelConj_eq_univ_of_effDom_eq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal} (hh : IsGammaZero h)
    (hdom : effDom (fenchelConj h) = Set.univ) : subdiffDom (fenchelConj h) = Set.univ := by
  refine eq_univ_iff_forall.2 fun w ↦ ?_
  have hw_ri : w ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) := by
    rw [hdom, TauCeti.intrinsicInterior_univ]; exact mem_univ w
  exact intrinsicInterior_effDom_subset_subdiffDom hh.fenchelConj hw_ri

/-- When `effDom (fenchelConj h) = Set.univ` on finite-dimensional `E`, every `w₀ : E` satisfies
the mirror-flow initialization qualification condition. -/
theorem mem_mirrorFlow_init_of_effDom_eq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal} (hh : IsGammaZero h)
    (hdom : effDom (fenchelConj h) = Set.univ) (M : E →ₗ[ℝ] E) (w₀ : E) :
    w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) := by
  have hw_ri : w₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) := by
    rw [hdom, TauCeti.intrinsicInterior_univ]; exact mem_univ w₀
  exact mem_mirrorFlow_init_of_mem_intrinsicInterior hh M hw_ri

/-- The weighted time measure `s ds` on `[0, S]`, defined as
`(MeasureTheory.volume.restrict (Set.Icc 0 S)).withDensity (fun s ↦ ENNReal.ofReal s)`. -/
noncomputable def weightedTimeMeasure (S : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) S)).withDensity (fun s ↦ ENNReal.ofReal s)

/-- Definitional formula for `weightedTimeMeasure`. -/
theorem weightedTimeMeasure_def (S : ℝ) :
    weightedTimeMeasure S =
      (volume.restrict (Icc (0 : ℝ) S)).withDensity (fun s ↦ ENNReal.ofReal s) := (rfl)

/-- Space-time rescaled dual trajectory `w̄^ε(s) = (μ^ε)⁻¹ • w^ε(μ^ε * s)`. -/
noncomputable def rescaledDual {E : Type*} [SMul ℝ E] (μ : ℝ → ℝ) (w : ℝ → ℝ → E)
    (ε s : ℝ) : E :=
  (μ ε)⁻¹ • w ε (μ ε * s)

/-- Definitional formula for `rescaledDual`. -/
theorem rescaledDual_def {E : Type*} [SMul ℝ E] (μ : ℝ → ℝ) (w : ℝ → ℝ → E) (ε s : ℝ) :
    rescaledDual μ w ε s = (μ ε)⁻¹ • w ε (μ ε * s) := (rfl)

/-- Pointwise evaluation of `rescaledDual`. -/
@[simp, grind =] theorem rescaledDual_apply {E : Type*} [SMul ℝ E] (μ : ℝ → ℝ) (w : ℝ → ℝ → E)
    (ε s : ℝ) : rescaledDual μ w ε s = (μ ε)⁻¹ • w ε (μ ε * s) := (rfl)

/-- Time-rescaled primal trajectory `x̄^ε(s) = x^ε(μ^ε * s)`. -/
def rescaledPrimal {E : Type*} (μ : ℝ → ℝ) (x : ℝ → ℝ → E) (ε s : ℝ) : E :=
  x ε (μ ε * s)

/-- Definitional formula for `rescaledPrimal`. -/
theorem rescaledPrimal_def {E : Type*} (μ : ℝ → ℝ) (x : ℝ → ℝ → E) (ε s : ℝ) :
    rescaledPrimal μ x ε s = x ε (μ ε * s) := (rfl)

/-- Pointwise evaluation of `rescaledPrimal`. -/
@[simp, grind =] theorem rescaledPrimal_apply {E : Type*} (μ : ℝ → ℝ) (x : ℝ → ℝ → E)
    (ε s : ℝ) : rescaledPrimal μ x ε s = x ε (μ ε * s) := (rfl)

end Preliminaries

/-! ### Weighted `Lp` and integral bridge lemmas -/

section WeightedMeasureHelpers

private lemma isFiniteMeasure_weightedTimeMeasure (S : ℝ) :
    IsFiniteMeasure (weightedTimeMeasure S) :=
  isFiniteMeasure_withDensity_ofReal (continuousOn_id.integrableOn_Icc.hasFiniteIntegral)

private lemma ae_deriv_bound_of_lipschitzOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {K : ℝ≥0} (hLip : LipschitzOnWith K u (Ici 0)) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ‖deriv u s‖ ≤ (K : ℝ) := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun s (hs : 0 < s) ↦ norm_deriv_le_of_lipschitzOn
    (mem_of_superset (isOpen_Ioi.mem_nhds hs) fun _ hx ↦ le_of_lt hx) hLip

private lemma memLp_two_weighted_of_bound {E : Type*} [NormedAddCommGroup E] {S : ℝ}
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 S)))
    {C : ℝ} (hC : ∀ᵐ s ∂(volume.restrict (Icc 0 S)), ‖f s‖ ≤ C) :
    MemLp f 2 (weightedTimeMeasure S) := by
  have _ := isFiniteMeasure_weightedTimeMeasure S
  exact MemLp.of_bound (hf.mono_ac (withDensity_absolutelyContinuous _ _)) C
    ((withDensity_absolutelyContinuous _ _).ae_le hC)

private lemma memLp_one_weighted_of_bound {S : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 S)))
    {C : ℝ} (hC : ∀ᵐ s ∂(volume.restrict (Icc 0 S)), ‖f s‖ ≤ C) :
    MemLp f 1 (weightedTimeMeasure S) := by
  have _ := isFiniteMeasure_weightedTimeMeasure S
  exact MemLp.of_bound (hf.mono_ac (withDensity_absolutelyContinuous _ _)) C
    ((withDensity_absolutelyContinuous _ _).ae_le hC)

private lemma integrable_mul_sq_Icc_of_bound {E : Type*} [NormedAddCommGroup E] {S : ℝ}
    (hS : 0 ≤ S) {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 S)))
    {C : ℝ} (hC : ∀ᵐ s ∂(volume.restrict (Icc 0 S)), ‖f s‖ ≤ C) :
    IntegrableOn (fun s ↦ s * ‖f s‖ ^ 2) (Icc 0 S) volume := by
  refine Integrable.of_bound (measurable_id.aestronglyMeasurable.mul (hf.norm.pow 2))
    (S * max C 0 ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hC] with s hs hfs
  change |s * ‖f s‖ ^ 2| ≤ S * max C 0 ^ 2
  rw [abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg _))]
  exact mul_le_mul hs.2 (pow_le_pow_left₀ (norm_nonneg _) (hfs.trans (le_max_left _ _)) 2)
    (sq_nonneg _) hS

private lemma integrable_mul_abs_Icc_of_bound {S : ℝ} {f : ℝ → ℝ} (hS : 0 ≤ S)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 S)))
    {C : ℝ} (hC : ∀ᵐ s ∂(volume.restrict (Icc 0 S)), |f s| ≤ C) :
    IntegrableOn (fun s ↦ s * |f s|) (Icc 0 S) volume := by
  refine Integrable.of_bound (measurable_id.aestronglyMeasurable.mul hf.norm) (S * max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hC] with s hs hfs
  change ‖s * |f s|‖ ≤ S * max C 0
  rw [Real.norm_of_nonneg (mul_nonneg hs.1 (abs_nonneg _))]
  exact mul_le_mul hs.2 (hfs.trans (le_max_left _ _)) (abs_nonneg _) hS

private lemma eLpNorm_two_sq_weightedTimeMeasure_eq {E : Type*} [NormedAddCommGroup E] {S : ℝ}
    (hS : 0 ≤ S) {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 S)))
    (hint : IntegrableOn (fun s ↦ s * ‖f s‖ ^ 2) (Icc 0 S) volume) :
    eLpNorm f 2 (weightedTimeMeasure S) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..S, s * ‖f s‖ ^ 2) := by
  have hf_meas : AEStronglyMeasurable f (weightedTimeMeasure S) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf_meas
  change eLpNorm f 2 (weightedTimeMeasure S) ^ (2 : ℝ) = _ at hpow
  rw [hpow]
  change ∫⁻ s, ‖f s‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Icc 0 S)).withDensity
      (fun r ↦ ENNReal.ofReal r) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Icc 0 S))
    ENNReal.measurable_ofReal.aemeasurable ((hf.eNorm).pow_const (2 : ℝ))]
  have hcongr : (fun s ↦ (ENNReal.ofReal * fun r ↦ ‖f r‖ₑ ^ (2 : ℝ)) s) =ᵐ[
      volume.restrict (Icc 0 S)] fun s ↦ ENNReal.ofReal (s * ‖f s‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul hs.1, ← ofReal_norm]
    norm_cast
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [lintegral_congr_ae hcongr, intervalIntegral.integral_of_le hS, ← integral_Icc_eq_integral_Ioc]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact mul_nonneg hs.1 (sq_nonneg _)

private lemma eLpNorm_one_weightedTimeMeasure_eq {S : ℝ} (hS : 0 ≤ S) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 S)))
    (hint : IntegrableOn (fun s ↦ s * |f s|) (Icc 0 S) volume) :
    eLpNorm f 1 (weightedTimeMeasure S) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..S, s * |f s|) := by
  have hf_meas : AEStronglyMeasurable f (weightedTimeMeasure S) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_one_eq_lintegral_eNorm hf_meas]
  change ∫⁻ s, ‖f s‖ₑ ∂(volume.restrict (Icc 0 S)).withDensity (fun r ↦ ENNReal.ofReal r) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Icc 0 S))
    ENNReal.measurable_ofReal.aemeasurable hf.eNorm]
  have hcongr : (fun s ↦ (ENNReal.ofReal * fun r ↦ ‖f r‖ₑ) s) =ᵐ[volume.restrict (Icc 0 S)]
      fun s ↦ ENNReal.ofReal (s * |f s|) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul hs.1, Real.eNorm_eq_ofReal_abs]
  rw [lintegral_congr_ae hcongr, intervalIntegral.integral_of_le hS, ← integral_Icc_eq_integral_Ioc]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact mul_nonneg hs.1 (abs_nonneg _)

private lemma tendsto_eLpNorm_two_zero_of_integral {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {l : Filter ι} {S : ℝ} (hS : 0 ≤ S) {f : ι → ℝ → E}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) (volume.restrict (Icc 0 S)))
    (hint : ∀ᶠ i in l, IntegrableOn (fun s ↦ s * ‖f i s‖ ^ 2) (Icc 0 S) volume)
    (hlim : Tendsto (fun i ↦ ∫ s in (0 : ℝ)..S, s * ‖f i s‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) 2 (weightedTimeMeasure S)) l (𝓝 0) := by
  have hsq : Tendsto (fun i ↦ eLpNorm (f i) 2 (weightedTimeMeasure S) ^ (2 : ℝ)) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..S, s * ‖f i s‖ ^ 2)) l
        (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hf, hint] with i hfi hinti
    exact (eLpNorm_two_sq_weightedTimeMeasure_eq hS hfi hinti).symm
  have hrpow := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hrpow
  refine hrpow.congr fun i ↦ ?_
  dsimp only [Function.comp_def]
  rw [← ENNReal.rpow_mul]
  norm_num

end WeightedMeasureHelpers

/-! ### Section 3.2 general-scaling limiting theorem and Theorem 3.8 -/

section LimitingTheorem

private lemma abs_sq_sub_sq_le_am_gm (a b η : ℝ) (hη : 0 < η) :
    |a ^ 2 - b ^ 2| ≤ (1 + η⁻¹) * (a - b) ^ 2 + η * b ^ 2 := by
  have h2ab : 2 * |a - b| * |b| ≤ η⁻¹ * (a - b) ^ 2 + η * b ^ 2 := by
    have hsq : 0 ≤ ((Real.sqrt η)⁻¹ * |a - b| - Real.sqrt η * |b|) ^ 2 := sq_nonneg _
    have h1 : ((Real.sqrt η)⁻¹ * |a - b|) ^ 2 = η⁻¹ * (a - b) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hη.le, sq_abs]
    have h2 : (Real.sqrt η * |b|) ^ 2 = η * b ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hη.le, sq_abs]
    have h3 : 2 * ((Real.sqrt η)⁻¹ * |a - b|) * (Real.sqrt η * |b|) = 2 * |a - b| * |b| := by
      have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
      field_simp
    nlinarith
  have hfact : a ^ 2 - b ^ 2 = (a - b) ^ 2 + 2 * (a - b) * b := by ring
  calc |a ^ 2 - b ^ 2|
      = |(a - b) ^ 2 + 2 * (a - b) * b| := by rw [hfact]
    _ ≤ |(a - b) ^ 2| + |2 * (a - b) * b| := abs_add_le _ _
    _ = (a - b) ^ 2 + 2 * |a - b| * |b| := by
        rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_two, mul_assoc]
    _ ≤ (a - b) ^ 2 + (η⁻¹ * (a - b) ^ 2 + η * b ^ 2) := add_le_add le_rfl h2ab
    _ = (1 + η⁻¹) * (a - b) ^ 2 + η * b ^ 2 := by ring

/-- **General-scaling singular-initialization limiting theorem for mirror flows.**
Let `h ∈ Γ₀(E)` on a finite-dimensional real inner product space `E` with closed effective domain
`C = effDom h` and `effDom (fenchelConj h) = Set.univ`, let `M` be symmetric positive semidefinite
with `q ∈ LinearMap.range M` and `c : ℝ`, and let `μ : ℝ → ℝ` satisfy `μ ε → +∞` as `ε → 0⁺`.
Suppose `w_fam ε`, `x_fam ε` eventually solve `IsMirrorFlowWithPrimal h M q` with Lipschitz dual
trajectories initialized at `w₀_fam ε` such that `(μ ε)⁻¹ • w₀_fam ε → w̄₀` in
`subdiffDom (supportFun C) ∩ (ri (dom σ_C) + range M)` and eventually
`(μ ε)⁻¹ • w₀_fam ε - w̄₀ ∈ affineSpan ℝ (effDom (supportFun C))`.
Then:
1. There exists a unique Lipschitz solution `w̄` on `[0, ∞)` of `IsMirrorFlow (indicatorFun C) M q`
   with `w̄ 0 = w̄₀`.
2. For any Lipschitz solution `w̄` with `w̄ 0 = w̄₀`, any associated primal curve `x̄`, and any
   `S > 0`:
   - `(a)` `rescaledDual μ w_fam` converges uniformly to `w̄` on `[0, S]`;
   - `(b1)` `gradQuadLoss M q (rescaledPrimal μ x_fam ε ·)` belongs to
     `L²([0, S], E, s ds)` eventually and converges to `gradQuadLoss M q (x̄ ·)` in
     `L²([0, S], E, s ds)` (both via `eLpNorm` and via `∫ s in 0..S, s * ‖·‖²`);
   - `(b2)` `quadLoss M q c (rescaledPrimal μ x_fam ε ·)` belongs to
     `L¹([0, S], ℝ, s ds)` eventually and converges to `quadLoss M q c (x̄ ·)` in
     `L¹([0, S], ℝ, s ds)` (both via `eLpNorm` and via `∫ s in 0..S, s * |·|`), with
     `x̄ s ∈ argminSet (subdiff (supportFun C) (w̄ s)) (quadLoss M q c)` for a.e. `s ∈ [0, S]`;
   - `(c)` any essential pointwise accumulation point `ȳ` along a sequence `ε_seq k → 0⁺` satisfies
     `ȳ s ∈ argminSet (subdiff (supportFun C) (w̄ s)) (quadLoss M q c)` for a.e. `s ∈ [0, S]`. -/
theorem limiting_mirrorFlow_of_scaling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → EReal} (hh : IsGammaZero h)
    (hC_closed : IsClosed (effDom h)) (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ)
    {μ : ℝ → ℝ} (hμ : Tendsto μ (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w_fam x_fam : ℝ → ℝ → E}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal h M q (w_fam ε) (x_fam ε))
    {wBar₀ : E} (hw_lim : Tendsto (fun ε ↦ (μ ε)⁻¹ • w₀_fam ε) (𝓝[>] (0 : ℝ)) (𝓝 wBar₀))
    (hwBar₀ : wBar₀ ∈ subdiffDom (supportFun (effDom h)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E)))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (μ ε)⁻¹ • w₀_fam ε - wBar₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    (∃ (wBar : ℝ → E) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (effDom h)) M q wBar ∧
        ∀ (wBar' : ℝ → E) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (effDom h)) M q wBar' → wBar' 0 = wBar₀ →
            EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → E} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (effDom h)) M q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s)) 2
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ gradQuadLoss M q (xBar s)) 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)) 2
            (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ quadLoss M q c (rescaledPrimal μ x_fam ε s)) 1
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ quadLoss M q c (xBar s)) 1 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)) 1
            (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          xBar s ∈ argminSet (subdiff (supportFun (effDom h)) (wBar s)) (quadLoss M q c) ∧
          (subdiff (supportFun (effDom h)) (wBar s)).Nonempty ∧
          BddBelow (quadLoss M q c '' subdiff (supportFun (effDom h)) (wBar s)) ∧
          quadLoss M q c (xBar s) =
            sInf (quadLoss M q c '' subdiff (supportFun (effDom h)) (wBar s))) ∧
        (∀ {yBar : ℝ → E} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal μ x_fam (ε_seq k) s) atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet (subdiff (supportFun (effDom h)) (wBar s)) (quadLoss M q c)) := by
  classical
  set C : Set E := effDom h
  have hC_ne : C.Nonempty := hh.effDom_nonempty
  have hC_conv : Convex ℝ C := hh.convex_effDom
  have hind_gamma : IsGammaZero (indicatorFun C) :=
    isGammaZero_indicatorFun hC_ne hC_conv hC_closed
  have hind_conj : fenchelConj (indicatorFun C) = supportFun C := fenchelConj_indicatorFun C
  have hwBar₀_ind : wBar₀ ∈ subdiffDom (fenchelConj (indicatorFun C)) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj (indicatorFun C))) +
        (LinearMap.range M : Set E)) := by
    simpa only [hind_conj] using hwBar₀
  refine ⟨?_, ?_⟩
  · obtain ⟨w₀_ex, K₀_ex, hLip₀_ex, hw₀0_ex, hflow₀_ex, _, huniq₀_ex⟩ :=
      existence_uniqueness_mirrorFlow hind_gamma hM hq hwBar₀_ind
    exact ⟨w₀_ex, K₀_ex, hLip₀_ex, hw₀0_ex, hflow₀_ex, huniq₀_ex⟩
  intro wBar xBar K_bar hLip_bar hwBar0 hxBar S hS
  let w₀_bar_fam : ℝ → E := fun ε ↦ (μ ε)⁻¹ • w₀_fam ε
  have hμ_pos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ ε := hμ.eventually_gt_atTop 0
  have hmosco :
      TendstoMoscoNhdsGT (fun ε ↦ mirrorReducedPotential (hScaled μ h ε) M q (w₀_bar_fam ε))
        (mirrorReducedPotential (indicatorFun C) M q wBar₀) :=
    tendstoMoscoNhdsGT_mirrorReducedPotential hh hC_closed hdom_conj hM q hμ hw_lim hwBar₀.2 haff
  have hP_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < μ ε ∧ (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal h M q (w_fam ε) (x_fam ε) :=
    hμ_pos_ev.and hflow_fam
  let P : ℝ → Prop := fun ε ↦
    0 < μ ε ∧ (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
      IsMirrorFlowWithPrimal h M q (w_fam ε) (x_fam ε)
  let φ_bar : E → EReal := mirrorReducedPotential (indicatorFun C) M q wBar₀
  have hφ_bar : IsGammaZero φ_bar := isGammaZero_mirrorReducedPotential hind_gamma hM q hwBar₀_ind.2
  have hwBar_flow : IsMirrorFlow (indicatorFun C) M q wBar :=
    (isMirrorFlow_def _ _ _ _).2 ⟨xBar, hxBar⟩
  have hu_eq_bar : ∀ t ≥ (0 : ℝ), wBar t - wBar₀ ∈ LinearMap.range M :=
    hwBar0 ▸ mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip_bar hwBar_flow
  let u_bar : ℝ → E := fun s ↦ psdPinverseSqrt M (wBar s - wBar₀)
  have hu_bar_flow : IsSubgradientFlow φ_bar u_bar := by
    have hred := (equivalences_mirrorFlow_of_mem_range hind_gamma hM hq
      (hwBar0.symm ▸ hwBar₀_ind.2) (hwBar0.symm ▸ hu_eq_bar)).2.1
      ((isMirrorFlow_iff_isPreconditionedDualFlow hind_gamma hM hq wBar).1 hwBar_flow)
    rwa [isReducedSubgradientDualFlow_def, hwBar0] at hred
  let L₁ : E →L[ℝ] E := (psdPinverseSqrt M).toContinuousLinearMap
  let L₂ : E →L[ℝ] E := (psdSqrt M).toContinuousLinearMap
  have hu_bar_lip : LipschitzOnWith (‖L₁‖₊ * K_bar) u_bar (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [dist_eq_norm,
        show u_bar s - u_bar t = L₁ (wBar s - wBar t) by simp [u_bar, L₁, ← map_sub]]
      exact (L₁.le_opNorm _).trans (by simpa [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc]
        using mul_le_mul_of_nonneg_left (hLip_bar.dist_le_mul s hs t ht) (norm_nonneg L₁))
  have hu_bar0 : u_bar 0 = 0 := by simp [u_bar, hwBar0]
  have hu_bar_sub0 : (TauCeti.subdifferential (innerₗ E) φ_bar 0).Nonempty := by
    rw [← subdiff_def, subdiff_mirrorReducedPotential hind_gamma hM q hwBar₀_ind.2 0, map_zero,
      add_zero, hind_conj]
    exact (mem_subdiffDom_iff.1 hwBar₀.1).image _
  let F_p : ℝ → E → EReal := fun ε ↦
    if P ε then mirrorReducedPotential (hScaled μ h ε) M q (w₀_bar_fam ε) else φ_bar
  let u_p : ℝ → ℝ → E := fun ε ↦
    if P ε then (fun s ↦ psdPinverseSqrt M (rescaledDual μ w_fam ε s - w₀_bar_fam ε)) else u_bar
  have hF_p_congr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      F_p ε = mirrorReducedPotential (hScaled μ h ε) M q (w₀_bar_fam ε) :=
    hP_ev.mono fun ε hε ↦ by
      dsimp only [F_p]; split_ifs with hP
      · rfl
      · exact False.elim (hP hε)
  have hF_p_mosco : TendstoMoscoNhdsGT F_p φ_bar :=
    (TendstoMoscoNhdsGT.congr_eventually hF_p_congr).2 hmosco
  have hF_p_gamma : ∀ ε : ℝ, IsGammaZero (F_p ε) := fun ε ↦ by
    dsimp only [F_p]; split_ifs with hε
    · have hh_sc := isGammaZero_hScaled hh hε.1
      exact isGammaZero_mirrorReducedPotential hh_sc hM q
        (mem_mirrorFlow_init_of_effDom_eq_univ hh_sc
          (effDom_fenchelConj_hScaled_eq_univ hdom_conj hε.1) M (w₀_bar_fam ε)).2
    · exact hφ_bar
  have hu₀_p_sub : ∀ ε : ℝ, (TauCeti.subdifferential (innerₗ E) (F_p ε) 0).Nonempty := fun ε ↦ by
    dsimp only [F_p]; split_ifs with hε
    · have hh_sc := isGammaZero_hScaled hh hε.1
      have hinit := mem_mirrorFlow_init_of_effDom_eq_univ hh_sc
        (effDom_fenchelConj_hScaled_eq_univ hdom_conj hε.1) M (w₀_bar_fam ε)
      rw [← subdiff_def, subdiff_mirrorReducedPotential hh_sc hM q hinit.2 0, map_zero, add_zero]
      exact (mem_subdiffDom_iff.1 hinit.1).image _
    · exact hu_bar_sub0
  have hu_p_lip : ∀ ε : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (u_p ε) (Ici 0) := fun ε ↦ by
    dsimp only [u_p]; split_ifs with hε
    · obtain ⟨⟨K_ε, hLip_ε⟩, -, -⟩ := hε.2
      refine ⟨‖L₁‖₊ * K_ε, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
      have hdist_w : dist (rescaledDual μ w_fam ε s) (rescaledDual μ w_fam ε t) ≤
          (K_ε : ℝ) * dist s t := by
        simp only [rescaledDual_apply, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hε.1.le)]
        have hw_d := hLip_ε.dist_le_mul (μ ε * s) (mul_nonneg hε.1.le hs)
          (μ ε * t) (mul_nonneg hε.1.le ht)
        rw [dist_eq_norm, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε.1, ← Real.dist_eq] at hw_d
        have hne : μ ε ≠ 0 := hε.1.ne'
        calc (μ ε)⁻¹ * ‖w_fam ε (μ ε * s) - w_fam ε (μ ε * t)‖
            ≤ (μ ε)⁻¹ * ((K_ε : ℝ) * (μ ε * dist s t)) :=
              mul_le_mul_of_nonneg_left hw_d (inv_nonneg.2 hε.1.le)
          _ = (K_ε : ℝ) * dist s t := by field_simp [hne]
      rw [dist_eq_norm, show psdPinverseSqrt M (rescaledDual μ w_fam ε s - w₀_bar_fam ε) -
          psdPinverseSqrt M (rescaledDual μ w_fam ε t - w₀_bar_fam ε) =
          L₁ (rescaledDual μ w_fam ε s - rescaledDual μ w_fam ε t) by simp [L₁, ← map_sub]]
      exact (L₁.le_opNorm _).trans (by
        simpa [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc] using
          mul_le_mul_of_nonneg_left hdist_w (norm_nonneg L₁))
    · exact ⟨‖L₁‖₊ * K_bar, hu_bar_lip⟩
  have hw_res_lip : ∀ {ε : ℝ}, P ε →
      ∃ K : ℝ≥0, LipschitzOnWith K (rescaledDual μ w_fam ε) (Ici 0) := fun {ε} hε ↦ by
    obtain ⟨⟨K_ε, hLip_ε⟩, -, -⟩ := hε.2
    refine ⟨K_ε, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
    simp only [rescaledDual_apply, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hε.1.le)]
    have hw_d := hLip_ε.dist_le_mul (μ ε * s) (mul_nonneg hε.1.le hs)
      (μ ε * t) (mul_nonneg hε.1.le ht)
    rw [dist_eq_norm, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε.1, ← Real.dist_eq] at hw_d
    have hne : μ ε ≠ 0 := hε.1.ne'
    calc (μ ε)⁻¹ * ‖w_fam ε (μ ε * s) - w_fam ε (μ ε * t)‖
        ≤ (μ ε)⁻¹ * ((K_ε : ℝ) * (μ ε * dist s t)) :=
          mul_le_mul_of_nonneg_left hw_d (inv_nonneg.2 hε.1.le)
      _ = (K_ε : ℝ) * dist s t := by field_simp [hne]
  have hw_res_flow : ∀ {ε : ℝ}, P ε →
      IsMirrorFlowWithPrimal (hScaled μ h ε) M q (rescaledDual μ w_fam ε)
        (rescaledPrimal μ x_fam ε) := fun {ε} hε ↦ by
    have hsc : hScaled μ h ε = fun y ↦ (((μ ε)⁻¹ : ℝ) : EReal) * h y := by
      ext y; simp [hScaled_apply, one_div]
    rw [hsc]
    exact hε.2.2.2.rescale hε.1
  have hw_res_range : ∀ {ε : ℝ}, P ε → ∀ s ≥ (0 : ℝ),
      rescaledDual μ w_fam ε s - w₀_bar_fam ε ∈ LinearMap.range M := fun {ε} hε ↦ by
    obtain ⟨K_ε, hLip_res⟩ := hw_res_lip hε
    have hw0_res : rescaledDual μ w_fam ε 0 = w₀_bar_fam ε := by
      simp [rescaledDual_apply, w₀_bar_fam, hε.2.2.1]
    rw [← hw0_res]
    have hmf : IsMirrorFlow (hScaled μ h ε) M q (rescaledDual μ w_fam ε) :=
      (isMirrorFlow_def _ _ _ _).2 ⟨_, hw_res_flow hε⟩
    exact mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip_res hmf
  have hu_p_flow : ∀ ε : ℝ, IsSubgradientFlow (F_p ε) (u_p ε) := fun ε ↦ by
    dsimp only [F_p, u_p]; split_ifs with hε
    · have hh_sc := isGammaZero_hScaled hh hε.1
      have hinit := mem_mirrorFlow_init_of_effDom_eq_univ hh_sc
        (effDom_fenchelConj_hScaled_eq_univ hdom_conj hε.1) M (w₀_bar_fam ε)
      have hw0_res : rescaledDual μ w_fam ε 0 = w₀_bar_fam ε := by
        simp [rescaledDual_apply, w₀_bar_fam, hε.2.2.1]
      have hmf : IsMirrorFlow (hScaled μ h ε) M q (rescaledDual μ w_fam ε) :=
        (isMirrorFlow_def _ _ _ _).2 ⟨_, hw_res_flow hε⟩
      have hred := (equivalences_mirrorFlow_of_mem_range hh_sc hM hq
        (hw0_res.symm ▸ hinit.2) (hw0_res.symm ▸ hw_res_range hε)).2.1
        ((isMirrorFlow_iff_isPreconditionedDualFlow hh_sc hM hq _).1 hmf)
      rwa [isReducedSubgradientDualFlow_def, hw0_res] at hred
    · exact hu_bar_flow
  have hu_p_0 : ∀ ε : ℝ, u_p ε 0 = 0 := fun ε ↦ by
    dsimp only [u_p]; split_ifs with hε
    · simp [rescaledDual_apply, w₀_bar_fam, hε.2.2.1]
    · exact hu_bar0
  have hevol := tendstoMoscoNhdsGT_subgradientFlow_convergence hF_p_mosco
    (fun ε _ ↦ (hF_p_gamma ε).isProper) hφ_bar.isProper
    (fun ε _ ↦ (hF_p_gamma ε).convex_epigraph) hφ_bar.convex_epigraph
    (fun ε _ ↦ (hF_p_gamma ε).lowerSemicontinuous) hφ_bar.lowerSemicontinuous
    (K_fam := fun ε ↦ (hu_p_lip ε).choose)
    (fun ε _ ↦ (hu_p_lip ε).choose_spec) hu_bar_lip
    (fun ε _ ↦ hu_p_flow ε) hu_bar_flow
    (fun ε _ ↦ hu₀_p_sub ε) hu_bar_sub0
    (fun ε _ ↦ hu_p_0 ε) hu_bar0 tendsto_const_nhds hS.le
  obtain ⟨hu_unif, hdu_int_lim, _⟩ := hevol
  have hae_grad_bar : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      deriv u_bar s = -psdPinverseSqrt M (gradQuadLoss M q (xBar s)) ∧
        gradQuadLoss M q (xBar s) = -psdSqrt M (deriv u_bar s) := by
    rw [isMirrorFlowWithPrimal_iff_ae_Ioi] at hxBar
    filter_upwards [hxBar] with s ⟨hdw, hdw_eq, _⟩
    have hdu : HasDerivAt u_bar (psdPinverseSqrt M (deriv wBar s)) s := by
      simpa only [u_bar, Function.comp_def, L₁, LinearMap.coe_toContinuousLinearMap'] using
        L₁.hasFDerivAt.comp_hasDerivAt s (hdw.hasDerivAt.sub_const wBar₀)
    have h1 : deriv u_bar s = -psdPinverseSqrt M (gradQuadLoss M q (xBar s)) := by
      rw [hdu.deriv, hdw_eq, map_neg]
    have h2 : gradQuadLoss M q (xBar s) = -psdSqrt M (deriv u_bar s) := by
      rw [h1, map_neg, psdSqrt_psdPinverseSqrt_gradQuadLoss hM hq (xBar s), neg_neg]
    exact ⟨h1, h2⟩
  have hae_grad_fam : ∀ {ε : ℝ}, P ε → ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      deriv (u_p ε) s = -psdPinverseSqrt M (gradQuadLoss M q (rescaledPrimal μ x_fam ε s)) ∧
        gradQuadLoss M q (rescaledPrimal μ x_fam ε s) = -psdSqrt M (deriv (u_p ε) s) := by
    intro ε hε
    have hfl := hw_res_flow hε
    rw [isMirrorFlowWithPrimal_iff_ae_Ioi] at hfl
    filter_upwards [hfl] with s ⟨hdw, hdw_eq, _⟩
    have hu_eq : u_p ε = fun r ↦ psdPinverseSqrt M (rescaledDual μ w_fam ε r - w₀_bar_fam ε) := by
      dsimp only [u_p]; split_ifs; rfl
    have hdu : HasDerivAt (u_p ε) (psdPinverseSqrt M (deriv (rescaledDual μ w_fam ε) s)) s := by
      rw [hu_eq]
      simpa only [Function.comp_def, L₁, LinearMap.coe_toContinuousLinearMap'] using
        L₁.hasFDerivAt.comp_hasDerivAt s (hdw.hasDerivAt.sub_const (w₀_bar_fam ε))
    have h1 : deriv (u_p ε) s =
        -psdPinverseSqrt M (gradQuadLoss M q (rescaledPrimal μ x_fam ε s)) := by
      rw [hdu.deriv, hdw_eq, map_neg]
    have h2 : gradQuadLoss M q (rescaledPrimal μ x_fam ε s) = -psdSqrt M (deriv (u_p ε) s) := by
      rw [h1, map_neg, psdSqrt_psdPinverseSqrt_gradQuadLoss hM hq _, neg_neg]
    exact ⟨h1, h2⟩
  -- (a) Uniform convergence of rescaledDual μ w_fam to wBar on Icc 0 S
  have hpart_a : TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) := by
    have h1 : TendstoUniformlyOn (fun ε s ↦ w₀_bar_fam ε + psdSqrt M (u_p ε s))
        (fun s ↦ wBar₀ + psdSqrt M (u_bar s)) (𝓝[>] (0 : ℝ)) (Icc 0 S) := by
      rw [Metric.tendstoUniformlyOn_iff] at hu_unif ⊢
      intro δ hδ
      set B : ℝ := max ‖L₂‖ 1
      have hB_pos : 0 < B := by positivity
      have hw0_ev := Metric.tendsto_nhds.1 hw_lim (δ / 2) (half_pos hδ)
      have hu_ev := hu_unif (δ / (2 * B)) (by positivity)
      filter_upwards [hw0_ev, hu_ev] with ε hε0 hεu s hs
      have hdist_u : ‖u_bar s - u_p ε s‖ < δ / (2 * B) := by
        simpa only [dist_eq_norm] using hεu s hs
      have hdist_L : ‖psdSqrt M (u_bar s) - psdSqrt M (u_p ε s)‖ ≤ ‖L₂‖ * ‖u_bar s - u_p ε s‖ := by
        rw [show psdSqrt M (u_bar s) - psdSqrt M (u_p ε s) = L₂ (u_bar s - u_p ε s) by
          simp [L₂, ← map_sub]]
        exact L₂.le_opNorm _
      have hdist_0 : ‖wBar₀ - w₀_bar_fam ε‖ < δ / 2 := by
        simpa only [dist_comm, dist_eq_norm] using hε0
      have htri : dist (wBar₀ + psdSqrt M (u_bar s)) (w₀_bar_fam ε + psdSqrt M (u_p ε s)) ≤
          ‖wBar₀ - w₀_bar_fam ε‖ + ‖psdSqrt M (u_bar s) - psdSqrt M (u_p ε s)‖ := by
        rw [dist_eq_norm,
          show (wBar₀ + psdSqrt M (u_bar s)) - (w₀_bar_fam ε + psdSqrt M (u_p ε s)) =
            (wBar₀ - w₀_bar_fam ε) + (psdSqrt M (u_bar s) - psdSqrt M (u_p ε s)) by abel]
        exact norm_add_le _ _
      have hL_lt : ‖L₂‖ * ‖u_bar s - u_p ε s‖ < δ / 2 := by
        have h1 : ‖L₂‖ * ‖u_bar s - u_p ε s‖ ≤ B * ‖u_bar s - u_p ε s‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        have h2 : B * ‖u_bar s - u_p ε s‖ < B * (δ / (2 * B)) :=
          mul_lt_mul_of_pos_left hdist_u hB_pos
        have h3 : B * (δ / (2 * B)) = δ / 2 := by
          have hBne : B ≠ 0 := hB_pos.ne'
          field_simp
        linarith
      linarith
    have hrec_bar : EqOn (fun s ↦ wBar₀ + psdSqrt M (u_bar s)) wBar (Icc 0 S) := fun s hs ↦ by
      dsimp only [u_bar]
      rw [psdSqrt_psdPinverseSqrt_eq_of_mem_range hM (hu_eq_bar s hs.1), add_sub_cancel]
    refine (h1.congr_right hrec_bar).congr ?_
    filter_upwards [hP_ev] with ε hε s hs
    have hu_eq : u_p ε s = psdPinverseSqrt M (rescaledDual μ w_fam ε s - w₀_bar_fam ε) := by
      dsimp only [u_p]; split_ifs with hP
      · rfl
      · exact False.elim (hP hε)
    change w₀_bar_fam ε + psdSqrt M (u_p ε s) = rescaledDual μ w_fam ε s
    rw [hu_eq, psdSqrt_psdPinverseSqrt_eq_of_mem_range hM (hw_res_range hε s hs.1), add_sub_cancel]
  -- (b1) Weighted L2 gradient convergence
  have hgrad_bar_meas : AEStronglyMeasurable (fun s ↦ gradQuadLoss M q (xBar s))
      (volume.restrict (Icc 0 S)) := by
    have hae : (fun s ↦ -psdSqrt M (deriv u_bar s)) =ᵐ[volume.restrict (Icc 0 S)]
        fun s ↦ gradQuadLoss M q (xBar s) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hae_grad_bar] with
        s ⟨_, hs⟩
      exact hs.symm
    exact (L₂.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_deriv u_bar _)).neg.congr hae
  have hgrad_bar_bnd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
      ‖gradQuadLoss M q (xBar s)‖ ≤ C := by
    refine ⟨‖L₂‖ * (‖L₁‖₊ * K_bar : ℝ), by positivity, ?_⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hae_grad_bar,
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
        (ae_deriv_bound_of_lipschitzOn hu_bar_lip)] with s ⟨_, hs⟩ hbd
    rw [hs, norm_neg]
    exact (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbd (norm_nonneg L₂))
  obtain ⟨C_bar, hC_bar_nn, hgrad_bar_le⟩ := hgrad_bar_bnd
  have hgrad_bar_memLp : MemLp (fun s ↦ gradQuadLoss M q (xBar s)) 2 (weightedTimeMeasure S) :=
    memLp_two_weighted_of_bound hgrad_bar_meas hgrad_bar_le
  have hgrad_fam_meas : ∀ {ε : ℝ}, P ε →
      AEStronglyMeasurable (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s))
        (volume.restrict (Icc 0 S)) := fun {ε} hε ↦ by
    have hae : (fun s ↦ -psdSqrt M (deriv (u_p ε) s)) =ᵐ[volume.restrict (Icc 0 S)]
        fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun _ hx ↦ hx.1) (hae_grad_fam hε)] with s ⟨_, hs⟩
      exact hs.symm
    exact (L₂.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_deriv (u_p ε) _)).neg.congr hae
  have hgrad_fam_memLp : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MemLp (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s)) 2 (weightedTimeMeasure S) := by
    filter_upwards [hP_ev] with ε hε
    refine memLp_two_weighted_of_bound (C := ‖L₂‖ * ((hu_p_lip ε).choose : ℝ))
      (hgrad_fam_meas hε) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) (hae_grad_fam hε),
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
        (ae_deriv_bound_of_lipschitzOn (hu_p_lip ε).choose_spec)] with s ⟨_, hs⟩ hbd
    rw [hs, norm_neg]
    exact (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbd (norm_nonneg L₂))
  have hgrad_diff_int : Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
      s * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : ∀ {ε : ℝ}, P ε →
        ∫ s in (0 : ℝ)..S,
          s * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ ^ 2 ≤
          ‖L₂‖ ^ 2 * ∫ s in (0 : ℝ)..S, s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2 := by
      intro ε hε
      have hii1 : IntervalIntegrable (fun s ↦
          s * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ ^ 2)
          volume 0 S := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.le]
        have hm := (hgrad_fam_meas hε).sub hgrad_bar_meas
        have hb : ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
            ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ ≤
              ‖L₂‖ * ((hu_p_lip ε).choose : ℝ) + C_bar := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          have hb_fam : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
              ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s)‖ ≤
                ‖L₂‖ * ((hu_p_lip ε).choose : ℝ) := by
            filter_upwards [hae_grad_fam hε,
              ae_deriv_bound_of_lipschitzOn (hu_p_lip ε).choose_spec] with s ⟨_, hs⟩ hbd
            rw [hs, norm_neg]
            exact (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbd (norm_nonneg L₂))
          have hb_bar := hgrad_bar_le
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hb_bar
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (fun _ hx ↦ hx.1) hb_fam, hb_bar] with s hs1 hs2
          exact (norm_sub_le _ _).trans (add_le_add hs1 hs2)
        exact integrable_mul_sq_Icc_of_bound hS.le hm hb
      have hii2 : IntervalIntegrable
          (fun s ↦ ‖L₂‖ ^ 2 * (s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2)) volume 0 S := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.le]
        have hm := (aestronglyMeasurable_deriv (u_p ε) (volume.restrict (Icc 0 S))).sub
          (aestronglyMeasurable_deriv u_bar (volume.restrict (Icc 0 S)))
        have hb : ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
            ‖deriv (u_p ε) s - deriv u_bar s‖ ≤
              ((hu_p_lip ε).choose : ℝ) + (‖L₁‖₊ * K_bar : ℝ) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
              (ae_deriv_bound_of_lipschitzOn (hu_p_lip ε).choose_spec),
            ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
              (ae_deriv_bound_of_lipschitzOn hu_bar_lip)] with s h1 h2
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        exact (integrable_mul_sq_Icc_of_bound hS.le hm hb).const_mul (‖L₂‖ ^ 2)
      have hae_le : (fun s ↦ s * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) -
            gradQuadLoss M q (xBar s)‖ ^ 2) ≤ᵐ[volume.restrict (Icc 0 S)]
          fun s ↦ ‖L₂‖ ^ 2 * (s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) (hae_grad_fam hε),
          ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hae_grad_bar,
          ae_restrict_mem measurableSet_Ioo] with s ⟨_, hs1⟩ ⟨_, hs2⟩ hs_mem
        rw [hs1, hs2, show -psdSqrt M (deriv (u_p ε) s) - -psdSqrt M (deriv u_bar s) =
          -(L₂ (deriv (u_p ε) s - deriv u_bar s)) by simp [L₂, map_sub]; abel, norm_neg]
        have hle := pow_le_pow_left₀ (norm_nonneg _)
          (L₂.le_opNorm (deriv (u_p ε) s - deriv u_bar s)) 2
        rw [mul_pow] at hle
        nlinarith [hs_mem.1]
      exact (intervalIntegral.integral_mono_ae_restrict hS.le hii1 hii2 hae_le).trans_eq
        (intervalIntegral.integral_const_mul _ _)
    refine squeeze_zero' ?_ ?_ (by simpa using hdu_int_lim.const_mul (‖L₂‖ ^ 2))
    · exact Eventually.of_forall fun ε ↦
        intervalIntegral.integral_nonneg hS.le fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
    · exact hP_ev.mono fun ε hε ↦ hbound hε
  have hgrad_diff_meas_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s))
        (volume.restrict (Icc 0 S)) :=
    hP_ev.mono fun ε hε ↦ (hgrad_fam_meas hε).sub hgrad_bar_meas
  have hgrad_diff_int_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun s ↦
          s * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ ^ 2)
        (Icc 0 S) volume := by
    filter_upwards [hP_ev] with ε hε
    refine integrable_mul_sq_Icc_of_bound hS.le ((hgrad_fam_meas hε).sub hgrad_bar_meas)
      (C := ‖L₂‖ * ((hu_p_lip ε).choose : ℝ) + C_bar) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hb_bar := hgrad_bar_le
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hb_bar
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun _ hx ↦ hx.1) (hae_grad_fam hε),
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
        (ae_deriv_bound_of_lipschitzOn (hu_p_lip ε).choose_spec), hb_bar] with s ⟨_, hs1⟩ hbd hs2
    have hn1 : ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s)‖ ≤
        ‖L₂‖ * ((hu_p_lip ε).choose : ℝ) := by
      rw [hs1, norm_neg]
      exact (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbd (norm_nonneg L₂))
    exact (norm_sub_le _ _).trans (add_le_add hn1 hs2)
  have hgrad_diff_eLpNorm : Tendsto (fun ε ↦ eLpNorm
      (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)) 2
      (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eLpNorm_two_zero_of_integral hS.le hgrad_diff_meas_ev hgrad_diff_int_ev hgrad_diff_int
  -- (b2) Weighted L1 loss convergence and variational minimum
  have hae_argmin_bar : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
      xBar s ∈ argminSet (subdiff (supportFun C) (wBar s)) (quadLoss M q c) ∧
      ((subdiff (supportFun C) (wBar s)).Nonempty ∧
        BddBelow (quadLoss M q c '' subdiff (supportFun C) (wBar s)) ∧
        quadLoss M q c (xBar s) = sInf (quadLoss M q c '' subdiff (supportFun C) (wBar s))) ∧
      ‖deriv u_bar s‖ ^ 2 = 2 * quadLoss M q c (xBar s) - 2 * c + ⟪q, psdPinverse M q⟫_ℝ := by
    have hpr := primal_argmin_of_mirrorFlow hind_gamma hM hq c hwBar₀_ind hLip_bar hwBar0 hxBar
    simp only [hind_conj] at hpr
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hpr
  have hae_loss_bar : ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
      quadLoss M q c (xBar s) =
        (1 / 2 : ℝ) * ‖deriv u_bar s‖ ^ 2 + c - (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ :=
    hae_argmin_bar.mono fun s ⟨_, _, hs⟩ ↦ by linarith
  have hae_loss_fam : ∀ {ε : ℝ}, P ε → ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
      quadLoss M q c (rescaledPrimal μ x_fam ε s) =
        (1 / 2 : ℝ) * ‖deriv (u_p ε) s‖ ^ 2 + c - (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ := by
    intro ε hε
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
      (hae_grad_fam hε)] with s ⟨hs1, _⟩
    rw [quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hM hq c _, ← norm_neg, ← hs1]
  have hloss_bar_meas : AEStronglyMeasurable (fun s ↦ quadLoss M q c (xBar s))
      (volume.restrict (Icc 0 S)) := by
    have hrep : (fun s ↦ (1 / 2 : ℝ) * ‖deriv u_bar s‖ ^ 2 + c -
          (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ) =ᵐ[volume.restrict (Icc 0 S)]
        fun s ↦ quadLoss M q c (xBar s) := hae_loss_bar.mono fun s hs ↦ hs.symm
    exact (((((aestronglyMeasurable_deriv u_bar _).norm.pow 2).const_mul (1 / 2 : ℝ)).add
      aestronglyMeasurable_const).sub aestronglyMeasurable_const).congr hrep
  have hloss_bar_bnd : ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
      |quadLoss M q c (xBar s)| ≤
        (1 / 2 : ℝ) * (‖L₁‖₊ * K_bar : ℝ) ^ 2 + |c| + (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ| := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hae_l := hae_loss_bar
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_l
    filter_upwards [hae_l, ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
      (ae_deriv_bound_of_lipschitzOn hu_bar_lip)] with s hs1 hbd
    rw [hs1]
    have h1 : |(1 / 2 : ℝ) * ‖deriv u_bar s‖ ^ 2| ≤ (1 / 2 : ℝ) * (‖L₁‖₊ * K_bar : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (by positivity)
    have h2 : |(1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ| = (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    calc |(1 / 2 : ℝ) * ‖deriv u_bar s‖ ^ 2 + c - (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ|
        ≤ |(1 / 2 : ℝ) * ‖deriv u_bar s‖ ^ 2 + c| + |(1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ| :=
          abs_sub _ _
      _ ≤ |(1 / 2 : ℝ) * ‖deriv u_bar s‖ ^ 2| + |c| +
            |(1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 / 2 : ℝ) * (‖L₁‖₊ * K_bar : ℝ) ^ 2 + |c| +
            (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ| := by linarith
  have hloss_bar_memLp : MemLp (fun s ↦ quadLoss M q c (xBar s)) 1 (weightedTimeMeasure S) :=
    memLp_one_weighted_of_bound hloss_bar_meas hloss_bar_bnd
  have hloss_fam_meas : ∀ {ε : ℝ}, P ε →
      AEStronglyMeasurable (fun s ↦ quadLoss M q c (rescaledPrimal μ x_fam ε s))
        (volume.restrict (Icc 0 S)) := fun {ε} hε ↦ by
    have hrep : (fun s ↦ (1 / 2 : ℝ) * ‖deriv (u_p ε) s‖ ^ 2 + c -
          (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ) =ᵐ[volume.restrict (Icc 0 S)]
        fun s ↦ quadLoss M q c (rescaledPrimal μ x_fam ε s) :=
      (hae_loss_fam hε).mono fun s hs ↦ hs.symm
    exact (((((aestronglyMeasurable_deriv (u_p ε) _).norm.pow 2).const_mul (1 / 2 : ℝ)).add
      aestronglyMeasurable_const).sub aestronglyMeasurable_const).congr hrep
  have hloss_fam_bnd : ∀ {ε : ℝ}, P ε → ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
      |quadLoss M q c (rescaledPrimal μ x_fam ε s)| ≤
        (1 / 2 : ℝ) * ((hu_p_lip ε).choose : ℝ) ^ 2 + |c| +
          (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ| := by
    intro ε hε
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hae_l := hae_loss_fam hε
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_l
    filter_upwards [hae_l, ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
      (ae_deriv_bound_of_lipschitzOn (hu_p_lip ε).choose_spec)] with s hs1 hbd
    rw [hs1]
    have h1 : |(1 / 2 : ℝ) * ‖deriv (u_p ε) s‖ ^ 2| ≤
        (1 / 2 : ℝ) * ((hu_p_lip ε).choose : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (by positivity)
    have h2 : |(1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ| = (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    calc |(1 / 2 : ℝ) * ‖deriv (u_p ε) s‖ ^ 2 + c - (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ|
        ≤ |(1 / 2 : ℝ) * ‖deriv (u_p ε) s‖ ^ 2 + c| + |(1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ| :=
          abs_sub _ _
      _ ≤ |(1 / 2 : ℝ) * ‖deriv (u_p ε) s‖ ^ 2| + |c| +
            |(1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 / 2 : ℝ) * ((hu_p_lip ε).choose : ℝ) ^ 2 + |c| +
            (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ| := by linarith
  have hloss_fam_memLp : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MemLp (fun s ↦ quadLoss M q c (rescaledPrimal μ x_fam ε s)) 1 (weightedTimeMeasure S) := by
    filter_upwards [hP_ev] with ε hε
    exact memLp_one_weighted_of_bound (hloss_fam_meas hε) (hloss_fam_bnd hε)
  have hloss_diff_int_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn
        (fun s ↦ s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)|)
        (Icc 0 S) volume := by
    filter_upwards [hP_ev] with ε hε
    refine integrable_mul_abs_Icc_of_bound hS.le ((hloss_fam_meas hε).sub hloss_bar_meas)
      (C := ((1 / 2 : ℝ) * ((hu_p_lip ε).choose : ℝ) ^ 2 + |c| +
        (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ|) +
        ((1 / 2 : ℝ) * (‖L₁‖₊ * K_bar : ℝ) ^ 2 + |c| +
        (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ|)) ?_
    filter_upwards [hloss_fam_bnd hε, hloss_bar_bnd] with s hs1 hs2
    exact (abs_sub _ _).trans (add_le_add hs1 hs2)
  have hloss_diff_int : Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
      s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdu_bar_int : IntegrableOn (fun s ↦ s * ‖deriv u_bar s‖ ^ 2) (Icc 0 S) volume := by
      refine integrable_mul_sq_Icc_of_bound hS.le (aestronglyMeasurable_deriv u_bar _)
        (C := (‖L₁‖₊ * K_bar : ℝ)) ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
        (ae_deriv_bound_of_lipschitzOn hu_bar_lip)
    set I_bar : ℝ := ∫ s in (0 : ℝ)..S, s * ‖deriv u_bar s‖ ^ 2
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hI_bar_nn : 0 ≤ I_bar :=
      intervalIntegral.integral_nonneg hS.le fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
    set η : ℝ := δ / (2 * (I_bar + 1))
    have hη_pos : 0 < η := by positivity
    have hη_Ibar : (1 / 2 : ℝ) * η * I_bar < δ / 2 := by
      have h1 : (1 / 2 : ℝ) * η * I_bar = (δ / 4) * (I_bar / (I_bar + 1)) := by
        dsimp [η]; have hne : I_bar + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have h2 : I_bar / (I_bar + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      nlinarith
    have hC_pos : 0 < (1 / 2 : ℝ) * (1 + η⁻¹) := by positivity
    have hdu_ev := Metric.tendsto_nhds.1 hdu_int_lim
      ((δ / 2) / ((1 / 2 : ℝ) * (1 + η⁻¹))) (by positivity)
    filter_upwards [hP_ev, hloss_diff_int_ev, hdu_ev] with ε hε hint_diff hdu_ε
    have hdist_u : ∫ s in (0 : ℝ)..S, s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2 <
        (δ / 2) / ((1 / 2 : ℝ) * (1 + η⁻¹)) := by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..S, s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hS.le fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdu_ε
      exact hdu_ε
    have hii_lhs : IntervalIntegrable
        (fun s ↦ s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)|)
        volume 0 S := (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).2 hint_diff
    have hii_sqdiff : IntervalIntegrable
        (fun s ↦ s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2) volume 0 S := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.le]
      refine integrable_mul_sq_Icc_of_bound hS.le
        ((aestronglyMeasurable_deriv (u_p ε) (volume.restrict (Icc 0 S))).sub
          (aestronglyMeasurable_deriv u_bar (volume.restrict (Icc 0 S))))
        (C := ((hu_p_lip ε).choose : ℝ) + (‖L₁‖₊ * K_bar : ℝ)) ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
          (ae_deriv_bound_of_lipschitzOn (hu_p_lip ε).choose_spec),
        ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1)
          (ae_deriv_bound_of_lipschitzOn hu_bar_lip)] with s h1 h2
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hii_bar : IntervalIntegrable (fun s ↦ s * ‖deriv u_bar s‖ ^ 2) volume 0 S :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).2 hdu_bar_int
    have hii_rhs : IntervalIntegrable (fun s ↦
        (1 / 2 : ℝ) * (1 + η⁻¹) * (s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2) +
          (1 / 2 : ℝ) * η * (s * ‖deriv u_bar s‖ ^ 2)) volume 0 S :=
      (hii_sqdiff.const_mul _).add (hii_bar.const_mul _)
    have hae_le : (fun s ↦ s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) -
          quadLoss M q c (xBar s)|) ≤ᵐ[volume.restrict (Icc 0 S)]
        fun s ↦ (1 / 2 : ℝ) * (1 + η⁻¹) * (s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2) +
          (1 / 2 : ℝ) * η * (s * ‖deriv u_bar s‖ ^ 2) := by
      filter_upwards [hae_loss_fam hε, hae_loss_bar,
        ae_restrict_mem measurableSet_Icc] with s hs_f hs_b hs_mem
      have hdiff_eq : quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s) =
          (1 / 2 : ℝ) * (‖deriv (u_p ε) s‖ ^ 2 - ‖deriv u_bar s‖ ^ 2) := by
        rw [hs_f, hs_b]; ring
      have hsq_sub : (‖deriv (u_p ε) s‖ - ‖deriv u_bar s‖) ^ 2 ≤
          ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2 := by
        have h1 : |‖deriv (u_p ε) s‖ - ‖deriv u_bar s‖| ≤ ‖deriv (u_p ε) s - deriv u_bar s‖ :=
          abs_norm_sub_norm_le _ _
        calc (‖deriv (u_p ε) s‖ - ‖deriv u_bar s‖) ^ 2
            = |‖deriv (u_p ε) s‖ - ‖deriv u_bar s‖| ^ 2 := (sq_abs _).symm
          _ ≤ ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
      have ham := (abs_sq_sub_sq_le_am_gm ‖deriv (u_p ε) s‖ ‖deriv u_bar s‖ η hη_pos).trans
        (add_le_add (mul_le_mul_of_nonneg_left hsq_sub (by positivity)) le_rfl)
      have habs : |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)| ≤
          (1 / 2 : ℝ) * (1 + η⁻¹) * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2 +
            (1 / 2 : ℝ) * η * ‖deriv u_bar s‖ ^ 2 := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        linarith
      nlinarith [hs_mem.1]
    have hint_le := intervalIntegral.integral_mono_ae_restrict hS.le hii_lhs hii_rhs hae_le
    rw [intervalIntegral.integral_add (hii_sqdiff.const_mul _) (hii_bar.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..S,
        s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)| :=
      intervalIntegral.integral_nonneg hS.le fun s hs ↦ mul_nonneg hs.1 (abs_nonneg _)
    have hlt_1 : (1 / 2 : ℝ) * (1 + η⁻¹) *
        (∫ s in (0 : ℝ)..S, s * ‖deriv (u_p ε) s - deriv u_bar s‖ ^ 2) < δ / 2 :=
      (mul_lt_mul_of_pos_left hdist_u hC_pos).trans_eq
        (mul_div_cancel₀ _ hC_pos.ne')
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
    linarith
  have hloss_diff_eLpNorm : Tendsto (fun ε ↦ eLpNorm
      (fun s ↦ quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)) 1
      (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..S,
        s * |quadLoss M q c (rescaledPrimal μ x_fam ε s) - quadLoss M q c (xBar s)|))
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal hloss_diff_int
    rw [ENNReal.ofReal_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hP_ev, hloss_diff_int_ev] with ε hε hint_diff
    exact (eLpNorm_one_weightedTimeMeasure_eq hS.le ((hloss_fam_meas hε).sub hloss_bar_meas)
      hint_diff).symm
  -- (c) Essential pointwise accumulation points
  have hpart_c : ∀ {yBar : ℝ → E} {ε_seq : ℕ → ℝ},
      Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
        Tendsto (fun k ↦ rescaledPrimal μ x_fam (ε_seq k) s) atTop (𝓝 (yBar s))) →
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
        yBar s ∈ argminSet (subdiff (supportFun C) (wBar s)) (quadLoss M q c) := by
    intro yBar ε_seq hε_seq hpt_y
    have hae_P_k : ∀ᶠ k in atTop, P (ε_seq k) := hε_seq.eventually hP_ev
    have hae_res_k : ∀ᶠ k in atTop,
        ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
          DifferentiableAt ℝ (rescaledDual μ w_fam (ε_seq k)) s ∧
          deriv (rescaledDual μ w_fam (ε_seq k)) s =
            -gradQuadLoss M q (rescaledPrimal μ x_fam (ε_seq k) s) ∧
          rescaledDual μ w_fam (ε_seq k) s ∈
            subdiff (hScaled μ h (ε_seq k)) (rescaledPrimal μ x_fam (ε_seq k) s) := by
      refine hae_P_k.mono fun k hk ↦ ?_
      have hfl := hw_res_flow hk
      rw [isMirrorFlowWithPrimal_def] at hfl
      exact ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hfl
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hae_P_k.and hae_res_k)
    have hε_tail_gt : Tendsto (fun k ↦ ε_seq (k + N₀)) atTop (𝓝[>] (0 : ℝ)) :=
      hε_seq.comp (tendsto_add_atTop_nat N₀)
    have hμ_tail_pos : ∀ k, 0 < μ (ε_seq (k + N₀)) :=
      fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1.1
    have hinvμ_pos : ∀ k, 0 < 1 / μ (ε_seq (k + N₀)) := fun k ↦ one_div_pos.2 (hμ_tail_pos k)
    have hinvμ_lim : Tendsto (fun k ↦ 1 / μ (ε_seq (k + N₀))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp (hμ.comp hε_tail_gt)
    have hdom_eq : C = {x : E | h x ≠ ⊤} := by ext x; simp [C, effDom_def]
    have hC_closed' : IsClosed {x : E | h x ≠ ⊤} := hdom_eq ▸ hC_closed
    have hmosco_h : TauCeti.TendstoMosco (fun k ↦ hScaled μ h (ε_seq (k + N₀)))
        (TauCeti.erealIndicator C) := by
      have heq : (fun k ↦ hScaled μ h (ε_seq (k + N₀))) =
          fun k x ↦ ((1 / μ (ε_seq (k + N₀)) : ℝ) : EReal) * h x := by
        ext k x; simp [hScaled_apply]
      rw [heq, hdom_eq]
      exact tendstoMosco_smul_erealIndicator hh.isProper hh.convex_epigraph hh.lowerSemicontinuous
        hC_closed' hinvμ_pos hinvμ_lim
    have hae_sub_tail : ∀ᵐ s ∂(volume.restrict (Icc 0 S)), ∀ k : ℕ,
        rescaledDual μ w_fam (ε_seq (k + N₀)) s ∈
          subdiff (hScaled μ h (ε_seq (k + N₀))) (rescaledPrimal μ x_fam (ε_seq (k + N₀)) s) :=
      ae_all_iff.2 fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.mono fun s hs ↦ hs.2.2
    have hloss_int_lim : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..S,
        s * |quadLoss M q c (rescaledPrimal μ x_fam (ε_seq k) s) - quadLoss M q c (xBar s)|)
        atTop (𝓝 0) := hloss_diff_int.comp hε_seq
    have hae_lint_lim : Tendsto (fun k ↦ ∫⁻ s in Icc (0 : ℝ) S,
        ENNReal.ofReal
          (s * |quadLoss M q c (rescaledPrimal μ x_fam (ε_seq (k + N₀)) s) -
            quadLoss M q c (xBar s)|))
        atTop (𝓝 0) := by
      have hlim_sub : Tendsto (fun k ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..S,
          s * |quadLoss M q c (rescaledPrimal μ x_fam (ε_seq (k + N₀)) s) -
            quadLoss M q c (xBar s)|)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.tendsto_ofReal (hloss_int_lim.comp (tendsto_add_atTop_nat N₀))
      rw [ENNReal.ofReal_zero] at hlim_sub
      refine hlim_sub.congr fun k ↦ ?_
      have hk_P : P (ε_seq (k + N₀)) := (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
      have hint_k : IntegrableOn (fun s ↦
          s * |quadLoss M q c (rescaledPrimal μ x_fam (ε_seq (k + N₀)) s) -
            quadLoss M q c (xBar s)|)
          (Icc 0 S) volume := by
        refine integrable_mul_abs_Icc_of_bound hS.le ((hloss_fam_meas hk_P).sub hloss_bar_meas)
          (C := ((1 / 2 : ℝ) * ((hu_p_lip (ε_seq (k + N₀))).choose : ℝ) ^ 2 + |c| +
            (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ|) +
            ((1 / 2 : ℝ) * (‖L₁‖₊ * K_bar : ℝ) ^ 2 + |c| +
            (1 / 2 : ℝ) * |⟪q, psdPinverse M q⟫_ℝ|)) ?_
        filter_upwards [hloss_fam_bnd hk_P, hloss_bar_bnd] with s hs1 hs2
        exact (abs_sub _ _).trans (add_le_add hs1 hs2)
      rw [intervalIntegral.integral_of_le hS.le, ← integral_Icc_eq_integral_Ioc]
      refine ofReal_integral_eq_lintegral_ofReal hint_k ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact mul_nonneg hs.1 (abs_nonneg _)
    let g_k : ℕ → ℝ → ℝ≥0∞ := fun k s ↦ ENNReal.ofReal
      (s * |quadLoss M q c (rescaledPrimal μ x_fam (ε_seq (k + N₀)) s) -
        quadLoss M q c (xBar s)|)
    have hg_meas : ∀ k, AEMeasurable (g_k k) (volume.restrict (Icc 0 S)) := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_id.aestronglyMeasurable.mul
          ((hloss_fam_meas (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1).sub
            hloss_bar_meas).norm).aemeasurable)
    have hfatou := lintegral_liminf_le' (f := g_k) (μ := volume.restrict (Icc 0 S))
      (u := (atTop : Filter ℕ)) hg_meas
    rw [hae_lint_lim.liminf_eq, nonpos_iff_eq_zero] at hfatou
    have hm_lim : AEMeasurable (fun s ↦ liminf (fun k ↦ g_k k s) atTop)
        (volume.restrict (Icc 0 S)) := AEMeasurable.liminf hg_meas
    have hzero := (lintegral_eq_zero_iff' hm_lim).1 hfatou
    have hae_loss_eq : ∀ᵐ s ∂(volume.restrict (Icc 0 S)),
        quadLoss M q c (yBar s) = quadLoss M q c (xBar s) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hzero,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hpt_y,
        ae_restrict_mem measurableSet_Ioc] with s hs_zero hs_y hs_pos
      have hcont_l : Continuous (quadLoss M q c) := continuous_quadLoss hM q c
      have hpt_loss : Tendsto (fun k ↦ g_k k s) atTop
          (𝓝 (ENNReal.ofReal (s * |quadLoss M q c (yBar s) - quadLoss M q c (xBar s)|))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul
            ((((hcont_l.tendsto (yBar s)).comp
              (hs_y.comp (tendsto_add_atTop_nat N₀))).sub tendsto_const_nhds).abs))
      have heq0 : ENNReal.ofReal (s * |quadLoss M q c (yBar s) - quadLoss M q c (xBar s)|) = 0 := by
        have h1 : liminf (fun k ↦ g_k k s) atTop = 0 := hs_zero
        exact hpt_loss.liminf_eq.symm.trans h1
      rw [ENNReal.ofReal_eq_zero] at heq0
      have hprod0 : s * |quadLoss M q c (yBar s) - quadLoss M q c (xBar s)| = 0 :=
        le_antisymm heq0 (mul_nonneg hs_pos.1.le (abs_nonneg _))
      rcases mul_eq_zero.1 hprod0 with hs0 | habs0
      · exact absurd hs0 hs_pos.1.ne'
      · exact sub_eq_zero.1 (abs_eq_zero.1 habs0)
    have hw_unif_k : ∀ s ∈ Icc (0 : ℝ) S,
        Tendsto (fun k ↦ rescaledDual μ w_fam (ε_seq (k + N₀)) s) atTop (𝓝 (wBar s)) :=
      fun s hs ↦ (hpart_a.tendsto_at hs).comp hε_tail_gt
    filter_upwards [hpt_y, hae_sub_tail, hae_loss_eq, hae_argmin_bar,
      ae_restrict_mem measurableSet_Icc] with s hs_y hs_sub hs_loss ⟨hs_argmin, _, _⟩ hs_mem
    have hy_sub_ind : wBar s ∈ subdiff (indicatorFun C) (yBar s) := by
      have hind_gamma' : IsGammaZero (TauCeti.erealIndicator C) := by
        simpa only [indicatorFun_def] using hind_gamma
      rw [subdiff_def, indicatorFun_def]
      exact mem_subdifferential_of_tendstoMosco hmosco_h
        (fun k ↦ (isGammaZero_hScaled hh (hμ_tail_pos k)).isProper) hind_gamma'.isProper
        (fun k ↦ (isGammaZero_hScaled hh (hμ_tail_pos k)).convex_epigraph)
        hind_gamma'.convex_epigraph
        (fun k ↦ (isGammaZero_hScaled hh (hμ_tail_pos k)).lowerSemicontinuous)
        hind_gamma'.lowerSemicontinuous
        (x := yBar s) (w := wBar s)
        (x_seq := fun k ↦ rescaledPrimal μ x_fam (ε_seq (k + N₀)) s)
        (w_seq := fun k ↦ rescaledDual μ w_fam (ε_seq (k + N₀)) s)
        (by simpa only [Function.comp_def] using hs_y.comp (tendsto_add_atTop_nat N₀))
        (hw_unif_k s hs_mem)
        (Eventually.of_forall fun k ↦ by simpa only [subdiff_def] using hs_sub k)
    have hy_sub_sup : yBar s ∈ subdiff (supportFun C) (wBar s) := by
      rw [← hind_conj]
      exact hind_gamma.mem_subdiff_iff_mem_subdiff_fenchelConj.1 hy_sub_ind
    refine mem_argminSet_iff.2 ⟨hy_sub_sup, fun z hz ↦ ?_⟩
    rw [hs_loss]
    exact (mem_argminSet_iff.1 hs_argmin).2 z hz
  refine ⟨hpart_a, hgrad_fam_memLp, hgrad_bar_memLp, hgrad_diff_eLpNorm, hgrad_diff_int,
    hloss_fam_memLp, hloss_bar_memLp, hloss_diff_eLpNorm, hloss_diff_int,
    hae_argmin_bar.mono fun s ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, hpart_c⟩

/-- **Main limiting theorem (`thm:main` in the paper):** specialization of
`limiting_mirrorFlow_of_scaling` to the paper's canonical normalization `μ ε = ‖w₀_fam ε‖` and
unique Lipschitz solutions `w_fam ε` initialized at `w₀_fam ε` (with `effDom (fenchelConj h) =
Set.univ`, so `subdiffDom (fenchelConj h) = Set.univ` holds automatically). -/
theorem limiting_mirrorFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → EReal} (hh : IsGammaZero h)
    (hC_closed : IsClosed (effDom h)) (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ)
    {w₀_fam : ℝ → E} (hμ : Tendsto (fun ε ↦ ‖w₀_fam ε‖) (𝓝[>] (0 : ℝ)) atTop)
    {w_fam x_fam : ℝ → ℝ → E}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal h M q (w_fam ε) (x_fam ε))
    {wBar₀ : E}
    (hw_lim : Tendsto (fun ε ↦ ‖w₀_fam ε‖⁻¹ • w₀_fam ε) (𝓝[>] (0 : ℝ)) (𝓝 wBar₀))
    (hwBar₀ : wBar₀ ∈ subdiffDom (supportFun (effDom h)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E)))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖w₀_fam ε‖⁻¹ • w₀_fam ε - wBar₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    (∃ (wBar : ℝ → E) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (effDom h)) M q wBar ∧
        ∀ (wBar' : ℝ → E) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (effDom h)) M q wBar' → wBar' 0 = wBar₀ →
            EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → E} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (effDom h)) M q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖w₀_fam ε‖) w_fam) wBar
          (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ gradQuadLoss M q (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s)) 2
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ gradQuadLoss M q (xBar s)) 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M q (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              gradQuadLoss M q (xBar s)) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * ‖gradQuadLoss M q (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              gradQuadLoss M q (xBar s)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ quadLoss M q c (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s)) 1
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ quadLoss M q c (xBar s)) 1 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M q c (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              quadLoss M q c (xBar s)) 1 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * |quadLoss M q c (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              quadLoss M q c (xBar s)|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          xBar s ∈ argminSet (subdiff (supportFun (effDom h)) (wBar s)) (quadLoss M q c) ∧
          (subdiff (supportFun (effDom h)) (wBar s)).Nonempty ∧
          BddBelow (quadLoss M q c '' subdiff (supportFun (effDom h)) (wBar s)) ∧
          quadLoss M q c (xBar s) =
            sInf (quadLoss M q c '' subdiff (supportFun (effDom h)) (wBar s))) ∧
        (∀ {yBar : ℝ → E} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam (ε_seq k) s)
              atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet (subdiff (supportFun (effDom h)) (wBar s)) (quadLoss M q c)) :=
  limiting_mirrorFlow_of_scaling hh hC_closed hdom_conj hM hq c hμ hflow_fam hw_lim hwBar₀ haff

/-- Matrix specialization of `limiting_mirrorFlow` on `EuclideanSpace ℝ (Fin d)`. -/
theorem limiting_mirrorFlow_euclidean {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ)
    {w₀_fam : ℝ → EuclideanSpace ℝ (Fin d)}
    (hμ : Tendsto (fun ε ↦ ‖w₀_fam ε‖) (𝓝[>] (0 : ℝ)) atTop)
    {w_fam x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal h M.toEuclideanLin q (w_fam ε) (x_fam ε))
    {wBar₀ : EuclideanSpace ℝ (Fin d)}
    (hw_lim : Tendsto (fun ε ↦ ‖w₀_fam ε‖⁻¹ • w₀_fam ε) (𝓝[>] (0 : ℝ)) (𝓝 wBar₀))
    (hwBar₀ : wBar₀ ∈ subdiffDom (supportFun (effDom h)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom h))) +
        (LinearMap.range M.toEuclideanLin : Set _)))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖w₀_fam ε‖⁻¹ • w₀_fam ε - wBar₀ ∈
        (affineSpan ℝ (effDom (supportFun (effDom h))) : Set _)) :
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (effDom h)) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (effDom h)) M.toEuclideanLin q wBar' → wBar' 0 = wBar₀ →
            EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (effDom h)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖w₀_fam ε‖) w_fam) wBar
          (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q
            (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s)) 2 (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M.toEuclideanLin q
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * ‖gradQuadLoss M.toEuclideanLin q
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ quadLoss M.toEuclideanLin q c
            (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s)) 1 (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M.toEuclideanLin q c
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * |quadLoss M.toEuclideanLin q c
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          xBar s ∈ argminSet (subdiff (supportFun (effDom h)) (wBar s))
            (quadLoss M.toEuclideanLin q c) ∧
          (subdiff (supportFun (effDom h)) (wBar s)).Nonempty ∧
          BddBelow (quadLoss M.toEuclideanLin q c ''
            subdiff (supportFun (effDom h)) (wBar s)) ∧
          quadLoss M.toEuclideanLin q c (xBar s) =
            sInf (quadLoss M.toEuclideanLin q c ''
              subdiff (supportFun (effDom h)) (wBar s))) ∧
        (∀ {yBar : ℝ → EuclideanSpace ℝ (Fin d)} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam (ε_seq k) s)
              atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet (subdiff (supportFun (effDom h)) (wBar s))
              (quadLoss M.toEuclideanLin q c)) :=
  limiting_mirrorFlow hh hC_closed hdom_conj (isSymmPSD_toEuclideanLin hM) hq c hμ hflow_fam
    hw_lim hwBar₀ haff

/-- When `affineSpan ℝ (effDom (supportFun C)) = ⊤`, the affine-subspace alignment requirement
in `limiting_mirrorFlow` holds automatically for every family `w₀_fam` and limit `w̄₀`. -/
theorem eventually_sub_mem_affineSpan_of_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (haff : affineSpan ℝ (effDom (supportFun C)) = ⊤)
    (μ : ℝ → ℝ) (w₀_fam : ℝ → E) (wBar₀ : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (μ ε)⁻¹ • w₀_fam ε - wBar₀ ∈ (affineSpan ℝ (effDom (supportFun C)) : Set E) :=
  Eventually.of_forall fun _ ↦ by rw [haff]; trivial

/-- **Invertible `M` corollary (`thm:main` post-remarks):** when `LinearMap.ker M = ⊥`, `M` is a
linear equivalence on finite-dimensional `E`, `q ∈ LinearMap.range M` and
`w̄₀ ∈ subdiffDom (supportFun C)` automatically suffice for the initialization condition, the
limiting primal trajectory `x̄ s` is uniquely determined as the quadratic minimizer on
`subdiff (supportFun C) (w̄ s)`, and `rescaledPrimal μ x_fam ε → x̄` in `L²([0, S], E, s ds)`. -/
theorem limiting_mirrorFlow_of_ker_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal} (hh : IsGammaZero h)
    (hC_closed : IsClosed (effDom h)) (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (hker : LinearMap.ker M = ⊥) (q : E) (c : ℝ)
    {μ : ℝ → ℝ} (hμ : Tendsto μ (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w_fam x_fam : ℝ → ℝ → E}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal h M q (w_fam ε) (x_fam ε))
    {wBar₀ : E} (hw_lim : Tendsto (fun ε ↦ (μ ε)⁻¹ • w₀_fam ε) (𝓝[>] (0 : ℝ)) (𝓝 wBar₀))
    (hwBar₀ : wBar₀ ∈ subdiffDom (supportFun (effDom h)))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (μ ε)⁻¹ • w₀_fam ε - wBar₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    (∃ (wBar : ℝ → E) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (effDom h)) M q wBar ∧
        ∀ (wBar' : ℝ → E) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (effDom h)) M q wBar' → wBar' 0 = wBar₀ →
            EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → E} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (effDom h)) M q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ rescaledPrimal μ x_fam ε s) 2 (weightedTimeMeasure S)) ∧
        MemLp xBar 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S, s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          ∀ y ∈ subdiff (supportFun (effDom h)) (wBar s),
            y ≠ xBar s → quadLoss M q c (xBar s) < quadLoss M q c y) := by
  have htop : LinearMap.range M = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker))
  have hq : q ∈ LinearMap.range M := htop ▸ Submodule.mem_top
  have hind_gamma : IsGammaZero (indicatorFun (effDom h)) :=
    isGammaZero_indicatorFun hh.effDom_nonempty hh.convex_effDom hC_closed
  have hind_conj : fenchelConj (indicatorFun (effDom h)) = supportFun (effDom h) :=
    fenchelConj_indicatorFun (effDom h)
  have hwBar₀_full : wBar₀ ∈ subdiffDom (supportFun (effDom h)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E)) := by
    rw [← hind_conj]
    exact mem_mirrorFlow_init_of_ker_eq_bot hind_gamma hM hker (hind_conj ▸ hwBar₀)
  have hmain := limiting_mirrorFlow_of_scaling hh hC_closed hdom_conj hM hq c hμ hflow_fam
    hw_lim hwBar₀_full haff
  refine ⟨hmain.1, fun {wBar xBar K_bar} hLip_bar hwBar0 hxBar {S} hS ↦ ?_⟩
  obtain ⟨hpa, hgm_fam, hgm_bar, hge_lim, hgi_lim, -, -, -, -, hae_min, _⟩ :=
    hmain.2 hLip_bar hwBar0 hxBar hS
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective M
    ⟨LinearMap.ker_eq_bot.1 hker,
      LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)⟩
  let Minv : E →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
  have hMinv_comp : ∀ z : E, Minv (gradQuadLoss M q z) = z - Minv q := fun z ↦ by
    simp only [Minv, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
      gradQuadLoss_apply, map_sub]
    change e.symm (e z) - e.symm q = z - e.symm q
    rw [e.symm_apply_apply]
  have hx_eq : ∀ f : ℝ → E,
      (fun s ↦ f s) = fun s ↦ Minv (gradQuadLoss M q (f s)) + Minv q := fun f ↦ by
    ext s; rw [hMinv_comp]; abel
  have hMinv_q_mem : MemLp (fun _ : ℝ ↦ Minv q) 2 (weightedTimeMeasure S) := by
    have _ := isFiniteMeasure_weightedTimeMeasure S
    exact memLp_const (Minv q)
  have hxm_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MemLp (fun s ↦ rescaledPrimal μ x_fam ε s) 2 (weightedTimeMeasure S) := by
    filter_upwards [hgm_fam] with ε hε
    rw [hx_eq]
    exact (Minv.comp_memLp' hε).add hMinv_q_mem
  have hxm_bar : MemLp xBar 2 (weightedTimeMeasure S) := by
    have hx_bar_eq := hx_eq xBar
    rw [show xBar = fun s ↦ xBar s from rfl, hx_bar_eq]
    exact (Minv.comp_memLp' hgm_bar).add hMinv_q_mem
  have hdiff_eq : ∀ ε s, rescaledPrimal μ x_fam ε s - xBar s =
      Minv (gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)) := by
    intro ε s; rw [map_sub, hMinv_comp, hMinv_comp]; abel
  have he_lim : Tendsto (fun ε ↦ eLpNorm
      (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2 (weightedTimeMeasure S))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul_lim : Tendsto (fun ε ↦ (‖Minv‖₊ : ℝ≥0∞) * eLpNorm
        (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s))
        2 (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hge_lim
        (Or.inr (ENNReal.coe_ne_top : (‖Minv‖₊ : ℝ≥0∞) ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hxm_fam] with ε hε
    have hm_diff : AEStronglyMeasurable (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s)
        (weightedTimeMeasure S) := (hε.sub hxm_bar).aestronglyMeasurable
    have hpt : ∀ s, ‖rescaledPrimal μ x_fam ε s - xBar s‖ ≤
        ‖Minv‖ * ‖gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)‖ :=
      fun s ↦ by rw [hdiff_eq]; exact Minv.le_opNorm _
    calc eLpNorm (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2 (weightedTimeMeasure S)
        ≤ eLpNorm (fun s ↦ (‖Minv‖₊ : ℝ) •
            (gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s)))
            2 (weightedTimeMeasure S) := by
          refine eLpNorm_mono_ae hm_diff (Eventually.of_forall fun s ↦ ?_)
          simpa only [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _), coe_nnNorm,
            Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hpt s
      _ = (‖Minv‖₊ : ℝ≥0∞) * eLpNorm (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) -
            gradQuadLoss M q (xBar s)) 2 (weightedTimeMeasure S) := by
          have hsc := eLpNorm_const_smul (‖Minv‖₊ : ℝ)
            (fun s ↦ gradQuadLoss M q (rescaledPrimal μ x_fam ε s) - gradQuadLoss M q (xBar s))
            2 (weightedTimeMeasure S)
          have hnn : ‖(‖Minv‖₊ : ℝ)‖₊ = ‖Minv‖₊ := by ext; simp
          simpa only [Pi.smul_def, eNorm_eq_nnNorm, hnn] using hsc
  have hi_lim : Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
      s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsq_lim : Tendsto (fun ε ↦ (eLpNorm (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2
        (weightedTimeMeasure S)) ^ (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp he_lim
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using hc
    have hreal_lim : Tendsto (fun ε ↦ ((eLpNorm (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2
        (weightedTimeMeasure S)) ^ (2 : ℝ)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsq_lim
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
    refine hreal_lim.congr' ?_
    filter_upwards [hxm_fam] with ε hε
    have hm_diff : MemLp (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2 (weightedTimeMeasure S) :=
      hε.sub hxm_bar
    have hmeas_Icc : AEStronglyMeasurable
        (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) (volume.restrict (Icc 0 S)) := by
      have hw_ac : (volume.restrict (Ioo 0 S)) ≪ weightedTimeMeasure S := by
        refine Measure.AbsolutelyContinuous.mk fun A hA_meas hA0 ↦ ?_
        have hA_icc : (volume.restrict (Icc 0 S)).withDensity (fun s ↦ ENNReal.ofReal s) A = 0 :=
          hA0
        rw [withDensity_apply _ hA_meas] at hA_icc
        have hzero := (setLIntegral_eq_zero_iff' (μ := volume.restrict (Icc 0 S))
          hA_meas ENNReal.measurable_ofReal.aemeasurable).1 hA_icc
        rw [Measure.restrict_apply hA_meas,
          show A ∩ Ioo 0 S = {s | ¬(s ∉ A ∩ Ioo 0 S)} by
            ext s; simp only [Set.mem_ofPred_eq, not_not], ← ae_iff]
        have hsub := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hzero
        rw [ae_restrict_iff' measurableSet_Ioo] at hsub
        filter_upwards [hsub] with s hs ⟨hsA, hs_pos, hsS⟩
        exact (ENNReal.ofReal_pos.2 hs_pos).ne' (hs ⟨hs_pos, hsS⟩ hsA)
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact hm_diff.aestronglyMeasurable.mono_ac hw_ac
    have hmem_Icc : IntegrableOn (fun s ↦ s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2)
        (Icc 0 S) volume := by
      have hlint : ∫⁻ s in Icc 0 S, ENNReal.ofReal (s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2) <
          ⊤ := by
        have heq_lint : ∫⁻ s in Icc 0 S,
              ENNReal.ofReal (s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2) =
            ∫⁻ s, ‖rescaledPrimal μ x_fam ε s - xBar s‖ₑ ^ (2 : ℝ) ∂(weightedTimeMeasure S) := by
          change _ = ∫⁻ s, ‖rescaledPrimal μ x_fam ε s - xBar s‖ₑ ^ (2 : ℝ) ∂(
            (volume.restrict (Icc 0 S)).withDensity (fun r ↦ ENNReal.ofReal r))
          rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Icc 0 S))
            ENNReal.measurable_ofReal.aemeasurable ((hmeas_Icc.eNorm).pow_const (2 : ℝ))]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul hs.1, ← ofReal_norm]
          norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
        rw [heq_lint]
        have hlt := hm_diff.eLpNorm_lt_top
        have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
          hm_diff.aestronglyMeasurable
        simp_rw [show ((2 : ℝ≥0) : ℝ) = (2 : ℝ) by norm_num,
          show ((2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) by rfl] at hpow
        rw [← hpow]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
      refine ⟨(measurable_id.aestronglyMeasurable.mul (hmeas_Icc.norm.pow 2)), ?_⟩
      simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using by
        have hae_abs : (fun s ↦ ENNReal.ofReal |s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2|) =ᵐ[
            volume.restrict (Icc 0 S)]
            fun s ↦ ENNReal.ofReal (s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg _))]
        rwa [lintegral_congr_ae hae_abs]
    have he2 := eLpNorm_two_sq_weightedTimeMeasure_eq hS.le hmeas_Icc hmem_Icc
    change eLpNorm (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2 (weightedTimeMeasure S) ^
        (2 : ℝ) = _ at he2
    rw [he2, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hS.le fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
  have hae_strict : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
      ∀ y ∈ subdiff (supportFun (effDom h)) (wBar s),
        y ≠ xBar s → quadLoss M q c (xBar s) < quadLoss M q c y := by
    filter_upwards [hae_min] with s ⟨hs_arg, _⟩ y hy hne
    have hle := (mem_argminSet_iff.1 hs_arg).2 y hy
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hm : (1 / 2 : ℝ) • xBar s + (1 / 2 : ℝ) • y ∈
        subdiff (supportFun (effDom h)) (wBar s) := by
      have hconv : Convex ℝ (subdiff (supportFun (effDom h)) (wBar s)) := by
        rw [subdiff_def]; exact TauCeti.convex_subdifferential (innerₗ E) _ _
      exact hconv (mem_argminSet_iff.1 hs_arg).1 hy (by positivity) (by positivity) (by norm_num)
    have hmid_le := (mem_argminSet_iff.1 hs_arg).2 _ hm
    have hmid_id : (1 / 2 : ℝ) * quadLoss M q c (xBar s) + (1 / 2 : ℝ) * quadLoss M q c y -
        quadLoss M q c ((1 / 2 : ℝ) • xBar s + (1 / 2 : ℝ) • y) =
        (1 / 8 : ℝ) * ⟪M (y - xBar s), y - xBar s⟫_ℝ := by
      simp only [quadLoss_apply, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      have hcomm1 : ⟪M (xBar s), y⟫_ℝ = ⟪xBar s, M y⟫_ℝ := hM.isSymmetric (xBar s) y
      have hcomm2 : ⟪y, M (xBar s)⟫_ℝ = ⟪xBar s, M y⟫_ℝ := by rw [real_inner_comm, hcomm1]
      have hcomm3 : ⟪M y, xBar s⟫_ℝ = ⟪xBar s, M y⟫_ℝ := real_inner_comm (xBar s) (M y)
      have hcomm4 : ⟪M (xBar s), xBar s⟫_ℝ = ⟪xBar s, M (xBar s)⟫_ℝ :=
        real_inner_comm (xBar s) (M (xBar s))
      have hcomm5 : ⟪M y, y⟫_ℝ = ⟪y, M y⟫_ℝ := real_inner_comm y (M y)
      linarith
    have hnorm0 : ‖psdSqrt M (y - xBar s)‖ = 0 := by
      have hinner_sq : ⟪M (y - xBar s), y - xBar s⟫_ℝ = ‖psdSqrt M (y - xBar s)‖ ^ 2 := by
        have hcomp := LinearMap.congr_fun (psdSqrt_comp_psdSqrt hM) (y - xBar s)
        rw [LinearMap.comp_apply] at hcomp
        rw [← hcomp, (isSymmPSD_psdSqrt hM).isSymmetric, real_inner_self_eq_norm_sq]
      rw [hinner_sq] at hmid_id; exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
    have hM0 : M (y - xBar s) = 0 := by
      have hs0 : psdSqrt M (y - xBar s) = 0 := norm_eq_zero.1 hnorm0
      have hsq := congrArg (psdSqrt M) hs0
      rw [map_zero, ← LinearMap.comp_apply, psdSqrt_comp_psdSqrt hM] at hsq; exact hsq
    have hdiff_y : gradQuadLoss M q y = gradQuadLoss M q (xBar s) := by
      simp only [gradQuadLoss_apply]; rw [sub_left_inj, ← sub_eq_zero, ← map_sub, hM0]
    exact gradQuadLoss_injective_of_ker_eq_bot hker q hdiff_y
  exact ⟨hpa, hxm_fam, hxm_bar, he_lim, hi_lim, hae_strict⟩
end LimitingTheorem
end Papers.arxiv_2606_23198
