module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.HilbertSchmidtAdjoint
public import PaperLib.NumericalAnalysis.Quadrature.CubeMidpoint
public import Papers.arxiv_2608_18522.BilateralFilter
public import Papers.arxiv_2608_18522.ContinuumOperator

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Function-Space GCNO Operator Core and Uniform Midpoint Quadrature Convergence

Constructs the iterated continuous Gramian-Chebyshev integral kernels on products of unit
hypercubes, establishes their operator-kernel correspondence with Hilbert-Schmidt operators on
`L²`, defines the function-space bilateral GCNO linear core `continuumGCNOOp` and its continuous
integral kernel `continuumGCNOKernel` with operator-norm stability, and proves uniform Cartesian
midpoint grid convergence of the discrete bilateral Chebyshev filter and `gcnoLinearCore` to the
continuum kernel evaluation as the receive and transmit sampling resolutions grow.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `contLeftGramKernel`, `contRightGramKernel`, `leftTraceNormKernel`, `leftShiftKernel`,
  `rightShiftKernel`, `leftChebyshevKernel`, `rightChebyshevKernel`, `iteratedContinuousKernel`,
  `hilleTamarkinTwoCLM_iteratedContinuousKernel`: continuous Gramian, shifted, and bilateral
  Chebyshev integral kernels on `[0, 1]^{d₁} × [0, 1]^{d₂}` and exact `L²` operator-kernel
  correspondence.
- `continuumGCNOKernel`, `continuumGCNOOp`, `continuumGCNOOp_eq_hilleTamarkinTwoCLM`,
  `continuumGCNOOp_norm_le`: function-space GCNO linear core on `L²([0, 1]¹; ℂ)`, integral-kernel
  representation, and degree-independent operator-norm stability bound.
- `quadratureKernelMatrix`, `tendsto_uniform_traceNormOp_channelLeftGram_mulVec`,
  `tendsto_uniform_bilateralChebyshevFilter`, `tendsto_uniform_gcnoLinearCore`: midpoint grid
  discretization and uniform entrywise convergence of discrete trace-normalized Gramian actions,
  polymorphic bilateral Chebyshev filters, and `gcnoLinearCore` to their continuum limits.

## Source correspondence

Formalizes the function-space GCNO operator and uniform quadrature limit of `arXiv:2608.18522v1`:

- `Sections/Appendix_B.tex`
  (`\label{app:gcno_operator_characterization}`,
  lines 273–326): `iteratedContinuousKernel`, `hilleTamarkinTwoCLM_iteratedContinuousKernel`,
  `continuumGCNOKernel`, `continuumGCNOOp`, `continuumGCNOOp_eq_hilleTamarkinTwoCLM`,
  `continuumGCNOOp_norm_le`, `tendsto_uniform_bilateralChebyshevFilter`,
  `tendsto_uniform_gcnoLinearCore`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix ENNReal unitInterval

namespace Papers.arxiv_2608_18522

open Function Filter Topology MeasureTheory Quadrature

/-! ### 1. Iterated Continuous Chebyshev Kernels and `L²` Operator-Kernel Identity -/

section IteratedContinuousKernels

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Continuous left channel Gramian kernel on `[0, 1]^{d₁} × [0, 1]^{d₁}` induced by a finite
family of continuous kernels `K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)`. -/
def contLeftGramKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    C((Fin d₁ → I) × (Fin d₁ → I), 𝕜) where
  toFun p := leftGramKernel (unitCubeMeasure d₂) (fun c x y ↦ K c (x, y)) p.1 p.2
  continuous_toFun := by
    have hsum : (fun p : (Fin d₁ → I) × (Fin d₁ → I) ↦
        leftGramKernel (unitCubeMeasure d₂) (fun c x y ↦ K c (x, y)) p.1 p.2) =
        ∑ c : ι, fun p : (Fin d₁ → I) × (Fin d₁ → I) ↦
          ∫ y : Fin d₂ → I, K c (p.1, y) * star (K c (p.2, y)) ∂(unitCubeMeasure d₂) := by
      ext p; simp [leftGramKernel_apply]
    rw [hsum]
    refine Finset.sum_induction _ (fun g : (Fin d₁ → I) × (Fin d₁ → I) → 𝕜 ↦ Continuous g)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const fun c _ ↦ ?_
    let F : C(((Fin d₁ → I) × (Fin d₁ → I)) × (Fin d₂ → I), 𝕜) :=
      ⟨fun q ↦ K c (q.1.1, q.2) * star (K c (q.1.2, q.2)), by fun_prop⟩
    exact (tendstoUniformly_midpointGrid_integral d₂ F).continuous
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop).frequently

/-- Pointwise evaluation of `contLeftGramKernel`. -/
@[simp, grind =]
theorem contLeftGramKernel_apply (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (x x' : Fin d₁ → I) :
    contLeftGramKernel d₁ d₂ K (x, x') =
      leftGramKernel (unitCubeMeasure d₂) (fun c x y ↦ K c (x, y)) x x' := by rfl

/-- Continuous right channel Gramian kernel on `[0, 1]^{d₂} × [0, 1]^{d₂}` induced by a finite
family of continuous kernels `K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)`. -/
def contRightGramKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    C((Fin d₂ → I) × (Fin d₂ → I), 𝕜) where
  toFun p := rightGramKernel (unitCubeMeasure d₁) (fun c x y ↦ K c (x, y)) p.1 p.2
  continuous_toFun := by
    have hsum : (fun p : (Fin d₂ → I) × (Fin d₂ → I) ↦
        rightGramKernel (unitCubeMeasure d₁) (fun c x y ↦ K c (x, y)) p.1 p.2) =
        ∑ c : ι, fun p : (Fin d₂ → I) × (Fin d₂ → I) ↦
          ∫ x : Fin d₁ → I, star (K c (x, p.1)) * K c (x, p.2) ∂(unitCubeMeasure d₁) := by
      ext p; simp [rightGramKernel_apply]
    rw [hsum]
    refine Finset.sum_induction _ (fun g : (Fin d₂ → I) × (Fin d₂ → I) → 𝕜 ↦ Continuous g)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const fun c _ ↦ ?_
    let F : C(((Fin d₂ → I) × (Fin d₂ → I)) × (Fin d₁ → I), 𝕜) :=
      ⟨fun q ↦ star (K c (q.2, q.1.1)) * K c (q.2, q.1.2), by fun_prop⟩
    exact (tendstoUniformly_midpointGrid_integral d₁ F).continuous
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop).frequently

/-- Pointwise evaluation of `contRightGramKernel`. -/
@[simp, grind =]
theorem contRightGramKernel_apply (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (y y' : Fin d₂ → I) :
    contRightGramKernel d₁ d₂ K (y, y') =
      rightGramKernel (unitCubeMeasure d₁) (fun c x y ↦ K c (x, y)) y y' := by rfl

/-- Left trace-normalized integral kernel action on a continuous kernel
`H : C((Fin d₁ → I) × (Fin d₃ → I), 𝕜)`. -/
def leftTraceNormKernel (d₁ d₂ d₃ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₃ → I), 𝕜)) : C((Fin d₁ → I) × (Fin d₃ → I), 𝕜) where
  toFun p :=
    (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))⁻¹ : ℝ) : 𝕜) *
      ∫ x' : Fin d₁ → I, contLeftGramKernel d₁ d₂ K (p.1, x') * H (x', p.2) ∂(unitCubeMeasure d₁)
  continuous_toFun := by
    let F : C(((Fin d₁ → I) × (Fin d₃ → I)) × (Fin d₁ → I), 𝕜) :=
      ⟨fun q ↦ contLeftGramKernel d₁ d₂ K (q.1.1, q.2) * H (q.2, q.1.2), by fun_prop⟩
    exact continuous_const.mul ((tendstoUniformly_midpointGrid_integral d₁ F).continuous
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop).frequently)

/-- Pointwise evaluation of `leftTraceNormKernel`. -/
@[simp, grind =]
theorem leftTraceNormKernel_apply (d₁ d₂ d₃ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₃ → I), 𝕜)) (x : Fin d₁ → I) (z : Fin d₃ → I) :
    leftTraceNormKernel d₁ d₂ d₃ K H (x, z) =
      (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
        (fun c x y ↦ K c (x, y)))⁻¹ : ℝ) : 𝕜) *
        ∫ x' : Fin d₁ → I,
          contLeftGramKernel d₁ d₂ K (x, x') * H (x', z) ∂(unitCubeMeasure d₁) := by rfl

/-- Left shifted continuum operator action on a continuous kernel
`H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)`. -/
def leftShiftKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) :=
  (2 : 𝕜) • leftTraceNormKernel d₁ d₂ d₂ K H - H

/-- Definitional expansion of `leftShiftKernel`. -/
theorem leftShiftKernel_def (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    leftShiftKernel d₁ d₂ K H = (2 : 𝕜) • leftTraceNormKernel d₁ d₂ d₂ K H - H := by rfl

/-- Pointwise evaluation of `leftShiftKernel`. -/
@[simp, grind =]
theorem leftShiftKernel_apply (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (x : Fin d₁ → I) (y : Fin d₂ → I) :
    leftShiftKernel d₁ d₂ K H (x, y) =
      (2 : 𝕜) * leftTraceNormKernel d₁ d₂ d₂ K H (x, y) - H (x, y) := by rfl

/-- Right shifted continuum operator action on a continuous kernel
`H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)`. -/
def rightShiftKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) where
  toFun p :=
    (2 : 𝕜) * (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))⁻¹ : ℝ) : 𝕜) *
      (∫ y' : Fin d₂ → I, H (p.1, y') * contRightGramKernel d₁ d₂ K (y', p.2)
        ∂(unitCubeMeasure d₂)) - H p
  continuous_toFun := by
    let F : C(((Fin d₁ → I) × (Fin d₂ → I)) × (Fin d₂ → I), 𝕜) :=
      ⟨fun q ↦ H (q.1.1, q.2) * contRightGramKernel d₁ d₂ K (q.2, q.1.2), by fun_prop⟩
    exact (continuous_const.mul ((tendstoUniformly_midpointGrid_integral d₂ F).continuous
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop).frequently)).sub H.continuous

/-- Pointwise evaluation of `rightShiftKernel`. -/
@[simp, grind =]
theorem rightShiftKernel_apply (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (x : Fin d₁ → I) (y : Fin d₂ → I) :
    rightShiftKernel d₁ d₂ K H (x, y) =
      (2 : 𝕜) * (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
        (fun c x y ↦ K c (x, y)))⁻¹ : ℝ) : 𝕜) *
        (∫ y' : Fin d₂ → I, H (x, y') * contRightGramKernel d₁ d₂ K (y', y)
          ∂(unitCubeMeasure d₂)) - H (x, y) := by rfl

/-- Left Chebyshev kernel recurrence on `C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)`. -/
def leftChebyshevKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    ℕ → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)
  | 0, H => H
  | 1, H => leftShiftKernel d₁ d₂ K H
  | p + 2, H =>
      (2 : 𝕜) • leftShiftKernel d₁ d₂ K (leftChebyshevKernel d₁ d₂ K (p + 1) H) -
        leftChebyshevKernel d₁ d₂ K p H

/-- Degree-`0` evaluation of `leftChebyshevKernel`. -/
@[simp, grind =]
theorem leftChebyshevKernel_zero (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) : leftChebyshevKernel d₁ d₂ K 0 H = H := by rfl

/-- Degree-`1` evaluation of `leftChebyshevKernel`. -/
@[simp, grind =]
theorem leftChebyshevKernel_one (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    leftChebyshevKernel d₁ d₂ K 1 H = leftShiftKernel d₁ d₂ K H := by rfl

/-- Recurrence step for `leftChebyshevKernel`. -/
@[simp, grind =]
theorem leftChebyshevKernel_succ_succ (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (p : ℕ) (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    leftChebyshevKernel d₁ d₂ K (p + 2) H =
      (2 : 𝕜) • leftShiftKernel d₁ d₂ K (leftChebyshevKernel d₁ d₂ K (p + 1) H) -
        leftChebyshevKernel d₁ d₂ K p H := by rfl

/-- Right Chebyshev kernel recurrence on `C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)`. -/
def rightChebyshevKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    ℕ → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)
  | 0, H => H
  | 1, H => rightShiftKernel d₁ d₂ K H
  | q + 2, H =>
      (2 : 𝕜) • rightShiftKernel d₁ d₂ K (rightChebyshevKernel d₁ d₂ K (q + 1) H) -
        rightChebyshevKernel d₁ d₂ K q H

/-- Degree-`0` evaluation of `rightChebyshevKernel`. -/
@[simp, grind =]
theorem rightChebyshevKernel_zero (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) : rightChebyshevKernel d₁ d₂ K 0 H = H := by rfl

/-- Degree-`1` evaluation of `rightChebyshevKernel`. -/
@[simp, grind =]
theorem rightChebyshevKernel_one (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    rightChebyshevKernel d₁ d₂ K 1 H = rightShiftKernel d₁ d₂ K H := by rfl

/-- Recurrence step for `rightChebyshevKernel`. -/
@[simp, grind =]
theorem rightChebyshevKernel_succ_succ (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (q : ℕ) (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    rightChebyshevKernel d₁ d₂ K (q + 2) H =
      (2 : 𝕜) • rightShiftKernel d₁ d₂ K (rightChebyshevKernel d₁ d₂ K (q + 1) H) -
        rightChebyshevKernel d₁ d₂ K q H := by rfl

/-- Continuous bilateral Chebyshev integral kernel on `[0, 1]^{d₁} × [0, 1]^{d₂}` representing
the two-sided operator product `T_p(A_L(K, 0)) T_{K_c} T_q(A_R(K, 0))`. -/
def iteratedContinuousKernel (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (c : ι) (p q : ℕ) : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) :=
  rightChebyshevKernel d₁ d₂ K q (leftChebyshevKernel d₁ d₂ K p (K c))

/-- Definitional expansion of `iteratedContinuousKernel`. -/
theorem iteratedContinuousKernel_def (d₁ d₂ : ℕ) (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (c : ι) (p q : ℕ) :
    iteratedContinuousKernel d₁ d₂ K c p q =
      rightChebyshevKernel d₁ d₂ K q (leftChebyshevKernel d₁ d₂ K p (K c)) := by rfl

private def flipConjMap {d₁ d₂ : ℕ} (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    C((Fin d₂ → I) × (Fin d₁ → I), 𝕜) where
  toFun p := star (H (p.2, p.1))
  continuous_toFun := by fun_prop

private theorem flipConjMap_rightShiftKernel (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    flipConjMap (rightShiftKernel d₁ d₂ K H) =
      leftShiftKernel d₂ d₁ (fun c ↦ flipConjMap (K c)) (flipConjMap H) := by
  ext ⟨y, x⟩
  simp only [flipConjMap, ContinuousMap.coe_mk, rightShiftKernel_apply, leftShiftKernel_apply,
    leftTraceNormKernel_apply, contLeftGramKernel_apply, contRightGramKernel_apply]
  have hE : kernelEnergy (unitCubeMeasure d₂) (unitCubeMeasure d₁)
      (fun c b a ↦ star (K c (a, b))) =
      kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂) (fun c a b ↦ K c (a, b)) :=
    kernelEnergy_conj_swap (μ₁ := unitCubeMeasure d₁) (μ₂ := unitCubeMeasure d₂)
      (fun c a b ↦ K c (a, b))
  have hG : ∀ y' : Fin d₂ → I,
      leftGramKernel (unitCubeMeasure d₁) (fun c b a ↦ star (K c (a, b))) y y' =
        star (rightGramKernel (unitCubeMeasure d₁) (fun c a b ↦ K c (a, b)) y' y) := fun y' ↦ by
    rw [rightGramKernel_conj_symm, leftGramKernel_apply, rightGramKernel_apply]
    simp
  rw [hE, RCLike.star_def, map_sub, map_mul, map_mul, ← integral_conj]
  simp_rw [map_mul, ← RCLike.star_def, hG, mul_comm (star (H (x, _)))]
  simp only [star_ofNat, RCLike.star_def, RCLike.conj_ofReal]
  ring

private theorem flipConjMap_rightChebyshevKernel (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (q : ℕ)
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    flipConjMap (rightChebyshevKernel d₁ d₂ K q H) =
      leftChebyshevKernel d₂ d₁ (fun c ↦ flipConjMap (K c)) q (flipConjMap H) := by
  induction q using Nat.twoStepInduction with
  | zero => rfl
  | one => exact flipConjMap_rightShiftKernel d₁ d₂ K H
  | more q ih1 ih2 =>
    ext ⟨y, x⟩
    simp only [flipConjMap, ContinuousMap.coe_mk, rightChebyshevKernel_succ_succ,
      leftChebyshevKernel_succ_succ, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, star_sub, star_mul, star_ofNat]
    have hsh := ContinuousMap.congr_fun
      (flipConjMap_rightShiftKernel d₁ d₂ K (rightChebyshevKernel d₁ d₂ K (q + 1) H)) (y, x)
    have h1 := ContinuousMap.congr_fun ih1 (y, x)
    dsimp only [flipConjMap, ContinuousMap.coe_mk] at hsh ih2 h1
    rw [hsh, ih2, h1]
    ring

private theorem integrable_cont_mul_lp (d₁ d₂ : ℕ)
    (F : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (x : Fin d₁ → I)
    (ψ : Lp 𝕜 2 (unitCubeMeasure d₂)) :
    Integrable (fun y : Fin d₂ → I ↦ F (x, y) * ψ y) (unitCubeMeasure d₂) := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ F.continuous.continuousOn
  refine Integrable.mono'
    (((Lp.memLp ψ).integrable one_le_two).norm.const_mul C)
    ((F.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)) (.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC (x, y) (Set.mem_univ _)) (norm_nonneg _)

private theorem hilleTamarkinTwoCLM_add_cont (d₁ d₂ : ℕ)
    (F G : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    hilleTamarkinTwoCLM (fun x y ↦ (F + G) (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ (F + G)) =
      hilleTamarkinTwoCLM (fun x y ↦ F (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ F) +
        hilleTamarkinTwoCLM (fun x y ↦ G (x, y))
          (memLp_continuousMap_cube (p := 2) d₁ d₂ G) := by
  refine ContinuousLinearMap.ext fun ψ ↦ (hilleTamarkinTwoCLM_eq_iff _ _).2 ?_
  filter_upwards [Lp.coeFn_add
    (hilleTamarkinTwoCLM (fun x y ↦ F (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ F) ψ)
    (hilleTamarkinTwoCLM (fun x y ↦ G (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ G) ψ),
    coeFn_hilleTamarkinTwoCLM (fun x y ↦ F (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ F) ψ,
    coeFn_hilleTamarkinTwoCLM (fun x y ↦ G (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ G) ψ]
    with x hx hF hG
  rw [add_apply, hx, Pi.add_apply, hF, hG,
    ← integral_add (integrable_cont_mul_lp d₁ d₂ F x ψ) (integrable_cont_mul_lp d₁ d₂ G x ψ)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [add_mul]

private theorem hilleTamarkinTwoCLM_sub_cont (d₁ d₂ : ℕ)
    (F G : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    hilleTamarkinTwoCLM (fun x y ↦ (F - G) (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ (F - G)) =
      hilleTamarkinTwoCLM (fun x y ↦ F (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ F) -
        hilleTamarkinTwoCLM (fun x y ↦ G (x, y))
          (memLp_continuousMap_cube (p := 2) d₁ d₂ G) := by
  refine ContinuousLinearMap.ext fun ψ ↦ (hilleTamarkinTwoCLM_eq_iff _ _).2 ?_
  filter_upwards [Lp.coeFn_sub
    (hilleTamarkinTwoCLM (fun x y ↦ F (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ F) ψ)
    (hilleTamarkinTwoCLM (fun x y ↦ G (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ G) ψ),
    coeFn_hilleTamarkinTwoCLM (fun x y ↦ F (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ F) ψ,
    coeFn_hilleTamarkinTwoCLM (fun x y ↦ G (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ G) ψ]
    with x hx hF hG
  rw [sub_apply, hx, Pi.sub_apply, hF, hG,
    ← integral_sub (integrable_cont_mul_lp d₁ d₂ F x ψ) (integrable_cont_mul_lp d₁ d₂ G x ψ)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [sub_mul]

private theorem hilleTamarkinTwoCLM_smul_cont (d₁ d₂ : ℕ) (a : 𝕜)
    (F : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    hilleTamarkinTwoCLM (fun x y ↦ (a • F) (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ (a • F)) =
      a • hilleTamarkinTwoCLM (fun x y ↦ F (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ F) := by
  refine ContinuousLinearMap.ext fun ψ ↦ (hilleTamarkinTwoCLM_eq_iff _ _).2 ?_
  filter_upwards [Lp.coeFn_smul a
    (hilleTamarkinTwoCLM (fun x y ↦ F (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ F) ψ),
    coeFn_hilleTamarkinTwoCLM (fun x y ↦ F (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ F) ψ]
    with x hx hF
  rw [smul_apply, hx, Pi.smul_apply, hF, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [mul_assoc]

private theorem hilleTamarkinTwoCLM_sum_cont {α : Type*} (d₁ d₂ : ℕ) (s : Finset α)
    (F : α → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    hilleTamarkinTwoCLM (fun x y ↦ (∑ a ∈ s, F a) (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ (∑ a ∈ s, F a)) =
      ∑ a ∈ s, hilleTamarkinTwoCLM (fun x y ↦ F a (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (F a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ContinuousLinearMap.ext fun ψ ↦ (hilleTamarkinTwoCLM_eq_iff _ _).2 ?_
    filter_upwards [Lp.coeFn_zero 𝕜 2 (unitCubeMeasure d₁)] with x _
    simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hilleTamarkinTwoCLM_add_cont, ih]

private theorem comp_shiftedKernelOpLeft_eq (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    (shiftedKernelOpLeft (fun c x y ↦ K c (x, y))
      (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)) 0).comp
      (hilleTamarkinTwoCLM (fun x y ↦ H (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ H)) =
      hilleTamarkinTwoCLM (fun x y ↦ leftShiftKernel d₁ d₂ K H (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (leftShiftKernel d₁ d₂ K H)) := by
  let K_fn : ι → (Fin d₁ → I) → (Fin d₂ → I) → 𝕜 := fun c x y ↦ K c (x, y)
  have hK := fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)
  have hH := memLp_continuousMap_cube (p := 2) d₁ d₂ H
  refine ContinuousLinearMap.ext fun ψ ↦ Eq.symm <| (hilleTamarkinTwoCLM_eq_iff _ _).2 ?_
  let Tψ := hilleTamarkinTwoCLM (fun x y ↦ H (x, y)) hH ψ
  have hTψ : Tψ =ᵐ[unitCubeMeasure d₁] fun x ↦ ∫ y, H (x, y) * ψ y ∂(unitCubeMeasure d₂) :=
    coeFn_hilleTamarkinTwoCLM _ hH ψ
  have hGL : channelLeftGramOp K_fn hK Tψ =ᵐ[unitCubeMeasure d₁]
      fun x ↦ ∫ x', contLeftGramKernel d₁ d₂ K (x, x') * Tψ x' ∂(unitCubeMeasure d₁) := by
    rw [channelLeftGramOp_eq_hilleTamarkinTwoCLM K_fn hK]
    exact coeFn_hilleTamarkinTwoCLM _ (memLp_leftGramKernel K_fn hK) Tψ
  obtain ⟨M_G, hMG⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    (contLeftGramKernel d₁ d₂ K).continuous.continuousOn
  obtain ⟨M_H, hMH⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    H.continuous.continuousOn
  let c₀ : 𝕜 := ((2 * (kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂) K_fn)⁻¹ : ℝ) : 𝕜)
  filter_upwards [Lp.coeFn_sub ((2 : 𝕜) • traceNormKernelOpLeft K_fn hK 0 Tψ) Tψ,
    Lp.coeFn_smul (2 : 𝕜) (traceNormKernelOpLeft K_fn hK 0 Tψ),
    Lp.coeFn_smul (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂) K_fn +
      0 : ℝ)⁻¹ : ℝ) : 𝕜) (channelLeftGramOp K_fn hK Tψ),
    hTψ, hGL] with x hsub hsm1 hsm2 hx_Tψ hx_GL
  rw [ContinuousLinearMap.comp_apply, shiftedKernelOpLeft_def, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, hsub, Pi.sub_apply, hsm1, Pi.smul_apply,
    traceNormKernelOpLeft_def, smul_apply, hsm2, Pi.smul_apply, hx_Tψ, hx_GL]
  have hint_prod : Integrable
      (uncurry fun (x' : Fin d₁ → I) (y : Fin d₂ → I) ↦
        contLeftGramKernel d₁ d₂ K (x, x') * (H (x', y) * ψ y))
      ((unitCubeMeasure d₁).prod (unitCubeMeasure d₂)) := by
    have hae : AEStronglyMeasurable
        (uncurry fun (x' : Fin d₁ → I) (y : Fin d₂ → I) ↦
          contLeftGramKernel d₁ d₂ K (x, x') * (H (x', y) * ψ y))
        ((unitCubeMeasure d₁).prod (unitCubeMeasure d₂)) :=
      ((contLeftGramKernel d₁ d₂ K).continuous.comp
        (continuous_const.prodMk continuous_fst)).aestronglyMeasurable.mul
        ((H.continuous.aestronglyMeasurable).mul (Lp.aestronglyMeasurable ψ).comp_snd)
    have hψ_int : Integrable (fun p : (Fin d₁ → I) × (Fin d₂ → I) ↦ ‖ψ p.2‖)
        ((unitCubeMeasure d₁).prod (unitCubeMeasure d₂)) :=
      ((Lp.memLp ψ).integrable one_le_two).norm.comp_snd (unitCubeMeasure d₁)
    refine Integrable.mono' (hψ_int.const_mul (max M_G 0 * max M_H 0))
      hae (.of_forall fun ⟨x', y⟩ ↦ ?_)
    simp only [uncurry, norm_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((hMG (x, x') (Set.mem_univ _)).trans (le_max_left _ _))
        ((hMH (x', y) (Set.mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
      (norm_nonneg _)
  have hswap : ∫ x' : Fin d₁ → I, contLeftGramKernel d₁ d₂ K (x, x') * Tψ x' ∂(unitCubeMeasure d₁) =
      ∫ y : Fin d₂ → I,
        (∫ x' : Fin d₁ → I, contLeftGramKernel d₁ d₂ K (x, x') * H (x', y) ∂(unitCubeMeasure d₁)) *
          ψ y ∂(unitCubeMeasure d₂) := by
    rw [integral_congr_ae (hTψ.mono fun x' hx' ↦ by rw [hx'])]
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x' ↦ by ring)
  have hint_left : Integrable (fun y : Fin d₂ → I ↦
      c₀ * (∫ x' : Fin d₁ → I, contLeftGramKernel d₁ d₂ K (x, x') * H (x', y)
        ∂(unitCubeMeasure d₁)) * ψ y) (unitCubeMeasure d₂) := by
    have hc_cont : Continuous fun y : Fin d₂ → I ↦
        c₀ * ∫ x' : Fin d₁ → I, contLeftGramKernel d₁ d₂ K (x, x') * H (x', y)
          ∂(unitCubeMeasure d₁) := by
      let F : C((Fin d₂ → I) × (Fin d₁ → I), 𝕜) :=
        { toFun := fun q ↦ contLeftGramKernel d₁ d₂ K (x, q.2) * H (q.2, q.1)
          continuous_toFun := by fun_prop }
      exact continuous_const.mul ((tendstoUniformly_midpointGrid_integral d₁ F).continuous
        (Filter.Eventually.of_forall fun m₁ ↦ by fun_prop).frequently)
    exact integrable_cont_mul_lp d₁ d₂ ⟨_, hc_cont.comp continuous_snd⟩ x ψ
  have hc₀_eq : (2 : 𝕜) * (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂) K_fn +
      0 : ℝ)⁻¹ : ℝ) : 𝕜) = c₀ := by
    simp only [c₀, add_zero, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
  rw [hswap, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc₀_eq, ← integral_const_mul]
  simp_rw [← mul_assoc]
  rw [← integral_sub hint_left (integrable_cont_mul_lp d₁ d₂ H x ψ)]
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).symm
  simp only [leftShiftKernel_apply, leftTraceNormKernel_apply, contLeftGramKernel_apply, c₀]
  push_cast
  ring

private theorem comp_clmChebyshevEval_shiftedKernelOpLeft (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (p : ℕ)
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    (clmChebyshevEval (shiftedKernelOpLeft (fun c x y ↦ K c (x, y))
      (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)) 0) p).comp
      (hilleTamarkinTwoCLM (fun x y ↦ H (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ H)) =
      hilleTamarkinTwoCLM (fun x y ↦ leftChebyshevKernel d₁ d₂ K p H (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (leftChebyshevKernel d₁ d₂ K p H)) := by
  induction p using Nat.twoStepInduction with
  | zero => ext ψ; simp [clmChebyshevEval_zero, leftChebyshevKernel_zero]
  | one =>
    rw [clmChebyshevEval_one, leftChebyshevKernel_one]
    exact comp_shiftedKernelOpLeft_eq d₁ d₂ K H
  | more p ih1 ih2 =>
    let A := shiftedKernelOpLeft (fun c x y ↦ K c (x, y))
      (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)) 0
    let T_H := hilleTamarkinTwoCLM (fun x y ↦ H (x, y)) (memLp_continuousMap_cube (p := 2) d₁ d₂ H)
    change (clmChebyshevEval A (p + 2)).comp T_H = _
    rw [clmChebyshevEval_succ_succ, leftChebyshevKernel_succ_succ]
    have hmul : (2 * A * clmChebyshevEval A (p + 1)).comp T_H =
        (2 : 𝕜) • (A.comp ((clmChebyshevEval A (p + 1)).comp T_H)) := by
      ext ψ; simp [two_mul, two_smul]
    rw [ContinuousLinearMap.sub_comp, hmul, ih1, ih2, comp_shiftedKernelOpLeft_eq,
      ← hilleTamarkinTwoCLM_smul_cont, ← hilleTamarkinTwoCLM_sub_cont]

private theorem comp_clmChebyshevEval_shiftedKernelOpRight (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (q : ℕ)
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) :
    (hilleTamarkinTwoCLM (fun x y ↦ H (x, y))
      (memLp_continuousMap_cube (p := 2) d₁ d₂ H)).comp
      (clmChebyshevEval (shiftedKernelOpRight (fun c x y ↦ K c (x, y))
        (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)) 0) q) =
      hilleTamarkinTwoCLM (fun x y ↦ rightChebyshevKernel d₁ d₂ K q H (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (rightChebyshevKernel d₁ d₂ K q H)) := by
  let K_fn : ι → (Fin d₁ → I) → (Fin d₂ → I) → 𝕜 := fun c x y ↦ K c (x, y)
  have hK := fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)
  let K_flip : ι → C((Fin d₂ → I) × (Fin d₁ → I), 𝕜) := fun c ↦ flipConjMap (K c)
  have hAR_eq : shiftedKernelOpRight K_fn hK 0 =
      shiftedKernelOpLeft (fun c y x ↦ K_flip c (y, x))
        (fun c ↦ memLp_continuousMap_cube (p := 2) d₂ d₁ (K_flip c)) 0 := by
    have hE : kernelEnergy (unitCubeMeasure d₂) (unitCubeMeasure d₁)
        (fun c y x ↦ K_flip c (y, x)) =
        kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂) K_fn :=
      kernelEnergy_conj_swap (μ₁ := unitCubeMeasure d₁) (μ₂ := unitCubeMeasure d₂) K_fn
    have hG : channelRightGramOp K_fn hK = channelLeftGramOp (fun c y x ↦ K_flip c (y, x))
        (fun c ↦ memLp_continuousMap_cube (p := 2) d₂ d₁ (K_flip c)) := by
      rw [channelRightGramOp_eq_left K_fn hK]; rfl
    rw [shiftedKernelOpRight_def, shiftedKernelOpLeft_def, traceNormKernelOpRight_def,
      traceNormKernelOpLeft_def, hE, hG]
  let LHS := (hilleTamarkinTwoCLM (fun x y ↦ H (x, y))
    (memLp_continuousMap_cube (p := 2) d₁ d₂ H)).comp
    (clmChebyshevEval (shiftedKernelOpRight K_fn hK 0) q)
  let RHS := hilleTamarkinTwoCLM (fun x y ↦ rightChebyshevKernel d₁ d₂ K q H (x, y))
    (memLp_continuousMap_cube (p := 2) d₁ d₂ (rightChebyshevKernel d₁ d₂ K q H))
  have hadj : LHS.adjoint = RHS.adjoint := by
    dsimp only [LHS, RHS]
    rw [ContinuousLinearMap.adjoint_comp, adjoint_clmChebyshevEval,
      (isSelfAdjoint_shiftedKernelOpRight K_fn hK 0).adjoint_eq,
      adjoint_hilleTamarkinTwoCLM _ (memLp_continuousMap_cube (p := 2) d₁ d₂ H),
      adjoint_hilleTamarkinTwoCLM _
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (rightChebyshevKernel d₁ d₂ K q H)), hAR_eq]
    have h1 : hilleTamarkinTwoCLM (fun y x ↦ star (H (x, y)))
        (memLp_conj_swap (memLp_continuousMap_cube (p := 2) d₁ d₂ H)) =
        hilleTamarkinTwoCLM (fun y x ↦ flipConjMap H (y, x))
          (memLp_continuousMap_cube (p := 2) d₂ d₁ (flipConjMap H)) :=
      hilleTamarkinTwoCLM_congr_ae _ _ (.of_forall fun ⟨_, _⟩ ↦ rfl)
    rw [h1, comp_clmChebyshevEval_shiftedKernelOpLeft d₂ d₁ K_flip q (flipConjMap H)]
    exact hilleTamarkinTwoCLM_congr_ae _ _ (.of_forall fun ⟨y, x⟩ ↦
      (ContinuousMap.congr_fun (flipConjMap_rightChebyshevKernel d₁ d₂ K q H) (y, x)).symm)
  calc LHS = LHS.adjoint.adjoint := (ContinuousLinearMap.adjoint_adjoint _).symm
    _ = RHS.adjoint.adjoint := by rw [hadj]
    _ = RHS := ContinuousLinearMap.adjoint_adjoint _

/-- Operator-kernel correspondence for `iteratedContinuousKernel`: the two-sided Hilbert-Schmidt
operator product `T_p(A_L(K, 0)) T_{K_c} T_q(A_R(K, 0))` equals the Hilbert-Schmidt integral
operator of `iteratedContinuousKernel d₁ d₂ K c p q`. -/
theorem hilleTamarkinTwoCLM_iteratedContinuousKernel (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (c : ι) (p q : ℕ) :
    (clmChebyshevEval (shiftedKernelOpLeft (fun c x y ↦ K c (x, y))
      (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)) 0) p).comp
      ((hilleTamarkinTwoCLM (fun x y ↦ K c (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (K c))).comp
        (clmChebyshevEval (shiftedKernelOpRight (fun c x y ↦ K c (x, y))
          (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c)) 0) q)) =
      hilleTamarkinTwoCLM (fun x y ↦ iteratedContinuousKernel d₁ d₂ K c p q (x, y))
        (memLp_continuousMap_cube (p := 2) d₁ d₂ (iteratedContinuousKernel d₁ d₂ K c p q)) := by
  rw [← ContinuousLinearMap.comp_assoc,
    comp_clmChebyshevEval_shiftedKernelOpLeft d₁ d₂ K p (K c),
    comp_clmChebyshevEval_shiftedKernelOpRight d₁ d₂ K q (leftChebyshevKernel d₁ d₂ K p (K c)),
    iteratedContinuousKernel_def]

end IteratedContinuousKernels

/-! ### 2. Function-Space GCNO Linear Core and Operator-Norm Stability -/

section FunctionSpaceGCNO

/-- Continuous integral kernel on `[0, 1]¹ × [0, 1]¹` of the function-space GCNO linear core
for a continuous multi-channel feature field `X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)`. -/
def continuumGCNOKernel {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) :
    C((Fin 1 → I) × (Fin 1 → I), ℂ) :=
  ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
    Θ o c p q • iteratedContinuousKernel 1 1 X c p q

/-- Definitional expansion of `continuumGCNOKernel`. -/
theorem continuumGCNOKernel_def {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) :
    continuumGCNOKernel Θ X o =
      ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q • iteratedContinuousKernel 1 1 X c p q := by rfl

/-- Pointwise evaluation of `continuumGCNOKernel`. -/
@[simp, grind =]
theorem continuumGCNOKernel_apply {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) (u v : Fin 1 → I) :
    continuumGCNOKernel Θ X o (u, v) =
      ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q * iteratedContinuousKernel 1 1 X c p q (u, v) := by
  simp [continuumGCNOKernel_def, ContinuousMap.coe_sum]

/-- Continuum `L²` bilateral Gramian-Chebyshev operator
`∑_{c, p, q} Θ_{o, c, p, q} T_p(A_r[X]) T_{X_c} T_q(A_t[X])` acting on
`Lp ℂ 2 (unitCubeMeasure 1)`. -/
def continuumGCNOOp {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) :
    Lp ℂ 2 (unitCubeMeasure 1) →L[ℂ] Lp ℂ 2 (unitCubeMeasure 1) :=
  let X_fn : Fin C_in → (Fin 1 → I) → (Fin 1 → I) → ℂ := fun c u v ↦ X c (u, v)
  have hX : ∀ c, MemLp (uncurry (X_fn c)) 2 ((unitCubeMeasure 1).prod (unitCubeMeasure 1)) :=
    fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (X c)
  ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
    Θ o c p q •
      ((clmChebyshevEval (shiftedKernelOpLeft X_fn hX 0) p).comp
        ((hilleTamarkinTwoCLM (X_fn c) (hX c)).comp
          (clmChebyshevEval (shiftedKernelOpRight X_fn hX 0) q)))

/-- Definitional expansion of `continuumGCNOOp`. -/
theorem continuumGCNOOp_def {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) :
    continuumGCNOOp Θ X o =
      ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q •
          ((clmChebyshevEval
              (shiftedKernelOpLeft (fun c u v ↦ X c (u, v))
                (fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (X c)) 0) p).comp
            ((hilleTamarkinTwoCLM (fun u v ↦ X c (u, v))
                (memLp_continuousMap_cube (p := 2) 1 1 (X c))).comp
              (clmChebyshevEval
                (shiftedKernelOpRight (fun c u v ↦ X c (u, v))
                  (fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (X c)) 0) q))) := by rfl

/-- Operator-kernel correspondence for `continuumGCNOOp`: `continuumGCNOOp Θ X o` coincides with
the Hilbert-Schmidt integral operator `MeasureTheory.hilleTamarkinTwoCLM` induced by
`continuumGCNOKernel Θ X o`. -/
theorem continuumGCNOOp_eq_hilleTamarkinTwoCLM {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) :
    continuumGCNOOp Θ X o =
      hilleTamarkinTwoCLM (fun u v ↦ continuumGCNOKernel Θ X o (u, v))
        (memLp_continuousMap_cube (p := 2) 1 1 (continuumGCNOKernel Θ X o)) := by
  rw [continuumGCNOOp_def]
  simp_rw [hilleTamarkinTwoCLM_iteratedContinuousKernel 1 1 X, ← hilleTamarkinTwoCLM_smul_cont,
    ← hilleTamarkinTwoCLM_sum_cont]
  rfl

/-- Degree-independent operator-norm stability bound for the continuum `L²` GCNO core
`continuumGCNOOp Θ X o`. -/
theorem continuumGCNOOp_norm_le {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)) (o : Fin C_out) :
    let X_fn : Fin C_in → (Fin 1 → I) → (Fin 1 → I) → ℂ := fun c u v ↦ X c (u, v)
    let hX : ∀ c, MemLp (uncurry (X_fn c)) 2 ((unitCubeMeasure 1).prod (unitCubeMeasure 1)) :=
      fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (X c)
    ‖continuumGCNOOp Θ X o‖ ≤
      ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        ‖Θ o c p q‖ * ‖hilleTamarkinTwoCLM (X_fn c) (hX c)‖ := by
  intro X_fn hX
  rw [continuumGCNOOp_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hL := norm_clmChebyshevEval_shiftedKernelOpLeft_le_one X_fn hX le_rfl p
  have hR := norm_clmChebyshevEval_shiftedKernelOpRight_le_one X_fn hX le_rfl q
  calc ‖(clmChebyshevEval (shiftedKernelOpLeft X_fn hX 0) p).comp
          ((hilleTamarkinTwoCLM (X_fn c) (hX c)).comp
            (clmChebyshevEval (shiftedKernelOpRight X_fn hX 0) q))‖
      ≤ ‖clmChebyshevEval (shiftedKernelOpLeft X_fn hX 0) p‖ *
          ‖(hilleTamarkinTwoCLM (X_fn c) (hX c)).comp
            (clmChebyshevEval (shiftedKernelOpRight X_fn hX 0) q)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖hilleTamarkinTwoCLM (X_fn c) (hX c)‖ * 1) :=
        mul_le_mul hL ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hR (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = ‖hilleTamarkinTwoCLM (X_fn c) (hX c)‖ := by ring

end FunctionSpaceGCNO

/-! ### 3. Uniform Midpoint Grid Convergence of Bilateral Chebyshev Filters -/

section MidpointGridConvergence

/-- Midpoint grid discretization of a finite family of continuous kernels `K` on
`[0, 1]^{d₁} × [0, 1]^{d₂}` into `m₁^{d₁} × m₂^{d₂}` matrices. -/
def quadratureKernelMatrix {𝕜 ι : Type*} [TopologicalSpace 𝕜] (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (m₁ m₂ : ℕ) :
    ι → Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜 :=
  fun c i j ↦ K c (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)

/-- Definitional expansion of `quadratureKernelMatrix`. -/
theorem quadratureKernelMatrix_def {𝕜 ι : Type*} [TopologicalSpace 𝕜] (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) (m₁ m₂ : ℕ) :
    quadratureKernelMatrix d₁ d₂ K m₁ m₂ =
      fun c i j ↦ K c (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j) := by rfl

/-- Entrywise evaluation of `quadratureKernelMatrix`. -/
@[simp, grind =]
theorem quadratureKernelMatrix_apply {𝕜 ι : Type*} [TopologicalSpace 𝕜] (d₁ d₂ : ℕ)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (m₁ m₂ : ℕ) (c : ι) (i : Fin (m₁ ^ d₁)) (j : Fin (m₂ ^ d₂)) :
    quadratureKernelMatrix d₁ d₂ K m₁ m₂ c i j =
      K c (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j) := by rfl

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private def ConvergesUniformlyOnGrid (d₁ d₂ : ℕ)
    (M : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜)
    (H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ m₁ m₂ : ℕ, N₀ ≤ m₁ → N₀ ≤ m₂ →
    ∀ (i : Fin (m₁ ^ d₁)) (j : Fin (m₂ ^ d₂)),
      ‖M m₁ m₂ i j - H (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ < δ

private theorem convergesUniformlyOnGrid_sub {d₁ d₂ : ℕ}
    {M₁ M₂ : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜}
    {H₁ H₂ : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)}
    (h₁ : ConvergesUniformlyOnGrid d₁ d₂ M₁ H₁) (h₂ : ConvergesUniformlyOnGrid d₁ d₂ M₂ H₂) :
    ConvergesUniformlyOnGrid d₁ d₂ (fun m₁ m₂ ↦ M₁ m₁ m₂ - M₂ m₁ m₂) (H₁ - H₂) := by
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := h₁ (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := h₂ (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
  have h1 := hN₁ m₁ m₂ (le_trans (le_max_left _ _) hm₁) (le_trans (le_max_left _ _) hm₂) i j
  have h2 := hN₂ m₁ m₂ (le_trans (le_max_right _ _) hm₁) (le_trans (le_max_right _ _) hm₂) i j
  calc ‖(M₁ m₁ m₂ - M₂ m₁ m₂) i j - (H₁ - H₂) (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖
      = ‖(M₁ m₁ m₂ i j - H₁ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)) -
          (M₂ m₁ m₂ i j - H₂ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j))‖ := by
        congr 1; simp; ring
    _ ≤ ‖M₁ m₁ m₂ i j - H₁ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ +
          ‖M₂ m₁ m₂ i j - H₂ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ := norm_sub_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

private theorem convergesUniformlyOnGrid_smul {d₁ d₂ : ℕ} (a : 𝕜)
    {M : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜}
    {H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)}
    (hM : ConvergesUniformlyOnGrid d₁ d₂ M H) :
    ConvergesUniformlyOnGrid d₁ d₂ (fun m₁ m₂ ↦ a • M m₁ m₂) (a • H) := by
  intro δ hδ
  by_cases ha : a = 0
  · exact ⟨0, fun _ _ _ _ _ _ ↦ by simpa [ha] using hδ⟩
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
    obtain ⟨N₀, hN₀⟩ := hM (δ / ‖a‖) (div_pos hδ ha_pos)
    refine ⟨N₀, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
    calc ‖(a • M m₁ m₂) i j - (a • H) (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖
        = ‖a * (M m₁ m₂ i j - H (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j))‖ := by
          congr 1; simp [mul_sub]
      _ = ‖a‖ * ‖M m₁ m₂ i j - H (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ := norm_mul _ _
      _ < ‖a‖ * (δ / ‖a‖) := mul_lt_mul_of_pos_left (hN₀ m₁ m₂ hm₁ hm₂ i j) ha_pos
      _ = δ := mul_div_cancel₀ δ ha_pos.ne'

private theorem convergesUniformlyOnGrid_leftTraceNorm_aux (d₁ d₂ d₃ : ℕ) (hd₂ : 0 < d₂)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (hE : 0 < kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))
    {ε : ℝ} (hε : 0 ≤ ε)
    {H : C((Fin d₁ → I) × (Fin d₃ → I), 𝕜)}
    {M : ∀ m₁ m₃ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₃ ^ d₃)) 𝕜}
    (hM : ConvergesUniformlyOnGrid d₁ d₃ M H) :
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ m₁ m₂ m₃ : ℕ, N₀ ≤ m₁ → N₀ ≤ m₂ → N₀ ≤ m₃ →
      ∀ (i : Fin (m₁ ^ d₁)) (j : Fin (m₃ ^ d₃)),
        ‖(traceNormOp (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε *
            M m₁ m₃) i j -
          leftTraceNormKernel d₁ d₂ d₃ K H (midpointGrid d₁ m₁ i, midpointGrid d₃ m₃ j)‖ < δ := by
  intro δ hδ
  set E := kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂) (fun c x y ↦ K c (x, y))
  obtain ⟨M_K_raw, hMK_raw⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    (continuous_pi fun c : ι ↦ (K c).continuous).continuousOn
  let M_K := max M_K_raw 0
  have hMK : ∀ c p, ‖K c p‖ ≤ M_K := fun c p ↦
    ((norm_le_pi_norm (fun c' ↦ K c' p) c).trans (hMK_raw p (Set.mem_univ _))).trans
      (le_max_left _ _)
  obtain ⟨M_H_raw, hMH_raw⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    H.continuous.continuousOn
  let M_H := max M_H_raw 0
  have hMH : ∀ p, ‖H p‖ ≤ M_H := fun p ↦ (hMH_raw p (Set.mem_univ _)).trans (le_max_left _ _)
  let F_I : C(((Fin d₁ → I) × (Fin d₃ → I)) × (Fin d₁ → I), 𝕜) :=
    ⟨fun q ↦ contLeftGramKernel d₁ d₂ K (q.1.1, q.2) * H (q.2, q.1.2), by fun_prop⟩
  let I_exact : (Fin d₁ → I) → (Fin d₃ → I) → 𝕜 := fun a b ↦
    ∫ x' : Fin d₁ → I, contLeftGramKernel d₁ d₂ K (a, x') * H (x', b) ∂(unitCubeMeasure d₁)
  have hI_cont : Continuous fun p : (Fin d₁ → I) × (Fin d₃ → I) ↦ I_exact p.1 p.2 :=
    (tendstoUniformly_midpointGrid_integral d₁ F_I).continuous
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop).frequently
  obtain ⟨M_I_raw, hMI_raw⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    hI_cont.continuousOn
  let M_I := max M_I_raw 0
  have hMI : ∀ a b, ‖I_exact a b‖ ≤ M_I := fun a b ↦
    (hMI_raw (a, b) (Set.mem_univ _)).trans (le_max_left _ _)
  let G_disc : ℕ → (Fin d₁ → I) → (Fin d₁ → I) → 𝕜 := fun m₂ a b ↦
    ((m₂ : ℝ) ^ d₂)⁻¹ • ∑ k : Fin (m₂ ^ d₂), ∑ c : ι,
      K c (a, midpointGrid d₂ m₂ k) * star (K c (b, midpointGrid d₂ m₂ k))
  let F_G : C(((Fin d₁ → I) × (Fin d₁ → I)) × (Fin d₂ → I), 𝕜) :=
    ⟨fun q ↦ ∑ c : ι, K c (q.1.1, q.2) * star (K c (q.1.2, q.2)), by fun_prop⟩
  have hG_unif : ∀ η : ℝ, 0 < η → ∃ N_G : ℕ, ∀ m₂ ≥ N_G, ∀ a b,
      ‖G_disc m₂ a b - contLeftGramKernel d₁ d₂ K (a, b)‖ < η := fun η hη ↦ by
    obtain ⟨N_G, hNG⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 (tendstoUniformly_midpointGrid_integral d₂ F_G)) η hη)
    refine ⟨N_G, fun m₂ hm₂ a b ↦ ?_⟩
    have h1 := hNG m₂ hm₂ (a, b)
    have hsum : (∫ y : Fin d₂ → I, ∑ c : ι, K c (a, y) * star (K c (b, y)) ∂(unitCubeMeasure d₂)) =
        contLeftGramKernel d₁ d₂ K (a, b) := by
      rw [contLeftGramKernel_apply, leftGramKernel_apply]
      exact integral_finsetSum Finset.univ fun c _ ↦
        Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm] at h1
    dsimp only [F_G] at h1
    change ‖∫ y : Fin d₂ → I, ∑ c : ι, K c (a, y) * star (K c (b, y)) ∂(unitCubeMeasure d₂) -
      G_disc m₂ a b‖ < η at h1
    rwa [hsum, norm_sub_rev] at h1
  have hI_unif : ∀ η : ℝ, 0 < η → ∃ N_I : ℕ, ∀ m₁ ≥ N_I, ∀ a b,
      ‖((m₁ : ℝ) ^ d₁)⁻¹ • ∑ i' : Fin (m₁ ^ d₁),
          contLeftGramKernel d₁ d₂ K (a, midpointGrid d₁ m₁ i') *
            H (midpointGrid d₁ m₁ i', b) - I_exact a b‖ < η := fun η hη ↦ by
    obtain ⟨N_I, hNI⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 (tendstoUniformly_midpointGrid_integral d₁ F_I)) η hη)
    refine ⟨N_I, fun m₁ hm₁ a b ↦ ?_⟩
    have h1 := hNI m₁ hm₁ (a, b)
    rw [dist_eq_norm] at h1
    dsimp only [F_I] at h1
    change ‖I_exact a b - ((m₁ : ℝ) ^ d₁)⁻¹ • ∑ i' : Fin (m₁ ^ d₁),
      contLeftGramKernel d₁ d₂ K (a, midpointGrid d₁ m₁ i') *
        H (midpointGrid d₁ m₁ i', b)‖ < η at h1
    rwa [norm_sub_rev] at h1
  let F_D : C(Unit × (Fin d₁ → I), 𝕜) :=
    ⟨fun q ↦ contLeftGramKernel d₁ d₂ K (q.2, q.2), by fun_prop⟩
  have hD_unif : ∀ η : ℝ, 0 < η → ∃ N_D : ℕ, ∀ m₁ ≥ N_D,
      ‖((m₁ : ℝ) ^ d₁)⁻¹ • ∑ i' : Fin (m₁ ^ d₁),
          contLeftGramKernel d₁ d₂ K (midpointGrid d₁ m₁ i', midpointGrid d₁ m₁ i') -
        (E : 𝕜)‖ < η := fun η hη ↦ by
    obtain ⟨N_D, hND⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 (tendstoUniformly_midpointGrid_integral d₁ F_D)) η hη)
    refine ⟨N_D, fun m₁ hm₁ ↦ ?_⟩
    have hdiag := integral_diag_leftGramKernel
      (fun c ↦ memLp_continuousMap_cube (p := 2) d₁ d₂ (K c))
    have h1 := hND m₁ hm₁ ()
    rw [dist_eq_norm] at h1
    dsimp only [F_D] at h1
    simp_rw [ContinuousMap.coe_mk, contLeftGramKernel_apply] at h1
    rw [hdiag] at h1
    change ‖(E : 𝕜) - ((m₁ : ℝ) ^ d₁)⁻¹ • ∑ i' : Fin (m₁ ^ d₁),
      contLeftGramKernel d₁ d₂ K (midpointGrid d₁ m₁ i', midpointGrid d₁ m₁ i')‖ < η at h1
    rwa [norm_sub_rev] at h1
  let C_row : ℝ := (E / 2)⁻¹ * (Fintype.card ι * M_K ^ 2 + ε)
  have hCrow_nn : 0 ≤ C_row := by positivity
  let α : ℝ := (2 / E) * (1 + E⁻¹ * M_I)
  have hα_pos : 0 < α := by positivity
  let η₁ : ℝ := min (E / 4) (δ / (8 * α * (M_H + 1)))
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  let η₂ : ℝ := min (E / 4) (δ / (8 * α))
  have hη₂ : 0 < η₂ := lt_min (by positivity) (by positivity)
  obtain ⟨N_G, hNG⟩ := hG_unif η₁ hη₁
  obtain ⟨N_I, hNI⟩ := hI_unif η₂ hη₂
  obtain ⟨N_D, hND⟩ := hD_unif η₂ hη₂
  obtain ⟨N_M, hNM⟩ := hM (δ / (2 * (C_row + 1))) (by positivity)
  obtain ⟨N_eps, hNeps⟩ := exists_nat_one_div_lt
    (show 0 < δ / (8 * α * (ε * (M_H + 1) + 1)) by positivity)
  refine ⟨max (max (max N_G N_I) (max N_D N_M)) (N_eps + 1),
    fun m₁ m₂ m₃ hm₁ hm₂ hm₃ i j ↦ ?_⟩
  obtain ⟨hm₁_1, hm₂_1, hm₁_I, hm₁_D, hm₁_M, hm₃_M, hm₂_G, hm₂_eps⟩ :
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ N_I ≤ m₁ ∧ N_D ≤ m₁ ∧ N_M ≤ m₁ ∧ N_M ≤ m₃ ∧ N_G ≤ m₂ ∧
        N_eps + 1 ≤ m₂ := by omega
  let N₁ := m₁ ^ d₁
  let N₂ := m₂ ^ d₂
  have hm₁_pos : 0 < m₁ := hm₁_1
  have hm₂_pos : 0 < m₂ := hm₂_1
  have hN₁_pos : 0 < N₁ := Nat.pow_pos hm₁_pos
  have hN₂_pos : 0 < N₂ := Nat.pow_pos hm₂_pos
  have hN₁R : (0 : ℝ) < N₁ := by exact_mod_cast hN₁_pos
  have hN₂R : (0 : ℝ) < N₂ := by exact_mod_cast hN₂_pos
  have hm₂d₂_pos : (0 : ℝ) < (m₂ : ℝ) ^ d₂ := pow_pos (by exact_mod_cast hm₂_pos) d₂
  have hm₂_le_N₂ : (m₂ : ℝ) ≤ N₂ := by exact_mod_cast Nat.le_self_pow hd₂.ne' m₂
  have hN₁_ge_one : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁_pos
  let x := midpointGrid d₁ m₁
  let y := midpointGrid d₂ m₂
  let z := midpointGrid d₃ m₃
  let K_grid := quadratureKernelMatrix d₁ d₂ K m₁ m₂
  let B := traceNormOp (channelLeftGram K_grid) ε
  let H_grid : Matrix (Fin N₁) (Fin (m₃ ^ d₃)) 𝕜 := Matrix.of fun i' j' ↦ H (x i', z j')
  let D_real : ℝ := (N₁ : ℝ)⁻¹ * ∑ i' : Fin N₁, (N₂ : ℝ)⁻¹ * ∑ k : Fin N₂, ∑ c : ι,
    ‖K c (x i', y k)‖ ^ 2
  let D_den : 𝕜 := (N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁, G_disc m₂ (x i') (x i')
  have hD_eq_real : D_den = (D_real : 𝕜) := by
    simp only [D_den, D_real, G_disc, N₂, y, Nat.cast_pow, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_mul, RCLike.ofReal_sum, RCLike.ofReal_inv, RCLike.ofReal_pow,
      RCLike.ofReal_natCast]
    simp_rw [RCLike.star_def, RCLike.mul_conj]
  have hD_err : ‖D_den - (E : 𝕜)‖ < η₁ + η₂ := by
    have hsplit : D_den - (E : 𝕜) =
        ((N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁,
          (G_disc m₂ (x i') (x i') - contLeftGramKernel d₁ d₂ K (x i', x i'))) +
        (((N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁, contLeftGramKernel d₁ d₂ K (x i', x i')) - (E : 𝕜)) := by
      simp only [D_den, Finset.sum_sub_distrib, RCLike.real_smul_eq_coe_mul]
      ring
    have ht1 : ‖(N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁,
        (G_disc m₂ (x i') (x i') - contLeftGramKernel d₁ d₂ K (x i', x i'))‖ ≤ η₁ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN₁R.le)]
      calc (N₁ : ℝ)⁻¹ * ‖∑ i' : Fin N₁,
              (G_disc m₂ (x i') (x i') - contLeftGramKernel d₁ d₂ K (x i', x i'))‖
          ≤ (N₁ : ℝ)⁻¹ * ∑ i' : Fin N₁,
              ‖G_disc m₂ (x i') (x i') - contLeftGramKernel d₁ d₂ K (x i', x i')‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hN₁R.le)
        _ ≤ (N₁ : ℝ)⁻¹ * ∑ _ : Fin N₁, η₁ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i' _ ↦ (hNG m₂ hm₂_G (x i') (x i')).le)
              (inv_nonneg.2 hN₁R.le)
        _ = η₁ := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hN₁R.ne', one_mul]
    have hnd : ‖((N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁, contLeftGramKernel d₁ d₂ K (x i', x i')) -
        (E : 𝕜)‖ < η₂ := by
      simpa only [N₁, x, Nat.cast_pow] using hND m₁ hm₁_D
    exact (hsplit ▸ norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ht1 hnd)
  have hD_low : E / 2 < D_real := by
    have h1 : ‖D_den - (E : 𝕜)‖ = |D_real - E| := by
      rw [hD_eq_real, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
    have h2 : η₁ + η₂ ≤ E / 4 + E / 4 := add_le_add (min_le_left _ _) (min_le_left _ _)
    rw [h1] at hD_err
    have habs1 := (abs_lt.1 hD_err).1
    linarith only [habs1, h2]
  have heps_N2_nn : 0 ≤ ε / N₂ := by positivity
  have hden_pos : 0 < D_real + ε / N₂ :=
    add_pos_of_pos_of_nonneg (lt_trans (half_pos hE) hD_low) heps_N2_nn
  let den : 𝕜 := D_den + ((ε / N₂ : ℝ) : 𝕜)
  have hden_eq_real : den = ((D_real + ε / N₂ : ℝ) : 𝕜) := by
    simp only [den, hD_eq_real, RCLike.ofReal_add, RCLike.ofReal_div, RCLike.ofReal_natCast]
  have hden_norm : E / 2 < ‖den‖ := by
    rw [hden_eq_real, RCLike.norm_ofReal, abs_of_pos hden_pos]
    exact lt_of_lt_of_le hD_low (le_add_of_nonneg_right heps_N2_nn)
  have hG_bound : ∀ a b, ‖G_disc m₂ a b‖ ≤ Fintype.card ι * M_K ^ 2 := fun a b ↦ by
    dsimp only [G_disc]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm₂d₂_pos.le)]
    calc ((m₂ : ℝ) ^ d₂)⁻¹ * ‖∑ k : Fin (m₂ ^ d₂), ∑ c : ι, K c (a, y k) * star (K c (b, y k))‖
        ≤ ((m₂ : ℝ) ^ d₂)⁻¹ *
            ∑ k : Fin (m₂ ^ d₂), ∑ c : ι, ‖K c (a, y k) * star (K c (b, y k))‖ :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
            (inv_nonneg.2 hm₂d₂_pos.le)
      _ ≤ ((m₂ : ℝ) ^ d₂)⁻¹ * ∑ _ : Fin (m₂ ^ d₂), ∑ _ : ι, M_K ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun c _ ↦ ?_) (inv_nonneg.2 hm₂d₂_pos.le)
          rw [norm_mul, norm_star, sq]
          exact mul_le_mul (hMK c (a, y k)) (hMK c (b, y k)) (norm_nonneg _) (le_max_right _ _)
      _ = Fintype.card ι * M_K ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Fintype.card_fin, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ hm₂d₂_pos.ne', one_mul]
  have htr_K : (channelLeftGram K_grid + (ε : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)).trace =
      ((N₁ * N₂ : ℝ) : 𝕜) * den := by
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    have htrG : (channelLeftGram K_grid).trace = ((N₁ * N₂ : ℝ) : 𝕜) * D_den := by
      dsimp only [Matrix.trace, Matrix.diag_apply, D_den, G_disc, N₁, N₂, x]
      simp_rw [channelLeftGram_apply, K_grid, quadratureKernelMatrix_apply]
      simp only [RCLike.real_smul_eq_coe_mul]
      push_cast
      have hN₁_ne : ((m₁ : 𝕜) ^ d₁) ≠ 0 := pow_ne_zero d₁ (Nat.cast_ne_zero.2 hm₁_pos.ne')
      have hN₂_ne : ((m₂ : 𝕜) ^ d₂) ≠ 0 := pow_ne_zero d₂ (Nat.cast_ne_zero.2 hm₂_pos.ne')
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm]
      field_simp
    rw [htrG]
    dsimp only [den, N₁, N₂]
    push_cast
    have hN₁_ne : ((m₁ : 𝕜) ^ d₁) ≠ 0 := pow_ne_zero d₁ (Nat.cast_ne_zero.2 hm₁_pos.ne')
    have hN₂_ne : ((m₂ : 𝕜) ^ d₂) ≠ 0 := pow_ne_zero d₂ (Nat.cast_ne_zero.2 hm₂_pos.ne')
    field_simp
  have hB_entry : ∀ i' i'' : Fin N₁,
      B i' i'' = den⁻¹ * (((N₁ : ℝ)⁻¹ : 𝕜) * G_disc m₂ (x i') (x i'') +
        if i' = i'' then ((ε / (N₁ * N₂) : ℝ) : 𝕜) else 0) := fun i' i'' ↦ by
    dsimp only [B]
    have htr_eq : (channelLeftGram K_grid).trace + (Fintype.card (Fin N₁) : 𝕜) * (ε : 𝕜) =
        ((N₁ * N₂ : ℝ) : 𝕜) * den := by
      rw [← htr_K, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, mul_comm]
    rw [traceNormOp_apply, htr_eq, channelLeftGram_apply]
    dsimp only [K_grid, G_disc, N₁, N₂, x]
    simp_rw [quadratureKernelMatrix_apply]
    simp only [RCLike.real_smul_eq_coe_mul]
    push_cast
    rw [Finset.sum_comm]
    have hN₁_ne : ((m₁ : 𝕜) ^ d₁) ≠ 0 := pow_ne_zero d₁ (Nat.cast_ne_zero.2 hm₁_pos.ne')
    have hN₂_ne : ((m₂ : 𝕜) ^ d₂) ≠ 0 := pow_ne_zero d₂ (Nat.cast_ne_zero.2 hm₂_pos.ne')
    have hden_ne : den ≠ 0 := norm_ne_zero_iff.1 (by linarith only [hden_norm, hE])
    split_ifs
    · field_simp
    · field_simp; ring
  have hB_row : ∑ i' : Fin N₁, ‖B i i'‖ ≤ C_row := by
    have hden_inv : ‖den⁻¹‖ ≤ (E / 2)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hden_norm.le
    calc ∑ i' : Fin N₁, ‖B i i'‖
        ≤ ∑ i' : Fin N₁, ‖den⁻¹‖ * ((N₁ : ℝ)⁻¹ * ‖G_disc m₂ (x i) (x i')‖ +
            if i = i' then ε / (N₁ * N₂) else 0) := by
          refine Finset.sum_le_sum fun i' _ ↦ ?_
          rw [hB_entry i i', norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (norm_nonneg _)
          · simp only [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hN₁R.le]
            rfl
          · split_ifs
            · rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
            · simp
      _ ≤ ‖den⁻¹‖ * (Fintype.card ι * M_K ^ 2 + ε / (N₁ * N₂)) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ (by simp)
          calc ∑ i' : Fin N₁, (N₁ : ℝ)⁻¹ * ‖G_disc m₂ (x i) (x i')‖
              ≤ ∑ _ : Fin N₁, (N₁ : ℝ)⁻¹ * (Fintype.card ι * M_K ^ 2) :=
                Finset.sum_le_sum fun i' _ ↦
                  mul_le_mul_of_nonneg_left (hG_bound (x i) (x i')) (inv_nonneg.2 hN₁R.le)
            _ = Fintype.card ι * M_K ^ 2 := by simp [← mul_assoc, hN₁R.ne']
      _ ≤ (E / 2)⁻¹ * (Fintype.card ι * M_K ^ 2 + ε) := by
          refine mul_le_mul hden_inv (add_le_add (le_refl _) ?_) (by positivity) (by positivity)
          have hm₂_ge_one : (1 : ℝ) ≤ m₂ := by exact_mod_cast hm₂_1
          have h12 : (1 : ℝ) ≤ N₁ * N₂ := by
            dsimp only [N₁, N₂] at hN₁_ge_one hm₂_le_N₂ ⊢
            nlinarith only [hN₁_ge_one, hm₂_le_N₂, hm₂_ge_one]
          exact div_le_self hε h12
  have hM_term : ‖(B * (M m₁ m₃ - H_grid)) i j‖ < δ / 2 := by
    rw [Matrix.mul_apply]
    calc ‖∑ i' : Fin N₁, B i i' * (M m₁ m₃ - H_grid) i' j‖
        ≤ ∑ i' : Fin N₁, ‖B i i'‖ * ‖M m₁ m₃ i' j - H (x i', z j)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_)
          rw [norm_mul, Matrix.sub_apply]
          dsimp only [H_grid]
          rw [Matrix.of_apply]
      _ ≤ ∑ i' : Fin N₁, ‖B i i'‖ * (δ / (2 * (C_row + 1))) :=
          Finset.sum_le_sum fun i' _ ↦
            mul_le_mul_of_nonneg_left (hNM m₁ m₃ hm₁_M hm₃_M i' j).le (norm_nonneg _)
      _ = (∑ i' : Fin N₁, ‖B i i'‖) * (δ / (2 * (C_row + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_row * (δ / (2 * (C_row + 1))) :=
          mul_le_mul_of_nonneg_right hB_row (by positivity)
      _ < δ / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hδ]
  let A_num : 𝕜 := (N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁, G_disc m₂ (x i) (x i') * H (x i', z j)
  let num : 𝕜 := A_num + ((ε / (N₁ * N₂) : ℝ) : 𝕜) * H (x i, z j)
  have hBH_eq : (B * H_grid) i j = den⁻¹ * num := by
    rw [Matrix.mul_apply]
    dsimp only [H_grid]
    simp_rw [Matrix.of_apply, hB_entry i _, mul_assoc, ← Finset.mul_sum, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, A_num, num, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_inv, Finset.mul_sum, mul_assoc]
    rfl
  have hA_err : ‖A_num - I_exact (x i) (z j)‖ < η₁ * M_H + η₂ := by
    have hsplit : A_num - I_exact (x i) (z j) =
        ((N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁,
          (G_disc m₂ (x i) (x i') - contLeftGramKernel d₁ d₂ K (x i, x i')) * H (x i', z j)) +
        (((N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁,
          contLeftGramKernel d₁ d₂ K (x i, x i') * H (x i', z j)) - I_exact (x i) (z j)) := by
      simp only [A_num, sub_mul, Finset.sum_sub_distrib, RCLike.real_smul_eq_coe_mul]
      ring
    have ht1 : ‖(N₁ : ℝ)⁻¹ • ∑ i' : Fin N₁,
        (G_disc m₂ (x i) (x i') - contLeftGramKernel d₁ d₂ K (x i, x i')) * H (x i', z j)‖ ≤
        η₁ * M_H := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN₁R.le)]
      calc (N₁ : ℝ)⁻¹ * ‖∑ i' : Fin N₁,
              (G_disc m₂ (x i) (x i') - contLeftGramKernel d₁ d₂ K (x i, x i')) * H (x i', z j)‖
          ≤ (N₁ : ℝ)⁻¹ * ∑ i' : Fin N₁,
              ‖G_disc m₂ (x i) (x i') - contLeftGramKernel d₁ d₂ K (x i, x i')‖ *
                ‖H (x i', z j)‖ := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ (norm_mul _ _).le))
              (inv_nonneg.2 hN₁R.le)
        _ ≤ (N₁ : ℝ)⁻¹ * ∑ _ : Fin N₁, η₁ * M_H :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i' _ ↦
              mul_le_mul (hNG m₂ hm₂_G (x i) (x i')).le (hMH (x i', z j))
                (norm_nonneg _) hη₁.le)
              (inv_nonneg.2 hN₁R.le)
        _ = η₁ * M_H := by simp [← mul_assoc, hN₁R.ne']
    have hni := hNI m₁ hm₁_I (x i) (z j)
    dsimp only [N₁, x] at hsplit ht1 hni ⊢
    push_cast at hsplit ht1 ⊢
    exact (hsplit ▸ norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ht1 hni)
  have h1m₂ : (1 : ℝ) / m₂ < δ / (8 * α * (ε * (M_H + 1) + 1)) := by
    have hle : (1 : ℝ) / m₂ ≤ 1 / (N_eps + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm₂_eps)
    exact hle.trans_lt (by simpa using hNeps)
  have h_rate : (ε * (M_H + 1) + 1) * (1 / (m₂ : ℝ)) < δ / (8 * α) := by
    calc (ε * (M_H + 1) + 1) * (1 / (m₂ : ℝ))
        < (ε * (M_H + 1) + 1) * (δ / (8 * α * (ε * (M_H + 1) + 1))) :=
          mul_lt_mul_of_pos_left h1m₂ (by positivity)
      _ = δ / (8 * α) := by
          have hpos : ε * (M_H + 1) + 1 ≠ 0 := by positivity
          field_simp
  have heps_m₂ : ε / m₂ < δ / (8 * α) := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [le_max_right M_H_raw 0, hε])
      (by positivity)).trans_lt h_rate
  have heps_MH : (ε / (N₁ * N₂)) * M_H < δ / (8 * α) := by
    have hdiv : ε / (N₁ * N₂) ≤ ε / m₂ :=
      div_le_div_of_nonneg_left hε (by positivity) (by nlinarith only [hN₁_ge_one, hm₂_le_N₂])
    have h1 : (ε / (N₁ * N₂)) * M_H ≤ (ε * (M_H + 1) + 1) * (1 / (m₂ : ℝ)) := by
      calc (ε / (N₁ * N₂)) * M_H ≤ (ε / m₂) * (M_H + 1) :=
            mul_le_mul hdiv (by linarith only) (le_max_right _ _) (div_nonneg hε (by positivity))
        _ = (ε * (M_H + 1)) * (1 / (m₂ : ℝ)) := by ring
        _ ≤ (ε * (M_H + 1) + 1) * (1 / (m₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    exact h1.trans_lt h_rate
  have hH_term : ‖(B * H_grid) i j - leftTraceNormKernel d₁ d₂ d₃ K H (x i, z j)‖ < δ / 2 := by
    simp only [leftTraceNormKernel_apply, contLeftGramKernel_apply]
    change ‖(B * H_grid) i j - ((E⁻¹ : ℝ) : 𝕜) * I_exact (x i) (z j)‖ < δ / 2
    have hden_ne : den ≠ 0 := norm_ne_zero_iff.1 (by linarith only [hden_norm, hE])
    have hE_ne : (E : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hE.ne'
    have hfrac : (B * H_grid) i j - ((E⁻¹ : ℝ) : 𝕜) * I_exact (x i) (z j) =
        den⁻¹ * ((num - I_exact (x i) (z j)) -
          (den - (E : 𝕜)) * (((E⁻¹ : ℝ) : 𝕜) * I_exact (x i) (z j))) := by
      rw [hBH_eq, RCLike.ofReal_inv]; field_simp; ring
    have hdiv_pos : 0 < δ / α := div_pos hδ hα_pos
    have h8 : δ / (8 * α) = (δ / α) / 8 := by rw [mul_comm 8 α, ← div_div]
    have h2 : δ / (2 * α) = (δ / α) / 2 := by rw [mul_comm 2 α, ← div_div]
    have hnum_err : ‖num - I_exact (x i) (z j)‖ < δ / (2 * α) := by
      have hsplit : num - I_exact (x i) (z j) =
          (A_num - I_exact (x i) (z j)) + ((ε / (N₁ * N₂) : ℝ) : 𝕜) * H (x i, z j) := by
        simp [num, add_sub_right_comm]
      have ht2 : ‖((ε / (N₁ * N₂) : ℝ) : 𝕜) * H (x i, z j)‖ ≤ (ε / (N₁ * N₂)) * M_H := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hMH (x i, z j)) (by positivity)
      have hη₁_MH : η₁ * M_H ≤ δ / (8 * α) := by
        calc η₁ * M_H ≤ (δ / (8 * α * (M_H + 1))) * (M_H + 1) :=
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_right _ _)).trans
                (mul_le_mul_of_nonneg_left (by linarith only) (by positivity))
          _ = δ / (8 * α) := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
      have hη₂_le : η₂ ≤ δ / (8 * α) := min_le_right _ _
      calc ‖num - I_exact (x i) (z j)‖
          ≤ ‖A_num - I_exact (x i) (z j)‖ + ‖((ε / (N₁ * N₂) : ℝ) : 𝕜) * H (x i, z j)‖ :=
            hsplit ▸ norm_add_le _ _
        _ < (η₁ * M_H + η₂) + δ / (8 * α) := add_lt_add hA_err (ht2.trans_lt heps_MH)
        _ < δ / (2 * α) := by rw [h8] at hη₁_MH hη₂_le ⊢; rw [h2]; linarith
    have hden_err' : ‖den - (E : 𝕜)‖ < δ / (2 * α) := by
      have hsplit : den - (E : 𝕜) = (D_den - (E : 𝕜)) + ((ε / N₂ : ℝ) : 𝕜) := by
        simp [den, add_sub_right_comm]
      have ht2 : ‖((ε / N₂ : ℝ) : 𝕜)‖ ≤ ε / m₂ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg heps_N2_nn]
        exact div_le_div_of_nonneg_left hε (by positivity) hm₂_le_N₂
      have hMH_nn : 0 ≤ M_H := le_max_right M_H_raw 0
      have hη₁_le : η₁ ≤ δ / (8 * α) := by
        calc η₁ ≤ δ / (8 * α * (M_H + 1)) := min_le_right _ _
          _ ≤ δ / (8 * α * 1) := div_le_div_of_nonneg_left hδ.le (by positivity)
              (by nlinarith only [hMH_nn, hα_pos])
          _ = δ / (8 * α) := by ring
      have hη₂_le : η₂ ≤ δ / (8 * α) := min_le_right _ _
      calc ‖den - (E : 𝕜)‖
          ≤ ‖D_den - (E : 𝕜)‖ + ‖((ε / N₂ : ℝ) : 𝕜)‖ := hsplit ▸ norm_add_le _ _
        _ < (η₁ + η₂) + δ / (8 * α) := add_lt_add hD_err (ht2.trans_lt heps_m₂)
        _ < δ / (2 * α) := by rw [h8] at hη₁_le hη₂_le ⊢; rw [h2]; linarith
    have hden_inv : ‖den⁻¹‖ ≤ 2 / E := by
      rw [norm_inv, show (2 : ℝ) / E = (E / 2)⁻¹ by ring]
      exact inv_anti₀ (by positivity) hden_norm.le
    have hEI : ‖((E⁻¹ : ℝ) : 𝕜) * I_exact (x i) (z j)‖ ≤ E⁻¹ * M_I := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hE.le)]
      exact mul_le_mul_of_nonneg_left (hMI (x i) (z j)) (inv_nonneg.2 hE.le)
    rw [hfrac, norm_mul]
    calc ‖den⁻¹‖ * ‖(num - I_exact (x i) (z j)) -
            (den - (E : 𝕜)) * (((E⁻¹ : ℝ) : 𝕜) * I_exact (x i) (z j))‖
        ≤ (2 / E) * (‖num - I_exact (x i) (z j)‖ +
            ‖den - (E : 𝕜)‖ * ‖((E⁻¹ : ℝ) : 𝕜) * I_exact (x i) (z j)‖) :=
          mul_le_mul hden_inv ((norm_sub_le _ _).trans
            (add_le_add (le_refl _) (norm_mul_le _ _))) (norm_nonneg _) (by positivity)
      _ < (2 / E) * (δ / (2 * α) + (δ / (2 * α)) * (E⁻¹ * M_I)) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hnum_err
            (mul_le_mul hden_err'.le hEI (norm_nonneg _) (by positivity))) (by positivity)
      _ = α * (δ / (2 * α)) := by dsimp only [α]; ring
      _ = δ / 2 := by have : α ≠ 0 := hα_pos.ne'; field_simp
  have htotal : (B * M m₁ m₃) i j - leftTraceNormKernel d₁ d₂ d₃ K H (x i, z j) =
      (B * (M m₁ m₃ - H_grid)) i j +
        ((B * H_grid) i j - leftTraceNormKernel d₁ d₂ d₃ K H (x i, z j)) := by
    rw [Matrix.mul_sub]; simp only [Matrix.sub_apply]; ring
  have hres : ‖(B * M m₁ m₃) i j - leftTraceNormKernel d₁ d₂ d₃ K H (x i, z j)‖ < δ :=
    (htotal ▸ norm_add_le _ _).trans_lt ((add_lt_add hM_term hH_term).trans_eq (add_halves δ))
  simpa only [B, x, z, N₁] using hres

private def projFstCubeMap (d₁ d₂ : ℕ) (φ : C(Fin d₁ → I, 𝕜)) :
    C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) := ⟨fun p ↦ φ p.1, by fun_prop⟩

private def colVecCubeMatrix (d₁ : ℕ) (φ : C(Fin d₁ → I, 𝕜)) (m₁ m₃ : ℕ) :
    Matrix (Fin (m₁ ^ d₁)) (Fin (m₃ ^ 0)) 𝕜 := Matrix.of fun i' _ ↦ φ (midpointGrid d₁ m₁ i')

/-- Uniform midpoint quadrature convergence for the regularized trace-normalized Gramian action on
continuous test functions `φ : C(Fin d₁ → I, 𝕜)`. -/
theorem tendsto_uniform_traceNormOp_channelLeftGram_mulVec {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (hE : 0 < kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))
    {ε : ℝ} (hε : 0 ≤ ε) (φ : C(Fin d₁ → I, 𝕜)) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m₁ m₂ : ℕ, M ≤ m₁ → M ≤ m₂ →
      ∀ i : Fin (m₁ ^ d₁),
        ‖Matrix.mulVec
            (traceNormOp (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε)
            (fun i' ↦ φ (midpointGrid d₁ m₁ i')) i -
          (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
            (fun c x y ↦ K c (x, y)))⁻¹ : ℝ) : 𝕜) *
            ∫ x' : Fin d₁ → I, leftGramKernel (unitCubeMeasure d₂) (fun c x y ↦ K c (x, y))
              (midpointGrid d₁ m₁ i) x' * φ x' ∂(unitCubeMeasure d₁)‖ < δ := by
  intro δ hδ
  have hM_φ : ConvergesUniformlyOnGrid d₁ 0 (colVecCubeMatrix d₁ φ) (projFstCubeMap d₁ 0 φ) :=
    fun δ' hδ' ↦ ⟨0, fun m₁ m₃ _ _ i' j ↦ by
      have hsub : colVecCubeMatrix d₁ φ m₁ m₃ i' j -
          projFstCubeMap d₁ 0 φ (midpointGrid d₁ m₁ i', midpointGrid 0 m₃ j) = 0 := by
        dsimp only [colVecCubeMatrix, projFstCubeMap]
        simp only [Matrix.of_apply, ContinuousMap.coe_mk, sub_self]
      rwa [hsub, norm_zero]⟩
  obtain ⟨N₀, hN₀⟩ := convergesUniformlyOnGrid_leftTraceNorm_aux d₁ d₂ 0 hd₂ K hE hε hM_φ δ hδ
  refine ⟨max N₀ 1, fun m₁ m₂ hm₁ hm₂ i ↦ ?_⟩
  let z0 : Fin ((max N₀ 1) ^ 0) := ⟨0, by simp⟩
  have h := hN₀ m₁ m₂ (max N₀ 1) (le_trans (le_max_left _ _) hm₁)
    (le_trans (le_max_left _ _) hm₂) (le_max_left _ _) i z0
  have hmul : Matrix.mulVec
      (traceNormOp (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε)
      (fun i' ↦ φ (midpointGrid d₁ m₁ i')) i =
      (traceNormOp (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε *
        colVecCubeMatrix d₁ φ m₁ (max N₀ 1)) i z0 := by
    rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [colVecCubeMatrix]; simp only [Matrix.of_apply]
  have hker : leftTraceNormKernel d₁ d₂ 0 K (projFstCubeMap d₁ 0 φ)
      (midpointGrid d₁ m₁ i, midpointGrid 0 (max N₀ 1) z0) =
      (((kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
        (fun c x y ↦ K c (x, y)))⁻¹ : ℝ) : 𝕜) *
        ∫ x' : Fin d₁ → I, leftGramKernel (unitCubeMeasure d₂) (fun c x y ↦ K c (x, y))
          (midpointGrid d₁ m₁ i) x' * φ x' ∂(unitCubeMeasure d₁) := by
    rw [leftTraceNormKernel_apply]; simp_rw [contLeftGramKernel_apply]; rfl
  rwa [← hmul, hker] at h

private theorem convergesUniformlyOnGrid_leftShift (d₁ d₂ : ℕ) (hd₂ : 0 < d₂)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (hE : 0 < kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))
    {ε : ℝ} (hε : 0 ≤ ε)
    {H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)}
    {M : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜}
    (hM : ConvergesUniformlyOnGrid d₁ d₂ M H) :
    ConvergesUniformlyOnGrid d₁ d₂
      (fun m₁ m₂ ↦ shiftedGramOp
        (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε * M m₁ m₂)
      (leftShiftKernel d₁ d₂ K H) := by
  have h1 : ConvergesUniformlyOnGrid d₁ d₂
      (fun m₁ m₂ ↦ (2 : 𝕜) • (traceNormOp
        (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε * M m₁ m₂))
      ((2 : 𝕜) • leftTraceNormKernel d₁ d₂ d₂ K H) :=
    convergesUniformlyOnGrid_smul (2 : 𝕜) fun δ hδ ↦ by
      obtain ⟨N₀, hN₀⟩ := convergesUniformlyOnGrid_leftTraceNorm_aux d₁ d₂ d₂ hd₂ K hE hε hM δ hδ
      exact ⟨N₀, fun m₁ m₂ hm₁ hm₂ i j ↦ hN₀ m₁ m₂ m₂ hm₁ hm₂ hm₂ i j⟩
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := convergesUniformlyOnGrid_sub h1 hM δ hδ
  refine ⟨N₀, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
  have heq : shiftedGramOp
      (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε * M m₁ m₂ =
      (2 : 𝕜) • (traceNormOp
        (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε * M m₁ m₂) - M m₁ m₂ := by
    rw [shiftedGramOp_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simpa only [heq, leftShiftKernel_def] using hN₀ m₁ m₂ hm₁ hm₂ i j

private theorem convergesUniformlyOnGrid_leftChebyshev (d₁ d₂ : ℕ) (hd₂ : 0 < d₂)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (hE : 0 < kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))
    {ε : ℝ} (hε : 0 ≤ ε) (p : ℕ)
    {H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)}
    {M : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜}
    (hM : ConvergesUniformlyOnGrid d₁ d₂ M H) :
    ConvergesUniformlyOnGrid d₁ d₂
      (fun m₁ m₂ ↦ chebyshevEval (shiftedGramOp
        (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) p * M m₁ m₂)
      (leftChebyshevKernel d₁ d₂ K p H) := by
  induction p using Nat.twoStepInduction with
  | zero => simpa only [chebyshevEval_zero, Matrix.one_mul, leftChebyshevKernel_zero] using hM
  | one =>
    simpa only [chebyshevEval_one, leftChebyshevKernel_one] using
      convergesUniformlyOnGrid_leftShift d₁ d₂ hd₂ K hE hε hM
  | more p ih1 ih2 =>
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := convergesUniformlyOnGrid_sub
      (convergesUniformlyOnGrid_smul (2 : 𝕜)
        (convergesUniformlyOnGrid_leftShift d₁ d₂ hd₂ K hE hε ih2)) ih1 δ hδ
    refine ⟨N₀, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
    let A_L := shiftedGramOp (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε
    have htwo : (2 : Matrix (Fin (m₁ ^ d₁)) (Fin (m₁ ^ d₁)) 𝕜) =
        (2 : 𝕜) • (1 : Matrix (Fin (m₁ ^ d₁)) (Fin (m₁ ^ d₁)) 𝕜) := by
      rw [← one_add_one_eq_two, ← two_smul 𝕜 (1 : Matrix (Fin (m₁ ^ d₁)) (Fin (m₁ ^ d₁)) 𝕜),
        two_smul]
    have heq : chebyshevEval A_L (p + 2) * M m₁ m₂ =
        (2 : 𝕜) • (A_L * (chebyshevEval A_L (p + 1) * M m₁ m₂)) -
          chebyshevEval A_L p * M m₁ m₂ := by
      rw [chebyshevEval_succ_succ, Matrix.sub_mul, htwo]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    simpa only [A_L, heq, leftChebyshevKernel_succ_succ] using hN₀ m₁ m₂ hm₁ hm₂ i j

private theorem convergesUniformlyOnGrid_rightChebyshev (d₁ d₂ : ℕ) (hd₁ : 0 < d₁)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (hE : 0 < kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))
    {ε : ℝ} (hε : 0 ≤ ε) (q : ℕ)
    {H : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)}
    {M : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜}
    (hM : ConvergesUniformlyOnGrid d₁ d₂ M H) :
    ConvergesUniformlyOnGrid d₁ d₂
      (fun m₁ m₂ ↦ M m₁ m₂ * chebyshevEval (shiftedGramOp
        (channelRightGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) q)
      (rightChebyshevKernel d₁ d₂ K q H) := by
  let K_flip : ι → C((Fin d₂ → I) × (Fin d₁ → I), 𝕜) := fun c ↦ flipConjMap (K c)
  have hE_flip : 0 < kernelEnergy (unitCubeMeasure d₂) (unitCubeMeasure d₁)
      (fun c y x ↦ K_flip c (y, x)) := by
    simpa only [K_flip, flipConjMap, ContinuousMap.coe_mk,
      kernelEnergy_conj_swap (fun c x y ↦ K c (x, y))] using hE
  let M_flip : ∀ m₂ m₁ : ℕ, Matrix (Fin (m₂ ^ d₂)) (Fin (m₁ ^ d₁)) 𝕜 :=
    fun m₂ m₁ ↦ Matrix.conjTranspose (M m₁ m₂)
  have hM_flip : ConvergesUniformlyOnGrid d₂ d₁ M_flip (flipConjMap H) := fun δ hδ ↦ by
    obtain ⟨N₀, hN₀⟩ := hM δ hδ
    refine ⟨N₀, fun m₂ m₁ hm₂ hm₁ j i ↦ ?_⟩
    have h := hN₀ m₁ m₂ hm₁ hm₂ i j
    rw [← norm_star, star_sub] at h
    simpa [M_flip, flipConjMap] using h
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := convergesUniformlyOnGrid_leftChebyshev d₂ d₁ hd₁ K_flip hE_flip hε q
    hM_flip δ hδ
  refine ⟨N₀, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
  have h := hN₀ m₂ m₁ hm₂ hm₁ j i
  rw [← norm_star, star_sub] at h
  have hK_flip_eq : quadratureKernelMatrix d₂ d₁ K_flip m₂ m₁ =
      fun c ↦ Matrix.conjTranspose (quadratureKernelMatrix d₁ d₂ K m₁ m₂ c) := by ext; rfl
  have hAR_herm : (chebyshevEval (shiftedGramOp
      (channelRightGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) q).IsHermitian :=
    isHermitian_chebyshevEval
      (isHermitian_shiftedGramOp (isHermitian_channelRightGram _) ε) q
  have hstar_mat : star ((chebyshevEval (shiftedGramOp
      (channelLeftGram (quadratureKernelMatrix d₂ d₁ K_flip m₂ m₁)) ε) q *
      M_flip m₂ m₁) j i) =
      (M m₁ m₂ * chebyshevEval (shiftedGramOp
        (channelRightGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) q) i j := by
    rw [hK_flip_eq, channelLeftGram_conjTranspose]
    change (Matrix.conjTranspose (chebyshevEval (shiftedGramOp
      (channelRightGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) q *
      Matrix.conjTranspose (M m₁ m₂))) i j = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAR_herm.eq]
  have hstar_ker : star (leftChebyshevKernel d₂ d₁ K_flip q (flipConjMap H)
      (midpointGrid d₂ m₂ j, midpointGrid d₁ m₁ i)) =
      rightChebyshevKernel d₁ d₂ K q H (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j) := by
    rw [← ContinuousMap.congr_fun (flipConjMap_rightChebyshevKernel d₁ d₂ K q H)
      (midpointGrid d₂ m₂ j, midpointGrid d₁ m₁ i)]
    simp [flipConjMap]
  rwa [hstar_mat, hstar_ker] at h

private theorem convergesUniformlyOnGrid_add {d₁ d₂ : ℕ}
    {M₁ M₂ : ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜}
    {H₁ H₂ : C((Fin d₁ → I) × (Fin d₂ → I), 𝕜)}
    (h₁ : ConvergesUniformlyOnGrid d₁ d₂ M₁ H₁) (h₂ : ConvergesUniformlyOnGrid d₁ d₂ M₂ H₂) :
    ConvergesUniformlyOnGrid d₁ d₂ (fun m₁ m₂ ↦ M₁ m₁ m₂ + M₂ m₁ m₂) (H₁ + H₂) := by
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := h₁ (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := h₂ (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
  have h1 := hN₁ m₁ m₂ (le_trans (le_max_left _ _) hm₁) (le_trans (le_max_left _ _) hm₂) i j
  have h2 := hN₂ m₁ m₂ (le_trans (le_max_right _ _) hm₁) (le_trans (le_max_right _ _) hm₂) i j
  calc ‖(M₁ m₁ m₂ + M₂ m₁ m₂) i j - (H₁ + H₂) (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖
      = ‖(M₁ m₁ m₂ i j - H₁ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)) +
          (M₂ m₁ m₂ i j - H₂ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j))‖ := by
        congr 1; simp; ring
    _ ≤ ‖M₁ m₁ m₂ i j - H₁ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ +
          ‖M₂ m₁ m₂ i j - H₂ (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

private theorem convergesUniformlyOnGrid_finset_sum {α : Type*} {d₁ d₂ : ℕ} (s : Finset α)
    (M : α → ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜)
    (H : α → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (h : ∀ a ∈ s, ConvergesUniformlyOnGrid d₁ d₂ (M a) (H a)) :
    ConvergesUniformlyOnGrid d₁ d₂ (fun m₁ m₂ ↦ ∑ a ∈ s, M a m₁ m₂) (∑ a ∈ s, H a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ hδ ↦ ⟨0, fun _ _ _ _ _ _ ↦ by simpa using hδ⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact convergesUniformlyOnGrid_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Uniform midpoint quadrature convergence for the polymorphic bilateral Chebyshev filter:
for any degree `Q : ℕ`, weight tensor `Θ`, continuous kernels `K` with positive `L²` energy, and
regularization `ε ≥ 0`, the discrete entries
`bilateralChebyshevFilter Θ ε (quadratureKernelMatrix d₁ d₂ K m₁ m₂) o i j` converge uniformly
over all `(i, j)` to the continuum bilateral Chebyshev kernel evaluated at the midpoint nodes as
`m₁, m₂ → ∞`. -/
theorem tendsto_uniform_bilateralChebyshevFilter {d₁ d₂ Q : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {ι' : Type*} (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    (K : ι → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜))
    (hE : 0 < kernelEnergy (unitCubeMeasure d₁) (unitCubeMeasure d₂)
      (fun c x y ↦ K c (x, y)))
    {ε : ℝ} (hε : 0 ≤ ε) (o : ι') :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m₁ m₂ : ℕ, M ≤ m₁ → M ≤ m₂ →
      ∀ (i : Fin (m₁ ^ d₁)) (j : Fin (m₂ ^ d₂)),
        ‖bilateralChebyshevFilter Θ ε (quadratureKernelMatrix d₁ d₂ K m₁ m₂) o i j -
          ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
            Θ o c p q * iteratedContinuousKernel d₁ d₂ K c p q
              (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j)‖ < δ := by
  let term_mat : ι → Fin (Q + 1) → Fin (Q + 1) →
      ∀ m₁ m₂ : ℕ, Matrix (Fin (m₁ ^ d₁)) (Fin (m₂ ^ d₂)) 𝕜 :=
    fun c p q m₁ m₂ ↦ Θ o c p q •
      (chebyshevEval (shiftedGramOp
        (channelLeftGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) p *
        quadratureKernelMatrix d₁ d₂ K m₁ m₂ c *
        chebyshevEval (shiftedGramOp
          (channelRightGram (quadratureKernelMatrix d₁ d₂ K m₁ m₂)) ε) q)
  let term_ker : ι → Fin (Q + 1) → Fin (Q + 1) → C((Fin d₁ → I) × (Fin d₂ → I), 𝕜) :=
    fun c p q ↦ Θ o c p q • iteratedContinuousKernel d₁ d₂ K c p q
  have hterm : ∀ (c : ι) (p q : Fin (Q + 1)),
      ConvergesUniformlyOnGrid d₁ d₂ (term_mat c p q) (term_ker c p q) := fun c p q ↦
    convergesUniformlyOnGrid_smul (Θ o c p q)
      (convergesUniformlyOnGrid_rightChebyshev d₁ d₂ hd₁ K hE hε q
        (convergesUniformlyOnGrid_leftChebyshev d₁ d₂ hd₂ K hE hε p
          fun _ hδ' ↦ ⟨0, fun _ _ _ _ _ _ ↦ by simpa using hδ'⟩))
  have hsum_all := convergesUniformlyOnGrid_finset_sum (Finset.univ : Finset ι)
    (fun c m₁ m₂ ↦ ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1), term_mat c p q m₁ m₂)
    (fun c ↦ ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1), term_ker c p q) fun c _ ↦
      convergesUniformlyOnGrid_finset_sum Finset.univ
        (fun p m₁ m₂ ↦ ∑ q : Fin (Q + 1), term_mat c p q m₁ m₂)
        (fun p ↦ ∑ q : Fin (Q + 1), term_ker c p q) fun p _ ↦
          convergesUniformlyOnGrid_finset_sum Finset.univ (term_mat c p) (term_ker c p)
            fun q _ ↦ hterm c p q
  intro δ hδ
  obtain ⟨M, hM⟩ := hsum_all δ hδ
  refine ⟨M, fun m₁ m₂ hm₁ hm₂ i j ↦ ?_⟩
  have hmat : bilateralChebyshevFilter Θ ε (quadratureKernelMatrix d₁ d₂ K m₁ m₂) o i j =
      (∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1), term_mat c p q m₁ m₂) i j := by
    simp only [bilateralChebyshevFilter_def, term_mat]
  have hker : (∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1), term_ker c p q)
      (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j) =
      ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q * iteratedContinuousKernel d₁ d₂ K c p q
          (midpointGrid d₁ m₁ i, midpointGrid d₂ m₂ j) := by
    simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
      term_ker]
  rw [hmat, ← hker]
  exact hM m₁ m₂ hm₁ hm₂ i j

/-- Uniform midpoint quadrature convergence of `gcnoLinearCore`: for any continuous multi-channel
feature field `X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ)` with positive `L²` energy and any
`ε ≥ 0`, the discrete GCNO core `gcnoLinearCore Θ ε (quadratureKernelMatrix 1 1 X m_r m_t) o i j`
converges uniformly over all `(i, j)` to `continuumGCNOKernel Θ X o (u_i, v_j)` as
`m_r, m_t → ∞`. -/
theorem tendsto_uniform_gcnoLinearCore {C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → C((Fin 1 → I) × (Fin 1 → I), ℂ))
    (hE : 0 < kernelEnergy (unitCubeMeasure 1) (unitCubeMeasure 1) (fun c u v ↦ X c (u, v)))
    {ε : ℝ} (hε : 0 ≤ ε) (o : Fin C_out) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m_r m_t : ℕ, M ≤ m_r → M ≤ m_t →
      ∀ (i : Fin (m_r ^ 1)) (j : Fin (m_t ^ 1)),
        ‖gcnoLinearCore Θ ε (quadratureKernelMatrix 1 1 X m_r m_t) o i j -
          continuumGCNOKernel Θ X o (midpointGrid 1 m_r i, midpointGrid 1 m_t j)‖ < δ := by
  intro δ hδ
  obtain ⟨M, hM⟩ := tendsto_uniform_bilateralChebyshevFilter
    (d₁ := 1) (d₂ := 1) zero_lt_one zero_lt_one Θ X hE hε o δ hδ
  exact ⟨M, fun m_r m_t hr ht i j ↦ by
    simpa only [gcnoLinearCore_def, continuumGCNOKernel_apply] using hM m_r m_t hr ht i j⟩

end MidpointGridConvergence

end Papers.arxiv_2608_18522

end
