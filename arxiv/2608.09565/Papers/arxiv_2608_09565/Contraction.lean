module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MeanHessian
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2608_09565.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Smoothness, Spectral Lifting, Unified Contraction, and FPTE Unrolling

Mean Hessian specialization on `StackedVec N d`, smoothness and strong convexity inheritance,
equivalence of agent-level DGD and ATC diffusion updates with `updateOp`, mixing-matrix spectral
lifting, unified contraction, unique fixed points, and unrolled FPTE bounds for
`arXiv:2608.09565v1` under standard Lean axioms (`\label{lem:MHT}`, `\label{ass:smooth_sc}`,
`\label{eq:fbar-grad}`, `\label{eq:unified_inner}`, `\label{lem:contraction-unified}`,
`\label{eq:fixed-point-def-unified}`, `\label{eq:fixed-point-rel-unified}`,
`\label{eq:TE-decomposition}`, `\label{eq:FPTE-recursion}`, `\label{eq:FPTE-unrolled-main}`).
-/

public section
namespace Papers.arxiv_2608_09565
open PaperLib.Optimization.FirstOrder
open scoped Matrix Kronecker InnerProductSpace
variable {N d : ℕ}

/-- Symmetric Mean Hessian matrix on `StackedVec N d` with eigenvalues in $[\mu, L]$ satisfying
the exact secant identity between any two network vectors. -/
theorem exists_meanHessian_stackedVec {μ L : ℝ} {g : StackedVec N d → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_sc : StrongConvexOn Set.univ μ g)
    (hg_lip : ∀ u v : StackedVec N d, ‖gradient g u - gradient g v‖ ≤ L * ‖u - v‖)
    (hμL : μ ≤ L) (x y : StackedVec N d) :
    ∃ A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ, A.IsSymm ∧ (A - μ • 1).PosSemidef ∧
      (L • 1 - A).PosSemidef ∧ A.toEuclideanLin (y - x) = gradient g y - gradient g x :=
  Optimization.exists_meanHessianMatrix_of_hasGradientAt hg_sc
    (fun z ↦ (hg_diff z).hasGradientAt) hg_lip hμL x y

/-! ### Smoothness, strong convexity, and optimality of streaming objectives -/
section ObjectiveProperties
variable {ℓ : Fin N → ℕ → LocalVec d → ℝ} {a : ℕ → ℕ → ℝ} {μ L : ℝ}
section HilbertHelpers
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma quad_lower_of_sc {f : E → ℝ} (hf_d : Differentiable ℝ f)
    (hf_sc : StrongConvexOn Set.univ μ f) (u v : E) :
    f u + ⟪gradient f u, v - u⟫_ℝ + μ / 2 * ‖v - u‖ ^ 2 ≤ f v :=
  hf_sc.add_inner_add_half_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_d u).hasGradientAt) v
private lemma quad_upper_of_lip {f : E → ℝ} (hL0 : 0 ≤ L) (hf_d : Differentiable ℝ f)
    (hf_lip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (u v : E) :
    f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 :=
  (TauCeti.hasLipschitzGrad_iff.mpr ⟨hL0,
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_d z).hasGradientAt,
    hf_lip⟩).apply_le_add_inner_add_div_norm_sq u v
private lemma hasGradientAt_sum_mul (s : Finset ι) (c : ι → ℝ) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (w : E) :
    HasGradientAt (fun z ↦ ∑ i ∈ s, c i * f i z) (∑ i ∈ s, c i • gradient (f i) w) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_sum]
  have hterm : ∀ i ∈ s, HasFDerivAt (fun z ↦ c i * f i z)
      (innerSL ℝ (c i • gradient (f i) w)) w := fun i hi ↦ by
    simpa [map_smul] using
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp ((hf i hi w).hasGradientAt)).const_mul (c i)
  simpa [Finset.sum_fn] using HasFDerivAt.sum hterm
private lemma strongConvexOn_sum_mul {s : Finset ι} {c : ι → ℝ} {f : ι → E → ℝ}
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1) (hf_d : ∀ i ∈ s, Differentiable ℝ (f i))
    (hf_sc : ∀ i ∈ s, StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ (fun z ↦ ∑ i ∈ s, c i * f i z) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_sum_mul s c f hf_d z)]
  intro x _ y _; rw [← Finset.sum_sub_distrib, sum_inner]
  calc μ * ‖y - x‖ ^ 2 = ∑ i ∈ s, c i * (μ * ‖y - x‖ ^ 2) := by
        rw [← Finset.sum_mul, hc1, one_mul]
    _ ≤ ∑ i ∈ s, ⟪c i • gradient (f i) y - c i • gradient (f i) x, y - x⟫_ℝ :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [← smul_sub, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left ((strongConvexOn_iff_inner_sub_le_of_hasGradientAt
            convex_univ (fun z _ ↦ (hf_d i hi z).hasGradientAt)).mp (hf_sc i hi)
            x trivial y trivial) (hc0 i hi)
private lemma lipschitz_grad_sum_mul {s : Finset ι} {c : ι → ℝ} {f : ι → E → ℝ}
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1) (hf_d : ∀ i ∈ s, Differentiable ℝ (f i))
    (hf_lip : ∀ i ∈ s, ∀ u v : E, ‖gradient (f i) u - gradient (f i) v‖ ≤ L * ‖u - v‖)
    (u v : E) : ‖gradient (fun z ↦ ∑ i ∈ s, c i * f i z) u -
      gradient (fun z ↦ ∑ i ∈ s, c i * f i z) v‖ ≤ L * ‖u - v‖ := by
  rw [(hasGradientAt_sum_mul s c f hf_d u).gradient,
    (hasGradientAt_sum_mul s c f hf_d v).gradient, ← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ s, (c i • gradient (f i) u - c i • gradient (f i) v)‖
      ≤ ∑ i ∈ s, ‖c i • (gradient (f i) u - gradient (f i) v)‖ := by
        simp_rw [← smul_sub]; exact norm_sum_le _ _
    _ = ∑ i ∈ s, c i * ‖gradient (f i) u - gradient (f i) v‖ :=
      Finset.sum_congr rfl fun i h ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 i h)]
    _ ≤ ∑ i ∈ s, c i * (L * ‖u - v‖) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hf_lip i hi u v) (hc0 i hi)
    _ = L * ‖u - v‖ := by rw [← Finset.sum_mul, hc1, one_mul]
end HilbertHelpers

private lemma centralizedLoss_eq_sum (ℓ : Fin N → ℕ → LocalVec d → ℝ) (t : ℕ) :
    centralizedLoss ℓ t = fun w ↦ ∑ n : Fin N, (N : ℝ)⁻¹ * ℓ n t w := by
  ext w; rw [centralizedLoss_apply, Finset.mul_sum]

/-- Lower and upper norm sandwich for local sample loss gradients. -/
theorem norm_gradient_local_sub_bounds (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (n : Fin N)
    {t : ℕ} (ht : 1 ≤ t) (x y : LocalVec d) :
    μ * ‖x - y‖ ≤ ‖gradient (ℓ n t) x - gradient (ℓ n t) y‖ ∧
      ‖gradient (ℓ n t) x - gradient (ℓ n t) y‖ ≤ L * ‖x - y‖ :=
  ⟨TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn (hℓ.strongConvexOn n t ht)
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hℓ.differentiable n t ht z).hasGradientAt)
    x y, hℓ.lipschitz_grad n t ht x y⟩
/-- Differentiability of `centralizedLoss`. -/
theorem differentiable_centralizedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) : Differentiable ℝ (centralizedLoss ℓ t) := by
  rw [centralizedLoss_eq_sum]; exact fun w ↦ (hasGradientAt_sum_mul Finset.univ _ _
    (fun n _ ↦ hℓ.differentiable n t ht) w).differentiableAt
/-- Gradient formula for `centralizedLoss`. -/
theorem gradient_centralizedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ} (ht : 1 ≤ t)
    (w : LocalVec d) :
    gradient (centralizedLoss ℓ t) w = (N : ℝ)⁻¹ • ∑ n : Fin N, gradient (ℓ n t) w := by
  rw [centralizedLoss_eq_sum, (hasGradientAt_sum_mul Finset.univ _ _
    (fun n _ ↦ hℓ.differentiable n t ht) w).gradient, Finset.smul_sum]
/-- $\mu$-strong convexity of `centralizedLoss`. -/
theorem strongConvexOn_centralizedLoss [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    {t : ℕ} (ht : 1 ≤ t) : StrongConvexOn Set.univ μ (centralizedLoss ℓ t) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); rw [centralizedLoss_eq_sum]
  exact strongConvexOn_sum_mul (fun _ _ ↦ by positivity) (by simp [hN])
    (fun n _ ↦ hℓ.differentiable n t ht) (fun n _ ↦ hℓ.strongConvexOn n t ht)
/-- $L$-Lipschitz gradient bound for `centralizedLoss`. -/
theorem lipschitz_gradient_centralizedLoss [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    {t : ℕ} (ht : 1 ≤ t) (u v : LocalVec d) :
    ‖gradient (centralizedLoss ℓ t) u - gradient (centralizedLoss ℓ t) v‖ ≤ L * ‖u - v‖ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); rw [centralizedLoss_eq_sum]
  exact lipschitz_grad_sum_mul (fun _ _ ↦ by positivity) (by simp [hN])
    (fun n _ ↦ hℓ.differentiable n t ht) (fun n _ ↦ hℓ.lipschitz_grad n t ht) u v
/-- Strong-convexity quadratic lower bound for `centralizedLoss`. -/
theorem centralizedLoss_quad_lower [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) (u v : LocalVec d) : centralizedLoss ℓ t u +
      ⟪gradient (centralizedLoss ℓ t) u, v - u⟫_ℝ + μ / 2 * ‖v - u‖ ^ 2 ≤ centralizedLoss ℓ t v :=
  quad_lower_of_sc (differentiable_centralizedLoss hℓ ht) (strongConvexOn_centralizedLoss hℓ ht) u v
/-- Smoothness quadratic upper bound for `centralizedLoss`. -/
theorem centralizedLoss_quad_upper [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) (u v : LocalVec d) : centralizedLoss ℓ t v ≤ centralizedLoss ℓ t u +
      ⟪gradient (centralizedLoss ℓ t) u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 :=
  quad_upper_of_lip (hℓ.mu_pos.le.trans hℓ.mu_le_L) (differentiable_centralizedLoss hℓ ht)
    (lipschitz_gradient_centralizedLoss hℓ ht) u v

/-- Differentiability of `weightedGlobalLoss`. -/
theorem differentiable_weightedGlobalLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (a : ℕ → ℕ → ℝ) (t : ℕ) : Differentiable ℝ (weightedGlobalLoss ℓ a t) := by
  rw [weightedGlobalLoss_def]; exact fun w ↦ (hasGradientAt_sum_mul (Finset.Icc 1 t) (a t)
    (centralizedLoss ℓ) (fun _ hi ↦ differentiable_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1)
    w).differentiableAt
/-- Gradient formula for `weightedGlobalLoss`. -/
theorem gradient_weightedGlobalLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (a : ℕ → ℕ → ℝ)
    (t : ℕ) (w : LocalVec d) : gradient (weightedGlobalLoss ℓ a t) w =
      ∑ i ∈ Finset.Icc 1 t, a t i • gradient (centralizedLoss ℓ i) w := by
  rw [weightedGlobalLoss_def]; exact (hasGradientAt_sum_mul (Finset.Icc 1 t) (a t)
    (centralizedLoss ℓ) (fun _ hi ↦ differentiable_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1)
    w).gradient
/-- $\mu$-strong convexity of `weightedGlobalLoss`. -/
theorem strongConvexOn_weightedGlobalLoss [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    StrongConvexOn Set.univ μ (weightedGlobalLoss ℓ a t) := by
  rw [weightedGlobalLoss_def]; exact strongConvexOn_sum_mul (fun _ hi ↦ ha.nonneg hi)
    (ha.sum_eq_one ht) (fun _ hi ↦ differentiable_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1)
    (fun _ hi ↦ strongConvexOn_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1)
/-- $L$-Lipschitz gradient bound for `weightedGlobalLoss`. -/
theorem lipschitz_gradient_weightedGlobalLoss [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) (u v : LocalVec d) :
    ‖gradient (weightedGlobalLoss ℓ a t) u - gradient (weightedGlobalLoss ℓ a t) v‖ ≤
      L * ‖u - v‖ := by
  rw [weightedGlobalLoss_def]; exact lipschitz_grad_sum_mul (fun _ hi ↦ ha.nonneg hi)
    (ha.sum_eq_one ht) (fun _ hi ↦ differentiable_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1)
    (fun _ hi ↦ lipschitz_gradient_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1) u v
/-- Strong-convexity quadratic lower bound for `weightedGlobalLoss`. -/
theorem weightedGlobalLoss_quad_lower [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) (u v : LocalVec d) : weightedGlobalLoss ℓ a t u +
      ⟪gradient (weightedGlobalLoss ℓ a t) u, v - u⟫_ℝ + μ / 2 * ‖v - u‖ ^ 2 ≤
      weightedGlobalLoss ℓ a t v :=
  quad_lower_of_sc (differentiable_weightedGlobalLoss hℓ a t)
    (strongConvexOn_weightedGlobalLoss hℓ ha ht) u v
/-- Smoothness quadratic upper bound for `weightedGlobalLoss`. -/
theorem weightedGlobalLoss_quad_upper [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) (u v : LocalVec d) : weightedGlobalLoss ℓ a t v ≤
      weightedGlobalLoss ℓ a t u + ⟪gradient (weightedGlobalLoss ℓ a t) u, v - u⟫_ℝ +
      L / 2 * ‖v - u‖ ^ 2 :=
  quad_upper_of_lip (hℓ.mu_pos.le.trans hℓ.mu_le_L) (differentiable_weightedGlobalLoss hℓ a t)
    (lipschitz_gradient_weightedGlobalLoss hℓ ha ht) u v

private lemma hasGradientAt_stackedInstantLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    {t : ℕ} (ht : 1 ≤ t) (w : StackedVec N d) : HasGradientAt (stackedInstantLoss ℓ t)
      (blockStack (fun n ↦ gradient (ℓ n t) (blockProj n w))) w := by
  rw [stackedInstantLoss_def, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun z ↦ ℓ n t (blockProj n z))
        ((innerSL ℝ (gradient (ℓ n t) (blockProj n w))).comp (blockProj n)) w := fun n _ ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hℓ.differentiable n t ht (blockProj n w)).hasGradientAt).comp w (blockProj n).hasFDerivAt
  refine (HasFDerivAt.sum hterm).congr_fderiv ?_ |> fun h ↦ by simpa [Finset.sum_fn] using h
  ext z; simp [inner_eq_sum_inner_blockProj]

/-- Differentiability of `stackedInstantLoss`. -/
theorem differentiable_stackedInstantLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) : Differentiable ℝ (stackedInstantLoss ℓ t) :=
  fun w ↦ (hasGradientAt_stackedInstantLoss hℓ ht w).differentiableAt
/-- Block-stacked gradient formula for `stackedInstantLoss`. -/
theorem gradient_stackedInstantLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ} (ht : 1 ≤ t)
    (w : StackedVec N d) : gradient (stackedInstantLoss ℓ t) w =
      blockStack (fun n ↦ gradient (ℓ n t) (blockProj n w)) :=
  (hasGradientAt_stackedInstantLoss hℓ ht w).gradient
/-- Agent-`n` block component of `gradient (stackedInstantLoss ℓ t)`. -/
theorem blockProj_gradient_stackedInstantLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    {t : ℕ} (ht : 1 ≤ t) (w : StackedVec N d) (n : Fin N) :
    blockProj n (gradient (stackedInstantLoss ℓ t) w) = gradient (ℓ n t) (blockProj n w) := by
  rw [gradient_stackedInstantLoss hℓ ht, blockProj_blockStack]
/-- $\mu$-strong convexity of `stackedInstantLoss`. -/
theorem strongConvexOn_stackedInstantLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) : StrongConvexOn Set.univ μ (stackedInstantLoss ℓ t) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_stackedInstantLoss hℓ ht z)]
  intro x _ y _; rw [← blockStack_sub, norm_sq_eq_sum_norm_blockProj_sq, Finset.mul_sum,
    inner_eq_sum_inner_blockProj]
  refine Finset.sum_le_sum fun n _ ↦ ?_; rw [blockProj_blockStack, map_sub]
  exact (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hℓ.differentiable n t ht z).hasGradientAt)).mp (hℓ.strongConvexOn n t ht)
    (blockProj n x) trivial (blockProj n y) trivial
/-- $L$-Lipschitz gradient bound for `stackedInstantLoss`. -/
theorem lipschitz_gradient_stackedInstantLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) (u v : StackedVec N d) :
    ‖gradient (stackedInstantLoss ℓ t) u - gradient (stackedInstantLoss ℓ t) v‖ ≤ L * ‖u - v‖ := by
  have hL0 : 0 ≤ L := hℓ.mu_pos.le.trans hℓ.mu_le_L
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hL0 (norm_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [gradient_stackedInstantLoss hℓ ht u, gradient_stackedInstantLoss hℓ ht v, ← blockStack_sub,
    norm_blockStack_sq, mul_pow, norm_sq_eq_sum_norm_blockProj_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hlip := hℓ.lipschitz_grad n t ht (blockProj n u) (blockProj n v); rw [← map_sub] at hlip
  simpa [Pi.sub_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
/-- Strong-convexity quadratic lower bound for `stackedInstantLoss`. -/
theorem stackedInstantLoss_quad_lower (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) (u v : StackedVec N d) : stackedInstantLoss ℓ t u +
      ⟪gradient (stackedInstantLoss ℓ t) u, v - u⟫_ℝ + μ / 2 * ‖v - u‖ ^ 2 ≤
      stackedInstantLoss ℓ t v :=
  quad_lower_of_sc (differentiable_stackedInstantLoss hℓ ht)
    (strongConvexOn_stackedInstantLoss hℓ ht) u v
/-- Smoothness quadratic upper bound for `stackedInstantLoss`. -/
theorem stackedInstantLoss_quad_upper (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {t : ℕ}
    (ht : 1 ≤ t) (u v : StackedVec N d) : stackedInstantLoss ℓ t v ≤ stackedInstantLoss ℓ t u +
      ⟪gradient (stackedInstantLoss ℓ t) u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 :=
  quad_upper_of_lip (hℓ.mu_pos.le.trans hℓ.mu_le_L) (differentiable_stackedInstantLoss hℓ ht)
    (lipschitz_gradient_stackedInstantLoss hℓ ht) u v

/-- Differentiability of `stackedWeightedLoss`. -/
theorem differentiable_stackedWeightedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (a : ℕ → ℕ → ℝ) (t : ℕ) : Differentiable ℝ (stackedWeightedLoss ℓ a t) := by
  rw [stackedWeightedLoss_def]
  exact fun w ↦ (hasGradientAt_sum_mul (Finset.Icc 1 t) (a t) (stackedInstantLoss ℓ)
    (fun _ h ↦ differentiable_stackedInstantLoss hℓ (Finset.mem_Icc.mp h).1) w).differentiableAt
/-- Gradient formula for `stackedWeightedLoss`. -/
theorem gradient_stackedWeightedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (a : ℕ → ℕ → ℝ)
    (t : ℕ) (w : StackedVec N d) : gradient (stackedWeightedLoss ℓ a t) w =
      ∑ i ∈ Finset.Icc 1 t, a t i • gradient (stackedInstantLoss ℓ i) w := by
  rw [stackedWeightedLoss_def]
  exact (hasGradientAt_sum_mul (Finset.Icc 1 t) (a t) (stackedInstantLoss ℓ)
    (fun _ h ↦ differentiable_stackedInstantLoss hℓ (Finset.mem_Icc.mp h).1) w).gradient
/-- Agent-`n` block component of `gradient (stackedWeightedLoss ℓ a t)`. -/
theorem blockProj_gradient_stackedWeightedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (a : ℕ → ℕ → ℝ) (t : ℕ) (w : StackedVec N d) (n : Fin N) :
    blockProj n (gradient (stackedWeightedLoss ℓ a t) w) =
      ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (blockProj n w) := by
  rw [gradient_stackedWeightedLoss hℓ, map_sum]; exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [map_smul, blockProj_gradient_stackedInstantLoss hℓ (Finset.mem_Icc.mp hi).1]
/-- $\mu$-strong convexity of `stackedWeightedLoss`. -/
theorem strongConvexOn_stackedWeightedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    StrongConvexOn Set.univ μ (stackedWeightedLoss ℓ a t) := by
  rw [stackedWeightedLoss_def]; exact strongConvexOn_sum_mul (fun _ hi ↦ ha.nonneg hi)
    (ha.sum_eq_one ht) (fun _ hi ↦ differentiable_stackedInstantLoss hℓ (Finset.mem_Icc.mp hi).1)
    (fun _ hi ↦ strongConvexOn_stackedInstantLoss hℓ (Finset.mem_Icc.mp hi).1)
/-- $L$-Lipschitz gradient bound for `stackedWeightedLoss`. -/
theorem lipschitz_gradient_stackedWeightedLoss (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) (u v : StackedVec N d) :
    ‖gradient (stackedWeightedLoss ℓ a t) u - gradient (stackedWeightedLoss ℓ a t) v‖ ≤
      L * ‖u - v‖ := by
  rw [stackedWeightedLoss_def]; exact lipschitz_grad_sum_mul (fun _ hi ↦ ha.nonneg hi)
    (ha.sum_eq_one ht) (fun _ hi ↦ differentiable_stackedInstantLoss hℓ (Finset.mem_Icc.mp hi).1)
    (fun _ hi ↦ lipschitz_gradient_stackedInstantLoss hℓ (Finset.mem_Icc.mp hi).1) u v
/-- Strong-convexity quadratic lower bound for `stackedWeightedLoss`. -/
theorem stackedWeightedLoss_quad_lower (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) (u v : StackedVec N d) :
    stackedWeightedLoss ℓ a t u + ⟪gradient (stackedWeightedLoss ℓ a t) u, v - u⟫_ℝ +
      μ / 2 * ‖v - u‖ ^ 2 ≤ stackedWeightedLoss ℓ a t v :=
  quad_lower_of_sc (differentiable_stackedWeightedLoss hℓ a t)
    (strongConvexOn_stackedWeightedLoss hℓ ha ht) u v
/-- Smoothness quadratic upper bound for `stackedWeightedLoss`. -/
theorem stackedWeightedLoss_quad_upper (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) (u v : StackedVec N d) :
    stackedWeightedLoss ℓ a t v ≤ stackedWeightedLoss ℓ a t u +
      ⟪gradient (stackedWeightedLoss ℓ a t) u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 :=
  quad_upper_of_lip (hℓ.mu_pos.le.trans hℓ.mu_le_L) (differentiable_stackedWeightedLoss hℓ a t)
    (lipschitz_gradient_stackedWeightedLoss hℓ ha ht) u v

/-- Existence and uniqueness of a global minimizer of `weightedGlobalLoss`. -/
theorem existsUnique_isMinOn_weightedGlobalLoss [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ∃! w : LocalVec d, IsMinOn (weightedGlobalLoss ℓ a t) Set.univ w :=
  existsUnique_isMinOn_of_strongConvexOn hℓ.mu_pos (strongConvexOn_weightedGlobalLoss hℓ ha ht)
/-- `globalMinimizer ℓ a t` globally minimizes `weightedGlobalLoss ℓ a t`. -/
theorem isMinOn_globalMinimizer [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (weightedGlobalLoss ℓ a t) Set.univ (globalMinimizer ℓ a t) :=
  globalMinimizer_spec (existsUnique_isMinOn_weightedGlobalLoss hℓ ha ht).exists
/-- Uniqueness of `globalMinimizer ℓ a t` among global minimizers of `weightedGlobalLoss ℓ a t`. -/
theorem globalMinimizer_unique [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) {w : LocalVec d}
    (hw : IsMinOn (weightedGlobalLoss ℓ a t) Set.univ w) : w = globalMinimizer ℓ a t :=
  (existsUnique_isMinOn_weightedGlobalLoss hℓ ha ht).unique hw (isMinOn_globalMinimizer hℓ ha ht)
/-- First-order optimality $\nabla \overline{F}_t(\overline{\mathbf{w}}_t^*) = \mathbf{0}$. -/
theorem gradient_weightedGlobalLoss_globalMinimizer [NeZero N]
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    gradient (weightedGlobalLoss ℓ a t) (globalMinimizer ℓ a t) = 0 :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn ((strongConvexOn_weightedGlobalLoss hℓ ha ht).convexOn
    (fun r ↦ mul_nonneg (div_nonneg hℓ.mu_pos.le zero_le_two) (sq_nonneg r)))
    (fun z ↦ (differentiable_weightedGlobalLoss hℓ a t z).hasGradientAt) _).mp
    (isMinOn_globalMinimizer hℓ ha ht)
/-- Sum across agents of stacked gradient blocks at `stackedGlobalMinimizer` vanishes. -/
theorem sum_blockProj_gradient_stackedGlobalMinimizer [NeZero N]
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ∑ n : Fin N, blockProj n
      (gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hgrad := gradient_weightedGlobalLoss_globalMinimizer hℓ ha ht
  rw [gradient_weightedGlobalLoss hℓ] at hgrad
  have hsum : ∑ n : Fin N, blockProj n
      (gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)) = (N : ℝ) •
      ∑ i ∈ Finset.Icc 1 t, a t i • gradient (centralizedLoss ℓ i) (globalMinimizer ℓ a t) := by
    simp_rw [blockProj_gradient_stackedWeightedLoss hℓ, blockProj_stackedGlobalMinimizer]
    rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [gradient_centralizedLoss hℓ (Finset.mem_Icc.mp hi).1, smul_comm (N : ℝ) (a t i),
      smul_smul (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hN, one_smul, ← Finset.smul_sum]
  rw [hsum, hgrad, smul_zero]

/-! ### Agent-level DGD and ATC diffusion equivalence -/

/-- Agent-`n` block of `updateOp M 1` coincides with `dgdAgentStep`. -/
theorem blockProj_updateOp_one (M : Matrix (Fin N) (Fin N) ℝ)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ)
    (v : Fin N → LocalVec d) (n : Fin N) :
    blockProj n (updateOp M 1 ℓ a η t (blockStack v)) = dgdAgentStep M ℓ a η t v n := by
  rw [updateOp_apply, map_sub, map_smul, blockProj_toEuclideanLin_liftedMatrix, liftedMatrix_one,
    Matrix.toLpLin_one, LinearMap.id_apply, blockProj_gradient_stackedWeightedLoss hℓ,
    dgdAgentStep_apply]; simp
/-- Agent-`n` block of `updateOp M M` coincides with `diffusionCombineStep` composed with
`diffusionAdaptStep`. -/
theorem blockProj_updateOp_self (M : Matrix (Fin N) (Fin N) ℝ)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ)
    (v : Fin N → LocalVec d) (n : Fin N) :
    blockProj n (updateOp M M ℓ a η t (blockStack v)) =
      diffusionCombineStep M (diffusionAdaptStep ℓ a η t v) n := by
  rw [updateOp_apply, map_sub, map_smul, blockProj_toEuclideanLin_liftedMatrix,
    blockProj_toEuclideanLin_liftedMatrix, diffusionCombineStep_apply]
  simp_rw [blockProj_gradient_stackedWeightedLoss hℓ, blockProj_blockStack,
    diffusionAdaptStep_apply, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _

end ObjectiveProperties

/-! ### Spectral and operator-norm properties of mixing matrices and Kronecker lifts -/

section MixingSpectral

open scoped Matrix.Norms.L2Operator

private noncomputable def sliceProj (j : Fin d) (z : StackedVec N d) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ z.ofLp (n, j))
private lemma norm_sq_eq_sum_sliceProj (z : StackedVec N d) :
    ‖z‖ ^ 2 = ∑ j : Fin d, ‖sliceProj j z‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, sliceProj]; rw [Fintype.sum_prod_type_right]
private lemma sliceProj_toEuclideanLin_liftedMatrix (A : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin d) (z : StackedVec N d) :
    sliceProj j ((liftedMatrix d A).toEuclideanLin z) = A.toEuclideanLin (sliceProj j z) := by
  ext n; simp [sliceProj, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    liftedMatrix_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
private lemma inner_toEuclideanLin_liftedMatrix (A : Matrix (Fin N) (Fin N) ℝ)
    (z : StackedVec N d) : ⟪(liftedMatrix d A).toEuclideanLin z, z⟫_ℝ =
      ∑ j : Fin d, ⟪A.toEuclideanLin (sliceProj j z), sliceProj j z⟫_ℝ := by
  simp_rw [← sliceProj_toEuclideanLin_liftedMatrix, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, sliceProj]; rw [Fintype.sum_prod_type_right]
private lemma posSemidef_iff_inner_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} :
    S.PosSemidef ↔ S.IsSymm ∧ ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪S.toEuclideanLin x, x⟫_ℝ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h v ↦ ?_⟩
  · simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct, mul_comm]
      using h x.ofLp
  · simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct, mul_comm]
      using h (WithLp.toLp 2 v)

/-- Submultiplicative bound $\|\mathbf{A} \mathbf{x}\| \le \|\mathbf{A}\|_2 \|\mathbf{x}\|$. -/
theorem norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm x
/-- Rayleigh quotient sandwich for a mixing matrix $\mathbf{M}$. -/
theorem rayleigh_sandwich_mixingMatrix [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (x : EuclideanSpace ℝ (Fin N)) :
    minEigenvalue M hM.isHermitian * ‖x‖ ^ 2 ≤ ⟪M.toEuclideanLin x, x⟫_ℝ ∧
      ⟪M.toEuclideanLin x, x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  let hH := hM.isHermitian; let c : Fin N → ℝ := fun i ↦ ⟪hH.eigenvectorBasis i, x⟫_ℝ
  have hx : ∑ i : Fin N, c i • hH.eigenvectorBasis i = x := hH.eigenvectorBasis.sum_repr' x
  have hinner : ⟪M.toEuclideanLin x, x⟫_ℝ = ∑ i : Fin N, hH.eigenvalues i * c i ^ 2 := by
    rw [real_inner_comm]; conv_lhs => rw [← hx]
    exact (hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c).trans (by simp [Real.norm_eq_abs])
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin N, c i ^ 2 := by
    rw [← hH.eigenvectorBasis.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    simp [c, OrthonormalBasis.repr_apply_apply]
  rw [hinner, hnorm, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hM.minEigenvalue_le_eigenvalue i) (sq_nonneg _),
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hM.eigenvalue_le_one i) (sq_nonneg _)).trans_eq (by simp)⟩
/-- Rayleigh quotient sandwich for the lifted mixing matrix $\overline{\mathbf{M}}$. -/
theorem rayleigh_sandwich_liftedMatrix [NeZero N] (d : ℕ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (z : StackedVec N d) :
    minEigenvalue M hM.isHermitian * ‖z‖ ^ 2 ≤ ⟪(liftedMatrix d M).toEuclideanLin z, z⟫_ℝ ∧
      ⟪(liftedMatrix d M).toEuclideanLin z, z⟫_ℝ ≤ ‖z‖ ^ 2 := by
  rw [inner_toEuclideanLin_liftedMatrix, norm_sq_eq_sum_sliceProj, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (rayleigh_sandwich_mixingMatrix hM (sliceProj j z)).1,
    Finset.sum_le_sum fun j _ ↦ (rayleigh_sandwich_mixingMatrix hM (sliceProj j z)).2⟩
/-- Positive semidefiniteness lifts under $\mathbf{S} \mapsto \mathbf{S} \otimes \mathbf{I}_d$. -/
theorem posSemidef_liftedMatrix (d : ℕ) {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    (liftedMatrix d S).PosSemidef := by
  rcases posSemidef_iff_inner_real.mp hS with ⟨hSymm, hInner⟩
  refine posSemidef_iff_inner_real.mpr ⟨isSymm_liftedMatrix d hSymm, fun z ↦ ?_⟩
  rw [inner_toEuclideanLin_liftedMatrix]; exact Finset.sum_nonneg fun j _ ↦ hInner (sliceProj j z)
/-- For any mixing matrix $\mathbf{M}$, $\mathbf{I}_N - \mathbf{M}$ is positive semidefinite. -/
theorem posSemidef_one_sub_mixingMatrix [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : (1 - M).PosSemidef := by
  refine posSemidef_iff_inner_real.mpr ⟨Matrix.isSymm_one.sub hM.isSymm, fun x ↦ ?_⟩
  have h1 : (1 - M).toEuclideanLin x = x - M.toEuclideanLin x := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [h1, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith [(rayleigh_sandwich_mixingMatrix hM x).2]
/-- For any mixing matrix $\mathbf{M}$, $\mathbf{I}_{Nd} - \overline{\mathbf{M}}$ is PSD. -/
theorem posSemidef_one_sub_liftedMatrix [NeZero N] (d : ℕ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : (1 - liftedMatrix d M).PosSemidef := by
  rw [← liftedMatrix_one N d, ← liftedMatrix_sub]
  exact posSemidef_liftedMatrix d (posSemidef_one_sub_mixingMatrix hM)
/-- Spectral norm bound $\|\mathbf{A} \otimes \mathbf{I}_d\|_2 \le \|\mathbf{A}\|_2$. -/
theorem l2_opNorm_liftedMatrix_le (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖liftedMatrix d A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
  have hz : ‖(liftedMatrix d A).toEuclideanLin z‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2 := by
    rw [norm_sq_eq_sum_sliceProj, mul_pow, norm_sq_eq_sum_sliceProj, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [sliceProj_toEuclideanLin_liftedMatrix, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le A (sliceProj j z)) 2
  simpa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg z))] using Real.sqrt_le_sqrt hz
/-- Spectral norm $\|\mathbf{A} \otimes \mathbf{I}_d\|_2 = \|\mathbf{A}\|_2$ when $d \ge 1$. -/
theorem l2_opNorm_liftedMatrix_eq (d : ℕ) [NeZero d] (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖liftedMatrix d A‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_liftedMatrix_le d A) ?_
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩; rw [Matrix.l2_opNorm_def A]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let z : StackedVec N d := WithLp.toLp 2 (fun p ↦ if p.2 = j₀ then x.ofLp p.1 else 0)
  have hslice_eq : sliceProj j₀ z = x := by ext n; simp [sliceProj, z]
  have hslice_ne : ∀ j : Fin d, j ≠ j₀ → sliceProj j z = 0 := fun j hj ↦ by
    ext n; simp [sliceProj, z, hj]
  have hz_norm : ‖z‖ = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_sum_sliceProj,
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hslice_ne j hj]) (by simp), hslice_eq]
  have hAz_norm : ‖A.toEuclideanLin x‖ ≤ ‖(liftedMatrix d A).toEuclideanLin z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (A.toEuclideanLin x)),
      ← Real.sqrt_sq (norm_nonneg ((liftedMatrix d A).toEuclideanLin z))]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_eq_sum_sliceProj, ← hslice_eq, ← sliceProj_toEuclideanLin_liftedMatrix]
    exact Finset.single_le_sum
      (fun j _ ↦ sq_nonneg ‖sliceProj j ((liftedMatrix d A).toEuclideanLin z)‖)
      (Finset.mem_univ j₀)
  exact hAz_norm.trans ((norm_toEuclideanLin_le (liftedMatrix d A) z).trans_eq (by rw [hz_norm]))
/-- Every mixing matrix $\mathbf{M}$ has spectral norm $\|\mathbf{M}\|_2 = 1$. -/
theorem l2_opNorm_mixingMatrix [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : ‖M‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have hb := Optimization.l2_opNorm_le_max_abs_of_rayleigh_sandwich hM.isSymm
      (a := minEigenvalue M hM.isHermitian) (b := 1) fun x ↦ by
        simpa using rayleigh_sandwich_mixingMatrix hM x
    refine hb.trans ?_; rw [abs_one, max_le_iff]
    exact ⟨abs_le.mpr ⟨hM.neg_one_lt_minEigenvalue.le, hM.minEigenvalue_le_one⟩, le_rfl⟩
  · let u₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 1
    have hu₁_eq : M.toEuclideanLin u₁ = u₁ := by
      ext i; simpa [u₁, Matrix.toLpLin_apply] using congr_fun hM.mulVec_one i
    have hu₁_pos : 0 < ‖u₁‖ := by
      rw [norm_pos_iff]; intro h0
      simpa [u₁] using congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, NeZero.pos N⟩) h0
    have hle := norm_toEuclideanLin_le M u₁; rw [hu₁_eq] at hle; nlinarith
/-- Lifted mixing matrix spectral norm bound $\|\overline{\mathbf{M}}\|_2 \le 1$. -/
theorem l2_opNorm_liftedMatrix_mixingMatrix_le [NeZero N] (d : ℕ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : ‖liftedMatrix d M‖ ≤ 1 :=
  (l2_opNorm_liftedMatrix_le d M).trans (l2_opNorm_mixingMatrix hM).le
/-- Lifted mixing matrix spectral norm $\|\overline{\mathbf{M}}\|_2 = 1$ when $d \ge 1$. -/
theorem l2_opNorm_liftedMatrix_mixingMatrix_eq [NeZero N] (d : ℕ) [NeZero d]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsMixingMatrix M) : ‖liftedMatrix d M‖ = 1 :=
  (l2_opNorm_liftedMatrix_eq d M).trans (l2_opNorm_mixingMatrix hM)

end MixingSpectral

/-! ### Unified contraction, unique fixed point, and FPTE unrolling -/

section ContractionAndUnrolling

open scoped Matrix.Norms.L2Operator

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ}
  {a : ℕ → ℕ → ℝ} {μ L η : ℝ}

private lemma eta_le_two_div_add [NeZero N] (hM : IsMixingMatrix M) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) : η ≤ 2 / (L + μ) := by
  rcases (isContractiveStepsize_iff.mp hη).2 with ⟨_, hle⟩ | ⟨_, hle⟩
  · exact hle.trans (div_le_div_of_nonneg_right
      (by linarith [hM.minEigenvalue_le_one]) (by linarith))
  · exact hle
/-- Under `IsContractiveStepsize`, $0 < \eta \mu$. -/
theorem eta_mul_mu_pos [NeZero N] {hM : M.IsHermitian} (hμ : 0 < μ)
    (hη : IsContractiveStepsize M Z hM μ L η) : 0 < η * μ :=
  mul_pos (isContractiveStepsize_iff.mp hη).1 hμ
/-- Under `IsContractiveStepsize`, $0 \le 1 - \eta \mu$. -/
theorem one_sub_eta_mul_mu_nonneg [NeZero N] (hM : IsMixingMatrix M) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) : 0 ≤ 1 - η * μ := by
  have hmul := (le_div_iff₀ (by linarith)).mp (eta_le_two_div_add hM hμ hμL hη)
  nlinarith [(isContractiveStepsize_iff.mp hη).1]
/-- Under `IsContractiveStepsize`, $1 - \eta \mu < 1$. -/
theorem one_sub_eta_mul_mu_lt_one [NeZero N] {hM : M.IsHermitian} (hμ : 0 < μ)
    (hη : IsContractiveStepsize M Z hM μ L η) : 1 - η * μ < 1 :=
  sub_lt_self 1 (eta_mul_mu_pos hμ hη)
/-- Nonnegativity $0 \le \alpha$ of `contractionFactor`. -/
theorem contractionFactor_nonneg [NeZero N] (hM : IsMixingMatrix M) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (E : ℕ) :
    0 ≤ contractionFactor η μ E := by
  rw [contractionFactor_def]; exact pow_nonneg (one_sub_eta_mul_mu_nonneg hM hμ hμL hη) E
/-- Upper bound $\alpha \le 1$ on `contractionFactor`. -/
theorem contractionFactor_le_one [NeZero N] (hM : IsMixingMatrix M) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (E : ℕ) :
    contractionFactor η μ E ≤ 1 := by
  rw [contractionFactor_def]
  exact pow_le_one₀ (one_sub_eta_mul_mu_nonneg hM hμ hμL hη) (one_sub_eta_mul_mu_lt_one hμ hη).le
/-- Strict contraction $\alpha < 1$ whenever $E \ge 1$. -/
theorem contractionFactor_lt_one [NeZero N] (hM : IsMixingMatrix M) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {E : ℕ} (hE : 1 ≤ E) :
    contractionFactor η μ E < 1 := by
  rw [contractionFactor_def]; exact pow_lt_one₀ (one_sub_eta_mul_mu_nonneg hM hμ hμL hη)
    (one_sub_eta_mul_mu_lt_one hμ hη) (by omega)
/-- Strict positivity $0 < \alpha$ whenever $0 < 1 - \eta \mu$. -/
theorem contractionFactor_pos_of_pos (h : 0 < 1 - η * μ) (E : ℕ) : 0 < contractionFactor η μ E := by
  rw [contractionFactor_def]; exact pow_pos h E
private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B * A).toEuclideanLin x = B.toEuclideanLin (A.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Unified single-step contraction of `updateOp` for both DGD and ATC diffusion. -/
theorem norm_updateOp_sub_le [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) (u v : StackedVec N d) :
    ‖updateOp M Z ℓ a η t u - updateOp M Z ℓ a η t v‖ ≤ (1 - η * μ) * ‖u - v‖ := by
  obtain ⟨A, hA_symm, hA_lo, hA_hi, hA_sec⟩ := exists_meanHessian_stackedVec
    (differentiable_stackedWeightedLoss hℓ a t) (strongConvexOn_stackedWeightedLoss hℓ ha ht)
    (lipschitz_gradient_stackedWeightedLoss hℓ ha ht) hℓ.mu_le_L v u
  have hdiff : updateOp M Z ℓ a η t u - updateOp M Z ℓ a η t v =
      (liftedMatrix d M - η • (liftedMatrix d Z * A)).toEuclideanLin (u - v) := by
    have hlin (B C : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (z : StackedVec N d) :
        (B - η • C).toEuclideanLin z = B.toEuclideanLin z - η • C.toEuclideanLin z := by
      ext p; simp [Matrix.toLpLin_apply]
    rw [hlin, toEuclideanLin_mul_apply, hA_sec, map_sub, map_sub, smul_sub, updateOp_apply,
      updateOp_apply]; abel
  rw [hdiff]; refine (norm_toEuclideanLin_le _ (u - v)).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg (u - v)))
  have hnn := one_sub_eta_mul_mu_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη
  rcases isContractiveStepsize_iff.mp hη with ⟨hη_pos, ⟨hZ, hη_le⟩ | ⟨hZ, hη_le⟩⟩
  · rw [hZ, liftedMatrix_one, one_mul]
    refine (Optimization.l2_opNorm_sub_smul_le (isSymm_liftedMatrix d hM.isSymm) hA_symm
      hA_lo hA_hi hη_pos.le (m_min := minEigenvalue M hM.isHermitian) (m_max := 1) fun z ↦ by
        simpa using rayleigh_sandwich_liftedMatrix d hM z).trans ?_
    rw [abs_of_nonneg hnn, max_le_iff]
    refine ⟨le_rfl, abs_le.mpr ⟨?_, by nlinarith [hM.minEigenvalue_le_one, hℓ.mu_le_L]⟩⟩
    linarith [(le_div_iff₀ (by linarith [hℓ.mu_pos, hℓ.mu_le_L])).mp hη_le]
  · rw [hZ]
    have hfac : liftedMatrix d M - η • (liftedMatrix d M * A) = liftedMatrix d M * (1 - η • A) := by
      rw [mul_sub, mul_one, mul_smul_comm]
    rw [hfac]
    have hsub : ‖liftedMatrix d M * (1 - η • A)‖ ≤ ‖1 - η • A‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
        (l2_opNorm_liftedMatrix_mixingMatrix_le d hM) (norm_nonneg _)).trans_eq (one_mul _))
    refine hsub.trans ((Optimization.l2_opNorm_one_sub_smul_le hA_symm hA_lo hA_hi hη_pos.le).trans
      ?_)
    rw [abs_of_nonneg hnn, max_le_iff]
    refine ⟨le_rfl, abs_le.mpr ⟨?_, by nlinarith [hℓ.mu_le_L]⟩⟩
    linarith [(le_div_iff₀ (by linarith [hℓ.mu_pos, hℓ.mu_le_L])).mp hη_le]
/-- `updateOp` satisfies `ContractingWith` with constant $1 - \eta \mu \in [0, 1)$. -/
theorem contractingWith_updateOp [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) :
    ContractingWith ⟨1 - η * μ, one_sub_eta_mul_mu_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη⟩
      (updateOp M Z ℓ a η t) :=
  ⟨one_sub_eta_mul_mu_lt_one hℓ.mu_pos hη,
    lipschitzWith_iff_norm_sub_le.mpr (norm_updateOp_sub_le hM hℓ ha hη ht)⟩
/-- Macro-update contraction of `macroUpdateOp` with factor $\alpha = (1 - \eta \mu)^E$. -/
theorem norm_macroUpdateOp_sub_le [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) (E : ℕ)
    (u v : StackedVec N d) : ‖macroUpdateOp M Z ℓ a η E t u - macroUpdateOp M Z ℓ a η E t v‖ ≤
      contractionFactor η μ E * ‖u - v‖ := by
  rw [macroUpdateOp_def, contractionFactor_def]
  induction E with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    exact (norm_updateOp_sub_le hM hℓ ha hη ht _ _).trans ((mul_le_mul_of_nonneg_left ih
      (one_sub_eta_mul_mu_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη)).trans_eq (by ring))
/-- When $E \ge 1$, `macroUpdateOp` satisfies `ContractingWith` with factor $\alpha \in [0, 1)$. -/
theorem contractingWith_macroUpdateOp [NeZero N] {E t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (hE : 1 ≤ E) (ht : 1 ≤ t) :
    ContractingWith ⟨contractionFactor η μ E,
      contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E⟩ (macroUpdateOp M Z ℓ a η E t) :=
  ⟨contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE,
    lipschitzWith_iff_norm_sub_le.mpr (norm_macroUpdateOp_sub_le hM hℓ ha hη ht E)⟩
/-- Banach fixed-point existence and uniqueness for `updateOp` at time $t \ge 1$. -/
theorem existsUnique_fixedPoint [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) :
    ∃! w : StackedVec N d, updateOp M Z ℓ a η t w = w := by
  have hc := contractingWith_updateOp hM hℓ ha hη ht
  exact ⟨ContractingWith.fixedPoint (updateOp M Z ℓ a η t) hc, hc.fixedPoint_isFixedPt,
    fun _ hw ↦ hc.fixedPoint_unique hw⟩
/-- Defining fixed-point equation $\phi_t(\widetilde{\bm{\mathsf{w}}}_t) =
\widetilde{\bm{\mathsf{w}}}_t$. -/
theorem fixedPoint_spec [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) :
    updateOp M Z ℓ a η t (fixedPoint M Z ℓ a η t) = fixedPoint M Z ℓ a η t :=
  fixedPoint_eq_of_exists (existsUnique_fixedPoint hM hℓ ha hη ht).exists
/-- Uniqueness of `fixedPoint` for the single-step update operator `updateOp`. -/
theorem fixedPoint_unique [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) {w : StackedVec N d}
    (hw : updateOp M Z ℓ a η t w = w) : w = fixedPoint M Z ℓ a η t :=
  (existsUnique_fixedPoint hM hℓ ha hη ht).unique hw (fixedPoint_spec hM hℓ ha hη ht)
/-- `fixedPoint` is also a fixed point of `macroUpdateOp`. -/
theorem macroUpdateOp_fixedPoint [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) (E : ℕ) :
    macroUpdateOp M Z ℓ a η E t (fixedPoint M Z ℓ a η t) = fixedPoint M Z ℓ a η t := by
  rw [macroUpdateOp_def]; exact Function.IsFixedPt.iterate (fixedPoint_spec hM hℓ ha hη ht) E
/-- When $E \ge 1$, `fixedPoint` is the unique fixed point of `macroUpdateOp`. -/
theorem macroUpdateOp_fixedPoint_unique [NeZero N] {E t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (hE : 1 ≤ E) (ht : 1 ≤ t)
    {w : StackedVec N d} (hw : macroUpdateOp M Z ℓ a η E t w = w) : w = fixedPoint M Z ℓ a η t :=
  (contractingWith_macroUpdateOp hM hℓ ha hη hE ht).fixedPoint_unique hw |>.trans
    ((contractingWith_macroUpdateOp hM hℓ ha hη hE ht).fixedPoint_unique
      (macroUpdateOp_fixedPoint hM hℓ ha hη ht E)).symm
/-- Stationary linear relation $(\mathbf{I} - \overline{\mathbf{M}}) \widetilde{\bm{\mathsf{w}}}_t
+ \eta \overline{\mathbf{Z}} \nabla \overline{f}_t(\widetilde{\bm{\mathsf{w}}}_t) = \mathbf{0}$. -/
theorem fixedPoint_linear_relation [NeZero N] {t : ℕ} (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (ht : 1 ≤ t) :
    (1 - liftedMatrix d M).toEuclideanLin (fixedPoint M Z ℓ a η t) +
      η • (liftedMatrix d Z).toEuclideanLin
        (gradient (stackedWeightedLoss ℓ a t) (fixedPoint M Z ℓ a η t)) = 0 := by
  have hfp := fixedPoint_spec hM hℓ ha hη ht; rw [updateOp_apply] at hfp
  have h1 : (1 - liftedMatrix d M).toEuclideanLin (fixedPoint M Z ℓ a η t) =
      fixedPoint M Z ℓ a η t - (liftedMatrix d M).toEuclideanLin (fixedPoint M Z ℓ a η t) := by
    ext p; simp [Matrix.toLpLin_apply]
  rw [h1]; conv_lhs => enter [1, 1]; rw [← hfp]
  abel

/-- Triangle-inequality decomposition of `trackingError` into FPTE plus asymptotic bias. -/
theorem trackingError_le_add_bias (M Z : Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ)
    (w₀ : StackedVec N d) (t : ℕ) : trackingError M Z ℓ a η E w₀ t ≤
      fixedPointTrackingError M Z ℓ a η E w₀ t +
        ‖fixedPoint M Z ℓ a η t - stackedGlobalMinimizer ℓ a t‖ := by
  rw [trackingError_apply, fixedPointTrackingError_apply]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
/-- Initial-step fixed-point tracking error bound at $t = 1$. -/
theorem fixedPointTrackingError_one_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (E : ℕ) (w₀ : StackedVec N d) :
    fixedPointTrackingError M Z ℓ a η E w₀ 1 ≤
      contractionFactor η μ E * ‖w₀ - fixedPoint M Z ℓ a η 1‖ := by
  have hfp := macroUpdateOp_fixedPoint hM hℓ ha hη le_rfl E
  rw [fixedPointTrackingError_apply, iterateSeq_succ, iterateSeq_zero]; conv_lhs => rw [← hfp]
  exact norm_macroUpdateOp_sub_le hM hℓ ha hη le_rfl E w₀ _
/-- One-step recursion for `fixedPointTrackingError`. -/
theorem fixedPointTrackingError_succ_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (E : ℕ) (w₀ : StackedVec N d) (t : ℕ) :
    fixedPointTrackingError M Z ℓ a η E w₀ (t + 1) ≤
      contractionFactor η μ E * fixedPointTrackingError M Z ℓ a η E w₀ t +
        contractionFactor η μ E * ‖fixedPoint M Z ℓ a η (t + 1) - fixedPoint M Z ℓ a η t‖ := by
  have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
  have hfp := macroUpdateOp_fixedPoint hM hℓ ha hη ht1 E
  have hstep : fixedPointTrackingError M Z ℓ a η E w₀ (t + 1) ≤
      contractionFactor η μ E * ‖iterateSeq M Z ℓ a η E w₀ t - fixedPoint M Z ℓ a η (t + 1)‖ := by
    rw [fixedPointTrackingError_apply, iterateSeq_succ]; conv_lhs => enter [1, 2]; rw [← hfp]
    exact norm_macroUpdateOp_sub_le hM hℓ ha hη ht1 E _ _
  refine hstep.trans ((mul_le_mul_of_nonneg_left ?_
    (contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E)).trans_eq (mul_add _ _ _))
  rw [fixedPointTrackingError_apply,
    norm_sub_rev (fixedPoint M Z ℓ a η (t + 1)) (fixedPoint M Z ℓ a η t)]
  exact norm_sub_le_norm_sub_add_norm_sub (iterateSeq M Z ℓ a η E w₀ t)
    (fixedPoint M Z ℓ a η t) (fixedPoint M Z ℓ a η (t + 1))
/-- General unrolled `fixedPointTrackingError` bound starting from any intermediate $k \le t$. -/
theorem fixedPointTrackingError_le_unrolled_from [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (E : ℕ) (w₀ : StackedVec N d)
    {k t : ℕ} (hkt : k ≤ t) : fixedPointTrackingError M Z ℓ a η E w₀ t ≤
      (contractionFactor η μ E) ^ (t - k) * fixedPointTrackingError M Z ℓ a η E w₀ k +
        ∑ i ∈ Finset.Ico k t, (contractionFactor η μ E) ^ (t - i) *
          ‖fixedPoint M Z ℓ a η (i + 1) - fixedPoint M Z ℓ a η i‖ := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  induction t, hkt using Nat.le_induction with
  | base => simp
  | succ t hkt ih =>
    refine (fixedPointTrackingError_succ_le hM hℓ ha hη E w₀ t).trans
      ((add_le_add (mul_le_mul_of_nonneg_left ih hα0) le_rfl).trans_eq ?_)
    rw [Nat.succ_sub hkt, pow_succ', mul_assoc, Finset.sum_Ico_succ_top hkt,
      Nat.add_sub_cancel_left, pow_one, mul_add, Finset.mul_sum, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Nat.succ_sub (Finset.mem_Ico.mp hi).2.le, pow_succ', mul_assoc]
/-- Unrolled `fixedPointTrackingError` bound from initialization for all $t \ge 1$. -/
theorem fixedPointTrackingError_le_unrolled [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) (E : ℕ) (w₀ : StackedVec N d)
    {t : ℕ} (ht : 1 ≤ t) : fixedPointTrackingError M Z ℓ a η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
        ∑ i ∈ Finset.Ico 1 t, (contractionFactor η μ E) ^ (t - i) *
          ‖fixedPoint M Z ℓ a η (i + 1) - fixedPoint M Z ℓ a η i‖ := by
  refine (fixedPointTrackingError_le_unrolled_from hM hℓ ha hη E w₀ ht).trans (add_le_add ?_ le_rfl)
  have hα_pow := pow_nonneg (contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E) (t - 1)
  exact (mul_le_mul_of_nonneg_left (fixedPointTrackingError_one_le hM hℓ ha hη E w₀)
    hα_pow).trans_eq (by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel ht])

end ContractionAndUnrolling

end Papers.arxiv_2608_09565

end
