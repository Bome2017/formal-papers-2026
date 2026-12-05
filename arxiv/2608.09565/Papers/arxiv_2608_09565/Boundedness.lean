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

public import Papers.arxiv_2608_09565.Contraction

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Boundedness of Global Minimizers, Fixed Points, Trajectories, and Gradients

Complete formalization of Lemma 2 of `arXiv:2608.09565v1` under standard Lean axioms, establishing
time-uniform norm bounds on the global minimizer $\overline{\mathbf{w}}_t^*$, the single-step
fixed points $\widetilde{\bm{\mathsf{w}}}_t$ across DGD, general ATC diffusion, and positive
semidefinite ATC diffusion (including the Moore–Penrose nullspace projector range identity), ball
invariance of the macro-iterate trajectory, and uniform gradient bounds at fixed points and
consensus global minimizers.

## Source correspondence

- `one_le_sqrt_condNumber`, `sqrt_condNumber_le_condNumber`,
  `mul_sqrt_condNumber_le_fixedPointBoundConst`, `fixedPointBoundConst_le_mul_condNumber`:
  condition-number and algorithm-constant ordering (`\label{eq:fixedpoint-bnd-compact}`,
  `\label{eq:grad-bnd-G}`).
- `localLoss_zero_sub_le`, `weightedGlobalLoss_zero_sub_le`,
  `weightedGlobalLoss_zero_sub_globalMinimizer_le`, `norm_globalMinimizer_sq_le_sub`,
  `norm_globalMinimizer_le`, `norm_stackedGlobalMinimizer_le`,
  `norm_stackedGlobalMinimizer_le_fixedPointBoundConst`: global minimizer bound
  (`\label{lem:boundedness_compact}`, `\label{eq:global-min-bnd}`,
  `\label{eq:global-min-bnd_interm}`, `\label{eq:global-min-bnd_interm1}`).
- `norm_gradient_local_zero_le`, `norm_gradient_stackedInstantLoss_zero_le`,
  `norm_gradient_stackedWeightedLoss_zero_le`, `norm_updateOp_zero_le`: gradient and update bounds
  at the origin (`\label{lem:boundedness_compact}`).
- `stackedWeightedLoss_zero_sub_le`, `norm_fixedPoint_dgd_le`, `norm_fixedPoint_le_mul_condNumber`,
  `norm_fixedPoint_diffusion_le`, `liftedMatrix_nullProj_mul_self`,
  `liftedMatrix_nullProj_fixedPoint_diffusion`,
  `exists_toEuclideanLin_liftedMatrix_eq_fixedPoint_diffusion`,
  `posSemidef_one_sub_mul_mixingMatrix`, `posSemidef_one_sub_liftedMatrix_mul`,
  `inner_gradient_fixedPoint_diffusion_nonpos`, `norm_fixedPoint_diffusion_posSemidef_le`,
  `norm_fixedPoint_le`: fixed-point norm bounds across DGD, general diffusion, and PSD diffusion
  (`\label{eq:fixedpoint-bnd-compact}`, `\label{eq:fp_dgd}`, `\label{eq:fp_energy_dgd}`,
  `\label{eq:fixedpoint-bnd_interm}`, `\label{eq:fixedpoint-interm1}`,
  `\label{eq:fixedpoint_bound_contraction}`, `\label{eq:fp_atc}`,
  `\label{eq:ATC_refined_fp_range_M}`, `\label{eq:innerprod_atc}`).
- `norm_macroUpdateOp_le`, `norm_iterateSeq_le`, `fixedPointTrackingError_le_ball`: affine ball
  invariance of macro updates, iterate trajectory norm bound, and intermediate FPTE ball bound.
- `norm_gradient_stackedWeightedLoss_fixedPoint_le`,
  `norm_gradient_stackedInstantLoss_fixedPoint_le`,
  `norm_gradient_stackedWeightedLoss_minimizer_le`, `grad_bounds_compact`: uniform gradient norm
  bounds (`\label{eq:gradient-bnd_interm}`, `\label{eq:grad-bnd-G}`).
-/

public section

namespace Papers.arxiv_2608_09565

open PaperLib.Optimization.FirstOrder
open scoped Matrix Kronecker InnerProductSpace

variable {N d : ℕ}

/-! ### Condition-number, fixed-point constant, and gradient constant ordering -/

/-- Lower bound $1 \le \sqrt{\kappa}$ when $0 < \mu \le L$. -/
theorem one_le_sqrt_condNumber {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 ≤ Real.sqrt (condNumber μ L) := by
  simpa using Real.sqrt_le_sqrt (one_le_condNumber hμ hμL)

/-- Upper bound $\sqrt{\kappa} \le \kappa$ when $0 < \mu \le L$. -/
theorem sqrt_condNumber_le_condNumber {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    Real.sqrt (condNumber μ L) ≤ condNumber μ L := by
  have h1 : 1 ≤ Real.sqrt (condNumber μ L) := one_le_sqrt_condNumber hμ hμL
  have h0 : 0 ≤ Real.sqrt (condNumber μ L) := zero_le_one.trans h1
  calc Real.sqrt (condNumber μ L)
      = 1 * Real.sqrt (condNumber μ L) := (one_mul _).symm
    _ ≤ Real.sqrt (condNumber μ L) * Real.sqrt (condNumber μ L) :=
        mul_le_mul_of_nonneg_right h1 h0
    _ = condNumber μ L := Real.mul_self_sqrt (condNumber_pos hμ hμL).le

/-- Lower bound $C \sqrt{\kappa} \le C_Z$ on `fixedPointBoundConst`. -/
theorem mul_sqrt_condNumber_le_fixedPointBoundConst (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    C * Real.sqrt (condNumber μ L) ≤ fixedPointBoundConst M Z C μ L := by
  rw [fixedPointBoundConst_def]
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (sqrt_condNumber_le_condNumber hμ hμL) hC

/-- Upper bound $C_Z \le C \kappa$ on `fixedPointBoundConst`. -/
theorem fixedPointBoundConst_le_mul_condNumber (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    fixedPointBoundConst M Z C μ L ≤ C * condNumber μ L := by
  rw [fixedPointBoundConst_def]
  split_ifs
  · exact mul_le_mul_of_nonneg_left (sqrt_condNumber_le_condNumber hμ hμL) hC
  · exact le_rfl

/-- Lower bound $C \le C_Z$ on `fixedPointBoundConst`. -/
theorem self_le_fixedPointBoundConst (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    C ≤ fixedPointBoundConst M Z C μ L := by
  calc C = C * 1 := (mul_one C).symm
    _ ≤ C * Real.sqrt (condNumber μ L) :=
        mul_le_mul_of_nonneg_left (one_le_sqrt_condNumber hμ hμL) hC
    _ ≤ fixedPointBoundConst M Z C μ L :=
        mul_sqrt_condNumber_le_fixedPointBoundConst M Z hC hμ hμL

/-- Nonnegativity $0 \le C_Z$ of `fixedPointBoundConst`. -/
theorem fixedPointBoundConst_nonneg (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ fixedPointBoundConst M Z C μ L :=
  hC.trans (self_le_fixedPointBoundConst M Z hC hμ hμL)

/-- Strict positivity $0 < C_Z$ of `fixedPointBoundConst` when $0 < C$. -/
theorem fixedPointBoundConst_pos (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 < C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 < fixedPointBoundConst M Z C μ L :=
  lt_of_lt_of_le hC (self_le_fixedPointBoundConst M Z hC.le hμ hμL)

/-- Nonnegativity $0 \le G_Z$ of `gradBoundConst`. -/
theorem gradBoundConst_nonneg (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ gradBoundConst M Z C μ L := by
  rw [gradBoundConst_def]
  have hL : 0 ≤ L := hμ.le.trans hμL
  have hCZ : 0 ≤ fixedPointBoundConst M Z C μ L := fixedPointBoundConst_nonneg M Z hC hμ hμL
  positivity

/-- Strict positivity $0 < G_Z$ of `gradBoundConst` when $N \ge 1$ and $0 < C$. -/
theorem gradBoundConst_pos [NeZero N] (M Z : Matrix (Fin N) (Fin N) ℝ)
    {C μ L : ℝ} (hC : 0 < C) (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 < gradBoundConst M Z C μ L := by
  rw [gradBoundConst_def]
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hCZ : 0 < fixedPointBoundConst M Z C μ L := fixedPointBoundConst_pos M Z hC hμ hμL
  positivity

/-! ### Global minimizer norm bounds -/

section GlobalMinimizerBounds

variable {ℓ : Fin N → ℕ → LocalVec d → ℝ} {a : ℕ → ℕ → ℝ} {C μ L : ℝ}

private lemma gradient_eq_zero_of_isMinOn_local (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (n : Fin N) {t : ℕ} (ht : 1 ≤ t) {wStar : LocalVec d}
    (hwStar : IsMinOn (ℓ n t) Set.univ wStar) :
    gradient (ℓ n t) wStar = 0 :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn ((hℓ.strongConvexOn n t ht).convexOn
    (fun r ↦ mul_nonneg (div_nonneg hℓ.mu_pos.le zero_le_two) (sq_nonneg r)))
    (fun z ↦ (hℓ.differentiable n t ht z).hasGradientAt) wStar).mp hwStar

private lemma localLoss_quad_upper (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (n : Fin N) {t : ℕ} (ht : 1 ≤ t) (u v : LocalVec d) :
    ℓ n t v ≤ ℓ n t u + ⟪gradient (ℓ n t) u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 :=
  (TauCeti.hasLipschitzGrad_iff.mpr ⟨hℓ.mu_pos.le.trans hℓ.mu_le_L,
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hℓ.differentiable n t ht z).hasGradientAt,
    hℓ.lipschitz_grad n t ht⟩).apply_le_add_inner_add_div_norm_sq u v

/-- Sample-loss upper gap $\ell_{n,t}(\mathbf{0}) - \ell_{n,t}(\mathbf{w}) \le \frac{L}{2} C^2$
from $L$-smoothness and bounded sample minimizers. -/
theorem localLoss_zero_sub_le (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (n : Fin N) {t : ℕ} (ht : 1 ≤ t) (w : LocalVec d) :
    ℓ n t 0 - ℓ n t w ≤ L / 2 * C ^ 2 := by
  obtain ⟨hC_pos, hMin⟩ := hasBoundedSampleMinimizers_iff.mp hC
  obtain ⟨wStar, hwStar_min, hwStar_norm⟩ := hMin n t ht
  have hgrad : gradient (ℓ n t) wStar = 0 := gradient_eq_zero_of_isMinOn_local hℓ n ht hwStar_min
  have hup := localLoss_quad_upper hℓ n ht wStar 0
  rw [hgrad, inner_zero_left, add_zero, zero_sub, norm_neg] at hup
  have hmin : ℓ n t wStar ≤ ℓ n t w := hwStar_min trivial
  have hL0 : 0 ≤ L / 2 := div_nonneg (hℓ.mu_pos.le.trans hℓ.mu_le_L) zero_le_two
  have hsq : ‖wStar‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg wStar) hwStar_norm 2
  linarith [mul_le_mul_of_nonneg_left hsq hL0]

/-- Global objective gap $\overline{F}_t(\mathbf{0}) - \overline{F}_t(\mathbf{w}) \le
\frac{L}{2} C^2$ for every $\mathbf{w} \in \mathbb{R}^d$. -/
theorem weightedGlobalLoss_zero_sub_le [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t)
    (w : LocalVec d) :
    weightedGlobalLoss ℓ a t 0 - weightedGlobalLoss ℓ a t w ≤ L / 2 * C ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [weightedGlobalLoss_apply, weightedGlobalLoss_apply, ← Finset.sum_sub_distrib]
  calc ∑ i ∈ Finset.Icc 1 t, (a t i * centralizedLoss ℓ i 0 - a t i * centralizedLoss ℓ i w)
      = ∑ i ∈ Finset.Icc 1 t, a t i *
          ((N : ℝ)⁻¹ * ∑ n : Fin N, (ℓ n i 0 - ℓ n i w)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [centralizedLoss_apply, centralizedLoss_apply, ← mul_sub, ← mul_sub,
          Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ Finset.Icc 1 t, a t i * (L / 2 * C ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ha.nonneg hi)
        calc (N : ℝ)⁻¹ * ∑ n : Fin N, (ℓ n i 0 - ℓ n i w)
            ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, (L / 2 * C ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun n _ ↦
                  localLoss_zero_sub_le hℓ hC n (Finset.mem_Icc.mp hi).1 w)
                (by positivity)
          _ = L / 2 * C ^ 2 := by simp [hN]
    _ = L / 2 * C ^ 2 := by rw [← Finset.sum_mul, ha.sum_eq_one ht, one_mul]

/-- Global objective optimality gap $\overline{F}_t(\mathbf{0}) -
\overline{F}_t(\overline{\mathbf{w}}_t^*) \le \frac{L}{2} C^2$. -/
theorem weightedGlobalLoss_zero_sub_globalMinimizer_le [NeZero N]
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    weightedGlobalLoss ℓ a t 0 - weightedGlobalLoss ℓ a t (globalMinimizer ℓ a t) ≤
      L / 2 * C ^ 2 :=
  weightedGlobalLoss_zero_sub_le hℓ hC ha ht (globalMinimizer ℓ a t)

/-- Quadratic growth bound $\|\overline{\mathbf{w}}_t^*\|^2 \le \frac{2}{\mu}
(\overline{F}_t(\mathbf{0}) - \overline{F}_t(\overline{\mathbf{w}}_t^*))$. -/
theorem norm_globalMinimizer_sq_le_sub [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ‖globalMinimizer ℓ a t‖ ^ 2 ≤
      2 / μ * (weightedGlobalLoss ℓ a t 0 - weightedGlobalLoss ℓ a t (globalMinimizer ℓ a t)) := by
  have hlo := weightedGlobalLoss_quad_lower hℓ ha ht (globalMinimizer ℓ a t) 0
  rw [gradient_weightedGlobalLoss_globalMinimizer hℓ ha ht, inner_zero_left, add_zero, zero_sub,
    norm_neg] at hlo
  have hsub : μ / 2 * ‖globalMinimizer ℓ a t‖ ^ 2 ≤
      weightedGlobalLoss ℓ a t 0 - weightedGlobalLoss ℓ a t (globalMinimizer ℓ a t) := by
    linarith
  exact ((le_div_iff₀' (half_pos hℓ.mu_pos)).mpr hsub).trans_eq (by ring)

/-- Uniform norm bound $\|\overline{\mathbf{w}}_t^*\| \le C \sqrt{\kappa}$ on the global minimizer
for all $t \ge 1$. -/
theorem norm_globalMinimizer_le [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ‖globalMinimizer ℓ a t‖ ≤ C * Real.sqrt (condNumber μ L) := by
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hκ0 : 0 ≤ condNumber μ L := (condNumber_pos hℓ.mu_pos hℓ.mu_le_L).le
  have hrhs0 : 0 ≤ C * Real.sqrt (condNumber μ L) := mul_nonneg hC0 (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs0]
  refine Real.sqrt_le_sqrt ?_
  have hsq := (norm_globalMinimizer_sq_le_sub hℓ ha ht).trans
    (mul_le_mul_of_nonneg_left (weightedGlobalLoss_zero_sub_globalMinimizer_le hℓ hC ha ht)
      (div_nonneg zero_le_two hℓ.mu_pos.le))
  refine hsq.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hκ0, condNumber_def]
  have hμ : μ ≠ 0 := hℓ.mu_pos.ne'
  field_simp

/-- Consensus-stacked global minimizer norm bound $\|\overline{\bm{\mathsf{w}}}_t^*\| \le
\sqrt{N} C \sqrt{\kappa}$. -/
theorem norm_stackedGlobalMinimizer_le [NeZero N] (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ‖stackedGlobalMinimizer ℓ a t‖ ≤ Real.sqrt N * (C * Real.sqrt (condNumber μ L)) := by
  rw [stackedGlobalMinimizer_def, norm_consensusVec]
  exact mul_le_mul_of_nonneg_left (norm_globalMinimizer_le hℓ hC ha ht) (Real.sqrt_nonneg N)

/-- Consensus-stacked global minimizer norm bound in terms of `fixedPointBoundConst`:
$\|\overline{\bm{\mathsf{w}}}_t^*\| \le \sqrt{N} C_Z$. -/
theorem norm_stackedGlobalMinimizer_le_fixedPointBoundConst [NeZero N]
    (M Z : Matrix (Fin N) (Fin N) ℝ) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ‖stackedGlobalMinimizer ℓ a t‖ ≤ Real.sqrt N * fixedPointBoundConst M Z C μ L :=
  (norm_stackedGlobalMinimizer_le hℓ hC ha ht).trans
    (mul_le_mul_of_nonneg_left
      (mul_sqrt_condNumber_le_fixedPointBoundConst M Z
        (hasBoundedSampleMinimizers_iff.mp hC).1.le hℓ.mu_pos hℓ.mu_le_L)
      (Real.sqrt_nonneg N))

/-! ### Gradient bounds at zero and one-step update norm at zero -/

/-- Local sample gradient bound $\|\nabla \ell_{n,t}(\mathbf{0})\| \le L C$ for $t \ge 1$. -/
theorem norm_gradient_local_zero_le (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (n : Fin N) {t : ℕ} (ht : 1 ≤ t) :
    ‖gradient (ℓ n t) 0‖ ≤ L * C := by
  obtain ⟨_, hMin⟩ := hasBoundedSampleMinimizers_iff.mp hC
  obtain ⟨wStar, hwStar_min, hwStar_norm⟩ := hMin n t ht
  have hgrad : gradient (ℓ n t) wStar = 0 := gradient_eq_zero_of_isMinOn_local hℓ n ht hwStar_min
  calc ‖gradient (ℓ n t) 0‖
      = ‖gradient (ℓ n t) 0 - gradient (ℓ n t) wStar‖ := by rw [hgrad, sub_zero]
    _ ≤ L * ‖(0 : LocalVec d) - wStar‖ := hℓ.lipschitz_grad n t ht 0 wStar
    _ = L * ‖wStar‖ := by rw [zero_sub, norm_neg]
    _ ≤ L * C := mul_le_mul_of_nonneg_left hwStar_norm (hℓ.mu_pos.le.trans hℓ.mu_le_L)

/-- Instantaneous stacked gradient bound $\|\nabla f_t(\mathbf{0})\| \le \sqrt{N} L C$ for
$t \ge 1$. -/
theorem norm_gradient_stackedInstantLoss_zero_le (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) {t : ℕ} (ht : 1 ≤ t) :
    ‖gradient (stackedInstantLoss ℓ t) 0‖ ≤ Real.sqrt N * L * C := by
  have hL0 : 0 ≤ L := hℓ.mu_pos.le.trans hℓ.mu_le_L
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hrhs0 : 0 ≤ Real.sqrt N * L * C := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs0]
  refine Real.sqrt_le_sqrt ?_
  rw [gradient_stackedInstantLoss hℓ ht 0, norm_blockStack_sq]
  calc ∑ n : Fin N, ‖gradient (ℓ n t) (blockProj n 0)‖ ^ 2
      ≤ ∑ _n : Fin N, (L * C) ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [map_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_local_zero_le hℓ hC n ht) 2
    _ = (Real.sqrt N * L * C) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring

/-- Weighted stacked gradient bound $\|\nabla \overline{f}_t(\mathbf{0})\| \le \sqrt{N} L C$ for
$t \ge 1$. -/
theorem norm_gradient_stackedWeightedLoss_zero_le (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ‖gradient (stackedWeightedLoss ℓ a t) 0‖ ≤ Real.sqrt N * L * C := by
  rw [gradient_stackedWeightedLoss hℓ a t 0]
  calc ‖∑ i ∈ Finset.Icc 1 t, a t i • gradient (stackedInstantLoss ℓ i) 0‖
      ≤ ∑ i ∈ Finset.Icc 1 t, ‖a t i • gradient (stackedInstantLoss ℓ i) 0‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.Icc 1 t, a t i * ‖gradient (stackedInstantLoss ℓ i) 0‖ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha.nonneg hi)]
    _ ≤ ∑ i ∈ Finset.Icc 1 t, a t i * (Real.sqrt N * L * C) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (norm_gradient_stackedInstantLoss_zero_le hℓ hC (Finset.mem_Icc.mp hi).1) (ha.nonneg hi)
    _ = Real.sqrt N * L * C := by rw [← Finset.sum_mul, ha.sum_eq_one ht, one_mul]

end GlobalMinimizerBounds

/-! ### Fixed-point norm bounds across DGD, general diffusion, and PSD diffusion -/

section FixedPointBounds

open scoped Matrix.Norms.L2Operator

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ}
  {a : ℕ → ℕ → ℝ} {C μ L η : ℝ}

private lemma toEuclideanLin_mul_apply' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B * A).toEuclideanLin x = B.toEuclideanLin (A.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_sub_apply' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B - A).toEuclideanLin x = B.toEuclideanLin x - A.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪S.toEuclideanLin x, y⟫_ℝ = ⟪x, S.toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪S.toEuclideanLin x, x⟫_ℝ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct, mul_comm] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 x.ofLp

private lemma posSemidef_of_isSymm_and_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hSymm : S.IsSymm)
    (hInner : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪S.toEuclideanLin x, x⟫_ℝ) :
    S.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨hSymm, fun v ↦ ?_⟩
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct, mul_comm] using
    hInner (WithLp.toLp 2 v)

/-- One-step update norm bound at zero: $\|\phi_t(\mathbf{0})\| \le \eta \sqrt{N} L C$. -/
theorem norm_updateOp_zero_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖updateOp M Z ℓ a η t 0‖ ≤ η * (Real.sqrt N * L * C) := by
  rcases isContractiveStepsize_iff.mp hη with ⟨hη_pos, ⟨hZ, _⟩ | ⟨hZ, _⟩⟩
  · rw [updateOp_apply, map_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη_pos, hZ, liftedMatrix_one, Matrix.toLpLin_one, LinearMap.id_apply]
    exact mul_le_mul_of_nonneg_left (norm_gradient_stackedWeightedLoss_zero_le hℓ hC ha ht)
      hη_pos.le
  · rw [updateOp_apply, map_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη_pos, hZ]
    refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
    calc ‖(liftedMatrix d M).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) 0)‖
        ≤ ‖liftedMatrix d M‖ * ‖gradient (stackedWeightedLoss ℓ a t) 0‖ :=
          norm_toEuclideanLin_le _ _
      _ ≤ 1 * ‖gradient (stackedWeightedLoss ℓ a t) 0‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_liftedMatrix_mixingMatrix_le d hM) (norm_nonneg _)
      _ ≤ Real.sqrt N * L * C := by
          rw [one_mul]; exact norm_gradient_stackedWeightedLoss_zero_le hℓ hC ha ht

/-- Stacked weighted loss upper gap $\overline{f}_t(\mathbf{0}) - \overline{f}_t(\bm{\mathsf{w}})
\le \frac{N L}{2} C^2$ for all $\bm{\mathsf{w}} \in \mathbb{R}^{Nd}$. -/
theorem stackedWeightedLoss_zero_sub_le (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t)
    (w : StackedVec N d) :
    stackedWeightedLoss ℓ a t 0 - stackedWeightedLoss ℓ a t w ≤ (N : ℝ) * (L / 2 * C ^ 2) := by
  rw [stackedWeightedLoss_apply, stackedWeightedLoss_apply, ← Finset.sum_sub_distrib]
  calc ∑ i ∈ Finset.Icc 1 t, (a t i * stackedInstantLoss ℓ i 0 - a t i * stackedInstantLoss ℓ i w)
      = ∑ i ∈ Finset.Icc 1 t, a t i * ∑ n : Fin N, (ℓ n i 0 - ℓ n i (blockProj n w)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [stackedInstantLoss_apply, stackedInstantLoss_apply, ← mul_sub,
          ← Finset.sum_sub_distrib]
        simp
    _ ≤ ∑ i ∈ Finset.Icc 1 t, a t i * ((N : ℝ) * (L / 2 * C ^ 2)) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ha.nonneg hi)
        calc ∑ n : Fin N, (ℓ n i 0 - ℓ n i (blockProj n w))
            ≤ ∑ _n : Fin N, (L / 2 * C ^ 2) :=
              Finset.sum_le_sum fun n _ ↦
                localLoss_zero_sub_le hℓ hC n (Finset.mem_Icc.mp hi).1 (blockProj n w)
          _ = (N : ℝ) * (L / 2 * C ^ 2) := by simp
    _ = (N : ℝ) * (L / 2 * C ^ 2) := by rw [← Finset.sum_mul, ha.sum_eq_one ht, one_mul]

private lemma norm_le_of_inner_gradient_stackedWeightedLoss_nonpos
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) {w : StackedVec N d}
    (hinner : ⟪gradient (stackedWeightedLoss ℓ a t) w, w⟫_ℝ ≤ 0) :
    ‖w‖ ≤ Real.sqrt N * (C * Real.sqrt (condNumber μ L)) := by
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hκ0 : 0 ≤ condNumber μ L := (condNumber_pos hℓ.mu_pos hℓ.mu_le_L).le
  have hrhs0 : 0 ≤ Real.sqrt N * (C * Real.sqrt (condNumber μ L)) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq hrhs0]
  refine Real.sqrt_le_sqrt ?_
  have hlo := stackedWeightedLoss_quad_lower hℓ ha ht w 0
  rw [zero_sub, inner_neg_right, norm_neg] at hlo
  have hsub : μ / 2 * ‖w‖ ^ 2 ≤ stackedWeightedLoss ℓ a t 0 - stackedWeightedLoss ℓ a t w := by
    linarith
  have hgap := stackedWeightedLoss_zero_sub_le hℓ hC ha ht w
  have hsq : ‖w‖ ^ 2 ≤ 2 / μ * ((N : ℝ) * (L / 2 * C ^ 2)) :=
    ((le_div_iff₀' (half_pos hℓ.mu_pos)).mpr (hsub.trans hgap)).trans_eq (by ring)
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hκ0, condNumber_def]
  have hμ : μ ≠ 0 := hℓ.mu_pos.ne'
  field_simp

/-- DGD fixed-point norm bound ($\mathbf{Z} = \mathbf{I}$):
$\|\widetilde{\bm{\mathsf{w}}}_t\| \le \sqrt{N} C \sqrt{\kappa}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_dgd_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M 1 hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M 1 ℓ a η t‖ ≤ Real.sqrt N * (C * Real.sqrt (condNumber μ L)) := by
  let wTilde := fixedPoint M 1 ℓ a η t
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  have hrel := fixedPoint_linear_relation hM hℓ ha hη ht
  rw [liftedMatrix_one, Matrix.toLpLin_one, LinearMap.id_apply] at hrel
  have hpsd : 0 ≤ ⟪(1 - liftedMatrix d M).toEuclideanLin wTilde, wTilde⟫_ℝ :=
    inner_toEuclideanLin_nonneg_of_posSemidef (posSemidef_one_sub_liftedMatrix d hM) wTilde
  have hsum : ⟪(1 - liftedMatrix d M).toEuclideanLin wTilde, wTilde⟫_ℝ +
      η * ⟪gradient (stackedWeightedLoss ℓ a t) wTilde, wTilde⟫_ℝ = 0 := by
    simpa [inner_add_left, inner_smul_left] using congr_arg (fun z ↦ ⟪z, wTilde⟫_ℝ) hrel
  have hinner : ⟪gradient (stackedWeightedLoss ℓ a t) wTilde, wTilde⟫_ℝ ≤ 0 := by
    nlinarith
  exact norm_le_of_inner_gradient_stackedWeightedLoss_nonpos hℓ hC ha ht hinner

/-- General contraction fixed-point norm bound:
$\|\widetilde{\bm{\mathsf{w}}}_t\| \le \sqrt{N} C \kappa$ for all $t \ge 1$. -/
theorem norm_fixedPoint_le_mul_condNumber [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ a η t‖ ≤ Real.sqrt N * (C * condNumber μ L) := by
  let wTilde := fixedPoint M Z ℓ a η t
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  have hfp : wTilde = updateOp M Z ℓ a η t wTilde := (fixedPoint_spec hM hℓ ha hη ht).symm
  have htri : ‖wTilde‖ ≤ (1 - η * μ) * ‖wTilde‖ + ‖updateOp M Z ℓ a η t 0‖ := by
    calc ‖wTilde‖ = ‖updateOp M Z ℓ a η t wTilde‖ := congr_arg norm hfp
      _ = ‖(updateOp M Z ℓ a η t wTilde - updateOp M Z ℓ a η t 0) + updateOp M Z ℓ a η t 0‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖updateOp M Z ℓ a η t wTilde - updateOp M Z ℓ a η t 0‖ + ‖updateOp M Z ℓ a η t 0‖ :=
          norm_add_le _ _
      _ ≤ (1 - η * μ) * ‖wTilde - 0‖ + ‖updateOp M Z ℓ a η t 0‖ :=
          add_le_add (norm_updateOp_sub_le hM hℓ ha hη ht wTilde 0) le_rfl
      _ = (1 - η * μ) * ‖wTilde‖ + ‖updateOp M Z ℓ a η t 0‖ := by rw [sub_zero]
  have hprod : (η * μ) * ‖wTilde‖ ≤ η * (Real.sqrt N * L * C) :=
    (by linarith : (η * μ) * ‖wTilde‖ ≤ ‖updateOp M Z ℓ a η t 0‖).trans
      (norm_updateOp_zero_le hM hℓ hC ha hη ht)
  have hdiv : ‖wTilde‖ ≤ η * (Real.sqrt N * L * C) / (η * μ) :=
    (le_div_iff₀' (eta_mul_mu_pos hℓ.mu_pos hη)).mpr hprod
  refine hdiv.trans_eq ?_
  rw [condNumber_def]
  have hη_ne : η ≠ 0 := hη_pos.ne'
  have hμ_ne : μ ≠ 0 := hℓ.mu_pos.ne'
  field_simp

/-- ATC diffusion fixed-point norm bound ($\mathbf{Z} = \mathbf{M}$):
$\|\widetilde{\bm{\mathsf{w}}}_t\| \le \sqrt{N} C \kappa$ for all $t \ge 1$. -/
theorem norm_fixedPoint_diffusion_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M M hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M M ℓ a η t‖ ≤ Real.sqrt N * (C * condNumber μ L) :=
  norm_fixedPoint_le_mul_condNumber hM hℓ hC ha hη ht

/-- Moore–Penrose nullspace projector annihilation identity
$(\mathbf{I} - \overline{\mathbf{M}} \overline{\mathbf{M}}^\dagger) \overline{\mathbf{M}} =
\mathbf{0}$. -/
theorem liftedMatrix_nullProj_mul_self (d : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    (1 - liftedMatrix d M * (liftedMatrix d M).pinv) * liftedMatrix d M = 0 := by
  rw [sub_mul, one_mul, Matrix.mul_pinv_mul_self, sub_self]

/-- The Moore–Penrose nullspace projector $\mathbf{I} - \overline{\mathbf{M}}
\overline{\mathbf{M}}^\dagger$ annihilates the ATC diffusion fixed point. -/
theorem liftedMatrix_nullProj_fixedPoint_diffusion [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M M hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    (1 - liftedMatrix d M * (liftedMatrix d M).pinv).toEuclideanLin (fixedPoint M M ℓ a η t) =
      0 := by
  let MBar := liftedMatrix d M
  let PNull := 1 - MBar * MBar.pinv
  have hPM : PNull * MBar = 0 := liftedMatrix_nullProj_mul_self d M
  have hP1M : PNull * (1 - MBar) = PNull := by rw [mul_sub, mul_one, hPM, sub_zero]
  have hrel := congr_arg PNull.toEuclideanLin (fixedPoint_linear_relation hM hℓ ha hη ht)
  rw [map_add, map_smul, map_zero, ← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply',
    hP1M, hPM, map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, smul_zero, add_zero] at hrel
  exact hrel

/-- Range membership of the ATC diffusion fixed point: there exists $\bm{\mathsf{y}}_t \in
\mathbb{R}^{Nd}$ such that $\overline{\mathbf{M}} \bm{\mathsf{y}}_t =
\widetilde{\bm{\mathsf{w}}}_t$. -/
theorem exists_toEuclideanLin_liftedMatrix_eq_fixedPoint_diffusion [NeZero N]
    (hM : IsMixingMatrix M) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M M hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ∃ y : StackedVec N d, (liftedMatrix d M).toEuclideanLin y = fixedPoint M M ℓ a η t := by
  refine ⟨(liftedMatrix d M).pinv.toEuclideanLin (fixedPoint M M ℓ a η t), ?_⟩
  have hnull := liftedMatrix_nullProj_fixedPoint_diffusion hM hℓ ha hη ht
  rw [toEuclideanLin_sub_apply', Matrix.toLpLin_one, LinearMap.id_apply,
    toEuclideanLin_mul_apply'] at hnull
  exact sub_eq_zero.mp hnull |>.symm

/-- For any positive semidefinite mixing matrix $\mathbf{M}$, $(\mathbf{I}_N - \mathbf{M})
\mathbf{M}$ is positive semidefinite. -/
theorem posSemidef_one_sub_mul_mixingMatrix [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (hPSD : M.PosSemidef) :
    ((1 - M) * M).PosSemidef := by
  have hSymm : ((1 - M) * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      hM.isSymm.eq, sub_mul, mul_sub, one_mul, mul_one]
  refine posSemidef_of_isSymm_and_inner_nonneg hSymm fun x ↦ ?_
  let hH := hM.isHermitian
  let c : Fin N → ℝ := fun i ↦ ⟪hH.eigenvectorBasis i, x⟫_ℝ
  have hx : ∑ i : Fin N, c i • hH.eigenvectorBasis i = x := hH.eigenvectorBasis.sum_repr' x
  have hMx_inner : ⟪M.toEuclideanLin x, x⟫_ℝ = ∑ i : Fin N, hH.eigenvalues i * c i ^ 2 := by
    rw [real_inner_comm]; conv_lhs => rw [← hx]
    exact (hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c).trans (by simp [Real.norm_eq_abs])
  have heig_vec : ∀ i : Fin N,
      M.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
    intro i; ext j
    simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j
  have hMx_norm_sq : ‖M.toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin N, (hH.eigenvalues i) ^ 2 * c i ^ 2 := by
    rw [← hH.eigenvectorBasis.repr.norm_map (M.toEuclideanLin x), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hri : (hH.eigenvectorBasis.repr (M.toEuclideanLin x)).ofLp i =
        hH.eigenvalues i * c i := by
      rw [OrthonormalBasis.repr_apply_apply, ← inner_toEuclideanLin_symm hM.isSymm, heig_vec i,
        real_inner_smul_left]
    rw [hri, Real.norm_eq_abs, sq_abs, mul_pow]
  have hlin : ((1 - M) * M).toEuclideanLin x =
      M.toEuclideanLin x - M.toEuclideanLin (M.toEuclideanLin x) := by
    rw [sub_mul, one_mul, toEuclideanLin_sub_apply', toEuclideanLin_mul_apply']
  have hM2_inner : ⟪M.toEuclideanLin (M.toEuclideanLin x), x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
    rw [inner_toEuclideanLin_symm hM.isSymm, real_inner_self_eq_norm_sq]
  rw [hlin, inner_sub_left, hMx_inner, hM2_inner, hMx_norm_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlo : 0 ≤ hH.eigenvalues i := hPSD.eigenvalues_nonneg i
  have hhi : hH.eigenvalues i ≤ 1 := hM.eigenvalue_le_one i
  have hfac : hH.eigenvalues i * c i ^ 2 - hH.eigenvalues i ^ 2 * c i ^ 2 =
      (1 - hH.eigenvalues i) * hH.eigenvalues i * c i ^ 2 := by ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hlo) (sq_nonneg _)

/-- For any positive semidefinite mixing matrix $\mathbf{M}$,
$(\mathbf{I}_{Nd} - \overline{\mathbf{M}}) \overline{\mathbf{M}}$ is positive semidefinite. -/
theorem posSemidef_one_sub_liftedMatrix_mul [NeZero N] (d : ℕ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (hPSD : M.PosSemidef) :
    ((1 - liftedMatrix d M) * liftedMatrix d M).PosSemidef := by
  have heq : (1 - liftedMatrix d M) * liftedMatrix d M = liftedMatrix d ((1 - M) * M) := by
    rw [← liftedMatrix_one N d, ← liftedMatrix_sub, ← liftedMatrix_mul]
  rw [heq]
  exact posSemidef_liftedMatrix d (posSemidef_one_sub_mul_mixingMatrix hM hPSD)

/-- Nonpositivity $\langle \nabla \overline{f}_t(\widetilde{\bm{\mathsf{w}}}_t),
\widetilde{\bm{\mathsf{w}}}_t \rangle \le 0$ at the ATC diffusion fixed point when
$\mathbf{M} \succeq 0$. -/
theorem inner_gradient_fixedPoint_diffusion_nonpos [NeZero N] (hM : IsMixingMatrix M)
    (hPSD : M.PosSemidef) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M M hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ⟪gradient (stackedWeightedLoss ℓ a t) (fixedPoint M M ℓ a η t),
      fixedPoint M M ℓ a η t⟫_ℝ ≤ 0 := by
  obtain ⟨y, hy⟩ := exists_toEuclideanLin_liftedMatrix_eq_fixedPoint_diffusion hM hℓ ha hη ht
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  have hrel := congr_arg (fun z ↦ ⟪z, y⟫_ℝ) (fixedPoint_linear_relation hM hℓ ha hη ht)
  rw [inner_add_left, real_inner_smul_left, inner_zero_left] at hrel
  have hsymm : ⟪(liftedMatrix d M).toEuclideanLin
      (gradient (stackedWeightedLoss ℓ a t) (fixedPoint M M ℓ a η t)), y⟫_ℝ =
      ⟪gradient (stackedWeightedLoss ℓ a t) (fixedPoint M M ℓ a η t),
        fixedPoint M M ℓ a η t⟫_ℝ := by
    rw [inner_toEuclideanLin_symm (isSymm_liftedMatrix d hM.isSymm), hy]
  have hquad : 0 ≤ ⟪(1 - liftedMatrix d M).toEuclideanLin (fixedPoint M M ℓ a η t), y⟫_ℝ := by
    rw [← hy, ← toEuclideanLin_mul_apply']
    exact inner_toEuclideanLin_nonneg_of_posSemidef
      (posSemidef_one_sub_liftedMatrix_mul d hM hPSD) y
  rw [hsymm] at hrel
  nlinarith

/-- Sharper ATC diffusion fixed-point norm bound when $\mathbf{M} \succeq 0$:
$\|\widetilde{\bm{\mathsf{w}}}_t\| \le \sqrt{N} C \sqrt{\kappa}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_diffusion_posSemidef_le [NeZero N] (hM : IsMixingMatrix M)
    (hPSD : M.PosSemidef) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M M hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M M ℓ a η t‖ ≤ Real.sqrt N * (C * Real.sqrt (condNumber μ L)) :=
  norm_le_of_inner_gradient_stackedWeightedLoss_nonpos hℓ hC ha ht
    (inner_gradient_fixedPoint_diffusion_nonpos hM hPSD hℓ ha hη ht)

/-- Unified fixed-point norm bound $\|\widetilde{\bm{\mathsf{w}}}_t\| \le \sqrt{N} C_Z$ covering
DGD, general ATC diffusion, and positive semidefinite ATC diffusion for all $t \ge 1$. -/
theorem norm_fixedPoint_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ a η t‖ ≤ Real.sqrt N * fixedPointBoundConst M Z C μ L := by
  rcases isContractiveStepsize_iff.mp hη with ⟨hη_pos, ⟨hZ, hle⟩ | ⟨hZ, hle⟩⟩
  · rw [hZ, fixedPointBoundConst_one]
    exact norm_fixedPoint_dgd_le hM hℓ hC ha
      (isContractiveStepsize_iff.mpr ⟨hη_pos, Or.inl ⟨rfl, hle⟩⟩) ht
  · rw [hZ]
    by_cases hPSD : M.PosSemidef
    · rw [fixedPointBoundConst_of_posSemidef M hPSD]
      exact norm_fixedPoint_diffusion_posSemidef_le hM hPSD hℓ hC ha
        (isContractiveStepsize_iff.mpr ⟨hη_pos, Or.inr ⟨rfl, hle⟩⟩) ht
    · have hne1 : M ≠ 1 := fun h1 ↦ hPSD (h1 ▸ Matrix.PosSemidef.one)
      rw [fixedPointBoundConst_of_not hne1 hPSD]
      exact norm_fixedPoint_diffusion_le hM hℓ hC ha
        (isContractiveStepsize_iff.mpr ⟨hη_pos, Or.inr ⟨rfl, hle⟩⟩) ht

/-! ### Trajectory ball invariance and intermediate FPTE ball bound -/

/-- Affine ball contraction bound for `macroUpdateOp`:
$\|\Phi_t(\bm{\mathsf{w}})\| \le \alpha \|\bm{\mathsf{w}}\| + (1 - \alpha) \sqrt{N} \kappa C$. -/
theorem norm_macroUpdateOp_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) (E : ℕ) (w : StackedVec N d) :
    ‖macroUpdateOp M Z ℓ a η E t w‖ ≤
      contractionFactor η μ E * ‖w‖ +
        (1 - contractionFactor η μ E) * (Real.sqrt N * condNumber μ L * C) := by
  let ρ := 1 - η * μ
  let R := Real.sqrt N * condNumber μ L * C
  have hρ0 : 0 ≤ ρ := one_sub_eta_mul_mu_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη
  have hstep : ∀ u : StackedVec N d, ‖updateOp M Z ℓ a η t u‖ ≤ ρ * ‖u‖ + (1 - ρ) * R := by
    intro u
    have h1 : (1 - ρ) * R = η * (Real.sqrt N * L * C) := by
      simp only [ρ, R, condNumber_def]
      have hμ : μ ≠ 0 := hℓ.mu_pos.ne'
      field_simp; ring
    calc ‖updateOp M Z ℓ a η t u‖
        = ‖(updateOp M Z ℓ a η t u - updateOp M Z ℓ a η t 0) + updateOp M Z ℓ a η t 0‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖updateOp M Z ℓ a η t u - updateOp M Z ℓ a η t 0‖ + ‖updateOp M Z ℓ a η t 0‖ :=
          norm_add_le _ _
      _ ≤ ρ * ‖u - 0‖ + η * (Real.sqrt N * L * C) :=
          add_le_add (norm_updateOp_sub_le hM hℓ ha hη ht u 0)
            (norm_updateOp_zero_le hM hℓ hC ha hη ht)
      _ = ρ * ‖u‖ + (1 - ρ) * R := by rw [sub_zero, h1]
  rw [macroUpdateOp_def, contractionFactor_def]
  induction E with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖updateOp M Z ℓ a η t ((updateOp M Z ℓ a η t)^[k] w)‖
        ≤ ρ * ‖(updateOp M Z ℓ a η t)^[k] w‖ + (1 - ρ) * R := hstep _
      _ ≤ ρ * (ρ ^ k * ‖w‖ + (1 - ρ ^ k) * R) + (1 - ρ) * R :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
      _ = ρ ^ (k + 1) * ‖w‖ + (1 - ρ ^ (k + 1)) * R := by rw [pow_succ']; ring

/-- Trajectory ball bound for `iterateSeq` across all outer steps $k \in \mathbb{N}$. -/
theorem norm_iterateSeq_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (E : ℕ) (w₀ : StackedVec N d) (k : ℕ) :
    ‖iterateSeq M Z ℓ a η E w₀ k‖ ≤
      (contractionFactor η μ E) ^ k * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
        Real.sqrt N * condNumber μ L * C := by
  let α := contractionFactor η μ E
  let R := Real.sqrt N * condNumber μ L * C
  have hα0 : 0 ≤ α := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  induction k with
  | zero =>
    have hfp1 : ‖fixedPoint M Z ℓ a η 1‖ ≤ R := by
      refine (norm_fixedPoint_le hM hℓ hC ha hη le_rfl).trans ?_
      calc Real.sqrt N * fixedPointBoundConst M Z C μ L
          ≤ Real.sqrt N * (C * condNumber μ L) :=
            mul_le_mul_of_nonneg_left
              (fixedPointBoundConst_le_mul_condNumber M Z
                (hasBoundedSampleMinimizers_iff.mp hC).1.le hℓ.mu_pos hℓ.mu_le_L)
              (Real.sqrt_nonneg N)
        _ = R := by simp [R]; ring
    calc ‖iterateSeq M Z ℓ a η E w₀ 0‖
        = ‖(w₀ - fixedPoint M Z ℓ a η 1) + fixedPoint M Z ℓ a η 1‖ := by
          rw [iterateSeq_zero, sub_add_cancel]
      _ ≤ ‖w₀ - fixedPoint M Z ℓ a η 1‖ + ‖fixedPoint M Z ℓ a η 1‖ := norm_add_le _ _
      _ ≤ α ^ 0 * ‖w₀ - fixedPoint M Z ℓ a η 1‖ + R := by
          rw [pow_zero, one_mul]; exact add_le_add le_rfl hfp1
  | succ k ih =>
    rw [iterateSeq_succ]
    calc ‖macroUpdateOp M Z ℓ a η E (k + 1) (iterateSeq M Z ℓ a η E w₀ k)‖
        ≤ α * ‖iterateSeq M Z ℓ a η E w₀ k‖ + (1 - α) * R :=
          norm_macroUpdateOp_le hM hℓ hC ha hη (Nat.le_add_left 1 k) E _
      _ ≤ α * (α ^ k * ‖w₀ - fixedPoint M Z ℓ a η 1‖ + R) + (1 - α) * R :=
          add_le_add (mul_le_mul_of_nonneg_left ih hα0) le_rfl
      _ = α ^ (k + 1) * ‖w₀ - fixedPoint M Z ℓ a η 1‖ + R := by rw [pow_succ']; ring

/-- Intermediate ball bound on `fixedPointTrackingError` for all $k \ge 1$:
$\mathrm{FPTE}(k) \le \alpha^k \|\bm{\mathsf{w}}_0 - \widetilde{\bm{\mathsf{w}}}_1\| +
G_Z / \mu$. -/
theorem fixedPointTrackingError_le_ball [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (E : ℕ) (w₀ : StackedVec N d) {k : ℕ} (hk : 1 ≤ k) :
    fixedPointTrackingError M Z ℓ a η E w₀ k ≤
      (contractionFactor η μ E) ^ k * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
        gradBoundConst M Z C μ L / μ := by
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hit := norm_iterateSeq_le hM hℓ hC ha hη E w₀ k
  have hfp : ‖fixedPoint M Z ℓ a η k‖ ≤ Real.sqrt N * condNumber μ L * C := by
    refine (norm_fixedPoint_le hM hℓ hC ha hη hk).trans ?_
    calc Real.sqrt N * fixedPointBoundConst M Z C μ L
        ≤ Real.sqrt N * (C * condNumber μ L) :=
          mul_le_mul_of_nonneg_left
            (fixedPointBoundConst_le_mul_condNumber M Z hC0 hℓ.mu_pos hℓ.mu_le_L)
            (Real.sqrt_nonneg N)
      _ = Real.sqrt N * condNumber μ L * C := by ring
  have h2R : 2 * (Real.sqrt N * condNumber μ L * C) ≤ gradBoundConst M Z C μ L / μ := by
    have hCZ : C ≤ fixedPointBoundConst M Z C μ L :=
      self_le_fixedPointBoundConst M Z hC0 hℓ.mu_pos hℓ.mu_le_L
    have hκ0 : 0 ≤ condNumber μ L := (condNumber_pos hℓ.mu_pos hℓ.mu_le_L).le
    calc 2 * (Real.sqrt N * condNumber μ L * C)
        = 2 * condNumber μ L * Real.sqrt N * C := by ring
      _ ≤ 2 * condNumber μ L * Real.sqrt N * fixedPointBoundConst M Z C μ L :=
          mul_le_mul_of_nonneg_left hCZ (by positivity)
      _ = gradBoundConst M Z C μ L / μ := by
          rw [gradBoundConst_def, condNumber_def]
          have hμ : μ ≠ 0 := hℓ.mu_pos.ne'
          field_simp
  rw [fixedPointTrackingError_apply]
  calc ‖iterateSeq M Z ℓ a η E w₀ k - fixedPoint M Z ℓ a η k‖
      ≤ ‖iterateSeq M Z ℓ a η E w₀ k‖ + ‖fixedPoint M Z ℓ a η k‖ := norm_sub_le _ _
    _ ≤ (contractionFactor η μ E) ^ k * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          2 * (Real.sqrt N * condNumber μ L * C) := by linarith
    _ ≤ (contractionFactor η μ E) ^ k * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          gradBoundConst M Z C μ L / μ := add_le_add le_rfl h2R

/-! ### Uniform gradient norm bounds at fixed points and consensus global minimizers -/

private lemma exists_stackedWeightedLoss_minimizer_bound (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ∃ mBar : StackedVec N d, gradient (stackedWeightedLoss ℓ a t) mBar = 0 ∧
      ‖mBar‖ ≤ Real.sqrt N * (C * Real.sqrt (condNumber μ L)) := by
  obtain ⟨mBar, hmBar_min, _⟩ := existsUnique_isMinOn_of_strongConvexOn hℓ.mu_pos
    (strongConvexOn_stackedWeightedLoss hℓ ha ht)
  have hmBar_grad : gradient (stackedWeightedLoss ℓ a t) mBar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn
      ((strongConvexOn_stackedWeightedLoss hℓ ha ht).convexOn
        (fun r ↦ mul_nonneg (div_nonneg hℓ.mu_pos.le zero_le_two) (sq_nonneg r)))
      (fun z ↦ (differentiable_stackedWeightedLoss hℓ a t z).hasGradientAt) mBar).mp hmBar_min
  have hinner : ⟪gradient (stackedWeightedLoss ℓ a t) mBar, mBar⟫_ℝ ≤ 0 := by
    rw [hmBar_grad, inner_zero_left]
  exact ⟨mBar, hmBar_grad,
    norm_le_of_inner_gradient_stackedWeightedLoss_nonpos hℓ hC ha ht hinner⟩

private lemma exists_stackedInstantLoss_minimizer_bound (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) {t : ℕ} (ht : 1 ≤ t) :
    ∃ mInst : StackedVec N d, gradient (stackedInstantLoss ℓ t) mInst = 0 ∧
      ‖mInst‖ ≤ Real.sqrt N * C := by
  obtain ⟨hC_pos, hMin⟩ := hasBoundedSampleMinimizers_iff.mp hC
  choose wStar hwStar_min hwStar_norm using fun n ↦ hMin n t ht
  let mInst : StackedVec N d := blockStack wStar
  have hgrad : gradient (stackedInstantLoss ℓ t) mInst = 0 := by
    rw [gradient_stackedInstantLoss hℓ ht mInst]
    have h0 : (fun n ↦ gradient (ℓ n t) (blockProj n mInst)) = 0 := by
      ext n j
      simp [mInst, gradient_eq_zero_of_isMinOn_local hℓ n ht (hwStar_min n)]
    rw [h0, blockStack_zero]
  have hnorm : ‖mInst‖ ≤ Real.sqrt N * C := by
    have hrhs0 : 0 ≤ Real.sqrt N * C := mul_nonneg (Real.sqrt_nonneg N) hC_pos.le
    rw [← Real.sqrt_sq (norm_nonneg mInst), ← Real.sqrt_sq hrhs0]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_blockStack_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ n : Fin N, ‖wStar n‖ ^ 2
        ≤ ∑ _n : Fin N, C ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hwStar_norm n) 2
      _ = (N : ℝ) * C ^ 2 := by simp
  exact ⟨mInst, hgrad, hnorm⟩

/-- Uniform gradient bound $\|\nabla \overline{f}_t(\widetilde{\bm{\mathsf{w}}}_i)\| \le G_Z$ for
all $i, t \ge 1$. -/
theorem norm_gradient_stackedWeightedLoss_fixedPoint_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {i t : ℕ} (hi : 1 ≤ i) (ht : 1 ≤ t) :
    ‖gradient (stackedWeightedLoss ℓ a t) (fixedPoint M Z ℓ a η i)‖ ≤
      gradBoundConst M Z C μ L := by
  obtain ⟨mBar, hmBar_grad, hmBar_norm⟩ := exists_stackedWeightedLoss_minimizer_bound hℓ hC ha ht
  have hL0 : 0 ≤ L := hℓ.mu_pos.le.trans hℓ.mu_le_L
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hmBar_CZ : ‖mBar‖ ≤ Real.sqrt N * fixedPointBoundConst M Z C μ L :=
    hmBar_norm.trans (mul_le_mul_of_nonneg_left
      (mul_sqrt_condNumber_le_fixedPointBoundConst M Z hC0 hℓ.mu_pos hℓ.mu_le_L)
      (Real.sqrt_nonneg N))
  have hfp_CZ := norm_fixedPoint_le hM hℓ hC ha hη hi
  calc ‖gradient (stackedWeightedLoss ℓ a t) (fixedPoint M Z ℓ a η i)‖
      = ‖gradient (stackedWeightedLoss ℓ a t) (fixedPoint M Z ℓ a η i) -
          gradient (stackedWeightedLoss ℓ a t) mBar‖ := by rw [hmBar_grad, sub_zero]
    _ ≤ L * ‖fixedPoint M Z ℓ a η i - mBar‖ :=
        lipschitz_gradient_stackedWeightedLoss hℓ ha ht _ mBar
    _ ≤ L * (‖fixedPoint M Z ℓ a η i‖ + ‖mBar‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL0
    _ ≤ L * (Real.sqrt N * fixedPointBoundConst M Z C μ L +
          Real.sqrt N * fixedPointBoundConst M Z C μ L) :=
        mul_le_mul_of_nonneg_left (add_le_add hfp_CZ hmBar_CZ) hL0
    _ = gradBoundConst M Z C μ L := by rw [gradBoundConst_def]; ring

/-- Uniform gradient bound $\|\nabla f_t(\widetilde{\bm{\mathsf{w}}}_i)\| \le G_Z$ for all
$i, t \ge 1$. -/
theorem norm_gradient_stackedInstantLoss_fixedPoint_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {i t : ℕ} (hi : 1 ≤ i) (ht : 1 ≤ t) :
    ‖gradient (stackedInstantLoss ℓ t) (fixedPoint M Z ℓ a η i)‖ ≤
      gradBoundConst M Z C μ L := by
  obtain ⟨mInst, hmInst_grad, hmInst_norm⟩ := exists_stackedInstantLoss_minimizer_bound hℓ hC ht
  have hL0 : 0 ≤ L := hℓ.mu_pos.le.trans hℓ.mu_le_L
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hmInst_CZ : ‖mInst‖ ≤ Real.sqrt N * fixedPointBoundConst M Z C μ L :=
    hmInst_norm.trans (mul_le_mul_of_nonneg_left
      (self_le_fixedPointBoundConst M Z hC0 hℓ.mu_pos hℓ.mu_le_L) (Real.sqrt_nonneg N))
  have hfp_CZ := norm_fixedPoint_le hM hℓ hC ha hη hi
  calc ‖gradient (stackedInstantLoss ℓ t) (fixedPoint M Z ℓ a η i)‖
      = ‖gradient (stackedInstantLoss ℓ t) (fixedPoint M Z ℓ a η i) -
          gradient (stackedInstantLoss ℓ t) mInst‖ := by rw [hmInst_grad, sub_zero]
    _ ≤ L * ‖fixedPoint M Z ℓ a η i - mInst‖ :=
        lipschitz_gradient_stackedInstantLoss hℓ ht _ mInst
    _ ≤ L * (‖fixedPoint M Z ℓ a η i‖ + ‖mInst‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL0
    _ ≤ L * (Real.sqrt N * fixedPointBoundConst M Z C μ L +
          Real.sqrt N * fixedPointBoundConst M Z C μ L) :=
        mul_le_mul_of_nonneg_left (add_le_add hfp_CZ hmInst_CZ) hL0
    _ = gradBoundConst M Z C μ L := by rw [gradBoundConst_def]; ring

/-- Uniform gradient bound $\|\nabla \overline{f}_t(\overline{\bm{\mathsf{w}}}_t^*)\| \le G_Z$ at
the consensus-stacked global minimizer for all $t \ge 1$. -/
theorem norm_gradient_stackedWeightedLoss_minimizer_le [NeZero N]
    (M Z : Matrix (Fin N) (Fin N) ℝ) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ ≤
      gradBoundConst M Z C μ L := by
  obtain ⟨mBar, hmBar_grad, hmBar_norm⟩ := exists_stackedWeightedLoss_minimizer_bound hℓ hC ha ht
  have hL0 : 0 ≤ L := hℓ.mu_pos.le.trans hℓ.mu_le_L
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hmBar_CZ : ‖mBar‖ ≤ Real.sqrt N * fixedPointBoundConst M Z C μ L :=
    hmBar_norm.trans (mul_le_mul_of_nonneg_left
      (mul_sqrt_condNumber_le_fixedPointBoundConst M Z hC0 hℓ.mu_pos hℓ.mu_le_L)
      (Real.sqrt_nonneg N))
  have hwStar_CZ := norm_stackedGlobalMinimizer_le_fixedPointBoundConst M Z hℓ hC ha ht
  calc ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖
      = ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t) -
          gradient (stackedWeightedLoss ℓ a t) mBar‖ := by rw [hmBar_grad, sub_zero]
    _ ≤ L * ‖stackedGlobalMinimizer ℓ a t - mBar‖ :=
        lipschitz_gradient_stackedWeightedLoss hℓ ha ht _ mBar
    _ ≤ L * (‖stackedGlobalMinimizer ℓ a t‖ + ‖mBar‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL0
    _ ≤ L * (Real.sqrt N * fixedPointBoundConst M Z C μ L +
          Real.sqrt N * fixedPointBoundConst M Z C μ L) :=
        mul_le_mul_of_nonneg_left (add_le_add hwStar_CZ hmBar_CZ) hL0
    _ = gradBoundConst M Z C μ L := by rw [gradBoundConst_def]; ring

/-- Bundled uniform gradient bounds for $\nabla \overline{f}_t(\widetilde{\bm{\mathsf{w}}}_i)$,
$\nabla f_t(\widetilde{\bm{\mathsf{w}}}_i)$, and
$\nabla \overline{f}_t(\overline{\bm{\mathsf{w}}}_t^*)$ across all $i, t \ge 1$. -/
theorem grad_bounds_compact [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {i t : ℕ} (hi : 1 ≤ i) (ht : 1 ≤ t) :
    ‖gradient (stackedWeightedLoss ℓ a t) (fixedPoint M Z ℓ a η i)‖ ≤
        gradBoundConst M Z C μ L ∧
      ‖gradient (stackedInstantLoss ℓ t) (fixedPoint M Z ℓ a η i)‖ ≤
        gradBoundConst M Z C μ L ∧
      ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ ≤
        gradBoundConst M Z C μ L :=
  ⟨norm_gradient_stackedWeightedLoss_fixedPoint_le hM hℓ hC ha hη hi ht,
    norm_gradient_stackedInstantLoss_fixedPoint_le hM hℓ hC ha hη hi ht,
    norm_gradient_stackedWeightedLoss_minimizer_le M Z hℓ hC ha ht⟩

end FixedPointBounds

end Papers.arxiv_2608_09565

end
