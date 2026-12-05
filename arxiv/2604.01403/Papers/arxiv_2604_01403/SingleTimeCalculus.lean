module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.Defs
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Segment Contraction, Diffusion Quadratic Bounds, and Global $C^1$ Extensions

This module develops the deterministic calculus and matrix-order lemmas underlying the path-length
integral and Itô-drift analysis in Section III of Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin
Chen, *Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

1. **Straight-segment contraction inequality (`contraction_segment_quadratic_bound`)**:
   integrating the time-varying contraction LMI `(∂f/∂x)ᵀ M_t + M_t (∂f/∂x) + dM_t/dt ≤ 2 c_t M_t`
   along the flat-metric geodesic segment `s ↦ x + s • (y - x)` (`s ∈ [0, 1]`) yields
   `⟪y - x, Mdot_t (y - x)⟫ + 2 ⟪y - x, M_t (f(t, y, u_t) - f(t, x, u_t))⟫`
   `≤ 2 c_t ⟪y - x, M_t (y - x)⟫`.
2. **Diffusion column-sum and sphere second-order bounds (`diffusion_column_inner_sq_le`,
   `diffusion_sphere_second_order_le`)**: converts `g_t(y) g_t(y)ᵀ ≤ σ² I` and `0 ≤ M_t ≤ m̄_t I`
   into directional and unit-sphere quadratic bounds with constant `σ̄_t² = m̄_t σ²`.
3. **Global $C^1$ tangent extensions (`clampToIcc`, `tangentExtendReal`,
   `tangentExtendRealDeriv`)**: extends trajectories, contraction metrics, and rates defined on
   `[0, T]` to globally $C^1$ / continuous functions on `ℝ` agreeing identically on `[0, T]`,
   shipping complete `_apply`/`_eq_self`/`_eq_of_gt` API lemmas so downstream proofs never unfold
   cross-file definitions.

## Main declarations

* `Papers.arxiv_2604_01403.contraction_segment_quadratic_bound`.
* `Papers.arxiv_2604_01403.diffusionCol`,
  `Papers.arxiv_2604_01403.diffusionCol_apply`,
  `Papers.arxiv_2604_01403.diffusion_column_inner_sq_le`,
  `Papers.arxiv_2604_01403.diffusion_sphere_second_order_le`.
* `Papers.arxiv_2604_01403.clampToIcc`, `Papers.arxiv_2604_01403.tangentExtendReal`,
  `Papers.arxiv_2604_01403.tangentExtendRealDeriv`,
  `Papers.arxiv_2604_01403.hasDerivAt_tangentExtendReal`,
  `Papers.arxiv_2604_01403.continuous_tangentExtendRealDeriv`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  `\label{eq: contracting M}`, `\label{eq: scaling}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_01403

/-! ### 1. Segment Contraction Inequality Along Flat-Metric Geodesics -/

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin w⟫_ℝ = v.ofLp ⬝ᵥ A *ᵥ w.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A v w

private lemma transpose_mul_inner_eq {n : ℕ} {M J : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (Jᵀ * M).toEuclideanLin z⟫_ℝ = ⟪z, (M * J).toEuclideanLin z⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.dotProduct_mulVec z.ofLp M (J *ᵥ z.ofLp),
    ← Matrix.mulVec_transpose, hM_symm.eq, dotProduct_comm]

private lemma contraction_lmi_pointwise_inner {n : ℕ} {c : ℝ}
    {M Mdot J : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hc : Jᵀ * M + M * J + Mdot ≤ (2 * c) • M)
    (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, Mdot.toEuclideanLin z⟫_ℝ + 2 * ⟪z, M.toEuclideanLin (J.toEuclideanLin z)⟫_ℝ ≤
      2 * c * ⟪z, M.toEuclideanLin z⟫_ℝ := by
  have hdiff : ((2 * c) • M - (Jᵀ * M + M * J + Mdot)).PosSemidef := Matrix.le_iff.mp hc
  have hnonneg : 0 ≤ z.ofLp ⬝ᵥ ((2 * c) • M - (Jᵀ * M + M * J + Mdot)) *ᵥ z.ofLp := by
    simpa only [star_trivial] using hdiff.dotProduct_mulVec_nonneg z.ofLp
  have hquad : z.ofLp ⬝ᵥ ((2 * c) • M - (Jᵀ * M + M * J + Mdot)) *ᵥ z.ofLp =
      2 * c * ⟪z, M.toEuclideanLin z⟫_ℝ -
        (⟪z, Mdot.toEuclideanLin z⟫_ℝ + 2 * ⟪z, M.toEuclideanLin (J.toEuclideanLin z)⟫_ℝ) := by
    have hMJ : ⟪z, (M * J).toEuclideanLin z⟫_ℝ = ⟪z, M.toEuclideanLin (J.toEuclideanLin z)⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        ← Matrix.mulVec_mulVec]
      rfl
    have hJM : ⟪z, (Jᵀ * M).toEuclideanLin z⟫_ℝ = ⟪z, M.toEuclideanLin (J.toEuclideanLin z)⟫_ℝ := by
      rw [transpose_mul_inner_eq hM.isHermitian.isSymm z, hMJ]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      ← inner_toEuclideanLin_eq_dotProduct, ← inner_toEuclideanLin_eq_dotProduct,
      ← inner_toEuclideanLin_eq_dotProduct, ← inner_toEuclideanLin_eq_dotProduct, hJM, hMJ]
    ring
  linarith

/-- Integrating the differential contraction LMI along the straight line `s ↦ x + s • (y - x)`
(`s ∈ [0, 1]`) gives `⟪y - x, Mdot_t (y - x)⟫ + 2 ⟪y - x, M_t (f(t, y, u_t) - f(t, x, u_t))⟫`
`≤ 2 c_t ⟪y - x, M_t (y - x)⟫`. -/
theorem contraction_segment_quadratic_bound {n p m : ℕ} {sde : ControlledItoSDE n p m}
    {T : ℝ≥0} {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪y - x, (Mdot t).toEuclideanLin (y - x)⟫_ℝ +
        2 * ⟪y - x, (M t).toEuclideanLin (sde.f t y (sde.u t) - sde.f t x (sde.u t))⟫_ℝ ≤
      2 * c t * ⟪y - x, (M t).toEuclideanLin (y - x)⟫_ℝ := by
  let z : EuclideanSpace ℝ (Fin n) := y - x
  let seg : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • z
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ sde.f t (seg s) (sde.u t)
  let φ' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (Jf t (seg s) (sde.u t)).toEuclideanLin z
  have hseg_deriv (s : ℝ) : HasDerivAt seg z s := by
    have hsmul : HasDerivAt (fun r : ℝ ↦ r • z) ((1 : ℝ) • z) s :=
      (hasDerivAt_id s).smul_const z
    simpa [seg] using hsmul.const_add x
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s :=
    (hcon.drift_hasFDerivAt t ht (seg s)).comp_hasDerivAt s (hseg_deriv s)
  have hφ'_cont : Continuous φ' := by
    have hseg_cont : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
    have hJ_cont : Continuous (fun s : ℝ ↦ Jf t (seg s) (sde.u t)) :=
      hcon.jacobian_cont.comp_continuous (continuous_const.prodMk hseg_cont)
        fun s ↦ ⟨ht, trivial⟩
    let evalZ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun A ↦ A.toEuclideanLin z
        map_add' := fun A B ↦ by simp [map_add]
        map_smul' := fun r A ↦ by simp [map_smul] }
    exact (LinearMap.continuous_of_finiteDimensional evalZ).comp hJ_cont
  have hftc : ∫ s in (0 : ℝ)..1, φ' s = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
      (hφ'_cont.intervalIntegrable 0 1)
  have hφ1 : φ 1 = sde.f t y (sde.u t) := by simp [φ, seg, z]
  have hφ0 : φ 0 = sde.f t x (sde.u t) := by simp [φ, seg]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ z).comp (M t).toEuclideanLin.toContinuousLinearMap
  have hint_comm : L (∫ s in (0 : ℝ)..1, φ' s) = ∫ s in (0 : ℝ)..1, L (φ' s) :=
    (L.intervalIntegral_comp_comm (hφ'_cont.intervalIntegrable 0 1)).symm
  have hL_apply (w : EuclideanSpace ℝ (Fin n)) : L w = ⟪z, (M t).toEuclideanLin w⟫_ℝ := rfl
  have hL_int : IntervalIntegrable (fun s : ℝ ↦ 2 * L (φ' s)) volume 0 1 :=
    ((L.continuous.comp hφ'_cont).intervalIntegrable 0 1).const_mul 2
  have hpt (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) :
      ⟪z, (Mdot t).toEuclideanLin z⟫_ℝ + 2 * L (φ' s) ≤
        2 * c t * ⟪z, (M t).toEuclideanLin z⟫_ℝ := by
    rw [hL_apply]
    exact contraction_lmi_pointwise_inner (hcon.metric_posDef t ht)
      (hcon.contraction_lmi t ht (seg s)) z
  have hint_le :
      ∫ s in (0 : ℝ)..1, (⟪z, (Mdot t).toEuclideanLin z⟫_ℝ + 2 * L (φ' s)) ≤
        ∫ _ in (0 : ℝ)..1, (2 * c t * ⟪z, (M t).toEuclideanLin z⟫_ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const.add hL_int) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const hL_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero, one_mul, one_mul,
    ← hint_comm, hftc, hφ1, hφ0, hL_apply] at hint_le
  exact hint_le

/-! ### 2. Diffusion Quadratic Bounds -/

/-- Column vector `j` of diffusion matrix `sde.g t y` in `EuclideanSpace ℝ (Fin n)`. -/
def diffusionCol {n p m : ℕ} (sde : ControlledItoSDE n p m) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ sde.g t y i j

/-- Definitional unfolding of `diffusionCol`. -/
lemma diffusionCol_def {n p m : ℕ} (sde : ControlledItoSDE n p m) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    diffusionCol sde t y j = WithLp.toLp 2 fun i : Fin n ↦ sde.g t y i j := by
  rfl

/-- Coordinate evaluation of `diffusionCol`. -/
@[simp, grind =]
lemma diffusionCol_apply {n p m : ℕ} (sde : ControlledItoSDE n p m) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    diffusionCol sde t y j i = sde.g t y i j := by
  rfl

/-- Under `HasUniformDiffusionBound sde T σ`, for every `t ∈ [0, T]` and `w`,
`∑ j : Fin m, ⟪w, diffusionCol sde t y j⟫_ℝ ^ 2 ≤ σ ^ 2 * ‖w‖ ^ 2`. -/
theorem diffusion_column_inner_sq_le {n p m : ℕ} {sde : ControlledItoSDE n p m}
    {T : ℝ≥0} {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) (y w : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin m, ⟪w, diffusionCol sde t y j⟫_ℝ ^ 2 ≤ σ ^ 2 * ‖w‖ ^ 2 := by
  let G := sde.g t y
  have hdiff : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - G * Gᵀ).PosSemidef :=
    Matrix.le_iff.mp (hg.diffusion_le t ht y)
  have hnn : 0 ≤ w.ofLp ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - G * Gᵀ) *ᵥ w.ofLp := by
    simpa only [star_trivial] using hdiff.dotProduct_mulVec_nonneg w.ofLp
  have hquad : w.ofLp ⬝ᵥ (G * Gᵀ) *ᵥ w.ofLp = ∑ j : Fin m, ⟪w, diffusionCol sde t y j⟫_ℝ ^ 2 := by
    have h1 : w.ofLp ⬝ᵥ (G * Gᵀ) *ᵥ w.ofLp =
        ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n,
          w.ofLp i * (sde.g t y i j * sde.g t y k j * w.ofLp k) := by
      have h1a : w.ofLp ⬝ᵥ (G * Gᵀ) *ᵥ w.ofLp =
          ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m,
            w.ofLp i * (sde.g t y i j * sde.g t y k j * w.ofLp k) := by
        simp only [G, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [h1a]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have h2 : ∑ j : Fin m, ⟪w, diffusionCol sde t y j⟫_ℝ ^ 2 =
        ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin n,
          w.ofLp i * (sde.g t y i j * sde.g t y k j * w.ofLp k) := by
      simp only [diffusionCol, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, sq]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, Finset.sum_comm]
  have hid : w.ofLp ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w.ofLp = σ ^ 2 * ‖w‖ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.sub_mulVec, dotProduct_sub, hid, hquad] at hnn
  linarith

/-- Directional unit-sphere second-order bound: for any unit vector `ℓ` (`‖ℓ‖ = 1`) and positive
semidefinite `M_t`,
`∑ j : Fin m, ⟪ℓ, (CFC.sqrt (M t)).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ ^ 2`
`≤ effectiveDiffusionBound M σ t ^ 2`. -/
theorem diffusion_sphere_second_order_le {n p m : ℕ} {sde : ControlledItoSDE n p m}
    {T : ℝ≥0} {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ))
    (hM : (M t).PosSemidef) (y : EuclideanSpace ℝ (Fin n))
    (l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ j : Fin m,
        ⟪(l : EuclideanSpace ℝ (Fin n)),
          (CFC.sqrt (M t)).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ ^ 2 ≤
      effectiveDiffusionBound M σ t ^ 2 := by
  let w : EuclideanSpace ℝ (Fin n) :=
    (CFC.sqrt (M t)).toEuclideanLin (l : EuclideanSpace ℝ (Fin n))
  have hadj (j : Fin m) :
      ⟪(l : EuclideanSpace ℝ (Fin n)),
        (CFC.sqrt (M t)).toEuclideanLin (diffusionCol sde t y j)⟫_ℝ =
      ⟪w, diffusionCol sde t y j⟫_ℝ := by
    have hherm : (CFC.sqrt (M t)).IsHermitian := by
      simpa using (CFC.sqrt_nonneg (M t)).isHermitian
    have hsymm : (CFC.sqrt (M t)).IsSymm := Matrix.isHermitian_iff_isSymm.mp hherm
    dsimp only [w]
    rw [real_inner_comm (diffusionCol sde t y j)
        ((CFC.sqrt (M t)).toEuclideanLin (l : EuclideanSpace ℝ (Fin n))),
      inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  simp_rw [hadj]
  have hcol := diffusion_column_inner_sq_le hg ht y w
  have hw_norm : ‖w‖ ^ 2 ≤ (M t).lambdaMax := by
    have h1 := hM.sq_weightedNorm_le_lambdaMax_mul_sq (l : EuclideanSpace ℝ (Fin n))
    rw [hM.weightedNorm_eq_norm_sqrt, mem_sphere_zero_iff_norm.mp l.2, one_pow, mul_one] at h1
    exact h1
  calc ∑ j : Fin m, ⟪w, diffusionCol sde t y j⟫_ℝ ^ 2
      ≤ σ ^ 2 * ‖w‖ ^ 2 := hcol
    _ ≤ σ ^ 2 * (M t).lambdaMax := mul_le_mul_of_nonneg_left hw_norm (sq_nonneg σ)
    _ = effectiveDiffusionBound M σ t ^ 2 := by
        rw [effectiveDiffusionBound_def, mul_pow, Real.sq_sqrt hM.lambdaMax_nonneg]
        ring

/-! ### 3. Global $C^1$ Tangent Extensions from `[0, T]` to `ℝ` -/

/-- Clamping `t : ℝ` to the closed interval `[0, T]`. -/
def clampToIcc (T : ℝ) (t : ℝ) : ℝ := max 0 (min t T)

/-- Definitional unfolding of `clampToIcc`. -/
lemma clampToIcc_def (T t : ℝ) : clampToIcc T t = max 0 (min t T) := by
  rfl

/-- `clampToIcc T` is continuous on `ℝ`. -/
lemma continuous_clampToIcc (T : ℝ) : Continuous (clampToIcc T) := by
  exact continuous_const.max (continuous_id.min continuous_const)

/-- For `0 ≤ T`, `clampToIcc T t ∈ Set.Icc 0 T` for every `t : ℝ`. -/
lemma clampToIcc_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampToIcc T t ∈ Set.Icc 0 T := by
  exact ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩

/-- On `[0, T]`, `clampToIcc T t = t`. -/
lemma clampToIcc_eq_self {T t : ℝ} (ht : t ∈ Set.Icc 0 T) : clampToIcc T t = t := by
  simp [clampToIcc, min_eq_left ht.2, max_eq_right ht.1]

/-- Global `C^1` tangent extrapolation of a real-valued function `f` on `[0, T]`. -/
def tangentExtendReal (f f' : ℝ → ℝ) (T t : ℝ) : ℝ :=
  if t < 0 then f 0 + t * f' 0
  else if T < t then f T + (t - T) * f' T
  else f t

/-- Definitional unfolding of `tangentExtendReal`. -/
lemma tangentExtendReal_def (f f' : ℝ → ℝ) (T t : ℝ) :
    tangentExtendReal f f' T t =
      if t < 0 then f 0 + t * f' 0
      else if T < t then f T + (t - T) * f' T
      else f t := by
  rfl

/-- Derivative of `tangentExtendReal f f' T`. -/
def tangentExtendRealDeriv (f' : ℝ → ℝ) (T t : ℝ) : ℝ :=
  if t < 0 then f' 0
  else if T < t then f' T
  else f' t

/-- Definitional unfolding of `tangentExtendRealDeriv`. -/
lemma tangentExtendRealDeriv_def (f' : ℝ → ℝ) (T t : ℝ) :
    tangentExtendRealDeriv f' T t =
      if t < 0 then f' 0
      else if T < t then f' T
      else f' t := by
  rfl

/-- On `[0, T]`, `tangentExtendReal f f' T t = f t`. -/
lemma tangentExtendReal_eq_self (f f' : ℝ → ℝ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    tangentExtendReal f f' T t = f t := by
  rw [tangentExtendReal, ite_eq_right (not_lt.mpr ht.1), ite_eq_right (not_lt.mpr ht.2)]

/-- For `0 ≤ T < t`, `tangentExtendReal f f' T t = f T + (t - T) * f' T`. -/
lemma tangentExtendReal_eq_of_gt (f f' : ℝ → ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : T < t) :
    tangentExtendReal f f' T t = f T + (t - T) * f' T := by
  rw [tangentExtendReal, ite_eq_right (not_lt.mpr (hT.trans ht.le)), ite_eq_left ht]

/-- On `[0, T]`, `tangentExtendRealDeriv f' T t = f' t`. -/
lemma tangentExtendRealDeriv_eq_self (f' : ℝ → ℝ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    tangentExtendRealDeriv f' T t = f' t := by
  rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr ht.1), ite_eq_right (not_lt.mpr ht.2)]

/-- For `0 ≤ T < t`, `tangentExtendRealDeriv f' T t = f' T`. -/
lemma tangentExtendRealDeriv_eq_of_gt (f' : ℝ → ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : T < t) :
    tangentExtendRealDeriv f' T t = f' T := by
  rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr (hT.trans ht.le)), ite_eq_left ht]

/-- Global differentiability of `tangentExtendReal f f' T` when `0 ≤ T` and `f` has derivative `f'`
on `[0, T]`. -/
theorem hasDerivAt_tangentExtendReal {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (tangentExtendReal f f' T) (tangentExtendRealDeriv f' T t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : tangentExtendReal f f' T =ᶠ[nhds t] fun s ↦ f 0 + s * f' 0 := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      rw [tangentExtendReal, ite_eq_left (mem_Iio.mp hs)]
    have hd : HasDerivAt (fun s : ℝ ↦ f 0 + s * f' 0) (f' 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (f' 0)).const_add (f 0)
    rw [tangentExtendRealDeriv, ite_eq_left ht0]
    exact hd.congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (tangentExtendReal f f' T) (f' 0) (Set.Iic 0) 0 := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ f 0 + s * f' 0) (f' 0) (Set.Iic 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (f' 0)).const_add (f 0)).hasDerivWithinAt
      refine h1.congr (fun s hs ↦ ?_) (by
        rw [tangentExtendReal, ite_eq_right (lt_irrefl 0), ite_eq_right (not_lt.mpr hT),
          zero_mul, add_zero])
      rcases (mem_Iic.mp hs).eq_or_lt with rfl | hs0
      · rw [tangentExtendReal, ite_eq_right (lt_irrefl 0), ite_eq_right (not_lt.mpr hT),
          zero_mul, add_zero]
      · rw [tangentExtendReal, ite_eq_left hs0]
    have hright : HasDerivWithinAt (tangentExtendReal f f' T) (f' 0) (Set.Ici 0) 0 := by
      have h1 := (hf 0 ⟨le_rfl, hT⟩).hasDerivWithinAt (s := Set.Ici 0)
      rcases hT.eq_or_lt with hT0 | hTpos
      · have hev : tangentExtendReal f f' T =ᶠ[nhdsWithin 0 (Set.Ici 0)]
            fun s ↦ f 0 + s * f' 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : 0 ≤ s := mem_Ici.mp hs
          rcases hs0.eq_or_lt with rfl | hspos
          · rw [tangentExtendReal, ite_eq_right (lt_irrefl 0), ite_eq_right (not_lt.mpr hT),
              zero_mul, add_zero]
          · have hTs : T < s := by linarith
            rw [tangentExtendReal, ite_eq_right (not_lt.mpr hs0), ite_eq_left hTs, ← hT0, sub_zero]
        have hd : HasDerivWithinAt (fun s : ℝ ↦ f 0 + s * f' 0) (f' 0) (Set.Ici 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (f' 0)).const_add (f 0)).hasDerivWithinAt
        exact hd.congr_of_eventuallyEq hev (by
          rw [tangentExtendReal, ite_eq_right (lt_irrefl 0), ite_eq_right (not_lt.mpr hT),
            zero_mul, add_zero])
      · have hev : tangentExtendReal f f' T =ᶠ[nhdsWithin 0 (Set.Ici 0)] f := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hTpos), self_mem_nhdsWithin] with
            s hsT hs0
          exact tangentExtendReal_eq_self f f' ⟨mem_Ici.mp hs0, (mem_Iio.mp hsT).le⟩
        exact h1.congr_of_eventuallyEq hev (tangentExtendReal_eq_self f f' ⟨le_rfl, hTpos.le⟩)
    rw [tangentExtendRealDeriv, ite_eq_right (lt_irrefl 0), ite_eq_right (not_lt.mpr hT)]
    exact (hleft.union hright).hasDerivAt (by simp)
  · rcases lt_trichotomy t T with htT | htT | htT
    · have hev : tangentExtendReal f f' T =ᶠ[nhds t] f := by
        filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
        exact tangentExtendReal_eq_self f f' ⟨(mem_Ioo.mp hs).1.le, (mem_Ioo.mp hs).2.le⟩
      rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr ht0.le),
        ite_eq_right (not_lt.mpr htT.le)]
      exact (hf t ⟨ht0.le, htT.le⟩).congr_of_eventuallyEq hev
    · subst htT
      have hleft : HasDerivWithinAt (tangentExtendReal f f' t) (f' t) (Set.Iic t) t := by
        have h1 := (hf t ⟨hT, le_rfl⟩).hasDerivWithinAt (s := Set.Iic t)
        have hev : tangentExtendReal f f' t =ᶠ[nhdsWithin t (Set.Iic t)] f := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht0), self_mem_nhdsWithin] with s hs0 hst
          exact tangentExtendReal_eq_self f f' ⟨(mem_Ioi.mp hs0).le, mem_Iic.mp hst⟩
        exact h1.congr_of_eventuallyEq hev (tangentExtendReal_eq_self f f' ⟨hT, le_rfl⟩)
      have hright : HasDerivWithinAt (tangentExtendReal f f' t) (f' t) (Set.Ici t) t := by
        have h1 : HasDerivWithinAt (fun s : ℝ ↦ f t + (s - t) * f' t) (f' t) (Set.Ici t) t := by
          simpa using
            ((((hasDerivAt_id t).sub_const t).mul_const (f' t)).const_add (f t)).hasDerivWithinAt
        refine h1.congr (fun s hs ↦ ?_) (by
          rw [tangentExtendReal, ite_eq_right (not_lt.mpr hT), ite_eq_right (lt_irrefl t),
            sub_self, zero_mul, add_zero])
        rcases (mem_Ici.mp hs).eq_or_lt with rfl | hst
        · rw [tangentExtendReal, ite_eq_right (not_lt.mpr hT), ite_eq_right (lt_irrefl t),
            sub_self, zero_mul, add_zero]
        · have hs0 : ¬ s < 0 := not_lt.mpr (hT.trans hst.le)
          rw [tangentExtendReal, ite_eq_right hs0, ite_eq_left hst]
      rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr hT), ite_eq_right (lt_irrefl t)]
      exact (hleft.union hright).hasDerivAt (by simp)
    · have hev : tangentExtendReal f f' T =ᶠ[nhds t] fun s ↦ f T + (s - T) * f' T := by
        filter_upwards [Ioi_mem_nhds htT] with s hs
        have hsT : T < s := mem_Ioi.mp hs
        have hs0 : ¬ s < 0 := not_lt.mpr (hT.trans hsT.le)
        rw [tangentExtendReal, ite_eq_right hs0, ite_eq_left hsT]
      have hd : HasDerivAt (fun s : ℝ ↦ f T + (s - T) * f' T) (f' T) t := by
        simpa using (((hasDerivAt_id t).sub_const T).mul_const (f' T)).const_add (f T)
      have ht0' : ¬ t < 0 := not_lt.mpr (hT.trans htT.le)
      rw [tangentExtendRealDeriv, ite_eq_right ht0', ite_eq_left htT]
      exact hd.congr_of_eventuallyEq hev

/-- Continuity of `tangentExtendRealDeriv f' T` on `ℝ` when `0 ≤ T` and
`ContinuousOn f' (Set.Icc 0 T)`. -/
theorem continuous_tangentExtendRealDeriv {f' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf' : ContinuousOn f' (Set.Icc 0 T)) :
    Continuous (tangentExtendRealDeriv f' T) := by
  have heq : tangentExtendRealDeriv f' T = fun t ↦ f' (clampToIcc T t) := by
    ext t
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · rw [tangentExtendRealDeriv, ite_eq_left ht0, clampToIcc, min_eq_left (ht0.le.trans hT),
        max_eq_left ht0.le]
    · rw [tangentExtendRealDeriv, ite_eq_right (lt_irrefl 0), ite_eq_right (not_lt.mpr hT),
        clampToIcc, min_eq_left hT, max_self]
    · rcases lt_trichotomy t T with htT | rfl | htT
      · rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr ht0.le),
          ite_eq_right (not_lt.mpr htT.le), clampToIcc, min_eq_left htT.le, max_eq_right ht0.le]
      · rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr hT), ite_eq_right (lt_irrefl t),
          clampToIcc, min_self, max_eq_right hT]
      · rw [tangentExtendRealDeriv, ite_eq_right (not_lt.mpr ht0.le), ite_eq_left htT,
          clampToIcc, min_eq_right htT.le, max_eq_right hT]
  rw [heq]
  exact hf'.comp_continuous (continuous_clampToIcc T) (clampToIcc_mem_Icc hT)

end Papers.arxiv_2604_01403
