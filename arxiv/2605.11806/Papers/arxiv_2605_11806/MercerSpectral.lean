module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_11806.OperatorJensen
public import Papers.arxiv_2605_11806.RandomDesignSpectral

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mercer Eigendecomposition and Random-Design Effective Dimension (`arXiv:2605.11806`)

Formalizes Assumptions 2 and 3 (`ass_bd_K`, `ass_mercer`), the Mercer trace bound
`∑' j, μ j ≤ 𝔼[K(X, X)]`, construction of the RKHS Mercer orthonormal basis diagonalizing the
population covariance operator `RKHS.covOp`, unbiasedness `𝔼[whT_K] = T_K`, and the random-design
expected effective-dimension trace bounds (`app_proof_thm_random`, `app_pf_thm_random_ridge`) of
Bing and Wang (`arXiv:2605.11806`, Section 3.2 and Appendices A.3, C.3).
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS ContinuousLinearMap InnerProductSpace Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder Topology

section MercerDecomposition

/-- Mercer continuity and eigendecomposition assumptions (Assumptions 2 and 3, `ass_bd_K` and
`ass_mercer`, together with `μ 0 > 0` and diagonal integrability) for a real scalar RKHS `H` on
`𝒳 ⊆ ℝ^d` with respect to probability measure `ρ`. -/
structure HasMercerDecomposition {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] (ρ : Measure ↥𝒳) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] where
  continuous_kernel : Continuous (fun p : ↥𝒳 × ↥𝒳 ↦ RKHS.kernel H p.1 p.2 1)
  integrable_diag : Integrable (fun x : ↥𝒳 ↦ RKHS.kernel H x x 1) ρ
  /-- Non-increasing Mercer eigenvalues $\mu_1 \ge \mu_2 \ge \cdots \ge 0$ (`ass_mercer`). -/
  μ : ℕ → ℝ
  mu_nonneg : ∀ j, 0 ≤ μ j
  mu_antitone : Antitone μ
  mu_zero_pos : 0 < μ 0
  /-- $L^2(\rho)$-orthonormal Mercer eigenfunctions $\{\phi_j\}_{j \ge 1}$ (`ass_mercer`). -/
  φ : ℕ → ↥𝒳 → ℝ
  phi_measurable : ∀ j, Measurable (φ j)
  phi_memLp : ∀ j, MemLp (φ j) 2 ρ
  phi_orthonormal : Orthonormal ℝ (fun j ↦ (phi_memLp j).toLp (φ j))
  phi_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range fun j ↦ (phi_memLp j).toLp (φ j)))ᗮ = ⊥
  hasSum_kernel :
    ∀ x y : ↥𝒳, HasSum (fun j : ℕ ↦ μ j * φ j x * φ j y) (RKHS.kernel H x y 1)

namespace HasMercerDecomposition

variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
  {ρ : Measure ↥𝒳} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]

omit [MeasurableSpace ↥𝒳] in
theorem diag_nonneg (x : ↥𝒳) : 0 ≤ RKHS.kernel H x x 1 :=
  (isScalarIdKernel_self H).diag_nonneg x

theorem continuous_kernelCLM (M : HasMercerDecomposition ρ H) :
    Continuous (fun p : ↥𝒳 × ↥𝒳 ↦ RKHS.kernel H p.1 p.2) := by
  have heq : (fun p : ↥𝒳 × ↥𝒳 ↦ RKHS.kernel H p.1 p.2) =
      fun p ↦ RKHS.kernel H p.1 p.2 1 • ContinuousLinearMap.id ℝ ℝ := by
    ext p
    simp only [smul_apply, id_apply, smul_eq_mul, mul_one]
  rw [heq]
  exact M.continuous_kernel.smul continuous_const

theorem continuous_kerFun (M : HasMercerDecomposition ρ H) : Continuous (RKHS.kerFun H) :=
  (RKHS.continuous_kernel_iff_continuous_kerFun H).mp M.continuous_kernelCLM

theorem continuous_eval (M : HasMercerDecomposition ρ H) : Continuous (RKHS.eval H) :=
  (RKHS.continuous_kernel_iff_continuous_eval H).mp M.continuous_kernelCLM

theorem continuous_kerOp (M : HasMercerDecomposition ρ H) :
    Continuous (fun x : ↥𝒳 ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) :=
  M.continuous_kerFun.clm_comp M.continuous_eval

omit [MeasurableSpace ↥𝒳] in
theorem norm_kerOp_eq (x : ↥𝒳) :
    ‖(RKHS.kerFun H x).comp (RKHS.eval H x)‖ = RKHS.kernel H x x 1 := by
  have h1 : ‖(RKHS.kerFun H x).comp (RKHS.eval H x)‖ = ‖RKHS.eval H x‖ ^ 2 := by
    rw [RKHS.kerFun_eq_adjoint_eval, ContinuousLinearMap.norm_adjoint_comp_self, sq]
  have h2 : ‖RKHS.eval H x‖ = ‖RKHS.kerFun H x‖ := by
    rw [RKHS.kerFun_eq_adjoint_eval, LinearIsometryEquiv.norm_map]
  have h3 : ‖RKHS.kerFun H x‖ ^ 2 = ‖RKHS.kernel H x x‖ :=
    (RKHS.norm_kernel_eq_norm_kerFun_sq H x).symm
  have h4 : ‖RKHS.kernel H x x‖ = RKHS.kernel H x x 1 := by
    have heq : RKHS.kernel H x x = RKHS.kernel H x x 1 • ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hsm := (RKHS.kernel H x x).map_smul v 1
      simp only [smul_eq_mul, mul_one] at hsm
      simp only [hsm, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
    conv_lhs => rw [heq]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (diag_nonneg x)]
  rw [h1, h2, h3, h4]

theorem integrable_kerOp [BorelSpace ↥𝒳] (M : HasMercerDecomposition ρ H) :
    Integrable (fun x : ↥𝒳 ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) ρ := by
  refine Integrable.mono' M.integrable_diag M.continuous_kerOp.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_kerOp_eq]

theorem integrable_phi_mul_phi (M : HasMercerDecomposition ρ H) (j k : ℕ) :
    Integrable (fun x : ↥𝒳 ↦ M.φ j x * M.φ k x) ρ :=
  (M.phi_memLp j).integrable_mul (M.phi_memLp k)

theorem integral_phi_mul_phi (M : HasMercerDecomposition ρ H) (j k : ℕ) :
    ∫ x : ↥𝒳, M.φ j x * M.φ k x ∂ρ = if j = k then 1 else 0 := by
  have horth : ⟪(M.phi_memLp j).toLp (M.φ j), (M.phi_memLp k).toLp (M.φ k)⟫_ℝ =
      if j = k then 1 else 0 := (orthonormal_iff_ite.mp M.phi_orthonormal) j k
  rw [L2.inner_def] at horth
  have hae : (fun x : ↥𝒳 ↦ ⟪(M.phi_memLp j).toLp (M.φ j) x,
        (M.phi_memLp k).toLp (M.φ k) x⟫_ℝ) =ᵐ[ρ]
      fun x : ↥𝒳 ↦ M.φ j x * M.φ k x := by
    filter_upwards [(M.phi_memLp j).coeFn_toLp, (M.phi_memLp k).coeFn_toLp] with x hj hk
    rw [hj, hk, RCLike.inner_apply, conj_trivial, mul_comm]
  rwa [integral_congr_ae hae] at horth

theorem partial_kernel_diag_le (M : HasMercerDecomposition ρ H) (x : ↥𝒳) (N : ℕ) :
    ∑ j ∈ Finset.range N, M.μ j * M.φ j x ^ 2 ≤ RKHS.kernel H x x 1 := by
  have hterm : ∀ j : ℕ, M.μ j * M.φ j x ^ 2 = M.μ j * M.φ j x * M.φ j x := fun j ↦ by ring
  simp_rw [hterm]
  exact sum_le_hasSum (Finset.range N) (fun j _ ↦ by
    rw [← hterm j]
    exact mul_nonneg (M.mu_nonneg j) (sq_nonneg _)) (M.hasSum_kernel x x)

theorem summable_mu (M : HasMercerDecomposition ρ H) : Summable M.μ := by
  refine summable_of_sum_range_le (c := ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ) M.mu_nonneg fun N ↦ ?_
  have hint : Integrable (fun x : ↥𝒳 ↦ ∑ j ∈ Finset.range N, M.μ j * M.φ j x ^ 2) ρ :=
    integrable_finsetSum _ fun j _ ↦ by
      simpa only [sq] using (M.integrable_phi_mul_phi j j).const_mul (M.μ j)
  have hsum_eq : ∑ j ∈ Finset.range N, M.μ j =
      ∫ x : ↥𝒳, ∑ j ∈ Finset.range N, M.μ j * M.φ j x ^ 2 ∂ρ := by
    rw [integral_finsetSum _ fun j _ ↦ by
      simpa only [sq] using (M.integrable_phi_mul_phi j j).const_mul (M.μ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sq, integral_const_mul, M.integral_phi_mul_phi j j, ↓reduceIte, mul_one]
  rw [hsum_eq]
  exact integral_mono hint M.integrable_diag (fun x ↦ M.partial_kernel_diag_le x N)

theorem tsum_mu_le_integral_diag (M : HasMercerDecomposition ρ H) :
    ∑' j : ℕ, M.μ j ≤ ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ := by
  refine Real.tsum_le_of_sum_range_le M.mu_nonneg fun N ↦ ?_
  have hint : Integrable (fun x : ↥𝒳 ↦ ∑ j ∈ Finset.range N, M.μ j * M.φ j x ^ 2) ρ :=
    integrable_finsetSum _ fun j _ ↦ by
      simpa only [sq] using (M.integrable_phi_mul_phi j j).const_mul (M.μ j)
  have hsum_eq : ∑ j ∈ Finset.range N, M.μ j =
      ∫ x : ↥𝒳, ∑ j ∈ Finset.range N, M.μ j * M.φ j x ^ 2 ∂ρ := by
    rw [integral_finsetSum _ fun j _ ↦ by
      simpa only [sq] using (M.integrable_phi_mul_phi j j).const_mul (M.μ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sq, integral_const_mul, M.integral_phi_mul_phi j j, ↓reduceIte, mul_one]
  rw [hsum_eq]
  exact integral_mono hint M.integrable_diag (fun x ↦ M.partial_kernel_diag_le x N)

private lemma abs_partial_kernel_le (M : HasMercerDecomposition ρ H) (y x : ↥𝒳) (N : ℕ) :
    |∑ k ∈ Finset.range N, M.μ k * M.φ k y * M.φ k x| ≤
      Real.sqrt (RKHS.kernel H y y 1) * Real.sqrt (RKHS.kernel H x x 1) := by
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (M.μ k) * M.φ k y
  let b : ℕ → ℝ := fun k ↦ Real.sqrt (M.μ k) * M.φ k x
  have hterm : ∀ k : ℕ, M.μ k * M.φ k y * M.φ k x = a k * b k := fun k ↦ by
    dsimp only [a, b]
    calc M.μ k * M.φ k y * M.φ k x
        = (Real.sqrt (M.μ k) * Real.sqrt (M.μ k)) * M.φ k y * M.φ k x := by
          rw [Real.mul_self_sqrt (M.mu_nonneg k)]
      _ = (Real.sqrt (M.μ k) * M.φ k y) * (Real.sqrt (M.μ k) * M.φ k x) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  have ha_sq : ∑ k ∈ Finset.range N, a k ^ 2 ≤ RKHS.kernel H y y 1 := by
    have heq : ∀ k : ℕ, a k ^ 2 = M.μ k * M.φ k y ^ 2 := fun k ↦ by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (M.mu_nonneg k)]
    simp_rw [heq]
    exact M.partial_kernel_diag_le y N
  have hb_sq : ∑ k ∈ Finset.range N, b k ^ 2 ≤ RKHS.kernel H x x 1 := by
    have heq : ∀ k : ℕ, b k ^ 2 = M.μ k * M.φ k x ^ 2 := fun k ↦ by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (M.mu_nonneg k)]
    simp_rw [heq]
    exact M.partial_kernel_diag_le x N
  have hsq : (∑ k ∈ Finset.range N, M.μ k * M.φ k y * M.φ k x) ^ 2 ≤
      (Real.sqrt (RKHS.kernel H y y 1) * Real.sqrt (RKHS.kernel H x x 1)) ^ 2 := by
    simp_rw [hterm]
    calc (∑ k ∈ Finset.range N, a k * b k) ^ 2
        ≤ (∑ k ∈ Finset.range N, a k ^ 2) * (∑ k ∈ Finset.range N, b k ^ 2) := hcs
      _ ≤ RKHS.kernel H y y 1 * RKHS.kernel H x x 1 :=
          mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (diag_nonneg y)
      _ = (Real.sqrt (RKHS.kernel H y y 1) * Real.sqrt (RKHS.kernel H x x 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (diag_nonneg y), Real.sq_sqrt (diag_nonneg x)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma kernel_mul_phi_bound (M : HasMercerDecomposition ρ H) (y x : ↥𝒳) (j N : ℕ) :
    ‖(∑ k ∈ Finset.range N, M.μ k * M.φ k y * M.φ k x) * M.φ j x‖ ≤
      Real.sqrt (RKHS.kernel H y y 1) * ((RKHS.kernel H x x 1 + M.φ j x ^ 2) / 2) := by
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := M.abs_partial_kernel_le y x N
  have h2 : Real.sqrt (RKHS.kernel H x x 1) * |M.φ j x| ≤
      (RKHS.kernel H x x 1 + M.φ j x ^ 2) / 2 := by
    have hsq : (Real.sqrt (RKHS.kernel H x x 1) - |M.φ j x|) ^ 2 ≥ 0 := sq_nonneg _
    have hs1 : Real.sqrt (RKHS.kernel H x x 1) ^ 2 = RKHS.kernel H x x 1 :=
      Real.sq_sqrt (diag_nonneg x)
    nlinarith [sq_abs (M.φ j x)]
  calc |∑ k ∈ Finset.range N, M.μ k * M.φ k y * M.φ k x| * |M.φ j x|
      ≤ (Real.sqrt (RKHS.kernel H y y 1) * Real.sqrt (RKHS.kernel H x x 1)) * |M.φ j x| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = Real.sqrt (RKHS.kernel H y y 1) * (Real.sqrt (RKHS.kernel H x x 1) * |M.φ j x|) := by
        ring
    _ ≤ Real.sqrt (RKHS.kernel H y y 1) * ((RKHS.kernel H x x 1 + M.φ j x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)

theorem integrable_kernel_mul_phi (M : HasMercerDecomposition ρ H) (y : ↥𝒳) (j : ℕ) :
    Integrable (fun x : ↥𝒳 ↦ RKHS.kernel H y x 1 * M.φ j x) ρ := by
  let F : ℕ → ↥𝒳 → ℝ := fun N x ↦ (∑ k ∈ Finset.range N, M.μ k * M.φ k y * M.φ k x) * M.φ j x
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) ρ := fun N ↦ by
    refine ((Finset.measurable_sum _ fun k _ ↦ ?_).mul (M.phi_measurable j)).aestronglyMeasurable
    exact (measurable_const.mul (M.phi_measurable k))
  have hlim : ∀ x : ↥𝒳, Tendsto (fun N ↦ F N x) atTop (𝓝 (RKHS.kernel H y x 1 * M.φ j x)) :=
    fun x ↦ ((M.hasSum_kernel y x).tendsto_sum_nat.mul_const (M.φ j x))
  have hlim_meas : AEStronglyMeasurable (fun x : ↥𝒳 ↦ RKHS.kernel H y x 1 * M.φ j x) ρ :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas (ae_of_all _ hlim)
  have hbound_int : Integrable (fun x : ↥𝒳 ↦
      Real.sqrt (RKHS.kernel H y y 1) * ((RKHS.kernel H x x 1 + M.φ j x ^ 2) / 2)) ρ := by
    have hphi2 : Integrable (fun x : ↥𝒳 ↦ M.φ j x ^ 2) ρ := by
      simpa only [sq] using M.integrable_phi_mul_phi j j
    exact ((M.integrable_diag.add hphi2).div_const 2).const_mul _
  refine Integrable.mono' hbound_int hlim_meas (ae_of_all _ fun x ↦ ?_)
  exact le_of_tendsto_of_tendsto'
    (continuous_norm.continuousAt.tendsto.comp (hlim x)) tendsto_const_nhds
    fun N ↦ M.kernel_mul_phi_bound y x j N

theorem integral_kernel_mul_phi (M : HasMercerDecomposition ρ H) (y : ↥𝒳) (j : ℕ) :
    ∫ x : ↥𝒳, RKHS.kernel H y x 1 * M.φ j x ∂ρ = M.μ j * M.φ j y := by
  let F : ℕ → ↥𝒳 → ℝ := fun N x ↦ (∑ k ∈ Finset.range N, M.μ k * M.φ k y * M.φ k x) * M.φ j x
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) ρ := fun N ↦
    ((Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (M.phi_measurable k)).mul (M.phi_measurable j)).aestronglyMeasurable
  have hphi2 : Integrable (fun x : ↥𝒳 ↦ M.φ j x ^ 2) ρ := by
    simpa only [sq] using M.integrable_phi_mul_phi j j
  let bound : ↥𝒳 → ℝ := fun x ↦
    Real.sqrt (RKHS.kernel H y y 1) * ((RKHS.kernel H x x 1 + M.φ j x ^ 2) / 2)
  have hbound_int : Integrable bound ρ :=
    ((M.integrable_diag.add hphi2).div_const 2).const_mul _
  have hlim : ∀ᵐ x ∂ρ, Tendsto (fun N ↦ F N x) atTop (𝓝 (RKHS.kernel H y x 1 * M.φ j x)) :=
    ae_of_all _ fun x ↦ (M.hasSum_kernel y x).tendsto_sum_nat.mul_const (M.φ j x)
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    (fun N ↦ ae_of_all _ fun x ↦ M.kernel_mul_phi_bound y x j N) hlim
  have hF_eval : ∀ N, j < N → ∫ x : ↥𝒳, F N x ∂ρ = M.μ j * M.φ j y := fun N hjN ↦ by
    have hsum : (fun x ↦ F N x) =
        fun x ↦ ∑ k ∈ Finset.range N, (M.μ k * M.φ k y) * (M.φ k x * M.φ j x) := by
      ext x
      simp only [F, Finset.sum_mul, mul_assoc]
    rw [hsum, integral_finsetSum _ fun k _ ↦
      (M.integrable_phi_mul_phi k j).const_mul (M.μ k * M.φ k y)]
    have hterm : ∀ k ∈ Finset.range N,
        ∫ x : ↥𝒳, (M.μ k * M.φ k y) * (M.φ k x * M.φ j x) ∂ρ =
          if k = j then M.μ j * M.φ j y else 0 := fun k _ ↦ by
      rw [integral_const_mul, M.integral_phi_mul_phi k j]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hjN, ↓reduceIte]
  have hconst : Tendsto (fun N ↦ ∫ x : ↥𝒳, F N x ∂ρ) atTop (𝓝 (M.μ j * M.φ j y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with N hN
    exact (hF_eval N hN).symm
  exact tendsto_nhds_unique htend hconst

private lemma tendsto_finset_sum_real {ι : Type*} (t : Finset ι) {F : ι → ℕ → ℝ}
    {a : ι → ℝ} (hF : ∀ i ∈ t, Tendsto (F i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ t, F i N) atTop (𝓝 (∑ i ∈ t, a i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i t)).add
        (ih fun m hm ↦ hF m (Finset.mem_insert_of_mem hm))

theorem exists_rkhsEigVec (M : HasMercerDecomposition ρ H) (j : ℕ) :
    ∃ f : H, (∀ x : ↥𝒳, f x = M.μ j * M.φ j x) ∧ ‖f‖ ≤ Real.sqrt (M.μ j) := by
  let g : ↥𝒳 → ℝ := fun x ↦ M.μ j * M.φ j x
  refine (RKHS.exists_coe_eq_and_norm_le_iff_posSemidef (H := H) (g := g)
    (Real.sqrt_nonneg (M.μ j))).mpr ?_
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  have hcoe : (RCLike.ofReal (Real.sqrt (M.μ j))) ^ 2 = M.μ j := by
    simp [Real.sq_sqrt (M.mu_nonneg j)]
  rw [hcoe]
  have hcsa : IsSelfAdjoint (M.μ j) := isSelfAdjoint_iff.mpr (star_trivial _)
  refine ⟨((RKHS.isHermitian_kernel H).smul hcsa).sub
      (RKHS.posSemidef_outerKernel ℝ g).isHermitian, fun vv ↦ ?_⟩
  simp only [RCLike.re_to_real]
  have hker_in : ∀ (a b : ↥𝒳) (w w' : ℝ),
      ⟪RKHS.kernel H a b w, w'⟫_ℝ = RKHS.kernel H a b 1 * (w * w') := fun a b w w' ↦ by
    have hker_v : RKHS.kernel H a b w = w • RKHS.kernel H a b 1 := by
      calc RKHS.kernel H a b w = RKHS.kernel H a b (w • (1 : ℝ)) := by simp
        _ = w • RKHS.kernel H a b 1 := (RKHS.kernel H a b).map_smul w 1
    rw [hker_v, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  let s := vv.support
  have hentry : ∀ (x' x : ↥𝒳) (w w' : ℝ),
      ⟪(((M.μ j • RKHS.kernel H - RKHS.outerKernel ℝ g) x' x) w), w'⟫_ℝ =
        (M.μ j * RKHS.kernel H x' x 1 - (M.μ j * M.φ j x) * (M.μ j * M.φ j x')) *
          (w * w') := fun x' x w w' ↦ by
    change ⟪(M.μ j • RKHS.kernel H x' x - RKHS.outerKernel ℝ g x' x) w, w'⟫_ℝ = _
    rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, hker_in, RKHS.outerKernel_inner]
    simp only [g, RCLike.inner_apply, conj_trivial]
    ring
  have hsum_eq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪(((M.μ j • RKHS.kernel H - RKHS.outerKernel ℝ g) x' x) w), w'⟫_ℝ) =
      ∑ x ∈ s, ∑ x' ∈ s,
        (M.μ j * RKHS.kernel H x' x 1 - (M.μ j * M.φ j x) * (M.μ j * M.φ j x')) *
          (vv x * vv x') := by
    simp only [Finsupp.sum, s]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦
      hentry x' x (vv x) (vv x')
  rw [hsum_eq]
  let S_seq : ℕ → ℝ := fun N ↦ ∑ x ∈ s, ∑ x' ∈ s,
    (M.μ j * (∑ k ∈ Finset.range N, M.μ k * M.φ k x' * M.φ k x) -
      (M.μ j * M.φ j x) * (M.μ j * M.φ j x')) * (vv x * vv x')
  have htend : Tendsto S_seq atTop
      (𝓝 (∑ x ∈ s, ∑ x' ∈ s,
        (M.μ j * RKHS.kernel H x' x 1 - (M.μ j * M.φ j x) * (M.μ j * M.φ j x')) *
          (vv x * vv x'))) := by
    dsimp only [S_seq]
    refine tendsto_finset_sum_real s fun x _ ↦ tendsto_finset_sum_real s fun x' _ ↦ ?_
    exact (((((M.hasSum_kernel x' x).tendsto_sum_nat).const_mul (M.μ j)).sub_const
      ((M.μ j * M.φ j x) * (M.μ j * M.φ j x'))).mul_const (vv x * vv x'))
  have hnn : ∀ᶠ N in atTop, 0 ≤ S_seq N := by
    filter_upwards [eventually_gt_atTop j] with N hjN
    have hS_eq : S_seq N = M.μ j *
        ∑ k ∈ (Finset.range N).erase j, M.μ k * (∑ x ∈ s, vv x * M.φ k x) ^ 2 := by
      have hj_mem : j ∈ Finset.range N := Finset.mem_range.mpr hjN
      have hker_split : ∀ x x' : ↥𝒳,
          M.μ j * (∑ k ∈ Finset.range N, M.μ k * M.φ k x' * M.φ k x) -
            (M.μ j * M.φ j x) * (M.μ j * M.φ j x') =
            M.μ j * ∑ k ∈ (Finset.range N).erase j, M.μ k * M.φ k x' * M.φ k x := fun x x' ↦ by
        rw [← Finset.add_sum_erase (Finset.range N) _ hj_mem, mul_add]
        ring
      calc S_seq N
          = ∑ x ∈ s, ∑ x' ∈ s,
              (M.μ j * ∑ k ∈ (Finset.range N).erase j, M.μ k * M.φ k x' * M.φ k x) *
                (vv x * vv x') := Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun x' _ ↦ by rw [hker_split x x']
        _ = M.μ j * ∑ x ∈ s, ∑ x' ∈ s,
              ∑ k ∈ (Finset.range N).erase j, (M.μ k * (vv x * M.φ k x) * (vv x' * M.φ k x')) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [mul_assoc (M.μ j), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = M.μ j * ∑ x ∈ s, ∑ k ∈ (Finset.range N).erase j, ∑ x' ∈ s,
              M.μ k * (vv x * M.φ k x) * (vv x' * M.φ k x') := by
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = M.μ j * ∑ k ∈ (Finset.range N).erase j,
              ∑ x ∈ s, ∑ x' ∈ s, M.μ k * (vv x * M.φ k x) * (vv x' * M.φ k x') := by
            congr 1
            exact Finset.sum_comm
        _ = M.μ j * ∑ k ∈ (Finset.range N).erase j,
              M.μ k * (∑ x ∈ s, vv x * M.φ k x) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [hS_eq]
    exact mul_nonneg (M.mu_nonneg j) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (M.mu_nonneg k) (sq_nonneg _))
  exact ge_of_tendsto htend hnn

/-- Normalized RKHS Mercer eigenvector `ψ_j(x) = √(μ_j) φ_j(x)` for indices `j` with `0 < μ_j`. -/
noncomputable def rkhsEigVec (M : HasMercerDecomposition ρ H) (j : {j : ℕ // 0 < M.μ j}) : H :=
  (Real.sqrt (M.μ j.1))⁻¹ • Classical.choose (M.exists_rkhsEigVec j.1)

theorem rkhsEigVec_apply (M : HasMercerDecomposition ρ H) (j : {j : ℕ // 0 < M.μ j}) (x : ↥𝒳) :
    rkhsEigVec M j x = Real.sqrt (M.μ j.1) * M.φ j.1 x := by
  have hspec := (Classical.choose_spec (M.exists_rkhsEigVec j.1)).1 x
  have hsr : Real.sqrt (M.μ j.1) ≠ 0 := (Real.sqrt_pos.mpr j.2).ne'
  rw [rkhsEigVec, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hspec]
  calc (Real.sqrt (M.μ j.1))⁻¹ * (M.μ j.1 * M.φ j.1 x)
      = (Real.sqrt (M.μ j.1))⁻¹ * ((Real.sqrt (M.μ j.1) * Real.sqrt (M.μ j.1)) * M.φ j.1 x) := by
        rw [Real.mul_self_sqrt j.2.le]
    _ = ((Real.sqrt (M.μ j.1))⁻¹ * Real.sqrt (M.μ j.1)) * (Real.sqrt (M.μ j.1) * M.φ j.1 x) := by
        ring
    _ = Real.sqrt (M.μ j.1) * M.φ j.1 x := by rw [inv_mul_cancel₀ hsr, one_mul]

theorem covOp_rkhsEigVec [BorelSpace ↥𝒳] (M : HasMercerDecomposition ρ H)
    (j : {j : ℕ // 0 < M.μ j}) :
    RKHS.covOp H ρ (rkhsEigVec M j) = M.μ j.1 • rkhsEigVec M j := by
  refine RKHS.ext fun y ↦ ?_
  have hev : (RKHS.covOp H ρ (rkhsEigVec M j)) y =
      ⟪RKHS.covOp H ρ (rkhsEigVec M j), RKHS.kerFun H y 1⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, one_mul] using
      (RKHS.inner_kerFun y 1 (RKHS.covOp H ρ (rkhsEigVec M j))).symm
  rw [hev, RKHS.inner_covOp_eq_integral H M.integrable_kerOp]
  have heq_fn : (fun x : ↥𝒳 ↦ ⟪rkhsEigVec M j x, RKHS.kerFun H y 1 x⟫_ℝ) =
      fun x : ↥𝒳 ↦ Real.sqrt (M.μ j.1) * (RKHS.kernel H y x 1 * M.φ j.1 x) := by
    ext x
    rw [RCLike.inner_apply, conj_trivial, RKHS.kerFun_apply, rkhsEigVec_apply]
    have hker1 : RKHS.kernel H x y 1 = RKHS.kernel H y x 1 :=
      (isScalarIdKernel_self H).symm x y
    rw [hker1]
    ring
  rw [heq_fn, integral_const_mul, M.integral_kernel_mul_phi y j.1, RKHS.coe_smul, Pi.smul_apply,
    smul_eq_mul, rkhsEigVec_apply]
  ring

theorem orthonormal_rkhsEigVec [BorelSpace ↥𝒳] (M : HasMercerDecomposition ρ H) :
    Orthonormal ℝ (rkhsEigVec M) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hj_pos : 0 < M.μ j.1 := j.2
  have hmul : M.μ j.1 * ⟪rkhsEigVec M j, rkhsEigVec M k⟫_ℝ =
      M.μ j.1 * if j = k then 1 else 0 := by
    calc M.μ j.1 * ⟪rkhsEigVec M j, rkhsEigVec M k⟫_ℝ
        = ⟪M.μ j.1 • rkhsEigVec M j, rkhsEigVec M k⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ = ⟪RKHS.covOp H ρ (rkhsEigVec M j), rkhsEigVec M k⟫_ℝ := by rw [M.covOp_rkhsEigVec j]
      _ = ∫ x : ↥𝒳, ⟪rkhsEigVec M j x, rkhsEigVec M k x⟫_ℝ ∂ρ :=
          RKHS.inner_covOp_eq_integral H M.integrable_kerOp _ _
      _ = ∫ x : ↥𝒳, (Real.sqrt (M.μ j.1) * Real.sqrt (M.μ k.1)) *
            (M.φ j.1 x * M.φ k.1 x) ∂ρ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [RCLike.inner_apply, conj_trivial, rkhsEigVec_apply, rkhsEigVec_apply]
          ring
      _ = (Real.sqrt (M.μ j.1) * Real.sqrt (M.μ k.1)) *
            ∫ x : ↥𝒳, M.φ j.1 x * M.φ k.1 x ∂ρ := integral_const_mul _ _
      _ = (Real.sqrt (M.μ j.1) * Real.sqrt (M.μ k.1)) * (if j.1 = k.1 then 1 else 0) := by
          rw [M.integral_phi_mul_phi j.1 k.1]
      _ = M.μ j.1 * if j = k then 1 else 0 := by
          by_cases hjk : j = k
          · subst hjk
            simp [Real.mul_self_sqrt j.2.le]
          · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
            simp [hjk, hne]
  exact mul_left_cancel₀ hj_pos.ne' hmul

theorem orthogonal_span_rkhsEigVec_eq_bot [BorelSpace ↥𝒳] (M : HasMercerDecomposition ρ H) :
    (Submodule.span ℝ (Set.range (rkhsEigVec M)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro h hh
  refine RKHS.ext fun y ↦ ?_
  rw [RKHS.coe_zero, Pi.zero_apply]
  let f : ℕ → H := fun k ↦
    if hk : 0 < M.μ k then (Real.sqrt (M.μ k) * M.φ k y) • rkhsEigVec M ⟨k, hk⟩ else 0
  have hfk : ∀ (k : ℕ) (hk : 0 < M.μ k),
      f k = (Real.sqrt (M.μ k) * M.φ k y) • rkhsEigVec M ⟨k, hk⟩ := fun k hk ↦ by
    simp only [f, hk, ↓reduceDIte]
  have hfk0 : ∀ (k : ℕ), ¬ 0 < M.μ k → f k = 0 := fun k hk ↦ by
    simp only [f, hk, ↓reduceDIte]
  let S : ℕ → H := fun N ↦ ∑ k ∈ Finset.range N, f k
  have hS_mem : ∀ N, S N ∈ Submodule.span ℝ (Set.range (rkhsEigVec M)) := fun N ↦
    Submodule.sum_mem _ fun k _ ↦ by
      by_cases hk : 0 < M.μ k
      · rw [hfk k hk]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      · rw [hfk0 k hk]
        exact Submodule.zero_mem _
  have hS_inner : ∀ N, ⟪h, S N⟫_ℝ = 0 := fun N ↦ by
    rw [real_inner_comm]
    exact hh _ (hS_mem N)
  have hS_norm_sq : ∀ N, ‖RKHS.kerFun H y 1 - S N‖ ^ 2 =
      RKHS.kernel H y y 1 - ∑ k ∈ Finset.range N, M.μ k * M.φ k y ^ 2 := fun N ↦ by
    have hcoeff : ∀ (k : ℕ) (hk : 0 < M.μ k),
        ⟪RKHS.kerFun H y 1, rkhsEigVec M ⟨k, hk⟩⟫_ℝ = Real.sqrt (M.μ k) * M.φ k y := by
      intro k hk
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, rkhsEigVec_apply]
    have hon := orthonormal_iff_ite.mp (M.orthonormal_rkhsEigVec)
    have hinner_kS : ⟪RKHS.kerFun H y 1, S N⟫_ℝ = ∑ k ∈ Finset.range N, M.μ k * M.φ k y ^ 2 := by
      simp only [S, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : 0 < M.μ k
      · rw [hfk k hk, real_inner_smul_right, hcoeff k hk]
        calc (Real.sqrt (M.μ k) * M.φ k y) * (Real.sqrt (M.μ k) * M.φ k y)
            = (Real.sqrt (M.μ k) * Real.sqrt (M.μ k)) * M.φ k y ^ 2 := by ring
          _ = M.μ k * M.φ k y ^ 2 := by rw [Real.mul_self_sqrt hk.le]
      · have h0 : M.μ k = 0 := le_antisymm (not_lt.mp hk) (M.mu_nonneg k)
        rw [hfk0 k hk, inner_zero_right, h0, zero_mul]
    have hS_sq : ⟪S N, S N⟫_ℝ = ∑ k ∈ Finset.range N, M.μ k * M.φ k y ^ 2 := by
      simp only [S, sum_inner]
      refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
      rw [inner_sum]
      by_cases hk : 0 < M.μ k
      · have hterm_l : ∀ l ∈ Finset.range N,
            ⟪f k, f l⟫_ℝ = if k = l then M.μ k * M.φ k y ^ 2 else 0 := fun l _ ↦ by
          by_cases hl : 0 < M.μ l
          · rw [hfk k hk, hfk l hl, real_inner_smul_left, real_inner_smul_right]
            have hkl := hon ⟨k, hk⟩ ⟨l, hl⟩
            by_cases hkl_eq : k = l
            · subst hkl_eq
              simp only [↓reduceIte] at hkl ⊢
              rw [hkl, mul_one]
              calc (Real.sqrt (M.μ k) * M.φ k y) * (Real.sqrt (M.μ k) * M.φ k y)
                  = (Real.sqrt (M.μ k) * Real.sqrt (M.μ k)) * M.φ k y ^ 2 := by ring
                _ = M.μ k * M.φ k y ^ 2 := by rw [Real.mul_self_sqrt hk.le]
            · have hne : (⟨k, hk⟩ : {j : ℕ // 0 < M.μ j}) ≠ ⟨l, hl⟩ :=
                fun h ↦ hkl_eq (congrArg Subtype.val h)
              simp only [hkl_eq, hne, ↓reduceIte] at hkl ⊢
              rw [hkl, mul_zero, mul_zero]
          · have hne : k ≠ l := by
              rintro rfl
              exact hl hk
            rw [hfk0 l hl, inner_zero_right]
            simp only [hne, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm_l, Finset.sum_ite_eq]
        simp only [hk_mem, ↓reduceIte]
      · have h0 : M.μ k = 0 := le_antisymm (not_lt.mp hk) (M.mu_nonneg k)
        simp [hfk0 k hk, h0]
    have hker_sq : ‖RKHS.kerFun H y 1‖ ^ 2 = RKHS.kernel H y y 1 := by
      rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply,
        RCLike.inner_apply, conj_trivial, mul_one]
    rw [norm_sub_sq_real, hker_sq, hinner_kS, show ‖S N‖ ^ 2 = ⟪S N, S N⟫_ℝ from
      (real_inner_self_eq_norm_sq _).symm, hS_sq]
    ring
  have htend_sq : Tendsto (fun N ↦ ‖RKHS.kerFun H y 1 - S N‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hS_norm_sq]
    have hsub : Tendsto (fun N ↦ RKHS.kernel H y y 1 - ∑ k ∈ Finset.range N, M.μ k * M.φ k y ^ 2)
        atTop (𝓝 (RKHS.kernel H y y 1 - RKHS.kernel H y y 1)) := by
      refine tendsto_const_nhds.sub ?_
      have heq : (fun k : ℕ ↦ M.μ k * M.φ k y ^ 2) = fun k ↦ M.μ k * M.φ k y * M.φ k y :=
        funext fun k ↦ by ring
      rw [heq]
      exact (M.hasSum_kernel y y).tendsto_sum_nat
    simpa only [sub_self] using hsub
  have htend_norm : Tendsto (fun N ↦ ‖RKHS.kerFun H y 1 - S N‖) atTop (𝓝 0) := by
    have h := htend_sq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have htend_S : Tendsto S atTop (𝓝 (RKHS.kerFun H y 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq : (fun N ↦ ‖S N - RKHS.kerFun H y 1‖) = fun N ↦ ‖RKHS.kerFun H y 1 - S N‖ :=
      funext fun N ↦ norm_sub_rev _ _
    rwa [heq]
  have htend_in : Tendsto (fun N ↦ ⟪h, S N⟫_ℝ) atTop (𝓝 ⟪h, RKHS.kerFun H y 1⟫_ℝ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp htend_S
  have hconst_in : Tendsto (fun N ↦ ⟪h, S N⟫_ℝ) atTop (𝓝 0) := by
    simp_rw [hS_inner]
    exact tendsto_const_nhds
  have hy0 : ⟪h, RKHS.kerFun H y 1⟫_ℝ = 0 := tendsto_nhds_unique htend_in hconst_in
  rwa [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul] at hy0

/-- Orthonormal Mercer eigenbasis of `H` indexed by `{j : ℕ // 0 < M.μ j}`. -/
noncomputable def rkhsEigenbasis [BorelSpace ↥𝒳] (M : HasMercerDecomposition ρ H) :
    HilbertBasis {j : ℕ // 0 < M.μ j} ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot M.orthonormal_rkhsEigVec M.orthogonal_span_rkhsEigVec_eq_bot

theorem covOp_rkhsEigenbasis [BorelSpace ↥𝒳] (M : HasMercerDecomposition ρ H)
    (j : {j : ℕ // 0 < M.μ j}) :
    RKHS.covOp H ρ (M.rkhsEigenbasis j) = M.μ j.1 • M.rkhsEigenbasis j := by
  rw [rkhsEigenbasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact M.covOp_rkhsEigVec j

end HasMercerDecomposition

end MercerDecomposition

/-! ### Matrix measurability and non-degenerate projection inequalities -/

section MatrixMeasurabilityAndProj

theorem measurable_matrix_det {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℝ} (hA : ∀ i j, Measurable (fun ω ↦ A ω i j)) :
    Measurable (fun ω ↦ (A ω).det) := by
  have heq : (fun ω ↦ (A ω).det) = fun ω ↦
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A ω (σ i) i := by
    ext ω
    rw [Matrix.det_apply']
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hA (σ i) i)

theorem measurable_matrix_adjugate_entry {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {A : Ω → Matrix ι ι ℝ} (hA : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (i j : ι) :
    Measurable (fun ω ↦ (A ω).adjugate i j) := by
  have heq : (fun ω ↦ (A ω).adjugate i j) =
      fun ω ↦ (Matrix.updateRow (A ω) j (Pi.single i (1 : ℝ))).det := by
    ext ω
    exact Matrix.adjugate_apply (A ω) i j
  rw [heq]
  refine measurable_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    simp [Matrix.updateRow_self]
  · simp [Matrix.updateRow_ne ha, hA a b]

theorem measurable_matrix_inv_entry {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {A : Ω → Matrix ι ι ℝ} (hA : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (i j : ι) :
    Measurable (fun ω ↦ (A ω)⁻¹ i j) := by
  have heq : (fun ω ↦ (A ω)⁻¹ i j) =
      fun ω ↦ ((A ω).det)⁻¹ * (A ω).adjugate i j := by
    ext ω
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [heq]
  exact (measurable_matrix_det hA).inv.mul (measurable_matrix_adjugate_entry hA i j)

theorem measurable_matrix_mul_entry {Ω ι κ μ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ μ ℝ}
    (hA : ∀ i k, Measurable (fun ω ↦ A ω i k)) (hB : ∀ k j, Measurable (fun ω ↦ B ω k j))
    (i : ι) (j : μ) :
    Measurable (fun ω ↦ (A ω * B ω) i j) := by
  have heq : (fun ω ↦ (A ω * B ω) i j) = fun ω ↦ ∑ k : κ, A ω i k * B ω k j := by
    ext ω; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦ (hA i k).mul (hB k j)

theorem measurable_matrix_trace {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {A : Ω → Matrix ι ι ℝ} (hA : ∀ i j, Measurable (fun ω ↦ A ω i j)) :
    Measurable (fun ω ↦ (A ω).trace) := by
  have heq : (fun ω ↦ (A ω).trace) = fun ω ↦ ∑ i : ι, A ω i i := rfl
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ hA i i

theorem measurable_designMatrix_entry {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} (hX : ∀ i, Measurable (X i)) (i : Fin n) (j : Fin d) :
    Measurable (fun ω ↦ designMatrix (fun k ↦ X k ω) i j) := by
  have hcont : Continuous (fun x : ↥𝒳 ↦ (x : EuclideanSpace ℝ (Fin d)) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val
  exact hcont.measurable.comp (hX i)

theorem measurable_kernelMatrix_entry {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} (hX : ∀ i, Measurable (X i)) (i j : Fin n) :
    Measurable (fun ω ↦ kernelMatrix H (fun k ↦ X k ω) i j) := by
  have heq : (fun ω ↦ kernelMatrix H (fun k ↦ X k ω) i j) =
      fun ω ↦ (n : ℝ)⁻¹ * RKHS.kernel H (X i ω) (X j ω) 1 := by
    ext ω; rw [kernelMatrix_apply]
  rw [heq]
  exact measurable_const.mul (M.continuous_kernel.measurable.comp ((hX i).prodMk (hX j)))

/-- Even without injectivity of `(designMatrix X).mulVec`, `projMatrix X` is `0` when singular,
so `projCompMatrix X` is always positive semidefinite and bounded above by `1`. -/
theorem projCompMatrix_posSemidef_and_le_one {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → ↥𝒳) :
    (projCompMatrix X).PosSemidef ∧ projCompMatrix X ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  by_cases hX : Function.Injective (designMatrix X).mulVec
  · exact ⟨projCompMatrix_posSemidef hX, projCompMatrix_le_one hX⟩
  · have hnot : ¬ IsUnit (ProbabilityTheory.gramMatrix (designMatrix X)).det := by
      rwa [isUnit_det_gramMatrix_iff_injective (designMatrix X)]
    have hdet0 : (ProbabilityTheory.gramMatrix (designMatrix X)).det = 0 := by
      simpa only [isUnit_iff_ne_zero, not_not] using hnot
    have hinv0 : (ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
    have hP0 : projMatrix X = 0 := by
      simp [projMatrix_def, hinv0]
    have hQ1 : projCompMatrix X = 1 := by
      simp [projCompMatrix_def, hP0]
    rw [hQ1]
    exact ⟨PosSemidef.one, le_rfl⟩

end MatrixMeasurabilityAndProj

/-! ### Random-design covariance unbiasedness and effective-dimension bounds -/

section RandomDesignTraceBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
variable {ρ : Measure ↥𝒳}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

omit [IsProbabilityMeasure P] in
/-- Bochner unbiasedness of the empirical RKHS covariance operator (`app_proof_thm_random`):
`∫ ω, RKHS.empiricalCovOp H (fun i ↦ X i ω) ∂P = RKHS.covOp H ρ`. -/
theorem integral_empiricalCovOp_eq_covOp (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ) :
    Integrable (fun ω ↦ RKHS.empiricalCovOp H (fun i ↦ X i ω)) P ∧
      ∫ ω, RKHS.empiricalCovOp H (fun i ↦ X i ω) ∂P = RKHS.covOp H ρ := by
  let F : ↥𝒳 → H →L[ℝ] H := fun x ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)
  have hF_int : Integrable F ρ := M.integrable_kerOp
  have hi_int : ∀ i : Fin n, Integrable (fun ω ↦ F (X i ω)) P := fun i ↦ by
    have hmap : Integrable F (Measure.map (X i) P) := by rwa [hX_dist i]
    exact (integrable_map_measure hmap.aestronglyMeasurable (hX_meas i).aemeasurable).mp hmap
  have hi_eq : ∀ i : Fin n, ∫ ω, F (X i ω) ∂P = RKHS.covOp H ρ := fun i ↦ by
    have hasm : AEStronglyMeasurable F (Measure.map (X i) P) := by
      rw [hX_dist i]; exact hF_int.aestronglyMeasurable
    have h := integral_map (hX_meas i).aemeasurable hasm (μ := P)
    rw [hX_dist i] at h
    exact h.symm.trans (RKHS.covOp_def H ρ).symm
  have heq : (fun ω ↦ RKHS.empiricalCovOp H (fun i ↦ X i ω)) =
      fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, F (X i ω) := by
    ext ω; rw [RKHS.empiricalCovOp_def]
  rw [heq]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hi_int i).smul (n : ℝ)⁻¹, ?_⟩
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hi_int i]
  simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ n (RKHS.covOp H ρ), smul_smul,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_smul]

theorem integrable_trace_kernelMatrix_filter (M : HasMercerDecomposition ρ H)
    (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun ω ↦ (kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace) P := by
  let K : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ kernelMatrix H (fun i ↦ X i ω)
  have hK_meas : ∀ i j, Measurable (fun ω ↦ K ω i j) :=
    fun i j ↦ measurable_kernelMatrix_entry M hX_meas i j
  have hA_meas : ∀ i j, Measurable (fun ω ↦ (K ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) :=
    fun i j ↦ (hK_meas i j).add measurable_const
  have hinv_meas : ∀ i j, Measurable (fun ω ↦ (K ω + lam • 1)⁻¹ i j) :=
    measurable_matrix_inv_entry hA_meas
  have htr_meas : Measurable (fun ω ↦ (K ω * (K ω + lam • 1)⁻¹).trace) :=
    measurable_matrix_trace (measurable_matrix_mul_entry hK_meas hinv_meas)
  refine Integrable.of_mem_Icc (0 : ℝ) (n : ℝ) htr_meas.aemeasurable (ae_of_all _ fun ω ↦ ?_)
  have hK_psd := kernelMatrix_posSemidef H (fun i ↦ X i ω)
  have htr_eq := trace_mul_add_smul_inv hK_psd hlam
  rw [htr_eq]
  refine ⟨Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
  · exact div_nonneg (sortedEig_nonneg hK_psd i) (by linarith [sortedEig_nonneg hK_psd i])
  · calc ∑ i : Fin n, sortedEig hK_psd.isHermitian.isSymm i /
          (sortedEig hK_psd.isHermitian.isSymm i + lam)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [div_le_one (by linarith [sortedEig_nonneg hK_psd i])]
          linarith
      _ = (n : ℝ) := by simp

/-- **Expected empirical KRR filter trace bound (`app_proof_thm_random`)**:
`𝔼[Tr(K_ω (K_ω + λ I_n)⁻¹)] ≤ ∑' j, μ_j / (μ_j + λ) ≤ n λ⁻¹ R(λ)^2`. -/
theorem integral_trace_kernelMatrix_filter_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, (kernelMatrix H (fun i ↦ X i ω) *
        (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace ∂P ≤
      (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2 := by
  let b := M.rkhsEigenbasis
  let T_hat : Ω → H →L[ℝ] H := fun ω ↦ RKHS.empiricalCovOp H (fun i ↦ X i ω)
  obtain ⟨hT_int, hT_mean⟩ := integral_empiricalCovOp_eq_covOp H hn M X hX_meas hX_dist
  have hT_pos : ∀ᵐ ω ∂P, (T_hat ω).IsPositive :=
    ae_of_all _ fun ω ↦ RKHS.isPositive_empiricalCovOp H (fun i ↦ X i ω)
  let g : {j : ℕ // 0 < M.μ j} → Ω → ℝ := fun j ω ↦ filterQuadForm (b j) lam (T_hat ω)
  have hg_nn : ∀ j ω, 0 ≤ g j ω := fun j ω ↦
    filterQuadForm_nonneg (b j) hlam (RKHS.isPositive_empiricalCovOp H (fun i ↦ X i ω))
  have hg_int : ∀ j, Integrable (g j) P := fun j ↦
    integrable_filterQuadForm (b j) hlam hT_int hT_pos
  have hg_hasSum : ∀ ω, HasSum (fun j ↦ g j ω) ((kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace) := fun ω ↦ by
    have h := hasSum_inner_empiricalFilter_eq_trace_kernelMatrix H b (fun i ↦ X i ω) hlam
    refine h.congr_fun fun j ↦ ?_
    have hω_pos : (T_hat ω).IsPositive := RKHS.isPositive_empiricalCovOp H (fun i ↦ X i ω)
    have hsymm_pt : (RKHS.empiricalResolvent H (fun i ↦ X i ω) hlam).symm (b j) =
        (ContinuousLinearMap.posAddSmulEquiv (T_hat ω) hω_pos hlam).symm (b j) := by
      apply (ContinuousLinearMap.posAddSmulEquiv (T_hat ω) hω_pos hlam).injective
      rw [(ContinuousLinearMap.posAddSmulEquiv (T_hat ω) hω_pos hlam).apply_symm_apply,
        ContinuousLinearMap.posAddSmulEquiv_apply]
      simpa only [RKHS.empiricalResolvent_apply] using
        (RKHS.empiricalResolvent H (fun i ↦ X i ω) hlam).apply_symm_apply (b j)
    rw [empiricalFilterOp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hsymm_pt]
    change filterQuadForm (b j) lam (T_hat ω) =
      ⟪b j, T_hat ω ((ContinuousLinearMap.posAddSmulEquiv (T_hat ω) hω_pos hlam).symm (b j))⟫_ℝ
    rw [filterQuadForm_of_isPositive (b j) hlam hω_pos]
    rfl
  have htr_eq_tsum : ∀ ω, ENNReal.ofReal ((kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace) =
      ∑' j, ENNReal.ofReal (g j ω) := fun ω ↦ by
    rw [← (hg_hasSum ω).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j ω) (hg_hasSum ω).summable
  have htr_int := integrable_trace_kernelMatrix_filter (P := P) H M X hX_meas hlam
  have htr_nn : ∀ᵐ ω ∂P, 0 ≤ (kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace := ae_of_all _ fun ω ↦ by
    rw [← (hg_hasSum ω).tsum_eq]
    exact tsum_nonneg fun j ↦ hg_nn j ω
  have hlintegral_lhs : ENNReal.ofReal (∫ ω, (kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace ∂P) =
      ∑' j, ENNReal.ofReal (∫ ω, g j ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal htr_int htr_nn]
    simp_rw [htr_eq_tsum]
    rw [lintegral_tsum fun j ↦ (hg_int j).aemeasurable.ennreal_ofReal]
    refine tsum_congr fun j ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hg_int j) (ae_of_all _ (hg_nn j))).symm
  have hj_le : ∀ j : {j : ℕ // 0 < M.μ j},
      ∫ ω, g j ω ∂P ≤ M.μ j.1 / (M.μ j.1 + lam) := fun j ↦ by
    have hjensen := integral_filterQuadForm_le (b j) hlam hT_int hT_pos
    rw [hT_mean] at hjensen
    have hcov_pos : (RKHS.covOp H ρ).IsPositive := RKHS.isPositive_covOp H M.integrable_kerOp
    have heig : RKHS.covOp H ρ (b j) = M.μ j.1 • b j := M.covOp_rkhsEigenbasis j
    let R := ContinuousLinearMap.posAddSmulEquiv (RKHS.covOp H ρ) hcov_pos hlam
    have hden_pos : 0 < M.μ j.1 + lam := by linarith [j.2]
    have hR_bj : R (b j) = (M.μ j.1 + lam) • b j := by
      rw [ContinuousLinearMap.posAddSmulEquiv_apply, heig, add_smul]
    have hRsym_bj : R.symm (b j) = (M.μ j.1 + lam)⁻¹ • b j := by
      apply R.injective
      rw [R.apply_symm_apply, map_smul, hR_bj, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul]
    have hbnorm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have hfq : filterQuadForm (b j) lam (RKHS.covOp H ρ) = M.μ j.1 / (M.μ j.1 + lam) := by
      rw [filterQuadForm_of_isPositive (b j) hlam hcov_pos]
      change ⟪b j, RKHS.covOp H ρ (R.symm (b j))⟫_ℝ = _
      rw [hRsym_bj, map_smul, heig, smul_smul, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hbnorm, one_pow, mul_one, mul_comm, ← div_eq_mul_inv]
    rwa [hfq] at hjensen
  have hsum_nat : Summable (fun k : ℕ ↦ M.μ k / (M.μ k + lam)) := by
    have h1 : ∀ k : ℕ, 0 ≤ M.μ k / (M.μ k + lam) := fun k ↦
      div_nonneg (M.mu_nonneg k) (by linarith [M.mu_nonneg k])
    have h2 : ∀ k : ℕ, M.μ k / (M.μ k + lam) ≤ lam⁻¹ * M.μ k := fun k ↦
      (div_add_le_min_div (M.mu_nonneg k) hlam).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hlam.le))
    exact Summable.of_nonneg_of_le h1 h2 (M.summable_mu.mul_left lam⁻¹)
  have hhasSum_sub : HasSum (fun j : {j : ℕ // 0 < M.μ j} ↦ M.μ j.1 / (M.μ j.1 + lam))
      (∑' k : ℕ, M.μ k / (M.μ k + lam)) := by
    refine (Function.Injective.hasSum_iff Subtype.val_injective ?_).mpr hsum_nat.hasSum
    intro k hk
    have hnot : ¬ 0 < M.μ k := fun hpos ↦ hk ⟨⟨k, hpos⟩, rfl⟩
    have h0 : M.μ k = 0 := le_antisymm (not_lt.mp hnot) (M.mu_nonneg k)
    simp [h0]
  have hsum_sub : Summable (fun j : {j : ℕ // 0 < M.μ j} ↦ M.μ j.1 / (M.μ j.1 + lam)) :=
    hhasSum_sub.summable
  have htsum_eq : ∑' j : {j : ℕ // 0 < M.μ j}, M.μ j.1 / (M.μ j.1 + lam) =
      ∑' k : ℕ, M.μ k / (M.μ k + lam) := hhasSum_sub.tsum_eq
  have hrhs_ofReal :
      ENNReal.ofReal (∑' j : {j : ℕ // 0 < M.μ j}, M.μ j.1 / (M.μ j.1 + lam)) =
        ∑' j : {j : ℕ // 0 < M.μ j}, ENNReal.ofReal (M.μ j.1 / (M.μ j.1 + lam)) :=
    ENNReal.ofReal_tsum_of_nonneg
      (fun j : {j : ℕ // 0 < M.μ j} ↦ div_nonneg (M.mu_nonneg j.1) (by linarith [j.2]))
      hsum_sub
  have htsum_enn_le :
      (∑' j : {j : ℕ // 0 < M.μ j}, ENNReal.ofReal (∫ ω, g j ω ∂P)) ≤
        ∑' j : {j : ℕ // 0 < M.μ j}, ENNReal.ofReal (M.μ j.1 / (M.μ j.1 + lam)) :=
    tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hj_le j)
  have hofReal_le : ENNReal.ofReal (∫ ω, (kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace ∂P) ≤
      ENNReal.ofReal (∑' k : ℕ, M.μ k / (M.μ k + lam)) := by
    rw [← htsum_eq, hrhs_ofReal]
    exact hlintegral_lhs.le.trans htsum_enn_le
  have htr_le_sum : ∫ ω, (kernelMatrix H (fun i ↦ X i ω) *
      (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace ∂P ≤
      ∑' k : ℕ, M.μ k / (M.μ k + lam) :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun k ↦
      div_nonneg (M.mu_nonneg k) (by linarith [M.mu_nonneg k]))).mp hofReal_le
  exact htr_le_sum.trans (tsum_div_add_le_kernelComplexity hn M.mu_nonneg M.summable_mu hlam)

/-- Expected OLS-projected nonlinear variance trace bound (`app_proof_thm_random`):
`𝔼[∑ i, (whν_i / (whν_i + λ))^2] ≤ n λ⁻¹ R(λ)^2`. -/
theorem integral_sum_projCompMatrix_eig_sq_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ) {lam : ℝ} (hlam : 0 < lam) :
    let V : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      projCompMatrix (fun i ↦ X i ω) * kernelMatrix H (fun i ↦ X i ω) *
        projCompMatrix (fun i ↦ X i ω)
    have hV_symm : ∀ ω, (V ω).IsSymm := fun ω ↦
      (posSemidef_conj_self (projCompMatrix_posSemidef_and_le_one (fun i ↦ X i ω)).1
        (kernelMatrix_posSemidef H (fun i ↦ X i ω))).isHermitian.isSymm
    Integrable (fun ω ↦ ∑ i : Fin n,
        (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2) P ∧
      ∫ ω, ∑ i : Fin n,
          (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2 ∂P ≤
        (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2 := by
  intro V hV_symm
  have hX_entry : ∀ i j, Measurable (fun ω ↦ designMatrix (fun k ↦ X k ω) i j) :=
    fun i j ↦ measurable_designMatrix_entry hX_meas i j
  have hG_entry : ∀ i j, Measurable
      (fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix (fun k ↦ X k ω)) i j) := fun i j ↦ by
    have heq : (fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix (fun k ↦ X k ω)) i j) =
        fun ω ↦ ∑ k : Fin n, designMatrix (fun l ↦ X l ω) k i *
          designMatrix (fun l ↦ X l ω) k j := by
      ext ω
      rw [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun k _ ↦ (hX_entry k i).mul (hX_entry k j)
  have hP_entry : ∀ i j, Measurable (fun ω ↦ projMatrix (fun k ↦ X k ω) i j) := fun i j ↦ by
    simp_rw [projMatrix_def]
    exact measurable_matrix_mul_entry
      (measurable_matrix_mul_entry hX_entry (measurable_matrix_inv_entry hG_entry))
      (fun a b ↦ hX_entry b a) i j
  have hQ_entry : ∀ i j, Measurable (fun ω ↦ projCompMatrix (fun k ↦ X k ω) i j) :=
    fun i j ↦ measurable_const.sub (hP_entry i j)
  have hK_entry : ∀ i j, Measurable (fun ω ↦ kernelMatrix H (fun k ↦ X k ω) i j) :=
    fun i j ↦ measurable_kernelMatrix_entry M hX_meas i j
  have hV_entry : ∀ i j, Measurable (fun ω ↦ V ω i j) := fun i j ↦
    measurable_matrix_mul_entry (measurable_matrix_mul_entry hQ_entry hK_entry) hQ_entry i j
  have hR_entry : ∀ i j, Measurable (fun ω ↦ (V ω + lam • 1)⁻¹ i j) :=
    measurable_matrix_inv_entry fun i j ↦ (hV_entry i j).add measurable_const
  have hF_entry : ∀ i j, Measurable (fun ω ↦ (V ω * (V ω + lam • 1)⁻¹) i j) :=
    measurable_matrix_mul_entry hV_entry hR_entry
  have hF2_meas : Measurable (fun ω ↦ ((V ω * (V ω + lam • 1)⁻¹) ^ 2).trace) := by
    simp_rw [sq]
    exact measurable_matrix_trace (measurable_matrix_mul_entry hF_entry hF_entry)
  have hV_psd : ∀ ω, (V ω).PosSemidef := fun ω ↦
    posSemidef_conj_self (projCompMatrix_posSemidef_and_le_one (fun i ↦ X i ω)).1
      (kernelMatrix_posSemidef H (fun i ↦ X i ω))
  have heq_fn : (fun ω ↦ ∑ i : Fin n,
      (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2) =
      fun ω ↦ ((V ω * (V ω + lam • 1)⁻¹) ^ 2).trace := by
    ext ω
    exact (trace_mul_add_smul_inv_sq (hV_psd ω) hlam).symm
  have hint : Integrable (fun ω ↦ ∑ i : Fin n,
      (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2) P := by
    refine Integrable.of_mem_Icc (0 : ℝ) (n : ℝ) ?_ (ae_of_all _ fun ω ↦ ?_)
    · rw [heq_fn]; exact hF2_meas.aemeasurable
    · refine ⟨Finset.sum_nonneg fun i _ ↦ sq_nonneg _, ?_⟩
      calc ∑ i : Fin n, (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h0 := sortedEig_nonneg (hV_psd ω) i
            have hle1 : sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            have hnn : 0 ≤ sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam) :=
              div_nonneg h0 (by linarith)
            nlinarith
        _ = (n : ℝ) := by simp
  refine ⟨hint, ?_⟩
  have htr_int := integrable_trace_kernelMatrix_filter (P := P) H M X hX_meas hlam
  have hpw : ∀ ω, ∑ i : Fin n,
      (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2 ≤
      (kernelMatrix H (fun i ↦ X i ω) *
        (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace := fun ω ↦ by
    rw [congrFun heq_fn ω]
    have ⟨hQ_psd, hQ_le1⟩ := projCompMatrix_posSemidef_and_le_one (fun i ↦ X i ω)
    have h1 := sum_div_add_sq_conj_le hQ_psd hQ_le1 (kernelMatrix_posSemidef H (fun i ↦ X i ω)) hlam
    have h2 := trace_mul_add_smul_inv_sq_le_trace_mul_add_smul_inv
      (kernelMatrix_posSemidef H (fun i ↦ X i ω)) hlam
    exact h1.trans h2
  exact (integral_mono hint htr_int hpw).trans
    (integral_trace_kernelMatrix_filter_le H hn M X hX_meas hX_dist hlam)

/-- Expected ridge-projected nonlinear variance trace bound (`app_pf_thm_random_ridge`):
`𝔼[∑ i, (wtν_i / (wtν_i + λ))^2] ≤ n λ⁻¹ R(λ)^2`. -/
theorem integral_sum_ridgeCompMatrix_eig_sq_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ) {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    let Vt : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      ridgeCompMatrix (fun i ↦ X i ω) mu * kernelMatrix H (fun i ↦ X i ω) *
        ridgeCompMatrix (fun i ↦ X i ω) mu
    have hVt_symm : ∀ ω, (Vt ω).IsSymm := fun ω ↦
      (posSemidef_conj_self (ridgeCompMatrix_posSemidef (fun i ↦ X i ω) hn hmu)
        (kernelMatrix_posSemidef H (fun i ↦ X i ω))).isHermitian.isSymm
    Integrable (fun ω ↦ ∑ i : Fin n,
        (sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam)) ^ 2) P ∧
      ∫ ω, ∑ i : Fin n,
          (sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam)) ^ 2 ∂P ≤
        (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2 := by
  intro Vt hVt_symm
  have hX_entry : ∀ i j, Measurable (fun ω ↦ designMatrix (fun k ↦ X k ω) i j) :=
    fun i j ↦ measurable_designMatrix_entry hX_meas i j
  have hG_entry : ∀ i j, Measurable
      (fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix (fun k ↦ X k ω)) i j) := fun i j ↦ by
    have heq : (fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix (fun k ↦ X k ω)) i j) =
        fun ω ↦ ∑ k : Fin n, designMatrix (fun l ↦ X l ω) k i *
          designMatrix (fun l ↦ X l ω) k j := by
      ext ω
      rw [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun k _ ↦ (hX_entry k i).mul (hX_entry k j)
  have hP_entry : ∀ i j, Measurable (fun ω ↦ ridgeProjMatrix (fun k ↦ X k ω) mu i j) :=
    fun i j ↦ by
    simp_rw [ridgeProjMatrix_def]
    exact measurable_matrix_mul_entry
      (measurable_matrix_mul_entry hX_entry
        (measurable_matrix_inv_entry fun a b ↦ (hG_entry a b).add measurable_const))
      (fun a b ↦ hX_entry b a) i j
  have hQ_entry : ∀ i j, Measurable (fun ω ↦ ridgeCompMatrix (fun k ↦ X k ω) mu i j) :=
    fun i j ↦ measurable_const.sub (hP_entry i j)
  have hK_entry : ∀ i j, Measurable (fun ω ↦ kernelMatrix H (fun k ↦ X k ω) i j) :=
    fun i j ↦ measurable_kernelMatrix_entry M hX_meas i j
  have hVt_entry : ∀ i j, Measurable (fun ω ↦ Vt ω i j) :=
    fun i j ↦ measurable_matrix_mul_entry
      (measurable_matrix_mul_entry hQ_entry hK_entry) hQ_entry i j
  have hR_entry : ∀ i j, Measurable (fun ω ↦ (Vt ω + lam • 1)⁻¹ i j) :=
    measurable_matrix_inv_entry fun i j ↦ (hVt_entry i j).add measurable_const
  have hF_entry : ∀ i j, Measurable (fun ω ↦ (Vt ω * (Vt ω + lam • 1)⁻¹) i j) :=
    measurable_matrix_mul_entry hVt_entry hR_entry
  have hF2_meas : Measurable (fun ω ↦ ((Vt ω * (Vt ω + lam • 1)⁻¹) ^ 2).trace) := by
    simp_rw [sq]
    exact measurable_matrix_trace (measurable_matrix_mul_entry hF_entry hF_entry)
  have hVt_psd : ∀ ω, (Vt ω).PosSemidef := fun ω ↦
    posSemidef_conj_self (ridgeCompMatrix_posSemidef (fun i ↦ X i ω) hn hmu)
      (kernelMatrix_posSemidef H (fun i ↦ X i ω))
  have heq_fn : (fun ω ↦ ∑ i : Fin n,
      (sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam)) ^ 2) =
      fun ω ↦ ((Vt ω * (Vt ω + lam • 1)⁻¹) ^ 2).trace := by
    ext ω
    exact (trace_mul_add_smul_inv_sq (hVt_psd ω) hlam).symm
  have hint : Integrable (fun ω ↦ ∑ i : Fin n,
      (sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam)) ^ 2) P := by
    refine Integrable.of_mem_Icc (0 : ℝ) (n : ℝ) ?_ (ae_of_all _ fun ω ↦ ?_)
    · rw [heq_fn]; exact hF2_meas.aemeasurable
    · refine ⟨Finset.sum_nonneg fun i _ ↦ sq_nonneg _, ?_⟩
      calc ∑ i : Fin n, (sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam)) ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h0 := sortedEig_nonneg (hVt_psd ω) i
            have hle1 : sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            have hnn : 0 ≤ sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam) :=
              div_nonneg h0 (by linarith)
            nlinarith
        _ = (n : ℝ) := by simp
  refine ⟨hint, ?_⟩
  have htr_int := integrable_trace_kernelMatrix_filter (P := P) H M X hX_meas hlam
  have hpw : ∀ ω, ∑ i : Fin n,
      (sortedEig (hVt_symm ω) i / (sortedEig (hVt_symm ω) i + lam)) ^ 2 ≤
      (kernelMatrix H (fun i ↦ X i ω) *
        (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace := fun ω ↦ by
    rw [congrFun heq_fn ω]
    have h1 := sum_div_add_sq_conj_le (ridgeCompMatrix_posSemidef (fun i ↦ X i ω) hn hmu)
      (ridgeCompMatrix_le_one (fun i ↦ X i ω) hn hmu)
      (kernelMatrix_posSemidef H (fun i ↦ X i ω)) hlam
    have h2 := trace_mul_add_smul_inv_sq_le_trace_mul_add_smul_inv
      (kernelMatrix_posSemidef H (fun i ↦ X i ω)) hlam
    exact h1.trans h2
  exact (integral_mono hint htr_int hpw).trans
    (integral_trace_kernelMatrix_filter_le H hn M X hX_meas hX_dist hlam)

/-- Expected sample-covariance ridge variance trace bound (`app_pf_thm_random_ridge`):
`𝔼[∑ j, (whτ_j / (whτ_j + μ))^2] ≤ ∑ j, τ_j / (τ_j + μ)`. -/
theorem integral_sum_sampleCov_eig_sq_le (hn : 0 < n) (X : Fin n → Ω → ↥𝒳)
    (hX_meas : ∀ i, Measurable (X i)) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {mu : ℝ} (hmu : 0 < mu) :
    let whSigma : Ω → Matrix (Fin d) (Fin d) ℝ :=
      fun ω ↦ (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))
    have hSigma_symm : ∀ ω, (whSigma ω).IsSymm := fun ω ↦
      ((gramMatrix_posSemidef (designMatrix (fun i ↦ X i ω))).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n))).isHermitian.isSymm
    Integrable (fun ω ↦ ∑ j : Fin d,
        (sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)) ^ 2) P ∧
      ∫ ω, ∑ j : Fin d,
          (sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)) ^ 2 ∂P ≤
        ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
          (sortedEig (popCovMatrix_isSymm hX2) j + mu) := by
  intro whSigma hSigma_symm
  have hX_entry : ∀ i j, Measurable (fun ω ↦ designMatrix (fun k ↦ X k ω) i j) :=
    fun i j ↦ measurable_designMatrix_entry hX_meas i j
  have hS_entry : ∀ j k, Measurable (fun ω ↦ whSigma ω j k) := fun j k ↦ by
    have heq : (fun ω ↦ whSigma ω j k) = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        designMatrix (fun l ↦ X l ω) i j * designMatrix (fun l ↦ X l ω) i k := by
      ext ω
      simp [whSigma, ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ (hX_entry i j).mul (hX_entry i k))
  have hR_entry : ∀ j k, Measurable (fun ω ↦ (whSigma ω + mu • 1)⁻¹ j k) :=
    measurable_matrix_inv_entry fun j k ↦ (hS_entry j k).add measurable_const
  have hF_entry : ∀ j k, Measurable (fun ω ↦ (whSigma ω * (whSigma ω + mu • 1)⁻¹) j k) :=
    measurable_matrix_mul_entry hS_entry hR_entry
  have hF_meas : Measurable (fun ω ↦ traceEffectiveDim mu (whSigma ω)) :=
    measurable_matrix_trace hF_entry
  have hF2_meas : Measurable (fun ω ↦ ((whSigma ω * (whSigma ω + mu • 1)⁻¹) ^ 2).trace) := by
    simp_rw [sq]
    exact measurable_matrix_trace (measurable_matrix_mul_entry hF_entry hF_entry)
  have hS_psd : ∀ ω, (whSigma ω).PosSemidef := fun ω ↦
    (gramMatrix_posSemidef (designMatrix (fun i ↦ X i ω))).smul
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have heq_sq : (fun ω ↦ ∑ j : Fin d,
      (sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)) ^ 2) =
      fun ω ↦ ((whSigma ω * (whSigma ω + mu • 1)⁻¹) ^ 2).trace := by
    ext ω; exact (trace_mul_add_smul_inv_sq (hS_psd ω) hmu).symm
  have heq_tr : (fun ω ↦ traceEffectiveDim mu (whSigma ω)) =
      fun ω ↦ ∑ j : Fin d, sortedEig (hSigma_symm ω) j /
        (sortedEig (hSigma_symm ω) j + mu) := by
    ext ω; exact trace_mul_add_smul_inv (hS_psd ω) hmu
  have hint_sq : Integrable (fun ω ↦ ∑ j : Fin d,
      (sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)) ^ 2) P := by
    refine Integrable.of_mem_Icc (0 : ℝ) (d : ℝ) ?_ (ae_of_all _ fun ω ↦ ?_)
    · rw [heq_sq]; exact hF2_meas.aemeasurable
    · refine ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
      calc ∑ j : Fin d, (sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)) ^ 2
          ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have h0 := sortedEig_nonneg (hS_psd ω) j
            have hle1 : sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            have hnn : 0 ≤ sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu) :=
              div_nonneg h0 (by linarith)
            nlinarith
        _ = (d : ℝ) := by simp
  have hint_tr : Integrable (fun ω ↦ traceEffectiveDim mu (whSigma ω)) P := by
    refine Integrable.of_mem_Icc (0 : ℝ) (d : ℝ) hF_meas.aemeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [congrFun heq_tr ω]
    refine ⟨Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
    · exact div_nonneg (sortedEig_nonneg (hS_psd ω) j) (by linarith [sortedEig_nonneg (hS_psd ω) j])
    · calc ∑ j : Fin d, sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)
          ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [div_le_one (by linarith [sortedEig_nonneg (hS_psd ω) j])]
            linarith
        _ = (d : ℝ) := by simp
  refine ⟨hint_sq, ?_⟩
  have hpw : ∀ ω, ∑ j : Fin d,
      (sortedEig (hSigma_symm ω) j / (sortedEig (hSigma_symm ω) j + mu)) ^ 2 ≤
      traceEffectiveDim mu (whSigma ω) := fun ω ↦ by
    rw [congrFun heq_sq ω, traceEffectiveDim_def]
    exact trace_mul_add_smul_inv_sq_le_trace_mul_add_smul_inv (hS_psd ω) hmu
  exact (integral_mono hint_sq hint_tr hpw).trans
    (integral_traceEffectiveDim_sampleCov_le hn X hX_meas hX_dist hX2 hmu)

end RandomDesignTraceBounds

end Papers.arxiv_2605_11806
