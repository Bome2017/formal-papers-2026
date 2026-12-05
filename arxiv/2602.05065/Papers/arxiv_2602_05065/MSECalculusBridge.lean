module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2602_05065.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.Filter.AtTopBot.Group

/-!
# C² MSE Loss Calculus, Measurability, and Expectation Bridge

This module provides Fréchet derivative, operator norm, Hessian, parameter-derivative
measurability, expected Jacobian Gram matrix, and expectation bridge lemmas for the per-sample
MSE loss `mseLoss` on `EuclideanSpace ℝ`, supporting the general-theory analysis in Xu,
Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model*
(`arXiv:2602.05065v1`). All results are proved under standard Lean axioms.

## Main definitions

- `modelJacobian`: parameter-space Jacobian `J(θ, x)` with `(k, i)` entry `∂_{θ_i} f_k(θ, x)`.
- `expectedGram`: expected Jacobian Gram matrix `𝔼[J Jᵀ]` defined entrywise as a Bochner
  integral.

## Main results

- `fderiv_mseLoss`, `fderiv_mseLoss_single`: first Fréchet derivative of `mseLoss` and coordinate
  expression via `(modelJacobian f θ x')ᵀ *ᵥ (y' - f θ x').ofLp`.
- `norm_sq_continuousLinearMap_euclideanSpace`, `norm_sq_fderiv_mseLoss`: squared operator norm
  formula on `EuclideanSpace ℝ (Fin p)` and `‖∇_θ ℓ(x', y', θ)‖² = ‖Jᵀ (y' - f(θ, x'))‖²`.
- `hessianMatrix_mseLoss`: exact Gauss–Newton minus residual-Hessian decomposition
  `∇²_θ ℓ(x', y', θ) = Jᵀ J - ∑_k (y'_k - f_k) ∇²f_k`. Note that `main.tex:470` prints
  `+ ∑_j [e]_j ∇²f_j` whereas the exact second derivative of `(1/2) ‖y - f‖²` with `e = y - f`
  has `- ∑_k (y_k - f_k) ∇²f_k`.
- `measurable_fderiv_param`, `measurable_modelJacobian`, `measurable_hessianMatrix_coord`:
  measurability of parameter Fréchet derivatives, `modelJacobian`, and coordinate Hessians.
- `expectedGram_posSemidef`, `expectedSharpness_eq_trace_expectedGram`,
  `expectedFluctuation_eq_trace_mul_expectedGram`: positive semidefiniteness of `expectedGram`,
  expected Gauss–Newton sharpness `𝔼[Tr(Jᵀ J)] = Tr(𝔼[J Jᵀ])`, and expected gradient
  fluctuation `𝔼[‖Jᵀ e‖²] = Tr(Σ_ε 𝔼[J Jᵀ])` under independence.
- `integrable_modelJacobian_transpose_mul`, `integrable_hessianMatrix_mseLoss`,
  `expectedHessian_mseLoss_eq`, `expectedSharpness_mseLoss_eq_trace_expectedGram`,
  `expectedSharpness_mseLoss_eq_integral`, `expectedFluctuation_mseLoss_eq_trace_mul_expectedGram`:
  integrability and expectation identities for `mseLoss` under zero-mean label noise independent
  of `x`.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1), Section 3.4 & Theorem 2
  (`main.tex:465-506`).
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

/-- Parameter-space Jacobian matrix `J(θ, x)` with `(k, i)` entry `∂_{θ_i} f_k(θ, x)`. -/
noncomputable def modelJacobian {p d_y : ℕ} {X : Type*}
    (f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y))
    (θ : EuclideanSpace ℝ (Fin p)) (x : X) : Matrix (Fin d_y) (Fin p) ℝ :=
  Matrix.of fun k i ↦ (fderiv ℝ (fun u ↦ f u x) θ (EuclideanSpace.single i 1)) k

lemma modelJacobian_apply {p d_y : ℕ} {X : Type*}
    (f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y))
    (θ : EuclideanSpace ℝ (Fin p)) (x : X) (k : Fin d_y) (i : Fin p) :
    modelJacobian f θ x k i =
      (fderiv ℝ (fun u ↦ f u x) θ (EuclideanSpace.single i 1)) k := by
  rfl

private lemma euclideanSpace_eq_sum_single {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v = ∑ i : Fin p, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change v.ofLp j = (∑ i : Fin p, v i • EuclideanSpace.single i (1 : ℝ)).ofLp j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_euclideanSpace_coord {p d_y : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {x' : X} {θ : EuclideanSpace ℝ (Fin p)}
    (hf : DifferentiableAt ℝ (fun u ↦ f u x') θ) (k : Fin d_y)
    (v : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (fun u ↦ (f u x') k) θ v = (fderiv ℝ (fun u ↦ f u x') θ v) k := by
  have hcomp : HasFDerivAt (fun u ↦ (f u x') k)
      ((EuclideanSpace.proj k).comp (fderiv ℝ (fun u ↦ f u x') θ)) θ :=
    (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).hasFDerivAt.comp θ hf.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]

/-- First Fréchet derivative of per-sample MSE loss `ℓ(x', y', θ) = (1/2) ‖y' - f(θ, x')‖²`. -/
theorem fderiv_mseLoss {p d_y : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {x' : X} (y' : EuclideanSpace ℝ (Fin d_y)) {θ : EuclideanSpace ℝ (Fin p)}
    (v : EuclideanSpace ℝ (Fin p))
    (hf : DifferentiableAt ℝ (fun u ↦ f u x') θ) :
    fderiv ℝ (fun u ↦ mseLoss f x' y' u) θ v =
      - ∑ k : Fin d_y, (y' k - f θ x' k) * (fderiv ℝ (fun u ↦ f u x') θ v) k := by
  have hsub : HasFDerivAt (fun u ↦ y' - f u x')
      ((0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d_y)) -
        fderiv ℝ (fun u ↦ f u x') θ) θ :=
    (hasFDerivAt_const y' θ).fun_sub hf.hasFDerivAt
  have hloss : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖y' - f u x'‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (y' - f θ x')).comp
        ((0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d_y)) -
          fderiv ℝ (fun u ↦ f u x') θ))) θ :=
    hsub.norm_sq.const_mul (1 / 2 : ℝ)
  have hfun : (fun u ↦ mseLoss f x' y' u) = fun u ↦ (1 / 2 : ℝ) * ‖y' - f u x'‖ ^ 2 :=
    funext fun u ↦ mseLoss_def f x' y' u
  rw [hfun, hloss.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.comp_apply,
    zero_sub, neg_apply, innerSL_apply_apply, PiLp.inner_apply, Real.inner_apply,
    PiLp.sub_apply, PiLp.neg_apply, Nat.cast_ofNat, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Coordinate expression of the first derivative of `mseLoss` along the `i`-th basis vector. -/
theorem fderiv_mseLoss_single {p d_y : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {x' : X} (y' : EuclideanSpace ℝ (Fin d_y)) {θ : EuclideanSpace ℝ (Fin p)}
    (i : Fin p) (hf : DifferentiableAt ℝ (fun u ↦ f u x') θ) :
    fderiv ℝ (fun u ↦ mseLoss f x' y' u) θ (EuclideanSpace.single i 1) =
      - ((modelJacobian f θ x')ᵀ *ᵥ (y' - f θ x').ofLp) i := by
  rw [fderiv_mseLoss y' (EuclideanSpace.single i 1) hf]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, modelJacobian_apply,
    WithLp.ofLp_sub, Pi.sub_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Squared operator norm of a real continuous linear functional on `EuclideanSpace ℝ (Fin p)`. -/
theorem norm_sq_continuousLinearMap_euclideanSpace {p : ℕ}
    (φ : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) :
    ‖φ‖ ^ 2 = ∑ i : Fin p, (φ (EuclideanSpace.single i 1)) ^ 2 := by
  let S : ℝ := ∑ i : Fin p, (φ (EuclideanSpace.single i 1)) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle_op : ‖φ‖ ≤ Real.sqrt S := by
    refine φ.opNorm_le_bound (Real.sqrt_nonneg S) fun v ↦ ?_
    have hφv : φ v = ∑ i : Fin p, v i * φ (EuclideanSpace.single i 1) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hcs : (φ v) ^ 2 ≤ (∑ i : Fin p, (v i) ^ 2) * S := by
      rw [hφv]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ v i) (fun i ↦ φ (EuclideanSpace.single i 1))
    rw [← EuclideanSpace.real_norm_sq_eq v] at hcs
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)),
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hS_nonneg, mul_comm S]
    exact hcs
  have hub : ‖φ‖ ^ 2 ≤ S := by
    have hsq := pow_le_pow_left₀ (norm_nonneg φ) hle_op 2
    rwa [Real.sq_sqrt hS_nonneg] at hsq
  have hlb : S ≤ ‖φ‖ ^ 2 := by
    let g : EuclideanSpace ℝ (Fin p) :=
      ∑ i : Fin p, φ (EuclideanSpace.single i 1) • EuclideanSpace.single i 1
    have hg_coord : ∀ i : Fin p, g i = φ (EuclideanSpace.single i 1) := fun i ↦ by
      change (∑ j : Fin p,
        φ (EuclideanSpace.single j 1) • EuclideanSpace.single j (1 : ℝ)).ofLp i = _
      simp [EuclideanSpace.single, Pi.single_apply]
    have hφg : φ g = S := by
      simp only [g, map_sum, map_smul, smul_eq_mul]
      simp_rw [← sq]
      rfl
    have hg_norm : ‖g‖ ^ 2 = S := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [S, hg_coord]
    have h1 : S * S ≤ ‖φ‖ ^ 2 * S := by
      have h2 := pow_le_pow_left₀ (norm_nonneg (φ g)) (φ.le_opNorm g) 2
      rw [Real.norm_eq_abs, sq_abs, hφg, mul_pow, hg_norm] at h2
      rw [← sq]
      exact h2
    by_cases hS0 : S = 0
    · rw [hS0]; exact sq_nonneg ‖φ‖
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      exact le_of_mul_le_mul_right h1 hS_pos
  exact le_antisymm hub hlb

/-- Squared gradient norm of `mseLoss` equals `‖Jᵀ (y' - f(θ, x'))‖²`. -/
theorem norm_sq_fderiv_mseLoss {p d_y : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {x' : X} (y' : EuclideanSpace ℝ (Fin d_y)) {θ : EuclideanSpace ℝ (Fin p)}
    (hf : DifferentiableAt ℝ (fun u ↦ f u x') θ) :
    ‖fderiv ℝ (fun u ↦ mseLoss f x' y' u) θ‖ ^ 2 =
      ((modelJacobian f θ x')ᵀ *ᵥ (y' - f θ x').ofLp) ⬝ᵥ
        ((modelJacobian f θ x')ᵀ *ᵥ (y' - f θ x').ofLp) := by
  rw [norm_sq_continuousLinearMap_euclideanSpace]
  simp_rw [fderiv_mseLoss_single y' _ hf, neg_sq]
  simp only [dotProduct, sq]

/-- Exact Hessian decomposition of `mseLoss`: `∇²ℓ = Jᵀ J - ∑_k (y'_k - f_k) ∇²f_k`
(whereas `main.tex:470` prints `+ ∑_j [e]_j ∇²f_j` for `e = y - f`, the exact second derivative
of `(1/2) ‖y - f‖²` carries `- ∑_k (y_k - f_k) ∇²f_k`). -/
theorem hessianMatrix_mseLoss {p d_y : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {x' : X} (y' : EuclideanSpace ℝ (Fin d_y)) (θ : EuclideanSpace ℝ (Fin p))
    (i j : Fin p) (hf : ContDiff ℝ 2 (fun u ↦ f u x')) :
    hessianMatrix (fun u ↦ mseLoss f x' y' u) θ i j =
      ((modelJacobian f θ x')ᵀ * modelJacobian f θ x') i j -
        ∑ k : Fin d_y,
          (y' k - f θ x' k) * hessianMatrix (fun u ↦ (f u x') k) θ i j := by
  have hf_diff : ∀ u, DifferentiableAt ℝ (fun w ↦ f w x') u :=
    fun u ↦ hf.differentiable (by norm_num) u
  let fk : Fin d_y → EuclideanSpace ℝ (Fin p) → ℝ := fun k u ↦ (f u x') k
  have hfk_c2 : ∀ k, ContDiff ℝ 2 (fk k) := fun k ↦
    (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).contDiff.comp hf
  have hfk_fderiv_diff : ∀ k, Differentiable ℝ (fderiv ℝ (fk k)) := fun k ↦
    ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp (hfk_c2 k)).2.2.differentiable (by norm_num)
  let a : Fin d_y → EuclideanSpace ℝ (Fin p) → ℝ := fun k u ↦ y' k - fk k u
  let b : Fin d_y → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun k u ↦ fderiv ℝ (fk k) u (EuclideanSpace.single i 1)
  have ha : ∀ k, HasFDerivAt (a k) (-fderiv ℝ (fk k) θ) θ := fun k ↦ by
    have hconst := hasFDerivAt_const (y' k) θ (E := EuclideanSpace ℝ (Fin p)) (𝕜 := ℝ)
    have hfk_at := ((hfk_c2 k).differentiable (by norm_num) θ).hasFDerivAt
    simpa [a] using hconst.fun_sub hfk_at
  have hb : ∀ k, DifferentiableAt ℝ (b k) θ := fun k ↦
    (hfk_fderiv_diff k θ).clm_apply (differentiableAt_const _)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin d_y)),
      HasFDerivAt (fun u ↦ a k u * b k u)
        (a k θ • fderiv ℝ (b k) θ + b k θ • (-fderiv ℝ (fk k) θ)) θ := fun k _ ↦
    (ha k).fun_mul (hb k).hasFDerivAt
  have hsum : HasFDerivAt (fun u ↦ - ∑ k : Fin d_y, a k u * b k u)
      (- ∑ k : Fin d_y, (a k θ • fderiv ℝ (b k) θ + b k θ • (-fderiv ℝ (fk k) θ))) θ :=
    (HasFDerivAt.fun_sum hterm).fun_neg
  have hgrad_eq : (fun u ↦ fderiv ℝ (fun w ↦ mseLoss f x' y' w) u (EuclideanSpace.single i 1)) =
      fun u ↦ - ∑ k : Fin d_y, a k u * b k u := by
    ext u
    rw [fderiv_mseLoss y' (EuclideanSpace.single i 1) (hf_diff u)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← fderiv_euclideanSpace_coord (hf_diff u) k]
  rw [hessianMatrix_apply, hgrad_eq, hsum.fderiv]
  simp only [neg_apply, sum_apply, add_apply, smul_apply, smul_eq_mul]
  have hcoord : ∀ k, fderiv ℝ (fk k) θ (EuclideanSpace.single i 1) =
      modelJacobian f θ x' k i := fun k ↦ by
    rw [fderiv_euclideanSpace_coord (hf_diff θ) k, modelJacobian_apply]
  have hcoordj : ∀ k, fderiv ℝ (fk k) θ (EuclideanSpace.single j 1) =
      modelJacobian f θ x' k j := fun k ↦ by
    rw [fderiv_euclideanSpace_coord (hf_diff θ) k, modelJacobian_apply]
  simp only [a, b, hcoord, hcoordj]
  dsimp only [fk]
  simp only [← hessianMatrix_apply]
  have hsummand : ∀ k : Fin d_y,
      - ((y' k - f θ x' k) * hessianMatrix (fun u ↦ (f u x') k) θ i j +
          modelJacobian f θ x' k i * -modelJacobian f θ x' k j) =
        modelJacobian f θ x' k i * modelJacobian f θ x' k j -
          (y' k - f θ x' k) * hessianMatrix (fun u ↦ (f u x') k) θ i j :=
    fun k ↦ by ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hsummand, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.transpose_apply]

/-- Measurability of the Fréchet derivative `x' ↦ fderiv ℝ (fun u ↦ g u x') θ v` via
countable difference quotients. -/
theorem measurable_fderiv_param {E F X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace X]
    {g : E → X → F} (θ v : E)
    (hg_meas : ∀ u, Measurable (fun x' ↦ g u x'))
    (hg_diff : ∀ x', DifferentiableAt ℝ (fun u ↦ g u x') θ) :
    Measurable (fun x' ↦ fderiv ℝ (fun u ↦ g u x') θ v) := by
  let q : ℕ → X → F :=
    fun n x' ↦ ((n : ℝ) + 1) • (g (θ + ((n : ℝ) + 1)⁻¹ • v) x' - g θ x')
  have hq_meas : ∀ n : ℕ, Measurable (q n) := fun n ↦
    ((hg_meas (θ + ((n : ℝ) + 1)⁻¹ • v)).sub (hg_meas θ)).const_smul ((n : ℝ) + 1)
  have hlim : Tendsto q atTop (𝓝 (fun x' ↦ fderiv ℝ (fun u ↦ g u x') θ v)) := by
    rw [tendsto_pi_nhds]
    intro x'
    have hcurve : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (θ + t • v) x')
        (fderiv ℝ (fun u ↦ g u x') θ v) 0 :=
      (hg_diff x').hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)
    have hslope := hcomp.tendsto_slope_zero
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      · exact Filter.Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)
    simpa [q, Function.comp_def, inv_inv] using hslope.comp hseq
  exact measurable_of_tendsto_metrizable hq_meas hlim

/-- Measurability of the parameter-space Jacobian `x' ↦ modelJacobian f θ x'`. -/
theorem measurable_modelJacobian {p d_y : ℕ} {X : Type*} [MeasurableSpace X]
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    (θ : EuclideanSpace ℝ (Fin p))
    (hf_meas : ∀ u, Measurable (fun x' ↦ f u x'))
    (hf_diff : ∀ x', DifferentiableAt ℝ (fun u ↦ f u x') θ) :
    Measurable (fun x' : X ↦ modelJacobian f θ x') := by
  refine Measurable.of_eval_matrix _ fun k i ↦ ?_
  have hcol : Measurable (fun x' ↦ fderiv ℝ (fun u ↦ f u x') θ (EuclideanSpace.single i 1)) :=
    measurable_fderiv_param θ (EuclideanSpace.single i 1) hf_meas hf_diff
  exact (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).continuous.measurable.comp hcol

/-- Measurability of the `(i, j)` Hessian entry of the `k`-th model output coordinate. -/
theorem measurable_hessianMatrix_coord {p d_y : ℕ} {X : Type*} [MeasurableSpace X]
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    (θ : EuclideanSpace ℝ (Fin p)) (k : Fin d_y) (i j : Fin p)
    (hf_meas : ∀ u, Measurable (fun x' ↦ f u x'))
    (hf_smooth : ∀ x', ContDiff ℝ 2 (fun u ↦ f u x')) :
    Measurable (fun x' : X ↦ hessianMatrix (fun u ↦ (f u x') k) θ i j) := by
  have hcoord_c2 : ∀ x', ContDiff ℝ 2 (fun u ↦ (f u x') k) := fun x' ↦
    (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).contDiff.comp (hf_smooth x')
  have h1 : ∀ u, Measurable (fun x' ↦
      fderiv ℝ (fun w ↦ (f w x') k) u (EuclideanSpace.single i 1)) := fun u ↦
    measurable_fderiv_param u (EuclideanSpace.single i 1)
      (fun w ↦ (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).continuous.measurable.comp
        (hf_meas w))
      (fun x' ↦ (hcoord_c2 x').differentiable (by norm_num) u)
  have h2_diff : ∀ x', DifferentiableAt ℝ
      (fun u ↦ fderiv ℝ (fun w ↦ (f w x') k) u (EuclideanSpace.single i 1)) θ := fun x' ↦
    (((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp (hcoord_c2 x')).2.2.differentiable
      (by norm_num) θ).clm_apply (differentiableAt_const _)
  simp_rw [hessianMatrix_apply]
  exact measurable_fderiv_param θ (EuclideanSpace.single j 1) h1 h2_diff

/-- Expected Jacobian Gram matrix `𝔼[J Jᵀ]` defined entrywise as a Bochner integral. -/
noncomputable def expectedGram {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d_y p : ℕ} (J : Ω → Matrix (Fin d_y) (Fin p) ℝ) : Matrix (Fin d_y) (Fin d_y) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (J ω * (J ω)ᵀ) i j ∂μ

lemma expectedGram_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d_y p : ℕ} (J : Ω → Matrix (Fin d_y) (Fin p) ℝ) (i j : Fin d_y) :
    expectedGram μ J i j = ∫ ω, (J ω * (J ω)ᵀ) i j ∂μ := by rfl

/-- The expected Jacobian Gram matrix `𝔼[J Jᵀ]` is positive semidefinite. -/
theorem expectedGram_posSemidef {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d_y p : ℕ} {J : Ω → Matrix (Fin d_y) (Fin p) ℝ}
    (hJ_int : ∀ i j, Integrable (fun ω ↦ (J ω * (J ω)ᵀ) i j) μ) :
    (expectedGram μ J).PosSemidef := by
  have hHerm : (expectedGram μ J).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, expectedGram_apply]
    exact congrArg _ (funext fun ω ↦ by simp [Matrix.mul_apply, mul_comm])
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v ↦ ?_⟩
  have hlin : star v ⬝ᵥ (expectedGram μ J *ᵥ v) =
      ∫ ω, ∑ i : Fin d_y, ∑ j : Fin d_y, v i * ((J ω * (J ω)ᵀ) i j * v j) ∂μ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, expectedGram_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ ((hJ_int i j).mul_const (v j)).const_mul (v i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ ((hJ_int i j).mul_const (v j)).const_mul (v i)]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mul_const]
  rw [hlin]
  refine integral_nonneg fun ω ↦ ?_
  have hsq : ∑ i : Fin d_y, ∑ j : Fin d_y, v i * ((J ω * (J ω)ᵀ) i j * v j) =
      ∑ k : Fin p, (∑ i : Fin d_y, v i * J ω i k) ^ 2 := by
    calc ∑ i : Fin d_y, ∑ j : Fin d_y, v i * ((J ω * (J ω)ᵀ) i j * v j)
        = ∑ i : Fin d_y, ∑ j : Fin d_y, ∑ k : Fin p, v i * (J ω i k * J ω j k * v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin d_y, ∑ k : Fin p, ∑ j : Fin d_y, v i * (J ω i k * J ω j k * v j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin p, ∑ i : Fin d_y, ∑ j : Fin d_y, v i * (J ω i k * J ω j k * v j) :=
          Finset.sum_comm
      _ = ∑ k : Fin p, (∑ i : Fin d_y, v i * J ω i k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expected Gauss–Newton sharpness equals `Tr(𝔼[J Jᵀ])` (eq. 499 of `main.tex`). -/
theorem expectedSharpness_eq_trace_expectedGram {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d_y p : ℕ} {J : Ω → Matrix (Fin d_y) (Fin p) ℝ}
    (hJ_int : ∀ i j, Integrable (fun ω ↦ (J ω * (J ω)ᵀ) i j) μ) :
    ∫ ω, ((J ω)ᵀ * J ω).trace ∂μ = (expectedGram μ J).trace := by
  rw [show (fun ω ↦ ((J ω)ᵀ * J ω).trace) = fun ω ↦ ∑ i : Fin d_y, (J ω * (J ω)ᵀ) i i from
    funext fun ω ↦ by rw [Matrix.trace_mul_comm]; rfl,
    integral_finsetSum _ fun i _ ↦ hJ_int i i]
  rfl

/-- Expected gradient fluctuation `𝔼[‖Jᵀ e‖²]` equals `Tr(Σ_ε 𝔼[J Jᵀ])` when `e` is independent
of `J` with second-moment matrix `Σ_ε` (eq. 503 of `main.tex`). -/
theorem expectedFluctuation_eq_trace_mul_expectedGram {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d_y p : ℕ}
    {J : Ω → Matrix (Fin d_y) (Fin p) ℝ} {e : Ω → Fin d_y → ℝ}
    {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hIndep : IndepFun e J μ)
    (he_int : ∀ i j, Integrable (fun ω ↦ e ω i * e ω j) μ)
    (hJ_int : ∀ i j, Integrable (fun ω ↦ (J ω * (J ω)ᵀ) i j) μ)
    (hCov : ∀ i j, ∫ ω, e ω i * e ω j ∂μ = Seps i j) :
    ∫ ω, ((J ω)ᵀ *ᵥ e ω) ⬝ᵥ ((J ω)ᵀ *ᵥ e ω) ∂μ = (Seps * expectedGram μ J).trace := by
  have hind_ij : ∀ i j : Fin d_y,
      IndepFun (fun ω ↦ e ω i * e ω j) (fun ω ↦ (J ω * (J ω)ᵀ) i j) μ := fun i j ↦ by
    have hm1 : Measurable (fun v : Fin d_y → ℝ ↦ v i * v j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    have hm2 : Measurable (fun A : Matrix (Fin d_y) (Fin p) ℝ ↦ (A * Aᵀ) i j) := by
      rw [show (fun A : Matrix (Fin d_y) (Fin p) ℝ ↦ (A * Aᵀ) i j) =
          fun A ↦ ∑ k : Fin p, A i k * A j k from funext fun A ↦ by simp [Matrix.mul_apply]]
      exact Finset.measurable_sum _ fun k _ ↦
        (measurable_id.eval_matrix (i := i) (j := k)).mul
          (measurable_id.eval_matrix (i := j) (j := k))
    exact hIndep.comp hm1 hm2
  have hint : ∀ i j, Integrable (fun ω ↦ (e ω i * e ω j) * (J ω * (J ω)ᵀ) i j) μ :=
    fun i j ↦ (hind_ij i j).integrable_mul (he_int i j) (hJ_int i j)
  have heq : (fun ω ↦ ((J ω)ᵀ *ᵥ e ω) ⬝ᵥ ((J ω)ᵀ *ᵥ e ω)) =
      fun ω ↦ ∑ i : Fin d_y, ∑ j : Fin d_y, (e ω i * e ω j) * (J ω * (J ω)ᵀ) i j := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    trans ∑ i : Fin d_y, ∑ j : Fin d_y, ∑ k : Fin p, J ω i k * e ω i * (J ω j k * e ω j)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  change ∑ i : Fin d_y, ∫ ω, ∑ j : Fin d_y, (e ω i * e ω j) * (J ω * (J ω)ᵀ) i j ∂μ =
    ∑ i : Fin d_y, ∑ j : Fin d_y, Seps i j * expectedGram μ J j i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hind_ij i j).integral_fun_mul_eq_mul_integral (he_int i j).aestronglyMeasurable
    (hJ_int i j).aestronglyMeasurable, hCov i j, expectedGram_apply,
    show (fun ω ↦ (J ω * (J ω)ᵀ) i j) = fun ω ↦ (J ω * (J ω)ᵀ) j i from
      funext fun ω ↦ by simp [Matrix.mul_apply, mul_comm]]

/-- Entrywise integrability of `J(θ, x)ᵀ J(θ, x)` from integrability of `J(θ, x) J(θ, x)ᵀ`. -/
theorem integrable_modelJacobian_transpose_mul {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) {p d_y : ℕ} {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {θ : EuclideanSpace ℝ (Fin p)} {x : Ω → X}
    (hf_meas : ∀ u, Measurable (fun x' ↦ f u x'))
    (hf_diff : ∀ x', DifferentiableAt ℝ (fun u ↦ f u x') θ) (hx_meas : AEMeasurable x μ)
    (hJ_int : ∀ k l, Integrable (fun ω ↦
      (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) k l) μ) (i j : Fin p) :
    Integrable (fun ω ↦ ((modelJacobian f θ (x ω))ᵀ * modelJacobian f θ (x ω)) i j) μ := by
  have hm : Measurable (fun A : Matrix (Fin d_y) (Fin p) ℝ ↦ (Aᵀ * A) i j) := by
    rw [show (fun A : Matrix (Fin d_y) (Fin p) ℝ ↦ (Aᵀ * A) i j) =
        fun A ↦ ∑ k : Fin d_y, A k i * A k j from
      funext fun A ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]]
    exact Finset.measurable_sum _ fun k _ ↦
      (measurable_id.eval_matrix (i := k) (j := i)).mul
        (measurable_id.eval_matrix (i := k) (j := j))
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun k _ ↦ hJ_int k k)
    ((hm.comp (measurable_modelJacobian θ hf_meas hf_diff)).comp_aemeasurable
      hx_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  set M : Matrix (Fin d_y) (Fin p) ℝ := modelJacobian f θ (x ω)
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  have hdiag : ∀ r : Fin p, (M k r) ^ 2 ≤ ∑ s : Fin p, M k s * Mᵀ s k := fun r ↦ by
    simp_rw [Matrix.transpose_apply, ← sq]
    exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (M k s)) (Finset.mem_univ r)
  have h2 : 2 * |M k i * M k j| ≤ (M k i) ^ 2 + (M k j) ^ 2 := by
    rw [abs_mul, ← mul_assoc, ← sq_abs (M k i), ← sq_abs (M k j)]
    exact two_mul_le_add_sq |M k i| |M k j|
  linarith [hdiag i, hdiag j]

section MSEBridge

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) {p d_y : ℕ}
  {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
  {θ : EuclideanSpace ℝ (Fin p)} {x : Ω → X} {y : Ω → EuclideanSpace ℝ (Fin d_y)}
  (hf_smooth : ∀ x', ContDiff ℝ 2 (fun u ↦ f u x'))
  (hf_meas : ∀ u, Measurable (fun x' ↦ f u x')) (hx_meas : AEMeasurable x μ)
  (hIndep : IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ)
  (he_int1 : ∀ k, Integrable (fun ω ↦ (y ω - f θ (x ω)) k) μ)
  (hJ_int : ∀ k l, Integrable (fun ω ↦
    (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) k l) μ)
  (hH2_int : ∀ k i j, Integrable (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ)

include hf_smooth hf_meas hx_meas hIndep he_int1 hJ_int hH2_int

/-- Integrability of each `(i, j)` entry of the sample MSE loss Hessian `∇²ℓ(x, y, θ)`. -/
theorem integrable_hessianMatrix_mseLoss (i j : Fin p) :
    Integrable (fun ω ↦ hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j) μ := by
  have hgn := integrable_modelJacobian_transpose_mul μ hf_meas
    (fun x' ↦ (hf_smooth x').differentiable (by norm_num) θ) hx_meas hJ_int i j
  have hsum : Integrable (fun ω ↦ ∑ k : Fin d_y, (y ω - f θ (x ω)) k *
      hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ :=
    integrable_finsetSum _ fun k _ ↦ (hIndep.comp (EuclideanSpace.proj (ι := Fin d_y)
      (𝕜 := ℝ) k).continuous.measurable (measurable_hessianMatrix_coord θ k i j hf_meas
      hf_smooth)).integrable_mul (he_int1 k) (hH2_int k i j)
  rw [show (fun ω ↦ hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j) = fun ω ↦
      ((modelJacobian f θ (x ω))ᵀ * modelJacobian f θ (x ω)) i j -
        ∑ k : Fin d_y, (y ω - f θ (x ω)) k * hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j from
      funext fun ω ↦ by rw [hessianMatrix_mseLoss (y ω) θ i j (hf_smooth (x ω))]; rfl]
  exact hgn.sub hsum

/-- Under zero-mean label noise independent of `x`, `𝔼[∇²ℓ(x, y, θ)] = 𝔼[J(θ, x)ᵀ J(θ, x)]`. -/
theorem expectedHessian_mseLoss_eq (hMean : ∀ k, ∫ ω, (y ω - f θ (x ω)) k ∂μ = 0)
    (i j : Fin p) :
    ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ =
      ∫ ω, ((modelJacobian f θ (x ω))ᵀ * modelJacobian f θ (x ω)) i j ∂μ := by
  have hgn := integrable_modelJacobian_transpose_mul μ hf_meas
    (fun x' ↦ (hf_smooth x').differentiable (by norm_num) θ) hx_meas hJ_int i j
  have hind : ∀ k : Fin d_y, IndepFun (fun ω ↦ (y ω - f θ (x ω)) k)
      (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ := fun k ↦ hIndep.comp
    (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).continuous.measurable
    (measurable_hessianMatrix_coord θ k i j hf_meas hf_smooth)
  have hres : ∀ k : Fin d_y, Integrable (fun ω ↦
      (y ω - f θ (x ω)) k * hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ :=
    fun k ↦ (hind k).integrable_mul (he_int1 k) (hH2_int k i j)
  have h0 : ∀ k : Fin d_y, ∫ ω,
      (y ω - f θ (x ω)) k * hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j ∂μ = 0 := fun k ↦ by
    rw [(hind k).integral_fun_mul_eq_mul_integral
      (he_int1 k).aestronglyMeasurable (hH2_int k i j).aestronglyMeasurable, hMean k, zero_mul]
  rw [show (fun ω ↦ hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j) = fun ω ↦
      ((modelJacobian f θ (x ω))ᵀ * modelJacobian f θ (x ω)) i j -
        ∑ k : Fin d_y, (y ω - f θ (x ω)) k * hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j from
      funext fun ω ↦ by rw [hessianMatrix_mseLoss (y ω) θ i j (hf_smooth (x ω))]; rfl,
    integral_sub hgn (integrable_finsetSum _ fun k _ ↦ hres k),
    integral_finsetSum _ fun k _ ↦ hres k]
  simp only [h0, Finset.sum_const_zero, sub_zero]

/-- Expected Hessian-trace sharpness of `mseLoss` equals `Tr(𝔼[J(θ, x) J(θ, x)ᵀ])`. -/
theorem expectedSharpness_mseLoss_eq_trace_expectedGram
    (hMean : ∀ k, ∫ ω, (y ω - f θ (x ω)) k ∂μ = 0) :
    sharpness (Matrix.of fun i j ↦
        ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ) =
      (expectedGram μ (fun ω ↦ modelJacobian f θ (x ω))).trace := by
  rw [sharpness_eq_trace]
  change (∑ i : Fin p, ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i i ∂μ) = _
  rw [Finset.sum_congr rfl fun i _ ↦ expectedHessian_mseLoss_eq μ hf_smooth hf_meas hx_meas
      hIndep he_int1 hJ_int hH2_int hMean i i,
    ← integral_finsetSum _ fun i _ ↦ integrable_modelJacobian_transpose_mul μ hf_meas
      (fun x' ↦ (hf_smooth x').differentiable (by norm_num) θ) hx_meas hJ_int i i]
  exact expectedSharpness_eq_trace_expectedGram μ hJ_int

/-- Expected Hessian matrix trace equals the expectation of the sample Hessian trace sharpness. -/
theorem expectedSharpness_mseLoss_eq_integral :
    sharpness (Matrix.of fun i j ↦
        ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ) =
      ∫ ω, sharpness (hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ) ∂μ := by
  rw [sharpness_eq_trace]
  change (∑ i : Fin p, ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i i ∂μ) = _
  rw [← integral_finsetSum _ fun i _ ↦ integrable_hessianMatrix_mseLoss μ hf_smooth hf_meas
    hx_meas hIndep he_int1 hJ_int hH2_int i i]
  simp_rw [sharpness_eq_trace]
  rfl

end MSEBridge

/-- Expected squared gradient norm of `mseLoss` equals `Tr(Seps 𝔼[J(θ, x) J(θ, x)ᵀ])`. -/
theorem expectedFluctuation_mseLoss_eq_trace_mul_expectedGram {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (μ : Measure Ω) {p d_y : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {θ : EuclideanSpace ℝ (Fin p)} {x : Ω → X} {y : Ω → EuclideanSpace ℝ (Fin d_y)}
    {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hf_diff : ∀ x', DifferentiableAt ℝ (fun u ↦ f u x') θ)
    (hf_meas : ∀ u, Measurable (fun x' ↦ f u x'))
    (hIndep : IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ)
    (he_int2 : ∀ i j, Integrable (fun ω ↦ (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j) μ)
    (hJ_int : ∀ i j, Integrable (fun ω ↦
      (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) i j) μ)
    (hCov : ∀ i j, ∫ ω, (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j ∂μ = Seps i j) :
    ∫ ω, ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2 ∂μ =
      (Seps * expectedGram μ (fun ω ↦ modelJacobian f θ (x ω))).trace := by
  have hIndep_eJ : IndepFun (fun ω ↦ (y ω - f θ (x ω)).ofLp)
      (fun ω ↦ modelJacobian f θ (x ω)) μ :=
    hIndep.comp (measurable_pi_iff.mpr fun k ↦
        (EuclideanSpace.proj (ι := Fin d_y) (𝕜 := ℝ) k).continuous.measurable)
      (measurable_modelJacobian θ hf_meas hf_diff)
  rw [show (fun ω ↦ ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2) =
      fun ω ↦ ((modelJacobian f θ (x ω))ᵀ *ᵥ (y ω - f θ (x ω)).ofLp) ⬝ᵥ
        ((modelJacobian f θ (x ω))ᵀ *ᵥ (y ω - f θ (x ω)).ofLp) from
      funext fun ω ↦ norm_sq_fderiv_mseLoss (y ω) (hf_diff (x ω))]
  exact expectedFluctuation_eq_trace_mul_expectedGram μ hIndep_eJ he_int2 hJ_int hCov

end Papers.arxiv_2602_05065

end
