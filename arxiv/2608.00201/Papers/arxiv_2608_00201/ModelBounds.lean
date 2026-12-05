module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2608_00201.Model

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# M2PL Uniform Regularity, Kullback–Leibler Lower Bounds, and Subspace Projection Bounds

This module builds on `Papers.«arxiv-2608.00201».Model` to establish:

1. **Uniform regularity bounds and Loewner equivalence** on compact parameter spaces `Θ` under
   uniform bounds `‖α j‖ ≤ C_α` and `|b j| ≤ C_b`: uniform log-likelihood bounds, score norm and
   Lipschitz bounds, operator-norm and entrywise Fisher-information Lipschitz bounds, positive
   scalar Fisher envelopes `0 < m₁ ≤ m₂ ≤ 1 / 4`, item-information operator-norm bounds, and
   two-sided Loewner equivalence of cumulative Fisher information matrices.
2. **Itemwise Kullback–Leibler divergence and quadratic Fisher lower bounds**:
   `Papers.«arxiv-2608.00201».m2plKL`, `Papers.«arxiv-2608.00201».m2plKL_eq_expectation_sub`,
   `Papers.«arxiv-2608.00201».m2plKL_ge_half_mul_sq`, and
   `Papers.«arxiv-2608.00201».m2plKL_ge_quadratic`.
3. **Subspace projection bounds for finite item pools**:
   `Papers.«arxiv-2608.00201».m2plSpanProjMatrix`,
   `Papers.«arxiv-2608.00201».range_toEuclideanLin_sum_m2plItemInfo_eq_span`, and
   `Papers.«arxiv-2608.00201».exists_finite_pool_subset_proj_bounds`.

## Main declarations

- **Uniform bounds**: `Papers.«arxiv-2608.00201».m2plLogLik_abs_le_of_compact`,
  `Papers.«arxiv-2608.00201».norm_grad_m2plLogLik_le`,
  `Papers.«arxiv-2608.00201».abs_m2plLogLik_sub_le`,
  `Papers.«arxiv-2608.00201».norm_grad_m2plLogLik_sub_le`,
  `Papers.«arxiv-2608.00201».abs_m2plScalarFisher_sub_le`,
  `Papers.«arxiv-2608.00201».abs_m2plItemInfo_sub_apply_le`,
  `Papers.«arxiv-2608.00201».l2_opNorm_vecMulVec_self`,
  `Papers.«arxiv-2608.00201».l2_opNorm_m2plItemInfo`,
  `Papers.«arxiv-2608.00201».l2_opNorm_m2plItemInfo_sub_le`,
  `Papers.«arxiv-2608.00201».exists_m2plScalarFisher_bounds_of_compact`,
  `Papers.«arxiv-2608.00201».m2plCumInfo_loewner_equiv`,
  `Papers.«arxiv-2608.00201».exists_m2pl_uniform_bounds`.
- **KL and projections**: `Papers.«arxiv-2608.00201».m2plKL`,
  `Papers.«arxiv-2608.00201».m2plKL_eq_expectation_sub`,
  `Papers.«arxiv-2608.00201».m2plKL_ge_half_mul_sq`,
  `Papers.«arxiv-2608.00201».m2plKL_ge_quadratic`, `Papers.«arxiv-2608.00201».m2plSpanProjMatrix`,
  `Papers.«arxiv-2608.00201».range_toEuclideanLin_sum_m2plItemInfo_eq_span`,
  `Papers.«arxiv-2608.00201».exists_finite_pool_subset_proj_bounds`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201v1`): `\label{lemma:lemma3}`,
`\label{c:c6b}`, `\label{c:c7a}`, `\label{c:c7b}`, `\label{c:c7b'}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2608_00201


/-! ### 1. Uniform Regularity Bounds and Loewner Equivalence -/

section UniformBounds

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

private lemma abs_sigmoid_sub_sigmoid_le (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have hbound : ∀ x : ℝ, ‖deriv Real.sigmoid x‖ ≤ (1 / 4 : ℝ) := fun x ↦ by
    rw [(Real.hasDerivAt_sigmoid x).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ differentiableAt_sigmoid)
      (fun x _ ↦ hbound x) convex_univ (Set.mem_univ v) (Set.mem_univ u)

private lemma abs_inner_sub_le_of_compact {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : IsCompact Θ)
    {C_α C_b : ℝ} (hα : ∀ j, ‖α j‖ ≤ C_α) (hb : ∀ j, |b j| ≤ C_b) :
    ∃ C_η : ℝ, 0 ≤ C_η ∧ ∀ j, ∀ θ ∈ Θ, |⟪α j, θ⟫_ℝ - b j| ≤ C_η := by
  obtain ⟨R, hR⟩ := hΘ.isBounded.exists_norm_le
  refine ⟨max C_α 0 * max R 0 + max C_b 0, by positivity, fun j θ hθ ↦ ?_⟩
  have hmul : ‖α j‖ * ‖θ‖ ≤ max C_α 0 * max R 0 := mul_le_mul
    ((hα j).trans (le_max_left _ _)) ((hR θ hθ).trans (le_max_left _ _))
    (norm_nonneg θ) (le_max_right _ _)
  exact (abs_sub _ _).trans
    (add_le_add ((abs_real_inner_le_norm (α j) θ).trans hmul) ((hb j).trans (le_max_left _ _)))

/-- Uniform upper bound on `|m2plLogLik α b j θ y|` over a compact set `Θ` whenever
`∀ j, ‖α j‖ ≤ C_α` and `∀ j, |b j| ≤ C_b`. -/
theorem m2plLogLik_abs_le_of_compact {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : IsCompact Θ)
    {C_α C_b : ℝ} (hα : ∀ j, ‖α j‖ ≤ C_α) (hb : ∀ j, |b j| ≤ C_b) :
    ∃ C_ℓ : ℝ, 0 < C_ℓ ∧ ∀ j, ∀ θ ∈ Θ, ∀ y : Bool, |m2plLogLik α b j θ y| ≤ C_ℓ := by
  obtain ⟨C_η, hCη_nn, hη_bdd⟩ := abs_inner_sub_le_of_compact α b hΘ hα hb
  have hlog_pos : 0 < Real.log (1 + Real.exp C_η) := Real.log_pos (by linarith [Real.exp_pos C_η])
  refine ⟨C_η + Real.log (1 + Real.exp C_η), by linarith, fun j θ hθ y ↦ ?_⟩
  have hη := hη_bdd j θ hθ
  have hle_exp : Real.log (1 + Real.exp (⟪α j, θ⟫_ℝ - b j)) ≤ Real.log (1 + Real.exp C_η) := by
    refine Real.log_le_log (by positivity) ?_; gcongr; exact (abs_le.mp hη).2
  rw [abs_of_nonpos (m2plLogLik_nonpos α b j θ y), m2plLogLik_def, neg_sub]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]; linarith
  · simp only [↓reduceIte, one_mul]; linarith [(abs_le.mp hη).1]

open scoped Gradient in
/-- Pointwise norm bound on the gradient of `m2plLogLik`:
`‖∇ (m2plLogLik α b j · y) θ‖ ≤ ‖α j‖`. -/
theorem norm_grad_m2plLogLik_le (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    ‖∇ (fun v ↦ m2plLogLik α b j v y) θ‖ ≤ ‖α j‖ := by
  rw [m2plLogLik_gradient, norm_smul, Real.norm_eq_abs]
  have hcoef : |(if y then (1 : ℝ) else 0) - m2plProb α b j θ| ≤ 1 := by
    have hp0 := m2plProb_pos α b j θ; have hp1 := m2plProb_lt_one α b j θ
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hp0]; exact hp1.le
    · simp only [↓reduceIte, abs_of_pos (sub_pos.mpr hp1)]; linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg (α j))

/-- Global Lipschitz continuity of `θ ↦ m2plLogLik α b j θ y` with modulus `‖α j‖`. -/
theorem abs_m2plLogLik_sub_le (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) (y : Bool) :
    |m2plLogLik α b j θ₁ y - m2plLogLik α b j θ₂ y| ≤ ‖α j‖ * ‖θ₁ - θ₂‖ := by
  have hbound : ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ ι)),
      ‖fderiv ℝ (fun v ↦ m2plLogLik α b j v y) θ‖ ≤ ‖α j‖ := fun θ _ ↦ by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact norm_grad_m2plLogLik_le α b j θ y
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun θ _ ↦ (m2plLogLik_hasGradientAt α b j θ y).differentiableAt) hbound
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)

open scoped Gradient in
/-- Global Lipschitz continuity of `θ ↦ ∇ (m2plLogLik α b j · y) θ` with modulus
`(1 / 4) * ‖α j‖ ^ 2`. -/
theorem norm_grad_m2plLogLik_sub_le (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) (y : Bool) :
    ‖∇ (fun v ↦ m2plLogLik α b j v y) θ₁ - ∇ (fun v ↦ m2plLogLik α b j v y) θ₂‖ ≤
      (1 / 4 : ℝ) * ‖α j‖ ^ 2 * ‖θ₁ - θ₂‖ := by
  rw [m2plLogLik_gradient, m2plLogLik_gradient]
  have hdiff : ((if y then (1 : ℝ) else 0) - m2plProb α b j θ₁) • α j -
        ((if y then (1 : ℝ) else 0) - m2plProb α b j θ₂) • α j =
      (m2plProb α b j θ₂ - m2plProb α b j θ₁) • α j := by rw [← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hlip := abs_sigmoid_sub_sigmoid_le (⟪α j, θ₂⟫_ℝ - b j) (⟪α j, θ₁⟫_ℝ - b j)
  have harg : (⟪α j, θ₂⟫_ℝ - b j) - (⟪α j, θ₁⟫_ℝ - b j) = ⟪α j, θ₂ - θ₁⟫_ℝ := by
    rw [inner_sub_right]; ring
  have hcs : |⟪α j, θ₂ - θ₁⟫_ℝ| ≤ ‖α j‖ * ‖θ₁ - θ₂‖ := by
    rw [norm_sub_rev]; exact abs_real_inner_le_norm (α j) (θ₂ - θ₁)
  calc |m2plProb α b j θ₂ - m2plProb α b j θ₁| * ‖α j‖
      ≤ ((1 / 4 : ℝ) * |⟪α j, θ₂ - θ₁⟫_ℝ|) * ‖α j‖ := by
        gcongr; simpa only [m2plProb_def, harg] using hlip
    _ ≤ ((1 / 4 : ℝ) * (‖α j‖ * ‖θ₁ - θ₂‖)) * ‖α j‖ := by gcongr
    _ = (1 / 4 : ℝ) * ‖α j‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring

/-- Global Lipschitz bound for `m2plScalarFisher α b j`:
`|m2plScalarFisher α b j θ₁ - m2plScalarFisher α b j θ₂| ≤ (1 / 4) * ‖α j‖ * ‖θ₁ - θ₂‖`. -/
theorem abs_m2plScalarFisher_sub_le (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    |m2plScalarFisher α b j θ₁ - m2plScalarFisher α b j θ₂| ≤
      (1 / 4 : ℝ) * ‖α j‖ * ‖θ₁ - θ₂‖ := by
  set p₁ := m2plProb α b j θ₁; set p₂ := m2plProb α b j θ₂
  have hfac : m2plScalarFisher α b j θ₁ - m2plScalarFisher α b j θ₂ =
      (p₁ - p₂) * (1 - (p₁ + p₂)) := by simp only [m2plScalarFisher_def, p₁, p₂]; ring
  have hsum : |1 - (p₁ + p₂)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [m2plProb_pos α b j θ₁, m2plProb_lt_one α b j θ₁,
      m2plProb_pos α b j θ₂, m2plProb_lt_one α b j θ₂]
  have hlip := abs_sigmoid_sub_sigmoid_le (⟪α j, θ₁⟫_ℝ - b j) (⟪α j, θ₂⟫_ℝ - b j)
  have harg : (⟪α j, θ₁⟫_ℝ - b j) - (⟪α j, θ₂⟫_ℝ - b j) = ⟪α j, θ₁ - θ₂⟫_ℝ := by
    rw [inner_sub_right]; ring
  have hcs := abs_real_inner_le_norm (α j) (θ₁ - θ₂)
  rw [hfac, abs_mul]
  calc |p₁ - p₂| * |1 - (p₁ + p₂)| ≤ |p₁ - p₂| * 1 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |p₁ - p₂| := mul_one _
    _ ≤ (1 / 4 : ℝ) * |⟪α j, θ₁ - θ₂⟫_ℝ| := by simpa only [p₁, p₂, m2plProb_def, harg] using hlip
    _ ≤ (1 / 4 : ℝ) * (‖α j‖ * ‖θ₁ - θ₂‖) := by gcongr
    _ = (1 / 4 : ℝ) * ‖α j‖ * ‖θ₁ - θ₂‖ := by ring

/-- Entrywise Lipschitz continuity of `m2plItemInfo α b j`:
`|(m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂) i k| ≤ (1 / 4) * ‖α j‖ ^ 3 * ‖θ₁ - θ₂‖`. -/
theorem abs_m2plItemInfo_sub_apply_le (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) (i k : ι) :
    |(m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂) i k| ≤
      (1 / 4 : ℝ) * ‖α j‖ ^ 3 * ‖θ₁ - θ₂‖ := by
  have hentry : (m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂) i k =
      (m2plScalarFisher α b j θ₁ - m2plScalarFisher α b j θ₂) * (α j i * α j k) := by
    simp only [Matrix.sub_apply, m2plItemInfo_apply]; ring
  have hi : |α j i| ≤ ‖α j‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (α j) i
  have hk : |α j k| ≤ ‖α j‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (α j) k
  rw [hentry, abs_mul, abs_mul]
  calc |m2plScalarFisher α b j θ₁ - m2plScalarFisher α b j θ₂| * (|α j i| * |α j k|)
      ≤ ((1 / 4 : ℝ) * ‖α j‖ * ‖θ₁ - θ₂‖) * (‖α j‖ * ‖α j‖) :=
        mul_le_mul (abs_m2plScalarFisher_sub_le α b j θ₁ θ₂)
          (mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
    _ = (1 / 4 : ℝ) * ‖α j‖ ^ 3 * ‖θ₁ - θ₂‖ := by ring

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Exact `ℓ²` operator norm of the rank-one outer product `Matrix.vecMulVec v.ofLp v.ofLp`. -/
theorem l2_opNorm_vecMulVec_self [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ = ‖v‖ ^ 2 := by
  set T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec v.ofLp v.ofLp)
  have hT_apply : ∀ x : EuclideanSpace ℝ ι, T x = ⟪v, x⟫_ℝ • v := fun x ↦ by
    ext i
    simp only [T, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (sq_nonneg _) fun x ↦ ?_
    rw [hT_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪v, x⟫_ℝ| * ‖v‖ ≤ (‖v‖ * ‖x‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg v)
      _ = ‖v‖ ^ 2 * ‖x‖ := by ring
  · rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hTv : ‖T v‖ = ‖v‖ ^ 2 * ‖v‖ := by
        rw [hT_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
      exact le_of_mul_le_mul_right (hTv ▸ T.le_opNorm v) (norm_pos_iff.mpr hv0)

/-- Exact `ℓ²` operator norm of the rank-one M2PL Fisher information matrix:
`‖m2plItemInfo α b j θ‖ = m2plScalarFisher α b j θ * ‖α j‖ ^ 2`. -/
theorem l2_opNorm_m2plItemInfo [DecidableEq ι] (j : J) (θ : EuclideanSpace ℝ ι) :
    ‖m2plItemInfo α b j θ‖ = m2plScalarFisher α b j θ * ‖α j‖ ^ 2 := by
  rw [m2plItemInfo_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (m2plScalarFisher_nonneg α b j θ), l2_opNorm_vecMulVec_self]

/-- Operator-norm Lipschitz continuity of `θ ↦ m2plItemInfo α b j θ`:
`‖m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂‖ ≤ (1 / 4) * ‖α j‖ ^ 3 * ‖θ₁ - θ₂‖`. -/
theorem l2_opNorm_m2plItemInfo_sub_le [DecidableEq ι] (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    ‖m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂‖ ≤ (1 / 4 : ℝ) * ‖α j‖ ^ 3 * ‖θ₁ - θ₂‖ := by
  rw [m2plItemInfo_def, m2plItemInfo_def, ← sub_smul, norm_smul, Real.norm_eq_abs,
    l2_opNorm_vecMulVec_self]
  calc |m2plScalarFisher α b j θ₁ - m2plScalarFisher α b j θ₂| * ‖α j‖ ^ 2
      ≤ ((1 / 4 : ℝ) * ‖α j‖ * ‖θ₁ - θ₂‖) * ‖α j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_m2plScalarFisher_sub_le α b j θ₁ θ₂) (sq_nonneg _)
    _ = (1 / 4 : ℝ) * ‖α j‖ ^ 3 * ‖θ₁ - θ₂‖ := by ring

end L2OperatorNorm

/-- Uniform strictly positive lower and upper bounds `0 < m₁ ≤ m₂ ≤ 1 / 4` on
`m2plScalarFisher α b j θ` over a compact parameter set `Θ` under uniform bounds `‖α j‖ ≤ C_α`
and `|b j| ≤ C_b`. -/
theorem exists_m2plScalarFisher_bounds_of_compact {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : IsCompact Θ)
    {C_α C_b : ℝ} (hα : ∀ j, ‖α j‖ ≤ C_α) (hb : ∀ j, |b j| ≤ C_b) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ ≤ m₂ ∧ m₂ ≤ 1 / 4 ∧
      ∀ j, ∀ θ ∈ Θ, m₁ ≤ m2plScalarFisher α b j θ ∧ m2plScalarFisher α b j θ ≤ m₂ := by
  obtain ⟨C_η, hCη_nn, hη_bdd⟩ := abs_inner_sub_le_of_compact α b hΘ hα hb
  set m₁ : ℝ := Real.sigmoid (-C_η) ^ 2
  have hm₁_le : m₁ ≤ 1 / 4 := by
    have hsig_le : Real.sigmoid (-C_η) ≤ 1 / 2 := by
      simpa only [Real.sigmoid_zero, one_div] using Real.sigmoid_le (by linarith : -C_η ≤ 0)
    have hsig_nn := Real.sigmoid_nonneg (-C_η); nlinarith
  refine ⟨m₁, 1 / 4, sq_pos_of_pos (Real.sigmoid_pos _), hm₁_le, le_rfl, fun j θ hθ ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := abs_le.mp (hη_bdd j θ hθ)
  have h1 : Real.sigmoid (-C_η) ≤ m2plProb α b j θ := Real.sigmoid_le hlow
  have h2 : Real.sigmoid (-C_η) ≤ 1 - m2plProb α b j θ := by
    rw [Real.sigmoid_neg]; exact sub_le_sub_left (Real.sigmoid_le hup) 1
  refine ⟨?_, m2plScalarFisher_le_quarter α b j θ⟩
  dsimp only [m₁]; rw [m2plScalarFisher_def, sq]
  exact mul_le_mul h1 h2 (Real.sigmoid_nonneg _) (m2plProb_nonneg α b j θ)

/-- Loewner equivalence of cumulative Fisher information matrices across parameter points:
if `m₁ ≤ m2plScalarFisher α b j θ₁, m2plScalarFisher α b j θ₂ ≤ m₂` for all `j`, then
`(m₁ / m₂) • Λ_t(θ₁) ≤ Λ_t(θ₂) ≤ (m₂ / m₁) • Λ_t(θ₁)`. -/
theorem m2plCumInfo_loewner_equiv (seq : ℕ → J) (t : ℕ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (θ₁ θ₂ : EuclideanSpace ℝ ι)
    (h₁ : ∀ j, m2plScalarFisher α b j θ₁ ≤ m₂) (h₂ : ∀ j, m₁ ≤ m2plScalarFisher α b j θ₂)
    (h₁_lo : ∀ j, m₁ ≤ m2plScalarFisher α b j θ₁) (h₂_hi : ∀ j, m2plScalarFisher α b j θ₂ ≤ m₂) :
    (m₁ / m₂) • m2plCumInfo α b seq t θ₁ ≤ m2plCumInfo α b seq t θ₂ ∧
      m2plCumInfo α b seq t θ₂ ≤ (m₂ / m₁) • m2plCumInfo α b seq t θ₁ := by
  rw [Matrix.le_iff, Matrix.le_iff]
  constructor
  · have hdiff : m2plCumInfo α b seq t θ₂ - (m₁ / m₂) • m2plCumInfo α b seq t θ₁ =
        ∑ s ∈ Finset.Icc 1 t,
          (m2plScalarFisher α b (seq s) θ₂ - (m₁ / m₂) * m2plScalarFisher α b (seq s) θ₁) •
            Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp := by
      rw [m2plCumInfo_def, m2plCumInfo_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [m2plItemInfo_def, m2plItemInfo_def, smul_smul, ← sub_smul]
    rw [hdiff]
    refine Matrix.posSemidef_sum _ fun s _ ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
    have hmul : (m₁ / m₂) * m2plScalarFisher α b (seq s) θ₁ ≤ (m₁ / m₂) * m₂ :=
      mul_le_mul_of_nonneg_left (h₁ (seq s)) (div_nonneg hm₁.le hm₂.le)
    rw [div_mul_cancel₀ _ hm₂.ne'] at hmul; linarith [h₂ (seq s)]
  · have hdiff : (m₂ / m₁) • m2plCumInfo α b seq t θ₁ - m2plCumInfo α b seq t θ₂ =
        ∑ s ∈ Finset.Icc 1 t,
          ((m₂ / m₁) * m2plScalarFisher α b (seq s) θ₁ - m2plScalarFisher α b (seq s) θ₂) •
            Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp := by
      rw [m2plCumInfo_def, m2plCumInfo_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [m2plItemInfo_def, m2plItemInfo_def, smul_smul, ← sub_smul]
    rw [hdiff]
    refine Matrix.posSemidef_sum _ fun s _ ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
    have hmul : (m₂ / m₁) * m₁ ≤ (m₂ / m₁) * m2plScalarFisher α b (seq s) θ₁ :=
      mul_le_mul_of_nonneg_left (h₁_lo (seq s)) (div_nonneg hm₂.le hm₁.le)
    rw [div_mul_cancel₀ _ hm₁.ne'] at hmul; linarith [h₂_hi (seq s)]

open scoped Gradient Matrix.Norms.L2Operator in
/-- **Uniform M2PL regularity bounds** on a compact parameter set `Θ` under uniform bounds
`∀ j, ‖α j‖ ≤ C_α` and `∀ j, |b j| ≤ C_b`. -/
theorem exists_m2pl_uniform_bounds [DecidableEq ι] {Θ : Set (EuclideanSpace ℝ ι)}
    (_hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) {C_α C_b : ℝ}
    (hα : ∀ j, ‖α j‖ ≤ C_α) (hb : ∀ j, |b j| ≤ C_b) :
    (∃ C_ℓ : ℝ, 0 < C_ℓ ∧ ∀ j, ∀ θ ∈ Θ, ∀ y : Bool, |m2plLogLik α b j θ y| ≤ C_ℓ) ∧
    (∀ j θ (y : Bool), ‖∇ (fun v ↦ m2plLogLik α b j v y) θ‖ ≤ C_α) ∧
    (∀ j θ₁ θ₂ (y : Bool), |m2plLogLik α b j θ₁ y - m2plLogLik α b j θ₂ y| ≤ C_α * ‖θ₁ - θ₂‖) ∧
    (∃ C_Ψ1 : ℝ, 0 < C_Ψ1 ∧ ∀ j θ₁ θ₂ (y : Bool),
      ‖∇ (fun v ↦ m2plLogLik α b j v y) θ₁ - ∇ (fun v ↦ m2plLogLik α b j v y) θ₂‖ ≤
        C_Ψ1 * ‖θ₁ - θ₂‖) ∧
    (∃ C_Ψ2 : ℝ, 0 < C_Ψ2 ∧ ∀ j θ₁ θ₂,
      ‖m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂‖ ≤ C_Ψ2 * ‖θ₁ - θ₂‖ ∧
        ∀ i k, |(m2plItemInfo α b j θ₁ - m2plItemInfo α b j θ₂) i k| ≤ C_Ψ2 * ‖θ₁ - θ₂‖) ∧
    (∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ ≤ m₂ ∧ m₂ ≤ 1 / 4 ∧
      (∀ j, ∀ θ ∈ Θ, m₁ ≤ m2plScalarFisher α b j θ ∧ m2plScalarFisher α b j θ ≤ m₂) ∧
      (∃ C_op : ℝ, 0 < C_op ∧ ∀ j, ∀ θ ∈ Θ, ‖m2plItemInfo α b j θ‖ ≤ C_op) ∧
      (∀ seq t θ₁ θ₂, θ₁ ∈ Θ → θ₂ ∈ Θ →
        (m₁ / m₂) • m2plCumInfo α b seq t θ₁ ≤ m2plCumInfo α b seq t θ₂ ∧
        m2plCumInfo α b seq t θ₂ ≤ (m₂ / m₁) • m2plCumInfo α b seq t θ₁)) := by
  set C_α₀ : ℝ := max C_α 0
  have hCα₀ : ∀ j, ‖α j‖ ≤ C_α₀ := fun j ↦ (hα j).trans (le_max_left _ _)
  obtain ⟨m₁, m₂, hm₁_pos, hm₁₂, hm₂_q, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ_comp hα hb
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  refine ⟨m2plLogLik_abs_le_of_compact α b hΘ_comp hα hb,
    fun j θ y ↦ (norm_grad_m2plLogLik_le α b j θ y).trans (hα j),
    fun j θ₁ θ₂ y ↦ (abs_m2plLogLik_sub_le α b j θ₁ θ₂ y).trans
      (mul_le_mul_of_nonneg_right (hα j) (norm_nonneg _)),
    ⟨(1 / 4 : ℝ) * C_α₀ ^ 2 + 1, by positivity, fun j θ₁ θ₂ y ↦ ?_⟩,
    ⟨(1 / 4 : ℝ) * C_α₀ ^ 3 + 1, by positivity, fun j θ₁ θ₂ ↦ ?_⟩,
    m₁, m₂, hm₁_pos, hm₁₂, hm₂_q, hm_bounds, ⟨m₂ * C_α₀ ^ 2 + 1, by positivity, fun j θ hθ ↦ ?_⟩,
    fun seq t θ₁ θ₂ hθ₁ hθ₂ ↦ m2plCumInfo_loewner_equiv α b seq t hm₁_pos hm₂_pos θ₁ θ₂
      (fun j ↦ (hm_bounds j θ₁ hθ₁).2) (fun j ↦ (hm_bounds j θ₂ hθ₂).1)
      (fun j ↦ (hm_bounds j θ₁ hθ₁).1) (fun j ↦ (hm_bounds j θ₂ hθ₂).2)⟩
  · have hsq : (1 / 4 : ℝ) * ‖α j‖ ^ 2 ≤ (1 / 4 : ℝ) * C_α₀ ^ 2 + 1 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hCα₀ j) 2]
    exact (norm_grad_m2plLogLik_sub_le α b j θ₁ θ₂ y).trans
      (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  · have hcub : (1 / 4 : ℝ) * ‖α j‖ ^ 3 ≤ (1 / 4 : ℝ) * C_α₀ ^ 3 + 1 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hCα₀ j) 3]
    exact ⟨(l2_opNorm_m2plItemInfo_sub_le α b j θ₁ θ₂).trans
        (mul_le_mul_of_nonneg_right hcub (norm_nonneg _)),
      fun i k ↦ (abs_m2plItemInfo_sub_apply_le α b j θ₁ θ₂ i k).trans
        (mul_le_mul_of_nonneg_right hcub (norm_nonneg _))⟩
  · rw [l2_opNorm_m2plItemInfo]
    linarith [mul_le_mul (hm_bounds j θ hθ).2 (pow_le_pow_left₀ (norm_nonneg _) (hCα₀ j) 2)
      (sq_nonneg _) hm₂_pos.le]

end UniformBounds

/-! ### 2. Kullback–Leibler Divergence and Subspace Projection Bounds -/

section KLAndProjection

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

private lemma continuous_sum_finset_mb {κ E : Type*} [TopologicalSpace E] (s : Finset κ)
    {f : κ → E → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert k t hkt ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert k t, f i x) = fun x ↦ f k x + ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert hkt]
    rw [hadd]
    exact (hf k (Finset.mem_insert_self k t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Itemwise Kullback–Leibler divergence `D_KL(f_{θ₁, j} ‖ f_{θ₂, j})` for item `j`. -/
def m2plKL (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) : ℝ :=
  m2plProb α b j θ₁ * Real.log (m2plProb α b j θ₁ / m2plProb α b j θ₂) +
    (1 - m2plProb α b j θ₁) * Real.log ((1 - m2plProb α b j θ₁) / (1 - m2plProb α b j θ₂))

theorem m2plKL_def (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    m2plKL α b j θ₁ θ₂ = m2plProb α b j θ₁ * Real.log (m2plProb α b j θ₁ / m2plProb α b j θ₂) +
      (1 - m2plProb α b j θ₁) *
        Real.log ((1 - m2plProb α b j θ₁) / (1 - m2plProb α b j θ₂)) := rfl

@[simp, grind =]
theorem m2plKL_self (j : J) (θ : EuclideanSpace ℝ ι) : m2plKL α b j θ θ = 0 := by
  rw [m2plKL_def, div_self (m2plProb_pos α b j θ).ne',
    div_self (one_sub_m2plProb_pos α b j θ).ne', Real.log_one, mul_zero, mul_zero, add_zero]

theorem m2plKL_nonneg (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) : 0 ≤ m2plKL α b j θ₁ θ₂ := by
  set p₁ := m2plProb α b j θ₁; set p₂ := m2plProb α b j θ₂
  have hp₁ := m2plProb_pos α b j θ₁; have hp₂ := m2plProb_pos α b j θ₂
  have hq₁ := one_sub_m2plProb_pos α b j θ₁; have hq₂ := one_sub_m2plProb_pos α b j θ₂
  have h1 : p₁ * Real.log (p₂ / p₁) ≤ p₂ - p₁ := by
    simpa only [mul_sub, mul_div_cancel₀ _ hp₁.ne', mul_one] using
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp₂ hp₁)) hp₁.le
  have h2 : (1 - p₁) * Real.log ((1 - p₂) / (1 - p₁)) ≤ (1 - p₂) - (1 - p₁) := by
    simpa only [mul_sub, mul_div_cancel₀ _ hq₁.ne', mul_one] using
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq₂ hq₁)) hq₁.le
  have hswap : ∀ x y : ℝ, Real.log (x / y) = -Real.log (y / x) := fun x y ↦ by
    rw [← Real.log_inv, inv_div]
  rw [m2plKL_def, hswap p₁ p₂, hswap (1 - p₁) (1 - p₂)]; linarith

/-- Log-likelihood difference expectation formula for `m2plKL`. -/
theorem m2plKL_eq_expectation_sub (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    m2plKL α b j θ₁ θ₂ =
      m2plProb α b j θ₁ * (m2plLogLik α b j θ₁ true - m2plLogLik α b j θ₂ true) +
        (1 - m2plProb α b j θ₁) * (m2plLogLik α b j θ₁ false - m2plLogLik α b j θ₂ false) := by
  have htrue : ∀ θ, Real.log (m2plProb α b j θ) = m2plLogLik α b j θ true := fun θ ↦ by
    rw [← m2plDensity_true α b j θ, log_m2plDensity_eq_m2plLogLik]
  have hfalse : ∀ θ, Real.log (1 - m2plProb α b j θ) = m2plLogLik α b j θ false := fun θ ↦ by
    rw [← m2plDensity_false α b j θ, log_m2plDensity_eq_m2plLogLik]
  rw [m2plKL_def, Real.log_div (m2plProb_pos α b j θ₁).ne' (m2plProb_pos α b j θ₂).ne',
    Real.log_div (one_sub_m2plProb_pos α b j θ₁).ne' (one_sub_m2plProb_pos α b j θ₂).ne',
    htrue θ₁, htrue θ₂, hfalse θ₁, hfalse θ₂]

theorem m2plKL_eq_sub_add_log (j : J) (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    m2plKL α b j θ₁ θ₂ =
      m2plProb α b j θ₁ * ((⟪α j, θ₁⟫_ℝ - b j) - (⟪α j, θ₂⟫_ℝ - b j)) +
        Real.log (1 + Real.exp (⟪α j, θ₂⟫_ℝ - b j)) -
        Real.log (1 + Real.exp (⟪α j, θ₁⟫_ℝ - b j)) := by
  rw [m2plKL_eq_expectation_sub, m2plLogLik_true, m2plLogLik_true, m2plLogLik_false,
    m2plLogLik_false]; ring

/-- Scalar quadratic lower bound on `m2plKL` along a convex set `Θ` where
`m₁ ≤ m2plScalarFisher α b j θ`: `(m₁ / 2) * ⟪α j, θ₂ - θ₁⟫_ℝ ^ 2 ≤ m2plKL α b j θ₁ θ₂`. -/
theorem m2plKL_ge_half_mul_sq (j : J) {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ)
    {θ₁ θ₂ : EuclideanSpace ℝ ι} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) {m₁ : ℝ}
    (hm₁ : ∀ θ ∈ Θ, m₁ ≤ m2plScalarFisher α b j θ) :
    (m₁ / 2) * ⟪α j, θ₂ - θ₁⟫_ℝ ^ 2 ≤ m2plKL α b j θ₁ θ₂ := by
  set η₁ : ℝ := ⟪α j, θ₁⟫_ℝ - b j; set η₂ : ℝ := ⟪α j, θ₂⟫_ℝ - b j; set p₁ : ℝ := Real.sigmoid η₁
  have hη_diff : η₂ - η₁ = ⟪α j, θ₂ - θ₁⟫_ℝ := by dsimp only [η₁, η₂]; rw [inner_sub_right]; ring
  set η : ℝ → ℝ := fun t ↦ η₁ + t * (η₂ - η₁)
  set φ : ℝ → ℝ := fun u ↦ p₁ * (η₁ - u) + Real.log (1 + Real.exp u) - Real.log (1 + Real.exp η₁)
  set ψ : ℝ → ℝ := fun t ↦ φ (η t) - (m₁ / 2) * t ^ 2 * (η₂ - η₁) ^ 2
  set ψ' : ℝ → ℝ := fun t ↦ (η₂ - η₁) * (Real.sigmoid (η t) - p₁) - m₁ * t * (η₂ - η₁) ^ 2
  have hη_deriv : ∀ t : ℝ, HasDerivAt η (η₂ - η₁) t := fun t ↦ by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id t).mul_const (η₂ - η₁)).const_add η₁
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (Real.sigmoid u - p₁) u := fun u ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ p₁ * (η₁ - x)) (-p₁) u := by
      convert ((hasDerivAt_const u η₁).fun_sub (hasDerivAt_id' u)).const_mul p₁ using 1; ring
    exact ((hlin.fun_add (Real.hasDerivAt_log_one_add_exp u)).sub_const
      (Real.log (1 + Real.exp η₁))).congr_deriv (by ring)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 := (hφ_deriv (η t)).comp t (hη_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (m₁ / 2) * s ^ 2 * (η₂ - η₁) ^ 2)
        (m₁ * t * (η₂ - η₁) ^ 2) t :=
      (((by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).const_mul
        (m₁ / 2)).mul_const ((η₂ - η₁) ^ 2)).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by simp only [ψ']; ring)
  have hψ'_deriv : ∀ t : ℝ, HasDerivAt ψ'
      ((η₂ - η₁) ^ 2 * (Real.sigmoid (η t) * (1 - Real.sigmoid (η t)) - m₁)) t := fun t ↦ by
    have h1 := (((Real.hasDerivAt_sigmoid (η t)).comp t (hη_deriv t)).sub_const p₁).const_mul
      (η₂ - η₁)
    have h2 : HasDerivAt (fun s : ℝ ↦ m₁ * s * (η₂ - η₁) ^ 2) (m₁ * (η₂ - η₁) ^ 2) t := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul m₁).mul_const ((η₂ - η₁) ^ 2)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hψ'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
    have hmono : MonotoneOn ψ' (Set.Icc (0 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hψ'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hψ'_deriv t).deriv]
        have hθt := hΘ.add_smul_sub_mem hθ₁ hθ₂ (interior_subset ht)
        have hη_eq : η t = ⟪α j, θ₁ + t • (θ₂ - θ₁)⟫_ℝ - b j := by
          simp only [η, η₁, η₂, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
        have hfish : m₁ ≤ Real.sigmoid (η t) * (1 - Real.sigmoid (η t)) := by
          simpa only [m2plScalarFisher_def, m2plProb_def, hη_eq] using hm₁ _ hθt
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hfish)
    intro t ht; have h0 : ψ' 0 = 0 := by simp [ψ', η, p₁]
    rw [← h0]; exact hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hψ_deriv t).deriv]; exact hψ'_nonneg t (interior_subset ht)
  have h01 := hψ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ, η]
  have hη_end : η 1 = ⟪α j, θ₂⟫_ℝ - b j := by dsimp only [η, η₁, η₂]; ring
  have hψ1 : ψ 1 = m2plKL α b j θ₁ θ₂ - (m₁ / 2) * ⟪α j, θ₂ - θ₁⟫_ℝ ^ 2 := by
    rw [m2plKL_eq_sub_add_log]; dsimp only [ψ, φ]; rw [hη_end, m2plProb_def]
    simp only [p₁, η₁, η₂, one_pow, mul_one, hη_diff]
  rw [hψ0, hψ1] at h01; linarith

/-- Quadratic Fisher-information lower bound on `m2plKL` over convex `Θ` (Condition B.7/B.15):
if `m₁ ≤ m2plScalarFisher α b j θ ≤ m₂` for all `θ ∈ Θ` with `0 < m₂`, then for all
`θ₁, θ₂ ∈ Θ`:
`(m₁ / (2 * m₂)) * ((θ₂ - θ₁).ofLp ⬝ᵥ (m2plItemInfo α b j θ₁ *ᵥ (θ₂ - θ₁).ofLp)) ≤
  m2plKL α b j θ₁ θ₂`. -/
theorem m2plKL_ge_quadratic (j : J) {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ)
    {θ₁ θ₂ : EuclideanSpace ℝ ι} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) {m₁ m₂ : ℝ} (hm₂ : 0 < m₂)
    (hbound : ∀ θ ∈ Θ, m₁ ≤ m2plScalarFisher α b j θ ∧ m2plScalarFisher α b j θ ≤ m₂) :
    (m₁ / (2 * m₂)) * ((θ₂ - θ₁).ofLp ⬝ᵥ (m2plItemInfo α b j θ₁ *ᵥ (θ₂ - θ₁).ofLp)) ≤
      m2plKL α b j θ₁ θ₂ := by
  have hdot : (θ₂ - θ₁).ofLp ⬝ᵥ (α j).ofLp = ⟪α j, θ₂ - θ₁⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_m2plItemInfo_mulVec, hdot]
  by_cases hm₁ : 0 ≤ m₁
  · have hdiv : (m₁ / (2 * m₂)) * m2plScalarFisher α b j θ₁ ≤ m₁ / 2 := by
      calc (m₁ / (2 * m₂)) * m2plScalarFisher α b j θ₁
          ≤ (m₁ / (2 * m₂)) * m₂ := mul_le_mul_of_nonneg_left (hbound θ₁ hθ₁).2 (by positivity)
        _ = m₁ / 2 := by field_simp [hm₂.ne']
    have hscale : (m₁ / (2 * m₂)) * (m2plScalarFisher α b j θ₁ * ⟪α j, θ₂ - θ₁⟫_ℝ ^ 2) ≤
        (m₁ / 2) * ⟪α j, θ₂ - θ₁⟫_ℝ ^ 2 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    exact hscale.trans (m2plKL_ge_half_mul_sq α b j hΘ hθ₁ hθ₂ fun θ hθ ↦ (hbound θ hθ).1)
  · have hnonpos : (m₁ / (2 * m₂)) * (m2plScalarFisher α b j θ₁ * ⟪α j, θ₂ - θ₁⟫_ℝ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm₁)
        (by positivity)) (mul_nonneg (m2plScalarFisher_nonneg α b j θ₁) (sq_nonneg _))
    exact hnonpos.trans (m2plKL_nonneg α b j θ₁ θ₂)

omit b in
/-- Orthogonal projection matrix onto `span {α j | j ∈ Q}` in `Matrix ι ι ℝ`. -/
def m2plSpanProjMatrix [DecidableEq ι] (Q : Finset J) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm
    ((Submodule.span ℝ (α '' (Q : Set J))).starProjection :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)

omit b in
theorem m2plSpanProjMatrix_def [DecidableEq ι] (Q : Finset J) :
    m2plSpanProjMatrix α Q = Matrix.toEuclideanLin.symm
      ((Submodule.span ℝ (α '' (Q : Set J))).starProjection :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := rfl

omit b in
theorem m2plSpanProjMatrix_toEuclideanLin [DecidableEq ι] (Q : Finset J) :
    (m2plSpanProjMatrix α Q).toEuclideanLin =
      ((Submodule.span ℝ (α '' (Q : Set J))).starProjection :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
  Matrix.toEuclideanLin.apply_symm_apply _

omit b in
theorem m2plSpanProjMatrix_isHermitian [DecidableEq ι] (Q : Finset J) :
    (m2plSpanProjMatrix α Q).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, m2plSpanProjMatrix_toEuclideanLin]
  exact fun x y ↦ Submodule.inner_starProjection_left_eq_right _ x y

omit b in
theorem inner_toEuclideanLin_m2plSpanProjMatrix [DecidableEq ι] (Q : Finset J)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (m2plSpanProjMatrix α Q).toEuclideanLin x⟫_ℝ =
      ‖(Submodule.span ℝ (α '' (Q : Set J))).starProjection x‖ ^ 2 := by
  set V := Submodule.span ℝ (α '' (Q : Set J))
  rw [m2plSpanProjMatrix_toEuclideanLin]
  change ⟪x, V.starProjection x⟫_ℝ = ‖V.starProjection x‖ ^ 2
  have h0 : ⟪x - V.starProjection x, V.starProjection x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal V _).mp (V.sub_starProjection_mem_orthogonal x) _
      (Submodule.starProjection_apply_mem V x)
  calc ⟪x, V.starProjection x⟫_ℝ
      = ⟪V.starProjection x + (x - V.starProjection x), V.starProjection x⟫_ℝ := by
        rw [add_sub_cancel]
    _ = ⟪V.starProjection x, V.starProjection x⟫_ℝ := by rw [inner_add_left, h0, add_zero]
    _ = ‖V.starProjection x‖ ^ 2 := real_inner_self_eq_norm_sq _

omit b in
theorem m2plSpanProjMatrix_posSemidef [DecidableEq ι] (Q : Finset J) :
    (m2plSpanProjMatrix α Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨m2plSpanProjMatrix_isHermitian α Q, fun w ↦ ?_⟩
  set x : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have hinner : star w ⬝ᵥ (m2plSpanProjMatrix α Q *ᵥ w) =
      ⟪x, (m2plSpanProjMatrix α Q).toEuclideanLin x⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]; simp [x, star_trivial]
  rw [hinner, inner_toEuclideanLin_m2plSpanProjMatrix]; exact sq_nonneg _

/-- The column range of `∑ j ∈ Q, m2plItemInfo α b j θ` equals `span {α j | j ∈ Q}`,
independent of `θ` (first part of Condition B.8). -/
theorem range_toEuclideanLin_sum_m2plItemInfo_eq_span [DecidableEq ι] (Q : Finset J)
    (θ : EuclideanSpace ℝ ι) :
    LinearMap.range (∑ j ∈ Q, m2plItemInfo α b j θ).toEuclideanLin =
      Submodule.span ℝ (α '' (Q : Set J)) := by
  set V := Submodule.span ℝ (α '' (Q : Set J))
  set A : Matrix ι ι ℝ := ∑ j ∈ Q, m2plItemInfo α b j θ
  have hA_apply : ∀ x : EuclideanSpace ℝ ι, A.toEuclideanLin x =
      ∑ j ∈ Q, (m2plScalarFisher α b j θ * ⟪α j, x⟫_ℝ) • α j := fun x ↦ by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ toEuclideanLin_m2plItemInfo_apply α b j θ x
  have hA_symm : A.toEuclideanLin.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (m2plItemInfo_isHermitian α b j θ).eq
  have hker : LinearMap.ker A.toEuclideanLin = Vᗮ := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    constructor
    · intro hx u hu
      have hquad : ⟪x, A.toEuclideanLin x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
      rw [hA_apply, inner_sum] at hquad
      have hsum_zero : ∑ j ∈ Q, m2plScalarFisher α b j θ * ⟪α j, x⟫_ℝ ^ 2 = 0 := by
        simpa only [real_inner_smul_right, real_inner_comm x, ← pow_two, mul_assoc] using hquad
      have hall : ∀ j ∈ Q, ⟪α j, x⟫_ℝ = 0 := fun j hj ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          mul_nonneg (m2plScalarFisher_nonneg α b k θ) (sq_nonneg _))).mp hsum_zero j hj
        rcases mul_eq_zero.mp hterm with h0 | h0
        · exact absurd h0 (m2plScalarFisher_pos α b j θ).ne'
        · exact sq_eq_zero_iff.mp h0
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨j, hj, rfl⟩; exact hall j hj
    · intro hx; rw [hA_apply]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [hx _ (Submodule.subset_span ⟨j, hj, rfl⟩), mul_zero, zero_smul]
  have hrange : LinearMap.range A.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; rw [Submodule.mem_orthogonal]; intro y hy
      rw [LinearMap.mem_ker] at hy; rw [← hA_symm y x, hy, inner_zero_left]
    · rw [← Submodule.orthogonal_orthogonal (LinearMap.range A.toEuclideanLin)]
      refine Submodule.orthogonal_le fun y hy ↦ ?_
      rw [LinearMap.mem_ker]; rw [Submodule.mem_orthogonal] at hy
      exact inner_self_eq_zero.mp
        (by rw [← hA_symm (A.toEuclideanLin y) y]; exact hy _ ⟨A.toEuclideanLin y, rfl⟩)
  rw [hrange, hker, Submodule.orthogonal_orthogonal]

private lemma matrix_le_iff_inner_toEuclideanLin_le [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : EuclideanSpace ℝ ι, ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ x ↦ ?_, fun hle ↦ ⟨hB.sub hA, fun w ↦ ?_⟩⟩
  · have h := hpos x.ofLp
    have hinner : star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp) = ⟪x, (B - A).toEuclideanLin x⟫_ℝ := by
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]; simp [star_trivial]
    rw [hinner, map_sub, LinearMap.sub_apply, inner_sub_right] at h; linarith
  · set x : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    have hinner : star w ⬝ᵥ ((B - A) *ᵥ w) = ⟪x, (B - A).toEuclideanLin x⟫_ℝ := by
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]; simp [x, star_trivial]
    rw [hinner, map_sub, LinearMap.sub_apply, inner_sub_right]; linarith [hle x]

end KLAndProjection

section ConditionB8

variable {ι : Type*} [Fintype ι]

private lemma exists_pos_rayleigh_of_finset {J : Type*} (α : J → EuclideanSpace ℝ ι)
    (Q : Finset J) :
    ∃ c_Q : ℝ, 0 < c_Q ∧ ∀ x : EuclideanSpace ℝ ι,
      c_Q * ‖(Submodule.span ℝ (α '' (Q : Set J))).starProjection x‖ ^ 2 ≤
        ∑ j ∈ Q, ⟪α j, x⟫_ℝ ^ 2 := by
  classical
  set V := Submodule.span ℝ (α '' (Q : Set J))
  have hproj : ∀ x : EuclideanSpace ℝ ι,
      ∑ j ∈ Q, ⟪α j, x⟫_ℝ ^ 2 = ∑ j ∈ Q, ⟪α j, V.starProjection x⟫_ℝ ^ 2 := fun x ↦
    Finset.sum_congr rfl fun j hj ↦ by
      have hperp : ⟪α j, x - V.starProjection x⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal V _).mp (V.sub_starProjection_mem_orthogonal x) _
          (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [inner_sub_right, sub_eq_zero] at hperp; rw [hperp]
  by_cases hV : V = ⊥
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hmem : V.starProjection x ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) :=
      hV ▸ Submodule.starProjection_apply_mem V x
    rw [(Submodule.mem_bot ℝ).mp hmem, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      have hnu : 0 < ‖(⟨u, hu⟩ : V)‖ := norm_pos_iff.mpr (by simpa [Subtype.ext_iff] using hu0)
      refine ⟨(‖(⟨u, hu⟩ : V)‖⁻¹) • ⟨u, hu⟩, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
    let φ : V → ℝ := fun u ↦ ∑ j ∈ Q, ⟪α j, (u : EuclideanSpace ℝ ι)⟫_ℝ ^ 2
    have hφ_cont : Continuous φ := continuous_sum_finset_mb Q (E := V)
      (f := fun j (u : V) ↦ ⟪α j, (u : EuclideanSpace ℝ ι)⟫_ℝ ^ 2)
      fun j _ ↦ (continuous_const.inner continuous_subtype_val).pow 2
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne
      hφ_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀S
    have hu₀_ne : (u₀ : EuclideanSpace ℝ ι) ≠ 0 := fun h0 ↦ by
      have : u₀ = 0 := Subtype.ext h0; rw [this, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
    have hφ_pos : 0 < φ u₀ := by
      by_contra hle; push Not at hle
      have hφ0 : φ u₀ = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hall : ∀ j ∈ Q, ⟪α j, (u₀ : EuclideanSpace ℝ ι)⟫_ℝ = 0 := fun j hj ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hφ0 j hj)
      have hself : ⟪(u₀ : EuclideanSpace ℝ ι), (u₀ : EuclideanSpace ℝ ι)⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun z _ ↦ ⟪z, (u₀ : EuclideanSpace ℝ ι)⟫_ℝ = 0)
          ?_ (inner_zero_left _) (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
          (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) u₀.2
        rintro _ ⟨j, hj, rfl⟩; exact hall j hj
      exact hu₀_ne (inner_self_eq_zero.mp hself)
    refine ⟨φ u₀, hφ_pos, fun x ↦ ?_⟩
    set xV : V := ⟨V.starProjection x, Submodule.starProjection_apply_mem V x⟩
    rw [hproj x]; change φ u₀ * ‖xV‖ ^ 2 ≤ φ xV
    rcases eq_or_ne xV 0 with hxV0 | hxV_ne
    · simp [hxV0, φ]
    · have hxV_pos : 0 < ‖xV‖ := norm_pos_iff.mpr hxV_ne
      set w : V := (‖xV‖⁻¹) • xV
      have hwS : w ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxV_pos), inv_mul_cancel₀ hxV_pos.ne']
      have hw_min : φ u₀ ≤ φ w := hu₀_min hwS
      have hφw : φ w = ‖xV‖⁻¹ ^ 2 * φ xV := by
        simp only [φ, w, Submodule.coe_smul, real_inner_smul_right, mul_pow, ← Finset.mul_sum]
      rw [hφw] at hw_min
      calc φ u₀ * ‖xV‖ ^ 2 ≤ (‖xV‖⁻¹ ^ 2 * φ xV) * ‖xV‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw_min (sq_nonneg _)
        _ = φ xV := by field_simp [hxV_pos.ne']

/-- **Condition B.8 (`c:c6b`)**: For a finite item pool `α : Fin M → EuclideanSpace ℝ ι` and a
compact parameter space `Θ`, there exist uniform constants `0 < c_lo ≤ c_hi` independent of `Q`
and `θ` such that for all `Q : Finset (Fin M)` and `θ ∈ Θ`,
`c_lo • m2plSpanProjMatrix α Q ≤ ∑ j ∈ Q, m2plItemInfo α b j θ ≤ c_hi • m2plSpanProjMatrix α Q`.
-/
theorem exists_finite_pool_subset_proj_bounds [DecidableEq ι] {M : ℕ}
    (α : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ) {Θ : Set (EuclideanSpace ℝ ι)}
    (hΘ : IsCompact Θ) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ Q : Finset (Fin M), ∀ θ ∈ Θ,
        c_lo • m2plSpanProjMatrix α Q ≤ ∑ j ∈ Q, m2plItemInfo α b j θ ∧
          ∑ j ∈ Q, m2plItemInfo α b j θ ≤ c_hi • m2plSpanProjMatrix α Q := by
  classical
  have hα : ∀ j : Fin M, ‖α j‖ ≤ ∑ k : Fin M, ‖α k‖ := fun j ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ j)
  have hb : ∀ j : Fin M, |b j| ≤ ∑ k : Fin M, |b k| := fun j ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ j)
  obtain ⟨m₁, m₂, hm₁_pos, hm₁₂, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ hα hb
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  choose c_Q hc_Q_pos hc_Q_bound using fun Q : Finset (Fin M) ↦ exists_pos_rayleigh_of_finset α Q
  set c_G_lo : ℝ := Finset.univ.inf' Finset.univ_nonempty c_Q
  have hc_G_lo_pos : 0 < c_G_lo :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun Q _ ↦ hc_Q_pos Q
  set c_G_hi : ℝ := (∑ j : Fin M, ‖α j‖ ^ 2) + 1
  have hc_G_hi_pos : 0 < c_G_hi := by positivity
  set c_lo : ℝ := m₁ * min c_G_lo c_G_hi; set c_hi : ℝ := m₂ * c_G_hi
  refine ⟨c_lo, c_hi, mul_pos hm₁_pos (lt_min hc_G_lo_pos hc_G_hi_pos),
    mul_le_mul hm₁₂ (min_le_right _ _) (lt_min hc_G_lo_pos hc_G_hi_pos).le hm₂_pos.le,
    fun Q θ hθ ↦ ?_⟩
  set V := Submodule.span ℝ (α '' (Q : Set (Fin M)))
  set A : Matrix ι ι ℝ := ∑ j ∈ Q, m2plItemInfo α b j θ
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (m2plItemInfo_isHermitian α b j θ).eq
  have hP_herm := m2plSpanProjMatrix_isHermitian α Q
  have hA_inner : ∀ x : EuclideanSpace ℝ ι,
      ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ j ∈ Q, m2plScalarFisher α b j θ * ⟪α j, x⟫_ℝ ^ 2 := fun x ↦ by
    rw [map_sum, LinearMap.sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_toEuclideanLin_m2plItemInfo α b j θ x
  constructor
  · rw [matrix_le_iff_inner_toEuclideanLin_le (hP_herm.smul (star_trivial c_lo)) hA_herm]
    intro x; rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
      inner_toEuclideanLin_m2plSpanProjMatrix, hA_inner]
    have hc_le : min c_G_lo c_G_hi ≤ c_Q Q :=
      (min_le_left _ _).trans (Finset.inf'_le c_Q (Finset.mem_univ Q))
    calc c_lo * ‖V.starProjection x‖ ^ 2
        = m₁ * (min c_G_lo c_G_hi * ‖V.starProjection x‖ ^ 2) := by ring
      _ ≤ m₁ * (c_Q Q * ‖V.starProjection x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)) hm₁_pos.le
      _ ≤ m₁ * ∑ j ∈ Q, ⟪α j, x⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left (hc_Q_bound Q x) hm₁_pos.le
      _ = ∑ j ∈ Q, m₁ * ⟪α j, x⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Q, m2plScalarFisher α b j θ * ⟪α j, x⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hm_bounds j θ hθ).1 (sq_nonneg _)
  · rw [matrix_le_iff_inner_toEuclideanLin_le hA_herm (hP_herm.smul (star_trivial c_hi))]
    intro x; rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
      inner_toEuclideanLin_m2plSpanProjMatrix, hA_inner]
    have hsub : ∑ j ∈ Q, ‖α j‖ ^ 2 ≤ ∑ j : Fin M, ‖α j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) fun j _ _ ↦ sq_nonneg ‖α j‖
    calc ∑ j ∈ Q, m2plScalarFisher α b j θ * ⟪α j, x⟫_ℝ ^ 2
        ≤ ∑ j ∈ Q, m₂ * ⟪α j, x⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hm_bounds j θ hθ).2 (sq_nonneg _)
      _ = m₂ * ∑ j ∈ Q, ⟪α j, x⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = m₂ * ∑ j ∈ Q, ⟪α j, V.starProjection x⟫_ℝ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hperp : ⟪α j, x - V.starProjection x⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal V _).mp (V.sub_starProjection_mem_orthogonal x) _
              (Submodule.subset_span ⟨j, hj, rfl⟩)
          rw [inner_sub_right, sub_eq_zero] at hperp; rw [hperp]
      _ ≤ m₂ * ∑ j ∈ Q, (‖α j‖ * ‖V.starProjection x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs ⟪α j, V.starProjection x⟫_ℝ]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) hm₂_pos.le
      _ = m₂ * ((∑ j ∈ Q, ‖α j‖ ^ 2) * ‖V.starProjection x‖ ^ 2) := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ m₂ * (c_G_hi * ‖V.starProjection x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
            hm₂_pos.le
      _ = c_hi * ‖V.starProjection x‖ ^ 2 := by ring

end ConditionB8

end Papers.arxiv_2608_00201
