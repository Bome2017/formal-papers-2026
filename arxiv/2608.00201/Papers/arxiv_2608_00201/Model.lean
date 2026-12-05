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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Multidimensional Two-Parameter Logistic (M2PL) Model and Likelihood Geometry

This module formalizes the multidimensional two-parameter logistic (M2PL) item response model,
Fisher information matrices, maximum likelihood estimation, partitioned mean squared error metrics,
and differential calculus, concavity, uniqueness, and strong-concavity error bounds for the M2PL
log-likelihood.

## Main declarations

- **Model and likelihoods**: `Papers.«arxiv-2608.00201».m2plProb`,
`Papers.«arxiv-2608.00201».m2plDensity`,
  `Papers.«arxiv-2608.00201».m2plLogLik`, `Papers.«arxiv-2608.00201».m2plScalarFisher`,
  `Papers.«arxiv-2608.00201».m2plItemInfo`, `Papers.«arxiv-2608.00201».m2plCumInfo`,
  `Papers.«arxiv-2608.00201».m2plTotalLogLik`, `Papers.«arxiv-2608.00201».m2plAvgLogLik`,
  `Papers.«arxiv-2608.00201».log_m2plDensity_eq_m2plLogLik`.
- **Estimation and metrics**: `Papers.«arxiv-2608.00201».IsM2PLMaxLik`,
`Papers.«arxiv-2608.00201».m2plFinLogLik`,
  `Papers.«arxiv-2608.00201».m2plCanonMLEOfHistory`, `Papers.«arxiv-2608.00201».m2plCanonMLE`,
  `Papers.«arxiv-2608.00201».m2plIntentionalPart`, `Papers.«arxiv-2608.00201».m2plNuisancePart`,
  `Papers.«arxiv-2608.00201».m2plMSEI`, `Papers.«arxiv-2608.00201».m2plMSEN`,
  `Papers.«arxiv-2608.00201».m2plWMSE`.
- **Calculus and concavity**: `Papers.«arxiv-2608.00201».m2plLogLik_hasGradientAt`,
  `Papers.«arxiv-2608.00201».m2plLogLik_hasFDerivAt_grad`,
  `Papers.«arxiv-2608.00201».m2plTotalLogLik_concaveOn`,
  `Papers.«arxiv-2608.00201».m2plTotalLogLik_strictConcaveOn_of_posDef`,
  `Papers.«arxiv-2608.00201».existsUnique_isM2PLMaxLik_of_posDef`,
  `Papers.«arxiv-2608.00201».isM2PLMaxLik_eq_canonMLE_of_posDef`,
  `Papers.«arxiv-2608.00201».m2plTotalLogLik_grad_sub_eq_neg_integral`,
  `Papers.«arxiv-2608.00201».gradient_m2plTotalLogLik_eq_zero_of_isMaxOn_interior`,
  `Papers.«arxiv-2608.00201».m2plTotalLogLik_strongConcave_bound`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201v1`): `\label{sec:problem}`,
`\label{eq:model}`, `\label{sec:methods}`, `\label{e:cumulative_fisher}`, `\label{sub:evaluation}`,
`\label{e:density}`, `\label{e:logdensity}`, `\label{e:logdenstiy_deriv}`,
`\label{e:logdensity_deriv2}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2608_00201


/-! ### 1. M2PL Item Response Model, Fisher Information, and Log-Likelihoods -/

section M2PLDefinitions

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

private lemma continuous_sum_finset {κ E : Type*} [TopologicalSpace E] (s : Finset κ)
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

/-- Response probability `p_j(θ) = Real.sigmoid (⟪α j, θ⟫_ℝ - b j)` for item `j` at `θ`. -/
def m2plProb (j : J) (θ : EuclideanSpace ℝ ι) : ℝ := Real.sigmoid (⟪α j, θ⟫_ℝ - b j)

theorem m2plProb_def (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plProb α b j θ = Real.sigmoid (⟪α j, θ⟫_ℝ - b j) := rfl
theorem m2plProb_pos (j : J) (θ : EuclideanSpace ℝ ι) : 0 < m2plProb α b j θ := Real.sigmoid_pos _
theorem m2plProb_nonneg (j : J) (θ : EuclideanSpace ℝ ι) : 0 ≤ m2plProb α b j θ :=
  Real.sigmoid_nonneg _
theorem m2plProb_lt_one (j : J) (θ : EuclideanSpace ℝ ι) : m2plProb α b j θ < 1 :=
  Real.sigmoid_lt_one _
theorem one_sub_m2plProb_pos (j : J) (θ : EuclideanSpace ℝ ι) : 0 < 1 - m2plProb α b j θ :=
  sub_pos.mpr (m2plProb_lt_one α b j θ)
theorem m2plProb_eq_exp_div (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plProb α b j θ = Real.exp (⟪α j, θ⟫_ℝ - b j) / (1 + Real.exp (⟪α j, θ⟫_ℝ - b j)) := by
  rw [m2plProb_def, Real.sigmoid_def, Real.exp_neg]; field_simp; ring
theorem one_sub_m2plProb_eq_inv (j : J) (θ : EuclideanSpace ℝ ι) :
    1 - m2plProb α b j θ = (1 + Real.exp (⟪α j, θ⟫_ℝ - b j))⁻¹ := by
  rw [m2plProb_def, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]

@[fun_prop]
theorem continuous_m2plProb (j : J) : Continuous (m2plProb α b j) := by
  have heq : m2plProb α b j = fun θ ↦ Real.sigmoid (⟪α j, θ⟫_ℝ - b j) := rfl
  rw [heq]; fun_prop

/-- Bernoulli response probability mass `f_{θ, j}(y)` for binary response `y : Bool`. -/
def m2plDensity (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) : ℝ :=
  if y then m2plProb α b j θ else 1 - m2plProb α b j θ

theorem m2plDensity_def (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    m2plDensity α b j θ y = if y then m2plProb α b j θ else 1 - m2plProb α b j θ := rfl
@[simp, grind =] theorem m2plDensity_true (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plDensity α b j θ true = m2plProb α b j θ := rfl
@[simp, grind =] theorem m2plDensity_false (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plDensity α b j θ false = 1 - m2plProb α b j θ := rfl

theorem m2plDensity_pos (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    0 < m2plDensity α b j θ y := by
  cases y <;> [exact one_sub_m2plProb_pos _ _ _ _; exact m2plProb_pos _ _ _ _]
theorem m2plDensity_lt_one (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    m2plDensity α b j θ y < 1 := by
  cases y <;> [exact sub_lt_self _ (m2plProb_pos _ _ _ _); exact m2plProb_lt_one _ _ _ _]

@[fun_prop]
theorem continuous_m2plDensity (j : J) (y : Bool) : Continuous (fun θ ↦ m2plDensity α b j θ y) := by
  cases y <;> [simp only [m2plDensity_false]; simp only [m2plDensity_true]] <;> fun_prop

/-- Single-item M2PL log-likelihood
`log f_{θ, j}(y) = 1_{y} (⟪α j, θ⟫_ℝ - b j) - log (1 + exp (⟪α j, θ⟫_ℝ - b j))`. -/
def m2plLogLik (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) : ℝ :=
  (if y then (1 : ℝ) else 0) * (⟪α j, θ⟫_ℝ - b j) - Real.log (1 + Real.exp (⟪α j, θ⟫_ℝ - b j))

theorem m2plLogLik_def (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    m2plLogLik α b j θ y = (if y then (1 : ℝ) else 0) * (⟪α j, θ⟫_ℝ - b j) -
      Real.log (1 + Real.exp (⟪α j, θ⟫_ℝ - b j)) := rfl
@[simp, grind =] theorem m2plLogLik_true (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plLogLik α b j θ true = (⟪α j, θ⟫_ℝ - b j) - Real.log (1 + Real.exp (⟪α j, θ⟫_ℝ - b j)) := by
  simp [m2plLogLik_def]
@[simp, grind =] theorem m2plLogLik_false (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plLogLik α b j θ false = -Real.log (1 + Real.exp (⟪α j, θ⟫_ℝ - b j)) := by
  simp [m2plLogLik_def]

/-- Logarithmic density identity: `Real.log (m2plDensity α b j θ y) = m2plLogLik α b j θ y`. -/
@[simp, grind =] theorem log_m2plDensity_eq_m2plLogLik (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    Real.log (m2plDensity α b j θ y) = m2plLogLik α b j θ y := by
  have h1pe : 0 < 1 + Real.exp (⟪α j, θ⟫_ℝ - b j) := by positivity
  cases y
  · rw [m2plDensity_false, one_sub_m2plProb_eq_inv, Real.log_inv, m2plLogLik_false]
  · rw [m2plDensity_true, m2plProb_eq_exp_div, Real.log_div (Real.exp_ne_zero _) h1pe.ne',
      Real.log_exp, m2plLogLik_true]
theorem m2plLogLik_neg (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) : m2plLogLik α b j θ y < 0 := by
  rw [← log_m2plDensity_eq_m2plLogLik]
  exact Real.log_neg (m2plDensity_pos α b j θ y) (m2plDensity_lt_one α b j θ y)
theorem m2plLogLik_nonpos (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) : m2plLogLik α b j θ y ≤ 0 :=
  (m2plLogLik_neg α b j θ y).le
@[fun_prop] theorem continuous_m2plLogLik (j : J) (y : Bool) :
    Continuous (fun θ ↦ m2plLogLik α b j θ y) := by
  have heq : (fun θ ↦ m2plLogLik α b j θ y) = fun θ ↦ (if y then (1 : ℝ) else 0) *
      (⟪α j, θ⟫_ℝ - b j) - Real.log (1 + Real.exp (⟪α j, θ⟫_ℝ - b j)) := rfl
  rw [heq]
  exact (continuous_const.mul ((continuous_const.inner continuous_id).sub continuous_const)).sub
    ((continuous_const.add (Real.continuous_exp.comp
      ((continuous_const.inner continuous_id).sub continuous_const))).log fun θ ↦
        (by positivity : 0 < 1 + Real.exp (⟪α j, θ⟫_ℝ - b j)).ne')

/-- Scalar Fisher information `p_j(θ) * (1 - p_j(θ))` of item `j` at ability `θ`. -/
def m2plScalarFisher (j : J) (θ : EuclideanSpace ℝ ι) : ℝ :=
  m2plProb α b j θ * (1 - m2plProb α b j θ)

theorem m2plScalarFisher_def (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plScalarFisher α b j θ = m2plProb α b j θ * (1 - m2plProb α b j θ) := rfl
theorem m2plScalarFisher_pos (j : J) (θ : EuclideanSpace ℝ ι) : 0 < m2plScalarFisher α b j θ :=
  mul_pos (m2plProb_pos α b j θ) (one_sub_m2plProb_pos α b j θ)
theorem m2plScalarFisher_nonneg (j : J) (θ : EuclideanSpace ℝ ι) : 0 ≤ m2plScalarFisher α b j θ :=
  (m2plScalarFisher_pos α b j θ).le
theorem m2plScalarFisher_le_quarter (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plScalarFisher α b j θ ≤ 1 / 4 := by
  rw [m2plScalarFisher_def]; nlinarith [sq_nonneg (m2plProb α b j θ - 1 / 2)]

@[fun_prop] theorem continuous_m2plScalarFisher (j : J) : Continuous (m2plScalarFisher α b j) := by
  have heq : m2plScalarFisher α b j = fun θ ↦ m2plProb α b j θ * (1 - m2plProb α b j θ) := rfl
  rw [heq]; fun_prop

/-- Fisher information matrix `I_j(θ) = p_j(θ)(1 - p_j(θ)) α_j α_jᵀ` of item `j` at `θ`. -/
def m2plItemInfo (j : J) (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  m2plScalarFisher α b j θ • Matrix.vecMulVec (α j).ofLp (α j).ofLp

theorem m2plItemInfo_def (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plItemInfo α b j θ = m2plScalarFisher α b j θ • Matrix.vecMulVec (α j).ofLp (α j).ofLp := rfl
@[simp, grind =] theorem m2plItemInfo_apply (j : J) (θ : EuclideanSpace ℝ ι) (i k : ι) :
    m2plItemInfo α b j θ i k = m2plScalarFisher α b j θ * (α j i * α j k) := rfl
theorem m2plItemInfo_isHermitian (j : J) (θ : EuclideanSpace ℝ ι) :
    (m2plItemInfo α b j θ).IsHermitian := by ext i k; simp [m2plItemInfo_apply, mul_comm]
theorem m2plItemInfo_posSemidef (j : J) (θ : EuclideanSpace ℝ ι) :
    (m2plItemInfo α b j θ).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star (α j).ofLp).smul (m2plScalarFisher_nonneg α b j θ)
theorem toEuclideanLin_m2plItemInfo_apply [DecidableEq ι] (j : J) (θ v : EuclideanSpace ℝ ι) :
    (m2plItemInfo α b j θ).toEuclideanLin v = (m2plScalarFisher α b j θ * ⟪α j, v⟫_ℝ) • α j := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    m2plItemInfo_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem dotProduct_m2plItemInfo_mulVec (j : J) (θ : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    v ⬝ᵥ (m2plItemInfo α b j θ *ᵥ v) = m2plScalarFisher α b j θ * (v ⬝ᵥ (α j).ofLp) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, m2plItemInfo_apply, Finset.mul_sum, Finset.sum_mul, pow_two]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
theorem inner_toEuclideanLin_m2plItemInfo [DecidableEq ι] (j : J) (θ v : EuclideanSpace ℝ ι) :
    ⟪v, (m2plItemInfo α b j θ).toEuclideanLin v⟫_ℝ = m2plScalarFisher α b j θ * ⟪α j, v⟫_ℝ ^ 2 := by
  rw [toEuclideanLin_m2plItemInfo_apply, real_inner_smul_right, real_inner_comm v (α j), pow_two]
  ring
@[fun_prop] theorem continuous_m2plItemInfo (j : J) : Continuous (m2plItemInfo α b j) :=
  (continuous_m2plScalarFisher α b j).smul continuous_const

/-- Cumulative Fisher information matrix `Λ_t(θ) = ∑_{s=1}^t I_{j_s}(θ)`. -/
def m2plCumInfo (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ∑ s ∈ Finset.Icc 1 t, m2plItemInfo α b (seq s) θ

theorem m2plCumInfo_def (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    m2plCumInfo α b seq t θ = ∑ s ∈ Finset.Icc 1 t, m2plItemInfo α b (seq s) θ := rfl
@[simp, grind =] theorem m2plCumInfo_zero (seq : ℕ → J) (θ : EuclideanSpace ℝ ι) :
    m2plCumInfo α b seq 0 θ = 0 := by simp [m2plCumInfo_def]

theorem m2plCumInfo_succ (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    m2plCumInfo α b seq (t + 1) θ =
      m2plCumInfo α b seq t θ + m2plItemInfo α b (seq (t + 1)) θ := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [m2plCumInfo_def, hIcc, Finset.sum_insert (by simp), add_comm, m2plCumInfo_def]

theorem m2plCumInfo_isHermitian (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    (m2plCumInfo α b seq t θ).IsHermitian := by
  rw [m2plCumInfo_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (m2plItemInfo_isHermitian α b (seq s) θ).eq
theorem m2plCumInfo_posSemidef (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    (m2plCumInfo α b seq t θ).PosSemidef :=
  Matrix.posSemidef_sum _ fun s _ ↦ m2plItemInfo_posSemidef α b (seq s) θ
theorem inner_toEuclideanLin_m2plCumInfo [DecidableEq ι] (seq : ℕ → J) (t : ℕ)
    (θ v : EuclideanSpace ℝ ι) :
    ⟪v, (m2plCumInfo α b seq t θ).toEuclideanLin v⟫_ℝ =
      ∑ s ∈ Finset.Icc 1 t, m2plScalarFisher α b (seq s) θ * ⟪α (seq s), v⟫_ℝ ^ 2 := by
  rw [m2plCumInfo_def, map_sum, LinearMap.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun s _ ↦ inner_toEuclideanLin_m2plItemInfo α b (seq s) θ v

@[fun_prop]
theorem continuous_m2plCumInfo (seq : ℕ → J) (t : ℕ) : Continuous (m2plCumInfo α b seq t) :=
  continuous_matrix fun i k ↦ by
    have hcont : Continuous (fun θ ↦ ∑ s ∈ Finset.Icc 1 t, m2plItemInfo α b (seq s) θ i k) :=
      continuous_sum_finset (Finset.Icc 1 t) fun s _ ↦
        (continuous_apply_apply i k).comp (continuous_m2plItemInfo α b (seq s))
    simpa only [m2plCumInfo_def, Matrix.sum_apply] using hcont

/-- Positive definiteness of `m2plCumInfo α b seq t θ` is independent of `θ` and holds iff
`{α (seq s) | s ∈ Icc 1 t}` spans `EuclideanSpace ℝ ι`. -/
theorem m2plCumInfo_posDef_iff_span (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    (m2plCumInfo α b seq t θ).PosDef ↔
      Submodule.span ℝ (α '' (seq '' (Finset.Icc 1 t : Set ℕ))) = ⊤ := by
  classical
  have hinner : ∀ v : EuclideanSpace ℝ ι, v.ofLp ⬝ᵥ (m2plCumInfo α b seq t θ *ᵥ v.ofLp) =
      ∑ s ∈ Finset.Icc 1 t, m2plScalarFisher α b (seq s) θ * ⟪α (seq s), v⟫_ℝ ^ 2 := fun v ↦ by
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
    exact inner_toEuclideanLin_m2plCumInfo α b seq t θ v
  have horth : (∀ v : EuclideanSpace ℝ ι, (∀ s ∈ Finset.Icc 1 t, ⟪α (seq s), v⟫_ℝ = 0) → v = 0) ↔
      Submodule.span ℝ (α '' (seq '' (Finset.Icc 1 t : Set ℕ))) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    refine ⟨fun h v hv ↦ h v fun s hs ↦
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨seq s, ⟨s, hs, rfl⟩, rfl⟩),
      fun h v hv ↦ h v ?_⟩
    rw [Submodule.mem_orthogonal]; rintro _ hw
    refine Submodule.span_induction ?_ (inner_zero_left v)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact hv s hs
  rw [← horth, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun h ↦ ⟨m2plCumInfo_isHermitian α b seq t θ, fun {w} hw ↦ ?_⟩⟩
  · by_contra hv0
    have hgt := hpos (fun h0 ↦ hv0 (WithLp.ofLp_injective 2 h0))
    simp only [star_trivial, hinner] at hgt
    have hz : ∑ s ∈ Finset.Icc 1 t, m2plScalarFisher α b (seq s) θ * ⟪α (seq s), v⟫_ℝ ^ 2 = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [hv s hs]
    linarith
  · set v : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    obtain ⟨s₀, hs₀, hne⟩ : ∃ s ∈ Finset.Icc 1 t, ⟪α (seq s), v⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (congrArg WithLp.ofLp (h v hall))
    have hsum_le := Finset.single_le_sum (f := fun s ↦ m2plScalarFisher α b (seq s) θ *
      ⟪α (seq s), v⟫_ℝ ^ 2) (fun s _ ↦ mul_nonneg (m2plScalarFisher_nonneg α b (seq s) θ)
        (sq_nonneg _)) hs₀
    simpa only [star_trivial, hinner] using lt_of_lt_of_le
      (mul_pos (m2plScalarFisher_pos α b (seq s₀) θ) (sq_pos_of_ne_zero hne)) hsum_le

/-- Positive definiteness of `m2plCumInfo` at one point transfers to all parameters `θ`. -/
theorem m2plCumInfo_posDef_of_posDef {α : J → EuclideanSpace ℝ ι} {b : J → ℝ} {seq : ℕ → J}
    {t : ℕ} {θ₀ : EuclideanSpace ℝ ι} (hpos : (m2plCumInfo α b seq t θ₀).PosDef)
    (θ : EuclideanSpace ℝ ι) : (m2plCumInfo α b seq t θ).PosDef :=
  (m2plCumInfo_posDef_iff_span α b seq t θ).mpr ((m2plCumInfo_posDef_iff_span α b seq t θ₀).mp hpos)

/-- Total M2PL log-likelihood `L_t(θ) = ∑_{s=1}^t log f_{θ, j_s}(Y_s)`. -/
def m2plTotalLogLik (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, m2plLogLik α b (seq s) θ (resp s)
theorem m2plTotalLogLik_def (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    m2plTotalLogLik α b seq resp t θ =
      ∑ s ∈ Finset.Icc 1 t, m2plLogLik α b (seq s) θ (resp s) := rfl
@[simp, grind =] theorem m2plTotalLogLik_zero (seq : ℕ → J) (resp : ℕ → Bool)
    (θ : EuclideanSpace ℝ ι) : m2plTotalLogLik α b seq resp 0 θ = 0 := by simp [m2plTotalLogLik_def]
theorem m2plTotalLogLik_congr {seq₁ seq₂ : ℕ → J} {resp₁ resp₂ : ℕ → Bool} {t : ℕ}
    (h : ∀ s ∈ Finset.Icc 1 t, seq₁ s = seq₂ s ∧ resp₁ s = resp₂ s) (θ : EuclideanSpace ℝ ι) :
    m2plTotalLogLik α b seq₁ resp₁ t θ = m2plTotalLogLik α b seq₂ resp₂ t θ :=
  Finset.sum_congr rfl fun s hs ↦ by rw [(h s hs).1, (h s hs).2]
@[fun_prop] theorem continuous_m2plTotalLogLik (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    Continuous (m2plTotalLogLik α b seq resp t) :=
  continuous_sum_finset (Finset.Icc 1 t) fun s _ ↦ continuous_m2plLogLik α b (seq s) (resp s)

/-- Average M2PL log-likelihood `(t : ℝ)⁻¹ * L_t(θ)`. Equals `0` when `t = 0`. -/
def m2plAvgLogLik (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  (t : ℝ)⁻¹ * m2plTotalLogLik α b seq resp t θ
theorem m2plAvgLogLik_def (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    m2plAvgLogLik α b seq resp t θ = (t : ℝ)⁻¹ * m2plTotalLogLik α b seq resp t θ := rfl
@[simp, grind =] theorem m2plAvgLogLik_zero (seq : ℕ → J) (resp : ℕ → Bool)
    (θ : EuclideanSpace ℝ ι) : m2plAvgLogLik α b seq resp 0 θ = 0 := by simp [m2plAvgLogLik_def]
@[fun_prop] theorem continuous_m2plAvgLogLik (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    Continuous (m2plAvgLogLik α b seq resp t) :=
  continuous_const.mul (continuous_m2plTotalLogLik α b seq resp t)
theorem isMaxOn_m2plAvgLogLik_iff (Θ : Set (EuclideanSpace ℝ ι)) (seq : ℕ → J)
    (resp : ℕ → Bool) {t : ℕ} (ht : 0 < t) (θ : EuclideanSpace ℝ ι) :
    IsMaxOn (m2plAvgLogLik α b seq resp t) Θ θ ↔ IsMaxOn (m2plTotalLogLik α b seq resp t) Θ θ := by
  have ht_pos : (0 : ℝ) < (t : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr ht)
  simp only [isMaxOn_iff, m2plAvgLogLik_def, mul_le_mul_iff_right₀ ht_pos]

end M2PLDefinitions

/-! ### 2. Maximum Likelihood Estimators and Partitioned Evaluation Metrics -/

section MLEAndMetrics

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

/-- Predicate characterizing an M2PL maximum likelihood estimator `θ_hat ∈ Θ` maximizing
`m2plTotalLogLik α b seq resp t` over `Θ`. -/
def IsM2PLMaxLik (Θ : Set (EuclideanSpace ℝ ι)) (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ_hat : EuclideanSpace ℝ ι) : Prop :=
  θ_hat ∈ Θ ∧ IsMaxOn (m2plTotalLogLik α b seq resp t) Θ θ_hat

theorem isM2PLMaxLik_def (Θ : Set (EuclideanSpace ℝ ι)) (seq : ℕ → J) (resp : ℕ → Bool)
    (t : ℕ) (θ_hat : EuclideanSpace ℝ ι) :
    IsM2PLMaxLik α b Θ seq resp t θ_hat ↔
      θ_hat ∈ Θ ∧ IsMaxOn (m2plTotalLogLik α b seq resp t) Θ θ_hat := Iff.rfl
@[simp, grind =] theorem isM2PLMaxLik_iff (Θ : Set (EuclideanSpace ℝ ι)) (seq : ℕ → J)
    (resp : ℕ → Bool) (t : ℕ) (θ_hat : EuclideanSpace ℝ ι) :
    IsM2PLMaxLik α b Θ seq resp t θ_hat ↔
      θ_hat ∈ Θ ∧ IsMaxOn (m2plTotalLogLik α b seq resp t) Θ θ_hat := Iff.rfl

/-- Finite-history M2PL log-likelihood indexed by `hist : Fin t → J × Bool`. -/
def m2plFinLogLik (t : ℕ) (hist : Fin t → J × Bool) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ s : Fin t, m2plLogLik α b (hist s).1 θ (hist s).2

theorem m2plFinLogLik_def (t : ℕ) (hist : Fin t → J × Bool) (θ : EuclideanSpace ℝ ι) :
    m2plFinLogLik α b t hist θ = ∑ s : Fin t, m2plLogLik α b (hist s).1 θ (hist s).2 := rfl

theorem m2plFinLogLik_eq_m2plTotalLogLik (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    m2plFinLogLik α b t (fun s : Fin t ↦ (seq (s.1 + 1), resp (s.1 + 1))) θ =
      m2plTotalLogLik α b seq resp t θ := by
  rw [m2plFinLogLik_def, m2plTotalLogLik_def]
  refine Finset.sum_bij (fun (s : Fin t) _ ↦ (s : ℕ) + 1)
    (fun s _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, s.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) ?_ (fun _ _ ↦ rfl)
  intro k hk; simp only [Finset.mem_Icc] at hk
  exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hk.1⟩

@[fun_prop]
theorem continuous_m2plFinLogLik (t : ℕ) (hist : Fin t → J × Bool) :
    Continuous (m2plFinLogLik α b t hist) := by
  have heq : m2plFinLogLik α b t hist =
      fun θ ↦ ∑ s : Fin t, m2plLogLik α b (hist s).1 θ (hist s).2 := rfl
  rw [heq]; fun_prop

section CanonMLE
variable (Θ : Set (EuclideanSpace ℝ ι)) (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)

/-- Canonical deterministic maximizer on nonempty compact `Θ` chosen purely from `hist`. -/
def m2plCanonMLEOfHistory (t : ℕ) (hist : Fin t → J × Bool) : EuclideanSpace ℝ ι :=
  Classical.choose (hΘ_comp.exists_isMaxOn hΘ_ne (continuous_m2plFinLogLik α b t hist).continuousOn)

theorem m2plCanonMLEOfHistory_mem (t : ℕ) (hist : Fin t → J × Bool) :
    m2plCanonMLEOfHistory α b Θ hΘ_ne hΘ_comp t hist ∈ Θ :=
  (Classical.choose_spec
    (hΘ_comp.exists_isMaxOn hΘ_ne (continuous_m2plFinLogLik α b t hist).continuousOn)).1
theorem m2plCanonMLEOfHistory_isMaxOn (t : ℕ) (hist : Fin t → J × Bool) :
    IsMaxOn (m2plFinLogLik α b t hist) Θ (m2plCanonMLEOfHistory α b Θ hΘ_ne hΘ_comp t hist) :=
  (Classical.choose_spec
    (hΘ_comp.exists_isMaxOn hΘ_ne (continuous_m2plFinLogLik α b t hist).continuousOn)).2
theorem measurable_m2plCanonMLEOfHistory [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] [MeasurableSpace (EuclideanSpace ℝ ι)] (t : ℕ) :
    Measurable (m2plCanonMLEOfHistory α b Θ hΘ_ne hΘ_comp t) := measurable_of_countable _

/-- Canonical M2PL MLE at step `t` on nonempty compact `Θ`, factored through
`m2plCanonMLEOfHistory` so that it depends measurably solely on the history up to `t`. -/
def m2plCanonMLE (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) : EuclideanSpace ℝ ι :=
  m2plCanonMLEOfHistory α b Θ hΘ_ne hΘ_comp t (fun s : Fin t ↦ (seq (s.1 + 1), resp (s.1 + 1)))

theorem m2plCanonMLE_def (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq resp t = m2plCanonMLEOfHistory α b Θ hΘ_ne hΘ_comp t
      (fun s : Fin t ↦ (seq (s.1 + 1), resp (s.1 + 1))) := rfl
theorem m2plCanonMLE_mem (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq resp t ∈ Θ :=
  m2plCanonMLEOfHistory_mem α b Θ hΘ_ne hΘ_comp t _
theorem m2plCanonMLE_isMaxOn (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    IsMaxOn (m2plTotalLogLik α b seq resp t) Θ
      (m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq resp t) := fun θ hθ ↦ by
  rw [m2plCanonMLE_def]
  simpa only [Set.mem_ofPred_eq, m2plFinLogLik_eq_m2plTotalLogLik] using
    m2plCanonMLEOfHistory_isMaxOn α b Θ hΘ_ne hΘ_comp t
      (fun s : Fin t ↦ (seq (s.1 + 1), resp (s.1 + 1))) hθ
theorem isM2PLMaxLik_m2plCanonMLE (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    IsM2PLMaxLik α b Θ seq resp t (m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq resp t) :=
  ⟨m2plCanonMLE_mem α b Θ hΘ_ne hΘ_comp seq resp t,
    m2plCanonMLE_isMaxOn α b Θ hΘ_ne hΘ_comp seq resp t⟩
theorem m2plCanonMLE_congr {seq₁ seq₂ : ℕ → J} {resp₁ resp₂ : ℕ → Bool} {t : ℕ}
    (h : ∀ s ∈ Finset.Icc 1 t, seq₁ s = seq₂ s ∧ resp₁ s = resp₂ s) :
    m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq₁ resp₁ t =
      m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq₂ resp₂ t := by
  have hhist : (fun s : Fin t ↦ (seq₁ (s.1 + 1), resp₁ (s.1 + 1))) =
      fun s : Fin t ↦ (seq₂ (s.1 + 1), resp₂ (s.1 + 1)) := by
    ext s
    · exact (h (s.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, s.isLt⟩)).1
    · exact (h (s.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, s.isLt⟩)).2
  rw [m2plCanonMLE_def, m2plCanonMLE_def, hhist]
theorem measurable_m2plCanonMLE {Ω : Type*} (m : MeasurableSpace Ω) [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace (EuclideanSpace ℝ ι)]
    (seq : ℕ → Ω → J) (resp : ℕ → Ω → Bool) (t : ℕ)
    (hseq : ∀ s ∈ Finset.Icc 1 t, Measurable[m] (seq s))
    (hresp : ∀ s ∈ Finset.Icc 1 t, Measurable[m] (resp s)) :
    Measurable[m] (fun ω ↦ m2plCanonMLE α b Θ hΘ_ne hΘ_comp (seq · ω) (resp · ω) t) := by
  refine (measurable_m2plCanonMLEOfHistory α b Θ hΘ_ne hΘ_comp t).comp
    (measurable_pi_iff.mpr fun s ↦ ?_)
  have hs : s.1 + 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, s.isLt⟩
  exact (hseq _ hs).prodMk (hresp _ hs)

end CanonMLE

end MLEAndMetrics

section EvaluationMetrics

section CoordParts
variable {d_I d_N : ℕ}

/-- Intentional coordinate projection `θ ↦ θ_I` on `EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)`. -/
def m2plIntentionalPart (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : EuclideanSpace ℝ (Fin d_I) :=
  WithLp.toLp 2 (fun i : Fin d_I ↦ θ (Sum.inl i))

theorem m2plIntentionalPart_def (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plIntentionalPart θ = WithLp.toLp 2 (fun i : Fin d_I ↦ θ (Sum.inl i)) := rfl
@[simp, grind =] theorem m2plIntentionalPart_apply (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (i : Fin d_I) : m2plIntentionalPart θ i = θ (Sum.inl i) := rfl

/-- Nuisance coordinate projection `θ ↦ θ_N` on `EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)`. -/
def m2plNuisancePart (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : EuclideanSpace ℝ (Fin d_N) :=
  WithLp.toLp 2 (fun k : Fin d_N ↦ θ (Sum.inr k))

theorem m2plNuisancePart_def (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plNuisancePart θ = WithLp.toLp 2 (fun k : Fin d_N ↦ θ (Sum.inr k)) := rfl
@[simp, grind =] theorem m2plNuisancePart_apply (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (k : Fin d_N) : m2plNuisancePart θ k = θ (Sum.inr k) := rfl

theorem norm_sq_eq_m2plIntentionalPart_add_nuisancePart
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    ‖θ‖ ^ 2 = ‖m2plIntentionalPart θ‖ ^ 2 + ‖m2plNuisancePart θ‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, m2plIntentionalPart_apply,
    m2plNuisancePart_apply]

end CoordParts

section MSEMetrics
variable {Ω : Type*} [MeasurableSpace Ω] {d_I d_N : ℕ} (P : Measure Ω)

/-- Mean squared error of the intentional dimensions: `E[‖θ_hat_I - θ_star_I‖^2]`. -/
def m2plMSEI (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : ℝ :=
  ∫ ω, ‖m2plIntentionalPart (θ_hat ω - θ_star)‖ ^ 2 ∂P

theorem m2plMSEI_def (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plMSEI P θ_hat θ_star = ∫ ω, ‖m2plIntentionalPart (θ_hat ω - θ_star)‖ ^ 2 ∂P := rfl
theorem m2plMSEI_nonneg (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : 0 ≤ m2plMSEI P θ_hat θ_star :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Mean squared error of the nuisance dimensions: `E[‖θ_hat_N - θ_star_N‖^2]`. -/
def m2plMSEN (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : ℝ :=
  ∫ ω, ‖m2plNuisancePart (θ_hat ω - θ_star)‖ ^ 2 ∂P

theorem m2plMSEN_def (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plMSEN P θ_hat θ_star = ∫ ω, ‖m2plNuisancePart (θ_hat ω - θ_star)‖ ^ 2 ∂P := rfl
theorem m2plMSEN_nonneg (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : 0 ≤ m2plMSEN P θ_hat θ_star :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Weighted mean squared error `WMSE_δ(θ_hat) = MSE_I(θ_hat) + δ * MSE_N(θ_hat)`. -/
def m2plWMSE (δ : ℝ) (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : ℝ :=
  m2plMSEI P θ_hat θ_star + δ * m2plMSEN P θ_hat θ_star

theorem m2plWMSE_def (δ : ℝ) (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plWMSE P δ θ_hat θ_star = m2plMSEI P θ_hat θ_star + δ * m2plMSEN P θ_hat θ_star := rfl
theorem m2plWMSE_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : 0 ≤ m2plWMSE P δ θ_hat θ_star :=
  add_nonneg (m2plMSEI_nonneg P θ_hat θ_star) (mul_nonneg hδ (m2plMSEN_nonneg P θ_hat θ_star))

theorem m2plWMSE_one_eq (θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hI : Integrable (fun ω ↦ ‖m2plIntentionalPart (θ_hat ω - θ_star)‖ ^ 2) P)
    (hN : Integrable (fun ω ↦ ‖m2plNuisancePart (θ_hat ω - θ_star)‖ ^ 2) P) :
    m2plWMSE P 1 θ_hat θ_star = ∫ ω, ‖θ_hat ω - θ_star‖ ^ 2 ∂P := by
  rw [m2plWMSE_def, one_mul, m2plMSEI_def, m2plMSEN_def, ← integral_add hI hN]
  exact integral_congr_ae (.of_forall fun ω ↦
    (norm_sq_eq_m2plIntentionalPart_add_nuisancePart (θ_hat ω - θ_star)).symm)

end MSEMetrics

end EvaluationMetrics

/-! ### 3. Differential Calculus, Concavity, Uniqueness, and Strong Concavity Bounds -/

section LineConcavity

private lemma concaveOn_of_line_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {Θ : Set E} (hΘ : Convex ℝ Θ)
    (hline : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ ↦ f (θ₁ + u • (θ₂ - θ₁)))) :
    ConcaveOn ℝ Θ f := by
  refine ⟨hΘ, fun θ₁ hθ₁ θ₂ hθ₂ a b₁ ha hb hab ↦ ?_⟩
  have hmid := (hline θ₁ hθ₁ θ₂ hθ₂).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb hab
  have ha1 : a = 1 - b₁ := by linarith
  have hcombo : a • θ₁ + b₁ • θ₂ = θ₁ + (a • (0 : ℝ) + b₁ • (1 : ℝ)) • (θ₂ - θ₁) := by
    rw [ha1]; simp only [smul_eq_mul, mul_zero, zero_add, mul_one]; module
  simpa only [zero_smul, add_zero, one_smul, add_sub_cancel, hcombo] using hmid

end LineConcavity

section CalculusAndConcavity

open scoped Gradient

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

private lemma hasGradientAt_inner_sub_const (a θ : EuclideanSpace ℝ ι) (d : ℝ) :
    HasGradientAt (fun v : EuclideanSpace ℝ ι ↦ ⟪a, v⟫_ℝ - d) a θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((innerSL ℝ a).hasFDerivAt.sub (hasFDerivAt_const d θ)).congr_fderiv (by ext v; simp)

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' θ : E}
    (hf : HasGradientAt f f' θ) (hg : HasGradientAt g g' θ) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.fun_add hg

/-- Exact Hilbert-space gradient of the single-item M2PL log-likelihood:
`∇ (m2plLogLik α b j · y) θ = ((if y then 1 else 0) - m2plProb α b j θ) • α j`. -/
theorem m2plLogLik_hasGradientAt (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    HasGradientAt (fun v ↦ m2plLogLik α b j v y)
      (((if y then (1 : ℝ) else 0) - m2plProb α b j θ) • α j) θ := by
  set yv : ℝ := if y then (1 : ℝ) else 0
  have hscalar : HasDerivAt (fun η : ℝ ↦ yv * η - Real.log (1 + Real.exp η))
      (yv - Real.sigmoid (⟪α j, θ⟫_ℝ - b j)) (⟪α j, θ⟫_ℝ - b j) :=
    ((hasDerivAt_id' (⟪α j, θ⟫_ℝ - b j)).const_mul yv |>.congr_deriv (by ring)).sub
      (Real.hasDerivAt_log_one_add_exp _)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hscalar.comp_hasFDerivAt θ
    (hasGradientAt_inner_sub_const (α j) θ (b j)).hasFDerivAt).congr_fderiv ?_
  ext v; simp [m2plProb_def]

theorem m2plLogLik_gradient (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    ∇ (fun v ↦ m2plLogLik α b j v y) θ =
      ((if y then (1 : ℝ) else 0) - m2plProb α b j θ) • α j :=
  (m2plLogLik_hasGradientAt α b j θ y).gradient

theorem m2plTotalLogLik_hasGradientAt (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (m2plTotalLogLik α b seq resp t) (∑ s ∈ Finset.Icc 1 t,
      ((if resp s then (1 : ℝ) else 0) - m2plProb α b (seq s) θ) • α (seq s)) θ := by
  classical
  have heq : m2plTotalLogLik α b seq resp t =
      fun v ↦ ∑ s ∈ Finset.Icc 1 t, m2plLogLik α b (seq s) v (resp s) := rfl
  rw [heq]
  induction Finset.Icc 1 t using Finset.induction with
  | empty =>
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) θ
  | insert s S hs ih =>
    simpa only [Finset.sum_insert hs] using
      hasGradientAt_add_fun (m2plLogLik_hasGradientAt α b (seq s) θ (resp s)) ih
theorem m2plTotalLogLik_gradient (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    ∇ (m2plTotalLogLik α b seq resp t) θ = ∑ s ∈ Finset.Icc 1 t,
      ((if resp s then (1 : ℝ) else 0) - m2plProb α b (seq s) θ) • α (seq s) :=
  (m2plTotalLogLik_hasGradientAt α b seq resp t θ).gradient
theorem m2plAvgLogLik_hasGradientAt (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (m2plAvgLogLik α b seq resp t) ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
      ((if resp s then (1 : ℝ) else 0) - m2plProb α b (seq s) θ) • α (seq s)) θ := by
  have h := m2plTotalLogLik_hasGradientAt α b seq resp t θ
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢; rw [map_smul]; exact h.const_smul (t : ℝ)⁻¹
theorem m2plAvgLogLik_gradient (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    ∇ (m2plAvgLogLik α b seq resp t) θ = (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
      ((if resp s then (1 : ℝ) else 0) - m2plProb α b (seq s) θ) • α (seq s) :=
  (m2plAvgLogLik_hasGradientAt α b seq resp t θ).gradient

/-- Hessian derivative of the single-item M2PL log-likelihood gradient:
`HasFDerivAt (∇ (m2plLogLik α b j · y)) (-(m2plItemInfo α b j θ).toEuclideanCLM) θ`. -/
theorem m2plLogLik_hasFDerivAt_grad [DecidableEq ι] (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    HasFDerivAt (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j w y) v)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b j θ))) θ := by
  have heq : (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j w y) v) =
      fun v ↦ ((if y then (1 : ℝ) else 0) - Real.sigmoid (⟪α j, v⟫_ℝ - b j)) • α j :=
    funext fun v ↦ m2plLogLik_gradient α b j v y
  rw [heq]
  have hlin := (hasGradientAt_inner_sub_const (α j) θ (b j)).hasFDerivAt
  have hsig : HasDerivAt (fun η : ℝ ↦ (if y then (1 : ℝ) else 0) - Real.sigmoid η)
      (-(Real.sigmoid (⟪α j, θ⟫_ℝ - b j) * (1 - Real.sigmoid (⟪α j, θ⟫_ℝ - b j))))
      (⟪α j, θ⟫_ℝ - b j) := (Real.hasDerivAt_sigmoid _).const_sub _
  refine ((hsig.comp_hasFDerivAt θ hlin).smul_const (α j)).congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, neg_apply, Matrix.toEuclideanCLM_apply,
    toEuclideanLin_m2plItemInfo_apply, m2plScalarFisher_def, m2plProb_def, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem m2plTotalLogLik_hasFDerivAt_grad [DecidableEq ι] (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (∇ (m2plTotalLogLik α b seq resp t))
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plCumInfo α b seq t θ))) θ := by
  have heq : ∇ (m2plTotalLogLik α b seq resp t) =
      fun v ↦ ∑ s ∈ Finset.Icc 1 t, ∇ (fun w ↦ m2plLogLik α b (seq s) w (resp s)) v := by
    ext v i; simp [m2plTotalLogLik_gradient, m2plLogLik_gradient]
  rw [heq]
  exact (HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.Icc 1 t) ↦
    m2plLogLik_hasFDerivAt_grad α b (seq s) θ (resp s)).congr_fderiv
    (by simp [m2plCumInfo_def, map_sum])
theorem m2plAvgLogLik_hasFDerivAt_grad [DecidableEq ι] (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (∇ (m2plAvgLogLik α b seq resp t))
      (-((t : ℝ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plCumInfo α b seq t θ))) θ := by
  have heq : ∇ (m2plAvgLogLik α b seq resp t) =
      fun v ↦ (t : ℝ)⁻¹ • ∇ (m2plTotalLogLik α b seq resp t) v := by
    ext v i; simp [m2plAvgLogLik_gradient, m2plTotalLogLik_gradient]
  rw [heq]
  exact ((m2plTotalLogLik_hasFDerivAt_grad α b seq resp t θ).const_smul (t : ℝ)⁻¹).congr_fderiv
    (by simp)
private lemma m2plTotalLogLik_line_hasDerivAt (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    (θ₀ v : EuclideanSpace ℝ ι) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ m2plTotalLogLik α b seq resp t (θ₀ + s • v))
      ⟪∇ (m2plTotalLogLik α b seq resp t) (θ₀ + u • v), v⟫_ℝ u := by
  have hline : HasDerivAt (fun s : ℝ ↦ θ₀ + s • v) v u := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const v).const_add θ₀
  have hf := (m2plTotalLogLik_hasGradientAt α b seq resp t (θ₀ + u • v)).differentiableAt
    |>.hasGradientAt.hasFDerivAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf.comp_hasDerivAt u hline
private lemma m2plTotalLogLik_line_hasDerivAt_deriv [DecidableEq ι] (seq : ℕ → J) (resp : ℕ → Bool)
    (t : ℕ) (θ₀ v : EuclideanSpace ℝ ι) (u : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ m2plTotalLogLik α b seq resp t (θ₀ + s • v)))
      (-⟪v, (m2plCumInfo α b seq t (θ₀ + u • v)).toEuclideanLin v⟫_ℝ) u := by
  have heq : deriv (fun s : ℝ ↦ m2plTotalLogLik α b seq resp t (θ₀ + s • v)) =
      fun s ↦ ⟪v, ∇ (m2plTotalLogLik α b seq resp t) (θ₀ + s • v)⟫_ℝ := funext fun s ↦ by
    rw [(m2plTotalLogLik_line_hasDerivAt α b seq resp t θ₀ v s).deriv, real_inner_comm]
  rw [heq]
  have hline : HasDerivAt (fun s : ℝ ↦ θ₀ + s • v) v u := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const v).const_add θ₀
  have hgrad := (m2plTotalLogLik_hasFDerivAt_grad α b seq resp t (θ₀ + u • v)).comp_hasDerivAt u
    hline
  simpa only [Function.comp_def, innerSL_apply_apply, neg_apply, Matrix.toEuclideanCLM_apply,
    inner_neg_right] using (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u hgrad

/-- The total M2PL log-likelihood is concave on any convex set `Θ`. -/
theorem m2plTotalLogLik_concaveOn {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ) (seq : ℕ → J)
    (resp : ℕ → Bool) (t : ℕ) : ConcaveOn ℝ Θ (m2plTotalLogLik α b seq resp t) := by
  classical
  refine concaveOn_of_line_Icc hΘ fun θ₁ _ θ₂ _ ↦ concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun u ↦ ⟪∇ (m2plTotalLogLik α b seq resp t) (θ₁ + u • (θ₂ - θ₁)), θ₂ - θ₁⟫_ℝ)
    (f'' := fun u ↦ -⟪θ₂ - θ₁,
      (m2plCumInfo α b seq t (θ₁ + u • (θ₂ - θ₁))).toEuclideanLin (θ₂ - θ₁)⟫_ℝ)
    (convex_Icc 0 1) ((continuous_m2plTotalLogLik α b seq resp t).comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun u _ ↦ (m2plTotalLogLik_line_hasDerivAt α b seq resp t θ₁ (θ₂ - θ₁) u).hasDerivWithinAt)
    (fun u _ ↦ ((m2plTotalLogLik_line_hasDerivAt_deriv α b seq resp t θ₁
        (θ₂ - θ₁) u).hasDerivWithinAt).congr
      (fun s _ ↦ (m2plTotalLogLik_line_hasDerivAt α b seq resp t θ₁ (θ₂ - θ₁) s).deriv.symm)
      ((m2plTotalLogLik_line_hasDerivAt α b seq resp t θ₁ (θ₂ - θ₁) u).deriv.symm))
    fun u _ ↦ by
      rw [inner_toEuclideanLin_m2plCumInfo]
      linarith [Finset.sum_nonneg (s := Finset.Icc 1 t) fun s _ ↦ mul_nonneg
        (m2plScalarFisher_nonneg α b (seq s) (θ₁ + u • (θ₂ - θ₁)))
        (sq_nonneg ⟪α (seq s), θ₂ - θ₁⟫_ℝ)]

/-- The average M2PL log-likelihood is concave on any convex set `Θ`. -/
theorem m2plAvgLogLik_concaveOn {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ) (seq : ℕ → J)
    (resp : ℕ → Bool) (t : ℕ) : ConcaveOn ℝ Θ (m2plAvgLogLik α b seq resp t) :=
  (m2plTotalLogLik_concaveOn α b hΘ seq resp t).smul (by positivity : (0 : ℝ) ≤ (t : ℝ)⁻¹)

/-- When `m2plCumInfo α b seq t θ₀` is positive definite at some `θ₀`, `m2plTotalLogLik` is
strictly concave on any convex set `Θ`. -/
theorem m2plTotalLogLik_strictConcaveOn_of_posDef {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ)
    (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) {θ₀ : EuclideanSpace ℝ ι}
    (hpos : (m2plCumInfo α b seq t θ₀).PosDef) :
    StrictConcaveOn ℝ Θ (m2plTotalLogLik α b seq resp t) := by
  classical
  refine ⟨hΘ, fun θ₁ _ θ₂ _ hne a b₁ ha hb hab ↦ ?_⟩
  set v : EuclideanSpace ℝ ι := θ₂ - θ₁
  set g : ℝ → ℝ := fun u ↦ m2plTotalLogLik α b seq resp t (θ₁ + u • v)
  have hg_sc : StrictConcaveOn ℝ Set.univ g :=
    strictConcaveOn_univ_of_deriv2_neg ((continuous_m2plTotalLogLik α b seq resp t).comp
      (continuous_const.add (continuous_id.smul continuous_const))) fun u ↦ by
        change deriv (deriv g) u < 0
        rw [(m2plTotalLogLik_line_hasDerivAt_deriv α b seq resp t θ₁ v u).deriv]
        have hpd := m2plCumInfo_posDef_of_posDef hpos (θ₁ + u • v)
        have hquad : 0 < ⟪v, (m2plCumInfo α b seq t (θ₁ + u • v)).toEuclideanLin v⟫_ℝ := by
          rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
          exact hpd.dotProduct_mulVec_pos
            (fun h0 ↦ sub_ne_zero.mpr hne.symm (WithLp.ofLp_injective 2 h0))
        linarith
  have ha1 : a = 1 - b₁ := by linarith
  have hcombo : a • θ₁ + b₁ • θ₂ = θ₁ + (a • (0 : ℝ) + b₁ • (1 : ℝ)) • v := by
    rw [ha1]; simp only [smul_eq_mul, mul_zero, zero_add, mul_one, v]; module
  simpa only [g, zero_smul, add_zero, one_smul, show θ₁ + v = θ₂ by simp [v], hcombo] using
    hg_sc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab

/-- When `m2plCumInfo α b seq t θ₀` is positive definite at some `θ₀`, `m2plAvgLogLik` is strictly
concave on any convex set `Θ` whenever `0 < t`. -/
theorem m2plAvgLogLik_strictConcaveOn_of_posDef {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ)
    (seq : ℕ → J) (resp : ℕ → Bool) {t : ℕ} (ht : 0 < t) {θ₀ : EuclideanSpace ℝ ι}
    (hpos : (m2plCumInfo α b seq t θ₀).PosDef) :
    StrictConcaveOn ℝ Θ (m2plAvgLogLik α b seq resp t) := by
  have ht_pos : (0 : ℝ) < (t : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr ht)
  have hsc := m2plTotalLogLik_strictConcaveOn_of_posDef α b hΘ seq resp t hpos
  refine ⟨hΘ, fun θ₁ h₁ θ₂ h₂ hne a b₁ ha hb hab ↦ ?_⟩
  simpa only [m2plAvgLogLik_def, smul_eq_mul, mul_add, mul_left_comm, mul_assoc] using
    mul_lt_mul_of_pos_left (hsc.2 h₁ h₂ hne ha hb hab) ht_pos

/-- Unique existence of the M2PL maximum likelihood estimator on nonempty compact convex `Θ`
whenever `m2plCumInfo α b seq t θ₀` is positive definite. -/
theorem existsUnique_isM2PLMaxLik_of_posDef {Θ : Set (EuclideanSpace ℝ ι)} (hΘ_ne : Θ.Nonempty)
    (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ) (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    {θ₀ : EuclideanSpace ℝ ι} (hpos : (m2plCumInfo α b seq t θ₀).PosDef) :
    ∃! θ_hat, IsM2PLMaxLik α b Θ seq resp t θ_hat := by
  have hsc := m2plTotalLogLik_strictConcaveOn_of_posDef α b hΘ_conv seq resp t hpos
  obtain ⟨θ_star, hθ_mem, hθ_max⟩ :=
    hΘ_comp.exists_isMaxOn hΘ_ne (continuous_m2plTotalLogLik α b seq resp t).continuousOn
  refine ⟨θ_star, ⟨hθ_mem, hθ_max⟩, fun θ ⟨hθ, hmax⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := hsc.2 hθ hθ_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := isMaxOn_iff.mp hθ_max _ (hΘ_conv hθ hθ_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h2 := isMaxOn_iff.mp hθ_max θ hθ
  have h3 := isMaxOn_iff.mp hmax θ_star hθ_mem
  simp only [smul_eq_mul] at hstrict; linarith

/-- Under positive-definite cumulative information, every M2PL maximum likelihood estimator on
nonempty compact convex `Θ` equals `m2plCanonMLE`. -/
theorem isM2PLMaxLik_eq_canonMLE_of_posDef {Θ : Set (EuclideanSpace ℝ ι)} (hΘ_ne : Θ.Nonempty)
    (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ) (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ)
    {θ₀ : EuclideanSpace ℝ ι} (hpos : (m2plCumInfo α b seq t θ₀).PosDef)
    {θ_hat : EuclideanSpace ℝ ι} (hmax : IsM2PLMaxLik α b Θ seq resp t θ_hat) :
    θ_hat = m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq resp t := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isM2PLMaxLik_of_posDef α b hΘ_ne hΘ_comp hΘ_conv seq resp t hpos
  exact (huniq θ_hat hmax).trans
    (huniq _ (isM2PLMaxLik_m2plCanonMLE α b Θ hΘ_ne hΘ_comp seq resp t)).symm

/-- Exact first-order Fundamental Theorem of Calculus identity along the segment `[θ_star, θ_hat]`
for the total M2PL log-likelihood gradient (vector-integral form). -/
theorem m2plTotalLogLik_grad_sub_eq_neg_integral [DecidableEq ι] (seq : ℕ → J) (resp : ℕ → Bool)
    (t : ℕ) (θ_star θ_hat : EuclideanSpace ℝ ι) :
    ∇ (m2plTotalLogLik α b seq resp t) θ_hat - ∇ (m2plTotalLogLik α b seq resp t) θ_star =
      -∫ u in (0 : ℝ)..1, (m2plCumInfo α b seq t
        (θ_star + u • (θ_hat - θ_star))).toEuclideanLin (θ_hat - θ_star) := by
  set v : EuclideanSpace ℝ ι := θ_hat - θ_star
  set γ : ℝ → EuclideanSpace ℝ ι := fun u ↦ θ_star + u • v
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∇ (m2plTotalLogLik α b seq resp t) (γ s))
        (-((m2plCumInfo α b seq t (γ u)).toEuclideanLin v)) u := fun u _ ↦ by
    have hline : HasDerivAt γ v u := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const v).const_add θ_star
    simpa only [Function.comp_def, neg_apply, Matrix.toEuclideanCLM_apply] using
      (m2plTotalLogLik_hasFDerivAt_grad α b seq resp t (γ u)).comp_hasDerivAt u hline
  have hlin : Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin v) :=
    ((LinearMap.applyₗ v).comp ((Matrix.toEuclideanLin
      (m := ι) (n := ι) (𝕜 := ℝ)).toLinearMap)).continuous_of_finiteDimensional
  have hcont : Continuous (fun u : ℝ ↦ -((m2plCumInfo α b seq t (γ u)).toEuclideanLin v)) :=
    (hlin.comp ((continuous_m2plCumInfo α b seq t).comp
      (continuous_const.add (continuous_id.smul continuous_const)))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hγ0 : γ 0 = θ_star := by simp [γ]
  have hγ1 : γ 1 = θ_hat := by simp [γ, v]
  rw [hγ0, hγ1, intervalIntegral.integral_neg] at hftc; exact hftc.symm

/-- Matrix-integral form of `Papers.«arxiv-2608.00201».m2plTotalLogLik_grad_sub_eq_neg_integral`
under
the `ℓ²` operator norm. -/
theorem m2plTotalLogLik_grad_sub_eq_neg_integral_matrix [DecidableEq ι] (seq : ℕ → J)
    (resp : ℕ → Bool) (t : ℕ) (θ_star θ_hat : EuclideanSpace ℝ ι) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ)
    let _ := Matrix.instL2OpNormedSpace (m := ι) (n := ι) (𝕜 := ℝ)
    ∇ (m2plTotalLogLik α b seq resp t) θ_hat - ∇ (m2plTotalLogLik α b seq resp t) θ_star =
      -(∫ u in (0 : ℝ)..1, m2plCumInfo α b seq t
        (θ_star + u • (θ_hat - θ_star))).toEuclideanLin (θ_hat - θ_star) := by
  open scoped Matrix.Norms.L2Operator in
  have hint : IntervalIntegrable (fun u ↦ m2plCumInfo α b seq t
      (θ_star + u • (θ_hat - θ_star))) volume 0 1 :=
    ((continuous_m2plCumInfo α b seq t).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
  let L : Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    ((LinearMap.applyₗ (θ_hat - θ_star)).comp
      ((Matrix.toEuclideanLin (m := ι) (n := ι) (𝕜 := ℝ)).toLinearMap)).toContinuousLinearMap
  have hcomm := L.intervalIntegral_comp_comm hint
  change (∫ u in (0 : ℝ)..1, (m2plCumInfo α b seq t
      (θ_star + u • (θ_hat - θ_star))).toEuclideanLin (θ_hat - θ_star)) =
    (∫ u in (0 : ℝ)..1, m2plCumInfo α b seq t
      (θ_star + u • (θ_hat - θ_star))).toEuclideanLin (θ_hat - θ_star) at hcomm
  rw [m2plTotalLogLik_grad_sub_eq_neg_integral]; exact congrArg Neg.neg hcomm

/-- Exact first-order Fundamental Theorem of Calculus identity along `[θ_star, θ_hat]` for the
average M2PL log-likelihood gradient. -/
theorem m2plAvgLogLik_grad_sub_eq_neg_integral [DecidableEq ι] (seq : ℕ → J) (resp : ℕ → Bool)
    (t : ℕ) (θ_star θ_hat : EuclideanSpace ℝ ι) :
    ∇ (m2plAvgLogLik α b seq resp t) θ_hat - ∇ (m2plAvgLogLik α b seq resp t) θ_star =
      -((t : ℝ)⁻¹ • ∫ u in (0 : ℝ)..1, (m2plCumInfo α b seq t
        (θ_star + u • (θ_hat - θ_star))).toEuclideanLin (θ_hat - θ_star)) := by
  have havg : ∀ θ, ∇ (m2plAvgLogLik α b seq resp t) θ =
      (t : ℝ)⁻¹ • ∇ (m2plTotalLogLik α b seq resp t) θ := fun θ ↦ by
    rw [m2plAvgLogLik_gradient, m2plTotalLogLik_gradient]
  rw [havg θ_hat, havg θ_star, ← smul_sub, m2plTotalLogLik_grad_sub_eq_neg_integral, smul_neg]

/-- An interior maximizer of `m2plTotalLogLik` on `Θ` has vanishing gradient. -/
theorem gradient_m2plTotalLogLik_eq_zero_of_isMaxOn_interior {Θ : Set (EuclideanSpace ℝ ι)}
    (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) {θ_hat : EuclideanSpace ℝ ι}
    (hmax : IsMaxOn (m2plTotalLogLik α b seq resp t) Θ θ_hat) (hint : θ_hat ∈ interior Θ) :
    ∇ (m2plTotalLogLik α b seq resp t) θ_hat = 0 := by
  have hf0 := (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hint)).hasFDerivAt_eq_zero
    (m2plTotalLogLik_hasGradientAt α b seq resp t θ_hat).differentiableAt.hasGradientAt.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective (by simpa using hf0)
/-- An interior maximizer of `m2plAvgLogLik` on `Θ` has vanishing gradient. -/
theorem gradient_m2plAvgLogLik_eq_zero_of_isMaxOn_interior {Θ : Set (EuclideanSpace ℝ ι)}
    (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) {θ_hat : EuclideanSpace ℝ ι}
    (hmax : IsMaxOn (m2plAvgLogLik α b seq resp t) Θ θ_hat) (hint : θ_hat ∈ interior Θ) :
    ∇ (m2plAvgLogLik α b seq resp t) θ_hat = 0 := by
  have hf0 := (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hint)).hasFDerivAt_eq_zero
    (m2plAvgLogLik_hasGradientAt α b seq resp t θ_hat).differentiableAt.hasGradientAt.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective (by simpa using hf0)

/-- Strong concavity of `m2plAvgLogLik` on convex `Θ` under a uniform Rayleigh lower bound `c_lo`
for `(t : ℝ)⁻¹ • m2plCumInfo α b seq t θ` over `Θ`. -/
theorem m2plAvgLogLik_strongConcaveOn_of_rayleigh [DecidableEq ι] {Θ : Set (EuclideanSpace ℝ ι)}
    (hΘ : Convex ℝ Θ) (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) {c_lo : ℝ}
    (hcoerc : ∀ θ ∈ Θ, ∀ v : EuclideanSpace ℝ ι,
      c_lo * ‖v‖ ^ 2 ≤ ⟪v, ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ).toEuclideanLin v⟫_ℝ) :
    StrongConcaveOn Θ c_lo (m2plAvgLogLik α b seq resp t) := by
  rw [strongConcaveOn_iff_convex]
  refine concaveOn_of_line_Icc hΘ fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
  set v : EuclideanSpace ℝ ι := θ₂ - θ₁
  set f' : ℝ → ℝ := fun u ↦
    ⟪∇ (m2plAvgLogLik α b seq resp t) (θ₁ + u • v), v⟫_ℝ + c_lo * (⟪θ₁, v⟫_ℝ + u * ‖v‖ ^ 2)
  set f'' : ℝ → ℝ := fun u ↦
    -⟪v, ((t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ₁ + u • v)).toEuclideanLin v⟫_ℝ + c_lo * ‖v‖ ^ 2
  have hline : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ θ₁ + s • v) v u := fun u ↦ by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const v).const_add θ₁
  have hf_deriv : ∀ u : ℝ, HasDerivAt
      (fun u ↦ m2plAvgLogLik α b seq resp t (θ₁ + u • v) + c_lo / 2 * ‖θ₁ + u • v‖ ^ 2)
      (f' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun s ↦ m2plAvgLogLik α b seq resp t (θ₁ + s • v))
        ⟪∇ (m2plAvgLogLik α b seq resp t) (θ₁ + u • v), v⟫_ℝ u := by
      have hf := (m2plAvgLogLik_hasGradientAt α b seq resp t (θ₁ + u • v)).differentiableAt
        |>.hasGradientAt.hasFDerivAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt u (hline u)
    have hnorm : ∀ s : ℝ, c_lo / 2 * ‖θ₁ + s • v‖ ^ 2 =
        c_lo / 2 * (‖θ₁‖ ^ 2 + 2 * s * ⟪θ₁, v⟫_ℝ + s ^ 2 * ‖v‖ ^ 2) := fun s ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    have hp1 : HasDerivAt (fun s : ℝ ↦ ‖θ₁‖ ^ 2 + 2 * s * ⟪θ₁, v⟫_ℝ) (2 * ⟪θ₁, v⟫_ℝ) u :=
      (((hasDerivAt_id u).const_mul 2).mul_const ⟪θ₁, v⟫_ℝ).const_add (‖θ₁‖ ^ 2) |>.congr_deriv
        (by simp)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hpoly : HasDerivAt (fun s : ℝ ↦ c_lo / 2 * (‖θ₁‖ ^ 2 + 2 * s * ⟪θ₁, v⟫_ℝ +
        s ^ 2 * ‖v‖ ^ 2)) (c_lo * (⟪θ₁, v⟫_ℝ + u * ‖v‖ ^ 2)) u := by
      convert (hp1.fun_add (hsq.mul_const (‖v‖ ^ 2))).const_mul (c_lo / 2) using 1; ring
    exact h1.fun_add (hpoly.congr_of_eventuallyEq (.of_forall hnorm))
  have hf'_deriv : ∀ u : ℝ, HasDerivAt f' (f'' u) u := fun u ↦ by
    have hcomm : (fun s : ℝ ↦ ⟪∇ (m2plAvgLogLik α b seq resp t) (θ₁ + s • v), v⟫_ℝ) =
        fun s : ℝ ↦ ⟪v, ∇ (m2plAvgLogLik α b seq resp t) (θ₁ + s • v)⟫_ℝ :=
      funext fun s ↦ real_inner_comm _ _
    have h1 : HasDerivAt (fun s ↦ ⟪∇ (m2plAvgLogLik α b seq resp t) (θ₁ + s • v), v⟫_ℝ)
        (-⟪v, ((t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ₁ + u • v)).toEuclideanLin v⟫_ℝ) u := by
      rw [hcomm]
      have hgrad := (m2plAvgLogLik_hasFDerivAt_grad α b seq resp t (θ₁ + u • v)).comp_hasDerivAt u
        (hline u)
      have hmap : (((t : ℝ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ)
          (m2plCumInfo α b seq t (θ₁ + u • v))) v) =
          ((t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ₁ + u • v)).toEuclideanLin v := by
        rw [smul_apply, Matrix.toEuclideanCLM_apply,
          map_smul (Matrix.toEuclideanLin (m := ι) (n := ι) (𝕜 := ℝ)), LinearMap.smul_apply]
      simpa only [Function.comp_def, innerSL_apply_apply, neg_apply, inner_neg_right, hmap] using
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u hgrad
    have h2 : HasDerivAt (fun s ↦ c_lo * (⟪θ₁, v⟫_ℝ + s * ‖v‖ ^ 2)) (c_lo * ‖v‖ ^ 2) u := by
      simpa only [one_mul, id_eq] using
        (((hasDerivAt_id u).mul_const (‖v‖ ^ 2)).const_add ⟪θ₁, v⟫_ℝ).const_mul c_lo
    exact h1.fun_add h2
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hf_deriv u).hasDerivWithinAt) (fun u _ ↦ (hf'_deriv u).hasDerivWithinAt)
    fun u hu ↦ by
      linarith [hcoerc (θ₁ + u • v) (hΘ.add_smul_sub_mem hθ₁ hθ₂ (interior_subset hu)) v]

/-- Strong-concavity error bound under a Rayleigh lower bound (valid for any `ι`, including
boundary maximizers `θ_hat ∈ Θ`):
`‖θ_hat - θ_star‖ ≤ (2 / c_lo) * ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖`. -/
theorem m2plTotalLogLik_strongConcave_bound_of_rayleigh [DecidableEq ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ) (seq : ℕ → J) (resp : ℕ → Bool) {t : ℕ}
    (ht : 0 < t) {c_lo : ℝ} (hc : 0 < c_lo)
    (hcoerc : ∀ θ ∈ Θ, ∀ v : EuclideanSpace ℝ ι,
      c_lo * ‖v‖ ^ 2 ≤ ⟪v, ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ).toEuclideanLin v⟫_ℝ)
    {θ_star θ_hat : EuclideanSpace ℝ ι} (hθ_star : θ_star ∈ Θ)
    (hmax : IsM2PLMaxLik α b Θ seq resp t θ_hat) :
    ‖θ_hat - θ_star‖ ≤ (2 / c_lo) * ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖ := by
  have hstrong : StrongConvexOn Θ c_lo (-m2plAvgLogLik α b seq resp t) :=
    (m2plAvgLogLik_strongConcaveOn_of_rayleigh α b hΘ seq resp t hcoerc).neg
  have hgrad_neg : HasFDerivWithinAt (-m2plAvgLogLik α b seq resp t)
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (∇ (m2plAvgLogLik α b seq resp t) θ_star))) Θ θ_star :=
    (m2plAvgLogLik_hasGradientAt α b seq resp t θ_star).differentiableAt.hasGradientAt
      |>.hasFDerivAt.neg.hasFDerivWithinAt
  have htan := hstrong.add_add_le_of_hasFDerivWithinAt hθ_star hmax.1 hgrad_neg
  simp only [Pi.neg_apply, neg_apply, InnerProductSpace.toDual_apply_apply] at htan
  have hmax_avg : m2plAvgLogLik α b seq resp t θ_star ≤ m2plAvgLogLik α b seq resp t θ_hat :=
    (isMaxOn_m2plAvgLogLik_iff α b Θ seq resp ht θ_hat).mpr hmax.2 hθ_star
  have hcs := real_inner_le_norm (∇ (m2plAvgLogLik α b seq resp t) θ_star) (θ_hat - θ_star)
  have hquad : c_lo / 2 * ‖θ_hat - θ_star‖ ^ 2 ≤
      ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖ * ‖θ_hat - θ_star‖ := by linarith
  rcases eq_or_ne θ_hat θ_star with rfl | hne
  · simp only [sub_self, norm_zero]; positivity
  · have hmul : (c_lo / 2 * ‖θ_hat - θ_star‖) * ‖θ_hat - θ_star‖ ≤
        ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖ * ‖θ_hat - θ_star‖ := by
      simpa only [mul_assoc, sq] using hquad
    have hle := le_of_mul_le_mul_right hmul (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    calc ‖θ_hat - θ_star‖ = (2 / c_lo) * (c_lo / 2 * ‖θ_hat - θ_star‖) := by field_simp [hc.ne']
      _ ≤ (2 / c_lo) * ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)

private lemma eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x : EuclideanSpace ℝ ι) :
    hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖x‖ ^ 2 ≤
      ⟪x, B.toEuclideanLin x⟫_ℝ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hdiag : ⟪x, B.toEuclideanLin x⟫_ℝ =
      ∑ k : Fin (Fintype.card ι), hB.eigenvalues₀ k * ‖b.repr x k‖ ^ 2 := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  rw [hdiag, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (hB.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)) (sq_nonneg _)
/-- Strong-concavity error bound under a smallest-eigenvalue lower bound `λ_min ≥ c_lo > 0` on
`Θ` (valid for any maximizer `θ_hat ∈ Θ`, including boundary points):
`‖θ_hat - θ_star‖ ≤ (2 / c_lo) * ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖`. -/
theorem m2plTotalLogLik_strongConcave_bound [DecidableEq ι] [Nonempty ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ) (seq : ℕ → J) (resp : ℕ → Bool) {t : ℕ}
    (ht : 0 < t) {c_lo : ℝ} (hc : 0 < c_lo)
    (hmin : ∀ θ ∈ Θ,
      c_lo ≤ ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial (t : ℝ)⁻¹)).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {θ_star θ_hat : EuclideanSpace ℝ ι} (hθ_star : θ_star ∈ Θ)
    (hmax : IsM2PLMaxLik α b Θ seq resp t θ_hat) :
    ‖θ_hat - θ_star‖ ≤ (2 / c_lo) * ‖∇ (m2plAvgLogLik α b seq resp t) θ_star‖ :=
  m2plTotalLogLik_strongConcave_bound_of_rayleigh α b hΘ seq resp ht hc
    (fun θ hθ v ↦ (mul_le_mul_of_nonneg_right (hmin θ hθ) (sq_nonneg _)).trans
      (eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
        ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial (t : ℝ)⁻¹)) v))
    hθ_star hmax

end CalculusAndConcavity

end Papers.arxiv_2608_00201
