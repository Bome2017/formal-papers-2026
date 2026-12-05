module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congpei An, Alvise Sommariva, Marco
   Vianello, "On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by
   orthogonal bases", arXiv:2601.04708, https://arxiv.org/abs/2601.04708. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04708.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 1: Discrete Weighted Least-Squares and Unfettered Hyperinterpolation Error Bounds

Formalizes Section 1 (`MZ-new.tex`, lines 110–194) of Congpei An, Alvise Sommariva, and Marco
Vianello, *On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by
orthogonal bases* (`arXiv:2601.04708v1`), under standard Lean axioms.

## Main declarations

* Discrete weighted least-squares projection properties:
  `weightedLeastSquaresPoly_mem_span`, `weightedLeastSquaresPoly_normal_eq`,
  `weightedLeastSquaresPoly_eq_self`, `weightedLeastSquaresPoly_idempotent`,
  `weightedLeastSquaresPoly_orthogonal`, `cubatureEval_sq_weightedLeastSquaresPoly_pythagorean`,
  `cubatureEval_sq_weightedLeastSquaresPoly_le`, `weightedL2Norm_weightedLeastSquaresPoly_le`.
* Regularity and genuine $L^2(\Omega, \mu)$ integrability on compact opens-measurable spaces:
  `continuous_weightedLeastSquaresPoly`, `continuous_unfetteredHyperinterp`,
  `integrableOn_sq_sub_weightedLeastSquaresPoly`, `integrableOn_sq_sub_unfetteredHyperinterp`.
* Exactness-relaxed ("unfettered") hyperinterpolation bounds:
  `unfettered_hyperinterp_partial_exact_bound`, `sloan_hyperinterp_exact_bound`,
  `unfettered_hyperinterp_qmc_aliasing_bound_of_bestApproximant`,
  `unfettered_hyperinterp_qmc_aliasing_bound`.
* Least-squares $L^2(\Omega, \mu)$ error chain and bounds:
  `sum_weights_le_of_hasWeakMZProperty`, `least_squares_error_chain_bound`,
  `proposition_1_1_least_squares_error`, `least_squares_error_of_accessoryMZBound`.
* Comparison of least-squares projection and unfettered hyperinterpolation:
  `remark_1_1_ls_vs_hyperinterp`, `remark_1_1_strict_improvement_on_span`,
  `section_1_interval_legendre_witness`.

## Source correspondence

`MZ-new.tex` (`arXiv:2601.04708v1`, lines 110–194):
* Orthogonal projection properties (, , `MZ-new.tex:136–139, 157–166`):
  `weightedLeastSquaresPoly_mem_span`, `weightedLeastSquaresPoly_normal_eq`,
  `weightedLeastSquaresPoly_eq_self`, `weightedLeastSquaresPoly_idempotent`,
  `weightedLeastSquaresPoly_orthogonal`, `weightedL2Norm_weightedLeastSquaresPoly_le`.
* Partially exact unfettered hyperinterpolation (, `MZ-new.tex:124–128`):
  `unfettered_hyperinterp_partial_exact_bound`, `sloan_hyperinterp_exact_bound`.
* QMC / constant-exact unfettered hyperinterpolation with aliasing (,
  `MZ-new.tex:129–133`): `unfettered_hyperinterp_qmc_aliasing_bound_of_bestApproximant`,
  `unfettered_hyperinterp_qmc_aliasing_bound`.
* Proposition 1.1 (, , , `MZ-new.tex:142–188`):
  `sum_weights_le_of_hasWeakMZProperty`, `least_squares_error_chain_bound`,
  `proposition_1_1_least_squares_error`, `least_squares_error_of_accessoryMZBound`.
* Remark 1.1 (`MZ-new.tex:190–193`): `remark_1_1_ls_vs_hyperinterp`,
  `remark_1_1_strict_improvement_on_span`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace Papers.arxiv_2601_04708

/-! ### 1. Orthogonal Projection Properties of `weightedLeastSquaresPoly`
(, , `MZ-new.tex:136–139, 157–166`) -/

section ProjectionProperties

variable {α κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The discrete weighted least-squares approximant `weightedLeastSquaresPoly w x Φ f` lies in
the finite-dimensional subspace spanned by `Φ`. -/
theorem weightedLeastSquaresPoly_mem_span (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ) :
    weightedLeastSquaresPoly w x Φ f ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [weightedLeastSquaresPoly_eq_lsApprox]
  exact Quadrature.lsApprox_mem_span w x Φ f

@[simp, grind =]
theorem weightedLeastSquaresPoly_zero (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    weightedLeastSquaresPoly w x Φ 0 = 0 := by
  rw [weightedLeastSquaresPoly_eq_lsApprox, Quadrature.lsApprox_zero]

/-- Additivity of `weightedLeastSquaresPoly` in the target function. -/
theorem weightedLeastSquaresPoly_add (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f g : α → ℝ) :
    weightedLeastSquaresPoly w x Φ (f + g) =
      weightedLeastSquaresPoly w x Φ f + weightedLeastSquaresPoly w x Φ g := by
  simp only [weightedLeastSquaresPoly_eq_lsApprox, Quadrature.lsApprox_add]

/-- Scalar homogeneity of `weightedLeastSquaresPoly` in the target function. -/
theorem weightedLeastSquaresPoly_smul (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (c : ℝ)
    (f : α → ℝ) :
    weightedLeastSquaresPoly w x Φ (c • f) = c • weightedLeastSquaresPoly w x Φ f := by
  simp only [weightedLeastSquaresPoly_eq_lsApprox, Quadrature.lsApprox_smul]

/-- Subtraction linearity of `weightedLeastSquaresPoly` in the target function. -/
theorem weightedLeastSquaresPoly_sub (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f g : α → ℝ) :
    weightedLeastSquaresPoly w x Φ (f - g) =
      weightedLeastSquaresPoly w x Φ f - weightedLeastSquaresPoly w x Φ g := by
  simp only [weightedLeastSquaresPoly_eq_lsApprox, Quadrature.lsApprox_sub]

/-- When `cubatureGram w x Φ` is positive definite, the least-squares coefficient vector
`G⁻¹ *ᵥ {S(f φ_k)}` solves the discrete normal equations `G *ᵥ c = {S(f φ_k)}`. -/
theorem weightedLeastSquaresPoly_normal_eq {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (cubatureGram w x Φ).PosDef) (f : α → ℝ) :
    cubatureGram w x Φ *ᵥ
        ((cubatureGram w x Φ)⁻¹ *ᵥ fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z)) =
      fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z) := by
  have hG' : (Quadrature.massMatrix w x Φ).PosDef := cubatureGram_eq_massMatrix w x Φ ▸ hG
  have hb : (fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z)) =
      fun k ↦ Quadrature.quadInner w x f (Φ k) := by
    ext k; exact cubatureEval_mul_eq_quadInner w x f (Φ k)
  rw [cubatureGram_eq_massMatrix, hb]
  exact Quadrature.lsApprox_coeff_mulVec_eq hG' f

/-- Exact reproduction on `span Φ`: when `(cubatureGram w x Φ).PosDef`,
`weightedLeastSquaresPoly w x Φ` fixes every element of `Submodule.span ℝ (Set.range Φ)`. -/
theorem weightedLeastSquaresPoly_eq_self {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (cubatureGram w x Φ).PosDef) {p : α → ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) :
    weightedLeastSquaresPoly w x Φ p = p := by
  rw [weightedLeastSquaresPoly_eq_lsApprox]
  exact Quadrature.lsApprox_eq_self_of_mem_span (cubatureGram_eq_massMatrix w x Φ ▸ hG) hp

/-- Idempotence: when `(cubatureGram w x Φ).PosDef`, `weightedLeastSquaresPoly w x Φ` is a linear
projection onto `Submodule.span ℝ (Set.range Φ)`. -/
theorem weightedLeastSquaresPoly_idempotent {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (cubatureGram w x Φ).PosDef) (f : α → ℝ) :
    weightedLeastSquaresPoly w x Φ (weightedLeastSquaresPoly w x Φ f) =
      weightedLeastSquaresPoly w x Φ f :=
  weightedLeastSquaresPoly_eq_self hG (weightedLeastSquaresPoly_mem_span w x Φ f)

/-- Discrete Galerkin orthogonality: when `(cubatureGram w x Φ).PosDef`, the least-squares
residual `f - weightedLeastSquaresPoly w x Φ f` is orthogonal to `Submodule.span ℝ (Set.range Φ)`
with respect to the discrete cubature inner product `S(u v)`. -/
theorem weightedLeastSquaresPoly_orthogonal {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (cubatureGram w x Φ).PosDef) (f : α → ℝ) {p : α → ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) :
    cubatureEval w x (fun z ↦ (f z - weightedLeastSquaresPoly w x Φ f z) * p z) = 0 := by
  rw [cubatureEval_mul_eq_quadInner, weightedLeastSquaresPoly_eq_lsApprox]
  exact Quadrature.quadInner_sub_lsApprox_right (cubatureGram_eq_massMatrix w x Φ ▸ hG) f hp

/-- Discrete Pythagorean decomposition of `S(f^2)` into projection energy and residual energy when
`(cubatureGram w x Φ).PosDef`. -/
theorem cubatureEval_sq_weightedLeastSquaresPoly_pythagorean {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} (hG : (cubatureGram w x Φ).PosDef) (f : α → ℝ) :
    cubatureEval w x (fun z ↦ f z ^ 2) =
      cubatureEval w x (fun z ↦ weightedLeastSquaresPoly w x Φ f z ^ 2) +
        cubatureEval w x (fun z ↦ (f z - weightedLeastSquaresPoly w x Φ f z) ^ 2) := by
  simp only [cubatureEval_sq_eq_quadInner, weightedLeastSquaresPoly_eq_lsApprox]
  exact Quadrature.quadInner_lsApprox_pythagorean (cubatureGram_eq_massMatrix w x Φ ▸ hG) f

/-- Discrete Bessel inequality in squared form: under nonnegative weights `∀ l, 0 ≤ w l` and
`(cubatureGram w x Φ).PosDef`, `S((weightedLeastSquaresPoly w x Φ f)^2) ≤ S(f^2)`. -/
theorem cubatureEval_sq_weightedLeastSquaresPoly_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) {x : κ → α}
    {Φ : ι → α → ℝ} (hG : (cubatureGram w x Φ).PosDef) (f : α → ℝ) :
    cubatureEval w x (fun z ↦ weightedLeastSquaresPoly w x Φ f z ^ 2) ≤
      cubatureEval w x (fun z ↦ f z ^ 2) := by
  simp only [cubatureEval_sq_eq_quadInner, weightedLeastSquaresPoly_eq_lsApprox]
  exact Quadrature.quadInner_lsApprox_self_le hw (cubatureGram_eq_massMatrix w x Φ ▸ hG) f

/-- Discrete $\ell^2_w$ contraction property of `weightedLeastSquaresPoly`: under nonnegative
weights and `(cubatureGram w x Φ).PosDef`, the weighted discrete $\ell^2_w$ seminorm does not
increase under `weightedLeastSquaresPoly w x Φ`. -/
theorem weightedL2Norm_weightedLeastSquaresPoly_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) {x : κ → α}
    {Φ : ι → α → ℝ} (hG : (cubatureGram w x Φ).PosDef) (f : α → ℝ) :
    Quadrature.weightedL2Norm w x (weightedLeastSquaresPoly w x Φ f) ≤
      Quadrature.weightedL2Norm w x f := by
  simp only [Quadrature.weightedL2Norm_def, ← cubatureEval_sq_eq_quadInner]
  exact Real.sqrt_le_sqrt (cubatureEval_sq_weightedLeastSquaresPoly_le hw hG f)

end ProjectionProperties

/-! ### 2. Continuity, Integrability, and Spectral Bridges -/

section RegularityAndSpectralBridges

/-- Continuity of `unfetteredHyperinterp w x Φ f` when every basis function `Φ j` is continuous. -/
theorem continuous_unfetteredHyperinterp {α κ ι : Type*} [TopologicalSpace α] [Fintype κ]
    [Fintype ι] (w : κ → ℝ) (x : κ → α) {Φ : ι → α → ℝ} (hΦ_cont : ∀ j, Continuous (Φ j))
    (f : α → ℝ) :
    Continuous (unfetteredHyperinterp w x Φ f) := by
  rw [unfetteredHyperinterp_def]
  fun_prop

/-- Continuity of `weightedLeastSquaresPoly w x Φ f` when every basis function `Φ j` is
continuous. -/
theorem continuous_weightedLeastSquaresPoly {α κ ι : Type*} [TopologicalSpace α] [Fintype κ]
    [Fintype ι] [DecidableEq ι] (w : κ → ℝ) (x : κ → α) {Φ : ι → α → ℝ}
    (hΦ_cont : ∀ j, Continuous (Φ j)) (f : α → ℝ) :
    Continuous (weightedLeastSquaresPoly w x Φ f) := by
  rw [weightedLeastSquaresPoly_def]
  fun_prop

/-- On any compact opens-measurable space with `[IsFiniteMeasure (μ.restrict Ω)]`, the squared
hyperinterpolation residual `(f - unfetteredHyperinterp w x Φ f)^2` is integrable on `Ω`. -/
theorem integrableOn_sq_sub_unfetteredHyperinterp {α κ ι : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) {Φ : ι → α → ℝ} (hΦ_cont : ∀ j, Continuous (Φ j))
    (μ : Measure α) (Ω : Set α) [IsFiniteMeasure (μ.restrict Ω)] (f : C(α, ℝ)) :
    IntegrableOn (fun a ↦ (f a - unfetteredHyperinterp w x Φ f a) ^ 2) Ω μ := by
  have hcont : Continuous (fun a ↦ (f a - unfetteredHyperinterp w x Φ f a) ^ 2) :=
    (f.continuous.sub (continuous_unfetteredHyperinterp w x hΦ_cont f)).pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- On any compact opens-measurable space with `[IsFiniteMeasure (μ.restrict Ω)]`, the squared
least-squares residual `(f - weightedLeastSquaresPoly w x Φ f)^2` is integrable on `Ω`. -/
theorem integrableOn_sq_sub_weightedLeastSquaresPoly {α κ ι : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [Fintype κ] [Fintype ι]
    [DecidableEq ι] (w : κ → ℝ) (x : κ → α) {Φ : ι → α → ℝ} (hΦ_cont : ∀ j, Continuous (Φ j))
    (μ : Measure α) (Ω : Set α) [IsFiniteMeasure (μ.restrict Ω)] (f : C(α, ℝ)) :
    IntegrableOn (fun a ↦ (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2) Ω μ := by
  have hcont : Continuous (fun a ↦ (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2) :=
    (f.continuous.sub (continuous_weightedLeastSquaresPoly w x hΦ_cont f)).pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Linear independence of any finite $L^2(\nu)$-orthonormal family `Φ`. -/
theorem linearIndependent_of_isL2Orthonormal {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {ν : Measure α} {Φ : ι → α → ℝ} (hΦ : Quadrature.IsL2Orthonormal ν Φ) :
    LinearIndependent ℝ Φ := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfun : (fun a ↦ (∑ j : ι, c j * Φ j a) ^ 2) = 0 := by
    ext a
    have ha : ∑ j : ι, c j * Φ j a = 0 := by
      simpa [Finset.sum_apply, smul_eq_mul] using congrFun hc a
    simp [ha]
  have hdot : c ⬝ᵥ c = 0 := by
    have hint := Quadrature.integral_sq_sum_smul hΦ c
    rw [hfun, Pi.zero_def, integral_zero] at hint
    exact hint.symm
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (c i)] at hdot
  intro i
  exact mul_self_eq_zero.mp (hdot i (Finset.mem_univ i))

/-- Under `Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ` and `HasWeakMZProperty` on `span Φ`,
the discrete Gram matrix `cubatureGram w x Φ` is positive definite. -/
theorem HasWeakMZProperty.posDef_cubatureGram {α κ ι : Type*} [MeasurableSpace α] [Fintype κ]
    [Finite ι] [Nonempty ι] {w : κ → ℝ} {x : κ → α} {μ : Measure α} {Ω : Set α}
    {Φ : ι → α → ℝ} {A B : ℝ} (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hMZ : HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) A B) :
    (cubatureGram w x Φ).PosDef := by
  classical
  have := Fintype.ofFinite ι
  have hAle : A ≤ Quadrature.mzLowerConst w x Φ :=
    ((Quadrature.hasWeakMZBounds_span_iff hΦ).mp hMZ.toHasWeakMZBounds).1
  rw [cubatureGram_eq_massMatrix, Quadrature.posDef_massMatrix_iff_mzLowerConst_pos]
  exact hMZ.1.trans_le hAle

/-- Under `Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ` and `HasWeakMZProperty` on `span Φ`,
the spectral condition number `(cubatureGram w x Φ).l2CondNumber` is at most `B / A`. -/
theorem HasWeakMZProperty.l2CondNumber_cubatureGram_le {α κ ι : Type*} [MeasurableSpace α]
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι] {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {Ω : Set α} {Φ : ι → α → ℝ} {A B : ℝ} (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hMZ : HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) A B) :
    (cubatureGram w x Φ).l2CondNumber ≤ B / A := by
  obtain ⟨hAle, hBle⟩ := (Quadrature.hasWeakMZBounds_span_iff hΦ).mp hMZ.toHasWeakMZBounds
  have hAstar : 0 < Quadrature.mzLowerConst w x Φ := hMZ.1.trans_le hAle
  rw [cubatureGram_eq_massMatrix, Quadrature.l2CondNumber_massMatrix_eq_div w x Φ hAstar]
  exact div_le_div₀ (by linarith [Quadrature.mzLowerConst_le_mzUpperConst w x Φ]) hBle hMZ.1 hAle

private lemma one_sub_mzRelBoundConst_le_left (A B : ℝ) :
    1 - mzRelBoundConst A B ≤ A := by
  have h : 1 - A ≤ mzRelBoundConst A B := by
    calc 1 - A ≤ |A - 1| := by rw [abs_sub_comm]; exact le_abs_self (1 - A)
      _ ≤ mzRelBoundConst A B := le_max_left _ _
  linarith

private lemma right_le_one_add_mzRelBoundConst (A B : ℝ) :
    B ≤ 1 + mzRelBoundConst A B := by
  have h : B - 1 ≤ mzRelBoundConst A B :=
    (le_abs_self (B - 1)).trans (le_max_right _ _)
  linarith

end RegularityAndSpectralBridges

/-! ### 3. Exactness-Relaxed ("Unfettered") Hyperinterpolation Bounds
(, , `MZ-new.tex:119–134`) -/

section UnfetteredHyperinterpolationBounds

variable {α κ ι : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [Fintype κ] [Fintype ι]

/-- Partially exact unfettered hyperinterpolation $L^2(\Omega, \mu)$ error bound: when
`W : Submodule ℝ C(α, ℝ)` lies pointwise inside `span Φ`, contains the constant function `1`,
and the cubature rule `S` integrates products from `W × span Φ` exactly over `(Ω, μ)`, the
accessory weak MZ bound on `span Φ` with `η < 1` yields the `(1 + 1 / √(1 - η))` estimate in
terms of `Quadrature.bestSubspaceError W f`. -/
theorem unfettered_hyperinterp_partial_exact_bound {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    {μ : Measure α} {Ω : Set α} [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l)
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ) {W : Submodule ℝ C(α, ℝ)}
    (hW : ∀ q ∈ W, (q : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (hone : (⟨1, continuous_const⟩ : C(α, ℝ)) ∈ W)
    (hexact : ∀ u ∈ W, ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      cubatureEval w x (fun a ↦ u a * v a) = ∫ a in Ω, u a * v a ∂μ)
    {η : ℝ} (hMZ : HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) η)
    (hη : η < 1) (f : C(α, ℝ)) :
    Real.sqrt (∫ a in Ω, (f a - unfetteredHyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) *
        Quadrature.bestSubspaceError W f := by
  rw [unfetteredHyperinterp_eq_hyperinterp]
  have hexact' : ∀ u ∈ W, ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      Quadrature.quadInner w x u v = ∫ a in Ω, u a * v a ∂μ := fun u hu v hv ↦ by
    rw [← cubatureEval_mul_eq_quadInner]
    exact hexact u hu v hv
  exact Quadrature.l2_error_sub_hyperinterp_le_bestSubspaceError_of_exact_subspace hw hΦ hW hone
    hexact' hMZ.toHasWeakMZRelError hη f f.continuous.aestronglyMeasurable

/-- Classical Sloan hyperinterpolation specialization (`η = 0`, full product exactness on
`span Φ × span Φ`): exactness on products of `span Φ` implies `HasAccessoryMZBound` with `η = 0`
and specializes `(1 + 1 / √(1 - 0))` to the classical constant `2` against `E_n(f)`. -/
theorem sloan_hyperinterp_exact_bound {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hΦ_cont : ∀ j, Continuous (Φ j)) {μ : Measure α} {Ω : Set α}
    [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l)
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    (hexact : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      cubatureEval w x (fun a ↦ u a * v a) = ∫ a in Ω, u a * v a ∂μ)
    (f : C(α, ℝ)) :
    HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) 0 ∧
      Real.sqrt (∫ a in Ω, (f a - unfetteredHyperinterp w x Φ f a) ^ 2 ∂μ) ≤
        2 * Real.sqrt ((μ.restrict Ω).real Set.univ) *
          Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f := by
  have hMZ0 : HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) 0 := by
    rw [hasAccessoryMZBound_iff]
    intro p hp
    have hp_span := hp
    rw [Submodule.mem_span_range_iff_exists_fun] at hp_span
    obtain ⟨c, rfl⟩ := hp_span
    have hfun : (fun a ↦ (∑ j : ι, c j • Φ j) a ^ 2) = fun a ↦ (∑ j : ι, c j * Φ j a) ^ 2 := by
      ext a; simp [Finset.sum_apply, smul_eq_mul]
    have hint : IntegrableOn (fun a ↦ (∑ j : ι, c j • Φ j) a ^ 2) Ω μ := by
      rw [IntegrableOn, hfun]
      exact Quadrature.integrable_sq_sum_smul hΦ c
    have hS : cubatureEval w x (fun a ↦ (∑ j : ι, c j • Φ j) a ^ 2) =
        domainL2NormSq μ Ω (∑ j : ι, c j • Φ j) := by
      simpa [sq, domainL2NormSq_def] using hexact _ hp _ hp
    exact ⟨hint, by rw [hS, sub_self, abs_zero, zero_mul]⟩
  refine ⟨hMZ0, ?_⟩
  have hone_cont : (⟨1, continuous_const⟩ : C(α, ℝ)) ∈ Quadrature.spanContinuous Φ hΦ_cont :=
    (Quadrature.mem_spanContinuous_iff Φ hΦ_cont ⟨1, continuous_const⟩).mpr hone
  have hbd := unfettered_hyperinterp_partial_exact_bound hw hΦ
    (fun q hq ↦ (Quadrature.mem_spanContinuous_iff Φ hΦ_cont q).mp hq) hone_cont
    (fun u hu v hv ↦ hexact u ((Quadrature.mem_spanContinuous_iff Φ hΦ_cont u).mp hu) v hv)
    hMZ0 zero_lt_one f
  have htwo : (1 : ℝ) + 1 / Real.sqrt (1 - 0) = 2 := by norm_num
  rwa [htwo] at hbd

/-- Unfettered / QMC hyperinterpolation $L^2(\Omega, \mu)$ error bound for any best uniform
approximant `p_star ∈ spanContinuous Φ hΦ_cont` attaining `‖f - p_star‖ = E_n(f)`, retaining the
aliasing residual `‖p_star - unfetteredHyperinterp w x Φ p_star‖_{L^2(Ω, μ)}`. -/
theorem unfettered_hyperinterp_qmc_aliasing_bound_of_bestApproximant {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} (hΦ_cont : ∀ j, Continuous (Φ j)) {μ : Measure α} {Ω : Set α}
    [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l)
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hsum : ∑ l : κ, w l = (μ.restrict Ω).real Set.univ) {η : ℝ}
    (hMZ : HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) η) (hη0 : 0 ≤ η)
    (f : C(α, ℝ)) {p_star : C(α, ℝ)} (hp_star : p_star ∈ Quadrature.spanContinuous Φ hΦ_cont)
    (hp_err : ‖f - p_star‖ =
      Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f) :
    Real.sqrt (∫ a in Ω, (f a - unfetteredHyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (1 + η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) *
          Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f +
        Real.sqrt (∫ a in Ω, (p_star a - unfetteredHyperinterp w x Φ p_star a) ^ 2 ∂μ) := by
  simp only [unfetteredHyperinterp_eq_hyperinterp]
  exact Quadrature.l2_error_sub_hyperinterp_le_of_isBestSubspaceApproximant_of_sum_weights hw hΦ
    hsum hMZ.toHasWeakMZRelError hη0
    (fun p hp ↦ (Quadrature.mem_spanContinuous_iff Φ hΦ_cont p).mp hp) f
    f.continuous.aestronglyMeasurable hp_star hp_err

/-- Unfettered / QMC hyperinterpolation $L^2(\Omega, \mu)$ error bound with best uniform
approximant attainment: when `∑ l, w l = (μ.restrict Ω).real Set.univ` and `HasAccessoryMZBound`
holds on `span Φ` with `0 < η`, there exists `p_star ∈ spanContinuous Φ hΦ_cont` attaining
`‖f - p_star‖ = E_n(f)` and satisfying the `(1 + √(1 + η))` bound plus aliasing residual. -/
theorem unfettered_hyperinterp_qmc_aliasing_bound {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hΦ_cont : ∀ j, Continuous (Φ j)) {μ : Measure α} {Ω : Set α}
    [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l)
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hsum : ∑ l : κ, w l = (μ.restrict Ω).real Set.univ) {η : ℝ}
    (hMZ : HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) η) (hη0 : 0 < η)
    (f : C(α, ℝ)) :
    ∃ p_star ∈ Quadrature.spanContinuous Φ hΦ_cont,
      ‖f - p_star‖ = Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f ∧
      Real.sqrt (∫ a in Ω, (f a - unfetteredHyperinterp w x Φ f a) ^ 2 ∂μ) ≤
        (1 + Real.sqrt (1 + η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) *
            Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f +
          Real.sqrt (∫ a in Ω, (p_star a - unfetteredHyperinterp w x Φ p_star a) ^ 2 ∂μ) := by
  simp only [unfetteredHyperinterp_eq_hyperinterp]
  exact Quadrature.l2_error_sub_hyperinterp_le_bestSubspaceError_spanContinuous_of_sum_weights
    hΦ_cont hw hΦ hsum hMZ.toHasWeakMZRelError hη0.le f f.continuous.aestronglyMeasurable

end UnfetteredHyperinterpolationBounds

/-! ### 4. Proposition 1.1: Discrete Least-Squares $L^2(\Omega, \mu)$ Error Bounds
(, , , `MZ-new.tex:142–188`) -/

section LeastSquaresErrorBounds

/-- Weight-sum upper bound under `HasWeakMZProperty` when `1 ∈ V`: testing the weak MZ upper
bound on the constant function `1` yields `∑ l, w l ≤ B * (μ.restrict Ω).real Set.univ`. -/
theorem sum_weights_le_of_hasWeakMZProperty {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {w : κ → ℝ} {x : κ → α} {μ : Measure α} {Ω : Set α}
    {V : Submodule ℝ (α → ℝ)} {A B : ℝ} (hone : (fun _ : α ↦ (1 : ℝ)) ∈ V)
    (hMZ : HasWeakMZProperty w x μ Ω V A B) :
    ∑ l : κ, w l ≤ B * (μ.restrict Ω).real Set.univ := by
  simpa [Quadrature.quadInner_apply] using hMZ.toHasWeakMZBounds.le_upper hone

section CompactLeastSquares

variable {α κ ι : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Intermediate least-squares error chain bound: for any cubature rule with nonnegative weights
satisfying `HasWeakMZProperty` on `span Φ`,
`‖f - weightedLeastSquaresPoly w x Φ f‖_{L^2(Ω, μ)} ≤ (√μ(Ω) + √((∑ w_l) / A)) * E_n(f)`. -/
theorem least_squares_error_chain_bound {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hΦ_cont : ∀ j, Continuous (Φ j)) {μ : Measure α} {Ω : Set α}
    [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l)
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ) {A B : ℝ}
    (hMZ : HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) A B) (f : C(α, ℝ)) :
    Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
      (Real.sqrt ((μ.restrict Ω).real Set.univ) + Real.sqrt ((∑ l : κ, w l) / A)) *
        Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f := by
  set Vc := Quadrature.spanContinuous Φ hΦ_cont
  set En := Quadrature.bestSubspaceError Vc f
  have hEn_nn : 0 ≤ En := Quadrature.bestSubspaceError_nonneg Vc f
  have hfin : FiniteDimensional ℝ Vc :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨p, hp_Vc, hp_err⟩ := Quadrature.exists_bestSubspaceApproximant Vc f
  have hp_span : (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ) :=
    (Quadrature.mem_spanContinuous_iff Φ hΦ_cont p).mp hp_Vc
  have hbound (a : α) : |f a - p a| ≤ En := by
    rw [show En = ‖f - p‖ from hp_err.symm]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - p) a
  have hG : (cubatureGram w x Φ).PosDef := hMZ.posDef_cubatureGram hΦ
  have hp_fix : weightedLeastSquaresPoly w x Φ p = p :=
    weightedLeastSquaresPoly_eq_self hG hp_span
  have hres_eq (a : α) :
      f a - weightedLeastSquaresPoly w x Φ f a =
        (f a - p a) + weightedLeastSquaresPoly w x Φ (p - f) a := by
    have hsub := congrFun (weightedLeastSquaresPoly_sub w x Φ p f) a
    rw [hp_fix] at hsub
    dsimp only [Pi.sub_apply] at hsub
    linarith
  have hcont_fp : Continuous (fun a ↦ f a - p a) := f.continuous.sub p.continuous
  have hcont_ls : Continuous (weightedLeastSquaresPoly w x Φ (p - f)) :=
    continuous_weightedLeastSquaresPoly w x hΦ_cont (p - f)
  have hint_fp : IntegrableOn (fun a ↦ (f a - p a) ^ 2) Ω μ :=
    (hcont_fp.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ls : IntegrableOn (fun a ↦ (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2) Ω μ :=
    (hcont_ls.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_mul : IntegrableOn
      (fun a ↦ (f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a) Ω μ :=
    (hcont_fp.mul hcont_ls).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Real.sqrt (∫ a in Ω, (f a - p a) ^ 2 ∂μ) ≤
      Real.sqrt ((μ.restrict Ω).real Set.univ) * En := by
    have hle : ∫ a in Ω, (f a - p a) ^ 2 ∂μ ≤ (μ.restrict Ω).real Set.univ * En ^ 2 := by
      simpa [integral_const, smul_eq_mul] using
        integral_mono hint_fp (integrable_const (En ^ 2)) fun a ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound a) 2
    calc Real.sqrt (∫ a in Ω, (f a - p a) ^ 2 ∂μ)
        ≤ Real.sqrt ((μ.restrict Ω).real Set.univ * En ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((μ.restrict Ω).real Set.univ) * En := by
          rw [Real.sqrt_mul MeasureTheory.measureReal_nonneg, Real.sqrt_sq hEn_nn]
  have h2 : Real.sqrt (∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ) ≤
      Real.sqrt ((∑ l : κ, w l) / A) * En := by
    have hMZ_ls := (hMZ.2.2 _ (weightedLeastSquaresPoly_mem_span w x Φ (p - f))).2.1
    rw [domainL2NormSq_def] at hMZ_ls
    have hbessel := cubatureEval_sq_weightedLeastSquaresPoly_le hw hG (p - f)
    have hquad_pf : cubatureEval w x (fun z ↦ (p - f) z ^ 2) ≤ En ^ 2 * ∑ l : κ, w l := by
      rw [cubatureEval_sq_eq_quadInner]
      exact Quadrature.quadInner_self_le_const_mul hw x fun l ↦ by
        simpa [Pi.sub_apply, abs_sub_comm] using hbound (x l)
    have hA_pos : 0 < A := hMZ.1
    have hdiv : ∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ ≤
        ((∑ l : κ, w l) / A) * En ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]
      linarith [hMZ_ls.trans (hbessel.trans hquad_pf), mul_comm (En ^ 2) (∑ l : κ, w l),
        mul_comm A (∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ)]
    have hsum_nn : 0 ≤ ∑ l : κ, w l := Finset.sum_nonneg fun l _ ↦ hw l
    calc Real.sqrt (∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ)
        ≤ Real.sqrt (((∑ l : κ, w l) / A) * En ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt ((∑ l : κ, w l) / A) * En := by
          rw [Real.sqrt_mul (div_nonneg hsum_nn hA_pos.le), Real.sqrt_sq hEn_nn]
  have hcs : ∫ a in Ω, (f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a ∂μ ≤
      Real.sqrt (∫ a in Ω, (f a - p a) ^ 2 ∂μ) *
        Real.sqrt (∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ) := by
    set Iu := ∫ a in Ω, (f a - p a) ^ 2 ∂μ
    set Iv := ∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ
    set Iuv := ∫ a in Ω, (f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a ∂μ
    have hIu : 0 ≤ Iu := integral_nonneg fun _ ↦ sq_nonneg _
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * Iu + 2 * t * Iuv + Iv := by
      have hnn : 0 ≤
          ∫ a in Ω, (t * (f a - p a) + weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun a ↦ (t * (f a - p a) + weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2) =
          fun a ↦ (t ^ 2 * (f a - p a) ^ 2 +
            (2 * t) * ((f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a)) +
            (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 := by ext a; ring
      have h12 : IntegrableOn (fun a ↦ t ^ 2 * (f a - p a) ^ 2 +
          (2 * t) * ((f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a)) Ω μ :=
        (hint_fp.const_mul (t ^ 2)).add (hint_mul.const_mul (2 * t))
      rw [hexp, integral_add h12 hint_ls,
        integral_add (hint_fp.const_mul (t ^ 2)) (hint_mul.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      linarith
    have hsq_le : Iuv ^ 2 ≤ Iu * Iv := by
      rcases eq_or_lt_of_le hIu with h0 | hpos
      · by_contra hgt; push Not at hgt
        rw [← h0, zero_mul] at hgt
        have hne : Iuv ≠ 0 := pow_ne_zero 2 hgt.ne' |> mt (fun h ↦ by simp [h])
        have ht := hquad (-(Iv + 1) / (2 * Iuv))
        rw [← h0, mul_zero, zero_add,
          show 2 * (-(Iv + 1) / (2 * Iuv)) * Iuv + Iv = -1 by field_simp [hne]; ring] at ht
        linarith
      · have hmul := mul_nonneg (hquad (-Iuv / Iu)) hpos.le
        have hid : ((-Iuv / Iu) ^ 2 * Iu + 2 * (-Iuv / Iu) * Iuv + Iv) * Iu =
            Iv * Iu - Iuv ^ 2 := by field_simp [hpos.ne']; ring
        linarith [hmul, hid, mul_comm Iv Iu]
    calc Iuv ≤ |Iuv| := le_abs_self Iuv
      _ = Real.sqrt (Iuv ^ 2) := (Real.sqrt_sq_eq_abs Iuv).symm
      _ ≤ Real.sqrt (Iu * Iv) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt Iu * Real.sqrt Iv := Real.sqrt_mul hIu Iv
  have htri : Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
      Real.sqrt (∫ a in Ω, (f a - p a) ^ 2 ∂μ) +
        Real.sqrt (∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hexp_fn : (fun a ↦ (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2) =
        fun a ↦ ((f a - p a) ^ 2 +
          2 * ((f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a)) +
          (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 := by ext a; rw [hres_eq a]; ring
    have h12 : IntegrableOn (fun a ↦ (f a - p a) ^ 2 +
        2 * ((f a - p a) * weightedLeastSquaresPoly w x Φ (p - f) a)) Ω μ :=
      hint_fp.add (hint_mul.const_mul 2)
    rw [hexp_fn, integral_add h12 hint_ls, integral_add hint_fp (hint_mul.const_mul 2),
      integral_const_mul]
    have hsq1 := Real.sq_sqrt
      (integral_nonneg (μ := μ.restrict Ω) fun a : α ↦ sq_nonneg (f a - p a))
    have hsq2 := Real.sq_sqrt
      (integral_nonneg (μ := μ.restrict Ω) fun a : α ↦
        sq_nonneg (weightedLeastSquaresPoly w x Φ (p - f) a))
    nlinarith
  calc Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ)
      ≤ Real.sqrt (∫ a in Ω, (f a - p a) ^ 2 ∂μ) +
          Real.sqrt (∫ a in Ω, (weightedLeastSquaresPoly w x Φ (p - f) a) ^ 2 ∂μ) := htri
    _ ≤ Real.sqrt ((μ.restrict Ω).real Set.univ) * En +
          Real.sqrt ((∑ l : κ, w l) / A) * En := add_le_add h1 h2
    _ = (Real.sqrt ((μ.restrict Ω).real Set.univ) + Real.sqrt ((∑ l : κ, w l) / A)) * En := by
        ring

/-- Discrete weighted least-squares $L^2(\Omega, \mu)$ error bounds under `HasWeakMZProperty`:
establishes the weight-sum bound `∑ l, w l ≤ B * μ(Ω)`, the general condition-number and
`(1 + η)/(1 - η)` bounds (valid without exactness on constants), and the refined `1 / √A` and
`1 / √(1 - η)` bounds when `∑ l, w l = μ(Ω)`. -/
theorem proposition_1_1_least_squares_error {w : κ → ℝ} {x : κ → α} {μ : Measure α} {Ω : Set α}
    [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l) {Φ : ι → α → ℝ}
    (hΦ_cont : ∀ j, Continuous (Φ j)) (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ)) {A B : ℝ}
    (hMZ : HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) A B) (f : C(α, ℝ)) :
    let η := mzRelBoundConst A B
    let E_n := Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f
    (∑ l : κ, w l ≤ B * (μ.restrict Ω).real Set.univ) ∧
      (Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
        (1 + Real.sqrt (cubatureGram w x Φ).l2CondNumber) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n) ∧
      (η < 1 →
        (1 + Real.sqrt (cubatureGram w x Φ).l2CondNumber) *
            Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ≤
          (1 + Real.sqrt ((1 + η) / (1 - η))) *
            Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ∧
        Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
          (1 + Real.sqrt ((1 + η) / (1 - η))) *
            Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n) ∧
      (∑ l : κ, w l = (μ.restrict Ω).real Set.univ →
        Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
          (1 + 1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n) ∧
      (∑ l : κ, w l = (μ.restrict Ω).real Set.univ → η < 1 →
        (1 + 1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ≤
          (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ∧
        Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
          (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n) := by
  intro η E_n
  have hsum_le : ∑ l : κ, w l ≤ B * (μ.restrict Ω).real Set.univ :=
    sum_weights_le_of_hasWeakMZProperty hone hMZ
  have hV : ∀ p ∈ Quadrature.spanContinuous Φ hΦ_cont,
      (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ) :=
    fun p hp ↦ (Quadrature.mem_spanContinuous_iff Φ hΦ_cont p).mp hp
  have hAle : A ≤ Quadrature.mzLowerConst w x Φ :=
    ((Quadrature.hasWeakMZBounds_span_iff hΦ).mp hMZ.toHasWeakMZBounds).1
  have hAstar : 0 < Quadrature.mzLowerConst w x Φ := hMZ.1.trans_le hAle
  have hEn_nn : 0 ≤ E_n := Quadrature.bestSubspaceError_nonneg _ f
  have hmul_nn : 0 ≤ Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by positivity
  have halt1 : Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (cubatureGram w x Φ).l2CondNumber) *
        Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
    rw [weightedLeastSquaresPoly_eq_lsApprox, cubatureGram_eq_massMatrix]
    exact Quadrature.l2_error_sub_lsApprox_le_l2CondNumber_bestSubspaceError hw hΦ hAstar hone hV
      f f.continuous.aestronglyMeasurable
  have halt2 : η < 1 →
      (1 + Real.sqrt (cubatureGram w x Φ).l2CondNumber) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ≤
        (1 + Real.sqrt ((1 + η) / (1 - η))) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ∧
      Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
        (1 + Real.sqrt ((1 + η) / (1 - η))) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
    intro hη
    have h1sub_pos : 0 < 1 - η := sub_pos.mpr hη
    have hA_ge : 1 - η ≤ A := one_sub_mzRelBoundConst_le_left A B
    have hB_le : B ≤ 1 + η := right_le_one_add_mzRelBoundConst A B
    have hcond_le : (cubatureGram w x Φ).l2CondNumber ≤ (1 + η) / (1 - η) :=
      (hMZ.l2CondNumber_cubatureGram_le hΦ).trans
        (div_le_div₀ (by linarith [hMZ.2.1]) hB_le h1sub_pos hA_ge)
    have hstep : (1 + Real.sqrt (cubatureGram w x Φ).l2CondNumber) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ≤
        (1 + Real.sqrt ((1 + η) / (1 - η))) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
      have hsqrt := Real.sqrt_le_sqrt hcond_le
      nlinarith
    exact ⟨hstep, halt1.trans hstep⟩
  have herr1 : ∑ l : κ, w l = (μ.restrict Ω).real Set.univ →
      Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
        (1 + 1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
    intro hsum
    have hchain := least_squares_error_chain_bound hΦ_cont hw hΦ hMZ f
    have hdiv_sqrt : Real.sqrt ((∑ l : κ, w l) / A) =
        (1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) := by
      rw [hsum, Real.sqrt_div MeasureTheory.measureReal_nonneg]
      ring
    calc Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ)
        ≤ (Real.sqrt ((μ.restrict Ω).real Set.univ) + Real.sqrt ((∑ l : κ, w l) / A)) * E_n :=
          hchain
      _ = (1 + 1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
          rw [hdiv_sqrt]; ring
  have herr2 : ∑ l : κ, w l = (μ.restrict Ω).real Set.univ → η < 1 →
      (1 + 1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ≤
        (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ∧
      Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
        (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
    intro hsum hη
    have h1sub_pos : 0 < 1 - η := sub_pos.mpr hη
    have hA_ge : 1 - η ≤ A := one_sub_mzRelBoundConst_le_left A B
    have hinv_le : 1 / Real.sqrt A ≤ 1 / Real.sqrt (1 - η) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1sub_pos) (Real.sqrt_le_sqrt hA_ge)
    have hstep : (1 + 1 / Real.sqrt A) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n ≤
        (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
      nlinarith
    exact ⟨hstep, (herr1 hsum).trans hstep⟩
  exact ⟨hsum_le, halt1, halt2, herr1, herr2⟩

/-- Accessory weak MZ form of the discrete weighted least-squares $L^2(\Omega, \mu)$ error bounds:
under `HasAccessoryMZBound` on `span Φ` with `0 ≤ η` and `η < 1`, establishes both the general
`(1 + √((1 + η) / (1 - η)))` bound and the constant-exact `(1 + 1 / √(1 - η))` refinement. -/
theorem least_squares_error_of_accessoryMZBound {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {Ω : Set α} [IsFiniteMeasure (μ.restrict Ω)] (hw : ∀ l, 0 ≤ w l) {Φ : ι → α → ℝ}
    (hΦ_cont : ∀ j, Continuous (Φ j)) (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ)) {η : ℝ}
    (hMZ : HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) η)
    (hη0 : 0 ≤ η) (hη : η < 1) (f : C(α, ℝ)) :
    let E_n := Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f
    (∑ l : κ, w l ≤ (1 + η) * (μ.restrict Ω).real Set.univ) ∧
      (Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
        (1 + Real.sqrt ((1 + η) / (1 - η))) *
          Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n) ∧
      (∑ l : κ, w l = (μ.restrict Ω).real Set.univ →
        Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
          (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n) := by
  intro E_n
  have hweak : HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) (1 - η) (1 + η) :=
    hMZ.hasWeakMZProperty hη0 hη
  have hsum_le : ∑ l : κ, w l ≤ (1 + η) * (μ.restrict Ω).real Set.univ :=
    sum_weights_le_of_hasWeakMZProperty hone hweak
  have hV : ∀ p ∈ Quadrature.spanContinuous Φ hΦ_cont,
      (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ) :=
    fun p hp ↦ (Quadrature.mem_spanContinuous_iff Φ hΦ_cont p).mp hp
  have hgen : Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt ((1 + η) / (1 - η))) *
        Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
    rw [weightedLeastSquaresPoly_eq_lsApprox]
    exact Quadrature.l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZRelError hw hΦ
      hMZ.toHasWeakMZRelError hη hone hV f f.continuous.aestronglyMeasurable
  have hexact_ref : ∑ l : κ, w l = (μ.restrict Ω).real Set.univ →
      Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
        (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n := by
    intro hsum
    rw [weightedLeastSquaresPoly_eq_lsApprox]
    exact Quadrature.l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZRelError_of_sum_weights
      hw hΦ hsum hMZ.toHasWeakMZRelError hη hV f f.continuous.aestronglyMeasurable
  exact ⟨hsum_le, hgen, hexact_ref⟩

end CompactLeastSquares

end LeastSquaresErrorBounds

/-! ### 5. Remark 1.1: Comparison of Least-Squares Projection and Unfettered Hyperinterpolation
(`MZ-new.tex:190–193`) -/

section RemarkComparison

variable {α κ ι : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Comparison between discrete weighted least squares and unfettered hyperinterpolation for
`η < 1`:
(1) for any subspace `W ≤ spanContinuous Φ hΦ_cont` (`k ≤ n`), `E_n(f) ≤ E_k(f)`, so the
constant-exact least-squares error bound `(1 + 1 / √(1 - η)) √μ(Ω) E_n(f)` does not exceed the
partially exact hyperinterpolation error bound `(1 + 1 / √(1 - η)) √μ(Ω) E_k(f)`;
(2) when `(cubatureGram w x Φ).PosDef`, `weightedLeastSquaresPoly w x Φ` has zero $L^2(\Omega, \mu)$
aliasing error on `span Φ`, whereas whenever `0 < optimalMZRelConst w x Φ`, there exists
`p ∈ Submodule.span ℝ (Set.range Φ)` with `unfetteredHyperinterp w x Φ p ≠ p` and strictly
positive $L^2(\Omega, \mu)$ aliasing residual. -/
theorem remark_1_1_ls_vs_hyperinterp {w : κ → ℝ} {x : κ → α} {μ : Measure α} {Ω : Set α}
    {Φ : ι → α → ℝ} (hΦ_cont : ∀ j, Continuous (Φ j))
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ) {W : Submodule ℝ C(α, ℝ)}
    (hW : W ≤ Quadrature.spanContinuous Φ hΦ_cont) {η : ℝ} (hη : η < 1) :
    let E_n := fun f : C(α, ℝ) ↦
      Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f
    let E_k := fun f : C(α, ℝ) ↦ Quadrature.bestSubspaceError W f
    (∀ f : C(α, ℝ), E_n f ≤ E_k f ∧
      (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_n f ≤
        (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) * E_k f) ∧
      ((cubatureGram w x Φ).PosDef →
        ∀ p ∈ Submodule.span ℝ (Set.range Φ),
          Real.sqrt (∫ a in Ω, (p a - weightedLeastSquaresPoly w x Φ p a) ^ 2 ∂μ) = 0) ∧
      (0 < optimalMZRelConst w x Φ →
        ∃ p ∈ Submodule.span ℝ (Set.range Φ),
          unfetteredHyperinterp w x Φ p ≠ p ∧
          0 < Real.sqrt (∫ a in Ω, (p a - unfetteredHyperinterp w x Φ p a) ^ 2 ∂μ)) := by
  intro E_n E_k
  refine ⟨fun f ↦ ?_, fun hG p hp ↦ ?_, fun hpos ↦ ?_⟩
  · have hmono : E_n f ≤ E_k f := Quadrature.bestSubspaceError_mono hW f
    have h1_pos : 0 < 1 + 1 / Real.sqrt (1 - η) :=
      add_pos zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr hη)))
    have hpref_nn : 0 ≤ (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) :=
      mul_nonneg h1_pos.le (Real.sqrt_nonneg _)
    exact ⟨hmono, mul_le_mul_of_nonneg_left hmono hpref_nn⟩
  · rw [weightedLeastSquaresPoly_eq_self hG hp]
    simp
  · rw [optimalMZRelConst_def] at hpos
    have hlin : LinearIndependent ℝ Φ := linearIndependent_of_isL2Orthonormal hΦ
    obtain ⟨p, hp, hne⟩ :=
      Quadrature.exists_hyperinterp_ne_of_linearIndependent_of_mzRelConst_pos hlin hpos
    rw [← unfetteredHyperinterp_eq_hyperinterp] at hne
    refine ⟨p, hp, hne, ?_⟩
    have hdiff_mem : p - unfetteredHyperinterp w x Φ p ∈ Submodule.span ℝ (Set.range Φ) := by
      rw [unfetteredHyperinterp_eq_hyperinterp]
      exact Submodule.sub_mem _ hp (Quadrature.hyperinterp_mem_span w x Φ p)
    rw [Submodule.mem_span_range_iff_exists_fun] at hdiff_mem
    obtain ⟨d, hd⟩ := hdiff_mem
    have hd_ne : d ≠ 0 := fun hd0 ↦
      hne (sub_eq_zero.mp (by rw [← hd, hd0]; simp)).symm
    obtain ⟨j, hj⟩ : ∃ j : ι, d j ≠ 0 := Function.ne_iff.mp hd_ne
    have hfun : (fun a ↦ (p a - unfetteredHyperinterp w x Φ p a) ^ 2) =
        fun a ↦ (∑ i : ι, d i * Φ i a) ^ 2 := by
      ext a; simpa [Finset.sum_apply, smul_eq_mul] using congrArg (· ^ 2) (congrFun hd.symm a)
    have hint_eq : ∫ a in Ω, (p a - unfetteredHyperinterp w x Φ p a) ^ 2 ∂μ = d ⬝ᵥ d := by
      rw [hfun]; exact Quadrature.integral_sq_sum_smul hΦ d
    rw [hint_eq]
    exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (d i))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩)

end RemarkComparison

/-- Strict superiority of the constant-exact least-squares estimate over the partially exact
hyperinterpolation estimate on `spanContinuous Φ hΦ_cont \ W` (`k < n`) for `η < 1`: for every
`f ∈ spanContinuous Φ hΦ_cont` with `f ∉ W`, the least-squares error bound vanishes while the
`W`-subspace hyperinterpolation error bound is strictly positive whenever `μ(Ω) > 0`. -/
theorem remark_1_1_strict_improvement_on_span {α ι : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [Finite ι] {Φ : ι → α → ℝ} (hΦ_cont : ∀ j, Continuous (Φ j))
    {μ : Measure α} {Ω : Set α} (hμ : 0 < (μ.restrict Ω).real Set.univ)
    {W : Submodule ℝ C(α, ℝ)} [FiniteDimensional ℝ W] {η : ℝ} (hη : η < 1) {f : C(α, ℝ)}
    (hf_span : f ∈ Quadrature.spanContinuous Φ hΦ_cont) (hf_notW : f ∉ W) :
    (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) *
        Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f = 0 ∧
      0 < (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt ((μ.restrict Ω).real Set.univ) *
        Quadrature.bestSubspaceError W f := by
  have hfin_span : FiniteDimensional ℝ (Quadrature.spanContinuous Φ hΦ_cont) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hEn0 : Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f = 0 :=
    (Quadrature.bestSubspaceError_eq_zero_iff _ f).mpr hf_span
  have hEk_ne : Quadrature.bestSubspaceError W f ≠ 0 :=
    mt (Quadrature.bestSubspaceError_eq_zero_iff W f).mp hf_notW
  have hEk_pos : 0 < Quadrature.bestSubspaceError W f :=
    lt_of_le_of_ne (Quadrature.bestSubspaceError_nonneg W f) hEk_ne.symm
  have h1_pos : 0 < 1 + 1 / Real.sqrt (1 - η) :=
    add_pos zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr hη)))
  exact ⟨by rw [hEn0, mul_zero], mul_pos (mul_pos h1_pos (Real.sqrt_pos.mpr hμ)) hEk_pos⟩

/-! ### 6. Intended-Domain Non-Vacuity Witness on $[-1, 1]$ with Legendre Basis -/

section IntervalLegendreWitness

/-- Intended-domain joint satisfiability witness on the compact interval $\Omega = [-1, 1]$ with
Lebesgue measure, degree-$1$ orthonormal Legendre basis $\{1/\sqrt{2}, \sqrt{3/2}\,x\}$, and the
positive-weight $3$-point rule at $(-1/2, 0, 1/2)$ with weights $2/3$: verifies simultaneously
`IsL2Orthonormal`, `HasWeakMZProperty` with $(A, B) = (1/2, 1)$ and $\eta = 1/2 < 1$,
`optimalMZRelConst > 0`, genuine $L^2(\Omega, \mu)$ integrability and least-squares error bound on
$f(t) = t^2$, and non-zero hyperinterpolation aliasing residual on `span Φ`. -/
theorem section_1_interval_legendre_witness :
    let α := Set.Icc (-1 : ℝ) 1
    let μ : Measure α := Measure.comap Subtype.val (volume : Measure ℝ)
    let Ω : Set α := Set.univ
    let w : Fin 3 → ℝ := fun _ ↦ 2 / 3
    let x : Fin 3 → α :=
      ![⟨-1 / 2, show (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num⟩,
        ⟨0, show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num⟩,
        ⟨1 / 2, show (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num⟩]
    let Φ : Fin 2 → α → ℝ :=
      fun j a ↦ if j = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * (a : ℝ)
    let f : C(α, ℝ) := ⟨fun a ↦ (a : ℝ) ^ 2, continuous_subtype_val.pow 2⟩
    (∀ l, 0 < w l) ∧
      ∑ l, w l = (μ.restrict Ω).real Set.univ ∧
      Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ ∧
      HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) (1 / 2) 1 ∧
      mzRelBoundConst (1 / 2) 1 = 1 / 2 ∧
      (IntegrableOn (fun a ↦ (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2) Ω μ ∧
        Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
          (1 + 1 / Real.sqrt (1 - 1 / 2)) * Real.sqrt (2 : ℝ) * ‖f‖) ∧
      (0 < optimalMZRelConst w x Φ ∧
        ∃ p ∈ Submodule.span ℝ (Set.range Φ),
          weightedLeastSquaresPoly w x Φ p = p ∧
          unfetteredHyperinterp w x Φ p ≠ p ∧
          0 < Real.sqrt (∫ a in Ω, (p a - unfetteredHyperinterp w x Φ p a) ^ 2 ∂μ)) := by
  intro α μ Ω w x Φ f
  have hmeas_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
  have hfin : IsFiniteMeasure (μ.restrict Ω) := by
    rw [Measure.restrict_univ]
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hmeas_Icc.subtype_image ht) volume MeasurableSet.univ,
      Subtype.coe_image_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hint_eq (g : ℝ → ℝ) :
      ∫ a : α, g (a : ℝ) ∂(μ.restrict Ω) = ∫ t in (-1 : ℝ)..1, g t := by
    rw [Measure.restrict_univ, integral_subtype_comap hmeas_Icc,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hμ_univ : (μ.restrict Ω).real Set.univ = 2 := by
    have h1 := hint_eq (fun _ ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const] at h1
    linarith
  have hw_pos : ∀ l : Fin 3, 0 < w l := fun _ ↦ by dsimp [w]; norm_num
  have hsum : ∑ l : Fin 3, w l = (μ.restrict Ω).real Set.univ := by
    rw [hμ_univ, Fin.sum_univ_three]; dsimp [w]; norm_num
  have hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ) := by
    have hmem : Real.sqrt 2 • Φ 0 ∈ Submodule.span ℝ (Set.range Φ) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have heq : Real.sqrt 2 • Φ 0 = fun _ : α ↦ (1 : ℝ) := by
      ext a; dsimp [Φ]; rw [mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]
    rwa [← heq]
  have hΦ_cont : ∀ j : Fin 2, Continuous (Φ j) := fun j ↦ by
    fin_cases j <;> dsimp [Φ] <;> fun_prop
  have h01_int : ∫ a : α, Φ 0 a * Φ 1 a ∂(μ.restrict Ω) = 0 := by
    dsimp only [Φ]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hint_eq (fun t ↦ (1 / Real.sqrt 2) * (Real.sqrt (3 / 2) * t)),
      show (fun t : ℝ ↦ (1 / Real.sqrt 2) * (Real.sqrt (3 / 2) * t)) =
        fun t ↦ ((1 / Real.sqrt 2) * Real.sqrt (3 / 2)) * t by ext t; ring,
      intervalIntegral.integral_const_mul]
    simp
  have hΦ_orth : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ := by
    refine Quadrature.IsL2Orthonormal.of_ite (fun i j ↦
      ((hΦ_cont i).mul (hΦ_cont j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (fun i j ↦ ?_)
    fin_cases i <;> fin_cases j
    · dsimp only [Φ]; simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [hint_eq (fun _ ↦ (1 / Real.sqrt 2) * (1 / Real.sqrt 2)),
        intervalIntegral.integral_const, smul_eq_mul,
        div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · simpa using h01_int
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte]
      simpa [mul_comm] using h01_int
    · dsimp only [Φ]; simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [hint_eq (fun t ↦ (Real.sqrt (3 / 2) * t) * (Real.sqrt (3 / 2) * t)),
        show (fun t : ℝ ↦ (Real.sqrt (3 / 2) * t) * (Real.sqrt (3 / 2) * t)) =
          fun t ↦ (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) * t ^ 2 by ext t; ring,
        intervalIntegral.integral_const_mul, Real.mul_self_sqrt (by norm_num), integral_pow]
      norm_num
  have hG00 : Quadrature.quadInner w x (Φ 0) (Φ 0) = 1 := by
    rw [Quadrature.quadInner_apply, Fin.sum_univ_three]; dsimp only [w, Φ]
    simp only [Fin.isValue, ↓reduceIte]
    linarith [show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]]
  have hG11 : Quadrature.quadInner w x (Φ 1) (Φ 1) = 1 / 2 := by
    rw [Quadrature.quadInner_apply, Fin.sum_univ_three]; dsimp only [w, x, Φ]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
  have hG01 : Quadrature.quadInner w x (Φ 0) (Φ 1) = 0 := by
    rw [Quadrature.quadInner_apply, Fin.sum_univ_three]; dsimp only [w, x, Φ]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hMZ : HasWeakMZProperty w x μ Ω (Submodule.span ℝ (Set.range Φ)) (1 / 2) 1 := by
    rw [hasWeakMZProperty_iff]
    refine ⟨by norm_num, by norm_num, fun p hp ↦ ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, rfl⟩ := hp
    have hfun : (fun a : α ↦ (∑ j : Fin 2, c j • Φ j) a ^ 2) =
        fun a ↦ (∑ j : Fin 2, c j * Φ j a) ^ 2 := by ext a; simp [Finset.sum_apply, smul_eq_mul]
    have hint : IntegrableOn (fun a : α ↦ (∑ j : Fin 2, c j • Φ j) a ^ 2) Ω μ := by
      rw [IntegrableOn, hfun]; exact Quadrature.integrable_sq_sum_smul hΦ_orth c
    have hI : domainL2NormSq μ Ω (∑ j : Fin 2, c j • Φ j) = c 0 ^ 2 + c 1 ^ 2 := by
      rw [domainL2NormSq_def, hfun, Quadrature.integral_sq_sum_smul hΦ_orth c, dotProduct,
        Fin.sum_univ_two]; ring
    have hS : cubatureEval w x (fun a ↦ (∑ j : Fin 2, c j • Φ j) a ^ 2) =
        c 0 ^ 2 + (1 / 2) * c 1 ^ 2 := by
      rw [cubatureEval_sq_eq_quadInner, Fin.sum_univ_two, Quadrature.quadInner_add_left,
        Quadrature.quadInner_add_right, Quadrature.quadInner_add_right,
        Quadrature.quadInner_smul_left, Quadrature.quadInner_smul_right,
        Quadrature.quadInner_smul_left, Quadrature.quadInner_smul_right,
        Quadrature.quadInner_smul_left, Quadrature.quadInner_smul_right,
        Quadrature.quadInner_smul_left, Quadrature.quadInner_smul_right,
        Quadrature.quadInner_comm w x (Φ 1) (Φ 0), hG00, hG01, hG11]
      ring
    refine ⟨hint, ?_, ?_⟩ <;> rw [hI, hS] <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  have hη_eq : mzRelBoundConst (1 / 2) 1 = 1 / 2 := by rw [mzRelBoundConst_def]; norm_num
  have hrel_pos : 0 < optimalMZRelConst w x Φ := by
    rw [optimalMZRelConst_def]
    by_contra hle
    have horth := (Quadrature.mzRelConst_eq_zero_iff w x Φ).mp
      (le_antisymm (not_lt.mp hle) (Quadrature.mzRelConst_nonneg w x Φ))
    linarith [horth.quadInner_self 1, hG11]
  have hint_ls : IntegrableOn (fun a ↦ (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2) Ω μ :=
    integrableOn_sq_sub_weightedLeastSquaresPoly w x hΦ_cont μ Ω f
  have hprop := proposition_1_1_least_squares_error (fun l ↦ (hw_pos l).le) hΦ_cont hΦ_orth
    hone hMZ f
  have hls_bound : Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (1 - 1 / 2)) * Real.sqrt (2 : ℝ) * ‖f‖ := by
    have href := (hprop.2.2.2.2 hsum (by rw [hη_eq]; norm_num)).2
    rw [hη_eq, hμ_univ] at href
    have hEn_le : Quadrature.bestSubspaceError (Quadrature.spanContinuous Φ hΦ_cont) f ≤ ‖f‖ :=
      Quadrature.bestSubspaceError_le_norm _ f
    exact href.trans (mul_le_mul_of_nonneg_left hEn_le (by positivity))
  have hG_pd : (cubatureGram w x Φ).PosDef := hMZ.posDef_cubatureGram hΦ_orth
  obtain ⟨_, _, halias⟩ :=
    remark_1_1_ls_vs_hyperinterp (w := w) (x := x) hΦ_cont hΦ_orth (le_rfl)
      (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p, hp, hne, halias_pos⟩ := halias hrel_pos
  exact ⟨hw_pos, hsum, hΦ_orth, hMZ, hη_eq, ⟨hint_ls, hls_bound⟩,
    ⟨hrel_pos, p, hp, weightedLeastSquaresPoly_eq_self hG_pd hp, hne, halias_pos⟩⟩

end IntervalLegendreWitness

end Papers.arxiv_2601_04708

end
