module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Jiang, Ke Tang, Zhe Zhang, "Optimal
   Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and
   Smoothness", arXiv:2607.11878, https://arxiv.org/abs/2607.11878. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import PaperLib.Optimization.Conic.Duality

/-!
# Affine W-Certificates, Growth Conditions, and Slater Projection Aggregation

This module formalizes the convex optimization setup, first-order subgradient and linear-model
oracles, Hölder smoothness and growth assumptions, automatic two-point modulus initialization,
affine W-certificate geometry, and Slater affine-cut projection aggregation in Lean with standard
axioms for `arXiv:2607.11878`.

## Main declarations

- **Problem setup, linear models, and affine minorants**:
  - `Papers.«arxiv-2607.11878».optSet`, `Papers.«arxiv-2607.11878».optVal`,
    `Papers.«arxiv-2607.11878».initSublevelSet`
  - `Papers.«arxiv-2607.11878».IsSubgradOracleOn`, `Papers.«arxiv-2607.11878».linearModel`,
    `Papers.«arxiv-2607.11878».IsAffineMinorantOn`
- **Regularity assumptions and automatic two-point initialization**:
  - `Papers.«arxiv-2607.11878».IsLipschitzModelErrorOn`,
    `Papers.«arxiv-2607.11878».IsHolderSmoothOn`,
    `Papers.«arxiv-2607.11878».IsHolderSmoothOracleOn`
  - `Papers.«arxiv-2607.11878».HasPointwiseQG`, `Papers.«arxiv-2607.11878».HasQuadraticGrowthOn`,
    `Papers.«arxiv-2607.11878».HasHolderGrowthOn`
  - `Papers.«arxiv-2607.11878».twoPointMu0`, `Papers.«arxiv-2607.11878».twoPointCenter`,
    `Papers.«arxiv-2607.11878».muStar_le_twoPointMu0`
- **Affine W-certificates and optimality-gap bounds**:
  - `Papers.«arxiv-2607.11878».awayRadius`, `Papers.«arxiv-2607.11878».descentSlowness`,
    `Papers.«arxiv-2607.11878».descentSlowness_mono`
  - `Papers.«arxiv-2607.11878».gap_le_of_descentSlowness`,
    `Papers.«arxiv-2607.11878».gap_le_of_descentSlowness_real`,
    `Papers.«arxiv-2607.11878».IsWCertificate`, `Papers.«arxiv-2607.11878».IsCertifiedGap`,
    `Papers.«arxiv-2607.11878».IsCertifiedGap.gap_le_four_mul`,
    `Papers.«arxiv-2607.11878».gap_le_of_isWCertificate`,
    `Papers.«arxiv-2607.11878».gap_le_delta_of_isWCertificate`
- **Pythagorean three-point inequality and Slater affine-cut projection aggregation**:
  - `Papers.«arxiv-2607.11878».norm_sub_metricProj_sq_add_le`,
    `Papers.«arxiv-2607.11878».exists_slater_affine_aggregate`,
    `Papers.«arxiv-2607.11878».slaterAggregate`,
    `Papers.«arxiv-2607.11878».slaterAggregate_spec`,
    `Papers.«arxiv-2607.11878».descentSlowness_slaterAggregate_sq`
- **Canonical benchmark verification**:
  - `Papers.«arxiv-2607.11878».quadratic_benchmark_nonvacuous`

## Source correspondence

- Sections 1, 1.2, 3, 4: `optSet`, `optVal`, `initSublevelSet`, `IsSubgradOracleOn`, `linearModel`,
  `IsAffineMinorantOn`, `IsLipschitzModelErrorOn`, `HasQuadraticGrowthOn`, `IsHolderSmoothOn`,
  `HasHolderGrowthOn`, `twoPointMu0`, `twoPointCenter`, `muStar_le_twoPointMu0`.
- Section 2: `awayRadius` and `descentSlowness`, `descentSlowness_mono`,
  `gap_le_of_descentSlowness`, `IsWCertificate`, `gap_le_of_isWCertificate`,
  `gap_le_delta_of_isWCertificate`, `IsCertifiedGap`, `IsCertifiedGap.gap_le_four_mul`.
- Sections 3.1 and 4: `norm_sub_metricProj_sq_add_le`, `exists_slater_affine_aggregate`,
  `slaterAggregate_spec`, and `descentSlowness_slaterAggregate_sq`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_11878

/-! ### Section 1 — Optimization Problem Setup, Regularity, and Two-Point Initialization -/

section ProblemSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of constrained minimizers `X* = {x ∈ X | ∀ y ∈ X, f x ≤ f y}` of `f` over `X`. -/
def optSet (X : Set E) (f : E → ℝ) : Set E := {x ∈ X | IsMinOn f X x}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `optSet`. -/
theorem optSet_def (X : Set E) (f : E → ℝ) : optSet X f = {x ∈ X | IsMinOn f X x} := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Membership in `optSet X f` holds iff `x ∈ X` and `f x ≤ f y` for all `y ∈ X`. -/
@[simp, grind =]
theorem mem_optSet_iff {X : Set E} {f : E → ℝ} {x : E} :
    x ∈ optSet X f ↔ x ∈ X ∧ ∀ y ∈ X, f x ≤ f y := by simp [optSet_def, isMinOn_iff]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Every minimizer in `optSet X f` belongs to the feasible set `X`. -/
theorem optSet_subset (X : Set E) (f : E → ℝ) : optSet X f ⊆ X := fun _ hx ↦ hx.1

/-- For a convex function `f` on a convex set `X`, the minimizer set `optSet X f` is convex. -/
theorem convex_optSet {X : Set E} {f : E → ℝ} (hX : Convex ℝ X) (hf : ConvexOn ℝ X f) :
    Convex ℝ (optSet X f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_optSet_iff] at hx hy ⊢
  refine ⟨hX hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  calc
    f (a • x + b • y) ≤ a • f x + b • f y := hf.2 hx.1 hy.1 ha hb hab
    _ = a * f x + b * f y := by simp [smul_eq_mul]
    _ ≤ a * f z + b * f z := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)
    _ = f z := by rw [← add_mul, hab, one_mul]

/-- The optimal objective value `f* = inf_{x ∈ X} f(x)`. -/
def optVal (X : Set E) (f : E → ℝ) : ℝ := sInf (f '' X)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `optVal`. -/
theorem optVal_def (X : Set E) (f : E → ℝ) : optVal X f = sInf (f '' X) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- At any minimizer `x ∈ optSet X f`, `optVal X f` equals `f x`. -/
theorem optVal_eq_apply {X : Set E} {f : E → ℝ} {x : E} (hx : x ∈ optSet X f) :
    optVal X f = f x := by
  rw [mem_optSet_iff] at hx
  have hleast : IsLeast (f '' X) (f x) :=
    ⟨⟨x, hx.1, rfl⟩, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ hx.2 y hy⟩
  rw [optVal_def, hleast.csInf_eq]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- When `optSet X f` is nonempty, `optVal X f ≤ f y` for every `y ∈ X`. -/
theorem optVal_le {X : Set E} {f : E → ℝ} (hXstar : (optSet X f).Nonempty) {y : E}
    (hy : y ∈ X) : optVal X f ≤ f y := by
  obtain ⟨xStar, hxStar⟩ := hXstar
  rw [optVal_eq_apply hxStar]
  exact (mem_optSet_iff.mp hxStar).2 y hy

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- When `optSet X f` is nonempty, the optimality gap `f y - optVal X f` is nonnegative on `X`. -/
theorem sub_optVal_nonneg {X : Set E} {f : E → ℝ} (hXstar : (optSet X f).Nonempty) {y : E}
    (hy : y ∈ X) : 0 ≤ f y - optVal X f := sub_nonneg.mpr (optVal_le hXstar hy)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- When `optSet X f` is nonempty, a feasible point `x ∈ X` lies in `optSet X f` iff
`f x = optVal X f`. -/
theorem mem_optSet_iff_eq_optVal {X : Set E} {f : E → ℝ} (hXstar : (optSet X f).Nonempty)
    {x : E} (hx : x ∈ X) : x ∈ optSet X f ↔ f x = optVal X f := by
  refine ⟨fun h ↦ (optVal_eq_apply h).symm, fun h ↦ mem_optSet_iff.mpr ⟨hx, fun y hy ↦ ?_⟩⟩
  rw [h]; exact optVal_le hXstar hy

/-- The initial objective sublevel set `{z ∈ X | f z ≤ f xbar₀}` relative to `X`. -/
def initSublevelSet (X : Set E) (f : E → ℝ) (xbar₀ : E) : Set E := {z ∈ X | f z ≤ f xbar₀}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `initSublevelSet`. -/
theorem initSublevelSet_def (X : Set E) (f : E → ℝ) (xbar₀ : E) :
    initSublevelSet X f xbar₀ = {z ∈ X | f z ≤ f xbar₀} := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Membership characterization for `initSublevelSet`. -/
@[simp, grind =]
theorem mem_initSublevelSet_iff {X : Set E} {f : E → ℝ} {xbar₀ z : E} :
    z ∈ initSublevelSet X f xbar₀ ↔ z ∈ X ∧ f z ≤ f xbar₀ := Iff.rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Any feasible initial point `xbar₀ ∈ X` belongs to `initSublevelSet X f xbar₀`. -/
theorem self_mem_initSublevelSet {X : Set E} (f : E → ℝ) {xbar₀ : E} (hx : xbar₀ ∈ X) :
    xbar₀ ∈ initSublevelSet X f xbar₀ := ⟨hx, le_rfl⟩

/-- First-order subgradient oracle condition on `X`: for all `y, x ∈ X`,
`f y + ⟪f' y, x - y⟫_ℝ ≤ f x`. -/
def IsSubgradOracleOn (X : Set E) (f : E → ℝ) (f' : E → E) : Prop :=
  ∀ y ∈ X, ∀ x ∈ X, f y + ⟪f' y, x - y⟫_ℝ ≤ f x

/-- Definitional unfolding of `IsSubgradOracleOn`. -/
theorem isSubgradOracleOn_def (X : Set E) (f : E → ℝ) (f' : E → E) :
    IsSubgradOracleOn X f f' = (∀ y ∈ X, ∀ x ∈ X, f y + ⟪f' y, x - y⟫_ℝ ≤ f x) := rfl

/-- Unfolding equivalence for `IsSubgradOracleOn`. -/
@[simp, grind =]
theorem isSubgradOracleOn_iff {X : Set E} {f : E → ℝ} {f' : E → E} :
    IsSubgradOracleOn X f f' ↔ ∀ y ∈ X, ∀ x ∈ X, f y + ⟪f' y, x - y⟫_ℝ ≤ f x := Iff.rfl

/-- Any selection of global subgradients `f' y ∈ Optimization.hilbertSubdiff f y` on `X` defines a
first-order subgradient oracle on `X`. -/
theorem IsSubgradOracleOn.of_hilbertSubdiff {X : Set E} {f : E → ℝ} {f' : E → E}
    (h : ∀ y ∈ X, f' y ∈ Optimization.hilbertSubdiff f y) : IsSubgradOracleOn X f f' :=
  fun y hy x _ ↦ Optimization.mem_hilbertSubdiff_iff.mp (h y hy) x

/-- A function admitting a subgradient oracle on a convex set `X` is convex on `X`. -/
theorem IsSubgradOracleOn.convexOn {X : Set E} {f : E → ℝ} {f' : E → E} (hX : Convex ℝ X)
    (hf' : IsSubgradOracleOn X f f') : ConvexOn ℝ X f := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a • x + b • y
  have hz : z ∈ X := hX hx hy ha hb hab
  have hzx := hf' z hz x hx
  have hzy := hf' z hz y hy
  have hcomb : a * ⟪f' z, x - z⟫_ℝ + b * ⟪f' z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      dsimp [z]; rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul, sub_self]
    rw [hzero, inner_zero_right]
  have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hzx ha, mul_le_mul_of_nonneg_left hzy hb]

/-- If `X` is closed and `f` admits a subgradient oracle on `X`, then `optSet X f` is closed. -/
theorem IsSubgradOracleOn.isClosed_optSet {X : Set E} {f : E → ℝ} {f' : E → E}
    (hX : IsClosed X) (hf' : IsSubgradOracleOn X f f') : IsClosed (optSet X f) := by
  rcases (optSet X f).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact isClosed_empty
  · have heq : optSet X f =
        X ∩ ⋂ z ∈ X, {x : E | f z + ⟪f' z, x - z⟫_ℝ ≤ optVal X f} := by
      ext x
      simp only [mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun ⟨hx, hle⟩ ↦ ?_⟩
      · exact ⟨hx.1, fun z hz ↦ (hf' z hz x hx.1).trans_eq (optVal_eq_apply hx).symm⟩
      · refine (mem_optSet_iff_eq_optVal hne hx).mpr (le_antisymm ?_ (optVal_le hne hx))
        simpa using hle x hx
    rw [heq]
    exact hX.inter (isClosed_biInter fun z _ ↦ isClosed_le
      (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
      continuous_const)

/-- Subgradient bound on the optimality gap: for `x ∈ X` and nonempty `optSet X f`,
`f x - optVal X f ≤ ‖f' x‖ * Metric.infDist x (optSet X f)`. -/
theorem IsSubgradOracleOn.sub_optVal_le_norm_mul_infDist {X : Set E} {f : E → ℝ} {f' : E → E}
    (hf' : IsSubgradOracleOn X f f') (hXstar : (optSet X f).Nonempty) {x : E} (hx : x ∈ X) :
    f x - optVal X f ≤ ‖f' x‖ * Metric.infDist x (optSet X f) := by
  by_cases h0 : ‖f' x‖ = 0
  · obtain ⟨xStar, hxStar⟩ := hXstar
    have hsub := hf' x hx xStar hxStar.1
    rw [norm_eq_zero.mp h0, inner_zero_left, add_zero, ← optVal_eq_apply hxStar] at hsub
    rw [h0, zero_mul]; linarith
  · have hpos : 0 < ‖f' x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [← div_le_iff₀' hpos, Metric.le_infDist hXstar]
    intro xStar hxStar
    rw [div_le_iff₀' hpos, dist_eq_norm]
    have hsub := hf' x hx xStar hxStar.1
    rw [← optVal_eq_apply hxStar] at hsub
    have hneg : ⟪f' x, xStar - x⟫_ℝ = -⟪f' x, x - xStar⟫_ℝ := by
      rw [← neg_sub x xStar, inner_neg_right]
    linarith [real_inner_le_norm (f' x) (x - xStar)]

/-- The first-order linear model `ℓ_f(·; y) : x ↦ f y + ⟪f' y, x - y⟫_ℝ` of `f` at `y`, bundled as
a continuous affine map `E →ᴬ[ℝ] ℝ`. -/
def linearModel (f : E → ℝ) (f' : E → E) (y : E) : E →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (f' y)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E (f y - ⟪f' y, y⟫_ℝ)

/-- Definitional unfolding of `linearModel`. -/
theorem linearModel_def (f : E → ℝ) (f' : E → E) (y : E) :
    linearModel f f' y = (innerSL ℝ (f' y)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ E (f y - ⟪f' y, y⟫_ℝ) := rfl

/-- Pointwise evaluation of `linearModel`: `linearModel f f' y x = f y + ⟪f' y, x - y⟫_ℝ`. -/
@[simp, grind =]
theorem linearModel_apply (f : E → ℝ) (f' : E → E) (y x : E) :
    linearModel f f' y x = f y + ⟪f' y, x - y⟫_ℝ := by
  simp only [linearModel, ContinuousAffineMap.add_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
    ContinuousAffineMap.coe_const, Function.const_apply, inner_sub_right]
  ring

/-- At its anchor point `y`, `linearModel f f' y y` equals `f y`. -/
theorem linearModel_self (f : E → ℝ) (f' : E → E) (y : E) :
    linearModel f f' y y = f y := by simp

/-- The continuous linear part of `linearModel f f' y` is `innerSL ℝ (f' y)`. -/
@[simp, grind =]
theorem linearModel_contLinear (f : E → ℝ) (f' : E → E) (y : E) :
    (linearModel f f' y).contLinear = innerSL ℝ (f' y) := by simp [linearModel]

/-- An affine function `h : E →ᴬ[ℝ] ℝ` is an affine minorant of `f` on `X` if `h x ≤ f x` for
every `x ∈ X`. -/
def IsAffineMinorantOn (X : Set E) (f : E → ℝ) (h : E →ᴬ[ℝ] ℝ) : Prop :=
  ∀ x ∈ X, h x ≤ f x

/-- Definitional unfolding of `IsAffineMinorantOn`. -/
theorem isAffineMinorantOn_def (X : Set E) (f : E → ℝ) (h : E →ᴬ[ℝ] ℝ) :
    IsAffineMinorantOn X f h = (∀ x ∈ X, h x ≤ f x) := rfl

/-- Unfolding equivalence for `IsAffineMinorantOn`. -/
@[simp, grind =]
theorem isAffineMinorantOn_iff {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} :
    IsAffineMinorantOn X f h ↔ ∀ x ∈ X, h x ≤ f x := Iff.rfl

/-- Under a subgradient oracle `IsSubgradOracleOn X f f'`, every `linearModel f f' y` anchored at
`y ∈ X` is an affine minorant of `f` on `X`. -/
theorem isAffineMinorantOn_linearModel {X : Set E} {f : E → ℝ} {f' : E → E}
    (hf' : IsSubgradOracleOn X f f') {y : E} (hy : y ∈ X) :
    IsAffineMinorantOn X f (linearModel f f' y) :=
  fun x hx ↦ by simpa using hf' y hy x hx

/-- Any constant affine map `ContinuousAffineMap.const ℝ E c` bounded above by `f` on `X` is an
affine minorant on `X`. -/
theorem isAffineMinorantOn_const_of_forall_le {X : Set E} {f : E → ℝ} {c : ℝ}
    (hc : ∀ x ∈ X, c ≤ f x) :
    IsAffineMinorantOn X f (ContinuousAffineMap.const ℝ E c) :=
  fun x hx ↦ hc x hx

/-- Binary convex combinations of affine minorants on `X` remain affine minorants on `X`. -/
theorem isAffineMinorantOn_convexComb {X : Set E} {f : E → ℝ} {h₁ h₂ : E →ᴬ[ℝ] ℝ}
    (hh₁ : IsAffineMinorantOn X f h₁) (hh₂ : IsAffineMinorantOn X f h₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsAffineMinorantOn X f (a • h₁ + b • h₂) := by
  intro x hx
  simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply, smul_eq_mul]
  calc
    a * h₁ x + b * h₂ x ≤ a * f x + b * f x :=
      add_le_add (mul_le_mul_of_nonneg_left (hh₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hh₂ x hx) hb)
    _ = f x := by rw [← add_mul, hab, one_mul]

/-- Pointwise evaluation of a finite sum of continuous affine maps into `ℝ`. -/
theorem sum_continuousAffineMap_apply {ι : Type*} (s : Finset ι) (H : ι → (E →ᴬ[ℝ] ℝ)) (x : E) :
    (∑ i ∈ s, H i) x = ∑ i ∈ s, H i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Continuous linear part of a finite sum of continuous affine maps into `ℝ`. -/
theorem sum_continuousAffineMap_contLinear {ι : Type*} (s : Finset ι) (H : ι → (E →ᴬ[ℝ] ℝ)) :
    (∑ i ∈ s, H i).contLinear = ∑ i ∈ s, (H i).contLinear := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Finite convex combinations of affine minorants on `X` remain affine minorants on `X`. -/
theorem isAffineMinorantOn_sum_smul {ι : Type*} (s : Finset ι) {X : Set E} {f : E → ℝ}
    {w : ι → ℝ} {H : ι → (E →ᴬ[ℝ] ℝ)} (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hH : ∀ i ∈ s, IsAffineMinorantOn X f (H i)) :
    IsAffineMinorantOn X f (∑ i ∈ s, w i • H i) := by
  intro x hx
  rw [sum_continuousAffineMap_apply]
  calc
    ∑ i ∈ s, (w i • H i) x = ∑ i ∈ s, w i * H i x := by simp
    _ ≤ ∑ i ∈ s, w i * f x := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hH i hi x hx) (hw_nn i hi)
    _ = (∑ i ∈ s, w i) * f x := (Finset.sum_mul s w (f x)).symm
    _ = f x := by rw [hw_sum, one_mul]

/-! #### Regularity Conditions: Nonsmooth Lipschitz Model Error, Hölder Smoothness, and Growth -/

/-- Nonsmooth Lipschitz linear-model error bound on `X` (`0 < M` and
`0 ≤ f x - linearModel f f' y x ≤ M * ‖x - y‖` for all `x, y ∈ X`). -/
def IsLipschitzModelErrorOn (M : ℝ) (f : E → ℝ) (f' : E → E) (X : Set E) : Prop :=
  0 < M ∧ ∀ x ∈ X, ∀ y ∈ X, 0 ≤ f x - linearModel f f' y x ∧
    f x - linearModel f f' y x ≤ M * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzModelErrorOn`. -/
theorem isLipschitzModelErrorOn_def (M : ℝ) (f : E → ℝ) (f' : E → E) (X : Set E) :
    IsLipschitzModelErrorOn M f f' X =
      (0 < M ∧ ∀ x ∈ X, ∀ y ∈ X, 0 ≤ f x - linearModel f f' y x ∧
        f x - linearModel f f' y x ≤ M * ‖x - y‖) := rfl

/-- Unfolding equivalence for `IsLipschitzModelErrorOn`. -/
@[simp, grind =]
theorem isLipschitzModelErrorOn_iff {M : ℝ} {f : E → ℝ} {f' : E → E} {X : Set E} :
    IsLipschitzModelErrorOn M f f' X ↔
      0 < M ∧ ∀ x ∈ X, ∀ y ∈ X, 0 ≤ f x - linearModel f f' y x ∧
        f x - linearModel f f' y x ≤ M * ‖x - y‖ := Iff.rfl

/-- `IsLipschitzModelErrorOn` implies `IsSubgradOracleOn`. -/
theorem IsLipschitzModelErrorOn.isSubgradOracleOn {M : ℝ} {f : E → ℝ} {f' : E → E} {X : Set E}
    (h : IsLipschitzModelErrorOn M f f' X) : IsSubgradOracleOn X f f' := by
  intro y hy x hx
  have h0 := (h.2 x hx y hy).1
  rw [linearModel_apply] at h0; linarith

/-- `(ρ, Mρ)`-Hölder smoothness on `X` with respect to `Optimization.hilbertSubdiff`: `0 ≤ ρ ≤ 1`,
`0 < Mρ`, and `f y ≤ f x + ⟪v, y - x⟫_ℝ + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ)` for all `x, y ∈ X`
and `v ∈ Optimization.hilbertSubdiff f x`. -/
def IsHolderSmoothOn (ρ Mρ : ℝ) (f : E → ℝ) (X : Set E) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < Mρ ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ v ∈ Optimization.hilbertSubdiff f x,
    f y ≤ f x + ⟪v, y - x⟫_ℝ + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ)

/-- Definitional unfolding of `IsHolderSmoothOn`. -/
theorem isHolderSmoothOn_def (ρ Mρ : ℝ) (f : E → ℝ) (X : Set E) :
    IsHolderSmoothOn ρ Mρ f X =
      (0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < Mρ ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ v ∈ Optimization.hilbertSubdiff f x,
        f y ≤ f x + ⟪v, y - x⟫_ℝ + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ)) := rfl

/-- Unfolding equivalence for `IsHolderSmoothOn`. -/
@[simp, grind =]
theorem isHolderSmoothOn_iff {ρ Mρ : ℝ} {f : E → ℝ} {X : Set E} :
    IsHolderSmoothOn ρ Mρ f X ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < Mρ ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ v ∈ Optimization.hilbertSubdiff f x,
        f y ≤ f x + ⟪v, y - x⟫_ℝ + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ) := Iff.rfl

/-- Oracle-level `(ρ, Mρ)`-Hölder smoothness on `X`: `0 ≤ ρ ≤ 1`, `0 < Mρ`,
`IsSubgradOracleOn X f f'`, and `f y ≤ linearModel f f' x y + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ)`
for all `x, y ∈ X`. -/
def IsHolderSmoothOracleOn (ρ Mρ : ℝ) (f : E → ℝ) (f' : E → E) (X : Set E) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < Mρ ∧ IsSubgradOracleOn X f f' ∧ ∀ x ∈ X, ∀ y ∈ X,
    f y ≤ linearModel f f' x y + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ)

/-- Definitional unfolding of `IsHolderSmoothOracleOn`. -/
theorem isHolderSmoothOracleOn_def (ρ Mρ : ℝ) (f : E → ℝ) (f' : E → E) (X : Set E) :
    IsHolderSmoothOracleOn ρ Mρ f f' X =
      (0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < Mρ ∧ IsSubgradOracleOn X f f' ∧ ∀ x ∈ X, ∀ y ∈ X,
        f y ≤ linearModel f f' x y + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ)) := rfl

/-- Unfolding equivalence for `IsHolderSmoothOracleOn`. -/
@[simp, grind =]
theorem isHolderSmoothOracleOn_iff {ρ Mρ : ℝ} {f : E → ℝ} {f' : E → E} {X : Set E} :
    IsHolderSmoothOracleOn ρ Mρ f f' X ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < Mρ ∧ IsSubgradOracleOn X f f' ∧ ∀ x ∈ X, ∀ y ∈ X,
        f y ≤ linearModel f f' x y + (Mρ / (1 + ρ)) * ‖y - x‖ ^ (1 + ρ) := Iff.rfl

/-- Whenever `f' x ∈ Optimization.hilbertSubdiff f x` for all `x ∈ X`, `IsHolderSmoothOn ρ Mρ f X`
yields `IsHolderSmoothOracleOn ρ Mρ f f' X`. -/
theorem IsHolderSmoothOn.isHolderSmoothOracleOn {ρ Mρ : ℝ} {f : E → ℝ} {f' : E → E} {X : Set E}
    (h : IsHolderSmoothOn ρ Mρ f X) (hf' : ∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x) :
    IsHolderSmoothOracleOn ρ Mρ f f' X := by
  refine ⟨h.1, h.2.1, h.2.2.1, IsSubgradOracleOn.of_hilbertSubdiff hf', fun x hx y hy ↦ ?_⟩
  rw [linearModel_apply]; exact h.2.2.2 x hx y hy (f' x) (hf' x hx)

/-- At `ρ = 0`, `IsHolderSmoothOn 0 M₀ f X` together with a subgradient selection
`f' x ∈ Optimization.hilbertSubdiff f x` on `X` implies `IsLipschitzModelErrorOn M₀ f f' X`. -/
theorem IsHolderSmoothOn.isLipschitzModelErrorOn_zero {M₀ : ℝ} {f : E → ℝ} {f' : E → E}
    {X : Set E} (h : IsHolderSmoothOn 0 M₀ f X)
    (hf' : ∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x) :
    IsLipschitzModelErrorOn M₀ f f' X := by
  have hor := h.isHolderSmoothOracleOn hf'
  refine ⟨hor.2.2.1, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · have hsub := hor.2.2.2.1 y hy x hx; rw [linearModel_apply]; linarith
  · have hup := hor.2.2.2.2 y hy x hx; rw [add_zero, div_one, Real.rpow_one] at hup; linarith

/-- At `ρ = 0`, `IsHolderSmoothOracleOn 0 M₀ f f' X` is equivalent to
`IsLipschitzModelErrorOn M₀ f f' X`. -/
theorem isHolderSmoothOracleOn_zero_iff_isLipschitzModelErrorOn {M₀ : ℝ} {f : E → ℝ} {f' : E → E}
    {X : Set E} :
    IsHolderSmoothOracleOn 0 M₀ f f' X ↔ IsLipschitzModelErrorOn M₀ f f' X := by
  refine ⟨fun h ↦ ⟨h.2.2.1, fun x hx y hy ↦ ⟨?_, ?_⟩⟩,
    fun h ↦ ⟨le_rfl, zero_le_one, h.1, h.isSubgradOracleOn, fun x hx y hy ↦ ?_⟩⟩
  · have hsub := h.2.2.2.1 y hy x hx; rw [linearModel_apply]; linarith
  · have hup := h.2.2.2.2 y hy x hx; rw [add_zero, div_one, Real.rpow_one] at hup; linarith
  · have hup := (h.2 y hy x hx).2; rw [add_zero, div_one, Real.rpow_one]; linarith

/-- Bridge from differentiable Hölder curvature (`Optimization.HasHolderCurvatureOn`) on `X` to
subdifferential Hölder smoothness (`IsHolderSmoothOn`) when `0 < Mρ`: Fréchet differentiability at
`x ∈ X` forces `Optimization.hilbertSubdiff f x ⊆ {g x}`. -/
theorem IsHolderSmoothOn.of_hasHolderCurvatureOn {ρ Mρ : ℝ} {f : E → ℝ} {g : E → E} {X : Set E}
    (hcurv : Optimization.HasHolderCurvatureOn ρ Mρ f g X) (hM : 0 < Mρ) :
    IsHolderSmoothOn ρ Mρ f X := by
  refine ⟨hcurv.nu_nonneg, hcurv.nu_le_one, hM, fun x hx y hy v hv ↦ ?_⟩
  have hv_eq : v = g x := by
    have hdiff := hcurv.hasFDerivAt hx
    by_contra hne
    set w := v - g x
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hw : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (hdiff.isLittleO.bound (half_pos hw_pos))
    set t := δ / (2 * (‖w‖ + 1))
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have hmem : x + t • w ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      calc
        δ / (2 * (‖w‖ + 1)) * ‖w‖ < δ / (2 * (‖w‖ + 1)) * (‖w‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hδ (by positivity))
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hb : ‖f (x + t • w) - f x - (innerSL ℝ (g x)) ((x + t • w) - x)‖ ≤
        (‖w‖ / 2) * ‖(x + t • w) - x‖ := hball hmem
    rw [add_sub_cancel_left, innerSL_apply_apply, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hb
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hv (x + t • w)
    rw [add_sub_cancel_left] at hsub
    have hinner : ⟪v, t • w⟫_ℝ - ⟪g x, t • w⟫_ℝ = t * ‖w‖ ^ 2 := by
      rw [← inner_sub_left, show v - g x = w from rfl, inner_smul_right,
        real_inner_self_eq_norm_sq]
    nlinarith [(le_abs_self _).trans hb]
  subst hv_eq
  have hle := hcurv.apply_le hx hy; rwa [norm_sub_rev] at hle

/-- Moreover, if `f` is globally convex on `E` and `HasHolderCurvatureOn ρ Mρ f g X` holds with
`0 < Mρ`, then `g x ∈ Optimization.hilbertSubdiff f x` for every `x ∈ X` and
`IsHolderSmoothOracleOn ρ Mρ f g X` holds. -/
theorem IsHolderSmoothOracleOn.of_hasHolderCurvatureOn {ρ Mρ : ℝ} {f : E → ℝ} {g : E → E}
    {X : Set E} (hcurv : Optimization.HasHolderCurvatureOn ρ Mρ f g X) (hM : 0 < Mρ)
    (hf : ConvexOn ℝ Set.univ f) : IsHolderSmoothOracleOn ρ Mρ f g X := by
  have hsub : ∀ x ∈ X, g x ∈ Optimization.hilbertSubdiff f x := fun x hx ↦
    Optimization.mem_hilbertSubdiff_iff.mpr (hf.add_inner_le_of_hasFDerivAt (hcurv.hasFDerivAt hx))
  exact (IsHolderSmoothOn.of_hasHolderCurvatureOn hcurv hM).isHolderSmoothOracleOn hsub

/-- Pointwise quadratic growth at `x` with modulus `μStar` with respect to `optSet X f`:
`(μStar / 2) * Metric.infDist x (optSet X f) ^ 2 ≤ f x - optVal X f`. -/
def HasPointwiseQG (X : Set E) (f : E → ℝ) (μStar : ℝ) (x : E) : Prop :=
  (μStar / 2) * Metric.infDist x (optSet X f) ^ 2 ≤ f x - optVal X f

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `HasPointwiseQG`. -/
theorem hasPointwiseQG_def (X : Set E) (f : E → ℝ) (μStar : ℝ) (x : E) :
    HasPointwiseQG X f μStar x =
      ((μStar / 2) * Metric.infDist x (optSet X f) ^ 2 ≤ f x - optVal X f) := rfl

omit [InnerProductSpace ℝ E] in
/-- Unfolding equivalence for `HasPointwiseQG`. -/
@[simp, grind =]
theorem hasPointwiseQG_iff {X : Set E} {f : E → ℝ} {μStar : ℝ} {x : E} :
    HasPointwiseQG X f μStar x ↔
      (μStar / 2) * Metric.infDist x (optSet X f) ^ 2 ≤ f x - optVal X f := Iff.rfl

/-- Quadratic growth on the initial sublevel set `initSublevelSet X f xbar₀` with modulus
`μStar > 0`. -/
def HasQuadraticGrowthOn (X : Set E) (f : E → ℝ) (xbar₀ : E) (μStar : ℝ) : Prop :=
  0 < μStar ∧ ∀ x ∈ initSublevelSet X f xbar₀, HasPointwiseQG X f μStar x

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `HasQuadraticGrowthOn`. -/
theorem hasQuadraticGrowthOn_def (X : Set E) (f : E → ℝ) (xbar₀ : E) (μStar : ℝ) :
    HasQuadraticGrowthOn X f xbar₀ μStar =
      (0 < μStar ∧ ∀ x ∈ initSublevelSet X f xbar₀, HasPointwiseQG X f μStar x) := rfl

omit [InnerProductSpace ℝ E] in
/-- Unfolding equivalence for `HasQuadraticGrowthOn`. -/
@[simp, grind =]
theorem hasQuadraticGrowthOn_iff {X : Set E} {f : E → ℝ} {xbar₀ : E} {μStar : ℝ} :
    HasQuadraticGrowthOn X f xbar₀ μStar ↔
      0 < μStar ∧ ∀ x ∈ initSublevelSet X f xbar₀, HasPointwiseQG X f μStar x := Iff.rfl

/-- `α`-Hölder growth condition (`α ≥ 2`, `μα > 0`) on `initSublevelSet X f xbar₀`:
`μα * Metric.infDist x (optSet X f) ^ α ≤ f x - optVal X f` for all
`x ∈ initSublevelSet X f xbar₀`. -/
def HasHolderGrowthOn (X : Set E) (f : E → ℝ) (xbar₀ : E) (α μα : ℝ) : Prop :=
  2 ≤ α ∧ 0 < μα ∧ ∀ x ∈ initSublevelSet X f xbar₀,
    μα * Metric.infDist x (optSet X f) ^ α ≤ f x - optVal X f

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `HasHolderGrowthOn`. -/
theorem hasHolderGrowthOn_def (X : Set E) (f : E → ℝ) (xbar₀ : E) (α μα : ℝ) :
    HasHolderGrowthOn X f xbar₀ α μα =
      (2 ≤ α ∧ 0 < μα ∧ ∀ x ∈ initSublevelSet X f xbar₀,
        μα * Metric.infDist x (optSet X f) ^ α ≤ f x - optVal X f) := rfl

omit [InnerProductSpace ℝ E] in
/-- Unfolding equivalence for `HasHolderGrowthOn`. -/
@[simp, grind =]
theorem hasHolderGrowthOn_iff {X : Set E} {f : E → ℝ} {xbar₀ : E} {α μα : ℝ} :
    HasHolderGrowthOn X f xbar₀ α μα ↔
      2 ≤ α ∧ 0 < μα ∧ ∀ x ∈ initSublevelSet X f xbar₀,
        μα * Metric.infDist x (optSet X f) ^ α ≤ f x - optVal X f := Iff.rfl

/-! #### Automatic Two-Point Initialization -/

/-- Conservative two-point upper estimate on the quadratic-growth modulus:
`2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) / |f xhat₁ - f xhat₂|`. -/
def twoPointMu0 (f : E → ℝ) (f' : E → E) (xhat₁ xhat₂ : E) : ℝ :=
  2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) / |f xhat₁ - f xhat₂|

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `twoPointMu0`. -/
theorem twoPointMu0_def (f : E → ℝ) (f' : E → E) (xhat₁ xhat₂ : E) :
    twoPointMu0 f f' xhat₁ xhat₂ =
      2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) / |f xhat₁ - f xhat₂| := rfl

/-- Two-point initial center `argmax_{x ∈ {xhat₁, xhat₂}} f(x)`, choosing `xhat₁` on ties. -/
def twoPointCenter (f : E → ℝ) (xhat₁ xhat₂ : E) : E :=
  if f xhat₂ ≤ f xhat₁ then xhat₁ else xhat₂

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `twoPointCenter`. -/
theorem twoPointCenter_def (f : E → ℝ) (xhat₁ xhat₂ : E) :
    twoPointCenter f xhat₁ xhat₂ = if f xhat₂ ≤ f xhat₁ then xhat₁ else xhat₂ := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- `twoPointCenter f xhat₁ xhat₂` is always either `xhat₁` or `xhat₂`. -/
theorem twoPointCenter_mem_pair (f : E → ℝ) (xhat₁ xhat₂ : E) :
    twoPointCenter f xhat₁ xhat₂ = xhat₁ ∨ twoPointCenter f xhat₁ xhat₂ = xhat₂ := by
  rw [twoPointCenter_def]; split_ifs <;> simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- `f (twoPointCenter f xhat₁ xhat₂)` dominates both `f xhat₁` and `f xhat₂`. -/
theorem le_apply_twoPointCenter (f : E → ℝ) (xhat₁ xhat₂ : E) :
    f xhat₁ ≤ f (twoPointCenter f xhat₁ xhat₂) ∧ f xhat₂ ≤ f (twoPointCenter f xhat₁ xhat₂) := by
  rw [twoPointCenter_def]; split_ifs with h
  · exact ⟨le_rfl, h⟩
  · push Not at h; exact ⟨h.le, le_rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- When `optSet X f` is nonempty and `xhat₁, xhat₂ ∈ X`, the gap at `twoPointCenter` dominates
`|f xhat₁ - f xhat₂|`. -/
theorem abs_sub_le_sub_optVal_twoPointCenter {X : Set E} {f : E → ℝ}
    (hXstar : (optSet X f).Nonempty) {xhat₁ xhat₂ : E} (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) :
    |f xhat₁ - f xhat₂| ≤ f (twoPointCenter f xhat₁ xhat₂) - optVal X f := by
  obtain ⟨hc1, hc2⟩ := le_apply_twoPointCenter f xhat₁ xhat₂
  exact abs_sub_le_iff.mpr ⟨by linarith [optVal_le hXstar hx₂], by linarith [optVal_le hXstar hx₁]⟩

/-- Polyak–Łojasiewicz consequence of pointwise quadratic growth and subgradient convexity: at any
`x ∈ X` satisfying `HasPointwiseQG X f μStar x` with `0 < μStar`,
`f x - optVal X f ≤ 2 * ‖f' x‖ ^ 2 / μStar`. -/
theorem IsSubgradOracleOn.sub_optVal_le_two_mul_norm_sq_div {X : Set E} {f : E → ℝ} {f' : E → E}
    (hf' : IsSubgradOracleOn X f f') (hXstar : (optSet X f).Nonempty) {x : E} (hx : x ∈ X)
    {μStar : ℝ} (hμ : 0 < μStar) (hqg : HasPointwiseQG X f μStar x) :
    f x - optVal X f ≤ 2 * ‖f' x‖ ^ 2 / μStar := by
  set δ := f x - optVal X f
  set D := Metric.infDist x (optSet X f)
  have hδ_le : δ ≤ ‖f' x‖ * D := hf'.sub_optVal_le_norm_mul_infDist hXstar hx
  have hqg' : (μStar / 2) * D ^ 2 ≤ δ := hqg
  rw [le_div_iff₀ hμ]
  have hδ_nn : 0 ≤ δ := sub_optVal_nonneg hXstar hx
  rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
  · rw [← hδ0, zero_mul]; positivity
  · have hδ_sq : δ ^ 2 ≤ ‖f' x‖ ^ 2 * D ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hδ_nn hδ_le 2
    nlinarith

/-- Soundness of the automatic two-point initialization: if `xhat₁, xhat₂ ∈ X` have distinct
objective values `f xhat₁ ≠ f xhat₂` and quadratic growth holds on the sublevel set of
`twoPointCenter f xhat₁ xhat₂`, then `0 < twoPointMu0 f f' xhat₁ xhat₂`,
`0 < ‖f' (twoPointCenter f xhat₁ xhat₂)‖`, and `μStar ≤ twoPointMu0 f f' xhat₁ xhat₂`. -/
theorem muStar_le_twoPointMu0 {X : Set E} {f : E → ℝ} {f' : E → E}
    (hXstar : (optSet X f).Nonempty) (hf' : IsSubgradOracleOn X f f')
    {xhat₁ xhat₂ : E} (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂)
    {μStar : ℝ} (hqg : HasQuadraticGrowthOn X f (twoPointCenter f xhat₁ xhat₂) μStar) :
    0 < twoPointMu0 f f' xhat₁ xhat₂ ∧
      0 < ‖f' (twoPointCenter f xhat₁ xhat₂)‖ ∧
      μStar ≤ twoPointMu0 f f' xhat₁ xhat₂ := by
  let xbar₀ := twoPointCenter f xhat₁ xhat₂
  have hxbar₀_pair : xbar₀ = xhat₁ ∨ xbar₀ = xhat₂ := twoPointCenter_mem_pair f xhat₁ xhat₂
  have hxbar₀_mem : xbar₀ ∈ X := by rcases hxbar₀_pair with h | h <;> rwa [h]
  have habs_pos : 0 < |f xhat₁ - f xhat₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgap_lb : |f xhat₁ - f xhat₂| ≤ f xbar₀ - optVal X f :=
    abs_sub_le_sub_optVal_twoPointCenter hXstar hx₁ hx₂
  have hpl := hf'.sub_optVal_le_two_mul_norm_sq_div hXstar hxbar₀_mem hqg.1
    (hqg.2 xbar₀ (self_mem_initSublevelSet f hxbar₀_mem))
  have hnorm_sq_pos : 0 < ‖f' xbar₀‖ ^ 2 := by
    have := (habs_pos.trans_le hgap_lb).trans_le hpl
    rw [lt_div_iff₀ hqg.1, zero_mul] at this; linarith
  have hnorm_pos : 0 < ‖f' xbar₀‖ := by
    by_contra hle; push Not at hle
    simp [le_antisymm hle (norm_nonneg _)] at hnorm_sq_pos
  have hnorm_le_max : ‖f' xbar₀‖ ^ 2 ≤ max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) := by
    rcases hxbar₀_pair with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  have hmu0_le : μStar ≤ twoPointMu0 f f' xhat₁ xhat₂ := by
    rw [twoPointMu0_def, le_div_iff₀ habs_pos]
    rw [le_div_iff₀ hqg.1] at hpl; nlinarith [hqg.1]
  exact ⟨hqg.1.trans_le hmu0_le, hnorm_pos, hmu0_le⟩

end ProblemSetup

/-! ### Section 2 — Affine W-Certificate and Optimality-Gap Bounds -/

section AffineCertificate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away-radius `d(h, xbar, Δ) = inf {‖xbar - x‖ : x ∈ X, h(x) ≤ f(xbar) - Δ}` in `ℝ≥0∞`,
evaluating to `⊤` when `{x ∈ X | h x ≤ f xbar - Δ}` is empty. -/
def awayRadius (X : Set E) (f : E → ℝ) (h : E →ᴬ[ℝ] ℝ) (xbar : E) (Δ : ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ {x ∈ X | h x ≤ f xbar - Δ}, ENNReal.ofReal ‖xbar - x‖

/-- Definitional unfolding of `awayRadius`. -/
theorem awayRadius_def (X : Set E) (f : E → ℝ) (h : E →ᴬ[ℝ] ℝ) (xbar : E) (Δ : ℝ) :
    awayRadius X f h xbar Δ =
      ⨅ x ∈ {x ∈ X | h x ≤ f xbar - Δ}, ENNReal.ofReal ‖xbar - x‖ := rfl

/-- Descent-slowness `s(h, xbar, Δ) = awayRadius X f h xbar Δ / ENNReal.ofReal Δ` in `ℝ≥0∞`. -/
def descentSlowness (X : Set E) (f : E → ℝ) (h : E →ᴬ[ℝ] ℝ) (xbar : E) (Δ : ℝ) : ℝ≥0∞ :=
  awayRadius X f h xbar Δ / ENNReal.ofReal Δ

/-- Definitional unfolding of `descentSlowness`. -/
theorem descentSlowness_def (X : Set E) (f : E → ℝ) (h : E →ᴬ[ℝ] ℝ) (xbar : E) (Δ : ℝ) :
    descentSlowness X f h xbar Δ = awayRadius X f h xbar Δ / ENNReal.ofReal Δ := rfl

/-- When `{x ∈ X | h x ≤ f xbar - Δ}` is empty, `awayRadius X f h xbar Δ = ⊤`. -/
@[simp]
theorem awayRadius_of_empty {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E} {Δ : ℝ}
    (hemp : {x ∈ X | h x ≤ f xbar - Δ} = ∅) :
    awayRadius X f h xbar Δ = ⊤ := by simp [awayRadius_def, hemp]

/-- When `{x ∈ X | h x ≤ f xbar - Δ}` is empty, `descentSlowness X f h xbar Δ = ⊤`. -/
theorem descentSlowness_of_empty {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E} {Δ : ℝ}
    (hemp : {x ∈ X | h x ≤ f xbar - Δ} = ∅) :
    descentSlowness X f h xbar Δ = ⊤ := by
  rw [descentSlowness_def, awayRadius_of_empty hemp,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

/-- Upper bound on `awayRadius` from any feasible point `x ∈ X` satisfying `h x ≤ f xbar - Δ`. -/
theorem awayRadius_le_of_mem {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar x : E} {Δ : ℝ}
    (hx : x ∈ {x ∈ X | h x ≤ f xbar - Δ}) :
    awayRadius X f h xbar Δ ≤ ENNReal.ofReal ‖xbar - x‖ := iInf₂_le x hx

/-- Closedness of the affine-cut sublevel set `{x ∈ X | h x ≤ ℓ}` when `X` is closed. -/
theorem isClosed_affineSublevel {X : Set E} (hX : IsClosed X) (h : E →ᴬ[ℝ] ℝ) (ℓ : ℝ) :
    IsClosed {x ∈ X | h x ≤ ℓ} :=
  hX.inter (isClosed_le h.continuous continuous_const)

/-- Convexity of the affine-cut sublevel set `{x ∈ X | h x ≤ ℓ}` when `X` is convex. -/
theorem convex_affineSublevel {X : Set E} (hX : Convex ℝ X) (h : E →ᴬ[ℝ] ℝ) (ℓ : ℝ) :
    Convex ℝ {x ∈ X | h x ≤ ℓ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, ?_⟩
  have hline : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
  change h (a • x + b • y) ≤ ℓ
  rw [hline, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith, smul_eq_mul, smul_eq_mul]
  calc
    a * h x + b * h y ≤ a * ℓ + b * ℓ :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = ℓ := by rw [← add_mul, hab, one_mul]

section AwayRadiusProjection

variable [CompleteSpace E]

/-- **Pythagorean three-point inequality** for `Optimization.metricProj`: for any nonempty closed
convex set `C : Set E`, center `xbar : E`, and feasible point `xhat ∈ C`, setting
`p := Optimization.metricProj C xbar` yields `‖xbar - p‖ ^ 2 + ‖p - xhat‖ ^ 2 ≤ ‖xbar - xhat‖ ^ 2`.
-/
theorem norm_sub_metricProj_sq_add_le {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (xbar : E) {xhat : E} (hxhat : xhat ∈ C) :
    ‖xbar - Optimization.metricProj C xbar‖ ^ 2 +
      ‖Optimization.metricProj C xbar - xhat‖ ^ 2 ≤ ‖xbar - xhat‖ ^ 2 := by
  set p := Optimization.metricProj C xbar
  have hvi : ⟪xbar - p, xhat - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv xbar hxhat
  have hexp : ‖xbar - xhat‖ ^ 2 = ‖(xbar - p) + (p - xhat)‖ ^ 2 := by congr 1; abel_nf
  have hinner : ⟪xbar - p, p - xhat⟫_ℝ = -⟪xbar - p, xhat - p⟫_ℝ := by
    rw [← neg_sub xhat p, inner_neg_right]
  rw [hexp, norm_add_sq_real, hinner]; linarith

private lemma metricProj_mem_awaySublevel {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E}
    {Δ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hne : {x ∈ X | h x ≤ f xbar - Δ}.Nonempty) :
    Optimization.metricProj {x ∈ X | h x ≤ f xbar - Δ} xbar ∈ {x ∈ X | h x ≤ f xbar - Δ} :=
  Optimization.metricProj_mem hne (isClosed_affineSublevel hX_closed h _)
    (convex_affineSublevel hX_conv h _) xbar

/-- When `X` is closed and convex and `S = {x ∈ X | h x ≤ f xbar - Δ}` is nonempty, `awayRadius`
equals `ENNReal.ofReal ‖xbar - Optimization.metricProj S xbar‖`. -/
theorem awayRadius_eq_ofReal_norm_sub_metricProj {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ}
    {xbar : E} {Δ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hne : {x ∈ X | h x ≤ f xbar - Δ}.Nonempty) :
    awayRadius X f h xbar Δ =
      ENNReal.ofReal ‖xbar - Optimization.metricProj {x ∈ X | h x ≤ f xbar - Δ} xbar‖ := by
  set S := {x ∈ X | h x ≤ f xbar - Δ}
  set p := Optimization.metricProj S xbar
  have hp : p ∈ S := metricProj_mem_awaySublevel hX_closed hX_conv hne
  refine le_antisymm (awayRadius_le_of_mem hp) (le_iInf₂ fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
  have h3 := norm_sub_metricProj_sq_add_le hne (isClosed_affineSublevel hX_closed h _)
    (convex_affineSublevel hX_conv h _) xbar hy
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [sq_nonneg ‖p - y‖])

/-- For `0 < Δ` and nonempty `S = {x ∈ X | h x ≤ f xbar - Δ}`, `descentSlowness` equals
`ENNReal.ofReal (‖xbar - Optimization.metricProj S xbar‖ / Δ)`. -/
theorem descentSlowness_eq_ofReal_div {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E} {Δ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hne : {x ∈ X | h x ≤ f xbar - Δ}.Nonempty) (hΔ : 0 < Δ) :
    descentSlowness X f h xbar Δ =
      ENNReal.ofReal
        (‖xbar - Optimization.metricProj {x ∈ X | h x ≤ f xbar - Δ} xbar‖ / Δ) := by
  rw [descentSlowness_def, awayRadius_eq_ofReal_norm_sub_metricProj hX_closed hX_conv hne,
    ENNReal.ofReal_div_of_pos hΔ]

/-- For `0 < Δ` and nonempty `S = {x ∈ X | h x ≤ f xbar - Δ}`, `descentSlowness ^ 2` equals
`ENNReal.ofReal (‖xbar - Optimization.metricProj S xbar‖ ^ 2 / Δ ^ 2)`. -/
theorem descentSlowness_sq_eq_ofReal_div {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E}
    {Δ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hne : {x ∈ X | h x ≤ f xbar - Δ}.Nonempty) (hΔ : 0 < Δ) :
    descentSlowness X f h xbar Δ ^ 2 =
      ENNReal.ofReal
        (‖xbar - Optimization.metricProj {x ∈ X | h x ≤ f xbar - Δ} xbar‖ ^ 2 / Δ ^ 2) := by
  rw [descentSlowness_eq_ofReal_div hX_closed hX_conv hne hΔ,
    ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _) hΔ.le), div_pow]

end AwayRadiusProjection

/-- **Monotonicity of descent-slowness**: for any convex set `X`, affine minorant `h` of `f` on `X`,
`xbar ∈ X`, and `0 < Δ₁ ≤ Δ₂`, `descentSlowness X f h xbar Δ₁ ≤ descentSlowness X f h xbar Δ₂`. -/
theorem descentSlowness_mono {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E} {Δ₁ Δ₂ : ℝ}
    (hX : Convex ℝ X) (hh : IsAffineMinorantOn X f h) (hxbar : xbar ∈ X)
    (hΔ₁ : 0 < Δ₁) (hΔ₁₂ : Δ₁ ≤ Δ₂) :
    descentSlowness X f h xbar Δ₁ ≤ descentSlowness X f h xbar Δ₂ := by
  have hΔ₂ : 0 < Δ₂ := hΔ₁.trans_le hΔ₁₂
  have hΔ₁_pos : (0 : ℝ≥0∞) < ENNReal.ofReal Δ₁ := ENNReal.ofReal_pos.mpr hΔ₁
  have hΔ₂_pos : (0 : ℝ≥0∞) < ENNReal.ofReal Δ₂ := ENNReal.ofReal_pos.mpr hΔ₂
  rw [descentSlowness_def X f h xbar Δ₂,
    ENNReal.le_div_iff_mul_le (.inl hΔ₂_pos.ne') (.inl ENNReal.ofReal_ne_top), awayRadius_def]
  refine le_iInf₂ fun xhat hxhat ↦ ?_
  set θ : ℝ := Δ₁ / Δ₂
  have hθ_nn : 0 ≤ θ := div_nonneg hΔ₁.le hΔ₂.le
  have hθ_le : θ ≤ 1 := (div_le_one hΔ₂).mpr hΔ₁₂
  set xtilde : E := (1 - θ) • xbar + θ • xhat
  have hxtilde_X : xtilde ∈ X := hX hxbar hxhat.1 (sub_nonneg.mpr hθ_le) hθ_nn (by ring)
  have hxtilde_h : h xtilde ≤ f xbar - Δ₁ := by
    have hline : xtilde = AffineMap.lineMap xbar xhat θ := by
      dsimp [xtilde]; rw [AffineMap.lineMap_apply_module]
    rw [hline, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      smul_eq_mul, smul_eq_mul]
    nlinarith [hh xbar hxbar, hxhat.2, div_mul_cancel₀ Δ₁ hΔ₂.ne', sub_nonneg.mpr hθ_le]
  have hnorm : ‖xbar - xtilde‖ = θ * ‖xbar - xhat‖ := by
    have hdiff : xbar - xtilde = θ • (xbar - xhat) := by dsimp [xtilde]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hθ_nn]
  have hs₁_le : descentSlowness X f h xbar Δ₁ ≤ ENNReal.ofReal (‖xbar - xhat‖ / Δ₂) := by
    rw [descentSlowness_def,
      ENNReal.div_le_iff_le_mul (.inl hΔ₁_pos.ne') (.inl ENNReal.ofReal_ne_top)]
    calc
      awayRadius X f h xbar Δ₁ ≤ ENNReal.ofReal ‖xbar - xtilde‖ :=
        awayRadius_le_of_mem ⟨hxtilde_X, hxtilde_h⟩
      _ = ENNReal.ofReal (‖xbar - xhat‖ / Δ₂) * ENNReal.ofReal Δ₁ := by
        rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hΔ₂.le), hnorm]
        dsimp [θ]; congr 1; ring
  calc
    descentSlowness X f h xbar Δ₁ * ENNReal.ofReal Δ₂
      ≤ ENNReal.ofReal (‖xbar - xhat‖ / Δ₂) * ENNReal.ofReal Δ₂ := mul_le_mul_left hs₁_le _
    _ = ENNReal.ofReal ‖xbar - xhat‖ := by
      rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hΔ₂.le), div_mul_cancel₀ _ hΔ₂.ne']

/-- **Optimality-gap bound from descent-slowness**: for any convex set `X` with nonempty
`optSet X f`, affine minorant `h` of `f` on `X`, `xbar ∈ X` having pointwise quadratic growth with
modulus `μStar > 0`, and `Δ > 0`,
`ENNReal.ofReal (f xbar - optVal X f) ≤ ENNReal.ofReal Δ ⊔ ...`. -/
theorem gap_le_of_descentSlowness {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E}
    {μStar Δ : ℝ} (hXstar : (optSet X f).Nonempty) (hX : Convex ℝ X)
    (hh : IsAffineMinorantOn X f h) (hxbar : xbar ∈ X) (hμStar : 0 < μStar)
    (hqg : HasPointwiseQG X f μStar xbar) (hΔ : 0 < Δ) :
    ENNReal.ofReal (f xbar - optVal X f) ≤
      ENNReal.ofReal Δ ⊔ (2 / (ENNReal.ofReal μStar * descentSlowness X f h xbar Δ ^ 2)) := by
  set ΔStar : ℝ := f xbar - optVal X f
  by_cases hle : ΔStar ≤ Δ
  · exact (ENNReal.ofReal_le_ofReal hle).trans le_sup_left
  push Not at hle
  have hΔStar_pos : 0 < ΔStar := hΔ.trans hle
  set s := descentSlowness X f h xbar Δ
  by_cases hs0 : s = 0
  · rw [hs0, sq, zero_mul, mul_zero, ENNReal.div_zero (by norm_num)]; exact le_top
  have hdStar_le : awayRadius X f h xbar ΔStar ≤
      ENNReal.ofReal (Metric.infDist xbar (optSet X f)) := by
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hXstar), Metric.infEDist]
    refine le_iInf₂ fun xStar hxStar ↦ ?_
    rw [edist_dist, dist_eq_norm]
    refine awayRadius_le_of_mem ⟨hxStar.1, ?_⟩
    dsimp [ΔStar]; linarith [hh xStar hxStar.1, optVal_eq_apply hxStar]
  set D : ℝ := Metric.infDist xbar (optSet X f)
  have hD_nn : 0 ≤ D := Metric.infDist_nonneg
  have hs_le_div : s ≤ ENNReal.ofReal (D / ΔStar) := by
    refine (descentSlowness_mono hX hh hxbar hΔ hle.le).trans ?_
    rw [descentSlowness_def, ENNReal.ofReal_div_of_pos hΔStar_pos]
    exact ENNReal.div_le_div_right hdStar_le _
  have hs_ne_top : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs_le_div
  set sr : ℝ := s.toReal
  have hsr_pos : 0 < sr := ENNReal.toReal_pos hs0 hs_ne_top
  have hs_eq : s = ENNReal.ofReal sr := (ENNReal.ofReal_toReal hs_ne_top).symm
  have hsr_le : sr ≤ D / ΔStar := by
    rw [hs_eq] at hs_le_div
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hD_nn hΔStar_pos.le)).mp hs_le_div
  have hΔStar_le_D : ΔStar ≤ D / sr := by
    rw [le_div_iff₀ hsr_pos, mul_comm]; exact (le_div_iff₀ hΔStar_pos).mp hsr_le
  have hqg' : (μStar / 2) * D ^ 2 ≤ ΔStar := hqg
  have hD_pos : 0 < D := by
    by_contra hD0; push Not at hD0
    rw [le_antisymm hD0 hD_nn, zero_div] at hΔStar_le_D; linarith
  have hD_ub : D ≤ 2 / (μStar * sr) := by
    rw [le_div_iff₀ (mul_pos hμStar hsr_pos)]
    have h1 := mul_le_mul_of_nonneg_right hqg' hsr_pos.le
    have h2 := (le_div_iff₀ hsr_pos).mp hΔStar_le_D
    nlinarith
  have hgap_real : ΔStar ≤ 2 / (μStar * sr ^ 2) := by
    calc
      ΔStar ≤ D / sr := hΔStar_le_D
      _ ≤ (2 / (μStar * sr)) / sr := div_le_div_of_nonneg_right hD_ub hsr_pos.le
      _ = 2 / (μStar * sr ^ 2) := by rw [div_div, mul_assoc, sq]
  refine le_trans ?_ le_sup_right
  have hrhs : 2 / (ENNReal.ofReal μStar * s ^ 2) = ENNReal.ofReal (2 / (μStar * sr ^ 2)) := by
    rw [hs_eq, ← ENNReal.ofReal_pow hsr_pos.le, ← ENNReal.ofReal_mul hμStar.le,
      ENNReal.ofReal_div_of_pos (mul_pos hμStar (sq_pos_of_pos hsr_pos)), ENNReal.ofReal_ofNat]
  rw [hrhs]; exact ENNReal.ofReal_le_ofReal hgap_real

private lemma ofReal_max_eq_sup (a b : ℝ) :
    ENNReal.ofReal (max a b) = ENNReal.ofReal a ⊔ ENNReal.ofReal b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, sup_eq_right.mpr (ENNReal.ofReal_le_ofReal h)]
  · rw [max_eq_left h, sup_eq_left.mpr (ENNReal.ofReal_le_ofReal h)]

/-- Real-valued specialization of `gap_le_of_descentSlowness` when `0 < descentSlowness` and
`descentSlowness < ⊤`. -/
theorem gap_le_of_descentSlowness_real {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ} {xbar : E}
    {μStar Δ : ℝ} (hXstar : (optSet X f).Nonempty) (hX : Convex ℝ X)
    (hh : IsAffineMinorantOn X f h) (hxbar : xbar ∈ X) (hμStar : 0 < μStar)
    (hqg : HasPointwiseQG X f μStar xbar) (hΔ : 0 < Δ)
    (hs_pos : 0 < descentSlowness X f h xbar Δ)
    (hs_lt_top : descentSlowness X f h xbar Δ < ⊤) :
    f xbar - optVal X f ≤
      max Δ (2 / (μStar * (descentSlowness X f h xbar Δ).toReal ^ 2)) := by
  have hbound := gap_le_of_descentSlowness hXstar hX hh hxbar hμStar hqg hΔ
  set sr := (descentSlowness X f h xbar Δ).toReal
  have hsr_pos : 0 < sr := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
  have hs_eq : descentSlowness X f h xbar Δ = ENNReal.ofReal sr :=
    (ENNReal.ofReal_toReal hs_lt_top.ne).symm
  have hrhs : ENNReal.ofReal Δ ⊔
      (2 / (ENNReal.ofReal μStar * descentSlowness X f h xbar Δ ^ 2)) =
      ENNReal.ofReal (max Δ (2 / (μStar * sr ^ 2))) := by
    rw [hs_eq, ← ENNReal.ofReal_pow hsr_pos.le, ← ENNReal.ofReal_mul hμStar.le,
      ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_div_of_pos (mul_pos hμStar (sq_pos_of_pos hsr_pos)),
      ← ofReal_max_eq_sup]
  rw [hrhs] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left hΔ.le)).mp hbound

/-- `(μ, Δ)` affine W-certificate for `f` at `xbar` on `X`: `h` is an affine minorant of `f` on `X`
and `ENNReal.ofReal (2 / (μ * Δ)) ≤ descentSlowness X f h xbar Δ ^ 2`. -/
def IsWCertificate (X : Set E) (f : E → ℝ) (xbar : E) (μ Δ : ℝ) (h : E →ᴬ[ℝ] ℝ) : Prop :=
  IsAffineMinorantOn X f h ∧ ENNReal.ofReal (2 / (μ * Δ)) ≤ descentSlowness X f h xbar Δ ^ 2

/-- Definitional unfolding of `IsWCertificate`. -/
theorem isWCertificate_def (X : Set E) (f : E → ℝ) (xbar : E) (μ Δ : ℝ) (h : E →ᴬ[ℝ] ℝ) :
    IsWCertificate X f xbar μ Δ h =
      (IsAffineMinorantOn X f h ∧
        ENNReal.ofReal (2 / (μ * Δ)) ≤ descentSlowness X f h xbar Δ ^ 2) := rfl

/-- Unfolding equivalence for `IsWCertificate`. -/
@[simp, grind =]
theorem isWCertificate_iff {X : Set E} {f : E → ℝ} {xbar : E} {μ Δ : ℝ} {h : E →ᴬ[ℝ] ℝ} :
    IsWCertificate X f xbar μ Δ h ↔
      IsAffineMinorantOn X f h ∧
        ENNReal.ofReal (2 / (μ * Δ)) ≤ descentSlowness X f h xbar Δ ^ 2 := Iff.rfl

/-- Optimality-gap bound from a concrete `(μ, Δ)` W-certificate `h`. -/
theorem IsWCertificate.gap_le {X : Set E} {f : E → ℝ} {xbar : E} {μStar μ Δ : ℝ} {h : E →ᴬ[ℝ] ℝ}
    (hcert : IsWCertificate X f xbar μ Δ h) (hXstar : (optSet X f).Nonempty) (hX : Convex ℝ X)
    (hxbar : xbar ∈ X) (hμStar : 0 < μStar) (hqg : HasPointwiseQG X f μStar xbar)
    (hμ : 0 < μ) (hΔ : 0 < Δ) :
    f xbar - optVal X f ≤ max Δ (μ * Δ / μStar) := by
  have hbound := gap_le_of_descentSlowness hXstar hX hcert.1 hxbar hμStar hqg hΔ
  have hdiv_le : 2 / (ENNReal.ofReal μStar * descentSlowness X f h xbar Δ ^ 2) ≤
      2 / (ENNReal.ofReal μStar * ENNReal.ofReal (2 / (μ * Δ))) :=
    ENNReal.div_le_div_left (mul_le_mul_right hcert.2 _) 2
  have hsim : 2 / (ENNReal.ofReal μStar * ENNReal.ofReal (2 / (μ * Δ))) =
      ENNReal.ofReal (μ * Δ / μStar) := by
    have hpos_den : 0 < μStar * (2 / (μ * Δ)) := mul_pos hμStar (div_pos two_pos (mul_pos hμ hΔ))
    rw [← ENNReal.ofReal_mul hμStar.le, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_div_of_pos hpos_den]
    congr 1; field_simp [hμ.ne', hΔ.ne', hμStar.ne']
  have hsup : ENNReal.ofReal (f xbar - optVal X f) ≤
      ENNReal.ofReal (max Δ (μ * Δ / μStar)) :=
    (hbound.trans (sup_le_sup_left (hdiv_le.trans_eq hsim) _)).trans_eq
      (ofReal_max_eq_sup _ _).symm
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left hΔ.le)).mp hsup

/-- **Optimality-gap bound from existence of a `(μ, Δ)` W-certificate**: if `xbar ∈ X` satisfies
pointwise quadratic growth with modulus `μStar > 0` and admits a `(μ, Δ)` W-certificate (`μ > 0`,
`Δ > 0`), then `f xbar - optVal X f ≤ max Δ (μ * Δ / μStar)`. -/
theorem gap_le_of_isWCertificate {X : Set E} {f : E → ℝ} {xbar : E} {μStar μ Δ : ℝ}
    (hXstar : (optSet X f).Nonempty) (hX : Convex ℝ X) (hxbar : xbar ∈ X) (hμStar : 0 < μStar)
    (hqg : HasPointwiseQG X f μStar xbar) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hcert : ∃ h, IsWCertificate X f xbar μ Δ h) :
    f xbar - optVal X f ≤ max Δ (μ * Δ / μStar) := by
  obtain ⟨h, hh⟩ := hcert
  exact hh.gap_le hXstar hX hxbar hμStar hqg hμ hΔ

/-- When `μ ≤ μStar`, a `(μ, Δ)` W-certificate guarantees `f xbar - optVal X f ≤ Δ`. -/
theorem gap_le_delta_of_isWCertificate {X : Set E} {f : E → ℝ} {xbar : E} {μStar μ Δ : ℝ}
    (hXstar : (optSet X f).Nonempty) (hX : Convex ℝ X) (hxbar : xbar ∈ X) (hμStar : 0 < μStar)
    (hqg : HasPointwiseQG X f μStar xbar) (hμ : 0 < μ) (hμ_le : μ ≤ μStar) (hΔ : 0 < Δ)
    (hcert : ∃ h, IsWCertificate X f xbar μ Δ h) :
    f xbar - optVal X f ≤ Δ := by
  refine (gap_le_of_isWCertificate hXstar hX hxbar hμStar hqg hμ hΔ hcert).trans (max_le le_rfl ?_)
  rw [div_le_iff₀ hμStar, mul_comm Δ μStar]; exact mul_le_mul_of_nonneg_right hμ_le hΔ.le

/-- Certified optimality-gap predicate for `(xbar, μ, Δ)` relative to modulus `μStar`:
`f xbar - optVal X f ≤ max Δ (μ * Δ / μStar)`. -/
def IsCertifiedGap (X : Set E) (f : E → ℝ) (μStar : ℝ) (xbar : E) (μ Δ : ℝ) : Prop :=
  f xbar - optVal X f ≤ max Δ (μ * Δ / μStar)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `IsCertifiedGap`. -/
theorem isCertifiedGap_def (X : Set E) (f : E → ℝ) (μStar : ℝ) (xbar : E) (μ Δ : ℝ) :
    IsCertifiedGap X f μStar xbar μ Δ = (f xbar - optVal X f ≤ max Δ (μ * Δ / μStar)) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Unfolding equivalence for `IsCertifiedGap`. -/
@[simp, grind =]
theorem isCertifiedGap_iff {X : Set E} {f : E → ℝ} {μStar : ℝ} {xbar : E} {μ Δ : ℝ} :
    IsCertifiedGap X f μStar xbar μ Δ ↔ f xbar - optVal X f ≤ max Δ (μ * Δ / μStar) := Iff.rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Monotonicity of `IsCertifiedGap` in the gap parameter `Δ₁ ≤ Δ₂` when `0 ≤ μ` and `0 < μStar`. -/
theorem IsCertifiedGap.mono_delta {X : Set E} {f : E → ℝ} {μStar : ℝ} {xbar : E} {μ Δ₁ Δ₂ : ℝ}
    (h : IsCertifiedGap X f μStar xbar μ Δ₁) (hμ : 0 ≤ μ) (hμStar : 0 < μStar)
    (hΔ : Δ₁ ≤ Δ₂) : IsCertifiedGap X f μStar xbar μ Δ₂ :=
  h.trans (max_le_max hΔ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hμ) hμStar.le))

/-- Any `(μ, Δ)` W-certificate establishes `IsCertifiedGap X f μStar xbar μ Δ`. -/
theorem IsWCertificate.isCertifiedGap {X : Set E} {f : E → ℝ} {xbar : E} {μStar μ Δ : ℝ}
    {h : E →ᴬ[ℝ] ℝ} (hcert : IsWCertificate X f xbar μ Δ h) (hXstar : (optSet X f).Nonempty)
    (hX : Convex ℝ X) (hxbar : xbar ∈ X) (hμStar : 0 < μStar)
    (hqg : HasPointwiseQG X f μStar xbar) (hμ : 0 < μ) (hΔ : 0 < Δ) :
    IsCertifiedGap X f μStar xbar μ Δ :=
  hcert.gap_le hXstar hX hxbar hμStar hqg hμ hΔ

/-- Direct certification when an affine minorant `h` satisfies `f xbar - Δ ≤ h x` for all `x ∈ X`:
then `f xbar - optVal X f ≤ Δ` and `IsCertifiedGap X f μStar xbar μ Δ` holds unconditionally. -/
theorem isCertifiedGap_of_forall_le_minorant {X : Set E} {f : E → ℝ} {h : E →ᴬ[ℝ] ℝ}
    {μStar : ℝ} {xbar : E} {μ Δ : ℝ} (hXstar : (optSet X f).Nonempty)
    (hh : IsAffineMinorantOn X f h) (hlb : ∀ x ∈ X, f xbar - Δ ≤ h x) :
    f xbar - optVal X f ≤ Δ ∧ IsCertifiedGap X f μStar xbar μ Δ := by
  obtain ⟨xStar, hxStar⟩ := hXstar
  have hgap : f xbar - optVal X f ≤ Δ := by
    linarith [hlb xStar hxStar.1, hh xStar hxStar.1, optVal_eq_apply hxStar]
  exact ⟨hgap, hgap.trans (le_max_left _ _)⟩

end AffineCertificate

/-! ### Section 3 — Slater Affine-Cut Projection Aggregation -/

private lemma nonneg_of_forall_pos_add_mul_nonneg {p q : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ p + ε * q) : 0 ≤ p := by
  by_contra hp; push Not at hp
  have hq : 0 < |q| + 1 := by positivity
  let ε : ℝ := (-p / 2) / (|q| + 1)
  have hε : 0 < ε := div_pos (by linarith) hq
  have hle : ε * q ≤ ε * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hε.le
  have hmul : ε * (|q| + 1) = -p / 2 := div_mul_cancel₀ (-p / 2) hq.ne'
  nlinarith [h ε hε, abs_nonneg q]

section SlaterProjectionAggregation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma affine_apply_sub (h : E →ᴬ[ℝ] ℝ) (x y : E) :
    h x - h y = ⟪(InnerProductSpace.toDual ℝ E).symm h.contLinear, x - y⟫_ℝ := by
  rw [InnerProductSpace.toDual_symm_apply]
  exact (h.contLinear_apply_vsub x y).symm

/-- **Slater affine-cut projection aggregation**: let `X ⊆ E` be closed and convex with `xbar ∈ X`,
and let `H : ι → (E →ᴬ[ℝ] ℝ)` be a finite family of continuous affine cuts at level `ℓ : ℝ`.
Assume:
- Relative Slater condition: `∃ z ∈ X, ∀ i, H i z < ℓ`,
- Center violation: `∃ i, ℓ < H i xbar`.
Let `F := {x ∈ X | ∀ i, H i x ≤ ℓ}` and `xProj := Optimization.metricProj F xbar`.
Then `F` is nonempty, closed, and convex, `xProj ∈ F`, `xProj ≠ xbar`, and there exist normalized
dual multipliers `lam : ι → ℝ` and total multiplier `Λ : ℝ` such that `0 < Λ`, `∀ i, 0 ≤ lam i`,
`∑ i, lam i = 1`, complementary slackness `∀ i, lam i * (H i xProj - ℓ) = 0` holds, and the convex
aggregate `aAgg := ∑ i, lam i • H i` satisfies `aAgg xProj = ℓ`, `ℓ < aAgg xbar`,
`xProj = Optimization.metricProj {x ∈ X | aAgg x ≤ ℓ} xbar`, the three-point inequality on
`{x ∈ X | aAgg x ≤ ℓ}`, and the KKT normal-cone inclusion. -/
theorem exists_slater_affine_aggregate {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {xbar : E} (hxbar : xbar ∈ X) (ℓ : ℝ) {ι : Type*} [Fintype ι] (H : ι → (E →ᴬ[ℝ] ℝ))
    (hSlater : ∃ z ∈ X, ∀ i, H i z < ℓ) (hViol : ∃ i, ℓ < H i xbar) :
    let F : Set E := {x ∈ X | ∀ i, H i x ≤ ℓ}
    let xProj : E := Optimization.metricProj F xbar
    F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧ xProj ∈ F ∧ xProj ≠ xbar ∧
      ∃ (lam : ι → ℝ) (Λ : ℝ),
        0 < Λ ∧ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
        (∀ i, lam i * (H i xProj - ℓ) = 0) ∧
        let aAgg : E →ᴬ[ℝ] ℝ := ∑ i, lam i • H i
        aAgg xProj = ℓ ∧ ℓ < aAgg xbar ∧
        xProj = Optimization.metricProj {x ∈ X | aAgg x ≤ ℓ} xbar ∧
        (∀ xhat ∈ {x ∈ X | aAgg x ≤ ℓ},
          ‖xbar - xProj‖ ^ 2 + ‖xProj - xhat‖ ^ 2 ≤ ‖xbar - xhat‖ ^ 2) ∧
        -(2 • (xProj - xbar) + Λ • (InnerProductSpace.toDual ℝ E).symm aAgg.contLinear) ∈
          Optimization.normalCone X xProj := by
  classical
  intro F xProj
  obtain ⟨z₀, hz₀_X, hz₀_lt⟩ := hSlater
  have hF_ne : F.Nonempty := ⟨z₀, hz₀_X, fun i ↦ (hz₀_lt i).le⟩
  have hF_closed : IsClosed F := by
    have heq : F = X ∩ ⋂ i : ι, {x : E | H i x ≤ ℓ} := by ext x; simp [F]
    rw [heq]
    exact hX_closed.inter (isClosed_iInter fun i ↦ isClosed_le (H i).continuous continuous_const)
  have hF_conv : Convex ℝ F := fun x hx y hy a b ha hb hab ↦
    ⟨hX_conv hx.1 hy.1 ha hb hab,
      fun i ↦ (convex_affineSublevel hX_conv (H i) ℓ ⟨hx.1, hx.2 i⟩ ⟨hy.1, hy.2 i⟩ ha hb hab).2⟩
  have hxProj_mem : xProj ∈ F := Optimization.metricProj_mem hF_ne hF_closed hF_conv xbar
  have hxProj_ne : xProj ≠ xbar := fun heq ↦ by
    obtain ⟨i₀, hi₀⟩ := hViol; have hle := hxProj_mem.2 i₀; rw [heq] at hle; linarith
  set dSq : ℝ := ‖xbar - xProj‖ ^ 2
  let W : Set (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :=
    {w | ∃ x ∈ X, ∃ t : ℝ, 0 < t ∧ ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧
      w = WithLp.toLp 2 (‖xbar - x‖ ^ 2 - dSq + t,
        WithLp.toLp 2 (fun i ↦ H i x - ℓ + s i))}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, hx₁, t₁, ht₁, s₁, hs₁, rfl⟩ _ ⟨x₂, hx₂, t₂, ht₂, s₂, hs₂, rfl⟩ u v hu hv huv
    have hpos : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < u * p + v * q := fun {p q} hp hq ↦ by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hp) (mul_nonneg hv hq.le)
    set x := u • x₁ + v • x₂
    have hnorm_conv : ‖xbar - x‖ ^ 2 ≤ u * ‖xbar - x₁‖ ^ 2 + v * ‖xbar - x₂‖ ^ 2 := by
      have hcomb : xbar - x = u • (xbar - x₁) + v • (xbar - x₂) := by
        dsimp [x]; rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, huv, one_smul]
      have htri : ‖xbar - x‖ ≤ u * ‖xbar - x₁‖ + v * ‖xbar - x₂‖ := by
        rw [hcomb]
        exact (norm_add_le _ _).trans_eq
          (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv])
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hid : u * ‖xbar - x₁‖ ^ 2 + v * ‖xbar - x₂‖ ^ 2 -
          (u * ‖xbar - x₁‖ + v * ‖xbar - x₂‖) ^ 2 =
          u * v * (‖xbar - x₁‖ - ‖xbar - x₂‖) ^ 2 := by
        rw [show v = 1 - u by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖xbar - x₁‖ - ‖xbar - x₂‖))]
    set Δt := (u * ‖xbar - x₁‖ ^ 2 + v * ‖xbar - x₂‖ ^ 2) - ‖xbar - x‖ ^ 2
    refine ⟨x, hX_conv hx₁ hx₂ hu hv huv, Δt + (u * t₁ + v * t₂),
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hnorm_conv) (hpos ht₁ ht₂),
      fun i ↦ u * s₁ i + v * s₂ i, fun i ↦ hpos (hs₁ i) (hs₂ i),
      (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ ι)).injective (Prod.ext ?_ ?_)⟩
    · change u * (‖xbar - x₁‖ ^ 2 - dSq + t₁) + v * (‖xbar - x₂‖ ^ 2 - dSq + t₂) =
        ‖xbar - x‖ ^ 2 - dSq + (Δt + (u * t₁ + v * t₂))
      dsimp [Δt]; linear_combination -dSq * huv
    · ext i
      change u * (H i x₁ - ℓ + s₁ i) + v * (H i x₂ - ℓ + s₂ i) =
        H i x - ℓ + (u * s₁ i + v * s₂ i)
      have hline : x = AffineMap.lineMap x₁ x₂ v := by
        dsimp [x]; rw [AffineMap.lineMap_apply_module, show 1 - v = u by linarith]
      rw [hline, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        show 1 - v = u by linarith, smul_eq_mul, smul_eq_mul]
      linear_combination -ℓ * huv
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (‖xbar - z₀‖ ^ 2 - dSq + 1, WithLp.toLp 2 (fun i ↦ H i z₀ - ℓ + 1)),
      z₀, hz₀_X, 1, zero_lt_one, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have h0_not_mem : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) ∉ W := by
    rintro ⟨x, hx_X, t, ht, s, hs, heq⟩
    have hfst : ‖xbar - x‖ ^ 2 - dSq + t = 0 := congrArg (fun z ↦ z.fst) heq.symm
    have hfeas : x ∈ F := ⟨hx_X, fun i ↦ by
      have hsnd : H i x - ℓ + s i = 0 := congrArg (fun z ↦ z.snd i) heq.symm
      linarith [hs i]⟩
    have h3 := norm_sub_metricProj_sq_add_le hF_ne hF_closed hF_conv xbar hfeas
    nlinarith [sq_nonneg ‖xProj - x‖]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let α : ℝ := v.fst
  let β : ι → ℝ := fun i ↦ v.snd i
  have hsep : ∀ {x : E}, x ∈ X → ∀ {t : ℝ}, 0 < t → ∀ {s : ι → ℝ}, (∀ i, 0 < s i) →
      0 ≤ α * (‖xbar - x‖ ^ 2 - dSq + t) + ∑ i : ι, β i * (H i x - ℓ + s i) := by
    intro x hx t ht s hs
    have hle := hvW _ ⟨x, hx, t, ht, s, hs, rfl⟩
    rw [WithLp.prod_inner_apply, PiLp.inner_apply] at hle
    simpa [α, β, RCLike.inner_apply, mul_comm] using hle
  have hα_nn : 0 ≤ α := by
    by_contra hα_neg; push Not at hα_neg
    let B : ℝ := α * (‖xbar - z₀‖ ^ 2 - dSq) + ∑ i : ι, β i * (H i z₀ - ℓ + 1)
    let t : ℝ := (|B| + 1) / (-α)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hα_neg)
    have hle := hsep hz₀_X ht (s := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    have hcancel : α * t = -(|B| + 1) := by dsimp [t]; field_simp [hα_neg.ne]
    nlinarith [le_abs_self B]
  have hβ_nn : ∀ i : ι, 0 ≤ β i := fun i₀ ↦ by
    by_contra hβ_neg; push Not at hβ_neg
    let B : ℝ := α * (‖xbar - z₀‖ ^ 2 - dSq + 1) + ∑ i : ι, β i * (H i z₀ - ℓ) +
      ∑ i ∈ Finset.univ.erase i₀, β i
    let M : ℝ := (|B| + 1) / (-β i₀)
    have hM : 0 < M := div_pos (by positivity) (neg_pos.mpr hβ_neg)
    let s : ι → ℝ := fun i ↦ if i = i₀ then M else 1
    have hle := hsep hz₀_X zero_lt_one (s := s) (fun i ↦ by dsimp [s]; split_ifs <;> linarith)
    have hsum_split : ∑ i : ι, β i * (H i z₀ - ℓ + s i) =
        (∑ i : ι, β i * (H i z₀ - ℓ)) + (∑ i ∈ Finset.univ.erase i₀, β i) + β i₀ * M := by
      have h1 : ∑ i : ι, β i * (H i z₀ - ℓ + s i) =
          (∑ i : ι, β i * (H i z₀ - ℓ)) + ∑ i : ι, β i * s i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : ι, β i * s i = β i₀ * M + ∑ i ∈ Finset.univ.erase i₀, β i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        exact congrArg₂ (· + ·) (by simp [s])
          (Finset.sum_congr rfl fun i hi ↦ by simp [s, Finset.ne_of_mem_erase hi])
      linarith
    have hcancel : β i₀ * M = -(|B| + 1) := by dsimp [M]; field_simp [hβ_neg.ne]
    nlinarith [le_abs_self B]
  have hFJ : ∀ x ∈ X,
      0 ≤ α * (‖xbar - x‖ ^ 2 - dSq) + ∑ i : ι, β i * (H i x - ℓ) := fun x hx ↦
    nonneg_of_forall_pos_add_mul_nonneg (q := α + ∑ i : ι, β i) fun ε hε ↦ by
      have hle := hsep hx hε (s := fun _ ↦ ε) (fun _ ↦ hε)
      have hsum : ∑ i : ι, β i * (H i x - ℓ + ε) =
          (∑ i : ι, β i * (H i x - ℓ)) + ε * ∑ i : ι, β i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn fun hα0 ↦ ?_
    have hhat := hFJ z₀ hz₀_X; rw [← hα0, zero_mul, zero_add] at hhat
    have hnp : ∀ i ∈ (Finset.univ : Finset ι), β i * (H i z₀ - ℓ) ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hβ_nn i) (sub_nonpos.mpr (hz₀_lt i).le)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi ↦ neg_nonneg.mpr (hnp i hi))).mp
      (by rw [Finset.sum_neg_distrib, neg_eq_zero]; exact le_antisymm (Finset.sum_nonpos hnp) hhat)
    exact hv0 ((WithLp.equiv 2 (ℝ × EuclideanSpace ℝ ι)).injective (Prod.ext hα0.symm
      (by ext i; exact (mul_eq_zero.mp (neg_eq_zero.mp (hall0 i (Finset.mem_univ i)))).resolve_right
            (by linarith [hz₀_lt i]))))
  let η : ι → ℝ := fun i ↦ β i / α
  have hη_nn : ∀ i : ι, 0 ≤ η i := fun i ↦ div_nonneg (hβ_nn i) hα_pos.le
  have hLag : ∀ x ∈ X, 0 ≤ (‖xbar - x‖ ^ 2 - dSq) + ∑ i : ι, η i * (H i x - ℓ) := fun x hx ↦ by
    have hdiv := div_nonneg (hFJ x hx) hα_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div] at hdiv
    simpa only [mul_div_right_comm, η] using hdiv
  have hcs_η : ∀ i : ι, η i * (H i xProj - ℓ) = 0 := by
    have h0 := hLag xProj hxProj_mem.1
    dsimp [dSq] at h0; rw [sub_self, zero_add] at h0
    have hnp : ∀ i ∈ (Finset.univ : Finset ι), η i * (H i xProj - ℓ) ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hη_nn i) (sub_nonpos.mpr (hxProj_mem.2 i))
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi ↦ neg_nonneg.mpr (hnp i hi))).mp
      (by rw [Finset.sum_neg_distrib, neg_eq_zero]; exact le_antisymm (Finset.sum_nonpos hnp) h0)
    exact fun i ↦ neg_eq_zero.mp (hall0 i (Finset.mem_univ i))
  set Λ : ℝ := ∑ i : ι, η i
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun i _ ↦ hη_nn i
  have hΛ_pos : 0 < Λ := by
    refine lt_of_le_of_ne hΛ_nn fun hΛ0 ↦ ?_
    have hη0 : ∀ i : ι, η i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hη_nn j)).mp hΛ0.symm i (Finset.mem_univ i)
    have hbar := hLag xbar hxbar
    simp only [hη0, zero_mul, Finset.sum_const_zero, add_zero, sub_self, norm_zero] at hbar
    have hdSq_le : dSq ≤ 0 := by linarith
    have hnorm0 : ‖xbar - xProj‖ = 0 := by nlinarith [norm_nonneg (xbar - xProj)]
    exact hxProj_ne (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  let lam : ι → ℝ := fun i ↦ η i / Λ
  have hlam_nn : ∀ i : ι, 0 ≤ lam i := fun i ↦ div_nonneg (hη_nn i) hΛ_pos.le
  have hlam_sum : ∑ i : ι, lam i = 1 := by dsimp [lam]; rw [← Finset.sum_div, div_self hΛ_pos.ne']
  have hcs_lam : ∀ i : ι, lam i * (H i xProj - ℓ) = 0 := fun i ↦ by
    dsimp [lam]; rw [div_mul_eq_mul_div, hcs_η i, zero_div]
  let aAgg : E →ᴬ[ℝ] ℝ := ∑ i : ι, lam i • H i
  have haAgg_apply : ∀ x : E, aAgg x = ∑ i : ι, lam i * H i x := fun x ↦ by
    dsimp [aAgg]; rw [sum_continuousAffineMap_apply]; simp
  have haAgg_proj : aAgg xProj = ℓ := by
    rw [haAgg_apply]
    have hsum0 : ∑ i : ι, lam i * (H i xProj - ℓ) = 0 := by simp [hcs_lam]
    have hsplit : ∑ i : ι, lam i * (H i xProj - ℓ) =
        (∑ i : ι, lam i * H i xProj) - (∑ i : ι, lam i) * ℓ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlam_sum, one_mul] at hsplit; linarith
  have hLag_agg : ∀ x ∈ X, 0 ≤ (‖xbar - x‖ ^ 2 - dSq) + Λ * (aAgg x - ℓ) := fun x hx ↦ by
    have h := hLag x hx
    have hrew : ∑ i : ι, η i * (H i x - ℓ) = Λ * (aAgg x - ℓ) := by
      have h1 : ∑ i : ι, η i * (H i x - ℓ) = (∑ i : ι, η i * H i x) - (∑ i : ι, η i) * ℓ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : ι, η i * H i x = Λ * ∑ i : ι, lam i * H i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show η i = Λ * lam i by dsimp [lam]; rw [mul_div_cancel₀ _ hΛ_pos.ne'], mul_assoc]
      rw [h1, h2, haAgg_apply]; dsimp [Λ]; ring
    rwa [hrew] at h
  set gAgg : E := (InnerProductSpace.toDual ℝ E).symm aAgg.contLinear
  have hkkt : -(2 • (xProj - xbar) + Λ • gAgg) ∈ Optimization.normalCone X xProj := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hxProj_mem.1, fun y hy ↦ ?_⟩
    have hline_ineq : ∀ ε : ℝ, 0 < ε →
        0 ≤ (2 * ⟪xProj - xbar, y - xProj⟫_ℝ + Λ * ⟪gAgg, y - xProj⟫_ℝ) +
          ε * ‖y - xProj‖ ^ 2 := by
      intro ε hε
      set t : ℝ := min (1 / 2) (ε / (‖y - xProj‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht_le_div : t ≤ ε / (‖y - xProj‖ ^ 2 + 1) := min_le_right _ _
      set xt : E := (1 - t) • xProj + t • y
      have hxt_X : xt ∈ X :=
        hX_conv hxProj_mem.1 hy (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
      have hnorm_xt : ‖xbar - xt‖ ^ 2 - dSq =
          2 * t * ⟪xProj - xbar, y - xProj⟫_ℝ + t ^ 2 * ‖y - xProj‖ ^ 2 := by
        have h1 : xbar - xt = (xbar - xProj) - t • (y - xProj) := by dsimp [xt]; module
        rw [h1, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
          inner_smul_right, show ⟪xbar - xProj, y - xProj⟫_ℝ = -⟪xProj - xbar, y - xProj⟫_ℝ by
            rw [← neg_sub xProj xbar, inner_neg_left]]
        dsimp [dSq]; ring
      have haAgg_xt : aAgg xt - ℓ = t * ⟪gAgg, y - xProj⟫_ℝ := by
        rw [← haAgg_proj, affine_apply_sub aAgg,
          show xt - xProj = t • (y - xProj) by dsimp [xt]; module, inner_smul_right]
      have hL := hLag_agg xt hxt_X
      rw [hnorm_xt, haAgg_xt] at hL
      have hdiv := div_nonneg hL ht_pos.le
      have hsim : (2 * t * ⟪xProj - xbar, y - xProj⟫_ℝ + t ^ 2 * ‖y - xProj‖ ^ 2 +
          Λ * (t * ⟪gAgg, y - xProj⟫_ℝ)) / t =
          (2 * ⟪xProj - xbar, y - xProj⟫_ℝ + Λ * ⟪gAgg, y - xProj⟫_ℝ) +
            t * ‖y - xProj‖ ^ 2 := by field_simp [ht_pos.ne']; ring
      have ht_le_ε : t ≤ ε := ht_le_div.trans
        (div_le_self hε.le (by linarith [sq_nonneg ‖y - xProj‖]))
      have ht_bound2 : t * ‖y - xProj‖ ^ 2 ≤ ε * ‖y - xProj‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht_le_ε (sq_nonneg _)
      rw [hsim] at hdiv; linarith
    have h0 := nonneg_of_forall_pos_add_mul_nonneg hline_ineq
    rw [show (2 : ℕ) • (xProj - xbar) = (2 : ℝ) • (xProj - xbar) from Nat.cast_smul_eq_nsmul ℝ 2 _
      |>.symm, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith
  set C_agg : Set E := {x ∈ X | aAgg x ≤ ℓ}
  have hxProj_Cagg : xProj ∈ C_agg := ⟨hxProj_mem.1, haAgg_proj.le⟩
  have hCagg_ne : C_agg.Nonempty := ⟨xProj, hxProj_Cagg⟩
  have hCagg_closed : IsClosed C_agg := isClosed_affineSublevel hX_closed aAgg ℓ
  have hCagg_conv : Convex ℝ C_agg := convex_affineSublevel hX_conv aAgg ℓ
  have hxProj_eq_agg : xProj = Optimization.metricProj C_agg xbar := by
    rw [Optimization.eq_metricProj_iff hCagg_ne hCagg_closed hCagg_conv]
    refine ⟨hxProj_Cagg, fun y hy ↦ ?_⟩
    have hn := (Optimization.mem_normalCone_iff.mp hkkt).2 y hy.1
    rw [show (2 : ℕ) • (xProj - xbar) = (2 : ℝ) • (xProj - xbar) from Nat.cast_smul_eq_nsmul ℝ 2 _
      |>.symm, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hn
    have haff : ⟪gAgg, y - xProj⟫_ℝ ≤ 0 := by
      have hsub := affine_apply_sub aAgg y xProj
      rw [haAgg_proj] at hsub; linarith [hy.2]
    have hΛ_aff : Λ * ⟪gAgg, y - xProj⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΛ_pos.le haff
    have h2 : ⟪xProj - xbar, y - xProj⟫_ℝ = -⟪xbar - xProj, y - xProj⟫_ℝ := by
      rw [← neg_sub xbar xProj, inner_neg_left]
    linarith
  have haAgg_xbar : ℓ < aAgg xbar := by
    by_contra hle; push Not at hle
    exact hxProj_ne (hxProj_eq_agg.trans (Optimization.metricProj_eq_self ⟨hxbar, hle⟩))
  have hthree_point : ∀ xhat ∈ C_agg,
      ‖xbar - xProj‖ ^ 2 + ‖xProj - xhat‖ ^ 2 ≤ ‖xbar - xhat‖ ^ 2 := fun xhat hxhat ↦ by
    rw [hxProj_eq_agg]
    exact norm_sub_metricProj_sq_add_le hCagg_ne hCagg_closed hCagg_conv xbar hxhat
  exact ⟨hF_ne, hF_closed, hF_conv, hxProj_mem, hxProj_ne, lam, Λ, hΛ_pos, hlam_nn, hlam_sum,
    hcs_lam, haAgg_proj, haAgg_xbar, hxProj_eq_agg, hthree_point, hkkt⟩

/-- Deterministic selector returning an optimal KKT-normalized convex aggregate `∑ i, lam i • H i`
when the hypotheses of `exists_slater_affine_aggregate` hold, and `fallback` otherwise. -/
def slaterAggregate (X : Set E) (xbar : E) (ℓ : ℝ) {ι : Type*} [Fintype ι]
    (H : ι → (E →ᴬ[ℝ] ℝ)) (fallback : E →ᴬ[ℝ] ℝ) : E →ᴬ[ℝ] ℝ :=
  @dite (E →ᴬ[ℝ] ℝ)
    (IsClosed X ∧ Convex ℝ X ∧ xbar ∈ X ∧ (∃ z ∈ X, ∀ i, H i z < ℓ) ∧ ∃ i, ℓ < H i xbar)
    (Classical.propDecidable _)
    (fun h ↦
      let hex :=
        (exists_slater_affine_aggregate h.1 h.2.1 h.2.2.1 ℓ H h.2.2.2.1 h.2.2.2.2).2.2.2.2.2
      ∑ i, (Classical.choose hex) i • H i)
    (fun _ ↦ fallback)

/-- Full specification of `slaterAggregate` under the Slater and center-violation hypotheses:
`slaterAggregate X xbar ℓ H fallback` is a convex combination of `H i`, attains `ℓ` at
`xProj = Optimization.metricProj {x ∈ X | ∀ i, H i x ≤ ℓ} xbar`, strictly exceeds `ℓ` at `xbar`,
makes `xProj` the projection of `xbar` onto `{x ∈ X | aAgg x ≤ ℓ}`, satisfies the three-point
inequality on `{x ∈ X | aAgg x ≤ ℓ}`, and preserves `IsAffineMinorantOn X f`. -/
theorem slaterAggregate_spec {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {xbar : E} (hxbar : xbar ∈ X) (ℓ : ℝ) {ι : Type*} [Fintype ι] (H : ι → (E →ᴬ[ℝ] ℝ))
    (fallback : E →ᴬ[ℝ] ℝ)
    (hSlater : ∃ z ∈ X, ∀ i, H i z < ℓ) (hViol : ∃ i, ℓ < H i xbar) :
    let F : Set E := {x ∈ X | ∀ i, H i x ≤ ℓ}
    let xProj : E := Optimization.metricProj F xbar
    let aAgg : E →ᴬ[ℝ] ℝ := slaterAggregate X xbar ℓ H fallback
    F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧ xProj ∈ F ∧ xProj ≠ xbar ∧
      (∃ (lam : ι → ℝ) (Λ : ℝ),
        0 < Λ ∧ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
        aAgg = ∑ i, lam i • H i ∧
        (∀ i, lam i * (H i xProj - ℓ) = 0) ∧
        -(2 • (xProj - xbar) + Λ • (InnerProductSpace.toDual ℝ E).symm aAgg.contLinear) ∈
          Optimization.normalCone X xProj) ∧
      aAgg xProj = ℓ ∧ ℓ < aAgg xbar ∧
      xProj = Optimization.metricProj {x ∈ X | aAgg x ≤ ℓ} xbar ∧
      (∀ xhat ∈ {x ∈ X | aAgg x ≤ ℓ},
        ‖xbar - xProj‖ ^ 2 + ‖xProj - xhat‖ ^ 2 ≤ ‖xbar - xhat‖ ^ 2) ∧
      (∀ f : E → ℝ, (∀ i, IsAffineMinorantOn X f (H i)) → IsAffineMinorantOn X f aAgg) := by
  intro F xProj aAgg
  have hcond : IsClosed X ∧ Convex ℝ X ∧ xbar ∈ X ∧
      (∃ z ∈ X, ∀ i, H i z < ℓ) ∧ ∃ i, ℓ < H i xbar :=
    ⟨hX_closed, hX_conv, hxbar, hSlater, hViol⟩
  have haAgg_eq : aAgg =
      ∑ i, (Classical.choose
        (exists_slater_affine_aggregate hcond.1 hcond.2.1 hcond.2.2.1 ℓ H
          hcond.2.2.2.1 hcond.2.2.2.2).2.2.2.2.2) i • H i := by
    dsimp [aAgg, slaterAggregate]; rw [dite_eq_left hcond]
  set full := exists_slater_affine_aggregate hcond.1 hcond.2.1 hcond.2.2.1 ℓ H
    hcond.2.2.2.1 hcond.2.2.2.2
  set hex := full.2.2.2.2.2
  let lam := Classical.choose hex
  obtain ⟨Λ, hΛ_pos, hlam_nn, hlam_sum, hcs, hproj_eq, hxbar_lt, hmp, h3pt, hkkt⟩ :=
    Classical.choose_spec hex
  have haAgg_lam : aAgg = ∑ i, lam i • H i := haAgg_eq
  rw [← haAgg_lam] at hproj_eq hxbar_lt hmp h3pt hkkt
  refine ⟨full.1, full.2.1, full.2.2.1, full.2.2.2.1, full.2.2.2.2.1,
    ⟨lam, Λ, hΛ_pos, hlam_nn, hlam_sum, haAgg_lam, hcs, hkkt⟩,
    hproj_eq, hxbar_lt, hmp, h3pt, fun f hmin ↦ ?_⟩
  rw [haAgg_lam]
  exact isAffineMinorantOn_sum_smul Finset.univ (fun i _ ↦ hlam_nn i) hlam_sum (fun i _ ↦ hmin i)

/-- Squared descent-slowness of `slaterAggregate` at level `ℓ = f xbar - Δ` (`0 < Δ`):
equals `ENNReal.ofReal (‖xbar - xProj‖ ^ 2 / Δ ^ 2)` where
`xProj = Optimization.metricProj {x ∈ X | ∀ i, H i x ≤ f xbar - Δ} xbar`. -/
theorem descentSlowness_slaterAggregate_sq {X : Set E} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) {f : E → ℝ} {xbar : E} (hxbar : xbar ∈ X) {Δ : ℝ} (hΔ : 0 < Δ)
    {ι : Type*} [Fintype ι] (H : ι → (E →ᴬ[ℝ] ℝ)) (fallback : E →ᴬ[ℝ] ℝ)
    (hSlater : ∃ z ∈ X, ∀ i, H i z < f xbar - Δ) (hViol : ∃ i, f xbar - Δ < H i xbar) :
    let F : Set E := {x ∈ X | ∀ i, H i x ≤ f xbar - Δ}
    let xProj : E := Optimization.metricProj F xbar
    let aAgg : E →ᴬ[ℝ] ℝ := slaterAggregate X xbar (f xbar - Δ) H fallback
    descentSlowness X f aAgg xbar Δ ^ 2 = ENNReal.ofReal (‖xbar - xProj‖ ^ 2 / Δ ^ 2) := by
  intro F xProj aAgg
  have hspec := slaterAggregate_spec hX_closed hX_conv hxbar (f xbar - Δ) H fallback hSlater hViol
  have hxProj_mem : xProj ∈ {x ∈ X | aAgg x ≤ f xbar - Δ} :=
    ⟨hspec.2.2.2.1.1, hspec.2.2.2.2.2.2.1.le⟩
  rw [descentSlowness_sq_eq_ofReal_div hX_closed hX_conv ⟨xProj, hxProj_mem⟩ hΔ,
    ← hspec.2.2.2.2.2.2.2.2.1]

end SlaterProjectionAggregation

/-! ### Canonical Benchmark Verification on Hilbert Quadratic Objectives -/

section Benchmark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- When `μStar / 4 ≤ μ`, `0 < μStar`, and `0 ≤ Δ`, `IsCertifiedGap X f μStar xbar μ Δ` implies
`f xbar - optVal X f ≤ 4 * μ * Δ / μStar`. -/
theorem IsCertifiedGap.gap_le_four_mul {X : Set E} {f : E → ℝ} {μStar : ℝ} {xbar : E} {μ Δ : ℝ}
    (hcert : IsCertifiedGap X f μStar xbar μ Δ) (hμStar : 0 < μStar) (hΔ : 0 ≤ Δ)
    (hμ_lb : μStar / 4 ≤ μ) : f xbar - optVal X f ≤ 4 * μ * Δ / μStar := by
  refine hcert.trans (max_le ?_ ?_)
  · rw [le_div_iff₀ hμStar]; nlinarith
  · rw [div_le_div_iff_of_pos_right hμStar]; nlinarith

/-- Non-vacuity benchmark on any nontrivial real inner product space `E`: for `μStar > 0`, the
quadratic objective `f x = (μStar / 2) * ‖x‖ ^ 2` with gradient `f' x = μStar • x` on `Set.univ`
has `optSet = {0}`, `optVal = 0`, satisfies `IsSubgradOracleOn` and `HasQuadraticGrowthOn` at every
center, and satisfies `muStar_le_twoPointMu0` with equality at `(0, x₀)` for any `x₀ ≠ 0`. -/
theorem quadratic_benchmark_nonvacuous [Nontrivial E] {μStar : ℝ} (hμ : 0 < μStar) :
    let f : E → ℝ := fun x ↦ (μStar / 2) * ‖x‖ ^ 2
    let f' : E → E := fun x ↦ μStar • x
    ∃ x₀ : E, x₀ ≠ 0 ∧
      optSet Set.univ f = {0} ∧ optVal Set.univ f = 0 ∧
      IsSubgradOracleOn Set.univ f f' ∧
      HasQuadraticGrowthOn Set.univ f (twoPointCenter f 0 x₀) μStar ∧
      twoPointMu0 f f' 0 x₀ = 4 * μStar := by
  intro f f'
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hopt : optSet Set.univ f = {0} := by
    ext x; simp only [mem_optSet_iff, mem_univ, true_and, mem_singleton_iff, f]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := h 0 trivial
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
      have hsq0 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
    · subst h; intro y _; simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  have hval : optVal Set.univ f = 0 := by
    have hmem : (0 : E) ∈ optSet Set.univ f := by rw [hopt]; rfl
    rw [optVal_eq_apply hmem]; simp [f]
  have horacle : IsSubgradOracleOn Set.univ f f' := by
    intro y _ x _; dsimp [f, f']
    have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    rw [real_inner_smul_left]
    have hcomm : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
    have hlin : ⟪y, x - y⟫_ℝ = ⟪y, x⟫_ℝ - ‖y‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith
  have hqg : ∀ c : E, HasQuadraticGrowthOn Set.univ f c μStar := fun _ ↦
    ⟨hμ, fun x _ ↦ by
      rw [hasPointwiseQG_iff, hopt, hval, Metric.infDist_singleton, dist_zero_right]
      dsimp [f]; linarith⟩
  have hfx₀_pos : 0 < f x₀ := mul_pos (half_pos hμ) (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
  have hmu0 : twoPointMu0 f f' 0 x₀ = 4 * μStar := by
    rw [twoPointMu0_def]
    have hf0 : f 0 = 0 := by simp [f]
    have hf'0 : ‖f' 0‖ ^ 2 = 0 := by simp [f']
    have hf'x₀ : ‖f' x₀‖ ^ 2 = μStar ^ 2 * ‖x₀‖ ^ 2 := by
      dsimp [f']; rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
    rw [hf0, hf'0, hf'x₀, max_eq_right (by positivity), zero_sub, abs_neg, abs_of_pos hfx₀_pos]
    dsimp [f]
    have hnx₀ : ‖x₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx₀)).ne'
    field_simp [hμ.ne', hnx₀]; ring
  exact ⟨x₀, hx₀, hopt, hval, horacle, hqg _, hmu0⟩

end Benchmark

end Papers.arxiv_2607_11878
