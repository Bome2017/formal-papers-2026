module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.LineSearch
public import Papers.arxiv_2607_10861.TrustRegionConvergence

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.TangentCone.LevelSet

/-!
# Polymorphic Curved Unit-Sphere Carrier for Witness Construction

Universe-polymorphic curved unit-sphere `EmbeddedHilbertSubmanifold` carrier, oblique tangent
projections, normalized radial retraction, affine hyperplane constraint, quadratic distance
objective, and uniform regularity/coercivity proofs in arbitrary real Hilbert spaces (without
compactness or finite-dimensionality), supporting `Papers/arxiv_2607_10861/Witnesses.lean`
for Song, Xue, Yuan, and Yue, *Optimization on Affine-Transversal Hilbert Submanifolds: Part I --
Theoretical Foundations* (`arXiv:2607.10861`, `Part_I_Final.tex`).

## Main declarations

- `Papers.arxiv_2607_10861.sphereSubmanifold`
- `Papers.arxiv_2607_10861.sphereSubmanifold_carrier`
- `Papers.arxiv_2607_10861.sphereSubmanifold_tangentSpace`
- `Papers.arxiv_2607_10861.mem_sphereSubmanifold_tangentSpace_iff`
- `Papers.arxiv_2607_10861.sphereObliqueProj`
- `Papers.arxiv_2607_10861.sphereOrthoProj`
- `Papers.arxiv_2607_10861.isProjBoundedContinuous_sphereOblique`
- `Papers.arxiv_2607_10861.sphereRetract`
- `Papers.arxiv_2607_10861.isRetractionUniformlyBounded_sphereRetract`
- `Papers.arxiv_2607_10861.isRetractionSecondOrderBounded_sphereRetract`
- `Papers.arxiv_2607_10861.sphereHyperplaneConstraint`
- `Papers.arxiv_2607_10861.couplingOp_sphereOblique_eq_id`
- `Papers.arxiv_2607_10861.isUniformlyCoercive_sphereOblique`
- `Papers.arxiv_2607_10861.quadTargetObjective`
- `Papers.arxiv_2607_10861.quadTargetObjective_ambGrad`
- `Papers.arxiv_2607_10861.orthonormal_triple_witness`

## Source correspondence

- Unit-sphere realization of Sections 2, 3.1--3.3, 4, and 5.1--5.3 (`EmbeddedHilbertSubmanifold`,
  `SubmanifoldProjection`, `GlobalRetraction`, `AffineConstraint`, `CoerciveObjective`,
  `IsProjBoundedContinuous`, `IsRetractionUniformlyBounded`, `IsRetractionSecondOrderBounded`, and
  `IsUniformlyCoercive`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace ContDiff

section SphereSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma preimage_norm_sq_sub_one :
    (fun z : E ↦ ‖z‖ ^ 2 - 1) ⁻¹' {0} = Metric.sphere (0 : E) 1 := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero, Metric.mem_sphere,
    dist_zero_right]
  exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using h),
    fun h ↦ by rw [h, one_pow]⟩

omit [CompleteSpace E] in
private lemma range_two_nsmul_innerSL {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ((2 : ℕ) • innerSL ℝ x).range = ⊤ := by
  have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  rw [LinearMap.range_eq_top]
  intro r
  refine ⟨(r / 2) • x, ?_⟩
  change (2 : ℕ) • innerSL ℝ x ((r / 2) • x) = r
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hxnorm, one_pow,
    mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma closedComplemented_ker_two_nsmul_innerSL (x : E) :
    ((2 : ℕ) • innerSL ℝ x).ker.ClosedComplemented := by
  have : CompleteSpace (((2 : ℕ) • innerSL ℝ x).ker) :=
    ((2 : ℕ) • innerSL ℝ x).isClosed_ker.completeSpace_coe
  exact (((2 : ℕ) • innerSL ℝ x).ker).isTopCompl_orthogonal.closedComplemented

end SphereSetup

/-- The unit sphere `Metric.sphere (0 : E) 1` in any real Hilbert space `E`, realized as a `C^2`
embedded Hilbert submanifold via regular level-set slice charts for `z ↦ ‖z‖^2 - 1`. -/
noncomputable def sphereSubmanifold (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : EmbeddedHilbertSubmanifold E where
  carrier := Metric.sphere (0 : E) 1
  exists_sliceChart x hx := by
    let f : E → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
    let f' : E →L[ℝ] ℝ := (2 : ℕ) • innerSL ℝ x
    have hf : HasStrictFDerivAt f f' x := (hasStrictFDerivAt_norm_sq x).sub_const 1
    have hC : ∀ z ∈ (Set.univ : Set E), ContDiffAt ℝ 2 f z := fun z _ ↦
      ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt
    obtain ⟨e, hxe, _, he, hes, hslice⟩ := hf.exists_isSliceChart_preimage_zero
      (n := (2 : ℕ∞ω)) (range_two_nsmul_innerSL hx)
      (closedComplemented_ker_two_nsmul_innerSL x) isOpen_univ (Set.mem_univ x) hC
    rw [preimage_norm_sq_sub_one] at hslice
    exact ⟨f'.ker, e, f'.isClosed_ker, hxe, he, hes, hslice⟩

section SphereTangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The underlying set of `sphereSubmanifold E` is `Metric.sphere (0 : E) 1`. -/
@[simp]
theorem sphereSubmanifold_carrier : (sphereSubmanifold E).carrier = Metric.sphere (0 : E) 1 := rfl

/-- At every point `x ∈ Metric.sphere (0 : E) 1`, the intrinsic tangent space of
`sphereSubmanifold E` equals `ker ⟪x, ·⟫_ℝ`. -/
theorem sphereSubmanifold_tangentSpace {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    (sphereSubmanifold E).tangentSpace x = LinearMap.ker (innerSL ℝ x : E →ₗ[ℝ] ℝ) := by
  let f : E → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  let f' : E →L[ℝ] ℝ := (2 : ℕ) • innerSL ℝ x
  have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hpre : f ⁻¹' {f x} = (sphereSubmanifold E).carrier := by
    have hfx : f x = 0 := by simp [f, hxnorm]
    rw [hfx, sphereSubmanifold_carrier]; exact preimage_norm_sq_sub_one
  have hf : HasStrictFDerivAt f f' x := (hasStrictFDerivAt_norm_sq x).sub_const 1
  have hspan := hf.span_tangentConeAt_preimage_singleton (range_two_nsmul_innerSL hx)
    (closedComplemented_ker_two_nsmul_innerSL x)
  rw [hpre, ← EmbeddedHilbertSubmanifold.tangentSpace_def] at hspan
  rw [hspan]; ext v; simp [f', LinearMap.mem_ker, two_smul]

/-- Membership characterization for `(sphereSubmanifold E).tangentSpace x` at unit vectors. -/
theorem mem_sphereSubmanifold_tangentSpace_iff {x v : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    v ∈ (sphereSubmanifold E).tangentSpace x ↔ ⟪x, v⟫_ℝ = 0 := by
  rw [sphereSubmanifold_tangentSpace hx, LinearMap.mem_ker]; rfl

end SphereTangent

/-- Oblique linear projection `u ↦ u - ⟪x, u⟫ x + ⟪x, u⟫ (w - ⟪x, w⟫ x)` onto the tangent space
of `sphereSubmanifold E` at `x`, parameterized by a tilt vector `w : E`. -/
noncomputable def sphereObliqueProj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (w : E) : SubmanifoldProjection (sphereSubmanifold E) where
  proj x := ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x +
    (innerSL ℝ x).smulRight (w - ⟪x, w⟫_ℝ • x)
  proj_mem x hx u := by
    have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hxnorm, one_pow]
    rw [mem_sphereSubmanifold_tangentSpace_iff hx]
    simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_right, inner_sub_right, inner_smul_right, hxx, mul_one]
    ring
  proj_id x hx v hv := by rw [mem_sphereSubmanifold_tangentSpace_iff hx] at hv; simp [hv]

/-- The orthogonal tangent projection on `sphereSubmanifold E`, obtained at `w = 0`. -/
noncomputable def sphereOrthoProj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : SubmanifoldProjection (sphereSubmanifold E) := sphereObliqueProj E 0

section PolymorphicSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Evaluation formula for `sphereObliqueProj`. -/
@[simp]
theorem sphereObliqueProj_apply (w x u : E) :
    (sphereObliqueProj E w).proj x u = u - ⟪x, u⟫_ℝ • x + ⟪x, u⟫_ℝ • (w - ⟪x, w⟫_ℝ • x) := rfl

/-- Evaluation formula for `sphereOrthoProj`. -/
@[simp]
theorem sphereOrthoProj_apply (x u : E) : (sphereOrthoProj E).proj x u = u - ⟪x, u⟫_ℝ • x := by
  simp [sphereOrthoProj]

/-- `sphereObliqueProj E w` satisfies Assumption 5.2 (`IsProjBoundedContinuous`) for every tilt
vector `w : E`. -/
theorem isProjBoundedContinuous_sphereOblique (w : E) :
    IsProjBoundedContinuous (sphereObliqueProj E w) := by
  rw [isProjBoundedContinuous_def]
  refine ⟨fun S hSM _ ↦ ?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨2 + 2 * ‖w‖, ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    have hxnorm : ‖x‖ = 1 := by
      simpa [sphereSubmanifold_carrier, Metric.mem_sphere, dist_zero_right] using hSM hxS
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [sphereObliqueProj_apply]
    have hxu : |⟪x, u⟫_ℝ| ≤ ‖u‖ := by simpa [hxnorm] using abs_real_inner_le_norm x u
    have hxw : |⟪x, w⟫_ℝ| ≤ ‖w‖ := by simpa [hxnorm] using abs_real_inner_le_norm x w
    have h1 : ‖⟪x, u⟫_ℝ • x‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, hxnorm, mul_one]; exact hxu
    have h2 : ‖w - ⟪x, w⟫_ℝ • x‖ ≤ 2 * ‖w‖ :=
      (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hxnorm, mul_one]; linarith)
    have h3 : ‖⟪x, u⟫_ℝ • (w - ⟪x, w⟫_ℝ • x)‖ ≤ 2 * ‖w‖ * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm (2 * ‖w‖)]
      exact mul_le_mul hxu h2 (norm_nonneg _) (norm_nonneg _)
    linarith [norm_add_le (u - ⟪x, u⟫_ℝ • x) (⟪x, u⟫_ℝ • (w - ⟪x, w⟫_ℝ • x)),
      norm_sub_le u (⟪x, u⟫_ℝ • x),
      show ‖u‖ + ‖u‖ + 2 * ‖w‖ * ‖u‖ = (2 + 2 * ‖w‖) * ‖u‖ by ring]
  · refine Continuous.continuousOn ?_
    have hsmul : Continuous (fun x : E ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ x)) :=
      (ContinuousLinearMap.smulRightL ℝ E E).continuous.comp (ContinuousLinearMap.continuous _)
    have hw : Continuous (fun x : E ↦ w - ⟪x, w⟫_ℝ • x) :=
      continuous_const.sub ((continuous_id.inner continuous_const).smul continuous_id)
    exact (continuous_const.sub (hsmul.clm_apply continuous_id)).add (hsmul.clm_apply hw)

private noncomputable def invSqrtNormSq (z : E) : ℝ :=
  (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma invSqrtNormSq_pos (z : E) : 0 < invSqrtNormSq z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma invSqrtNormSq_le_one (z : E) : invSqrtNormSq z ≤ 1 :=
  (inv_le_one_iff₀).mpr (Or.inr (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖z‖])))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_mul_invSqrtNormSq_le_one (z : E) : ‖z‖ * invSqrtNormSq z ≤ 1 := by
  rw [invSqrtNormSq, mul_inv_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖z‖])

omit [CompleteSpace E] in
private lemma contDiff_invSqrtNormSq : ContDiff ℝ 2 (invSqrtNormSq (E := E)) :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun z ↦ by positivity)).inv
    fun z ↦ Real.sqrt_ne_zero'.mpr (by positivity)

omit [CompleteSpace E] in
private noncomputable def innerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

omit [CompleteSpace E] in
private lemma innerCLM_apply_apply (u v : E) : (innerCLM : E →L[ℝ] E →L[ℝ] ℝ) u v = ⟪u, v⟫_ℝ :=
  rfl

omit [CompleteSpace E] in
private lemma hasFDerivAt_invSqrtNormSq (z : E) :
    HasFDerivAt (invSqrtNormSq (E := E)) (-(invSqrtNormSq z ^ 3) • innerSL ℝ z) z := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + ‖z‖ ^ 2))) (1 + ‖z‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hinv := hsqrt.fun_inv (Real.sqrt_ne_zero'.mpr hpos)
  have hsq : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  change HasFDerivAt ((fun r : ℝ ↦ (Real.sqrt r)⁻¹) ∘ fun y : E ↦ 1 + ‖y‖ ^ 2)
    (-(invSqrtNormSq z ^ 3) • innerSL ℝ z) z
  convert hinv.comp_hasFDerivAt z hsq using 1
  ext v
  change -(invSqrtNormSq z ^ 3) * ⟪z, v⟫_ℝ =
    (-(1 / (2 * Real.sqrt (1 + ‖z‖ ^ 2))) / Real.sqrt (1 + ‖z‖ ^ 2) ^ 2) *
      ((2 : ℕ) • ⟪z, v⟫_ℝ)
  rw [nsmul_eq_mul, Nat.cast_ofNat, invSqrtNormSq]
  have hs : Real.sqrt (1 + ‖z‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp

omit [CompleteSpace E] in
private lemma fderiv_invSqrtNormSq (z : E) :
    fderiv ℝ (invSqrtNormSq (E := E)) z = -(invSqrtNormSq z ^ 3) • innerSL ℝ z :=
  (hasFDerivAt_invSqrtNormSq z).fderiv

omit [CompleteSpace E] in
private lemma hasFDerivAt_fderiv_invSqrtNormSq (z : E) :
    HasFDerivAt (fderiv ℝ (invSqrtNormSq (E := E)))
      (-(invSqrtNormSq z ^ 3) • (innerCLM : E →L[ℝ] E →L[ℝ] ℝ) +
        ((3 * invSqrtNormSq z ^ 5) • innerSL ℝ z).smulRight (innerSL ℝ z)) z := by
  have hfn : fderiv ℝ (invSqrtNormSq (E := E)) =
      (fun y : E ↦ -(invSqrtNormSq y ^ 3)) • (innerCLM : E → E →L[ℝ] ℝ) := by
    ext y; rw [fderiv_invSqrtNormSq]; rfl
  rw [hfn]
  have hpow : HasFDerivAt (fun y : E ↦ -(invSqrtNormSq y ^ 3))
      ((3 * invSqrtNormSq z ^ 5) • innerSL ℝ z) z := by
    have hp : HasFDerivAt (fun y : E ↦ -(invSqrtNormSq y ^ 3))
        (-(↑3 * invSqrtNormSq z ^ (3 - 1)) • (-(invSqrtNormSq z ^ 3) • innerSL ℝ z)) z :=
      (hasDerivAt_pow 3 (invSqrtNormSq z)).neg.comp_hasFDerivAt z (hasFDerivAt_invSqrtNormSq z)
    convert hp using 1
    rw [smul_smul]; congr 1; norm_num; ring
  simpa [innerCLM] using hpow.smul (innerCLM : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt

omit [CompleteSpace E] in
private lemma norm_fderiv_invSqrtNormSq_le (z v : E) :
    ‖fderiv ℝ (invSqrtNormSq (E := E)) z v‖ ≤ ‖v‖ := by
  rw [fderiv_invSqrtNormSq]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, norm_neg, norm_mul, Real.norm_eq_abs,
    abs_pow, abs_of_pos (invSqrtNormSq_pos z)]
  have hφ : 0 ≤ invSqrtNormSq z := (invSqrtNormSq_pos z).le
  have h2 : invSqrtNormSq z ^ 2 ≤ 1 := by nlinarith [invSqrtNormSq_le_one z]
  calc invSqrtNormSq z ^ 3 * |⟪z, v⟫_ℝ|
    _ ≤ invSqrtNormSq z ^ 3 * (‖z‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (pow_nonneg hφ 3)
    _ = invSqrtNormSq z ^ 2 * (‖z‖ * invSqrtNormSq z) * ‖v‖ := by ring
    _ ≤ 1 * 1 * ‖v‖ := by gcongr; exact norm_mul_invSqrtNormSq_le_one z
    _ = ‖v‖ := by ring

omit [CompleteSpace E] in
private lemma norm_fderiv2_invSqrtNormSq_mul_le (z v₁ v₂ : E) :
    ‖fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂‖ ≤
      4 * invSqrtNormSq z ^ 3 * ‖v₁‖ * ‖v₂‖ := by
  rw [(hasFDerivAt_fderiv_invSqrtNormSq z).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply_apply,
    innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
  have hφ : 0 < invSqrtNormSq z := invSqrtNormSq_pos z
  have hzm : ‖z‖ * invSqrtNormSq z ≤ 1 := norm_mul_invSqrtNormSq_le_one z
  have h1 : |-(invSqrtNormSq z ^ 3) * ⟪v₁, v₂⟫_ℝ| ≤ invSqrtNormSq z ^ 3 * ‖v₁‖ * ‖v₂‖ := by
    rw [abs_mul, abs_neg, abs_of_pos (pow_pos hφ 3), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v₁ v₂) (pow_nonneg hφ.le 3)
  have h2 : |3 * invSqrtNormSq z ^ 5 * ⟪z, v₁⟫_ℝ * ⟪z, v₂⟫_ℝ| ≤
      3 * invSqrtNormSq z ^ 3 * ‖v₁‖ * ‖v₂‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
      abs_of_pos hφ]
    calc 3 * invSqrtNormSq z ^ 5 * |⟪z, v₁⟫_ℝ| * |⟪z, v₂⟫_ℝ|
      _ ≤ 3 * invSqrtNormSq z ^ 5 * (‖z‖ * ‖v₁‖) * (‖z‖ * ‖v₂‖) := by
          gcongr <;> exact abs_real_inner_le_norm z _
      _ = 3 * invSqrtNormSq z ^ 3 * (‖z‖ * invSqrtNormSq z) * (‖z‖ * invSqrtNormSq z) *
            ‖v₁‖ * ‖v₂‖ := by ring
      _ ≤ 3 * invSqrtNormSq z ^ 3 * 1 * 1 * ‖v₁‖ * ‖v₂‖ := by gcongr
      _ = 3 * invSqrtNormSq z ^ 3 * ‖v₁‖ * ‖v₂‖ := by ring
  linarith [abs_add_le (-(invSqrtNormSq z ^ 3) * ⟪v₁, v₂⟫_ℝ)
    (3 * invSqrtNormSq z ^ 5 * ⟪z, v₁⟫_ℝ * ⟪z, v₂⟫_ℝ)]

private noncomputable def unitBallRadial (z : E) : E :=
  invSqrtNormSq z • z

omit [CompleteSpace E] in
private lemma contDiff_unitBallRadial : ContDiff ℝ 2 (unitBallRadial (E := E)) :=
  contDiff_invSqrtNormSq.smul contDiff_id

omit [CompleteSpace E] in
private lemma hasFDerivAt_unitBallRadial (z : E) :
    HasFDerivAt (unitBallRadial (E := E))
      (invSqrtNormSq z • ContinuousLinearMap.id ℝ E +
        (fderiv ℝ (invSqrtNormSq (E := E)) z).smulRight z) z := by
  have h : unitBallRadial (E := E) = fun y ↦ invSqrtNormSq y • y := rfl
  rw [h]
  exact (contDiff_invSqrtNormSq.differentiable (by decide) z).hasFDerivAt.smul (hasFDerivAt_id z)

omit [CompleteSpace E] in
private lemma hasFDerivAt_fderiv_unitBallRadial (z : E) :
    ∃ D2ψ : E →L[ℝ] E →L[ℝ] E,
      HasFDerivAt (fderiv ℝ (unitBallRadial (E := E))) D2ψ z ∧
      ∀ v₁ v₂ : E, D2ψ v₁ v₂ =
        fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂ • z +
          fderiv ℝ (invSqrtNormSq (E := E)) z v₂ • v₁ +
          fderiv ℝ (invSqrtNormSq (E := E)) z v₁ • v₂ := by
  have hfn : fderiv ℝ (unitBallRadial (E := E)) = fun y : E ↦
      ContinuousLinearMap.smulRightL ℝ E E (fderiv ℝ (invSqrtNormSq (E := E)) y) y +
        invSqrtNormSq y • ContinuousLinearMap.id ℝ E := by
    ext y v
    rw [(hasFDerivAt_unitBallRadial y).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRightL_apply_apply]
    abel
  have hc := (ContinuousLinearMap.smulRightL ℝ E E).hasFDerivAt.comp z
    (hasFDerivAt_fderiv_invSqrtNormSq z)
  rw [← (hasFDerivAt_fderiv_invSqrtNormSq z).fderiv] at hc
  have h1 := hc.clm_apply (hasFDerivAt_id z)
  have h2 : HasFDerivAt (fun y : E ↦ invSqrtNormSq y • ContinuousLinearMap.id ℝ E)
      ((fderiv ℝ (invSqrtNormSq (E := E)) z).smulRight (ContinuousLinearMap.id ℝ E)) z := by
    simpa only [fderiv_invSqrtNormSq] using
      (hasFDerivAt_invSqrtNormSq z).smul_const (ContinuousLinearMap.id ℝ E)
  let D2ψ : E →L[ℝ] E →L[ℝ] E :=
    ((ContinuousLinearMap.smulRightL ℝ E E (fderiv ℝ (invSqrtNormSq (E := E)) z)).comp
        (ContinuousLinearMap.id ℝ E) +
      ((ContinuousLinearMap.smulRightL ℝ E E).comp
        (fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z)).flip z) +
    (fderiv ℝ (invSqrtNormSq (E := E)) z).smulRight (ContinuousLinearMap.id ℝ E)
  refine ⟨D2ψ, ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [hfn]; exact h1.add h2
  · simp only [D2ψ, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    abel

omit [CompleteSpace E] in
private lemma norm_fderiv_unitBallRadial_le (z v : E) :
    ‖fderiv ℝ (unitBallRadial (E := E)) z v‖ ≤ 2 * ‖v‖ := by
  rw [(hasFDerivAt_unitBallRadial z).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  have h1 : ‖fderiv ℝ (invSqrtNormSq (E := E)) z v • z‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, fderiv_invSqrtNormSq]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_pow, abs_of_pos (invSqrtNormSq_pos z)]
    have hφ : 0 < invSqrtNormSq z := invSqrtNormSq_pos z
    have hzm : ‖z‖ * invSqrtNormSq z ≤ 1 := norm_mul_invSqrtNormSq_le_one z
    have hφ1 : invSqrtNormSq z ≤ 1 := invSqrtNormSq_le_one z
    calc invSqrtNormSq z ^ 3 * |⟪z, v⟫_ℝ| * ‖z‖
      _ ≤ invSqrtNormSq z ^ 3 * (‖z‖ * ‖v‖) * ‖z‖ := by gcongr; exact abs_real_inner_le_norm z v
      _ = invSqrtNormSq z * (‖z‖ * invSqrtNormSq z) * (‖z‖ * invSqrtNormSq z) * ‖v‖ := by ring
      _ ≤ 1 * 1 * 1 * ‖v‖ := by gcongr
      _ = ‖v‖ := by ring
  have h2 : ‖invSqrtNormSq z • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (invSqrtNormSq_pos z)]
    exact mul_le_of_le_one_left (norm_nonneg v) (invSqrtNormSq_le_one z)
  linarith [norm_add_le (invSqrtNormSq z • v) (fderiv ℝ (invSqrtNormSq (E := E)) z v • z)]

omit [CompleteSpace E] in
private lemma norm_fderiv2_unitBallRadial_le (z v₁ v₂ : E) :
    ‖fderiv ℝ (fderiv ℝ (unitBallRadial (E := E))) z v₁ v₂‖ ≤ 6 * ‖v₁‖ * ‖v₂‖ := by
  obtain ⟨D2ψ, hD2ψ, heq⟩ := hasFDerivAt_fderiv_unitBallRadial (E := E) z
  rw [hD2ψ.fderiv, heq]
  have hφ : 0 < invSqrtNormSq z := invSqrtNormSq_pos z
  have hφ1 : invSqrtNormSq z ≤ 1 := invSqrtNormSq_le_one z
  have hzm : ‖z‖ * invSqrtNormSq z ≤ 1 := norm_mul_invSqrtNormSq_le_one z
  have h1 : ‖fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂ • z‖ ≤ 4 * ‖v₁‖ * ‖v₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂| * ‖z‖
      _ ≤ (4 * invSqrtNormSq z ^ 3 * ‖v₁‖ * ‖v₂‖) * ‖z‖ := by
          gcongr; exact norm_fderiv2_invSqrtNormSq_mul_le z v₁ v₂
      _ = 4 * invSqrtNormSq z ^ 2 * (‖z‖ * invSqrtNormSq z) * ‖v₁‖ * ‖v₂‖ := by ring
      _ ≤ 4 * 1 ^ 2 * 1 * ‖v₁‖ * ‖v₂‖ := by gcongr
      _ = 4 * ‖v₁‖ * ‖v₂‖ := by ring
  have h2 : ‖fderiv ℝ (invSqrtNormSq (E := E)) z v₂ • v₁‖ ≤ ‖v₁‖ * ‖v₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_invSqrtNormSq_le z v₂) (norm_nonneg v₁)
  have h3 : ‖fderiv ℝ (invSqrtNormSq (E := E)) z v₁ • v₂‖ ≤ ‖v₁‖ * ‖v₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_fderiv_invSqrtNormSq_le z v₁) (norm_nonneg v₂)
  linarith [norm_add_le
    (fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂ • z +
      fderiv ℝ (invSqrtNormSq (E := E)) z v₂ • v₁)
    (fderiv ℝ (invSqrtNormSq (E := E)) z v₁ • v₂),
    norm_add_le (fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂ • z)
      (fderiv ℝ (invSqrtNormSq (E := E)) z v₂ • v₁)]

private noncomputable def sphereBaseMap (x z : E) : E :=
  invSqrtNormSq z • x + unitBallRadial z

omit [CompleteSpace E] in
private lemma contDiff_sphereBaseMap (x : E) : ContDiff ℝ 2 (sphereBaseMap x) :=
  (contDiff_invSqrtNormSq.smul contDiff_const).add contDiff_unitBallRadial

omit [CompleteSpace E] in
private lemma hasFDerivAt_sphereBaseMap (x z : E) :
    HasFDerivAt (sphereBaseMap x)
      ((fderiv ℝ (invSqrtNormSq (E := E)) z).smulRight x +
        fderiv ℝ (unitBallRadial (E := E)) z) z :=
  ((hasFDerivAt_invSqrtNormSq z).smul_const x).congr_fderiv (by rw [fderiv_invSqrtNormSq]) |>.add
    (contDiff_unitBallRadial.differentiable (by decide) z).hasFDerivAt

omit [CompleteSpace E] in
private lemma hasFDerivAt_fderiv_sphereBaseMap (x z : E) :
    ∃ D2F : E →L[ℝ] E →L[ℝ] E,
      HasFDerivAt (fderiv ℝ (sphereBaseMap x)) D2F z ∧
      ∀ v₁ v₂ : E, D2F v₁ v₂ =
        fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z v₁ v₂ • x +
          fderiv ℝ (fderiv ℝ (unitBallRadial (E := E))) z v₁ v₂ := by
  have hfn : fderiv ℝ (sphereBaseMap x) = fun y : E ↦
      (fderiv ℝ (invSqrtNormSq (E := E)) y).smulRight x +
        fderiv ℝ (unitBallRadial (E := E)) y := by
    ext y v; rw [(hasFDerivAt_sphereBaseMap x y).fderiv]
  obtain ⟨D2ψ, hD2ψ, hD2ψ_eq⟩ := hasFDerivAt_fderiv_unitBallRadial (E := E) z
  have h1 := (((ContinuousLinearMap.smulRightL ℝ E E).flip x).hasFDerivAt).comp z
    (hasFDerivAt_fderiv_invSqrtNormSq z)
  rw [← (hasFDerivAt_fderiv_invSqrtNormSq z).fderiv] at h1
  let D2F : E →L[ℝ] E →L[ℝ] E :=
    ((ContinuousLinearMap.smulRightL ℝ E E).flip x).comp
      (fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) z) + D2ψ
  refine ⟨D2F, ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [hfn]; exact h1.add hD2ψ
  · simp [D2F, hD2ψ.fderiv, hD2ψ_eq v₁ v₂]

/-- Normalized radial retraction onto `sphereSubmanifold E` induced by any submanifold projection
`P`: `R_x(u) = (1 + ‖P_x u‖^2)^{-1/2} (x + P_x u)`. -/
noncomputable def sphereRetract (P : SubmanifoldProjection (sphereSubmanifold E)) :
    GlobalRetraction (sphereSubmanifold E) where
  retract x u := (Real.sqrt (1 + ‖P.proj x u‖ ^ 2))⁻¹ • (x + P.proj x u)
  contDiff x _ := by
    have hfun : (fun u : E ↦ (Real.sqrt (1 + ‖P.proj x u‖ ^ 2))⁻¹ • (x + P.proj x u)) =
        fun u ↦ sphereBaseMap x (P.proj x u) := by
      ext u; simp [sphereBaseMap, unitBallRadial, invSqrtNormSq, smul_add]
    rw [hfun]
    exact (contDiff_sphereBaseMap x).comp (P.proj x).contDiff
  retract_zero x _ := by simp
  fderiv_retract_zero x hx v hv := by
    have hfun : (fun u : E ↦ (Real.sqrt (1 + ‖P.proj x u‖ ^ 2))⁻¹ • (x + P.proj x u)) =
        fun u ↦ sphereBaseMap x (P.proj x u) := by
      ext u; simp [sphereBaseMap, unitBallRadial, invSqrtNormSq, smul_add]
    rw [hfun]
    have hc : HasFDerivAt (fun u ↦ sphereBaseMap x (P.proj x u))
        (((fderiv ℝ (invSqrtNormSq (E := E)) (P.proj x 0)).smulRight x +
          fderiv ℝ (unitBallRadial (E := E)) (P.proj x 0)).comp (P.proj x)) 0 :=
      (hasFDerivAt_sphereBaseMap x (P.proj x 0)).comp 0 (P.proj x).hasFDerivAt
    rw [hc.fderiv]
    simp only [map_zero, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [(hasFDerivAt_unitBallRadial (E := E) 0).fderiv, fderiv_invSqrtNormSq]
    simp only [smul_apply, innerSL_apply_apply, inner_zero_left, smul_eq_mul, mul_zero,
      zero_smul, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      invSqrtNormSq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, inv_one, one_smul, zero_add]
    exact P.proj_id x hx v hv
  retract_mem x hx v _ := by
    have hxnorm : ‖x‖ = 1 := by
      simpa [sphereSubmanifold_carrier, Metric.mem_sphere, dist_zero_right] using hx
    have hinner : ⟪x, P.proj x v⟫_ℝ = 0 :=
      (mem_sphereSubmanifold_tangentSpace_iff hx).mp (P.proj_mem x hx v)
    have hinner' : ⟪P.proj x v, x⟫_ℝ = 0 := by rw [real_inner_comm, hinner]
    have hnorm_sq : ‖x + P.proj x v‖ ^ 2 = 1 + ‖P.proj x v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, hinner,
        hinner', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hxnorm, one_pow]
      ring
    have hnorm : ‖x + P.proj x v‖ = Real.sqrt (1 + ‖P.proj x v‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    rw [sphereSubmanifold_carrier, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hnorm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

/-- Evaluation formula for `sphereRetract`. -/
@[simp]
theorem sphereRetract_apply (P : SubmanifoldProjection (sphereSubmanifold E)) (x u : E) :
    (sphereRetract P).retract x u =
      (Real.sqrt (1 + ‖P.proj x u‖ ^ 2))⁻¹ • (x + P.proj x u) :=
  rfl

private lemma sphereRetract_fderiv_eq
    (P : SubmanifoldProjection (sphereSubmanifold E)) (x u v : E) :
    fderiv ℝ ((sphereRetract P).retract x) u v =
      fderiv ℝ (invSqrtNormSq (E := E)) (P.proj x u) (P.proj x v) • x +
        fderiv ℝ (unitBallRadial (E := E)) (P.proj x u) (P.proj x v) := by
  have hfun : (sphereRetract P).retract x = fun y ↦ sphereBaseMap x (P.proj x y) := by
    ext y; simp [sphereRetract_apply, sphereBaseMap, unitBallRadial, invSqrtNormSq, smul_add]
  have hd : HasFDerivAt (fun y ↦ sphereBaseMap x (P.proj x y))
      (((fderiv ℝ (invSqrtNormSq (E := E)) (P.proj x u)).smulRight x +
        fderiv ℝ (unitBallRadial (E := E)) (P.proj x u)).comp (P.proj x)) u :=
    (hasFDerivAt_sphereBaseMap x (P.proj x u)).comp u (P.proj x).hasFDerivAt
  rw [hfun, hd.fderiv]; rfl

private lemma sphereRetract_fderiv2_eq (P : SubmanifoldProjection (sphereSubmanifold E))
    (x u v₁ v₂ : E) :
    fderiv ℝ (fderiv ℝ ((sphereRetract P).retract x)) u v₁ v₂ =
      fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) (P.proj x u) (P.proj x v₁) (P.proj x v₂) • x +
        fderiv ℝ (fderiv ℝ (unitBallRadial (E := E))) (P.proj x u) (P.proj x v₁) (P.proj x v₂) := by
  have hfun : fderiv ℝ ((sphereRetract P).retract x) = fun y ↦
      (ContinuousLinearMap.compL ℝ E E E).flip (P.proj x)
        (fderiv ℝ (sphereBaseMap x) (P.proj x y)) := by
    ext y v
    have hf : (sphereRetract P).retract x = fun w ↦ sphereBaseMap x (P.proj x w) := by
      ext w; simp [sphereRetract_apply, sphereBaseMap, unitBallRadial, invSqrtNormSq, smul_add]
    have hy : HasFDerivAt (fun w ↦ sphereBaseMap x (P.proj x w))
        ((fderiv ℝ (sphereBaseMap x) (P.proj x y)).comp (P.proj x)) y :=
      ((hasFDerivAt_sphereBaseMap x (P.proj x y)).congr_fderiv
        (hasFDerivAt_sphereBaseMap x (P.proj x y)).fderiv.symm).comp y (P.proj x).hasFDerivAt
    rw [hf, hy.fderiv]; rfl
  obtain ⟨D2F, hD2F, hD2F_eq⟩ := hasFDerivAt_fderiv_sphereBaseMap x (P.proj x u)
  have hcomp : HasFDerivAt
      (fun y ↦ (ContinuousLinearMap.compL ℝ E E E).flip (P.proj x)
        (fderiv ℝ (sphereBaseMap x) (P.proj x y)))
      (((ContinuousLinearMap.compL ℝ E E E).flip (P.proj x)).comp
        (D2F.comp (P.proj x))) u :=
    (((ContinuousLinearMap.compL ℝ E E E).flip (P.proj x)).hasFDerivAt).comp u
      (hD2F.comp u (P.proj x).hasFDerivAt)
  rw [hfun, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  exact hD2F_eq (P.proj x v₁) (P.proj x v₂)

/-- If `P` satisfies `IsProjBoundedContinuous P`, then `sphereRetract P` satisfies Assumption 5.3
(`IsRetractionUniformlyBounded`). -/
theorem isRetractionUniformlyBounded_sphereRetract {P : SubmanifoldProjection (sphereSubmanifold E)}
    (hP : IsProjBoundedContinuous P) :
    IsRetractionUniformlyBounded (sphereRetract P) := by
  rw [isRetractionUniformlyBounded_iff]
  intro S hSM hSb
  obtain ⟨K_P, hKP, hPx⟩ := hP.exists_opNorm_le hSM hSb
  refine ⟨1, zero_lt_one, 3 * K_P, by positivity, 10 * K_P ^ 2, by positivity,
    fun x hx u _ _ ↦ ?_⟩
  have hxnorm : ‖x‖ = 1 := by
    simpa [sphereSubmanifold_carrier, Metric.mem_sphere, dist_zero_right] using hSM hx
  have hPv : ∀ v : E, ‖P.proj x v‖ ≤ K_P * ‖v‖ := fun v ↦
    ((P.proj x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hPx x hx) (norm_nonneg v))
  refine ⟨fun v _ ↦ ?_, fun v₁ _ v₂ _ ↦ ?_⟩
  · rw [sphereRetract_fderiv_eq]
    have h1 : ‖fderiv ℝ (invSqrtNormSq (E := E)) (P.proj x u) (P.proj x v) • x‖ ≤
        ‖P.proj x v‖ := by
      rw [norm_smul, Real.norm_eq_abs, hxnorm, mul_one]; exact norm_fderiv_invSqrtNormSq_le _ _
    linarith [norm_add_le (fderiv ℝ (invSqrtNormSq (E := E)) (P.proj x u) (P.proj x v) • x)
      (fderiv ℝ (unitBallRadial (E := E)) (P.proj x u) (P.proj x v)),
      hPv v, norm_fderiv_unitBallRadial_le (P.proj x u) (P.proj x v)]
  · have hφ1 : invSqrtNormSq (P.proj x u) ^ 3 ≤ 1 := by
      have hp := invSqrtNormSq_pos (P.proj x u); have hl := invSqrtNormSq_le_one (P.proj x u)
      nlinarith [sq_nonneg (invSqrtNormSq (P.proj x u))]
    have h1 : ‖fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) (P.proj x u) (P.proj x v₁)
        (P.proj x v₂) • x‖ ≤ 4 * ‖P.proj x v₁‖ * ‖P.proj x v₂‖ := by
      rw [norm_smul, hxnorm, mul_one]
      have hb := norm_fderiv2_invSqrtNormSq_mul_le (P.proj x u) (P.proj x v₁) (P.proj x v₂)
      exact hb.trans (by
        nlinarith [mul_nonneg (norm_nonneg (P.proj x v₁)) (norm_nonneg (P.proj x v₂))])
    have h2 := norm_fderiv2_unitBallRadial_le (P.proj x u) (P.proj x v₁) (P.proj x v₂)
    have hmul : 10 * ‖P.proj x v₁‖ * ‖P.proj x v₂‖ ≤ 10 * (K_P * ‖v₁‖) * (K_P * ‖v₂‖) := by
      gcongr; · exact hPv v₁
      · exact hPv v₂
    rw [sphereRetract_fderiv2_eq]
    have htri := norm_add_le
      (fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) (P.proj x u) (P.proj x v₁) (P.proj x v₂) • x)
      (fderiv ℝ (fderiv ℝ (unitBallRadial (E := E))) (P.proj x u) (P.proj x v₁) (P.proj x v₂))
    linarith [show (10 : ℝ) * (K_P * ‖v₁‖) * (K_P * ‖v₂‖) = 10 * K_P ^ 2 * ‖v₁‖ * ‖v₂‖ by ring]

/-- If `P` satisfies `IsProjBoundedContinuous P`, then `sphereRetract P` satisfies
`IsRetractionSecondOrderBounded`. -/
theorem isRetractionSecondOrderBounded_sphereRetract
    {P : SubmanifoldProjection (sphereSubmanifold E)} (hP : IsProjBoundedContinuous P) :
    IsRetractionSecondOrderBounded (sphereRetract P) := by
  rw [isRetractionSecondOrderBounded_def]
  intro S hSM hSb
  obtain ⟨σ, hσ, _, _, K₂, hK₂, hbd⟩ :=
    (isRetractionUniformlyBounded_iff (sphereRetract P)).mp
      (isRetractionUniformlyBounded_sphereRetract hP) S hSM hSb
  refine isBounded_iff_forall_norm_le.mpr ⟨K₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ((sphereRetract P).norm_tangentSecondOrderOp_le_iff (hSM hx) hK₂.le).mpr
    (hbd x hx 0 (Submodule.zero_mem _) (by simpa only [norm_zero] using hσ.le)).2

/-- Homogeneous affine hyperplane constraint `⟪a, x⟫_ℝ = 0` for a unit normal vector `a : E`. -/
noncomputable def sphereHyperplaneConstraint (a : E) (ha : ‖a‖ = 1) : AffineConstraint E ℝ where
  op := innerSL ℝ a
  rhs := 0
  surjective r := ⟨r • a, by
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
    ring⟩

/-- Operator of `sphereHyperplaneConstraint`. -/
@[simp]
theorem sphereHyperplaneConstraint_op (a : E) (ha : ‖a‖ = 1) :
    (sphereHyperplaneConstraint a ha).op = innerSL ℝ a := rfl

/-- Right-hand side of `sphereHyperplaneConstraint`. -/
@[simp]
theorem sphereHyperplaneConstraint_rhs (a : E) (ha : ‖a‖ = 1) :
    (sphereHyperplaneConstraint a ha).rhs = 0 := rfl

/-- Adjoint of `sphereHyperplaneConstraint a ha` maps `δ : ℝ` to `δ • a`. -/
theorem sphereHyperplaneConstraint_adjoint (a : E) (ha : ‖a‖ = 1) (δ : ℝ) :
    (sphereHyperplaneConstraint a ha).op.adjoint δ = δ • a := by
  rw [sphereHyperplaneConstraint_op, ContinuousLinearMap.adjoint_innerSL_apply]; rfl

/-- Along `feasibleSet (sphereSubmanifold E) (sphereHyperplaneConstraint a ha)`, when `⟪a, w⟫ = 0`,
the coupling operator `L_x` equals the identity `ℝ →L[ℝ] ℝ`. -/
theorem couplingOp_sphereOblique_eq_id (w a : E) (ha : ‖a‖ = 1) (haw : ⟪a, w⟫_ℝ = 0) {x : E}
    (hx : x ∈ feasibleSet (sphereSubmanifold E) (sphereHyperplaneConstraint a ha)) :
    couplingOp (sphereObliqueProj E w) (sphereHyperplaneConstraint a ha) x =
      ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  have hxa : ⟪x, a⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simpa using (mem_feasibleSet_iff.mp hx).2
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  rw [couplingOp_apply, sphereHyperplaneConstraint_adjoint, sphereHyperplaneConstraint_op,
    sphereObliqueProj_apply, innerSL_apply_apply]
  simp only [ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right, inner_smul_right,
    hxa, haa, haw]
  ring

/-- Whenever `‖a‖ = 1` and `⟪a, w⟫_ℝ = 0`, `sphereObliqueProj E w` and
`sphereHyperplaneConstraint a ha` satisfy Assumption 5.1 (`IsUniformlyCoercive`) with `C = 1`. -/
theorem isUniformlyCoercive_sphereOblique (w a : E) (ha : ‖a‖ = 1) (haw : ⟪a, w⟫_ℝ = 0) :
    IsUniformlyCoercive (sphereObliqueProj E w) (sphereHyperplaneConstraint a ha) := by
  rw [isUniformlyCoercive_def]
  intro S hSf _
  refine ⟨1, zero_lt_one, fun x hxS δ ↦ ?_⟩
  rw [couplingOp_sphereOblique_eq_id w a ha haw (hSf hxS), ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, one_mul]

private lemma hasGradientAt_quadTarget (y₀ x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - y₀‖ ^ 2) (x - y₀) x := by
  have h1 : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - y₀‖ ^ 2)
      ((1 / 2 : ℝ) • (((2 : ℕ) • innerSL ℝ (x - y₀)).comp (ContinuousLinearMap.id ℝ E))) x :=
    ((hasStrictFDerivAt_norm_sq (x - y₀)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y₀)).const_mul (1 / 2 : ℝ)
  have h2 : InnerProductSpace.toDual ℝ E (x - y₀) =
      (1 / 2 : ℝ) • (((2 : ℕ) • innerSL ℝ (x - y₀)).comp (ContinuousLinearMap.id ℝ E)) := by
    ext v
    change ⟪x - y₀, v⟫_ℝ = (1 / 2 : ℝ) * ((2 : ℕ) • ⟪x - y₀, v⟫_ℝ)
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  exact hasGradientAt_iff_hasFDerivAt.mpr (h2.symm ▸ h1)

omit [CompleteSpace E] in
private lemma contDiff_quadTarget (y₀ : E) :
    ContDiff ℝ 2 (fun x : E ↦ (1 / 2 : ℝ) * ‖x - y₀‖ ^ 2) :=
  ContDiff.const_smul (1 / 2 : ℝ)
    ((contDiff_norm_sq ℝ).comp (ContDiff.sub contDiff_id contDiff_const))

/-- Smooth coercive quadratic distance objective `x ↦ (1 / 2) * ‖x - y₀‖^2`. -/
noncomputable def quadTargetObjective (y₀ : E) : CoerciveObjective E where
  val x := (1 / 2 : ℝ) * ‖x - y₀‖ ^ 2
  contDiff := by exact contDiff_quadTarget y₀
  bddBelow := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  sublevel_bounded α := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖y₀‖ + Real.sqrt (2 * max α 0), fun x hx ↦ ?_⟩
    have hsq : ‖x - y₀‖ ^ 2 ≤ 2 * max α 0 := by
      have hx' : (1 / 2 : ℝ) * ‖x - y₀‖ ^ 2 ≤ α := hx
      linarith [le_max_left α 0]
    have hdiff := Real.le_sqrt_of_sq_le hsq
    calc ‖x‖ = ‖(x - y₀) + y₀‖ := by simp
      _ ≤ ‖x - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ ‖y₀‖ + Real.sqrt (2 * max α 0) := by linarith
  grad_boundedOn S hSb := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hSb
    refine isBounded_iff_forall_norm_le.mpr ⟨r + ‖y₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [(hasGradientAt_quadTarget y₀ x).gradient]
    exact (norm_sub_le x y₀).trans (by linarith [hr x hx])
  hess_boundedOn S _ := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hgradfn : gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z - y₀‖ ^ 2) = fun z ↦ z - y₀ :=
      funext fun z ↦ (hasGradientAt_quadTarget y₀ z).gradient
    have hfd2 : HasFDerivAt (fun z ↦ z - y₀) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const y₀
    change ‖fderiv ℝ (gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z - y₀‖ ^ 2)) x‖ ≤ 1
    rw [hgradfn, hfd2.fderiv]; exact ContinuousLinearMap.norm_id_le

/-- Value formula for `quadTargetObjective`. -/
@[simp]
theorem quadTargetObjective_val (y₀ x : E) :
    (quadTargetObjective y₀).val x = (1 / 2 : ℝ) * ‖x - y₀‖ ^ 2 :=
  rfl

/-- Ambient gradient of `quadTargetObjective y₀` at `x` is `x - y₀`. -/
@[simp]
theorem quadTargetObjective_ambGrad (y₀ x : E) :
    (quadTargetObjective y₀).ambGrad x = x - y₀ := by
  rw [CoerciveObjective.ambGrad_def]
  exact (hasGradientAt_quadTarget y₀ x).gradient

/-- Given an orthonormal triple `(e₀, e₁, e₂)`, constructs the core witness properties:
feasibility of `e₁`, tangent membership of `e₂`, non-self-adjointness of both `P_{e₁}` and
`P_{e₁}^B`, non-stationarity of `grad J^B(e₁)`, and second-order curvature
`ℓ_{e₁}(e₂, e₂) = -e₁`. -/
theorem orthonormal_triple_witness (e₀ e₁ e₂ : E) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0) (h02 : ⟪e₀, e₂⟫_ℝ = 0) (h12 : ⟪e₁, e₂⟫_ℝ = 0) :
    let M := sphereSubmanifold E
    let P := sphereObliqueProj E e₂
    let B := sphereHyperplaneConstraint e₀ he₀
    let J := quadTargetObjective (e₁ + e₂)
    e₁ ∈ feasibleSet M B ∧ e₂ ∈ feasibleTangent M B e₁ ∧ ¬ IsSelfAdjoint (P.proj e₁) ∧
    ¬ IsSelfAdjoint (feasibleProj P B e₁) ∧ riemannianGrad J M B e₁ ≠ 0 ∧
    (sphereRetract P).tangentSecondOrderOp e₁ e₂ e₂ = -e₁ := by
  intro M P B J
  have he₁M : e₁ ∈ M.carrier := by simp [M, he₁]
  have he₁F : e₁ ∈ feasibleSet M B := ⟨he₁M, by simp [B, h01]⟩
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he₂T : e₂ ∈ feasibleTangent M B e₁ := by
    rw [mem_feasibleTangent_iff, mem_sphereSubmanifold_tangentSpace_iff he₁M]
    exact ⟨h12, by simp [B, h02]⟩
  have hPe₁ : P.proj e₁ e₁ = e₂ := by simp [P, he₁, h12]
  have hPe₂ : P.proj e₁ e₂ = e₂ := by simp [P, h12]
  have hnot_P : ¬ IsSelfAdjoint (P.proj e₁) := fun hSA ↦ by
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA) e₁ e₂
    change ⟪P.proj e₁ e₁, e₂⟫_ℝ = ⟪e₁, P.proj e₁ e₂⟫_ℝ at hsym
    rw [hPe₁, hPe₂, h22, h12] at hsym; norm_num at hsym
  have hPBe₁ : feasibleProj P B e₁ e₁ = e₂ := by
    rw [feasibleProj_apply, hPe₁]; simp [B, h02]
  have hPBe₂ : feasibleProj P B e₁ e₂ = e₂ := feasibleProj_id P B he₁M he₂T
  have hnot_PB : ¬ IsSelfAdjoint (feasibleProj P B e₁) := fun hSA ↦ by
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA) e₁ e₂
    change ⟪feasibleProj P B e₁ e₁, e₂⟫_ℝ = ⟪e₁, feasibleProj P B e₁ e₂⟫_ℝ at hsym
    rw [hPBe₁, hPBe₂, h22, h12] at hsym; norm_num at hsym
  have hgrad_ne : riemannianGrad J M B e₁ ≠ 0 := fun h0 ↦ by
    have hinner : ⟪riemannianGrad J M B e₁, e₂⟫_ℝ = -1 := by
      rw [inner_riemannianGrad_eq he₂T, ← J.ambGrad_def, quadTargetObjective_ambGrad]
      rw [show e₁ - (e₁ + e₂) = -e₂ by abel, inner_neg_left, h22]
    rw [h0, inner_zero_left] at hinner; norm_num at hinner
  have hsec : (sphereRetract P).tangentSecondOrderOp e₁ e₂ e₂ = -e₁ := by
    have he₂M : e₂ ∈ M.tangentSpace e₁ := feasibleTangent_le_tangentSpace M B e₁ he₂T
    rw [(sphereRetract P).tangentSecondOrderOp_eq_secondOrderForm he₂M he₂M,
      GlobalRetraction.secondOrderForm_def, sphereRetract_fderiv2_eq]
    simp only [map_zero, hPe₂]
    have h0 : invSqrtNormSq (0 : E) = 1 := by simp [invSqrtNormSq]
    have hf0 : fderiv ℝ (invSqrtNormSq (E := E)) 0 = 0 := by
      rw [fderiv_invSqrtNormSq]; ext v; simp
    have hf20 : fderiv ℝ (fderiv ℝ (invSqrtNormSq (E := E))) 0 e₂ e₂ = -1 := by
      rw [(hasFDerivAt_fderiv_invSqrtNormSq (0 : E)).fderiv]
      simp [h0, innerCLM_apply_apply, he₂]
    obtain ⟨D2ψ, hD2ψ, hD2ψ_eq⟩ := hasFDerivAt_fderiv_unitBallRadial (E := E) 0
    rw [hD2ψ.fderiv, hD2ψ_eq, hf0, hf20]; simp
  exact ⟨he₁F, he₂T, hnot_P, hnot_PB, hgrad_ne, hsec⟩

end PolymorphicSphere

end Papers.arxiv_2607_10861
