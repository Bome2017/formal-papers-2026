module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Papers.arxiv_2610_34820.HermitianManifoldChern
public import TauCeti.Geometry.Lie.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Left-Invariant Hermitian Structures and Lie-Algebraic Chern Curvature Bridge

Bridges left-invariant smooth Hermitian structures `(J, g)` on a finite-dimensional smooth real
Lie group `G` (`GroupLieAlgebra I G`) to the intrinsic manifold Chern connection, Chern curvature
tensor, and Chern holomorphic sectional curvature of `HermitianManifoldChern.lean`.

## Main declarations

- `Papers.arxiv_2610_34820.lieComplexEnd`, `lieMetric`: the induced endomorphism `J_1` and
  symmetric bilinear form `g_1` on `GroupLieAlgebra I G`.
- `Papers.arxiv_2610_34820.isLocalRiemannianIsometry_mul_left`, `isPseudoholomorphic_mul_left`:
  left translations as holomorphic local Riemannian isometries of `(G, J, g)`.
- `Papers.arxiv_2610_34820.isHermitianLieAlgebra_of_leftInvariant`: left-invariant Hermitian
  structures induce an `IsHermitianLieAlgebra` on `GroupLieAlgebra I G`.
- `Papers.arxiv_2610_34820.manifoldChernConnection_mulInvariantVectorField`,
  `curvatureTensor_one_eq_lieChernCurvature`, `curvatureTensor_eq_zero_iff_leftInvariant`,
  `hasConstManifoldChernHSC_iff_leftInvariant`, `hasConstantManifoldChernHSC_iff_leftInvariant`:
  exact identification of the manifold and Lie-algebraic Chern connections, curvature tensors,
  and constant Chern holomorphic sectional curvature.

## Source correspondence

- Section 1 (`arXiv:2610.34820`): left-invariant Hermitian metrics on Lie groups `G` and their
  reduction to Hermitian Lie algebras `(𝔤, J, g)`.
-/

public section

open Bundle FiberBundle VectorField CovariantDerivative TauCeti
open scoped Manifold RealInnerProductSpace TensorProduct ContDiff

namespace Papers.arxiv_2610_34820

section LeftInvariantBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The real-linear endomorphism `J₁ : End_ℝ(GroupLieAlgebra I G)` induced at the identity
`1 : G` by a smooth almost complex structure `J` on `G`. -/
@[expose] def lieComplexEnd (J : SmoothAlmostComplexStructure I G) :
    Module.End ℝ (GroupLieAlgebra I G) :=
  (J.toEndomorphism (1 : G)).toLinearMap

omit [FiniteDimensional ℝ E] in
@[simp] theorem lieComplexEnd_apply (J : SmoothAlmostComplexStructure I G)
    (v : GroupLieAlgebra I G) :
    lieComplexEnd J v = J (1 : G) v := rfl

/-- The Riemannian inner product at `1 : G` viewed as a bilinear form on `GroupLieAlgebra I G`. -/
@[expose] noncomputable def lieMetric [RiemannianBundle (fun x : G ↦ TangentSpace I x)] :
    LinearMap.BilinForm ℝ (GroupLieAlgebra I G) :=
  (innerSL ℝ (E := TangentSpace I (1 : G))).toBilinForm

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
@[simp] theorem lieMetric_apply [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (u v : GroupLieAlgebra I G) :
    lieMetric (I := I) (G := G) u v = @inner ℝ (TangentSpace I (1 : G)) _ u v := rfl

omit [FiniteDimensional ℝ E] in
/-- Left translation `(a * ·)` is a local Riemannian isometry when the metric is left-invariant. -/
theorem isLocalRiemannianIsometry_mul_left [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (a : G) :
    IsLocalRiemannianIsometry I I (a * ·) where
  contMDiff := contMDiff_const.mul contMDiff_id
  isInvertible_mfderiv x := by
    refine ⟨{
      toFun := mfderiv I I (a * ·) x
      map_add' := (mfderiv I I (a * ·) x).map_add
      map_smul' := (mfderiv I I (a * ·) x).map_smul
      continuous_toFun := (mfderiv I I (a * ·) x).continuous
      invFun := mfderiv I I (a⁻¹ * ·) (a * x)
      continuous_invFun := (mfderiv I I (a⁻¹ * ·) (a * x)).continuous
      left_inv := fun v ↦ by
        have hcomp : (a⁻¹ * ·) ∘ (a * ·) = (id : G → G) := funext fun y ↦ by simp
        have hd : mfderiv I I ((a⁻¹ * ·) ∘ (a * ·)) x =
            ContinuousLinearMap.id ℝ (TangentSpace I x) := by
          rw [hcomp, id_eq, mfderiv_id]
        rw [mfderiv_comp x mdifferentiableAt_mul_left mdifferentiableAt_mul_left] at hd
        exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) hd
      right_inv := fun w ↦ by
        have hcomp : (a * ·) ∘ (a⁻¹ * ·) = (id : G → G) := funext fun y ↦ by simp
        have hd : mfderiv I I ((a * ·) ∘ (a⁻¹ * ·)) (a * x) =
            ContinuousLinearMap.id ℝ (TangentSpace I (a * x)) := by
          rw [hcomp, id_eq, mfderiv_id]
        rw [mfderiv_comp (a * x) mdifferentiableAt_mul_left mdifferentiableAt_mul_left,
          inv_mul_cancel_left a x] at hd
        exact congrArg
          (fun L : TangentSpace I (a * x) →L[ℝ] TangentSpace I (a * x) ↦ L w) hd },
      rfl⟩
  inner_mfderiv x v w := hgL a x v w

omit [FiniteDimensional ℝ E] in
/-- Left translation `(a * ·)` is pseudoholomorphic when `J` is left-invariant. -/
theorem isPseudoholomorphic_mul_left {J : SmoothAlmostComplexStructure I G}
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (a : G) :
    IsPseudoholomorphic J J (a * ·) :=
  isPseudoholomorphic_iff.mpr fun x ↦
    isPseudoholomorphicAt_iff_mfderiv.mpr ⟨mdifferentiableAt_mul_left, fun v ↦ hJL a x v⟩

omit [FiniteDimensional ℝ E] in
theorem J_mulInvariantVectorField {J : SmoothAlmostComplexStructure I G}
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (v : GroupLieAlgebra I G) (x : G) :
    J x (mulInvariantVectorField v x) = mulInvariantVectorField (lieComplexEnd J v) x := by
  have h1 : ∀ y : G, y = x * 1 →
      J y (mfderiv I I (x * ·) 1 v) = mfderiv I I (x * ·) 1 (J 1 v) := by
    rintro _ rfl; exact (hJL x 1 v).symm
  rw [GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply, lieComplexEnd_apply]
  exact h1 x (mul_one x).symm

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
theorem inner_mulInvariantVectorField_eq [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (u v : GroupLieAlgebra I G) (x : G) :
    ⟪mulInvariantVectorField u x, mulInvariantVectorField v x⟫ =
      @inner ℝ (TangentSpace I (1 : G)) _ u v := by
  have h1 : ∀ y : G, y = x * 1 →
      @inner ℝ (TangentSpace I y) _
        (mfderiv I I (x * ·) 1 u) (mfderiv I I (x * ·) 1 v) =
        @inner ℝ (TangentSpace I (1 : G)) _ u v := by
    rintro _ rfl; exact hgL x 1 u v
  rw [GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  exact h1 x (mul_one x).symm

theorem isComplexLieStructure_lieComplexEnd {J : SmoothAlmostComplexStructure I G}
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (GroupLieAlgebra I G))
      (lieComplexEnd J) := by
  have hsq : lieComplexEnd J ∘ₗ lieComplexEnd J = -LinearMap.id := by
    ext v; simp [J.apply_apply]
  refine ⟨hsq, LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  let U := mulInvariantVectorField u
  let V := mulInvariantVectorField v
  have hU : MDiffAt (T% U) (1 : G) := mdifferentiableAt_mulInvariantVectorField u
  have hV : MDiffAt (T% V) (1 : G) := mdifferentiableAt_mulInvariantVectorField v
  have hN1 := J.nijenhuis_apply hU hV
  rw [hN, Pi.zero_apply, zero_apply, zero_apply] at hN1
  have hJU : (fun x ↦ J x (U x)) = mulInvariantVectorField (lieComplexEnd J u) :=
    funext fun x ↦ J_mulInvariantVectorField hJL u x
  have hJV : (fun x ↦ J x (V x)) = mulInvariantVectorField (lieComplexEnd J v) :=
    funext fun x ↦ J_mulInvariantVectorField hJL v x
  change 0 = mlieBracket I (fun y ↦ J y (U y)) (fun y ↦ J y (V y)) 1 -
      mlieBracket I U V 1 - J 1 (mlieBracket I (fun y ↦ J y (U y)) V 1) -
      J 1 (mlieBracket I U (fun y ↦ J y (V y)) 1) at hN1
  rw [hJU, hJV] at hN1
  dsimp only [U, V] at hN1
  rw [← GroupLieAlgebra.bracket_def, ← GroupLieAlgebra.bracket_def,
    ← GroupLieAlgebra.bracket_def, ← GroupLieAlgebra.bracket_def] at hN1
  rw [LinearMap.nijenhuisTorsion_apply, LieAlgebra.lieBracket_apply,
    LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply]
  have hJJ : lieComplexEnd J (lieComplexEnd J ⁅u, v⁆) = -⁅u, v⁆ := by
    simp
  change ⁅lieComplexEnd J u, lieComplexEnd J v⁆ - lieComplexEnd J ⁅lieComplexEnd J u, v⁆ -
      lieComplexEnd J ⁅u, lieComplexEnd J v⁆ + lieComplexEnd J (lieComplexEnd J ⁅u, v⁆) = 0
  rw [hJJ]
  change 0 = ⁅lieComplexEnd J u, lieComplexEnd J v⁆ - ⁅u, v⁆ -
      lieComplexEnd J ⁅lieComplexEnd J u, v⁆ - lieComplexEnd J ⁅u, lieComplexEnd J v⁆ at hN1
  have hN2 : ⁅lieComplexEnd J u, lieComplexEnd J v⁆ -
      lieComplexEnd J ⁅lieComplexEnd J u, v⁆ -
      lieComplexEnd J ⁅u, lieComplexEnd J v⁆ + -⁅u, v⁆ =
      ⁅lieComplexEnd J u, lieComplexEnd J v⁆ - ⁅u, v⁆ -
        lieComplexEnd J ⁅lieComplexEnd J u, v⁆ -
        lieComplexEnd J ⁅u, lieComplexEnd J v⁆ := by abel
  rw [hN2, ← hN1]

/-- A left-invariant Hermitian structure `(J, g)` on `G` induces a Hermitian Lie algebra structure
`(lieComplexEnd J, lieMetric)` on `GroupLieAlgebra I G`. -/
theorem isHermitianLieAlgebra_of_leftInvariant
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) :
    IsHermitianLieAlgebra (lieComplexEnd J) (lieMetric (I := I) (G := G)) := by
  refine ⟨isComplexLieStructure_lieComplexEnd hJL hN, ⟨fun u v ↦ ?_⟩, fun u hu ↦ ?_, fun u v ↦ ?_⟩
  · rw [lieMetric_apply, lieMetric_apply]
    exact @real_inner_comm (TangentSpace I (1 : G)) _ _ v u
  · change 0 < lieMetric u u
    rw [lieMetric_apply]
    exact (@real_inner_self_pos (TangentSpace I (1 : G)) _ _ u).mpr hu
  · exact hJ.inner_apply 1 u v

theorem manifoldChernConnection_mulInvariantVectorField_one
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (u v : GroupLieAlgebra I G) :
    manifoldChernConnection J (mulInvariantVectorField v) 1 u =
      lieChernConnection (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  let U := mulInvariantVectorField u
  let JU := mulInvariantVectorField (lieComplexEnd J u)
  let V := mulInvariantVectorField v
  let W := mulInvariantVectorField w
  have hU : MDiffAt (T% U) (1 : G) := mdifferentiableAt_mulInvariantVectorField u
  have hJU : MDiffAt (T% JU) (1 : G) :=
    mdifferentiableAt_mulInvariantVectorField (lieComplexEnd J u)
  have hV : MDiffAt (T% V) (1 : G) := mdifferentiableAt_mulInvariantVectorField v
  have hW : MDiffAt (T% W) (1 : G) := mdifferentiableAt_mulInvariantVectorField w
  have hdiff := inner_manifoldChernConnection_sub_leviCivita J V 1 u w
  dsimp only [V] at hdiff
  rw [inner_sub_left, mulInvariantVectorField_one] at hdiff
  have hkoszul := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul (I := I)
    (M := G) (X := U) (Y := V) (Z := W) (x := 1) hU hV hW
  rw [TauCeti.Manifold.koszul_apply] at hkoszul
  dsimp only [U, V, W] at hkoszul
  rw [mulInvariantVectorField_one, mulInvariantVectorField_one,
    mulInvariantVectorField_one] at hkoszul
  have hc_UV : (fun y : G ↦ ⟪U y, V y⟫) =
      fun _ ↦ @inner ℝ (TangentSpace I (1 : G)) _ u v :=
    funext fun y ↦ inner_mulInvariantVectorField_eq hgL u v y
  have hc_VW : (fun y : G ↦ ⟪V y, W y⟫) =
      fun _ ↦ @inner ℝ (TangentSpace I (1 : G)) _ v w :=
    funext fun y ↦ inner_mulInvariantVectorField_eq hgL v w y
  have hc_WU : (fun y : G ↦ ⟪W y, U y⟫) =
      fun _ ↦ @inner ℝ (TangentSpace I (1 : G)) _ w u :=
    funext fun y ↦ inner_mulInvariantVectorField_eq hgL w u y
  rw [hc_UV, hc_VW, hc_WU, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply,
    add_zero, sub_zero, zero_add, ← GroupLieAlgebra.bracket_def, ← GroupLieAlgebra.bracket_def,
    ← GroupLieAlgebra.bracket_def] at hkoszul
  have hdω := TauCeti.SmoothForm.mextDeriv_apply_two
    (φ := J.fundamentalTwoForm) (U := JU) (V := V) (W := W) (x := 1) hJU hV hW
  have hωc : ∀ a b : GroupLieAlgebra I G,
      (fun y : G ↦ J.fundamentalTwoForm.1 y
        ![mulInvariantVectorField a y, mulInvariantVectorField b y]) =
      fun _ ↦ @inner ℝ (TangentSpace I (1 : G)) _ (J 1 a) b := fun a b ↦ funext fun y ↦ by
    rw [← SmoothBundleForm.eval₂_apply, hJ.fundamentalTwoForm_eval₂_eq,
      J_mulInvariantVectorField hJL, inner_mulInvariantVectorField_eq hgL]
    rfl
  rw [hωc, hωc, hωc, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply,
    sub_zero, zero_add, zero_sub, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, hJ.fundamentalTwoForm_eval₂_eq,
    hJ.fundamentalTwoForm_eval₂_eq, hJ.fundamentalTwoForm_eval₂_eq] at hdω
  dsimp only [JU, V, W] at hdω
  rw [mulInvariantVectorField_one, mulInvariantVectorField_one,
    mulInvariantVectorField_one, ← GroupLieAlgebra.bracket_def, ← GroupLieAlgebra.bracket_def,
    ← GroupLieAlgebra.bracket_def] at hdω
  have hω_vw : @inner ℝ (TangentSpace I (1 : G)) _
      (J.toEndomorphism 1 ⁅v, w⁆) (lieComplexEnd J u) =
      @inner ℝ (TangentSpace I (1 : G)) _ ⁅v, w⁆ u :=
    hJ.inner_apply 1 ⁅v, w⁆ u
  rw [hω_vw] at hdω
  have hlie := inner_lieChernConnection (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v w
  simp only [lieMetric_apply, inner_add_left, inner_add_right] at hlie
  dsimp only [lieComplexEnd] at hdω hlie
  simp only [ContinuousLinearMap.coe_coe] at hdω hlie
  rw [@real_inner_comm (TangentSpace I (1 : G)) _ _ ⁅u, w⁆ v,
    @real_inner_comm (TangentSpace I (1 : G)) _ _
      (J.toEndomorphism 1 ⁅J.toEndomorphism 1 u, w⁆) v] at hlie
  rw [hdω] at hdiff
  rw [eq_add_of_sub_eq hdiff]
  refine Eq.trans ?_ hlie.symm
  linear_combination (2⁻¹ : ℝ) * hkoszul

theorem manifoldChernConnection_mulInvariantVectorField
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (u v : GroupLieAlgebra I G) (x : G) :
    manifoldChernConnection J (mulInvariantVectorField v) x (mulInvariantVectorField u x) =
      mulInvariantVectorField
        (lieChernConnection (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v) x := by
  have hm := mfderiv_manifoldChernConnection_mpullback hJ hJ
    (isLocalRiemannianIsometry_mul_left hgL x) (isPseudoholomorphic_mul_left hJL x)
    (σ := mulInvariantVectorField v) (x := 1)
    (mdifferentiableAt_mulInvariantVectorField v) u
  rw [mpullback_mulInvariantVectorField x v,
    manifoldChernConnection_mulInvariantVectorField_one hJ hgL hJL hN u v] at hm
  have h1 : ∀ y : G, y = x * 1 →
      manifoldChernConnection J (mulInvariantVectorField v) y (mfderiv I I (x * ·) 1 u) =
      mfderiv I I (x * ·) 1
        (lieChernConnection (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v) := by
    rintro _ rfl; exact hm.symm
  rw [GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  exact h1 x (mul_one x).symm

theorem curvatureTensor_one_eq_lieChernCurvature [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (u v w : GroupLieAlgebra I G) :
    (manifoldChernConnection J).curvatureTensor 1 u v w =
      lieChernCurvature (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v w := by
  let U := mulInvariantVectorField u
  let V := mulInvariantVectorField v
  let W := mulInvariantVectorField w
  have hU : CMDiff ∞ (T% U) := contMDiff_mulInvariantVectorField_infty u
  have hV : CMDiff ∞ (T% V) := contMDiff_mulInvariantVectorField_infty v
  have hW : CMDiff ∞ (T% W) := contMDiff_mulInvariantVectorField_infty w
  have h1 : (manifoldChernConnection J).curvatureTensor 1 (U 1) (V 1) (W 1) =
      (manifoldChernConnection J).curvatureOperator U V W 1 :=
    (manifoldChernConnection J).curvatureTensor_apply 1 hU hV hW
  dsimp only [U, V, W] at h1
  rw [mulInvariantVectorField_one, mulInvariantVectorField_one, mulInvariantVectorField_one] at h1
  rw [h1, CovariantDerivative.curvatureOperator_apply]
  have hVU : (fun y : G ↦ manifoldChernConnection J W y (V y)) =
      mulInvariantVectorField
        (lieChernConnection (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) v w) :=
    funext fun y ↦ manifoldChernConnection_mulInvariantVectorField hJ hgL hJL hN v w y
  have hWU : (fun y : G ↦ manifoldChernConnection J W y (U y)) =
      mulInvariantVectorField
        (lieChernConnection (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u w) :=
    funext fun y ↦ manifoldChernConnection_mulInvariantVectorField hJ hgL hJL hN u w y
  rw [hVU, hWU]
  rw [show mlieBracket I U V 1 = ⁅u, v⁆ from rfl,
    mulInvariantVectorField_one, mulInvariantVectorField_one,
    manifoldChernConnection_mulInvariantVectorField_one hJ hgL hJL hN u _,
    manifoldChernConnection_mulInvariantVectorField_one hJ hgL hJL hN v _,
    manifoldChernConnection_mulInvariantVectorField_one hJ hgL hJL hN ⁅u, v⁆ w]
  rfl

theorem curvatureTensor_mulInvariantVectorField [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (u v w : GroupLieAlgebra I G) (x : G) :
    (manifoldChernConnection J).curvatureTensor x (mulInvariantVectorField u x)
        (mulInvariantVectorField v x) (mulInvariantVectorField w x) =
      mulInvariantVectorField
        (lieChernCurvature (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v w) x := by
  have hm := mfderiv_manifoldChernCurvatureTensor hJ hJ
    (isLocalRiemannianIsometry_mul_left hgL x) (isPseudoholomorphic_mul_left hJL x) 1 u v w
  rw [curvatureTensor_one_eq_lieChernCurvature hJ hgL hJL hN u v w] at hm
  have h1 : ∀ y : G, y = x * 1 →
      (manifoldChernConnection J).curvatureTensor y
        (mfderiv I I (x * ·) 1 u) (mfderiv I I (x * ·) 1 v) (mfderiv I I (x * ·) 1 w) =
      mfderiv I I (x * ·) 1
        (lieChernCurvature (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) u v w) := by
    rintro _ rfl; exact hm.symm
  rw [GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  exact h1 x (mul_one x).symm

theorem curvatureTensor_eq_zero_iff_leftInvariant [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) :
    (∀ x : G, (manifoldChernConnection J).curvatureTensor x = 0) ↔
      lieChernCurvature (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) = 0 := by
  constructor
  · intro hx
    funext u v
    ext w
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun (hx 1) u) v) w
    rw [curvatureTensor_one_eq_lieChernCurvature hJ hgL hJL hN u v w] at h1
    exact h1
  · intro hR x
    ext a b c
    obtain ⟨u, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) (g := x) a
    obtain ⟨v, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) (g := x) b
    obtain ⟨w, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) (g := x) c
    rw [curvatureTensor_mulInvariantVectorField hJ hgL hJL hN u v w x, hR]
    simp [mulInvariantVectorField_zero]

/-- Canonical identification of `T^{1,0}_1 G` with `oneZeroSpace` of `GroupLieAlgebra I G`. -/
noncomputable def oneZeroEquivLie
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) :
    tangentOneZero J (1 : G) ≃ₗ[ℂ]
      oneZeroSpace (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN).isComplex where
  toFun Z := ⟨Z.1, (mem_oneZeroSpace_iff _).mpr ((mem_tangentOneZero_iff J 1).mp Z.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Z := ⟨Z.1, (mem_tangentOneZero_iff J 1).mpr ((mem_oneZeroSpace_iff _).mp Z.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma oneZeroEquivLie_apply_coe
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (Z : tangentOneZero J (1 : G)) :
    (oneZeroEquivLie hJ hJL hN Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) = Z.1 := rfl

private lemma manifoldHermitianMetric_one_eq_lie
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (Z W : tangentOneZero J (1 : G)) :
    manifoldHermitianMetric J 1 Z W =
      hermitianMetric (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN).isComplex
        (lieMetric (I := I) (G := G))
        (oneZeroEquivLie hJ hJL hN Z) (oneZeroEquivLie hJ hJL hN W) := rfl

private lemma complexifyFourForm_one_eq_chernCurv4 [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (Z W U V : tangentOneZero J (1 : G)) :
    manifoldChernCurv4 J 1 Z W U V =
      chernCurv4 (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN)
        (oneZeroEquivLie hJ hJL hN Z) (oneZeroEquivLie hJ hJL hN W)
        (oneZeroEquivLie hJ hJL hN U) (oneZeroEquivLie hJ hJL hN V) := by
  let hLie := isHermitianLieAlgebra_of_leftInvariant hJ hJL hN
  let gLie := lieMetric (I := I) (G := G)
  let Φ : (ℂ ⊗[ℝ] TangentSpace I (1 : G)) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I (1 : G)) →ₗ[ℂ]
      (ℂ ⊗[ℝ] TangentSpace I (1 : G)) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I (1 : G)) →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦
        { toFun := fun B ↦
            { toFun := fun C ↦
                { toFun := fun D ↦ complexBilin gLie (chernCurvComplex hLie A B C) D
                  map_add' := fun D₁ D₂ ↦ map_add _ D₁ D₂
                  map_smul' := fun r D ↦ map_smul _ r D }
              map_add' := fun C₁ C₂ ↦ LinearMap.ext fun D ↦ by
                change complexBilin gLie
                    (chernConnComplex hLie A (chernConnComplex hLie B (C₁ + C₂)) -
                      chernConnComplex hLie B (chernConnComplex hLie A (C₁ + C₂)) -
                      chernConnComplex hLie ⁅A, B⁆ (C₁ + C₂)) D =
                  complexBilin gLie
                    (chernConnComplex hLie A (chernConnComplex hLie B C₁) -
                      chernConnComplex hLie B (chernConnComplex hLie A C₁) -
                      chernConnComplex hLie ⁅A, B⁆ C₁) D +
                  complexBilin gLie
                    (chernConnComplex hLie A (chernConnComplex hLie B C₂) -
                      chernConnComplex hLie B (chernConnComplex hLie A C₂) -
                      chernConnComplex hLie ⁅A, B⁆ C₂) D
                rw [← LinearMap.add_apply, ← map_add (complexBilin gLie)]
                congr 1; congr 1; simp only [map_add]; abel
              map_smul' := fun r C ↦ LinearMap.ext fun D ↦ by
                change complexBilin gLie
                    (chernConnComplex hLie A (chernConnComplex hLie B (r • C)) -
                      chernConnComplex hLie B (chernConnComplex hLie A (r • C)) -
                      chernConnComplex hLie ⁅A, B⁆ (r • C)) D =
                  r * complexBilin gLie
                    (chernConnComplex hLie A (chernConnComplex hLie B C) -
                      chernConnComplex hLie B (chernConnComplex hLie A C) -
                      chernConnComplex hLie ⁅A, B⁆ C) D
                rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul (complexBilin gLie)]
                congr 1; simp only [map_smul, smul_sub] }
          map_add' := fun B₁ B₂ ↦ LinearMap.ext fun C ↦ LinearMap.ext fun D ↦ by
            change complexBilin gLie
                (chernConnComplex hLie A (chernConnComplex hLie (B₁ + B₂) C) -
                  chernConnComplex hLie (B₁ + B₂) (chernConnComplex hLie A C) -
                  chernConnComplex hLie ⁅A, B₁ + B₂⁆ C) D =
              complexBilin gLie
                (chernConnComplex hLie A (chernConnComplex hLie B₁ C) -
                  chernConnComplex hLie B₁ (chernConnComplex hLie A C) -
                  chernConnComplex hLie ⁅A, B₁⁆ C) D +
              complexBilin gLie
                (chernConnComplex hLie A (chernConnComplex hLie B₂ C) -
                  chernConnComplex hLie B₂ (chernConnComplex hLie A C) -
                  chernConnComplex hLie ⁅A, B₂⁆ C) D
            rw [← LinearMap.add_apply, ← map_add (complexBilin gLie)]
            congr 1; congr 1; simp only [map_add, lie_add, LinearMap.add_apply]; abel
          map_smul' := fun r B ↦ LinearMap.ext fun C ↦ LinearMap.ext fun D ↦ by
            change complexBilin gLie
                (chernConnComplex hLie A (chernConnComplex hLie (r • B) C) -
                  chernConnComplex hLie (r • B) (chernConnComplex hLie A C) -
                  chernConnComplex hLie ⁅A, r • B⁆ C) D =
              r * complexBilin gLie
                (chernConnComplex hLie A (chernConnComplex hLie B C) -
                  chernConnComplex hLie B (chernConnComplex hLie A C) -
                  chernConnComplex hLie ⁅A, B⁆ C) D
            rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul (complexBilin gLie)]
            congr 1; simp only [map_smul, lie_smul, LinearMap.smul_apply, smul_sub] }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ LinearMap.ext fun C ↦ LinearMap.ext fun D ↦ by
        change complexBilin gLie
            (chernConnComplex hLie (A₁ + A₂) (chernConnComplex hLie B C) -
              chernConnComplex hLie B (chernConnComplex hLie (A₁ + A₂) C) -
              chernConnComplex hLie ⁅A₁ + A₂, B⁆ C) D =
          complexBilin gLie
            (chernConnComplex hLie A₁ (chernConnComplex hLie B C) -
              chernConnComplex hLie B (chernConnComplex hLie A₁ C) -
              chernConnComplex hLie ⁅A₁, B⁆ C) D +
          complexBilin gLie
            (chernConnComplex hLie A₂ (chernConnComplex hLie B C) -
              chernConnComplex hLie B (chernConnComplex hLie A₂ C) -
              chernConnComplex hLie ⁅A₂, B⁆ C) D
        rw [← LinearMap.add_apply, ← map_add (complexBilin gLie)]
        congr 1; congr 1; simp only [map_add, add_lie, LinearMap.add_apply]; abel
      map_smul' := fun r A ↦ LinearMap.ext fun B ↦ LinearMap.ext fun C ↦ LinearMap.ext fun D ↦ by
        change complexBilin gLie
            (chernConnComplex hLie (r • A) (chernConnComplex hLie B C) -
              chernConnComplex hLie B (chernConnComplex hLie (r • A) C) -
              chernConnComplex hLie ⁅r • A, B⁆ C) D =
          r * complexBilin gLie
            (chernConnComplex hLie A (chernConnComplex hLie B C) -
              chernConnComplex hLie B (chernConnComplex hLie A C) -
              chernConnComplex hLie ⁅A, B⁆ C) D
        rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul (complexBilin gLie)]
        congr 1; simp only [map_smul, smul_lie, LinearMap.smul_apply, smul_sub] }
  rw [manifoldChernCurv4_eq_complexify J 1 Φ (fun a b c d ↦ ?_) Z W U V]
  · rfl
  · change complexBilin gLie
        (chernCurvComplex hLie ((1 : ℂ) ⊗ₜ[ℝ] a) ((1 : ℂ) ⊗ₜ[ℝ] b) ((1 : ℂ) ⊗ₜ[ℝ] c))
        ((1 : ℂ) ⊗ₜ[ℝ] d) =
      (⟪(manifoldChernConnection J).curvatureTensor 1 a b c, d⟫ : ℂ)
    have hcurv : chernCurvComplex hLie ((1 : ℂ) ⊗ₜ[ℝ] a) ((1 : ℂ) ⊗ₜ[ℝ] b) ((1 : ℂ) ⊗ₜ[ℝ] c) =
        (1 : ℂ) ⊗ₜ[ℝ] lieChernCurvature hLie a b c := by
      change liftConnBaseChange (lieChernConnection hLie) ((1 : ℂ) ⊗ₜ[ℝ] a)
          (liftConnBaseChange (lieChernConnection hLie) ((1 : ℂ) ⊗ₜ[ℝ] b) ((1 : ℂ) ⊗ₜ[ℝ] c)) -
        liftConnBaseChange (lieChernConnection hLie) ((1 : ℂ) ⊗ₜ[ℝ] b)
          (liftConnBaseChange (lieChernConnection hLie) ((1 : ℂ) ⊗ₜ[ℝ] a) ((1 : ℂ) ⊗ₜ[ℝ] c)) -
        liftConnBaseChange (lieChernConnection hLie) ⁅(1 : ℂ) ⊗ₜ[ℝ] a, (1 : ℂ) ⊗ₜ[ℝ] b⁆
          ((1 : ℂ) ⊗ₜ[ℝ] c) =
        (1 : ℂ) ⊗ₜ[ℝ] (lieChernConnection hLie a (lieChernConnection hLie b c) -
          lieChernConnection hLie b (lieChernConnection hLie a c) -
          lieChernConnection hLie ⁅a, b⁆ c)
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, liftConnBaseChange_tmul,
        one_mul, TensorProduct.tmul_sub]
    rw [hcurv, complexBilin_tmul, one_mul, one_mul, lieMetric_apply,
      curvatureTensor_one_eq_lieChernCurvature hJ hgL hJL hN a b c]

theorem manifoldChernHSC_one_eq_chernHSC [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (Z : tangentOneZero J (1 : G)) :
    manifoldChernHSC J 1 Z =
      chernHSC (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN)
        (oneZeroEquivLie hJ hJL hN Z) := by
  rw [manifoldChernHSC_def, chernHSC_def, complexifyFourForm_one_eq_chernCurv4 hJ hgL hJL hN]
  rfl

theorem hasConstManifoldChernHSC_iff_leftInvariant [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (c : ℝ) :
    HasConstManifoldChernHSC J c ↔
      HasConstChernHSC (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) c := by
  constructor
  · intro hc Z hZ
    let W := (oneZeroEquivLie hJ hJL hN).symm Z
    have hW : W ≠ 0 := fun h0 ↦ hZ (by
      rw [← (oneZeroEquivLie hJ hJL hN).apply_symm_apply Z]
      change oneZeroEquivLie hJ hJL hN W = 0
      rw [h0, map_zero])
    rw [← (oneZeroEquivLie hJ hJL hN).apply_symm_apply Z,
      ← manifoldChernHSC_one_eq_chernHSC hJ hgL hJL hN]
    exact hc 1 W hW
  · intro hc x Z hZ
    have h1 : ∀ (y : G) (W : tangentOneZero J y), y = x * 1 → W ≠ 0 →
        manifoldChernHSC J y W = c := by
      rintro _ W rfl hW
      obtain ⟨Z', rfl⟩ := (mapOneZero_bijective (isLocalRiemannianIsometry_mul_left hgL x)
        (isPseudoholomorphic_mul_left hJL x) 1).2 W
      have hZ' : Z' ≠ 0 := fun h0 ↦ hW (by rw [h0, map_zero])
      rw [manifoldChernHSC_mapOneZero hJ hJ (isLocalRiemannianIsometry_mul_left hgL x)
        (isPseudoholomorphic_mul_left hJL x) 1 Z',
        manifoldChernHSC_one_eq_chernHSC hJ hgL hJL hN]
      exact hc (oneZeroEquivLie hJ hJL hN Z') (fun h0 ↦
        hZ' ((oneZeroEquivLie hJ hJL hN).injective (h0.trans (map_zero _).symm)))
    exact h1 x Z (mul_one x).symm hZ

theorem hasConstantManifoldChernHSC_iff_leftInvariant [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) :
    HasConstantManifoldChernHSC J ↔
      HasConstantChernHSC (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) :=
  exists_congr fun c ↦ hasConstManifoldChernHSC_iff_leftInvariant hJ hgL hJL hN c

end LeftInvariantBridge

end Papers.arxiv_2610_34820
