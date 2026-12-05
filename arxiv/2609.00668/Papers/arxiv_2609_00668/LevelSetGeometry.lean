module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Calculus.TangentCone.Chart

/-!
# Level-Set Geometry and Minimality for Embedded Euclidean Hypersurfaces

This module develops the level-set differential geometry of embedded `C^2` hypersurfaces in
`EuclideanSpace ℝ (Fin n)` and characterizes Euclidean minimality via the level-set minimality
operator, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.IsEmbeddedHypersurface`,
  `Papers.arxiv_2609_00668.IsEmbeddedC2Hypersurface`,
  `Papers.arxiv_2609_00668.IsEmbeddedAnalyticHypersurface`,
  `Papers.arxiv_2609_00668.hypersurfaceTangentSpace`: embedded `C^r`, `C^2`, and real-analytic
  hypersurfaces in `ℝ^n` and their intrinsic tangent spaces.
- `Papers.arxiv_2609_00668.coordPartial`, `Papers.arxiv_2609_00668.hessianBilin`,
  `Papers.arxiv_2609_00668.coordHessian`, `Papers.arxiv_2609_00668.laplacian`,
  `Papers.arxiv_2609_00668.levelSetMinOp`: coordinate partial derivatives, Hessian bilinear
  form, Laplacian, and level-set minimality operator `|∇F|^2 ΔF - \mathrm{Hess}\,F(∇F, ∇F)`.
- `Papers.arxiv_2609_00668.IsRegularDefiningFunction`,
  `Papers.arxiv_2609_00668.isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction`:
  regular local defining functions and their equivalence with embedded `C^2` hypersurfaces.
- `Papers.arxiv_2609_00668.IsLocalC2ParamAt`,
  `Papers.arxiv_2609_00668.secondFundamentalFormVec`,
  `Papers.arxiv_2609_00668.secondFundamentalFormScalar`,
  `Papers.arxiv_2609_00668.meanCurvatureVec`,
  `Papers.arxiv_2609_00668.IsEuclideanMinimal`,
  `Papers.arxiv_2609_00668.prop_minop`: intrinsic vector and scalar second fundamental forms,
  mean curvature vector, Euclidean minimality, and level-set characterization.

## Source correspondence

- `\label{def:regular}`, `\label{eq:defining}`: `IsRegularDefiningFunction`,
  `isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction`.
- `\label{eq:IIlevel}`, `\label{eq:minop}`:
  `secondFundamentalFormVec_eq_of_isRegularDefiningFunction`,
  `secondFundamentalFormScalar_neg_unitNormal_eq`,
  `meanCurvatureVec_eq_of_isRegularDefiningFunction`, `levelSetMinOp`.
- `\label{def:minimal}`, `\label{prop:minop}`: `IsEuclideanMinimal`,
  `meanCurvatureVec_eq_zero_on_iff_levelSetMinOp_eq_zero`, `prop_minop`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Embedded hypersurfaces and intrinsic tangent spaces -/

section EmbeddedHypersurfaces

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin n)` is a `C^r` embedded hypersurface if `1 ≤ n` and `S` is
an `(n - 1)`-dimensional `C^r` embedded submanifold of `ℝ^n`. -/
def IsEmbeddedHypersurface (r : ℕ∞ω) {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ n ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r (n - 1) S

theorem isEmbeddedHypersurface_def (r : ℕ∞ω) {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsEmbeddedHypersurface r S ↔
      1 ≤ n ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r (n - 1) S := by rfl

@[simp, grind =]
theorem isEmbeddedHypersurface_iff {r : ℕ∞ω} {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsEmbeddedHypersurface r S ↔
      1 ≤ n ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r (n - 1) S := by rfl

/-- Regularity monotonicity for `IsEmbeddedHypersurface`. -/
theorem IsEmbeddedHypersurface.mono {r r' : ℕ∞ω} (hrr' : r' ≤ r) {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedHypersurface r S) :
    IsEmbeddedHypersurface r' S :=
  ⟨hS.1, Manifold.isEmbeddedSubmanifold_mono_regularity hrr' hS.2⟩

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin n)` is an embedded `C^2` hypersurface if it is a `C^2`
embedded hypersurface. -/
def IsEmbeddedC2Hypersurface {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsEmbeddedHypersurface 2 S

theorem isEmbeddedC2Hypersurface_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsEmbeddedC2Hypersurface S ↔ IsEmbeddedHypersurface 2 S := by rfl

@[simp, grind =]
theorem isEmbeddedC2Hypersurface_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsEmbeddedC2Hypersurface S ↔
      1 ≤ n ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (n - 1) S := by
  rw [isEmbeddedC2Hypersurface_def, isEmbeddedHypersurface_def]

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin n)` is a real-analytic embedded hypersurface if it is a
`C^ω` embedded hypersurface. -/
def IsEmbeddedAnalyticHypersurface {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsEmbeddedHypersurface ω S

theorem isEmbeddedAnalyticHypersurface_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsEmbeddedAnalyticHypersurface S ↔ IsEmbeddedHypersurface ω S := by rfl

@[simp, grind =]
theorem isEmbeddedAnalyticHypersurface_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsEmbeddedAnalyticHypersurface S ↔
      1 ≤ n ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ω (n - 1) S := by
  rw [isEmbeddedAnalyticHypersurface_def, isEmbeddedHypersurface_def]

/-- Every real-analytic embedded hypersurface is an embedded `C^2` hypersurface. -/
theorem IsEmbeddedAnalyticHypersurface.isEmbeddedC2Hypersurface {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedAnalyticHypersurface S) :
    IsEmbeddedC2Hypersurface S :=
  IsEmbeddedHypersurface.mono (by simp : (2 : ℕ∞ω) ≤ ω) hS

/-- The intrinsic tangent space of a subset `S ⊆ EuclideanSpace ℝ (Fin n)` at `x`, viewed as a
linear subspace of `EuclideanSpace ℝ (Fin n)`. -/
def hypersurfaceTangentSpace {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) S x

theorem hypersurfaceTangentSpace_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    hypersurfaceTangentSpace S x =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) S x := by rfl

/-- Direct Euclidean expression for `hypersurfaceTangentSpace` as the linear span of
`tangentConeAt ℝ S x`. -/
theorem hypersurfaceTangentSpace_eq_span_tangentConeAt {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    hypersurfaceTangentSpace S x = Submodule.span ℝ (tangentConeAt ℝ S x) := by
  rw [hypersurfaceTangentSpace_def, Manifold.submanifoldTangentSubspace_def]; simp

/-- At any point `x ∈ S` of an embedded `C^2` hypersurface, `dim T_x S = n - 1`. -/
theorem finrank_hypersurfaceTangentSpace {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsEmbeddedC2Hypersurface S) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    Module.finrank ℝ (hypersurfaceTangentSpace S x) = n - 1 :=
  hS.2.finrank_submanifoldTangentSubspace (by norm_num : (1 : ℕ∞ω) ≤ 2) hx

/-- At any point `x ∈ S` of an embedded `C^2` hypersurface, `dim (T_x S)ᗮ = 1`. -/
theorem finrank_orthogonal_hypersurfaceTangentSpace {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsEmbeddedC2Hypersurface S) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    Module.finrank ℝ (hypersurfaceTangentSpace S x)ᗮ = 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (hypersurfaceTangentSpace S x)
  rw [finrank_hypersurfaceTangentSpace hS hx, finrank_euclideanSpace_fin] at hsum
  have hn : 1 ≤ n := hS.1; omega

/-- Intersecting `S` with an open neighborhood of `x` preserves `hypersurfaceTangentSpace`. -/
theorem hypersurfaceTangentSpace_inter_isOpen {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)}
    (hxU : x ∈ U) :
    hypersurfaceTangentSpace (S ∩ U) x = hypersurfaceTangentSpace S x :=
  Manifold.submanifoldTangentSubspace_inter_isOpen hU hxU

/-- Intersecting a `C^r` embedded hypersurface with an open set yields a `C^r` embedded
hypersurface. -/
theorem IsEmbeddedHypersurface.inter_isOpen {r : ℕ∞ω} {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedHypersurface r S) (hU : IsOpen U) :
    IsEmbeddedHypersurface r (S ∩ U) :=
  ⟨hS.1, Manifold.isEmbeddedSubmanifold_inter_isOpen hS.2 hU⟩

/-- Intersecting an embedded `C^2` hypersurface with an open set preserves `C^2` embeddedness. -/
theorem IsEmbeddedC2Hypersurface.inter_isOpen {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsEmbeddedC2Hypersurface S) (hU : IsOpen U) :
    IsEmbeddedC2Hypersurface (S ∩ U) :=
  IsEmbeddedHypersurface.inter_isOpen hS hU

/-- Intersecting a real-analytic embedded hypersurface with an open set preserves `C^ω`. -/
theorem IsEmbeddedAnalyticHypersurface.inter_isOpen {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsEmbeddedAnalyticHypersurface S) (hU : IsOpen U) :
    IsEmbeddedAnalyticHypersurface (S ∩ U) :=
  IsEmbeddedHypersurface.inter_isOpen hS hU

/-- The image of a `C^r` embedded hypersurface under a continuous linear equivalence of `ℝ^n` is a
`C^r` embedded hypersurface. -/
theorem IsEmbeddedHypersurface.image_continuousLinearEquiv {r : ℕ∞ω} {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedHypersurface r S)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsEmbeddedHypersurface r (L '' S) := by
  obtain ⟨hn, hsub⟩ := isEmbeddedHypersurface_def r S |>.1 hS
  rw [Manifold.isEmbeddedSubmanifold_def] at hsub
  refine ⟨hn, Manifold.isEmbeddedSubmanifold_def _ _ _ _ |>.2 ⟨hsub.1, ?_⟩⟩
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨e, hxsrc, hslice, he, hesymm⟩ := hsub.2 x hxS
  let e' := L.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hsrc : e'.source = L.symm ⁻¹' e.source := by simp [e']
  have htgt : e'.target = e.target := by ext w; simp [e']
  refine ⟨e', by simpa [hsrc] using hxsrc, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [hsrc, mem_preimage] at hz
    have hmem : z ∈ L '' S ↔ L.symm z ∈ S :=
      ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hw ↦ ⟨L.symm z, hw, L.apply_symm_apply z⟩⟩
    rw [hmem]; simpa [e'] using hslice.mem_iff hz
  · rw [show (e' : EuclideanSpace ℝ (Fin n) → _) = e ∘ L.symm from rfl, hsrc]
    exact he.comp L.symm.contDiff.contMDiff.contMDiffOn fun _ hz ↦ hz
  · rw [show (e'.symm : _ → EuclideanSpace ℝ (Fin n)) = L ∘ e.symm from rfl, htgt]
    exact L.contDiff.contMDiff.comp_contMDiffOn hesymm

/-- Continuous linear equivalences preserve `IsEmbeddedC2Hypersurface`. -/
theorem IsEmbeddedC2Hypersurface.image_continuousLinearEquiv {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsEmbeddedC2Hypersurface (L '' S) :=
  IsEmbeddedHypersurface.image_continuousLinearEquiv hS L

/-- Continuous linear equivalences preserve `IsEmbeddedAnalyticHypersurface`. -/
theorem IsEmbeddedAnalyticHypersurface.image_continuousLinearEquiv {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedAnalyticHypersurface S)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsEmbeddedAnalyticHypersurface (L '' S) :=
  IsEmbeddedHypersurface.image_continuousLinearEquiv hS L

/-- Transport of `hypersurfaceTangentSpace` under a continuous linear equivalence of `ℝ^n`. -/
@[simp, grind =]
theorem hypersurfaceTangentSpace_image_continuousLinearEquiv {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    hypersurfaceTangentSpace (L '' S) (L x) =
      (hypersurfaceTangentSpace S x).map L.toLinearMap := by
  rw [hypersurfaceTangentSpace_eq_span_tangentConeAt,
    hypersurfaceTangentSpace_eq_span_tangentConeAt, Submodule.map_span]
  congr 1
  have hpre : L.toHomeomorph ⁻¹' (L '' S) = S := Set.preimage_image_eq S L.injective
  have hfd : HasFDerivAt L.toHomeomorph (L : _ →L[ℝ] _) x := L.hasFDerivAt
  exact (TauCeti.image_tangentConeAt_eq_of_preimage_eq hpre hfd).symm

end EmbeddedHypersurfaces

/-! ### 2. Coordinate calculus and the level-set minimality operator -/

section CoordinateCalculus

/-- The `i`-th Euclidean coordinate partial derivative `F_i(x) = DF(x)(e_i)` of
`F : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def coordPartial {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single i 1)

theorem coordPartial_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial F i x = fderiv ℝ F x (EuclideanSpace.single i 1) := by rfl

/-- The `i`-th coordinate partial derivative agrees with `(gradient F x) i`. -/
theorem coordPartial_eq_gradient_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial F i x = gradient F x i := by
  rw [coordPartial_def, ← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

theorem coordPartial_const {n : ℕ} (c : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun _ ↦ c) i x = 0 := by simp [coordPartial_def]

theorem coordPartial_neg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun z ↦ -F z) i x = -coordPartial F i x := by
  change fderiv ℝ (-F) x (EuclideanSpace.single i 1) = -coordPartial F i x
  rw [fderiv_neg, neg_apply, coordPartial_def]

theorem coordPartial_const_mul {n : ℕ} (c : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun z ↦ c * F z) i x = c * coordPartial F i x := by
  change fderiv ℝ (c • F) x (EuclideanSpace.single i 1) = c * coordPartial F i x
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, coordPartial_def]

/-- Additivity of `coordPartial` for differentiable functions. -/
theorem coordPartial_add {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (i : Fin n) :
    coordPartial (fun z ↦ F z + G z) i x = coordPartial F i x + coordPartial G i x := by
  rw [coordPartial_def, fderiv_fun_add hF hG, add_apply, coordPartial_def, coordPartial_def]

/-- Subtraction formula for `coordPartial` on differentiable functions. -/
theorem coordPartial_sub {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (i : Fin n) :
    coordPartial (fun z ↦ F z - G z) i x = coordPartial F i x - coordPartial G i x := by
  rw [coordPartial_def, fderiv_fun_sub hF hG, sub_apply, coordPartial_def, coordPartial_def]

/-- Product rule for `coordPartial`. -/
theorem coordPartial_mul {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (i : Fin n) :
    coordPartial (fun z ↦ F z * G z) i x =
      F x * coordPartial G i x + G x * coordPartial F i x := by
  rw [coordPartial_def, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, coordPartial_def, coordPartial_def]

/-- Germ congruence for `coordPartial`. -/
theorem coordPartial_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) (i : Fin n) :
    coordPartial F₁ i x = coordPartial F₂ i x := by
  rw [coordPartial_def, coordPartial_def, h.fderiv_eq]

/-- If `F` is `C^2` at `x`, each coordinate partial `coordPartial F i` is differentiable at `x`. -/
theorem differentiableAt_coordPartial {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (i : Fin n) :
    DifferentiableAt ℝ (coordPartial F i) x :=
  (hF.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)).differentiableAt

/-- On an open set `U`, if `F` is `C^2` then each `coordPartial F i` is `C^1` on `U`. -/
theorem contDiffOn_coordPartial {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (i : Fin n) :
    ContDiffOn ℝ 1 (coordPartial F i) U :=
  (hF.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- On an open set `U`, if `F` is `C^2` then `gradient F` is continuous on `U`. -/
theorem continuousOn_gradient_of_contDiffOn {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (gradient F) U :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
    (hF.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn

private theorem euclidean_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- Expansion of `fderiv ℝ F x v` in terms of `coordPartial`. -/
theorem fderiv_apply_eq_sum_coordPartial {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ F x v = ∑ i : Fin n, v i * coordPartial F i x := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, coordPartial_def]

/-- Euclidean norm squared of `gradient F x` as `∑ i, coordPartial F i x ^ 2`. -/
theorem norm_sq_gradient_eq_sum_sq_coordPartial {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient F x‖ ^ 2 = ∑ i : Fin n, coordPartial F i x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coordPartial_eq_gradient_apply]

/-- The ambient Hessian bilinear map `D^2 F(x)` of `F : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def hessianBilin {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) x

theorem hessianBilin_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianBilin F x = fderiv ℝ (fderiv ℝ F) x := by rfl

/-- Germ congruence for `hessianBilin`. -/
theorem hessianBilin_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) :
    hessianBilin F₁ x = hessianBilin F₂ x := by
  have hf : fderiv ℝ F₁ =ᶠ[𝓝 x] fderiv ℝ F₂ :=
    h.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
  rw [hessianBilin_def, hessianBilin_def, hf.fderiv_eq]

/-- Symmetry of `hessianBilin` at a `C^2` point. -/
theorem hessianBilin_comm {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    hessianBilin F x u v = hessianBilin F x v u :=
  (hF.isSymmSndFDerivAt (by simp)).eq u v

/-- Second-order product rule for `hessianBilin`. -/
theorem hessianBilin_mul_apply {n : ℕ} {ψ F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x) (hF : ContDiffAt ℝ 2 F x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    hessianBilin (fun z ↦ ψ z * F z) x u v =
      ψ x * hessianBilin F x u v + F x * hessianBilin ψ x u v +
        fderiv ℝ ψ x u * fderiv ℝ F x v + fderiv ℝ F x u * fderiv ℝ ψ x v :=
  TauCeti.fderiv_fderiv_mul_apply hψ hF u v

/-- The `(i, j)` Euclidean coordinate second partial derivative `F_{ij}(x)`. -/
def coordHessian {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hessianBilin F x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem coordHessian_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordHessian F i j x =
      hessianBilin F x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Germ congruence for `coordHessian`. -/
theorem coordHessian_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) (i j : Fin n) :
    coordHessian F₁ i j x = coordHessian F₂ i j x := by
  rw [coordHessian_def, coordHessian_def, hessianBilin_congr_nhds h]

/-- Symmetry of `coordHessian` at a `C^2` point. -/
theorem coordHessian_comm {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    coordHessian F i j x = coordHessian F j i x :=
  hessianBilin_comm hF (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- At a `C^2` point, `coordHessian F i j x = coordPartial (coordPartial F i) j x`. -/
theorem coordHessian_eq_coordPartial_coordPartial {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    coordHessian F i j x = coordPartial (coordPartial F i) j x := by
  have hd := (hF.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)).fderiv
  have happ := DFunLike.congr_fun hd (EuclideanSpace.single j 1)
  have hfun : coordPartial F i = fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1) := rfl
  rw [coordPartial_def (coordPartial F i) j x, hfun, happ, ContinuousLinearMap.flip_apply,
    ← hessianBilin_def, ← coordHessian_def, coordHessian_comm hF j i]

/-- Bilinear coordinate expansion of `hessianBilin F x u v` in terms of `coordHessian`. -/
theorem hessianBilin_apply_eq_sum_coordHessian {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    hessianBilin F x u v = ∑ i : Fin n, ∑ j : Fin n, u i * v j * coordHessian F i j x := by
  conv_lhs => rw [euclidean_eq_sum_single u]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [euclidean_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← coordHessian_def]; ring

/-- The Euclidean Laplacian `ΔF(x) = ∑_i F_{ii}(x)`. -/
def laplacian {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, coordHessian F i i x

theorem laplacian_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    laplacian F x = ∑ i : Fin n, coordHessian F i i x := by rfl

/-- Germ congruence for `laplacian`. -/
theorem laplacian_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) :
    laplacian F₁ x = laplacian F₂ x := by
  rw [laplacian_def, laplacian_def]
  exact Finset.sum_congr rfl fun i _ ↦ coordHessian_congr_nhds h i i

/-- The level-set minimality operator `|∇F(x)|^2 ΔF(x) - \mathrm{Hess}\,F(x)(∇F(x), ∇F(x))`. -/
def levelSetMinOp {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖gradient F x‖ ^ 2 * laplacian F x - hessianBilin F x (gradient F x) (gradient F x)

theorem levelSetMinOp_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    levelSetMinOp F x =
      ‖gradient F x‖ ^ 2 * laplacian F x - hessianBilin F x (gradient F x) (gradient F x) := by rfl

/-- Germ congruence for `levelSetMinOp`. -/
theorem levelSetMinOp_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) :
    levelSetMinOp F₁ x = levelSetMinOp F₂ x := by
  rw [levelSetMinOp_def, levelSetMinOp_def, h.gradient_eq, laplacian_congr_nhds h,
    hessianBilin_congr_nhds h]

end CoordinateCalculus

/-! ### 3. Regular defining functions and embedded `C^2` hypersurfaces -/

section RegularDefiningFunction

/-- `F` is a regular defining function for `S` on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` if `F`
is `C^2` on `U`, `S ∩ U = {x ∈ U | F x = 0}`, and `gradient F x ≠ 0` along `S ∩ U`. -/
def IsRegularDefiningFunction {n : ℕ} (S U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 F U ∧ S ∩ U = {x ∈ U | F x = 0} ∧
    ∀ x ∈ S ∩ U, gradient F x ≠ 0

theorem isRegularDefiningFunction_def {n : ℕ} (S U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRegularDefiningFunction S U F ↔
      IsOpen U ∧ ContDiffOn ℝ 2 F U ∧ S ∩ U = {x ∈ U | F x = 0} ∧
        ∀ x ∈ S ∩ U, gradient F x ≠ 0 := by rfl

@[simp, grind =]
theorem isRegularDefiningFunction_iff {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRegularDefiningFunction S U F ↔
      IsOpen U ∧ ContDiffOn ℝ 2 F U ∧ S ∩ U = {x ∈ U | F x = 0} ∧
        ∀ x ∈ S ∩ U, gradient F x ≠ 0 := by rfl

theorem IsRegularDefiningFunction.isOpen {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F) : IsOpen U := hF.1

theorem IsRegularDefiningFunction.contDiffOn {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F) :
    ContDiffOn ℝ 2 F U := hF.2.1

theorem IsRegularDefiningFunction.inter_eq {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F) :
    S ∩ U = {x ∈ U | F x = 0} := hF.2.2.1

theorem IsRegularDefiningFunction.gradient_ne_zero {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) : gradient F x ≠ 0 := hF.2.2.2 x hx

theorem IsRegularDefiningFunction.contDiffAt {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) : ContDiffAt ℝ 2 F x :=
  hF.contDiffOn.contDiffAt (hF.isOpen.mem_nhds hx)

theorem IsRegularDefiningFunction.differentiableAt {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) : DifferentiableAt ℝ F x :=
  (hF.contDiffAt hx).differentiableAt (by norm_num)

theorem IsRegularDefiningFunction.eq_zero_of_mem {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) : F x = 0 :=
  (show x ∈ {z ∈ U | F z = 0} from hF.inter_eq ▸ hx).2

theorem IsRegularDefiningFunction.mem_iff_eq_zero {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) : x ∈ S ↔ F x = 0 := by
  simpa [hxU] using Set.ext_iff.1 hF.inter_eq x

/-- Restricting a regular defining function to a smaller open set preserves regularity. -/
theorem IsRegularDefiningFunction.mono_isOpen {n : ℕ} {S U V : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsRegularDefiningFunction S V F := by
  refine ⟨hV, hF.contDiffOn.mono hVU, ?_, fun x hx ↦ hF.gradient_ne_zero ⟨hx.1, hVU hx.2⟩⟩
  ext x; simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hxS, hxV⟩ ↦ ⟨hxV, (hF.mem_iff_eq_zero (hVU hxV)).1 hxS⟩,
    fun ⟨hxV, hFx⟩ ↦ ⟨(hF.mem_iff_eq_zero (hVU hxV)).2 hFx, hxV⟩⟩

/-- Any nonempty regular level locus forces ambient dimension `1 ≤ n`. -/
theorem IsRegularDefiningFunction.one_le_dim {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S ∩ U) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0; exact hF.gradient_ne_zero hz (Subsingleton.elim _ _)

/-- At any point `x ∈ S ∩ U`, `fderiv ℝ F x` is surjective onto `ℝ`. -/
theorem IsRegularDefiningFunction.surjective_fderiv {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) : Function.Surjective (fderiv ℝ F x) := by
  intro c
  have hnorm : ‖gradient F x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hF.gradient_ne_zero hx))
  refine ⟨(c / ‖gradient F x‖ ^ 2) • gradient F x, ?_⟩
  rw [map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ c hnorm]

/-- Equivalence between `IsEmbeddedC2Hypersurface S` and existence of a local regular defining
function around every point of `S`. -/
theorem isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsEmbeddedC2Hypersurface S ↔
      ∀ x ∈ S, ∃ U F, x ∈ U ∧ IsRegularDefiningFunction S U F := by
  rw [isEmbeddedC2Hypersurface_iff,
    Manifold.isEmbeddedSubmanifold_iff_local_submersion (by norm_num : (1 : ℕ∞ω) ≤ 2)]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) := ⟨0, by omega⟩
  have hsub_fin : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)), j = i₀ :=
    fun j ↦ Fin.ext (by have := j.2; omega)
  constructor
  · rintro ⟨-, _, hloc⟩ x hxS
    obtain ⟨U, g, hU, hxU, hg, hSU, hsurj⟩ := hloc x hxS
    let P : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj i₀
    let F : EuclideanSpace ℝ (Fin n) → ℝ := P ∘ g
    have hg_cd : ContDiffOn ℝ 2 g U := contMDiffOn_iff_contDiffOn.1 hg
    have hF_cd : ContDiffOn ℝ 2 F U := P.contDiff.comp_contDiffOn hg_cd
    have hgrad_ne : gradient F x ≠ 0 := by
      have hg_diff : DifferentiableAt ℝ g x :=
        (hg_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
      have hmf := (hg_diff.hasFDerivAt.hasMFDerivAt).mfderiv
      obtain ⟨v, hv⟩ := hsurj (fun _ ↦ 1)
      let v' : EuclideanSpace ℝ (Fin n) := v
      have hv' : fderiv ℝ g x v' = (fun _ ↦ 1) := by rw [hmf] at hv; exact hv
      have hFv : fderiv ℝ F x v' = 1 := by
        have hcomp : fderiv ℝ F x = P.comp (fderiv ℝ g x) := by
          rw [show F = P ∘ g from rfl, fderiv_comp x P.differentiableAt hg_diff, P.fderiv]
        rw [hcomp, ContinuousLinearMap.comp_apply, hv']; rfl
      intro h0
      have h0' : fderiv ℝ F x v' = 0 := by rw [← inner_gradient_left, h0, inner_zero_left]
      linarith
    let V : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (gradient F) ⁻¹' ({0}ᶜ)
    have hV_open : IsOpen V :=
      (continuousOn_gradient_of_contDiffOn hU hF_cd).isOpen_inter_preimage hU isOpen_compl_singleton
    have hSV : S ∩ V = {z ∈ V | F z = 0} := by
      ext z
      simp only [V, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
      have hzSU := Set.ext_iff.1 hSU z
      simp only [mem_inter_iff, mem_ofPred_eq] at hzSU
      have hg0 : ∀ w, g w = 0 ↔ F w = 0 := fun w ↦
        ⟨fun hw ↦ by simp [F, P, hw], fun hw ↦ funext fun j ↦ by rw [hsub_fin j]; exact hw⟩
      exact ⟨fun ⟨hzS, hzU, hzgrad⟩ ↦ ⟨⟨hzU, hzgrad⟩, (hg0 z).1 (hzSU.1 ⟨hzS, hzU⟩).2⟩,
        fun ⟨⟨hzU, hzgrad⟩, hFz⟩ ↦ ⟨(hzSU.2 ⟨hzU, (hg0 z).2 hFz⟩).1, hzU, hzgrad⟩⟩
    exact ⟨V, F, ⟨hxU, hgrad_ne⟩, hV_open, hF_cd.mono inter_subset_left, hSV, fun _ hz ↦ hz.2.2⟩
  · intro hloc
    refine ⟨hn, by omega, fun x hxS ↦ ?_⟩
    obtain ⟨U, F, hxU, hF⟩ := hloc x hxS
    let g : EuclideanSpace ℝ (Fin n) →
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ) := fun z _ ↦ F z
    have hg_cd : ContDiffOn ℝ 2 g U := contDiffOn_pi.2 fun _ ↦ hF.contDiffOn
    refine ⟨U, g, hF.isOpen, hxU, contMDiffOn_iff_contDiffOn.2 hg_cd, ?_, ?_⟩
    · ext z
      have hz := Set.ext_iff.1 hF.inter_eq z
      simp only [mem_inter_iff, mem_ofPred_eq, g, funext_iff, Pi.zero_apply] at hz ⊢
      exact ⟨fun h ↦ ⟨(hz.1 h).1, fun _ ↦ (hz.1 h).2⟩, fun ⟨hzU, hgz⟩ ↦ hz.2 ⟨hzU, hgz i₀⟩⟩
    · intro w
      let w' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ := w
      obtain ⟨v, hv⟩ := hF.surjective_fderiv ⟨hxS, hxU⟩ (w' i₀)
      have hg_has : HasFDerivAt g (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ F x) x :=
        hasFDerivAt_pi.2 fun _ ↦ (hF.differentiableAt hxU).hasFDerivAt
      refine ⟨v, ?_⟩
      rw [hg_has.hasMFDerivAt.mfderiv]
      change (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ F x) v = w'
      ext j; rw [hsub_fin j, ContinuousLinearMap.pi_apply, hv]

/-- A subset `S ⊆ U` admitting a single global regular defining function on `U` is an embedded
`C^2` hypersurface (`1 ≤ n`). -/
theorem isEmbeddedC2Hypersurface_of_global_regularDefiningFunction {n : ℕ} (hn : 1 ≤ n)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSU : S ⊆ U) (hF : IsRegularDefiningFunction S U F) :
    IsEmbeddedC2Hypersurface S :=
  (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction hn).2 fun _ hxS ↦ ⟨U, F, hSU hxS, hF⟩

/-- Along `S ∩ U`, `hypersurfaceTangentSpace S x = ker (fderiv ℝ F x)`. -/
theorem hypersurfaceTangentSpace_eq_ker_fderiv {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsRegularDefiningFunction S U F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    hypersurfaceTangentSpace S x = LinearMap.ker (fderiv ℝ F x).toLinearMap := by
  have hmf := (hF.differentiableAt hx.2).hasFDerivAt.hasMFDerivAt.mfderiv
  have hsurj : Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) F x) := by
    rw [hmf]; exact hF.surjective_fderiv hx
  rw [hypersurfaceTangentSpace_def,
    Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      (G := ℝ) (r := 2) (by norm_num : (1 : ℕ∞ω) ≤ 2) hF.isOpen hx.2 hx.1
      (contMDiffOn_iff_contDiffOn.2 hF.contDiffOn) hF.inter_eq hsurj, hmf]; rfl

/-- Along `S ∩ U`, `hypersurfaceTangentSpace S x = (ℝ ∙ gradient F x)ᗮ`. -/
theorem hypersurfaceTangentSpace_eq_orthogonal_gradient {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    hypersurfaceTangentSpace S x = (ℝ ∙ gradient F x)ᗮ := by
  rw [hypersurfaceTangentSpace_eq_ker_fderiv hF hx]; ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← inner_gradient_left,
    Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]

/-- Along `S ∩ U`, `(hypersurfaceTangentSpace S x)ᗮ = ℝ ∙ gradient F x`. -/
theorem orthogonal_hypersurfaceTangentSpace_eq_span_gradient {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    (hypersurfaceTangentSpace S x)ᗮ = ℝ ∙ gradient F x := by
  rw [hypersurfaceTangentSpace_eq_orthogonal_gradient hF hx, Submodule.orthogonal_orthogonal]

end RegularDefiningFunction

/-! ### 4. Intrinsic second fundamental form, mean curvature, and Euclidean minimality -/

section CurvatureAndMinimality

/-- Local `C^2` embedding parametrization of `S` around `x` with `C^2` ambient left-inverse `ψ`. -/
def IsLocalC2ParamAt {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin (n - 1))) : Prop :=
  1 ≤ n ∧
    ∃ (W : Set (EuclideanSpace ℝ (Fin (n - 1)))) (O : Set (EuclideanSpace ℝ (Fin n)))
      (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))),
      IsOpen W ∧ u₀ ∈ W ∧ IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 2 φ W ∧ ContDiffOn ℝ 2 ψ O ∧
      φ u₀ = x ∧ Function.Injective (fderiv ℝ φ u₀) ∧ S ∩ O = φ '' W ∧ ∀ u ∈ W, ψ (φ u) = u

theorem isLocalC2ParamAt_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin (n - 1))) :
    IsLocalC2ParamAt S x φ u₀ ↔
      1 ≤ n ∧
        ∃ (W : Set (EuclideanSpace ℝ (Fin (n - 1)))) (O : Set (EuclideanSpace ℝ (Fin n)))
          (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))),
          IsOpen W ∧ u₀ ∈ W ∧ IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 2 φ W ∧ ContDiffOn ℝ 2 ψ O ∧
          φ u₀ = x ∧ Function.Injective (fderiv ℝ φ u₀) ∧ S ∩ O = φ '' W ∧
          ∀ u ∈ W, ψ (φ u) = u := by rfl

@[simp, grind =]
theorem isLocalC2ParamAt_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} :
    IsLocalC2ParamAt S x φ u₀ ↔
      1 ≤ n ∧
        ∃ (W : Set (EuclideanSpace ℝ (Fin (n - 1)))) (O : Set (EuclideanSpace ℝ (Fin n)))
          (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))),
          IsOpen W ∧ u₀ ∈ W ∧ IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 2 φ W ∧ ContDiffOn ℝ 2 ψ O ∧
          φ u₀ = x ∧ Function.Injective (fderiv ℝ φ u₀) ∧ S ∩ O = φ '' W ∧
          ∀ u ∈ W, ψ (φ u) = u := by rfl

theorem IsLocalC2ParamAt.apply_eq {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) : φ u₀ = x :=
  let ⟨_, _, _, _, _, _, _, _, _, _, hφ0, _, _, _⟩ := hφ; hφ0

theorem IsLocalC2ParamAt.mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) : x ∈ S := by
  obtain ⟨-, W, O, _, _, hu₀W, _, _, _, _, hφ0, _, hSO, -⟩ := hφ
  have hx : x ∈ φ '' W := ⟨u₀, hu₀W, hφ0⟩; rw [← hSO] at hx; exact hx.1

theorem IsLocalC2ParamAt.injective_fderiv {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    Function.Injective (fderiv ℝ φ u₀) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hinj, _, _⟩ := hφ; hinj

theorem IsLocalC2ParamAt.contDiffAt {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    ContDiffAt ℝ 2 φ u₀ := by
  obtain ⟨-, W, _, _, hW, hu₀W, _, _, hφW, -, -, -, -, -⟩ := hφ
  exact hφW.contDiffAt (hW.mem_nhds hu₀W)

theorem IsLocalC2ParamAt.eventually_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    ∀ᶠ u in 𝓝 u₀, φ u ∈ S := by
  obtain ⟨-, W, O, _, hW, hu₀W, _, _, _, _, _, _, hSO, -⟩ := hφ
  filter_upwards [hW.mem_nhds hu₀W] with u huW
  have hmem : φ u ∈ φ '' W := mem_image_of_mem φ huW; rw [← hSO] at hmem; exact hmem.1

/-- Every point `x ∈ S` of an embedded `C^2` hypersurface admits `IsLocalC2ParamAt S x φ u₀`. -/
theorem IsEmbeddedC2Hypersurface.exists_isLocalC2ParamAt {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    ∃ (φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
      (u₀ : EuclideanSpace ℝ (Fin (n - 1))), IsLocalC2ParamAt S x φ u₀ := by
  obtain ⟨hn, hsub⟩ := isEmbeddedC2Hypersurface_iff.1 hS
  have hcharts := (Manifold.isEmbeddedSubmanifold_iff_of_finrank
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (r := 2) (d := n - 1) (Z := S)
    (F := EuclideanSpace ℝ (Fin (n - 1))) (G := ℝ) finrank_euclideanSpace_fin
    (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self]; omega)).1
    hsub
  obtain ⟨e, hxsrc, hslice, he_md, hesymm_md⟩ := hcharts x hx
  have he : ContDiffOn ℝ 2 e e.source := contMDiffOn_iff_contDiffOn.1 he_md
  have hesymm : ContDiffOn ℝ 2 e.symm e.target := contMDiffOn_iff_contDiffOn.1 hesymm_md
  let u₀ : EuclideanSpace ℝ (Fin (n - 1)) := (e x).1
  let W : Set (EuclideanSpace ℝ (Fin (n - 1))) := (fun u ↦ (u, (0 : ℝ))) ⁻¹' e.target
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u, 0)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) := fun z ↦ (e z).1
  have hex : e x = (u₀, 0) := Prod.ext rfl ((hslice.mem_iff hxsrc).1 hx).2
  have hW_open : IsOpen W := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hu₀W : u₀ ∈ W := by change (u₀, (0 : ℝ)) ∈ e.target; rw [← hex]; exact e.map_source hxsrc
  have hφ_cd : ContDiffOn ℝ 2 φ W :=
    hesymm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu ↦ hu
  have hψ_cd : ContDiffOn ℝ 2 ψ e.source := contDiff_fst.comp_contDiffOn he
  have hφ0 : φ u₀ = x := by change e.symm (u₀, 0) = x; rw [← hex, e.left_inv hxsrc]
  have hleft : ∀ u ∈ W, ψ (φ u) = u := fun u hu ↦ by
    change (e (e.symm (u, 0))).1 = u; rw [e.right_inv hu]
  have hinj : Function.Injective (fderiv ℝ φ u₀) := by
    intro v₁ v₂ hv
    have hφ_diff : DifferentiableAt ℝ φ u₀ :=
      (hφ_cd.contDiffAt (hW_open.mem_nhds hu₀W)).differentiableAt (by norm_num)
    have hψ_diff : DifferentiableAt ℝ ψ (φ u₀) := by
      rw [hφ0]
      exact (hψ_cd.contDiffAt (e.open_source.mem_nhds hxsrc)).differentiableAt (by norm_num)
    have hev : ψ ∘ φ =ᶠ[𝓝 u₀] fun u ↦ u := by
      filter_upwards [hW_open.mem_nhds hu₀W] with u hu using hleft u hu
    have hid : (fderiv ℝ ψ (φ u₀)).comp (fderiv ℝ φ u₀) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp u₀ hψ_diff hφ_diff, hev.fderiv_eq, fderiv_fun_id]
    simpa [← ContinuousLinearMap.comp_apply, hid] using congrArg (fderiv ℝ ψ (φ u₀)) hv
  have hSO : S ∩ e.source = φ '' W := by
    ext z; constructor
    · rintro ⟨hzS, hzsrc⟩
      have hz2 : (e z).2 = 0 := ((hslice.mem_iff hzsrc).1 hzS).2
      refine ⟨(e z).1, ?_, ?_⟩
      · change ((e z).1, (0 : ℝ)) ∈ e.target; rw [← hz2, Prod.mk.eta]; exact e.map_source hzsrc
      · change e.symm ((e z).1, 0) = z; rw [← hz2, Prod.mk.eta, e.left_inv hzsrc]
    · rintro ⟨u, huW, rfl⟩
      have hsrc' : φ u ∈ e.source := e.map_target huW
      refine ⟨(hslice.mem_iff hsrc').2 ?_, hsrc'⟩
      change e (e.symm (u, 0)) ∈ Set.univ ×ˢ ({0} : Set ℝ)
      rw [e.right_inv huW]; exact ⟨mem_univ u, rfl⟩
  exact ⟨φ, u₀, hn, W, e.source, ψ, hW_open, hu₀W, e.open_source, hxsrc, hφ_cd, hψ_cd, hφ0, hinj,
    hSO, hleft⟩

/-- If `IsRegularDefiningFunction S U F` and `x ∈ S ∩ U`, `S` admits `IsLocalC2ParamAt` at `x`. -/
theorem IsRegularDefiningFunction.exists_isLocalC2ParamAt {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    ∃ (φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
      (u₀ : EuclideanSpace ℝ (Fin (n - 1))), IsLocalC2ParamAt S x φ u₀ := by
  have hn : 1 ≤ n := hF.one_le_dim hx
  have hF_SU : IsRegularDefiningFunction (S ∩ U) U F := by
    refine ⟨hF.isOpen, hF.contDiffOn, ?_, ?_⟩ <;> rw [inter_assoc, inter_self]
    · exact hF.inter_eq
    · exact hF.2.2.2
  have hSU := isEmbeddedC2Hypersurface_of_global_regularDefiningFunction hn inter_subset_right hF_SU
  obtain ⟨φ, u₀, hn', W, O, ψ, hW, hu₀W, hO, hxO, hφW, hψO, hφ0, hinj, hSO, hleft⟩ :=
    hSU.exists_isLocalC2ParamAt hx
  refine ⟨φ, u₀, hn', W, U ∩ O, ψ, hW, hu₀W, hF.isOpen.inter hO, ⟨hx.2, hxO⟩,
    hφW, hψO.mono inter_subset_right, hφ0, hinj, ?_, hleft⟩
  rw [← inter_assoc, hSO]

private theorem exists_transition_of_isLocalC2ParamAt {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin (n - 1))}
    (h₁ : IsLocalC2ParamAt S x φ₁ u₁) (h₂ : IsLocalC2ParamAt S x φ₂ u₂) :
    ∃ χ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)),
      χ u₁ = u₂ ∧ ContDiffAt ℝ 2 χ u₁ ∧ Function.Surjective (fderiv ℝ χ u₁) ∧
      φ₁ =ᶠ[𝓝 u₁] φ₂ ∘ χ := by
  have hxS : x ∈ S := h₁.mem
  obtain ⟨-, W₁, O₁, ψ₁, hW₁, hu₁W, hO₁, hxO₁, hφ₁W, hψ₁O, hφ₁0, -, hSO₁, hleft₁⟩ := h₁
  obtain ⟨-, W₂, O₂, ψ₂, hW₂, hu₂W, hO₂, hxO₂, hφ₂W, hψ₂O, hφ₂0, -, hSO₂, hleft₂⟩ := h₂
  let χ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := ψ₂ ∘ φ₁
  let χ' : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := ψ₁ ∘ φ₂
  have hφ₁_cont : ContinuousAt φ₁ u₁ := (hφ₁W.contDiffAt (hW₁.mem_nhds hu₁W)).continuousAt
  have hev₁_O₂ : ∀ᶠ u in 𝓝 u₁, u ∈ W₁ ∧ φ₁ u ∈ O₂ :=
    Filter.eventually_and.2 ⟨hW₁.mem_nhds hu₁W,
      hφ₁_cont.preimage_mem_nhds (hO₂.mem_nhds (hφ₁0 ▸ hxO₂))⟩
  have hχ_eq : χ u₁ = u₂ := by
    obtain ⟨w, hwW₂, hw_eq⟩ : x ∈ φ₂ '' W₂ := hSO₂ ▸ ⟨hxS, hxO₂⟩
    have hw_u₂ : w = u₂ := by
      have h1 := congrArg ψ₂ hw_eq; have h2 := congrArg ψ₂ hφ₂0
      rw [hleft₂ w hwW₂] at h1; rw [hleft₂ u₂ hu₂W] at h2; exact h1.trans h2.symm
    subst hw_u₂; change ψ₂ (φ₁ u₁) = w; rw [hφ₁0, ← hw_eq, hleft₂ w hwW₂]
  have hχ_cd : ContDiffAt ℝ 2 χ u₁ :=
    (hψ₂O.contDiffAt (hO₂.mem_nhds (hφ₁0 ▸ hxO₂))).comp u₁ (hφ₁W.contDiffAt (hW₁.mem_nhds hu₁W))
  have hχ'_cd : ContDiffAt ℝ 2 χ' u₂ :=
    (hψ₁O.contDiffAt (hO₁.mem_nhds (hφ₂0 ▸ hxO₁))).comp u₂ (hφ₂W.contDiffAt (hW₂.mem_nhds hu₂W))
  have hcomp_eq : φ₁ =ᶠ[𝓝 u₁] φ₂ ∘ χ := by
    filter_upwards [hev₁_O₂] with u ⟨huW₁, hφuO₂⟩
    have hφu_img : φ₁ u ∈ φ₁ '' W₁ := mem_image_of_mem φ₁ huW₁; rw [← hSO₁] at hφu_img
    obtain ⟨v, hvW₂, hv_eq⟩ : φ₁ u ∈ φ₂ '' W₂ := hSO₂ ▸ ⟨hφu_img.1, hφuO₂⟩
    change φ₁ u = φ₂ (ψ₂ (φ₁ u)); rw [← hv_eq, hleft₂ v hvW₂]
  have hleft_χ : χ' ∘ χ =ᶠ[𝓝 u₁] fun u ↦ u := by
    filter_upwards [hW₁.mem_nhds hu₁W, hcomp_eq] with u huW₁ hu_eq
    have hu_eq' : φ₁ u = φ₂ (χ u) := hu_eq
    change ψ₁ (φ₂ (χ u)) = u; rw [← hu_eq', hleft₁ u huW₁]
  have hsurj : Function.Surjective (fderiv ℝ χ u₁) := by
    have hχ_diff : DifferentiableAt ℝ χ u₁ := hχ_cd.differentiableAt (by norm_num)
    have hχ'_diff : DifferentiableAt ℝ χ' (χ u₁) := by
      rw [hχ_eq]; exact hχ'_cd.differentiableAt (by norm_num)
    have hid : (fderiv ℝ χ' (χ u₁)).comp (fderiv ℝ χ u₁) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp u₁ hχ'_diff hχ_diff, hleft_χ.fderiv_eq, fderiv_fun_id]
    have hinj_χ : Function.Injective (fderiv ℝ χ u₁) := fun _ _ hab ↦ by
      simpa [← ContinuousLinearMap.comp_apply, hid] using congrArg (fderiv ℝ χ' (χ u₁)) hab
    exact LinearMap.injective_iff_surjective.1 hinj_χ
  exact ⟨χ, hχ_eq, hχ_cd, hsurj, hcomp_eq⟩

/-- For any `IsLocalC2ParamAt S x φ u₀`, `(fderiv ℝ φ u₀).range = hypersurfaceTangentSpace S x`. -/
theorem IsLocalC2ParamAt.range_fderiv_eq_hypersurfaceTangentSpace {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    (fderiv ℝ φ u₀).range = hypersurfaceTangentSpace S x := by
  have hφ_diff : DifferentiableAt ℝ φ u₀ := hφ.contDiffAt.differentiableAt (by norm_num)
  have hle : (fderiv ℝ φ u₀).range ≤ hypersurfaceTangentSpace S x := by
    rintro _ ⟨v, rfl⟩
    rw [hypersurfaceTangentSpace_eq_span_tangentConeAt]; apply Submodule.subset_span
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φ (u₀ + t • v)
    have hγ0 : γ 0 = x := by simp [γ, hφ.apply_eq]
    have hγ_deriv : HasDerivAt γ (fderiv ℝ φ u₀ v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ u₀ + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add u₀
      have h2 : HasFDerivAt φ (fderiv ℝ φ u₀) (u₀ + (0 : ℝ) • v) := by
        simpa using hφ_diff.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := by
      have hcont : ContinuousAt (fun t : ℝ ↦ u₀ + t • v) 0 := by fun_prop
      have h0 : (fun t : ℝ ↦ u₀ + t • v) 0 = u₀ := by simp
      exact hcont.eventually (h0 ▸ hφ.eventually_mem)
    rw [← hγ0]; exact hγ_deriv.mem_tangentConeAt hγ_mem
  refine le_antisymm hle ?_
  rw [hypersurfaceTangentSpace_eq_span_tangentConeAt, Submodule.span_le]
  obtain ⟨-, W, O, ψ, _, hu₀W, hO, hxO, _, hψO, hφ0, -, hSO, hleft⟩ := hφ
  rw [← tangentConeAt_inter_nhds (hO.mem_nhds hxO)]
  intro z hz
  have hψ_diff : DifferentiableAt ℝ ψ x :=
    (hψO.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by norm_num)
  refine ⟨fderiv ℝ ψ x z, ?_⟩
  obtain ⟨ι, l, hl, c, d, hd0, hdSO, hcd⟩ := exists_fun_of_mem_tangentConeAt hz
  have hψx : ψ x = u₀ := by rw [← hφ0, hleft u₀ hu₀W]
  have hd_eq : ∀ᶠ m in l, φ (ψ (x + d m)) = x + d m := by
    filter_upwards [hdSO] with m hm
    obtain ⟨u, huW, hu_eq⟩ : x + d m ∈ φ '' W := hSO ▸ hm; rw [← hu_eq, hleft u huW]
  have hcd_ψ : Tendsto (fun m ↦ c m • (ψ (x + d m) - u₀)) l (𝓝 (fderiv ℝ ψ x z)) := by
    simpa only [hψx] using hψ_diff.hasFDerivAt.hasFDerivWithinAt.lim hd0
      (Eventually.of_forall fun _ ↦ mem_univ _) hcd
  have hd_ψ0 : Tendsto (fun m ↦ ψ (x + d m) - u₀) l (𝓝 0) := by
    have ht : Tendsto (fun m ↦ ψ (x + d m)) l (𝓝 (ψ x)) :=
      hψ_diff.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hd0)
    rw [hψx] at ht; simpa using ht.sub_const u₀
  have hcd_φ := hφ_diff.hasFDerivAt.hasFDerivWithinAt.lim hd_ψ0
    (Eventually.of_forall fun _ ↦ mem_univ _) hcd_ψ
  have hev_eq : (fun m ↦ c m • (φ (u₀ + (ψ (x + d m) - u₀)) - φ u₀)) =ᶠ[l] fun m ↦ c m • d m := by
    filter_upwards [hd_eq] with m hm; rw [add_sub_cancel, hm, hφ0, add_sub_cancel_left]
  exact tendsto_nhds_unique (hcd_φ.congr' hev_eq) hcd

private noncomputable def chartTangentEquiv {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    EuclideanSpace ℝ (Fin (n - 1)) ≃ₗ[ℝ] hypersurfaceTangentSpace S x :=
  (LinearEquiv.ofInjective (fderiv ℝ φ u₀).toLinearMap hφ.injective_fderiv).trans
    (LinearEquiv.ofEq _ _ hφ.range_fderiv_eq_hypersurfaceTangentSpace)

private theorem fderiv_chartTangentEquiv_symm {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀)
    (u : hypersurfaceTangentSpace S x) :
    fderiv ℝ φ u₀ ((chartTangentEquiv hφ).symm u) = (u : EuclideanSpace ℝ (Fin n)) :=
  congrArg Subtype.val ((chartTangentEquiv hφ).apply_symm_apply u)

/-- Chart-invariance of `TauCeti.secondFundamentalForm` across local `C^2` parametrizations. -/
theorem secondFundamentalForm_chart_invariance {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin (n - 1))}
    (h₁ : IsLocalC2ParamAt S x φ₁ u₁) (h₂ : IsLocalC2ParamAt S x φ₂ u₂)
    {v₁ w₁ v₂ w₂ : EuclideanSpace ℝ (Fin (n - 1))}
    (hv : fderiv ℝ φ₁ u₁ v₁ = fderiv ℝ φ₂ u₂ v₂)
    (hw : fderiv ℝ φ₁ u₁ w₁ = fderiv ℝ φ₂ u₂ w₂) :
    TauCeti.secondFundamentalForm ℝ φ₁ u₁ v₁ w₁ =
      TauCeti.secondFundamentalForm ℝ φ₂ u₂ v₂ w₂ := by
  obtain ⟨χ, hχ_eq, hχ_cd, hsurj, hcomp_eq⟩ := exists_transition_of_isLocalC2ParamAt h₁ h₂
  have hrange : (fderiv ℝ φ₁ u₁).range = (fderiv ℝ (φ₂ ∘ χ) u₁).range := by rw [hcomp_eq.fderiv_eq]
  have hf1 : fderiv ℝ φ₁ =ᶠ[𝓝 u₁] fderiv ℝ (φ₂ ∘ χ) :=
    hcomp_eq.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
  have hf2 : fderiv ℝ (fderiv ℝ φ₁) u₁ = fderiv ℝ (fderiv ℝ (φ₂ ∘ χ)) u₁ := hf1.fderiv_eq
  have hII_congr : TauCeti.secondFundamentalForm ℝ φ₁ u₁ v₁ w₁ =
      TauCeti.secondFundamentalForm ℝ (φ₂ ∘ χ) u₁ v₁ w₁ := by
    rw [TauCeti.secondFundamentalForm_apply, TauCeti.secondFundamentalForm_apply, hf2]
    simp only [hrange]
  have hφ₂_cd : ContDiffAt ℝ 2 φ₂ (χ u₁) := by rw [hχ_eq]; exact h₂.contDiffAt
  have hchain := hφ₂_cd.secondFundamentalForm_comp hχ_cd hsurj v₁ w₁
  have hdf : fderiv ℝ φ₁ u₁ = (fderiv ℝ φ₂ (χ u₁)).comp (fderiv ℝ χ u₁) := by
    rw [hcomp_eq.fderiv_eq]
    exact fderiv_comp u₁ (hφ₂_cd.differentiableAt (by norm_num))
      (hχ_cd.differentiableAt (by norm_num))
  have hv_χ : fderiv ℝ χ u₁ v₁ = v₂ := by
    apply h₂.injective_fderiv; have h := DFunLike.congr_fun hdf v₁
    rw [ContinuousLinearMap.comp_apply, hχ_eq, hv] at h; exact h.symm
  have hw_χ : fderiv ℝ χ u₁ w₁ = w₂ := by
    apply h₂.injective_fderiv; have h := DFunLike.congr_fun hdf w₁
    rw [ContinuousLinearMap.comp_apply, hχ_eq, hw] at h; exact h.symm
  rw [hII_congr, hchain, hχ_eq, hv_χ, hw_χ]

private noncomputable def paramSecondFundamentalFormBilin {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    hypersurfaceTangentSpace S x →ₗ[ℝ] hypersurfaceTangentSpace S x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ TauCeti.secondFundamentalForm ℝ φ u₀
      ((chartTangentEquiv hφ).symm u) ((chartTangentEquiv hφ).symm v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The intrinsic vector-valued second fundamental form `II_x : T_x S →ₗ[ℝ] T_x S →ₗ[ℝ] ℝ^n` of a
subset `S ⊆ ℝ^n` at `x`, agreeing with `TauCeti.secondFundamentalForm` in every local `C^2`
parametrization around `x` (`0` when none exists). -/
def secondFundamentalFormVec {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    hypersurfaceTangentSpace S x →ₗ[ℝ] hypersurfaceTangentSpace S x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ φ u₀, IsLocalC2ParamAt S x φ u₀ then
    paramSecondFundamentalFormBilin h.choose_spec.choose_spec
  else 0

/-- Evaluation of `secondFundamentalFormVec` in any local `C^2` parametrization. -/
theorem secondFundamentalFormVec_eq_of_isLocalC2ParamAt {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀)
    {v w : EuclideanSpace ℝ (Fin (n - 1))} {u₁ u₂ : hypersurfaceTangentSpace S x}
    (hu₁ : (u₁ : EuclideanSpace ℝ (Fin n)) = fderiv ℝ φ u₀ v)
    (hu₂ : (u₂ : EuclideanSpace ℝ (Fin n)) = fderiv ℝ φ u₀ w) :
    secondFundamentalFormVec S x u₁ u₂ = TauCeti.secondFundamentalForm ℝ φ u₀ v w := by
  classical
  have hex : ∃ φ' u₀', IsLocalC2ParamAt S x φ' u₀' := ⟨φ, u₀, hφ⟩
  rw [secondFundamentalFormVec, dite_eq_left hex]
  simp only [paramSecondFundamentalFormBilin, LinearMap.mk₂_apply]
  refine secondFundamentalForm_chart_invariance hex.choose_spec.choose_spec hφ ?_ ?_
  · rw [fderiv_chartTangentEquiv_symm, hu₁]
  · rw [fderiv_chartTangentEquiv_symm, hu₂]

/-- Direct evaluation of `secondFundamentalFormVec` along `fderiv ℝ φ u₀`. -/
theorem secondFundamentalFormVec_fderiv_apply {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀)
    (v w : EuclideanSpace ℝ (Fin (n - 1))) :
    secondFundamentalFormVec S x
      ⟨fderiv ℝ φ u₀ v, hφ.range_fderiv_eq_hypersurfaceTangentSpace ▸ LinearMap.mem_range_self _ v⟩
      ⟨fderiv ℝ φ u₀ w, hφ.range_fderiv_eq_hypersurfaceTangentSpace ▸ LinearMap.mem_range_self _ w⟩
        = TauCeti.secondFundamentalForm ℝ φ u₀ v w :=
  secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ rfl rfl

/-- `secondFundamentalFormVec` takes values in `(hypersurfaceTangentSpace S x)ᗮ`. -/
@[simp, grind =]
theorem secondFundamentalFormVec_mem_orthogonal {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormVec S x u v ∈ (hypersurfaceTangentSpace S x)ᗮ := by
  classical
  by_cases h : ∃ φ u₀, IsLocalC2ParamAt S x φ u₀
  · let hφ := h.choose_spec.choose_spec
    let v' := (chartTangentEquiv hφ).symm u; let w' := (chartTangentEquiv hφ).symm v
    have heq := secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ
      (fderiv_chartTangentEquiv_symm hφ u).symm (fderiv_chartTangentEquiv_symm hφ v).symm
    change secondFundamentalFormVec S x u v ∈ (hypersurfaceTangentSpace S x)ᗮ; rw [heq]
    have hmem : TauCeti.secondFundamentalForm ℝ h.choose h.choose_spec.choose v' w' ∈
        (fderiv ℝ h.choose h.choose_spec.choose).rangeᗮ :=
      TauCeti.secondFundamentalForm_apply_mem_orthogonal _ _ _ _
    rwa [hφ.range_fderiv_eq_hypersurfaceTangentSpace] at hmem
  · rw [secondFundamentalFormVec, dite_eq_right_iff.mpr fun hex ↦ absurd hex h]; simp

/-- Symmetry of `secondFundamentalFormVec`. -/
theorem secondFundamentalFormVec_symm {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormVec S x u v = secondFundamentalFormVec S x v u := by
  classical
  by_cases h : ∃ φ u₀, IsLocalC2ParamAt S x φ u₀
  · let hφ := h.choose_spec.choose_spec
    rw [secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ
        (fderiv_chartTangentEquiv_symm hφ u).symm (fderiv_chartTangentEquiv_symm hφ v).symm,
      secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ
        (fderiv_chartTangentEquiv_symm hφ v).symm (fderiv_chartTangentEquiv_symm hφ u).symm]
    exact hφ.contDiffAt.secondFundamentalForm_apply_comm _ _
  · rw [secondFundamentalFormVec, dite_eq_right_iff.mpr fun hex ↦ absurd hex h]; simp

/-- Open-neighborhood invariance of `secondFundamentalFormVec` along tangent transport. -/
theorem secondFundamentalFormVec_inter_isOpen {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S) (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hxS : x ∈ S) (hxU : x ∈ U)
    {u₁ u₂ : hypersurfaceTangentSpace (S ∩ U) x} {v₁ v₂ : hypersurfaceTangentSpace S x}
    (h₁ : (u₁ : EuclideanSpace ℝ (Fin n)) = v₁) (h₂ : (u₂ : EuclideanSpace ℝ (Fin n)) = v₂) :
    secondFundamentalFormVec (S ∩ U) x u₁ u₂ = secondFundamentalFormVec S x v₁ v₂ := by
  obtain ⟨φ, u₀, hφ⟩ := (hS.inter_isOpen hU).exists_isLocalC2ParamAt ⟨hxS, hxU⟩
  have hφS : IsLocalC2ParamAt S x φ u₀ := by
    obtain ⟨hn, W, O, ψ, hW, hu₀W, hO, hxO, hφW, hψO, hφ0, hinj, hSO, hleft⟩ := hφ
    refine ⟨hn, W, U ∩ O, ψ, hW, hu₀W, hU.inter hO, ⟨hxU, hxO⟩, hφW,
      hψO.mono inter_subset_right, hφ0, hinj, ?_, hleft⟩
    rw [← inter_assoc, hSO]
  have hw₁ := (fderiv_chartTangentEquiv_symm hφ u₁).symm
  have hw₂ := (fderiv_chartTangentEquiv_symm hφ u₂).symm
  rw [secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ hw₁ hw₂,
    secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφS (h₁.symm.trans hw₁) (h₂.symm.trans hw₂)]

/-- The scalar second fundamental form `II_ν(u, v) = ⟪II_x(u, v), ν⟫` of `S` at `x` with respect
to an ambient normal direction `ν`. -/
def secondFundamentalFormScalar {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n)) :
    hypersurfaceTangentSpace S x →ₗ[ℝ] hypersurfaceTangentSpace S x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪secondFundamentalFormVec S x u v, ν⟫)
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])

theorem secondFundamentalFormScalar_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormScalar S x ν u v = ⟪secondFundamentalFormVec S x u v, ν⟫ := by rfl

@[simp, grind =]
theorem secondFundamentalFormScalar_apply {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormScalar S x ν u v = ⟪secondFundamentalFormVec S x u v, ν⟫ := by rfl

theorem secondFundamentalFormScalar_neg_normal {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormScalar S x (-ν) u v = -secondFundamentalFormScalar S x ν u v := by simp

/-- Symmetry of `secondFundamentalFormScalar`. -/
theorem secondFundamentalFormScalar_symm {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormScalar S x ν u v = secondFundamentalFormScalar S x ν v u := by
  rw [secondFundamentalFormScalar_def, secondFundamentalFormScalar_def,
    secondFundamentalFormVec_symm]

/-- The intrinsic mean-curvature vector `H_x = (n - 1)⁻¹ ∑_α II_x(E_α, E_α)` of `S` at `x`. -/
def meanCurvatureVec {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((n - 1 : ℝ))⁻¹ •
    ∑ α, secondFundamentalFormVec S x
      (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α)
      (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α)

theorem meanCurvatureVec_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    meanCurvatureVec S x =
      ((n - 1 : ℝ))⁻¹ •
        ∑ α, secondFundamentalFormVec S x
          (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α)
          (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α) := by rfl

/-- `meanCurvatureVec S x` lies in `(hypersurfaceTangentSpace S x)ᗮ`. -/
@[simp, grind =]
theorem meanCurvatureVec_mem_orthogonal {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    meanCurvatureVec S x ∈ (hypersurfaceTangentSpace S x)ᗮ := by
  rw [meanCurvatureVec_def]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun _ _ ↦ secondFundamentalFormVec_mem_orthogonal S x _ _)

/-- Orthonormal-basis independence of the trace `∑_α II_x(b_α, b_α)`. -/
theorem sum_secondFundamentalFormVec_orthonormalBasis {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (hypersurfaceTangentSpace S x)) :
    (∑ α, secondFundamentalFormVec S x (b α) (b α)) =
      ∑ α, secondFundamentalFormVec S x
        (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α)
        (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α) := by
  refine ext_inner_left ℝ fun ν ↦ ?_
  rw [inner_sum, inner_sum]
  let B : LinearMap.BilinForm ℝ (hypersurfaceTangentSpace S x) :=
    (secondFundamentalFormVec S x).compr₂ (innerₗ (EuclideanSpace ℝ (Fin n)) ν)
  exact (TauCeti.bilinFormTrace_eq_sum B b).symm.trans
    (TauCeti.bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x)))

/-- For `2 ≤ n` and any orthonormal basis `b` of `T_x S`, `(n - 1) • H_x = ∑_α II_x(b_α, b_α)`. -/
theorem smul_meanCurvatureVec_eq_sum {n : ℕ} (hn : 2 ≤ n)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (hypersurfaceTangentSpace S x)) :
    (n - 1 : ℝ) • meanCurvatureVec S x = ∑ α, secondFundamentalFormVec S x (b α) (b α) := by
  have hn1 : (n - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  rw [meanCurvatureVec_def, smul_inv_smul₀ hn1,
    ← sum_secondFundamentalFormVec_orthonormalBasis S x b]

/-- Agreement of `(n - 1) • meanCurvatureVec S x` with `TauCeti.meanCurvatureVector φ u₀`. -/
theorem smul_meanCurvatureVec_eq_tauCeti_meanCurvatureVector {n : ℕ} (hn : 2 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin (n - 1))} (hφ : IsLocalC2ParamAt S x φ u₀) :
    (n - 1 : ℝ) • meanCurvatureVec S x = TauCeti.meanCurvatureVector φ u₀ := by
  let b := stdOrthonormalBasis ℝ (fderiv ℝ φ u₀).range
  let eqv : (fderiv ℝ φ u₀).range ≃ₗᵢ[ℝ] hypersurfaceTangentSpace S x :=
    LinearIsometryEquiv.ofEq _ _ hφ.range_fderiv_eq_hypersurfaceTangentSpace
  let b' := b.map eqv
  let Llin : EuclideanSpace ℝ (Fin (n - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ φ u₀).toLinearMap
  let e := fun k ↦ (LinearEquiv.ofInjective Llin hφ.injective_fderiv).symm (b k)
  have he (k : Fin (Module.finrank ℝ (fderiv ℝ φ u₀).range)) :
      fderiv ℝ φ u₀ (e k) = (b k : EuclideanSpace ℝ (Fin n)) :=
    LinearEquiv.ofInjective_symm_apply (f := Llin) (h := hφ.injective_fderiv) (b k)
  rw [smul_meanCurvatureVec_eq_sum hn S x b',
    TauCeti.meanCurvatureVector_eq_sum hφ.injective_fderiv b he]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : ((b' k : hypersurfaceTangentSpace S x) : EuclideanSpace ℝ (Fin n)) =
      fderiv ℝ φ u₀ (e k) := by rw [he]; rfl
  exact secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ hbk hbk

/-- Open-neighborhood invariance of `meanCurvatureVec`. -/
theorem meanCurvatureVec_inter_isOpen {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S) (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hxS : x ∈ S) (hxU : x ∈ U) :
    meanCurvatureVec (S ∩ U) x = meanCurvatureVec S x := by
  let b := stdOrthonormalBasis ℝ (hypersurfaceTangentSpace (S ∩ U) x)
  let eqv : hypersurfaceTangentSpace (S ∩ U) x ≃ₗᵢ[ℝ] hypersurfaceTangentSpace S x :=
    LinearIsometryEquiv.ofEq _ _ (hypersurfaceTangentSpace_inter_isOpen S hU hxU)
  rw [meanCurvatureVec_def, meanCurvatureVec_def,
    ← sum_secondFundamentalFormVec_orthonormalBasis S x (b.map eqv)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ secondFundamentalFormVec_inter_isOpen hS hU hxS hxU rfl rfl

/-- **Level-set formula for the vector second fundamental form.** Along `S ∩ U`, for any regular
defining function `F` and tangent vectors `u, v ∈ T_x S`,
`II_x(u, v) = -(\mathrm{Hess}\,F(x)(u, v) / ‖∇F(x)‖^2) • ∇F(x)`. -/
theorem secondFundamentalFormVec_eq_of_isRegularDefiningFunction {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormVec S x u v =
      -(hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) /
        ‖gradient F x‖ ^ 2) • gradient F x := by
  obtain ⟨φ, u₀, hφ⟩ := hF.exists_isLocalC2ParamAt hx
  let v' := (chartTangentEquiv hφ).symm u; let w' := (chartTangentEquiv hφ).symm v
  have hv' := (fderiv_chartTangentEquiv_symm hφ u).symm
  have hw' := (fderiv_chartTangentEquiv_symm hφ v).symm
  have hcomp_zero : F ∘ φ =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
    have hevU : ∀ᶠ z in 𝓝 u₀, φ z ∈ U :=
      hφ.contDiffAt.continuousAt.preimage_mem_nhds (hF.isOpen.mem_nhds (hφ.apply_eq ▸ hx.2))
    filter_upwards [hφ.eventually_mem, hevU] with z hzS hzU using hF.eq_zero_of_mem ⟨hzS, hzU⟩
  have hf2_zero : fderiv ℝ (fderiv ℝ (F ∘ φ)) u₀ v' w' = 0 := by
    have h1 : fderiv ℝ (F ∘ φ) =ᶠ[𝓝 u₀] fun _ ↦ (0 : _ →L[ℝ] ℝ) := by
      filter_upwards [hcomp_zero.eventuallyEq_nhds] with z hz; rw [hz.fderiv_eq]; simp
    rw [h1.fderiv_eq]; simp
  have hF_cd : ContDiffAt ℝ 2 F (φ u₀) := by rw [hφ.apply_eq]; exact hF.contDiffAt hx.2
  have hchain := TauCeti.fderiv_fderiv_comp_apply hF_cd hφ.contDiffAt v' w'
  rw [hf2_zero, hφ.apply_eq, ← hv', ← hw', ← hessianBilin_def] at hchain
  have hgrad_orth : gradient F x ∈ (fderiv ℝ φ u₀).rangeᗮ := by
    rw [hφ.range_fderiv_eq_hypersurfaceTangentSpace,
      orthogonal_hypersurfaceTangentSpace_eq_span_gradient hF hx]
    exact Submodule.mem_span_singleton_self _
  have hII_inner : ⟪gradient F x, secondFundamentalFormVec S x u v⟫ =
      -hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) := by
    rw [secondFundamentalFormVec_eq_of_isLocalC2ParamAt hφ hv' hw',
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hgrad_orth, inner_gradient_left]
    linarith
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <| by
    rw [← orthogonal_hypersurfaceTangentSpace_eq_span_gradient hF hx]
    exact secondFundamentalFormVec_mem_orthogonal S x u v
  have hnorm_ne : ‖gradient F x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hF.gradient_ne_zero hx))
  have hc_val : c =
      -(hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) /
        ‖gradient F x‖ ^ 2) := by
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at hII_inner
    rw [← neg_div]; exact eq_div_of_mul_eq hnorm_ne hII_inner
  rw [← hc, hc_val]

/-- Scalar second fundamental form with respect to `ν = -(‖∇F‖⁻¹ • ∇F)` (Eq. (2.2)):
`II_ν(u, v) = \mathrm{Hess}\,F(x)(u, v) / ‖∇F(x)‖`. -/
theorem secondFundamentalFormScalar_neg_unitNormal_eq {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormScalar S x (-(‖gradient F x‖⁻¹ • gradient F x)) u v =
      hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) /
        ‖gradient F x‖ := by
  have hnorm : ‖gradient F x‖ ≠ 0 := norm_ne_zero_iff.mpr (hF.gradient_ne_zero hx)
  rw [secondFundamentalFormScalar_def,
    secondFundamentalFormVec_eq_of_isRegularDefiningFunction hF hx,
    real_inner_smul_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hnorm]

/-- Scalar second fundamental form with respect to `ν = ‖∇F‖⁻¹ • ∇F`. -/
theorem secondFundamentalFormScalar_unitNormal_eq {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (u v : hypersurfaceTangentSpace S x) :
    secondFundamentalFormScalar S x (‖gradient F x‖⁻¹ • gradient F x) u v =
      -(hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) /
        ‖gradient F x‖) := by
  have h := secondFundamentalFormScalar_neg_unitNormal_eq hF hx u v
  rw [secondFundamentalFormScalar_neg_normal] at h; linarith

/-- Along `S ∩ U`, `secondFundamentalFormVec S x = 0` iff `hessianBilin F x` vanishes on `T_x S`. -/
theorem secondFundamentalFormVec_eq_zero_iff_hessianBilin_eq_zero {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    secondFundamentalFormVec S x = 0 ↔
      ∀ u v : hypersurfaceTangentSpace S x,
        hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) = 0 := by
  have hg : gradient F x ≠ 0 := hF.gradient_ne_zero hx
  have hnorm : ‖gradient F x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  constructor
  · intro h0 u v
    have huv : secondFundamentalFormVec S x u v = 0 := by simp [h0]
    rw [secondFundamentalFormVec_eq_of_isRegularDefiningFunction hF hx, smul_eq_zero] at huv
    rcases huv with hscalar | hgrad
    · rw [neg_eq_zero, div_eq_zero_iff] at hscalar; exact hscalar.resolve_right hnorm
    · exact absurd hgrad hg
  · intro h0; ext u v
    simp [secondFundamentalFormVec_eq_of_isRegularDefiningFunction hF hx, h0 u v]

private theorem sum_hessianBilin_tangent_orthonormalBasis {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    (∑ α, hessianBilin F x
      (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α : EuclideanSpace ℝ (Fin n))
      (stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x) α : EuclideanSpace ℝ (Fin n))) =
      laplacian F x - hessianBilin F x (gradient F x) (gradient F x) / ‖gradient F x‖ ^ 2 := by
  let T := hypersurfaceTangentSpace S x
  let bT := stdOrthonormalBasis ℝ T
  let ν : EuclideanSpace ℝ (Fin n) := ‖gradient F x‖⁻¹ • gradient F x
  have hg : gradient F x ≠ 0 := hF.gradient_ne_zero hx
  have hnorm : ‖gradient F x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
  have hν_orth : ν ∈ Tᗮ := by
    change ν ∈ (hypersurfaceTangentSpace S x)ᗮ
    rw [orthogonal_hypersurfaceTangentSpace_eq_span_gradient hF hx]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hdecomp (w : EuclideanSpace ℝ (Fin n)) :
      w = (∑ α, ⟪(bT α : EuclideanSpace ℝ (Fin n)), w⟫ • (bT α : EuclideanSpace ℝ (Fin n))) +
        ⟪ν, w⟫ • ν := by
    have hprojT : (T.starProjection w : EuclideanSpace ℝ (Fin n)) =
        ∑ α, ⟪(bT α : EuclideanSpace ℝ (Fin n)), w⟫ • (bT α : EuclideanSpace ℝ (Fin n)) := by
      let pw : T := ⟨T.starProjection w, Submodule.starProjection_apply_mem T w⟩
      have hval := congrArg (Subtype.val : T → EuclideanSpace ℝ (Fin n)) (bT.sum_repr pw).symm
      rw [Submodule.coe_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
      rw [Submodule.coe_smul_of_tower, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
      change ⟪(bT α : EuclideanSpace ℝ (Fin n)), T.starProjection w⟫ • _ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (bT α).2]
    have hprojN : (Tᗮ.starProjection w : EuclideanSpace ℝ (Fin n)) = ⟪ν, w⟫ • ν := by
      have hmem : (Tᗮ.starProjection w : EuclideanSpace ℝ (Fin n)) ∈ ℝ ∙ gradient F x := by
        rw [← orthogonal_hypersurfaceTangentSpace_eq_span_gradient hF hx]
        exact Submodule.starProjection_apply_mem Tᗮ w
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      have hc' : (Tᗮ.starProjection w : EuclideanSpace ℝ (Fin n)) =
          (c * ‖gradient F x‖) • ν := by
        rw [← hc, show ν = ‖gradient F x‖⁻¹ • gradient F x from rfl, smul_smul, mul_assoc,
          mul_inv_cancel₀ hnorm, mul_one]
      have hin : ⟪ν, w⟫ = c * ‖gradient F x‖ := by
        have h1 : ⟪ν, (Tᗮ.starProjection w : EuclideanSpace ℝ (Fin n))⟫ = ⟪ν, w⟫ := by
          rw [← Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr hν_orth]
        rw [← h1, hc', real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
      rw [hc', hin]
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := T) w
    rw [hprojT, hprojN] at hsum; exact hsum.symm
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hdelta (i j : Fin n) :
      (∑ α, (bT α : EuclideanSpace ℝ (Fin n)) i * (bT α : EuclideanSpace ℝ (Fin n)) j) +
        ν i * ν j = if i = j then 1 else 0 := by
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, e j⟫) (hdecomp (e i))
    have hsingle_ij : ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := by
      simpa [e] using orthonormal_iff_ite.1 EuclideanSpace.orthonormal_single i j
    rw [hsingle_ij, inner_add_left, sum_inner, real_inner_smul_left] at hi
    have hlhs : (∑ α, ⟪⟪(bT α : EuclideanSpace ℝ (Fin n)), e i⟫ •
        (bT α : EuclideanSpace ℝ (Fin n)), e j⟫) + ⟪ν, e i⟫ * ⟪ν, e j⟫ =
        (∑ α, (bT α : EuclideanSpace ℝ (Fin n)) i * (bT α : EuclideanSpace ℝ (Fin n)) j) +
          ν i * ν j := by
      congr 1
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [real_inner_smul_left]; simp [e, EuclideanSpace.inner_single_right]
      · simp [e, EuclideanSpace.inner_single_right]
    exact hlhs.symm.trans hi.symm
  have hlap : laplacian F x =
      (∑ α, hessianBilin F x (bT α) (bT α)) + hessianBilin F x ν ν := by
    rw [laplacian_def]
    have hterm_T : (∑ α, hessianBilin F x (bT α) (bT α)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (∑ α, (bT α : EuclideanSpace ℝ (Fin n)) i * (bT α : EuclideanSpace ℝ (Fin n)) j) *
            coordHessian F i j x := by
      simp_rw [hessianBilin_apply_eq_sum_coordHessian, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hterm_T, hessianBilin_apply_eq_sum_coordHessian F x ν ν, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
    rw [← Finset.sum_add_distrib]
    have hsum_ij : (∑ j : Fin n,
        ((∑ α, (bT α : EuclideanSpace ℝ (Fin n)) i * (bT α : EuclideanSpace ℝ (Fin n)) j) *
          coordHessian F i j x + ν i * ν j * coordHessian F i j x)) =
        ∑ j : Fin n, (if i = j then 1 else 0) * coordHessian F i j x :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, hdelta i j]
    rw [hsum_ij]; simp
  have hν_hess : hessianBilin F x ν ν =
      hessianBilin F x (gradient F x) (gradient F x) / ‖gradient F x‖ ^ 2 := by
    simp only [ν, map_smul, smul_apply, smul_eq_mul]; field_simp [hnorm]
  linarith

/-- **Level-set formula for the mean-curvature vector.** Along `S ∩ U`, for any regular defining
function `F` (`2 ≤ n`),
`(n - 1) • meanCurvatureVec S x = -(levelSetMinOp F x / ‖∇F(x)‖^4) • ∇F(x)`. -/
theorem meanCurvatureVec_eq_of_isRegularDefiningFunction {n : ℕ} (hn : 2 ≤ n)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    (n - 1 : ℝ) • meanCurvatureVec S x =
      -(levelSetMinOp F x / ‖gradient F x‖ ^ 4) • gradient F x := by
  let bT := stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S x)
  rw [smul_meanCurvatureVec_eq_sum hn S x bT]
  have hsum : (∑ α, secondFundamentalFormVec S x (bT α) (bT α)) =
      -(∑ α, hessianBilin F x (bT α) (bT α) / ‖gradient F x‖ ^ 2) • gradient F x := by
    simp_rw [secondFundamentalFormVec_eq_of_isRegularDefiningFunction hF hx, neg_smul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_smul]
  rw [hsum, ← Finset.sum_div, sum_hessianBilin_tangent_orthonormalBasis hF hx, levelSetMinOp_def]
  congr 1
  have hnorm : ‖gradient F x‖ ≠ 0 := norm_ne_zero_iff.mpr (hF.gradient_ne_zero hx)
  field_simp [hnorm]

/-- Scalar mean-curvature identity along a regular defining function (`2 ≤ n`), matching Eq. (2.3):
`(n - 1) * ⟪meanCurvatureVec S x, -(‖∇F(x)‖⁻¹ • ∇F(x))⟫ = levelSetMinOp F x / ‖∇F(x)‖^3`. -/
theorem scalar_meanCurvature_neg_unitNormal_eq {n : ℕ} (hn : 2 ≤ n)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    (n - 1 : ℝ) * ⟪meanCurvatureVec S x, -(‖gradient F x‖⁻¹ • gradient F x)⟫ =
      levelSetMinOp F x / ‖gradient F x‖ ^ 3 := by
  have hnorm : ‖gradient F x‖ ≠ 0 := norm_ne_zero_iff.mpr (hF.gradient_ne_zero hx)
  rw [← real_inner_smul_left, meanCurvatureVec_eq_of_isRegularDefiningFunction hn hF hx,
    real_inner_smul_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hnorm]

/-- Pointwise vanishing characterization: for `2 ≤ n` and `x ∈ S ∩ U` on a regular level locus,
`meanCurvatureVec S x = 0 ↔ levelSetMinOp F x = 0`. -/
theorem meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) :
    meanCurvatureVec S x = 0 ↔ levelSetMinOp F x = 0 := by
  have hn1 : (n - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hg : gradient F x ≠ 0 := hF.gradient_ne_zero hx
  have hnorm4 : ‖gradient F x‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hg)
  have hvec := meanCurvatureVec_eq_of_isRegularDefiningFunction hn hF hx
  constructor
  · intro h0
    rw [h0, smul_zero, eq_comm, smul_eq_zero] at hvec
    rcases hvec with hdiv | hgrad
    · rw [neg_eq_zero, div_eq_zero_iff] at hdiv; exact hdiv.resolve_right hnorm4
    · exact absurd hgrad hg
  · intro h0
    have hsmul : (n - 1 : ℝ) • meanCurvatureVec S x = 0 := by
      rw [hvec, h0, zero_div, neg_zero, zero_smul]
    exact (smul_eq_zero.1 hsmul).resolve_left hn1

/-- An embedded `C^2` hypersurface `S ⊆ ℝ^n` (`2 ≤ n`) is **Euclidean minimal** if its
mean-curvature vector vanishes identically along `S`. -/
def IsEuclideanMinimal {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  2 ≤ n ∧ IsEmbeddedC2Hypersurface S ∧ ∀ x ∈ S, meanCurvatureVec S x = 0

theorem isEuclideanMinimal_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsEuclideanMinimal S ↔
      2 ≤ n ∧ IsEmbeddedC2Hypersurface S ∧ ∀ x ∈ S, meanCurvatureVec S x = 0 := by rfl

@[simp, grind =]
theorem isEuclideanMinimal_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsEuclideanMinimal S ↔
      2 ≤ n ∧ IsEmbeddedC2Hypersurface S ∧ ∀ x ∈ S, meanCurvatureVec S x = 0 := by rfl

/-- Scalar-normal equivalence for `IsEuclideanMinimal`: an embedded `C^2` hypersurface (`2 ≤ n`) is
minimal if and only if its scalar mean curvature `⟪meanCurvatureVec S x, ν⟫` vanishes for every
unit normal vector `ν ∈ (T_x S)ᗮ`. -/
theorem isEuclideanMinimal_iff_scalar {n : ℕ} (hn : 2 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S) :
    IsEuclideanMinimal S ↔
      ∀ x ∈ S, ∀ ν ∈ (hypersurfaceTangentSpace S x)ᗮ, ‖ν‖ = 1 →
        ⟪meanCurvatureVec S x, ν⟫ = 0 := by
  rw [isEuclideanMinimal_iff]
  refine ⟨fun ⟨_, _, hH⟩ x hx ν _ _ ↦ by rw [hH x hx, inner_zero_left], fun hscal ↦ ⟨hn, hS, ?_⟩⟩
  intro x hx; by_contra hne
  have hnorm : ‖meanCurvatureVec S x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  let ν : EuclideanSpace ℝ (Fin n) := ‖meanCurvatureVec S x‖⁻¹ • meanCurvatureVec S x
  have hν_mem : ν ∈ (hypersurfaceTangentSpace S x)ᗮ :=
    Submodule.smul_mem _ _ (meanCurvatureVec_mem_orthogonal S x)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
  have h0 := hscal x hx ν hν_mem hν_norm
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h0
  have hpos : 0 < ‖meanCurvatureVec S x‖⁻¹ * ‖meanCurvatureVec S x‖ ^ 2 := by positivity
  linarith

/-- Intersecting a Euclidean minimal hypersurface with an open set preserves minimality. -/
theorem IsEuclideanMinimal.inter_isOpen {n : ℕ} {S U : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsEuclideanMinimal S) (hU : IsOpen U) :
    IsEuclideanMinimal (S ∩ U) := by
  refine ⟨hS.1, hS.2.1.inter_isOpen hU, fun x ⟨hxS, hxU⟩ ↦ ?_⟩
  rw [meanCurvatureVec_inter_isOpen hS.2.1 hU hxS hxU]; exact hS.2.2 x hxS

/-- Local level-set characterization of vanishing mean curvature along `S ∩ U` (`2 ≤ n`). -/
theorem meanCurvatureVec_eq_zero_on_iff_levelSetMinOp_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) :
    (∀ x ∈ S ∩ U, meanCurvatureVec S x = 0) ↔ ∀ x ∈ S ∩ U, levelSetMinOp F x = 0 :=
  forall₂_congr fun _ hx ↦ meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF hx

/-- **Level-set characterization of Euclidean minimality.** A regular `C^2` level hypersurface
`S ⊆ U` (`2 ≤ n`) cut out by a regular defining function `F` on `U` is Euclidean minimal if and
only if `levelSetMinOp F x = 0` for every `x ∈ S`. -/
theorem prop_minop {n : ℕ} (hn : 2 ≤ n) {S U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hSU : S ⊆ U) (hF : IsRegularDefiningFunction S U F) :
    IsEuclideanMinimal S ↔ ∀ x ∈ S, levelSetMinOp F x = 0 := by
  have hS := isEmbeddedC2Hypersurface_of_global_regularDefiningFunction (by omega) hSU hF
  rw [isEuclideanMinimal_iff]
  refine ⟨fun ⟨_, _, hH⟩ x hxS ↦ ?_, fun hM ↦ ⟨hn, hS, fun x hxS ↦ ?_⟩⟩
  · exact (meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF ⟨hxS, hSU hxS⟩).1 (hH x hxS)
  · exact (meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF ⟨hxS, hSU hxS⟩).2 (hM x hxS)

end CurvatureAndMinimality

end Papers.arxiv_2609_00668
end
