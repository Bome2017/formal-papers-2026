module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.HolomorphicSectionalCurvature
public import PaperLib.Geometry.Complex.ProjectiveSpaceCurvature
public import Papers.arxiv_2602_13732.BergmanDimension
public import Papers.arxiv_2602_13732.BergmanInvariants

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Constant Holomorphic Sectional Curvature of the Bergman Metric on $D(a)$

This module formalizes under standard Lean axioms the Bergman Kähler geometry and constant
holomorphic sectional curvature results for the unbounded Reinhardt domains
$D(a) \subset \mathbb{C}^n$ (and their smooth-boundary companions $\Omega(a) \subset \mathbb{C}^n$)
in the parameter band $\frac{2}{n - 1} < a \le \frac{3}{n - 1}$ for $n \ge 2$.

When $\frac{2}{n - 1} < a \le \frac{3}{n - 1}$, the Bergman space $A^2(D(a))$ is spanned by the
degree-at-most-one monomials $\{1, z_1, \dots, z_n\}$ and the diagonal Bergman kernel factors as
$$K_{D(a)}(z, z) = c_0 \left(1 + \sum_{k=1}^n \tilde{c}_k |z_k|^2\right), \qquad
  \tilde{c}_k = \frac{c_k}{c_0} > 0.$$
Consequently, the holomorphic diagonal rescaling $w_k = \sqrt{\tilde{c}_k}\, z_k$ composed with the
standard affine chart $\mathbb{C}^n \hookrightarrow \mathbb{CP}^n$ embeds the open complex
submanifold $D(a) \subset \mathbb{C}^n$ biholomorphically onto an open subset of $\mathbb{CP}^n$,
pulling back the global Fubini--Study Kähler form $\omega_{\mathrm{FS}}$ to the Bergman Kähler form
$\omega_{D(a)} = i \partial \bar{\partial} \log K_{D(a)}(z, z)$ and inducing a local Riemannian
isometry from $(D(a), g_{D(a)})$ into $(\mathbb{CP}^n, g_{\mathrm{FS}})$. Because
$(\mathbb{CP}^n, g_{\mathrm{FS}})$ has constant holomorphic sectional curvature $2$, the Bergman
metric on $D(a)$ has constant holomorphic sectional curvature equal to $2$ everywhere on $D(a)$,
satisfies the Kähler--Einstein identity $\mathrm{Ric} = (n + 1)\, g_{D(a)}$, and has constant scalar
curvature $2 n (n + 1)$.

## Main declarations

* `Papers.arxiv_2602_13732.reinhardtOpen`, `Papers.arxiv_2602_13732.smoothReinhardtOpen`:
  open complex submanifolds $D(a), \Omega(a) \subset \mathbb{C}^n$ (`TopologicalSpace.Opens`).
* `Papers.arxiv_2602_13732.bergmanNormalizedCoeff`, `Papers.arxiv_2602_13732.bergmanDiagScale`,
  `Papers.arxiv_2602_13732.bergmanDiagScaleCLE`,
  `Papers.arxiv_2602_13732.bergmanProjectiveEmbedding`:
  normalized positive ratios $\tilde{c}_k = c_k / c_0$, diagonal $\mathbb{C}$-linear equivalence
  $z_k \mapsto \sqrt{\tilde{c}_k}\, z_k$, and injective holomorphic projective embedding into
  `ℙ ℂ (Fin (n + 1) → ℂ)`.
* `Papers.arxiv_2602_13732.bergmanPotentialSmoothMap`,
  `Papers.arxiv_2602_13732.bergmanKahlerForm`,
  `Papers.arxiv_2602_13732.mpullback_bergmanProjectiveEmbedding_fubiniStudyKahlerForm`,
  `Papers.arxiv_2602_13732.isKahler_bergmanKahlerForm`,
  `Papers.arxiv_2602_13732.bergmanRiemannianMetric`,
  `Papers.arxiv_2602_13732.bergmanRiemannianMetric_inner_eq_two_mul_re_bergmanMetric`,
  `Papers.arxiv_2602_13732.bergmanRiemannianMetric_inner_single_eq_two_mul_re_bergmanTMatrix`:
  smooth Bergman Kähler potential $\log \mathrm{Re}\, K_{D(a)}(z, z)$, Bergman Kähler two-form
  $i \partial \bar{\partial} \log \mathrm{Re}\, K_{D(a)}(z, z)$, Fubini--Study pullback identity,
  Kähler property, induced smooth Riemannian metric, and explicit bridges to
  `Complex.bergmanMetric` and `bergmanTMatrix`.
* `Papers.arxiv_2602_13732.isLocalDiffeomorph_bergmanProjectiveEmbedding`,
  `Papers.arxiv_2602_13732.injective_bergmanProjectiveEmbedding`,
  `Papers.arxiv_2602_13732.isLocalRiemannianIsometry_bergmanProjectiveEmbedding`:
  local biholomorphism, global injectivity, and local Riemannian isometry into Fubini--Study
  $\mathbb{CP}^n$.
* `Papers.arxiv_2602_13732.sectionalCurvature_bergmanRiemannianMetric_J`,
  `Papers.arxiv_2602_13732.holomorphicSectionalCurvature_bergmanRiemannianMetric`,
  `Papers.arxiv_2602_13732.holomorphicSectionalCurvature_withMetric_bergman`,
  `Papers.arxiv_2602_13732.bergmanSpace_and_sectionalCurvature_reinhardtDomain`,
  `Papers.arxiv_2602_13732.ricciTensor_bergmanKahlerForm`,
  `Papers.arxiv_2602_13732.scalarCurvature_bergmanRiemannianMetric`:
  constant holomorphic sectional curvature equal to $2$, combined linear-span and curvature
  theorem, and Kähler--Einstein Ricci and scalar curvature identities on $D(a)$.
* `Papers.arxiv_2602_13732.bergmanSpace_smoothReinhardtDomain_eq_linear_span`,
  `Papers.arxiv_2602_13732.sectionalCurvature_smoothBergmanRiemannianMetric_J`,
  `Papers.arxiv_2602_13732.reinhardtDomain_dim2_witness`,
  `Papers.arxiv_2602_13732.reinhardtDomain_dim3_witness`:
  smooth-boundary companion on $\Omega(a)$ and unconditional concrete witnesses on $D(5/2) \subset
  \mathbb{C}^2$ and $D(5/4) \subset \mathbb{C}^3$.

## Source correspondence

* Section 3 (*Holomorphic sectional curvatures of the Bergman metrics*), Theorem 3.1 (i)--(ii) and
  equations (3.1)--(3.2): `bergmanNormalizedCoeff`, `bergmanDiagScale`,
  `bergmanProjectiveEmbedding`, `bergmanPotentialSmoothMap_eq_log_fsR2`,
  `mpullback_bergmanProjectiveEmbedding_fubiniStudyKahlerForm`,
  `isLocalRiemannianIsometry_bergmanProjectiveEmbedding`,
  `sectionalCurvature_bergmanRiemannianMetric_J`,
  `holomorphicSectionalCurvature_bergmanRiemannianMetric`,
  `bergmanSpace_and_sectionalCurvature_reinhardtDomain`.
* Section 1 and Section 2, Remark 2.2 (i) (smooth-boundary domain $\Omega(a)$ sharing the same
  Bergman-space and curvature properties): `bergmanSpace_smoothReinhardtDomain_eq_linear_span`,
  `sectionalCurvature_smoothBergmanRiemannianMetric_J`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bornology Bundle ContinuousLinearMap CovariantDerivative Finset Function MeasureTheory Metric
open Module Projectivization Set TopologicalSpace Topology VectorField
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix RealInnerProductSpace TauCeti.ComplexManifold

namespace Papers.arxiv_2602_13732

/-! ### Part 1: Levi Form of `realIDelDelBar` and Affine Fubini--Study Potential Identity -/

section RealIDelDelBarLeviBridge

private def openConstVF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (v : E) : Π z : U, TangentSpace 𝓘(ℝ, E) z :=
  fun _ ↦ v

private lemma mpullback_openConstVF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (v : E) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E)
      (fun _ : E ↦ v : Π y : E, TangentSpace 𝓘(ℝ, E) y) = openConstVF (U := U) v := by
  let V : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ v
  funext z
  have hval : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) z =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z).toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val z
  change VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) V z = openConstVF (U := U) v z
  rw [VectorField.mpullback_apply, hval, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
  rfl

private lemma contMDiff_openConstVF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Opens E} (v : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun z : U ↦ (⟨z, openConstVF (U := U) v z⟩ : TangentBundle 𝓘(ℝ, E) U)) := by
  have heq : (fun z : U ↦ (⟨z, openConstVF (U := U) v z⟩ : TangentBundle 𝓘(ℝ, E) U)) =
      fun z : U ↦ (⟨z, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E)
        (fun _ : E ↦ v : Π y : E, TangentSpace 𝓘(ℝ, E) y) z⟩ : TangentBundle 𝓘(ℝ, E) U) := by
    rw [mpullback_openConstVF]
  rw [heq]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := v))).mpullback_vectorField
    (contMDiff_subtype_val.of_le (le_top : (∞ : ℕ∞ω) ≤ ω))
    (fun z ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact ContinuousLinearMap.isInvertible_equiv) (by simp)

private lemma mlieBracket_openConstVF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Opens E} (u v : E) (z : U) :
    mlieBracket 𝓘(ℝ, E) (openConstVF u) (openConstVF v) z = 0 := by
  rw [← mpullback_openConstVF, ← mpullback_openConstVF]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    (f := (Subtype.val : U → E))
    (V := fun _ : E ↦ u) (W := fun _ : E ↦ v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_subtype_val.contMDiffAt (n := ∞) (x := z)) (by simp)
  rw [← h]
  simp only [VectorField.mpullback, mlieBracket_const_model_space, map_zero]

private lemma mvfderiv_comp_subtype_val {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens E} {f : E → F} {z : U}
    (hf : DifferentiableAt ℝ f z.1) (v : TangentSpace 𝓘(ℝ, E) z) :
    mvfderiv 𝓘(ℝ, E) (f ∘ Subtype.val) z v = fderiv ℝ f z.1 v := by
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hf
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) v,
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val]
  have htoe : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z) v = v := by
    let vE : TangentSpace 𝓘(ℝ, E) z.1 := v
    have hs : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z).symm vE = v :=
      TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply z vE
    rw [← hs, ContinuousLinearEquiv.apply_symm_apply]
    exact hs.symm
  exact congrArg (fderiv ℝ f z.1) htoe

/-- On an open subset `U` of a complete complex normed space `E`, if `φ : C^∞(U, ℝ)` agrees with
`f ∘ Subtype.val` where `f : E → ℝ` is `C²` on `U`, then `(realIDelDelBar E φ)` evaluates to twice
the imaginary part of `TauCeti.leviForm f`. -/
private lemma realIDelDelBar_eval₂_eq_two_mul_im_leviForm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {U : Opens E}
    (φ : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, ℝ), ℝ⟯) {f : E → ℝ}
    (hf_eq : ∀ y : U, φ y = f y.1) (hf_c2 : ∀ y : U, ContDiffAt ℝ 2 f y.1)
    (z : U) (u v : E) :
    (TauCeti.realIDelDelBar E φ).eval₂ z u v = 2 * (TauCeti.leviForm f z.1 u v).im := by
  have hU := (contMDiff_openConstVF (U := U) u z).mdifferentiableAt (by simp)
  have hV := (contMDiff_openConstVF (U := U) v z).mdifferentiableAt (by simp)
  let ut : TangentSpace 𝓘(ℝ, E) z := u
  let vt : TangentSpace 𝓘(ℝ, E) z := v
  change (TauCeti.realIDelDelBar E φ).eval₂ z ut vt = _
  rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.coe_realIDelDelBar]
  have h1 := TauCeti.SmoothForm.mextDeriv_apply_one (φ := TauCeti.realHalfDC E φ) hU hV
  rw [mlieBracket_openConstVF] at h1
  have hzero : (TauCeti.realHalfDC E φ).1 z ![0] = 0 := by
    rw [TauCeti.realHalfDC_apply]; dsimp only; rw [map_zero, map_zero, mul_zero]
  have htuple : (![ut, vt] : Fin 2 → TangentSpace 𝓘(ℝ, E) z) =
      ![openConstVF (U := U) u z, openConstVF (U := U) v z] := rfl
  change TauCeti.mextDeriv (TauCeti.realHalfDC E φ).1 z ![ut, vt] = _
  rw [htuple, h1, hzero, sub_zero]
  have hφ_comp : (φ : U → ℝ) = f ∘ Subtype.val := funext hf_eq
  have hfun (w : E) :
      (fun y : U ↦ (TauCeti.realHalfDC E φ).1 y ![openConstVF (U := U) w y]) =
        (-(2⁻¹ : ℝ)) • ((fun x : E ↦ fderiv ℝ f x (Complex.I • w)) ∘ Subtype.val) := by
    funext y
    rw [TauCeti.realHalfDC_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have hJ : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E U y
        (openConstVF (U := U) w y) = openConstVF (U := U) (Complex.I • w) y :=
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := U) y w
    rw [hJ, hφ_comp, mvfderiv_comp_subtype_val ((hf_c2 y).differentiableAt (by norm_num))]
    rfl
  rw [hfun v, hfun u, TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
    smul_apply, smul_apply]
  have hdf_diff (w : E) : DifferentiableAt ℝ (fun x : E ↦ fderiv ℝ f x w) z.1 :=
    (((hf_c2 z).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const w)
  have hdv := mvfderiv_comp_subtype_val (hdf_diff (Complex.I • v)) ut
  have hdu := mvfderiv_comp_subtype_val (hdf_diff (Complex.I • u)) vt
  have h2 (x y : E) : fderiv ℝ (fun x' : E ↦ fderiv ℝ f x' y) z.1 x =
      fderiv ℝ (fderiv ℝ f) z.1 x y := by
    have hD : DifferentiableAt ℝ (fderiv ℝ f) z.1 :=
      ((hf_c2 z).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact congrArg (fun L ↦ L x)
      ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp z.1 hD.hasFDerivAt).fderiv
  have hsymm : fderiv ℝ (fderiv ℝ f) z.1 v (Complex.I • u) =
      fderiv ℝ (fderiv ℝ f) z.1 (Complex.I • u) v :=
    ((hf_c2 z).isSymmSndFDerivAt (by simp)).eq v (Complex.I • u)
  change -(2⁻¹ : ℝ) • mvfderiv 𝓘(ℝ, E)
      ((fun x : E ↦ fderiv ℝ f x (Complex.I • v)) ∘ Subtype.val) z ut -
    -(2⁻¹ : ℝ) • mvfderiv 𝓘(ℝ, E)
      ((fun x : E ↦ fderiv ℝ f x (Complex.I • u)) ∘ Subtype.val) z vt = _
  rw [hdv, hdu]
  change -(2⁻¹ : ℝ) • fderiv ℝ (fun x : E ↦ fderiv ℝ f x (Complex.I • v)) z.1 u -
    -(2⁻¹ : ℝ) • fderiv ℝ (fun x : E ↦ fderiv ℝ f x (Complex.I • u)) z.1 v = _
  rw [h2 u (Complex.I • v), h2 v (Complex.I • u), hsymm, TauCeti.im_leviForm_apply]
  simp only [smul_eq_mul]
  ring

/-- On an open subset `U` of `E`, `(realIDelDelBar E φ).eval₂ z u (J_U z v)` equals twice the real
part of `TauCeti.leviForm f z.1 u v`. -/
private lemma realIDelDelBar_eval₂_J_eq_two_mul_re_leviForm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {U : Opens E}
    (φ : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, ℝ), ℝ⟯) {f : E → ℝ}
    (hf_eq : ∀ y : U, φ y = f y.1) (hf_c2 : ∀ y : U, ContDiffAt ℝ 2 f y.1)
    (z : U) (u v : TangentSpace 𝓘(ℝ, E) z) :
    (TauCeti.realIDelDelBar E φ).eval₂ z u
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E U z v) =
      2 * (TauCeti.leviForm f z.1 u v).re := by
  let u0 : E := u
  let v0 : E := v
  have hJ : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E U z v =
      (Complex.I • v0 : TangentSpace 𝓘(ℝ, E) z) :=
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := U) z v0
  have hlin : TauCeti.leviForm f z.1 u0 (Complex.I • v0) =
      Complex.I * TauCeti.leviForm f z.1 u0 v0 := by
    rw [LinearMap.map_smul, smul_eq_mul]
  rw [hJ, realIDelDelBar_eval₂_eq_two_mul_im_leviForm φ hf_eq hf_c2 z u0 (Complex.I • v0),
    hlin, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

/-- Real bilinear form `(u, v) ↦ Re(fsHinner v u)` on `Fin d → ℂ`. -/
private def fsRealInnerCLM (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d,
    ((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)).smulRight
        (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)).smulRight
        (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)))

private lemma fsRealInnerCLM_apply {d : ℕ} (u v : Fin d → ℂ) :
    fsRealInnerCLM d u v = (TauCeti.fsHinner v u).re := by
  simp only [fsRealInnerCLM, sum_apply, add_apply, smulRight_apply, TauCeti.fsHinner_def,
    Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma contDiff_fsR2 (d : ℕ) : ContDiff ℝ ∞ (TauCeti.fsR2 (d := d)) := by
  have heq : TauCeti.fsR2 (d := d) = fun w ↦ 1 + fsRealInnerCLM d w w := by
    ext w
    rw [TauCeti.fsR2_def, fsRealInnerCLM_apply, TauCeti.fsHinner_self_eq_sum_norm_sq,
      Complex.ofReal_re]
  rw [heq]
  exact contDiff_const.add
    ((fsRealInnerCLM d).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id))

private lemma hasFDerivAt_fsR2 {d : ℕ} (w : Fin d → ℂ) :
    HasFDerivAt (TauCeti.fsR2 (d := d)) ((2 : ℝ) • fsRealInnerCLM d w) w := by
  have heq : TauCeti.fsR2 (d := d) = fun y ↦ 1 + fsRealInnerCLM d y y := by
    ext y
    rw [TauCeti.fsR2_def, fsRealInnerCLM_apply, TauCeti.fsHinner_self_eq_sum_norm_sq,
      Complex.ofReal_re]
  rw [heq]
  have hb := (fsRealInnerCLM d).hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) w)
    (hasFDerivAt_id (𝕜 := ℝ) w)
  refine ((hasFDerivAt_const (1 : ℝ) w).add hb).congr_fderiv ?_
  ext v
  simp only [zero_add, add_apply, smul_apply, smul_eq_mul]
  dsimp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]
  rw [fsRealInnerCLM_apply, fsRealInnerCLM_apply, ← TauCeti.conj_fsHinner w v, Complex.conj_re]
  ring

private lemma leviForm_fsR2 {d : ℕ} (w u v : Fin d → ℂ) :
    TauCeti.leviForm (TauCeti.fsR2 (d := d)) w u v = TauCeti.fsHinner v u := by
  have hf1 : fderiv ℝ (TauCeti.fsR2 (d := d)) = fun y ↦ (2 : ℝ) • fsRealInnerCLM d y :=
    funext fun y ↦ (hasFDerivAt_fsR2 y).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (TauCeti.fsR2 (d := d))) w = (2 : ℝ) • fsRealInnerCLM d := by
    rw [hf1]
    exact (((2 : ℝ) • fsRealInnerCLM d).hasFDerivAt (x := w)).fderiv
  apply Complex.ext
  · rw [TauCeti.re_leviForm_apply, hf2]
    simp only [smul_apply, fsRealInnerCLM_apply, smul_eq_mul, TauCeti.fsHinner_smul_left,
      TauCeti.fsHinner_smul_right, Complex.conj_I]
    have hI : -Complex.I * (Complex.I * TauCeti.fsHinner v u) = TauCeti.fsHinner v u := by
      rw [← mul_assoc]; simp
    rw [hI]
    ring
  · rw [TauCeti.im_leviForm_apply, hf2]
    simp only [smul_apply, fsRealInnerCLM_apply, smul_eq_mul, TauCeti.fsHinner_smul_left,
      TauCeti.fsHinner_smul_right, Complex.conj_I]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring

private lemma leviForm_log_fsR2 {d : ℕ} (w u v : Fin d → ℂ) :
    TauCeti.leviForm (fun y : Fin d → ℂ ↦ Real.log (TauCeti.fsR2 y)) w u v =
      (2 : ℂ)⁻¹ * conj (TauCeti.fsHerm w u v) := by
  have hpos : 0 < TauCeti.fsR2 w := TauCeti.fsR2_pos w
  have hne : TauCeti.fsR2 w ≠ 0 := hpos.ne'
  have hlog_c2 : ContDiffAt ℝ 2 Real.log (TauCeti.fsR2 w) :=
    Real.contDiffAt_log.mpr hne
  have hfs_c2 : ContDiffAt ℝ 2 (TauCeti.fsR2 (d := d)) w :=
    ((contDiff_fsR2 d).of_le (by simp)).contDiffAt
  change TauCeti.leviForm (Real.log ∘ TauCeti.fsR2 (d := d)) w u v = _
  rw [TauCeti.leviForm_scalar_comp_apply hlog_c2 hfs_c2 u v, leviForm_fsR2, Real.deriv_log']
  have hiter : iteratedDeriv 2 Real.log (TauCeti.fsR2 w) = -((TauCeti.fsR2 w ^ 2)⁻¹) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', (hasDerivAt_inv hne).deriv]
  have hext (y : Fin d → ℂ) :
      StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (TauCeti.fsR2 (d := d)) w) y =
        2 * TauCeti.fsHinner y w := by
    rw [StrongDual.extendRCLike_apply, (hasFDerivAt_fsR2 w).fderiv]
    simp only [smul_apply, fsRealInnerCLM_apply, smul_eq_mul, TauCeti.fsHinner_smul_left]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hiter, hext u, hext v, map_mul, Complex.conj_ofNat, TauCeti.conj_fsHinner,
    TauCeti.conj_fsHerm, TauCeti.fsHerm_def]
  have hcne : (TauCeti.fsR2 w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  push_cast
  field_simp [hcne]
  ring

/-- Smooth affine Fubini--Study Kähler potential `w ↦ Real.log (TauCeti.fsR2 w)` on `Fin d → ℂ`. -/
private def logFsR2SmoothMap (d : ℕ) :
    C^∞⟮𝓘(ℝ, Fin d → ℂ), Fin d → ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun w ↦ Real.log (TauCeti.fsR2 w),
    contMDiff_iff_contDiff.mpr ((contDiff_fsR2 d).log fun w ↦ (TauCeti.fsR2_pos w).ne')⟩

/-- On the standard `0`-th affine chart of `ℙ ℂ (Fin (d + 1) → ℂ)`, the pullback of
`TauCeti.fubiniStudyKahlerForm d` equals `realIDelDelBar (log fsR2)`. -/
private theorem mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eq_realIDelDelBar (d : ℕ) :
    TauCeti.SmoothForm.mpullback (affineChart (K := ℂ) (0 : Fin (d + 1))).symm
      (TauCeti.contMDiff_affineChart_symm_real 0 ∞) (TauCeti.fubiniStudyKahlerForm d) =
      TauCeti.realIDelDelBar (Fin d → ℂ) (logFsR2SmoothMap d) := by
  let subF : (⊤ : Opens (Fin d → ℂ)) → Fin d → ℂ := Subtype.val
  have hsubC : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ subF := contMDiff_subtype_val
  have hsubR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ subF := by
    simpa using hsubC.restrictScalars ℝ
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun w u v ↦ ?_
  rw [TauCeti.mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂]
  let wU : (⊤ : Opens (Fin d → ℂ)) := ⟨w, trivial⟩
  let u0 : Fin d → ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) w u
  let v0 : Fin d → ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) w v
  let uU : TangentSpace 𝓘(ℝ, Fin d → ℂ) wU := u0
  let vU : TangentSpace 𝓘(ℝ, Fin d → ℂ) wU := v0
  have hp := TauCeti.mpullback_realIDelDelBar hsubC (logFsR2SmoothMap d)
  have heval : (TauCeti.SmoothForm.mpullback subF hsubR
      (TauCeti.realIDelDelBar (Fin d → ℂ) (logFsR2SmoothMap d))).eval₂ wU uU vU =
      (TauCeti.realIDelDelBar (Fin d → ℂ)
        ((logFsR2SmoothMap d).comp ⟨subF, hsubR⟩)).eval₂ wU uU vU := by
    rw [hp]
  rw [TauCeti.SmoothForm.eval₂_mpullback] at heval
  have htoe (y : Fin d → ℂ) :
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) subF wU
        (y : TangentSpace 𝓘(ℝ, Fin d → ℂ) wU) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm y := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    let yE : TangentSpace 𝓘(ℝ, Fin d → ℂ) wU.1 := y
    have hs : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℂ)) wU).symm yE = y :=
      TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply wU yE
    change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℂ)) wU) y = _
    rw [← hs, ContinuousLinearEquiv.apply_symm_apply]
    exact hs.symm
  have h1 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) subF wU uU = u := by
    rw [htoe u0]; exact ContinuousLinearEquiv.symm_apply_apply _ u
  have h2 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) subF wU vU = v := by
    rw [htoe v0]; exact ContinuousLinearEquiv.symm_apply_apply _ v
  have hlhs : (TauCeti.realIDelDelBar (Fin d → ℂ) (logFsR2SmoothMap d)).eval₂ (subF wU)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) subF wU uU)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) subF wU vU) =
      (TauCeti.realIDelDelBar (Fin d → ℂ) (logFsR2SmoothMap d)).eval₂ w u v := by
    rw [h1, h2]
  rw [hlhs, realIDelDelBar_eval₂_eq_two_mul_im_leviForm
      (f := fun y : Fin d → ℂ ↦ Real.log (TauCeti.fsR2 y))
      _ (fun _ ↦ rfl)
      (fun y ↦ (((contDiff_fsR2 d).log fun x ↦ (TauCeti.fsR2_pos x).ne').of_le
        (by simp)).contDiffAt) wU u0 v0] at heval
  rw [heval]
  change -(TauCeti.fsHerm w u0 v0).im =
    2 * (TauCeti.leviForm (fun y : Fin d → ℂ ↦ Real.log (TauCeti.fsR2 y)) w u0 v0).im
  rw [leviForm_log_fsR2]
  simp [Complex.mul_im]

end RealIDelDelBarLeviBridge

/-! ### Part 2: General Linear-Span Bergman Kähler Embedding into $\mathbb{CP}^n$ -/

section GeneralLinearBergmanEmbedding

private def linearKernelDiagScale {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Fin n → ℂ :=
  fun k ↦ (Real.sqrt (c k / c₀) : ℂ) * z k

private def linearKernelDiagCLE {n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin n → ℝ}
    (hc : ∀ k, 0 < c k) : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := linearKernelDiagScale c₀ c
      map_add' := fun x y ↦ by ext k; simp [linearKernelDiagScale, mul_add]
      map_smul' := fun r x ↦ by ext k; simp [linearKernelDiagScale]; ring
      invFun := fun w ↦ WithLp.toLp 2 fun k ↦ (Real.sqrt (c k / c₀) : ℂ)⁻¹ * w k
      left_inv := fun z ↦ by
        ext k
        have hpos : 0 < Real.sqrt (c k / c₀) := Real.sqrt_pos.mpr (div_pos (hc k) hc₀)
        have hne : (Real.sqrt (c k / c₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        simp [linearKernelDiagScale, inv_mul_cancel_left₀ hne]
      right_inv := fun w ↦ by
        ext k
        have hpos : 0 < Real.sqrt (c k / c₀) := Real.sqrt_pos.mpr (div_pos (hc k) hc₀)
        have hne : (Real.sqrt (c k / c₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        simp [linearKernelDiagScale, mul_inv_cancel_left₀ hne] }

private def linearKernelDiffeomorph {n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin n → ℝ}
    (hc : ∀ k, 0 < c k) :
    EuclideanSpace ℂ (Fin n) ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin n)), 𝓘(ℂ, Fin n → ℂ)⟯ (Fin n → ℂ) where
  toEquiv := (linearKernelDiagCLE hc₀ hc).toEquiv
  contMDiff_toFun := by exact (linearKernelDiagCLE hc₀ hc).contDiff.contMDiff
  contMDiff_invFun := by exact (linearKernelDiagCLE hc₀ hc).symm.contDiff.contMDiff

private lemma fsR2_linearKernelDiagScale {n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin n → ℝ}
    (hc : ∀ k, 0 < c k) (z : EuclideanSpace ℂ (Fin n)) :
    c₀ * TauCeti.fsR2 (linearKernelDiagScale c₀ c z) =
      c₀ + ∑ k : Fin n, c k * ‖z k‖ ^ 2 := by
  rw [TauCeti.fsR2_def, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ c k / c₀ := (div_pos (hc k) hc₀).le
  rw [linearKernelDiagScale, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hnn, ← mul_assoc,
    mul_div_cancel₀ _ hc₀.ne']

private lemma isLocalDiffeomorph_linearKernelEmbedding {n : ℕ}
    (U : Opens (EuclideanSpace ℂ (Fin n)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin n → ℝ} (hc : ∀ k, 0 < c k) :
    IsLocalDiffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞
      (fun z : U ↦ (affineChart (K := ℂ) (0 : Fin (n + 1))).symm
        (linearKernelDiagScale c₀ c z.1)) := by
  intro z
  have h1 : IsLocalDiffeomorphAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ (Subtype.val : U → EuclideanSpace ℂ (Fin n)) z :=
    TauCeti.isLocalDiffeomorph_subtype_val z
  have h2 : IsLocalDiffeomorphAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞
      (linearKernelDiffeomorph hc₀ hc) z.1 :=
    (linearKernelDiffeomorph hc₀ hc).isLocalDiffeomorph z.1
  have h3 : IsLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
      (affineChart (K := ℂ) (0 : Fin (n + 1))).symm (linearKernelDiagScale c₀ c z.1) :=
    TauCeti.isLocalDiffeomorph_affineChart_symm 0 _
  exact (h1.comp 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) h2).comp
    𝓘(ℂ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) h3

private lemma injective_linearKernelEmbedding {n : ℕ} (U : Opens (EuclideanSpace ℂ (Fin n)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {c : Fin n → ℝ} (hc : ∀ k, 0 < c k) :
    Function.Injective (fun z : U ↦ (affineChart (K := ℂ) (0 : Fin (n + 1))).symm
      (linearKernelDiagScale c₀ c z.1)) := by
  intro z₁ z₂ h
  have hchart : linearKernelDiagScale c₀ c z₁.1 = linearKernelDiagScale c₀ c z₂.1 := by
    have hinv := congrArg (affineChart (K := ℂ) (0 : Fin (n + 1))) h
    rwa [(affineChart (K := ℂ) 0).right_inv (by simp),
      (affineChart (K := ℂ) 0).right_inv (by simp)] at hinv
  exact Subtype.ext ((linearKernelDiagCLE hc₀ hc).injective hchart)

private lemma contDiffAt_bergmanPotential_of_pos {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω)
    (hpos : 0 < (Complex.bergmanKernel μ Ω z z).re) :
    ContDiffAt ℝ ∞ (Complex.bergmanPotential μ Ω) z := by
  have heq : Complex.bergmanPotential μ Ω =
      fun x ↦ Real.log (Complex.bergmanKernel μ Ω x x).re :=
    funext (Complex.bergmanPotential_def μ Ω)
  rw [heq]
  exact ((contDiffOn_re_bergmanKernel_self μ hΩ).contDiffAt (hΩ.mem_nhds hz)).log hpos.ne'

end GeneralLinearBergmanEmbedding

/-! ### Part 3: Open Submanifold `reinhardtOpen n a` and Projective Bergman Embedding -/

/-- Open complex submanifold `reinhardtOpen n a` of `EuclideanSpace ℂ (Fin n)` with carrier
`reinhardtDomain n a`. -/
def reinhardtOpen (n : ℕ) (a : ℝ) : Opens (EuclideanSpace ℂ (Fin n)) :=
  ⟨reinhardtDomain n a, isOpen_reinhardtDomain n a⟩

/-- Definitional unfolding of `reinhardtOpen`. -/
theorem reinhardtOpen_def (n : ℕ) (a : ℝ) :
    reinhardtOpen n a = ⟨reinhardtDomain n a, isOpen_reinhardtDomain n a⟩ := rfl

@[simp, grind =]
theorem coe_reinhardtOpen (n : ℕ) (a : ℝ) :
    (reinhardtOpen n a : Set (EuclideanSpace ℂ (Fin n))) = reinhardtDomain n a := rfl

@[simp, grind =]
theorem mem_reinhardtOpen_iff {n : ℕ} {a : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ reinhardtOpen n a ↔ z ∈ reinhardtDomain n a := Iff.rfl

/-- Canonical origin point `0 ∈ reinhardtOpen n a`. -/
def reinhardtZero (n : ℕ) (a : ℝ) : reinhardtOpen n a :=
  ⟨0, zero_mem_reinhardtDomain n a⟩

@[simp, grind =]
theorem coe_reinhardtZero (n : ℕ) (a : ℝ) :
    (reinhardtZero n a : EuclideanSpace ℂ (Fin n)) = 0 := rfl

/-- Normalized coordinate Bergman kernel coefficient $\tilde{c}_k = c_k / c_0$ of
`reinhardtDomain n a`. -/
noncomputable def bergmanNormalizedCoeff (n : ℕ) (a : ℝ) (k : Fin n) : ℝ :=
  bergmanCoordCoeff n a k / bergmanConstCoeff n a

/-- Definitional unfolding of `bergmanNormalizedCoeff`. -/
theorem bergmanNormalizedCoeff_def (n : ℕ) (a : ℝ) (k : Fin n) :
    bergmanNormalizedCoeff n a k = bergmanCoordCoeff n a k / bergmanConstCoeff n a := rfl

/-- Strict positivity `0 < bergmanNormalizedCoeff n a k` when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a`. -/
theorem bergmanNormalizedCoeff_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) (k : Fin n) :
    0 < bergmanNormalizedCoeff n a k :=
  div_pos (bergmanCoordCoeff_pos hn ha k) (bergmanConstCoeff_pos hn ha)

/-- Diagonal rescaling map $z \mapsto (\sqrt{\tilde{c}_1} z_1, \dots, \sqrt{\tilde{c}_n} z_n)$
sending `EuclideanSpace ℂ (Fin n)` into standard affine chart coordinates `Fin n → ℂ`. -/
noncomputable def bergmanDiagScale (n : ℕ) (a : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Fin n → ℂ :=
  fun k ↦ (Real.sqrt (bergmanNormalizedCoeff n a k) : ℂ) * z k

/-- Definitional unfolding of `bergmanDiagScale`. -/
theorem bergmanDiagScale_def (n : ℕ) (a : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    bergmanDiagScale n a z =
      fun k ↦ (Real.sqrt (bergmanNormalizedCoeff n a k) : ℂ) * z k := rfl

@[simp, grind =]
theorem bergmanDiagScale_apply (n : ℕ) (a : ℝ) (z : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    bergmanDiagScale n a z k = (Real.sqrt (bergmanNormalizedCoeff n a k) : ℂ) * z k := rfl

@[simp, grind =]
theorem bergmanDiagScale_zero (n : ℕ) (a : ℝ) :
    bergmanDiagScale n a 0 = 0 := by
  ext k; simp

/-- Bundled $\mathbb{C}$-linear equivalence `EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ)`
implementing `bergmanDiagScale n a` when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a`. -/
noncomputable def bergmanDiagScaleCLE {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := bergmanDiagScale n a
      map_add' := by intro x y; ext k; simp [bergmanDiagScale, mul_add]
      map_smul' := by intro r x; ext k; simp [bergmanDiagScale]; ring
      invFun := fun w ↦ WithLp.toLp 2 fun k ↦
        (Real.sqrt (bergmanNormalizedCoeff n a k) : ℂ)⁻¹ * w k
      left_inv := by
        intro z; ext k
        have hpos : 0 < Real.sqrt (bergmanNormalizedCoeff n a k) :=
          Real.sqrt_pos.mpr (bergmanNormalizedCoeff_pos hn ha k)
        have hne : (Real.sqrt (bergmanNormalizedCoeff n a k) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos.ne'
        simp [bergmanDiagScale, inv_mul_cancel_left₀ hne]
      right_inv := by
        intro w; ext k
        have hpos : 0 < Real.sqrt (bergmanNormalizedCoeff n a k) :=
          Real.sqrt_pos.mpr (bergmanNormalizedCoeff_pos hn ha k)
        have hne : (Real.sqrt (bergmanNormalizedCoeff n a k) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos.ne'
        simp [bergmanDiagScale, mul_inv_cancel_left₀ hne] }

@[simp, grind =]
theorem bergmanDiagScaleCLE_apply {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) (z : EuclideanSpace ℂ (Fin n)) :
    bergmanDiagScaleCLE hn ha z = bergmanDiagScale n a z := rfl

/-- Holomorphic projective embedding of `reinhardtOpen n a` into `ℙ ℂ (Fin (n + 1) → ℂ)` via
`bergmanDiagScale n a` followed by the `0`-th standard affine chart. -/
noncomputable def bergmanProjectiveEmbedding (n : ℕ) (a : ℝ) (z : reinhardtOpen n a) :
    ℙ ℂ (Fin (n + 1) → ℂ) :=
  (affineChart (K := ℂ) (0 : Fin (n + 1))).symm (bergmanDiagScale n a z.1)

/-- Definitional unfolding of `bergmanProjectiveEmbedding`. -/
theorem bergmanProjectiveEmbedding_def (n : ℕ) (a : ℝ) (z : reinhardtOpen n a) :
    bergmanProjectiveEmbedding n a z =
      (affineChart (K := ℂ) (0 : Fin (n + 1))).symm (bergmanDiagScale n a z.1) := rfl

@[simp, grind =]
theorem bergmanProjectiveEmbedding_zero (n : ℕ) (a : ℝ) :
    bergmanProjectiveEmbedding n a (reinhardtZero n a) = TauCeti.fubiniStudyBasepoint n := by
  rw [bergmanProjectiveEmbedding_def, coe_reinhardtZero, bergmanDiagScale_zero,
    TauCeti.affineChart_symm_zero_eq_basepoint]

/-- For `2 ≤ n` and `2 / ((n : ℝ) - 1) < a`, `bergmanProjectiveEmbedding n a` is a smooth local
biholomorphism (`IsLocalDiffeomorph` over `ℂ`). -/
theorem isLocalDiffeomorph_bergmanProjectiveEmbedding {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) :
    IsLocalDiffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞
      (bergmanProjectiveEmbedding n a) :=
  isLocalDiffeomorph_linearKernelEmbedding (reinhardtOpen n a)
    (bergmanConstCoeff_pos hn ha) (bergmanCoordCoeff_pos hn ha)

/-- For `2 ≤ n` and `2 / ((n : ℝ) - 1) < a`, `bergmanProjectiveEmbedding n a` is holomorphic
(`ContMDiff` of order `∞` over `ℂ`). -/
theorem contMDiff_bergmanProjectiveEmbedding {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) :
    ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞
      (bergmanProjectiveEmbedding n a) :=
  (isLocalDiffeomorph_bergmanProjectiveEmbedding hn ha).contMDiff

/-- Real $C^\infty$ smoothness of `bergmanProjectiveEmbedding n a`. -/
theorem contMDiff_bergmanProjectiveEmbedding_real {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ) ∞
      (bergmanProjectiveEmbedding n a) :=
  ((isLocalDiffeomorph_bergmanProjectiveEmbedding hn ha).restrictScalars ℝ).contMDiff

/-- Global injectivity of `bergmanProjectiveEmbedding n a` for `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a`. -/
theorem injective_bergmanProjectiveEmbedding {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) :
    Function.Injective (bergmanProjectiveEmbedding n a) :=
  injective_linearKernelEmbedding (reinhardtOpen n a)
    (bergmanConstCoeff_pos hn ha) (bergmanCoordCoeff_pos hn ha)

/-! ### Part 4: Bergman Kähler Form, Pullback of Fubini--Study, and Bergman Metric Bridge -/

/-- Multiplicative factorization
$\mathrm{Re}\, K_{D(a)}(z, z) = c_0 (1 + \sum_{k=1}^n \tilde{c}_k |z_k|^2)$ on `reinhardtDomain n a`
when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem re_bergmanKernel_reinhardtDomain_eq_mul_fsR2 {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    (Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z).re =
      bergmanConstCoeff n a * TauCeti.fsR2 (bergmanDiagScale n a z) := by
  rw [re_bergmanKernel_reinhardtDomain_self_eq hn ha_low ha_high hz]
  exact (fsR2_linearKernelDiagScale (bergmanConstCoeff_pos hn ha_low)
    (bergmanCoordCoeff_pos hn ha_low) z).symm

/-- Logarithmic potential decomposition
$\log \mathrm{Re}\, K_{D(a)}(z, z) = \log c_0 + \log(1 + \sum_{k=1}^n \tilde{c}_k |z_k|^2)$ on
`reinhardtDomain n a` when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanPotential_reinhardtDomain_eq_log_fsR2 {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    Complex.bergmanPotential (complexVolume n) (reinhardtDomain n a) z =
      Real.log (bergmanConstCoeff n a) + Real.log (TauCeti.fsR2 (bergmanDiagScale n a z)) := by
  rw [Complex.bergmanPotential_def,
    re_bergmanKernel_reinhardtDomain_eq_mul_fsR2 hn ha_low ha_high hz,
    Real.log_mul (bergmanConstCoeff_pos hn ha_low).ne' (TauCeti.fsR2_ne_zero _)]

/-- Smooth Bergman Kähler potential $z \mapsto \log \mathrm{Re}\, K_{D(a)}(z, z)$ on
`reinhardtOpen n a` for `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
noncomputable def bergmanPotentialSmoothMap {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin n)), reinhardtOpen n a; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Complex.bergmanPotential (complexVolume n) (reinhardtDomain n a) z.1,
    by
      exact fun z ↦ (contMDiffAt_iff_contDiffAt.mpr
        (contDiffAt_bergmanPotential_of_pos (complexVolume n) (isOpen_reinhardtDomain n a) z.2
          (re_bergmanKernel_reinhardtDomain_self_pos hn ha_low ha_high z.2))).comp z
        (contMDiff_subtype_val z)⟩

/-- Definitional unfolding of `bergmanPotentialSmoothMap`. -/
theorem bergmanPotentialSmoothMap_def {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (z : reinhardtOpen n a) :
    bergmanPotentialSmoothMap hn ha_low ha_high z =
      Complex.bergmanPotential (complexVolume n) (reinhardtDomain n a) z.1 := rfl

@[simp, grind =]
theorem bergmanPotentialSmoothMap_apply {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (z : reinhardtOpen n a) :
    bergmanPotentialSmoothMap hn ha_low ha_high z =
      Complex.bergmanPotential (complexVolume n) (reinhardtDomain n a) z.1 := rfl

/-- Closed-form logarithmic decomposition of `bergmanPotentialSmoothMap` on `reinhardtOpen n a`. -/
theorem bergmanPotentialSmoothMap_eq_log_fsR2 {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (z : reinhardtOpen n a) :
    bergmanPotentialSmoothMap hn ha_low ha_high z =
      Real.log (bergmanConstCoeff n a) + Real.log (TauCeti.fsR2 (bergmanDiagScale n a z.1)) :=
  bergmanPotential_reinhardtDomain_eq_log_fsR2 hn ha_low ha_high z.2

/-- Bergman Kähler two-form $\omega_{D(a)} = i \partial \bar{\partial} \log \mathrm{Re}\, K_{D(a)}$
on `reinhardtOpen n a` for `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
noncomputable def bergmanKahlerForm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a) :=
  TauCeti.realIDelDelBar (EuclideanSpace ℂ (Fin n))
    (bergmanPotentialSmoothMap hn ha_low ha_high)

/-- Definitional unfolding of `bergmanKahlerForm`. -/
theorem bergmanKahlerForm_def {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    bergmanKahlerForm hn ha_low ha_high =
      TauCeti.realIDelDelBar (EuclideanSpace ℂ (Fin n))
        (bergmanPotentialSmoothMap hn ha_low ha_high) := rfl

/-- Pulling back `TauCeti.fubiniStudyKahlerForm n` along `bergmanProjectiveEmbedding n a` yields
`bergmanKahlerForm hn ha_low ha_high`. -/
theorem mpullback_bergmanProjectiveEmbedding_fubiniStudyKahlerForm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    TauCeti.SmoothForm.mpullback (bergmanProjectiveEmbedding n a)
      (contMDiff_bergmanProjectiveEmbedding_real hn ha_low)
      (TauCeti.fubiniStudyKahlerForm n) =
      bergmanKahlerForm hn ha_low ha_high := by
  let S : reinhardtOpen n a → Fin n → ℂ := fun z ↦ bergmanDiagScale n a z.1
  have hS_hol : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞ S :=
    ((bergmanDiagScaleCLE hn ha_low).contDiff.contMDiff).comp contMDiff_subtype_val
  have hS_real : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ) ∞ S := by
    simpa using hS_hol.restrictScalars ℝ
  have hcomp_eq : bergmanProjectiveEmbedding n a =
      (affineChart (K := ℂ) (0 : Fin (n + 1))).symm ∘ S := rfl
  have hpull_split : TauCeti.SmoothForm.mpullback (bergmanProjectiveEmbedding n a)
      (contMDiff_bergmanProjectiveEmbedding_real hn ha_low)
      (TauCeti.fubiniStudyKahlerForm n) =
      TauCeti.SmoothForm.mpullback S hS_real
        (TauCeti.SmoothForm.mpullback (affineChart (K := ℂ) (0 : Fin (n + 1))).symm
          (TauCeti.contMDiff_affineChart_symm_real 0 ∞)
          (TauCeti.fubiniStudyKahlerForm n)) := by
    rw [TauCeti.SmoothForm.mpullback_mpullback]
    ext z v
    simp only [TauCeti.SmoothForm.coe_mpullback, hcomp_eq]
  rw [hpull_split, mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eq_realIDelDelBar]
  have hdd := TauCeti.mpullback_realIDelDelBar hS_hol (logFsR2SmoothMap n)
  have hsm_eq : TauCeti.SmoothForm.mpullback S hS_real
      (TauCeti.realIDelDelBar (Fin n → ℂ) (logFsR2SmoothMap n)) =
      TauCeti.realIDelDelBar (EuclideanSpace ℂ (Fin n))
        ((logFsR2SmoothMap n).comp ⟨S, by simpa using hS_hol.restrictScalars ℝ⟩) := by
    simpa using hdd
  rw [hsm_eq, bergmanKahlerForm_def]
  have hpot_decomp : bergmanPotentialSmoothMap hn ha_low ha_high =
      ContMDiffMap.const (Real.log (bergmanConstCoeff n a)) +
        (logFsR2SmoothMap n).comp ⟨S, by simpa using hS_hol.restrictScalars ℝ⟩ := by
    ext z
    exact bergmanPotentialSmoothMap_eq_log_fsR2 hn ha_low ha_high z
  rw [hpot_decomp, map_add, TauCeti.realIDelDelBar_const, zero_add]

/-- `bergmanKahlerForm hn ha_low ha_high` is a genuine Kähler form (`SmoothTwoForm.IsKahler`) on
`reinhardtOpen n a`. -/
theorem isKahler_bergmanKahlerForm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    (bergmanKahlerForm hn ha_low ha_high).IsKahler (EuclideanSpace ℂ (Fin n)) := by
  rw [← mpullback_bergmanProjectiveEmbedding_fubiniStudyKahlerForm hn ha_low ha_high]
  exact (TauCeti.isKahler_fubiniStudyKahlerForm n).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_bergmanProjectiveEmbedding hn ha_low)

/-- Smooth Bergman Riemannian metric on `reinhardtOpen n a` induced by `bergmanKahlerForm` and the
canonical complex structure `ofComplexManifold`. -/
noncomputable def bergmanRiemannianMetric {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (EuclideanSpace ℂ (Fin n))
      (fun z : reinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) :=
  (isKahler_bergmanKahlerForm hn ha_low ha_high).toContMDiffRiemannianMetric

/-- Definitional unfolding of `bergmanRiemannianMetric`. -/
theorem bergmanRiemannianMetric_def {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    bergmanRiemannianMetric hn ha_low ha_high =
      (isKahler_bergmanKahlerForm hn ha_low ha_high).toContMDiffRiemannianMetric := rfl

/-- Explicit bridge between `bergmanRiemannianMetric` and `Complex.bergmanMetric`:
`g_{D(a)}(u, v) = 2 Re(Complex.bergmanMetric z u v)`. -/
theorem bergmanRiemannianMetric_inner_eq_two_mul_re_bergmanMetric {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) :
    (bergmanRiemannianMetric hn ha_low ha_high).inner z u v =
      2 * (Complex.bergmanMetric (complexVolume n) (reinhardtDomain n a) z.1 u v).re := by
  rw [bergmanRiemannianMetric_def,
    TauCeti.SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
    bergmanKahlerForm_def,
    realIDelDelBar_eval₂_J_eq_two_mul_re_leviForm (bergmanPotentialSmoothMap hn ha_low ha_high)
      (fun _ ↦ rfl)
      (fun y ↦ (contDiffAt_bergmanPotential_of_pos (complexVolume n) (isOpen_reinhardtDomain n a)
        y.2 (re_bergmanKernel_reinhardtDomain_self_pos hn ha_low ha_high y.2)).of_le (by simp))
      z u v,
    Complex.bergmanMetric_apply]

/-- Coordinate-vector bridge between `bergmanRiemannianMetric` and `bergmanTMatrix`: on standard
basis vectors `e_j, e_k`, `g_{D(a)}(e_j, e_k) = 2 Re(T_{D(a)}(z, z)_{j k})`. -/
theorem bergmanRiemannianMetric_inner_single_eq_two_mul_re_bergmanTMatrix
    {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a) (j k : Fin n) :
    (bergmanRiemannianMetric hn ha_low ha_high).inner z
      (EuclideanSpace.single j (1 : ℂ) : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z)
      (EuclideanSpace.single k (1 : ℂ) : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) =
      2 * (bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z.1 z.1 j k).re := by
  let ej : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z := EuclideanSpace.single j (1 : ℂ)
  let ek : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z := EuclideanSpace.single k (1 : ℂ)
  refine (bergmanRiemannianMetric_inner_eq_two_mul_re_bergmanMetric
    hn ha_low ha_high z ej ek).trans ?_
  rw [← bergmanTMatrix_self_apply_eq_bergmanMetric (complexVolume n) (isOpen_reinhardtDomain n a)
    z.2 (re_bergmanKernel_reinhardtDomain_self_pos hn ha_low ha_high z.2)]

/-! ### Part 5: Local Riemannian Isometry and Constant Holomorphic Sectional Curvature $2$ -/

/-- Pointwise Riemannian inner-product preservation of `bergmanProjectiveEmbedding n a` into
`(ℙ ℂ (Fin (n + 1) → ℂ), fubiniStudyMetric n)`. -/
theorem bergmanProjectiveEmbedding_inner_mfderiv {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) :
    inner ℝ
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ)
        (bergmanProjectiveEmbedding n a) z u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ)
        (bergmanProjectiveEmbedding n a) z v) =
      (bergmanRiemannianMetric hn ha_low ha_high).inner z u v := by
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    ((contMDiff_bergmanProjectiveEmbedding hn ha_low).mdifferentiable (by simp))
  have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute v
  rw [TauCeti.fubiniStudy_inner_eq_eval₂_J, ← hcomm,
    ← TauCeti.SmoothForm.eval₂_mpullback (bergmanProjectiveEmbedding n a)
      (contMDiff_bergmanProjectiveEmbedding_real hn ha_low),
    mpullback_bergmanProjectiveEmbedding_fubiniStudyKahlerForm hn ha_low ha_high,
    bergmanRiemannianMetric_def,
    TauCeti.SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]

@[reducible]
private def bergmanRiemannianBundle {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    RiemannianBundle
      (fun y : reinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y) :=
  ⟨(bergmanRiemannianMetric hn ha_low ha_high).toRiemannianMetric⟩

/-- `bergmanProjectiveEmbedding n a` is a local Riemannian isometry from
`(reinhardtOpen n a, bergmanRiemannianMetric)` into
`(ℙ ℂ (Fin (n + 1) → ℂ), fubiniStudyMetric n)`. -/
theorem isLocalRiemannianIsometry_bergmanProjectiveEmbedding {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    let _ : RiemannianBundle
        (fun z : reinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) :=
      ⟨(bergmanRiemannianMetric hn ha_low ha_high).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ)
      (bergmanProjectiveEmbedding n a) := by
  let _ := bergmanRiemannianBundle hn ha_low ha_high
  have hldR := (isLocalDiffeomorph_bergmanProjectiveEmbedding hn ha_low).restrictScalars ℝ
  exact
    { contMDiff := contMDiff_bergmanProjectiveEmbedding_real hn ha_low
      isInvertible_mfderiv := fun z ↦ hldR.isInvertible_mfderiv (by simp) z
      inner_mfderiv := fun z u v ↦
        bergmanProjectiveEmbedding_inner_mfderiv hn ha_low ha_high z u v }

/-- **Constant holomorphic sectional curvature equal to $2$** on `reinhardtOpen n a`: for `2 ≤ n`
and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, at every point `z : reinhardtOpen n a` and every
nonzero tangent vector `v ≠ 0`, the sectional curvature of the holomorphic plane spanned by `v` and
`J z v` with respect to `bergmanRiemannianMetric` equals `2`. -/
theorem sectionalCurvature_bergmanRiemannianMetric_J {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a)
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z} (hv : v ≠ 0) :
    (bergmanRiemannianMetric hn ha_low ha_high).sectionalCurvature z v
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a) z v) = 2 := by
  let _ := bergmanRiemannianBundle hn ha_low ha_high
  let _ := Bundle.instIsContMDiffRiemannianBundle (bergmanRiemannianMetric hn ha_low ha_high)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 2
      (EuclideanSpace ℂ (Fin n))
      (fun y : reinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hisom := isLocalRiemannianIsometry_bergmanProjectiveEmbedding hn ha_low ha_high
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    ((contMDiff_bergmanProjectiveEmbedding hn ha_low).mdifferentiable (by simp))
  have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute v
  have hdf_ne : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ)
      (bergmanProjectiveEmbedding n a) z v ≠ 0 := by
    intro h0
    exact hv ((hisom.isInvertible_mfderiv z).injective (h0.trans (map_zero _).symm))
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def,
    ← hisom.sectionalCurvature_mfderiv z v _, hcomm]
  exact TauCeti.sectionalCurvature_fubiniStudy_J (bergmanProjectiveEmbedding n a z) hdf_ne

/-- `TauCeti.holomorphicSectionalCurvature` formulation of constant holomorphic sectional curvature
$H \equiv 2$ on `reinhardtOpen n a`. -/
theorem holomorphicSectionalCurvature_bergmanRiemannianMetric {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a)
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z} (hv : v ≠ 0) :
    let _ := TauCeti.kahlerRiemannianBundle (isKahler_bergmanKahlerForm hn ha_low ha_high)
    PaperLib.holomorphicSectionalCurvature
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a)) z v = 2 := by
  dsimp only
  let hK := isKahler_bergmanKahlerForm hn ha_low ha_high
  let _ := TauCeti.kahlerRiemannianBundle hK
  let _ := Bundle.instIsContMDiffRiemannianBundle hK.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 2
      (EuclideanSpace ℂ (Fin n))
      (fun y : reinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hHerm : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
      (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a)).IsRiemannianHermitian :=
    (TauCeti.isKahlerStructure_ofComplexManifold hK).1
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
    (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a)
  have hcurv : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z,
      ⟪(leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
          (reinhardtOpen n a)).curvatureTensor z w (J z w) (J z w), w⟫ = 2 * ‖w‖ ^ 4 := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp
    · have hsc := sectionalCurvature_bergmanRiemannianMetric_J hn ha_low ha_high z hw
      rw [ContMDiffRiemannianMetric.sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
          (bergmanRiemannianMetric hn ha_low ha_high) rfl,
        TauCeti.holomorphicSectionalCurvature_eq_div hHerm z w] at hsc
      have hnorm : (0 : ℝ) < ‖w‖ ^ 4 := pow_pos (norm_pos_iff.mpr hw) 4
      exact (div_eq_iff hnorm.ne').mp hsc
  have hle : PaperLib.holomorphicSectionalCurvature J z v ≤ 2 :=
    (TauCeti.holomorphicSectionalCurvature_le_iff J z 2).mpr (fun w ↦ (hcurv w).le) v hv
  have hge : 2 ≤ PaperLib.holomorphicSectionalCurvature J z v :=
    (TauCeti.le_holomorphicSectionalCurvature_iff J z 2).mpr (fun w ↦ (hcurv w).ge) v hv
  exact le_antisymm hle hge

/-- `TauCeti.WithMetric` formulation of constant holomorphic sectional curvature $H \equiv 2$ on
`TauCeti.WithMetric (bergmanRiemannianMetric hn ha_low ha_high)`. -/
theorem holomorphicSectionalCurvature_withMetric_bergman {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (x : TauCeti.WithMetric (bergmanRiemannianMetric hn ha_low ha_high))
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x} (hv : v ≠ 0) :
    let _ : T2Space (TauCeti.WithMetric
        (isKahler_bergmanKahlerForm hn ha_low ha_high).toContMDiffRiemannianMetric) :=
      (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space
    PaperLib.holomorphicSectionalCurvature
      (isKahler_bergmanKahlerForm hn ha_low ha_high).withMetricComplexStructure x v = 2 := by
  dsimp only
  let hK := isKahler_bergmanKahlerForm hn ha_low ha_high
  let g := hK.toContMDiffRiemannianMetric
  let _ : T2Space (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space
  let _ := bergmanRiemannianBundle hn ha_low ha_high
  let _ := Bundle.instIsContMDiffRiemannianBundle (bergmanRiemannianMetric hn ha_low ha_high)
  have hisom : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → reinhardtOpen n a) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun z ↦ by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun z u w ↦ (TauCeti.WithMetric.inner_def z u w).symm }
  have hhol : TauCeti.IsPseudoholomorphicAt hK.withMetricComplexStructure
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a))
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → reinhardtOpen n a) x :=
    TauCeti.isPseudoholomorphicAt_of_hasMFDerivAt
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x) fun w ↦ by
        have h := hK.mfderiv_ofWithMetric_withMetricComplexStructure x w
        have h1 := TauCeti.WithMetric.mfderiv_ofWithMetric_apply
          (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin n))) (g := g) x (hK.withMetricComplexStructure x w)
        have h2 := TauCeti.WithMetric.mfderiv_ofWithMetric_apply
          (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin n))) (g := g) x w
        exact (h1.symm.trans h).trans
          (congrArg (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
            (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a) x.ofWithMetric) h2)
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      TauCeti.WithMetric.ofWithMetric x v ≠ 0 := by
    rwa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rw [← TauCeti.holomorphicSectionalCurvature_isLocalRiemannianIsometry hisom hhol v]
  exact holomorphicSectionalCurvature_bergmanRiemannianMetric hn ha_low ha_high x.ofWithMetric hw

/-- Combined linear-span and constant holomorphic sectional curvature theorem on `D(a)`:
when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`,
(i) `Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a)` equals the `ℂ`-linear span of
`{1, z_1, …, z_n}`, and
(ii) `bergmanRiemannianMetric` on `reinhardtOpen n a` has constant holomorphic sectional curvature
equal to `2`. -/
theorem bergmanSpace_and_sectionalCurvature_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    (Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a) =
      Submodule.span ℂ
        ({u : Lp ℂ 2 ((complexVolume n).restrict (reinhardtDomain n a)) |
            ∃ hm : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2
              ((complexVolume n).restrict (reinhardtDomain n a)),
              u = hm.toLp (fun _ ↦ 1)} ∪
          {u : Lp ℂ 2 ((complexVolume n).restrict (reinhardtDomain n a)) |
            ∃ (j : Fin n) (hm : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2
              ((complexVolume n).restrict (reinhardtDomain n a))),
              u = hm.toLp (fun z ↦ z j)})) ∧
    (∀ (z : reinhardtOpen n a)
        {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z}, v ≠ 0 →
      (bergmanRiemannianMetric hn ha_low ha_high).sectionalCurvature z v
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
          (EuclideanSpace ℂ (Fin n)) (reinhardtOpen n a) z v) = 2) :=
  ⟨bergmanSpace_reinhardtDomain_eq_linear_span hn ha_low ha_high,
    fun z _ hv ↦ sectionalCurvature_bergmanRiemannianMetric_J hn ha_low ha_high z hv⟩

/-- Kähler--Einstein Ricci identity on `reinhardtOpen n a`:
`Ric(u, v) = (n + 1) * g_{D(a)}(u, v)` for `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem ricciTensor_bergmanKahlerForm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) :
    (isKahler_bergmanKahlerForm hn ha_low ha_high).ricciTensor z u v =
      ((n : ℝ) + 1) * (bergmanRiemannianMetric hn ha_low ha_high).inner z u v := by
  let hK := isKahler_bergmanKahlerForm hn ha_low ha_high
  rw [hK.ricciTensor_eq_leviCivitaConnection]
  dsimp only
  let _ := bergmanRiemannianBundle hn ha_low ha_high
  let _ := Bundle.instIsContMDiffRiemannianBundle (bergmanRiemannianMetric hn ha_low ha_high)
  have hisom : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      𝓘(ℝ, Fin n → ℂ) (bergmanProjectiveEmbedding n a) :=
    isLocalRiemannianIsometry_bergmanProjectiveEmbedding hn ha_low ha_high
  refine (hisom.ricciTensor_mfderiv z u v).symm.trans ?_
  rw [TauCeti.ricciTensor_fubiniStudy, bergmanProjectiveEmbedding_inner_mfderiv]

/-- Constant scalar curvature `2 * n * (n + 1)` of `bergmanRiemannianMetric` on
`reinhardtOpen n a` when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem scalarCurvature_bergmanRiemannianMetric {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : reinhardtOpen n a) :
    (bergmanRiemannianMetric hn ha_low ha_high).scalarCurvature z =
      2 * (n : ℝ) * ((n : ℝ) + 1) := by
  let _ := bergmanRiemannianBundle hn ha_low ha_high
  let _ := Bundle.instIsContMDiffRiemannianBundle (bergmanRiemannianMetric hn ha_low ha_high)
  have hisom := isLocalRiemannianIsometry_bergmanProjectiveEmbedding hn ha_low ha_high
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def, ← hisom.scalarCurvature_map z,
    TauCeti.scalarCurvature_fubiniStudy]

/-! ### Part 6: Smooth-Boundary Companion `smoothReinhardtOpen n a` ($\Omega(a)$) -/

/-- Open complex submanifold `smoothReinhardtOpen n a` of `EuclideanSpace ℂ (Fin n)` with carrier
`smoothReinhardtDomain n a` ($\Omega(a)$). -/
def smoothReinhardtOpen (n : ℕ) (a : ℝ) : Opens (EuclideanSpace ℂ (Fin n)) :=
  ⟨smoothReinhardtDomain n a, isOpen_smoothReinhardtDomain n a⟩

@[simp, grind =]
theorem coe_smoothReinhardtOpen (n : ℕ) (a : ℝ) :
    (smoothReinhardtOpen n a : Set (EuclideanSpace ℂ (Fin n))) = smoothReinhardtDomain n a := rfl

private lemma memLp_monomialFn_smoothReinhardtDomain_iff_le_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) ↔
      multiIndexNorm p ≤ 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have ha0 : 0 < a := (by positivity : 0 < 2 / ((n : ℝ) - 1)).trans ha_low
  rw [memLp_monomialFn_smoothReinhardtDomain_iff hn ha0 p,
    ← memLp_monomialFn_reinhardtDomain_iff hn ha0 p,
    memLp_monomialFn_reinhardtDomain_iff_le_one hn ha_low ha_high p]

/-- When `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, the Bergman space of the
smooth-boundary Reinhardt domain `smoothReinhardtDomain n a` equals the `ℂ`-linear span of
`{1, z_1, …, z_n}`. -/
theorem bergmanSpace_smoothReinhardtDomain_eq_linear_span {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a) =
      Submodule.span ℂ
        ({u : Lp ℂ 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) |
            ∃ hm : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2
              ((complexVolume n).restrict (smoothReinhardtDomain n a)),
              u = hm.toLp (fun _ ↦ 1)} ∪
          {u : Lp ℂ 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) |
            ∃ (j : Fin n) (hm : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2
              ((complexVolume n).restrict (smoothReinhardtDomain n a))),
              u = hm.toLp (fun z ↦ z j)}) := by
  let μΩ := (complexVolume n).restrict (smoothReinhardtDomain n a)
  have hcoe_of {f : EuclideanSpace ℂ (Fin n) → ℂ}
      (hf : DifferentiableOn ℂ f (smoothReinhardtDomain n a)) (hm : MemLp f 2 μΩ) :
      (Complex.BergmanSpace.of f hf hm : Lp ℂ 2 μΩ) = hm.toLp f := by
    apply Lp.ext
    exact (Complex.BergmanSpace.coeFn_of f hf hm).trans hm.coeFn_toLp.symm
  have hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2 μΩ ↔ p ∈ multiIndicesLe n 1 :=
    fun p ↦ (memLp_monomialFn_smoothReinhardtDomain_iff_le_one hn ha_low ha_high p).trans
      mem_multiIndicesLe_iff.symm
  rw [bergmanSpace_eq_span_of_memLp_iff (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a) hS]
  congr 1
  ext u
  simp only [mem_image, mem_univ, true_and, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hpS⟩, rfl⟩
    rw [hcoe_of]
    rcases multiIndexNorm_le_one_iff.mp (mem_multiIndicesLe_iff.mp hpS) with rfl | ⟨j, rfl⟩
    · left
      have hm0 := (hS 0).mpr hpS
      have hm1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 μΩ :=
        hm0.ae_eq (Filter.Eventually.of_forall fun z ↦ monomialFn_zero z)
      refine ⟨hm1, Lp.ext_iff.mpr ?_⟩
      filter_upwards [hm0.coeFn_toLp, hm1.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_zero]
    · right
      have hmp := (hS (Pi.single j 1)).mpr hpS
      have hmj : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2 μΩ :=
        hmp.ae_eq (Filter.Eventually.of_forall fun z ↦ by rw [monomialFn_single, pow_one])
      refine ⟨j, hmj, Lp.ext_iff.mpr ?_⟩
      filter_upwards [hmp.coeFn_toLp, hmj.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_single, pow_one]
  · rintro (⟨hm1, rfl⟩ | ⟨j, hmj, rfl⟩)
    · have hp0 : (0 : Fin n → ℕ) ∈ multiIndicesLe n 1 := by simp
      refine ⟨⟨0, hp0⟩, ?_⟩
      rw [hcoe_of]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [((hS 0).mpr hp0).coeFn_toLp, hm1.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_zero]
    · have hpj : (Pi.single j 1 : Fin n → ℕ) ∈ multiIndicesLe n 1 := by simp
      refine ⟨⟨Pi.single j 1, hpj⟩, ?_⟩
      rw [hcoe_of]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [((hS (Pi.single j 1)).mpr hpj).coeFn_toLp, hmj.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_single, pow_one]

private lemma re_bergmanKernel_smoothReinhardtDomain_self_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ smoothReinhardtDomain n a) :
    (Complex.bergmanKernel (complexVolume n) (smoothReinhardtDomain n a) z z).re =
      ((complexVolume n).real (smoothReinhardtDomain n a))⁻¹ +
        ∑ k : Fin n, (∫ w in smoothReinhardtDomain n a, ‖w k‖ ^ 2 ∂(complexVolume n))⁻¹ *
          ‖z k‖ ^ 2 := by
  have hk := bergmanKernel_of_memLp_iff_le_one (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a)
    (memLp_monomialFn_smoothReinhardtDomain_iff_le_one hn ha_low ha_high) hz hz
  have hreal : Complex.bergmanKernel (complexVolume n) (smoothReinhardtDomain n a) z z =
      ((((complexVolume n).real (smoothReinhardtDomain n a))⁻¹ +
        ∑ k : Fin n, (∫ w in smoothReinhardtDomain n a, ‖w k‖ ^ 2 ∂(complexVolume n))⁻¹ *
          ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hk]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]

private lemma smoothConstCoeff_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    0 < ((complexVolume n).real (smoothReinhardtDomain n a))⁻¹ := by
  rw [inv_pos, measureReal_def]
  have hm0 : MemLp (monomialFn (0 : Fin n → ℕ)) 2
      ((complexVolume n).restrict (smoothReinhardtDomain n a)) :=
    (memLp_monomialFn_smoothReinhardtDomain_iff_le_one hn ha_low ha_high 0).mpr (by simp)
  have hfin : (complexVolume n) (smoothReinhardtDomain n a) < ⊤ := by
    have h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2
        ((complexVolume n).restrict (smoothReinhardtDomain n a)) :=
      hm0.ae_eq (Filter.Eventually.of_forall fun z ↦ monomialFn_zero z)
    have hnorm : Integrable (fun _ : EuclideanSpace ℂ (Fin n) ↦ ‖(1 : ℂ)‖ ^ 2)
        ((complexVolume n).restrict (smoothReinhardtDomain n a)) :=
      (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1
    simp only [norm_one, one_pow, integrable_const_iff, one_ne_zero, false_or] at hnorm
    rw [← Measure.restrict_apply_univ]
    exact @measure_lt_top _ _ _ hnorm Set.univ
  have hpos : 0 < (complexVolume n) (smoothReinhardtDomain n a) :=
    (isOpen_smoothReinhardtDomain n a).measure_pos (complexVolume n)
      ⟨0, zero_mem_smoothReinhardtDomain n a⟩
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

private lemma smoothCoordCoeff_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (k : Fin n) :
    0 < (∫ w in smoothReinhardtDomain n a, ‖w k‖ ^ 2 ∂(complexVolume n))⁻¹ := by
  rw [inv_pos]
  have hm : MemLp (monomialFn (Pi.single k 1)) 2
      ((complexVolume n).restrict (smoothReinhardtDomain n a)) :=
    (memLp_monomialFn_smoothReinhardtDomain_iff_le_one hn ha_low ha_high (Pi.single k 1)).mpr
      (by simp)
  have hpos := integral_norm_monomialFn_sq_pos (isOpen_smoothReinhardtDomain n a)
    ⟨0, zero_mem_smoothReinhardtDomain n a⟩ hm
  have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖monomialFn (Pi.single k 1) z‖ ^ 2) =
      fun z ↦ ‖z k‖ ^ 2 := by
    ext z; rw [monomialFn_single, pow_one]
  rwa [heq] at hpos

/-- Smooth Bergman Kähler potential on `smoothReinhardtOpen n a` ($\Omega(a)$). -/
noncomputable def smoothBergmanPotentialSmoothMap {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin n)), smoothReinhardtOpen n a; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Complex.bergmanPotential (complexVolume n) (smoothReinhardtDomain n a) z.1,
    by
      intro z
      have hre_pos : 0 <
          (Complex.bergmanKernel (complexVolume n) (smoothReinhardtDomain n a) z.1 z.1).re := by
        rw [re_bergmanKernel_smoothReinhardtDomain_self_eq hn ha_low ha_high z.2]
        have hc0 := smoothConstCoeff_pos hn ha_low ha_high
        have hsum : 0 ≤ ∑ k : Fin n,
            (∫ w in smoothReinhardtDomain n a, ‖w k‖ ^ 2 ∂(complexVolume n))⁻¹ * ‖z.1 k‖ ^ 2 :=
          Finset.sum_nonneg fun k _ ↦
            mul_nonneg (smoothCoordCoeff_pos hn ha_low ha_high k).le (sq_nonneg _)
        linarith
      exact (contMDiffAt_iff_contDiffAt.mpr
        (contDiffAt_bergmanPotential_of_pos (complexVolume n) (isOpen_smoothReinhardtDomain n a)
          z.2 hre_pos)).comp z (contMDiff_subtype_val z)⟩

/-- Bergman Kähler two-form on the smooth-boundary Reinhardt domain `smoothReinhardtOpen n a`. -/
noncomputable def smoothBergmanKahlerForm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (smoothReinhardtOpen n a) :=
  TauCeti.realIDelDelBar (EuclideanSpace ℂ (Fin n))
    (smoothBergmanPotentialSmoothMap hn ha_low ha_high)

private def smoothProjectiveEmbedding (n : ℕ) (a : ℝ) (z : smoothReinhardtOpen n a) :
    ℙ ℂ (Fin (n + 1) → ℂ) :=
  (affineChart (K := ℂ) (0 : Fin (n + 1))).symm
    (linearKernelDiagScale (((complexVolume n).real (smoothReinhardtDomain n a))⁻¹)
      (fun k ↦ (∫ w in smoothReinhardtDomain n a, ‖w k‖ ^ 2 ∂(complexVolume n))⁻¹) z.1)

private lemma isLocalDiffeomorph_smoothProjectiveEmbedding {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    IsLocalDiffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞
      (smoothProjectiveEmbedding n a) :=
  isLocalDiffeomorph_linearKernelEmbedding (smoothReinhardtOpen n a)
    (smoothConstCoeff_pos hn ha_low ha_high) (smoothCoordCoeff_pos hn ha_low ha_high)

private lemma mpullback_smoothProjectiveEmbedding_fubiniStudyKahlerForm {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    TauCeti.SmoothForm.mpullback (smoothProjectiveEmbedding n a)
      ((isLocalDiffeomorph_smoothProjectiveEmbedding hn ha_low ha_high).restrictScalars ℝ).contMDiff
      (TauCeti.fubiniStudyKahlerForm n) =
      smoothBergmanKahlerForm hn ha_low ha_high := by
  let c₀ := ((complexVolume n).real (smoothReinhardtDomain n a))⁻¹
  let c : Fin n → ℝ := fun k ↦ (∫ w in smoothReinhardtDomain n a, ‖w k‖ ^ 2 ∂(complexVolume n))⁻¹
  have hc₀ : 0 < c₀ := smoothConstCoeff_pos hn ha_low ha_high
  have hc : ∀ k, 0 < c k := smoothCoordCoeff_pos hn ha_low ha_high
  let S : smoothReinhardtOpen n a → Fin n → ℂ := fun z ↦ linearKernelDiagScale c₀ c z.1
  have hS_hol : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) ∞ S :=
    ((linearKernelDiagCLE hc₀ hc).contDiff.contMDiff).comp contMDiff_subtype_val
  have hS_real : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ) ∞ S := by
    simpa using hS_hol.restrictScalars ℝ
  have hsplit : TauCeti.SmoothForm.mpullback (smoothProjectiveEmbedding n a)
      ((isLocalDiffeomorph_smoothProjectiveEmbedding hn ha_low ha_high).restrictScalars ℝ).contMDiff
      (TauCeti.fubiniStudyKahlerForm n) =
      TauCeti.SmoothForm.mpullback S hS_real
        (TauCeti.SmoothForm.mpullback (affineChart (K := ℂ) (0 : Fin (n + 1))).symm
          (TauCeti.contMDiff_affineChart_symm_real 0 ∞)
          (TauCeti.fubiniStudyKahlerForm n)) := by
    rw [TauCeti.SmoothForm.mpullback_mpullback]
    ext z v; rfl
  rw [hsplit, mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eq_realIDelDelBar]
  have hdd := TauCeti.mpullback_realIDelDelBar hS_hol (logFsR2SmoothMap n)
  have hsm_eq : TauCeti.SmoothForm.mpullback S hS_real
      (TauCeti.realIDelDelBar (Fin n → ℂ) (logFsR2SmoothMap n)) =
      TauCeti.realIDelDelBar (EuclideanSpace ℂ (Fin n))
        ((logFsR2SmoothMap n).comp ⟨S, by simpa using hS_hol.restrictScalars ℝ⟩) := by
    simpa using hdd
  rw [hsm_eq]
  have hpot : smoothBergmanPotentialSmoothMap hn ha_low ha_high =
      ContMDiffMap.const (Real.log c₀) +
        (logFsR2SmoothMap n).comp ⟨S, by simpa using hS_hol.restrictScalars ℝ⟩ := by
    ext z
    change Complex.bergmanPotential (complexVolume n) (smoothReinhardtDomain n a) z.1 =
      Real.log c₀ + Real.log (TauCeti.fsR2 (linearKernelDiagScale c₀ c z.1))
    rw [Complex.bergmanPotential_def,
      re_bergmanKernel_smoothReinhardtDomain_self_eq hn ha_low ha_high z.2,
      ← fsR2_linearKernelDiagScale hc₀ hc z.1,
      Real.log_mul hc₀.ne' (TauCeti.fsR2_ne_zero _)]
  change _ = TauCeti.realIDelDelBar (EuclideanSpace ℂ (Fin n))
    (smoothBergmanPotentialSmoothMap hn ha_low ha_high)
  rw [hpot, map_add, TauCeti.realIDelDelBar_const, zero_add]

/-- `smoothBergmanKahlerForm` is Kähler on `smoothReinhardtOpen n a`. -/
theorem isKahler_smoothBergmanKahlerForm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    (smoothBergmanKahlerForm hn ha_low ha_high).IsKahler (EuclideanSpace ℂ (Fin n)) := by
  rw [← mpullback_smoothProjectiveEmbedding_fubiniStudyKahlerForm hn ha_low ha_high]
  exact (TauCeti.isKahler_fubiniStudyKahlerForm n).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_smoothProjectiveEmbedding hn ha_low ha_high)

/-- Smooth Bergman Riemannian metric on `smoothReinhardtOpen n a` ($\Omega(a)$). -/
noncomputable def smoothBergmanRiemannianMetric {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (EuclideanSpace ℂ (Fin n))
      (fun z : smoothReinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) :=
  (isKahler_smoothBergmanKahlerForm hn ha_low ha_high).toContMDiffRiemannianMetric

/-- Constant holomorphic sectional curvature equal to `2` on the smooth-boundary Reinhardt domain
`smoothReinhardtOpen n a` ($\Omega(a)$) for `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`.
-/
theorem sectionalCurvature_smoothBergmanRiemannianMetric_J {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    (z : smoothReinhardtOpen n a)
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z} (hv : v ≠ 0) :
    (smoothBergmanRiemannianMetric hn ha_low ha_high).sectionalCurvature z v
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (EuclideanSpace ℂ (Fin n)) (smoothReinhardtOpen n a) z v) = 2 := by
  have hEmb_hol := isLocalDiffeomorph_smoothProjectiveEmbedding hn ha_low ha_high
  let g := smoothBergmanRiemannianMetric hn ha_low ha_high
  let _ : RiemannianBundle
      (fun y : smoothReinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (EuclideanSpace ℂ (Fin n))
      (fun y : smoothReinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 2
      (EuclideanSpace ℂ (Fin n))
      (fun y : smoothReinhardtOpen n a ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hEmb_hol.contMDiff.mdifferentiable (by simp))
  have hisom : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      𝓘(ℝ, Fin n → ℂ) (smoothProjectiveEmbedding n a) :=
    { contMDiff := (hEmb_hol.restrictScalars ℝ).contMDiff
      isInvertible_mfderiv := fun y ↦ (hEmb_hol.restrictScalars ℝ).isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y u w ↦ by
        have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute w
        rw [TauCeti.fubiniStudy_inner_eq_eval₂_J, ← hcomm,
          ← TauCeti.SmoothForm.eval₂_mpullback (smoothProjectiveEmbedding n a)
            (hEmb_hol.restrictScalars ℝ).contMDiff,
          mpullback_smoothProjectiveEmbedding_fubiniStudyKahlerForm hn ha_low ha_high]
        exact (TauCeti.SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner
          (isKahler_smoothBergmanKahlerForm hn ha_low ha_high) y u w).symm }
  have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute v
  have hdf_ne : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, Fin n → ℂ)
      (smoothProjectiveEmbedding n a) z v ≠ 0 := by
    intro h0
    exact hv ((hisom.isInvertible_mfderiv z).injective (h0.trans (map_zero _).symm))
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def,
    ← hisom.sectionalCurvature_mfderiv z v _, hcomm]
  exact TauCeti.sectionalCurvature_fubiniStudy_J (smoothProjectiveEmbedding n a z) hdf_ne

/-! ### Part 7: Unconditional Concrete Witnesses in Complex Dimensions $2$ and $3$ -/

/-- Unconditional concrete witness on $D(5/2) \subset \mathbb{C}^2$ (`n = 2`, `a = 5 / 2`):
`D(5/2)` is unbounded and non-pseudoconvex, its Bergman space has dimension `3`, the origin has a
nonzero tangent vector, and `bergmanRiemannianMetric` has constant holomorphic sectional curvature
`2` everywhere on `reinhardtOpen 2 (5 / 2)`. -/
theorem reinhardtDomain_dim2_witness :
    let hn : 2 ≤ 2 := le_rfl
    let ha_low : 2 / ((2 : ℝ) - 1) < (5 / 2 : ℝ) := by norm_num
    let ha_high : (5 / 2 : ℝ) ≤ 3 / ((2 : ℝ) - 1) := by norm_num
    ¬ Bornology.IsBounded (reinhardtDomain 2 (5 / 2)) ∧
      ¬ Complex.IsPseudoconvex (reinhardtDomain 2 (5 / 2)) ∧
      Module.finrank ℂ (Complex.bergmanSpace (complexVolume 2) (reinhardtDomain 2 (5 / 2))) = 3 ∧
      (∃ (z : reinhardtOpen 2 (5 / 2))
          (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) z), v ≠ 0) ∧
      ∀ (z : reinhardtOpen 2 (5 / 2))
          {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) z}, v ≠ 0 →
        (bergmanRiemannianMetric hn ha_low ha_high).sectionalCurvature z v
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
            (EuclideanSpace ℂ (Fin 2)) (reinhardtOpen 2 (5 / 2)) z v) = 2 := by
  let hn : 2 ≤ 2 := le_rfl
  let ha_low : 2 / ((2 : ℝ) - 1) < (5 / 2 : ℝ) := by norm_num
  let ha_high : (5 / 2 : ℝ) ≤ 3 / ((2 : ℝ) - 1) := by norm_num
  refine ⟨not_isBounded_reinhardtDomain (by omega) (5 / 2),
    not_isPseudoconvex_reinhardtDomain hn (by norm_num),
    finrank_bergmanSpace_reinhardtDomain_eq_succ hn ha_low ha_high,
    ⟨reinhardtZero 2 (5 / 2), (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)), ?_⟩,
    fun z _ hv ↦ sectionalCurvature_bergmanRiemannianMetric_J hn ha_low ha_high z hv⟩
  intro h0
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 0 = 0 :=
    congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
  simp at h1

/-- Unconditional concrete witness on $D(5/4) \subset \mathbb{C}^3$ (`n = 3`, `a = 5 / 4`):
`D(5/4)` is unbounded and non-pseudoconvex, its Bergman space has dimension `4`, and
`bergmanRiemannianMetric` has constant holomorphic sectional curvature `2` and scalar curvature `24`
everywhere on `reinhardtOpen 3 (5 / 4)`. -/
theorem reinhardtDomain_dim3_witness :
    let hn : 2 ≤ 3 := by omega
    let ha_low : 2 / ((3 : ℝ) - 1) < (5 / 4 : ℝ) := by norm_num
    let ha_high : (5 / 4 : ℝ) ≤ 3 / ((3 : ℝ) - 1) := by norm_num
    ¬ Bornology.IsBounded (reinhardtDomain 3 (5 / 4)) ∧
      ¬ Complex.IsPseudoconvex (reinhardtDomain 3 (5 / 4)) ∧
      Module.finrank ℂ (Complex.bergmanSpace (complexVolume 3) (reinhardtDomain 3 (5 / 4))) = 4 ∧
      (∀ (z : reinhardtOpen 3 (5 / 4))
          {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) z}, v ≠ 0 →
        (bergmanRiemannianMetric hn ha_low ha_high).sectionalCurvature z v
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
            (EuclideanSpace ℂ (Fin 3)) (reinhardtOpen 3 (5 / 4)) z v) = 2) ∧
      ∀ z : reinhardtOpen 3 (5 / 4),
        (bergmanRiemannianMetric hn ha_low ha_high).scalarCurvature z = 24 := by
  let hn : 2 ≤ 3 := by omega
  let ha_low : 2 / ((3 : ℝ) - 1) < (5 / 4 : ℝ) := by norm_num
  let ha_high : (5 / 4 : ℝ) ≤ 3 / ((3 : ℝ) - 1) := by norm_num
  refine ⟨not_isBounded_reinhardtDomain (by omega) (5 / 4),
    not_isPseudoconvex_reinhardtDomain hn (by norm_num),
    finrank_bergmanSpace_reinhardtDomain_eq_succ hn ha_low ha_high,
    fun z _ hv ↦ sectionalCurvature_bergmanRiemannianMetric_J hn ha_low ha_high z hv,
    fun z ↦ ?_⟩
  have hsc := scalarCurvature_bergmanRiemannianMetric hn ha_low ha_high z
  norm_num at hsc ⊢
  exact hsc

end Papers.arxiv_2602_13732
end
