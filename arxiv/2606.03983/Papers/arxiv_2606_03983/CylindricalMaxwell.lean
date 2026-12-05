module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import PaperLib.Geometry.DifferentialGeometry.ThreeFormContraction
public import Papers.arxiv_2606_03983.AxisSmoothness
public import Papers.arxiv_2606_03983.Completeness
public import Papers.arxiv_2606_03983.CylindricalCurvature
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Cylindrical Maxwell Equation, Codifferential, and Three-Form Contractions

Formalization of Section 3.1 (`\label{sec:reductionmaxwell}`,
`\eqref{eq:maxred}`, `\eqref{eq:integmaxwellGSS}`, `\eqref{eq:Hsolution}`) and
`\eqref{eq:Hsquared}` of Miguel Pino Carmona, *Cylindrical generalized Ricci solitons in three
dimensions* (`arXiv:2606.03983`).
-/

public section

open Bundle Filter Manifold Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2606_03983

local instance instT2SpaceWithMetricR3Maxwell
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)} :
    T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

/-! ### Part 0: General Coordinate-Free Identities on Oriented 3-Manifolds -/

section ThreeManifoldIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hsp : Type*} [TopologicalSpace Hsp] {I : ModelWithCorners ℝ E Hsp}
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hsp M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma alt3_first_comb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (c₀ c₁ c₂ : ℝ) (b₀ b₁ b₂ v₁ v₂ : V) :
    α ![c₀ • b₀ + c₁ • b₁ + c₂ • b₂, v₁, v₂] =
      c₀ * α ![b₀, v₁, v₂] + c₁ * α ![b₁, v₁, v₂] + c₂ * α ![b₂, v₁, v₂] := by
  have hu (x : V) : ![x, v₁, v₂] = Function.update ![b₀, v₁, v₂] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [hu, α.map_update_add, α.map_update_add, α.map_update_smul, α.map_update_smul,
    α.map_update_smul, ← hu, ← hu, ← hu]; simp [smul_eq_mul]
private lemma hodgeStar_smul_vol (o : TauCeti.Manifold.Orientation I M (Fin 3))
    {H : SmoothForm I M ℝ 3} (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hH : ∀ x, H.1 x = u x • riemannianVolumeForm o x) :
    SmoothForm.hodgeStar o (show 2 + 1 + 0 = 3 by rfl) H = SmoothForm.ofFunction u := by
  ext x v; rw [SmoothForm.coe_hodgeStar, SmoothForm.coe_ofFunction,
    show (H : RoughForm I M ℝ 3) = fun x ↦ u x • riemannianVolumeForm o x from funext hH,
    TauCeti.RoughForm.hodgeStar_smul_riemannianVolumeForm]
private lemma codifferential_add_interior_smul_vol
    (o : TauCeti.Manifold.Orientation I M (Fin 3)) {H : SmoothForm I M ℝ 3}
    (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (hH : ∀ x, H.1 x = u x • riemannianVolumeForm o x) (f : M → ℝ) :
    (SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H).1 +
        RoughForm.interior (mgradient I f) H.1 =
      (riemannianVolumeForm o).interior (fun x ↦ u x • mgradient I f x - mgradient I u x) := by
  have hcod : (SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H).1 =
      -(riemannianVolumeForm o).interior (mgradient I u) := by
    rw [SmoothForm.codifferential_apply o rfl (show 0 + 1 + 2 = 3 by rfl) H,
      hodgeStar_smul_vol o u hH, Submodule.coe_smul,
      show (-1 : ℝ) ^ (3 * (2 + 2) + 1) = -1 by norm_num, neg_one_smul, SmoothForm.coe_hodgeStar,
      TauCeti.mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    exact congrArg Neg.neg
      (TauCeti.RoughForm.hodgeStar_mextDeriv_ofFunction o (show 1 + 2 = 2 + 1 by rfl) u)
  rw [hcod, show H.1 = fun x ↦ u x • riemannianVolumeForm o x from funext hH,
    RoughForm.interior_smul_pointwise, ← RoughForm.interior_smul_field,
    show (fun x ↦ u x • mgradient I f x) = (fun x ↦ u x • mgradient I f x - mgradient I u x) +
      mgradient I u from funext fun _ ↦ (sub_add_cancel _ _).symm, RoughForm.interior_add_field]
  funext x; simp [add_comm]
private lemma codifferential_add_interior_apply_smul_vol
    (o : TauCeti.Manifold.Orientation I M (Fin 3)) {H : SmoothForm I M ℝ 3}
    (u : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (hH : ∀ x, H.1 x = u x • riemannianVolumeForm o x)
    (f : M → ℝ) (p : M) (v w : TangentSpace I p) :
    ((SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H).1 p +
      RoughForm.interior (mgradient I f) H.1 p) ![v, w] =
      riemannianVolumeForm o p ![u p • mgradient I f p - mgradient I u p, v, w] := by
  simpa [RoughForm.interior_apply, show Matrix.vecCons (u p • mgradient I f p - mgradient I u p)
    ![v, w] = ![u p • mgradient I f p - mgradient I u p, v, w] from by ext i; fin_cases i <;> rfl]
    using congrArg (fun α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![v, w])
      (congrFun (codifferential_add_interior_smul_vol o u hH f) p)
private lemma hodgeLaplacian_add_mlieDeriv_eq_mextDeriv
    (o : TauCeti.Manifold.Orientation I M (Fin 3)) (H : SmoothForm I M ℝ 3)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let β : SmoothForm I M ℝ 2 := SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H +
      ⟨RoughForm.interior (mgradient I f) H.1, (H.isSmoothForm.interior
        (contMDiff_mgradient (I := I) (n := ∞) hf)).mem_smoothBundleForms⟩
    (SmoothForm.hodgeLaplacian o (show 3 + 0 = 3 by rfl) H).1 +
      TauCeti.mlieDerivForm (mgradient I f) H.1 = TauCeti.mextDeriv β.1 := by
  intro _ β; rw [SmoothForm.hodgeLaplacian_add_one_zero o rfl H, TauCeti.mextDerivₗ_apply,
    SmoothForm.mlieDerivForm_eq_mextDeriv_interior ((contMDiff_mgradient (I := I) (n := ∞)
      hf).mdifferentiable (by simp)) (SmoothForm.isClosed_of_finrank_le o.card_eq.symm.le H),
    ← TauCeti.mextDerivₗ_apply I 2 β, show β = _ + ⟨_, _⟩ from rfl, map_add,
    SmoothForm.add_toRoughForm, TauCeti.mextDerivₗ_apply, TauCeti.mextDerivₗ_apply]
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma threeFormCircProd_smul_vol_at (o : TauCeti.Manifold.Orientation I M (Fin 3))
    (H : SmoothForm I M ℝ 3) {x : M} {c : ℝ} (hHx : H.1 x = c • riemannianVolumeForm o x)
    (u v : TangentSpace I x) : Manifold.threeFormCircProd I H x u v = c ^ 2 * inner ℝ u v := by
  let _ := o.fact_finrank_tangentSpace x
  let b := (o.orientationAt x).finOrthonormalBasis (by omega) Fact.out
  let vol := riemannianVolumeForm o x
  have h012 : vol ![b 0, b 1, b 2] = 1 := by
    rw [show (![b 0, b 1, b 2] : Fin 3 → _) = b from by ext r; fin_cases r <;> rfl]
    exact TauCeti.riemannianVolumeForm_apply_orthonormal o x b (by simp [b])
  have sw01 {a d e : TangentSpace I x} : vol ![d, a, e] = -vol ![a, d, e] := by
    simpa [show ![a, d, e] ∘ Equiv.swap (0 : Fin 3) 1 = ![d, a, e] from by
      ext r; fin_cases r <;> rfl] using vol.map_swap ![a, d, e] (by decide : (0 : Fin 3) ≠ 1)
  have sw12 {a d e : TangentSpace I x} : vol ![a, e, d] = -vol ![a, d, e] := by
    simpa [show ![a, d, e] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, e, d] from by
      ext r; fin_cases r <;> rfl] using vol.map_swap ![a, d, e] (by decide : (1 : Fin 3) ≠ 2)
  have h102 : vol ![b 1, b 0, b 2] = -1 := by rw [sw01, h012]
  have h021 : vol ![b 0, b 2, b 1] = -1 := by rw [sw12, h012]
  have h120 : vol ![b 1, b 2, b 0] = 1 := by rw [sw12, h102, neg_neg]
  have h201 : vol ![b 2, b 0, b 1] = 1 := by rw [sw01, h021, neg_neg]
  have h210 : vol ![b 2, b 1, b 0] = -1 := by rw [sw12, h201]
  have h00 (y z) : vol ![y, y, z] = 0 := vol.map_eq_zero_of_eq (i := 0) (j := 1) _ rfl (by decide)
  have h02 (y z) : vol ![y, z, y] = 0 := vol.map_eq_zero_of_eq (i := 0) (j := 2) _ rfl (by decide)
  have h12 (y z) : vol ![z, y, y] = 0 := vol.map_eq_zero_of_eq (i := 1) (j := 2) _ rfl (by decide)
  have hrep (w : TangentSpace I x) :
      w = inner ℝ (b 0) w • b 0 + inner ℝ (b 1) w • b 1 + inner ℝ (b 2) w • b 2 := by
    have hr := (b.sum_repr' w).symm; rwa [Fin.sum_univ_three] at hr
  rw [Manifold.threeFormCircProd_eq_sum I H x b u v]; conv_lhs => arg 2; arg 2; rw [hrep u, hrep v]
  simp only [hHx, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    alt3_first_comb, show riemannianVolumeForm o x = vol from rfl, h012, h102, h021, h120, h201,
    h210, h00, h02, h12]
  have hs := b.sum_inner_mul_inner u v; rw [Fin.sum_univ_three] at hs
  rw [show inner ℝ u v = inner ℝ (b 0) u * inner ℝ (b 0) v + inner ℝ (b 1) u * inner ℝ (b 1) v +
    inner ℝ (b 2) u * inner ℝ (b 2) v from by simpa [real_inner_comm (b _)] using hs.symm]; ring
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma threeFormNormSq_smul_vol_at (o : TauCeti.Manifold.Orientation I M (Fin 3))
    (H : SmoothForm I M ℝ 3) {x : M} {c : ℝ} (hHx : H.1 x = c • riemannianVolumeForm o x) :
    Manifold.threeFormNormSq I H x = c ^ 2 := by
  let _ := o.fact_finrank_tangentSpace x
  rw [Manifold.threeFormNormSq_eq_sum_threeFormCircProd I H x
    ((o.orientationAt x).finOrthonormalBasis (by omega) Fact.out)]
  simp [threeFormCircProd_smul_vol_at o H hHx]

end ThreeManifoldIdentities

/-! ### Part 1: Canonical Orientations and Volume Forms on `ℝ³` -/

section OrientationsAndVolumes

private abbrev R3 := ℝ × ℝ × ℝ
private abbrev J3 := 𝓘(ℝ, R3)

private lemma finrank_R3 : Module.finrank ℝ R3 = 3 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
private lemma tsVec_fromTangentSpace_symm (p v : R3) :
    tsVec p ((NormedSpace.fromTangentSpace p).symm v) = v :=
  (NormedSpace.fromTangentSpace p).apply_symm_apply v
private lemma tsVec_apply (p : R3) (v : TangentSpace J3 p) : tsVec p v = v :=
  tsVec_fromTangentSpace_symm p v
private lemma coordVolForm_e0 {p : R3} {x : ℝ} {v : Fin 3 → TangentSpace J3 p}
    (h0 : tsVec p (v 0) = (x, 0, 0)) : coordVolForm.1 p v =
      x * ((tsVec p (v 1)).2.1 * (tsVec p (v 2)).2.2 -
        (tsVec p (v 1)).2.2 * (tsVec p (v 2)).2.1) := by
  rw [coordVolForm_apply, h0]; ring

private def stdR3Basis : Module.Basis (Fin 3) ℝ R3 := Module.Basis.ofEquivFun
  { toFun := fun v ↦ ![v.1, v.2.1, v.2.2], invFun := fun c ↦ (c 0, c 1, c 2)
    left_inv := fun _ ↦ rfl, right_inv := fun c ↦ by ext i; fin_cases i <;> rfl
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
private lemma stdR3Basis_apply :
    (stdR3Basis : Fin 3 → R3) = ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
  funext i; apply stdR3Basis.equivFun.injective; rw [stdR3Basis, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> (ext j; fin_cases j <;> rfl)
private lemma stdR3Basis_det_eq_coordVolForm (p : R3) (v : Fin 3 → TangentSpace J3 p) :
    stdR3Basis.det (fun i ↦ tsVec p (v i)) = coordVolForm.1 p v := by
  rw [stdR3Basis.det_apply, Matrix.det_fin_three, coordVolForm_apply]
  have hc (j : Fin 3) : stdR3Basis.toMatrix (fun i ↦ tsVec p (v i)) 0 j = (tsVec p (v j)).1 ∧
      stdR3Basis.toMatrix (fun i ↦ tsVec p (v i)) 1 j = (tsVec p (v j)).2.1 ∧
      stdR3Basis.toMatrix (fun i ↦ tsVec p (v i)) 2 j = (tsVec p (v j)).2.2 := by
    rw [Module.Basis.toMatrix_apply, stdR3Basis]; exact ⟨rfl, rfl, rfl⟩
  simp only [hc 0, hc 1, hc 2]; ring

/-- Canonical orientation on `ℝ × ℝ × ℝ` induced by `![(1, 0, 0), (0, 1, 0), (0, 0, 1)]`. -/
def stdR3Orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (Fin 3) :=
  TauCeti.Manifold.Orientation.model stdR3Basis.orientation (by rw [finrank_R3, Fintype.card_fin])

/-- Pullback orientation on `TauCeti.WithMetric g` for any smooth metric `g` on `ℝ × ℝ × ℝ`. -/
def withMetricR3Orientation
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.WithMetric g) (Fin 3) :=
  TauCeti.Manifold.Orientation.pullback stdR3Orientation
    (TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1))
    (fun _ ↦ ⟨.refl ℝ _, by rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; rfl⟩)
    (by rw [finrank_R3, Fintype.card_fin])

@[simp]
theorem withMetricR3Orientation_orientationAt
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)) (x : TauCeti.WithMetric g) :
    (withMetricR3Orientation g).orientationAt x =
      stdR3Orientation.orientationAt (0 : ℝ × ℝ × ℝ) := by
  let lhs : _root_.Orientation ℝ R3 (Fin 3) := (withMetricR3Orientation g).orientationAt x
  have hL : Orientation.map (Fin 3) (LinearEquiv.refl ℝ R3) lhs = stdR3Basis.orientation :=
    (TauCeti.Manifold.Orientation.map_orientationAt_pullback stdR3Orientation _ _ _ x (.refl ℝ _)
      (by rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; rfl)).trans
      (TauCeti.Manifold.Orientation.orientationAt_model _ _ x.ofWithMetric)
  rw [Orientation.map_refl, Equiv.refl_apply] at hL
  exact hL.trans (TauCeti.Manifold.Orientation.orientationAt_model
    stdR3Basis.orientation (by rw [finrank_R3, Fintype.card_fin]) (0 : R3)).symm

/-- Canonical orientation on `SolitonManifold hk hC`. -/
def solitonOrientation {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) (Fin 3) :=
  withMetricR3Orientation (solitonCartMetric hk hC)

private lemma tsVec_ofWithMetric
    {g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)}
    (p : TauCeti.WithMetric g) (v : TangentSpace J3 p) :
    tsVec p.ofWithMetric (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p v) =
      tangentSpaceCastModel J3 p v := by
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact tsVec_apply p.ofWithMetric (tangentSpaceCastModel J3 p v)
private lemma withMetricR3_basis_orientation
    {g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)}
    (p : TauCeti.WithMetric g) (b : Module.Basis (Fin 3) ℝ (TangentSpace J3 p))
    (hdet : 0 < stdR3Basis.det (fun i ↦ tsVec p.ofWithMetric
      (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (b i)))) :
    b.orientation = (withMetricR3Orientation g).orientationAt p := by
  rw [withMetricR3Orientation_orientationAt]; let bR3 : Module.Basis (Fin 3) ℝ R3 := b
  have hR : (stdR3Orientation.orientationAt (0 : R3) : _root_.Orientation ℝ R3 (Fin 3)) =
      stdR3Basis.orientation := TauCeti.Manifold.Orientation.orientationAt_model
    stdR3Basis.orientation (by rw [finrank_R3, Fintype.card_fin]) (0 : R3)
  change bR3.orientation = (stdR3Orientation.orientationAt (0 : R3) : _root_.Orientation ℝ R3 _)
  rw [hR, eq_comm, stdR3Basis.orientation_eq_iff_det_pos]
  rwa [show (bR3 : Fin 3 → R3) = fun i ↦ tsVec p.ofWithMetric (mfderiv J3 J3
    TauCeti.WithMetric.ofWithMetric p (b i)) from
    funext fun i ↦ (tsVec_ofWithMetric p (b i)).symm]

section DiagModelOrientVol

variable {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t)

/-- Canonical orientation on `DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos`. -/
def diagModelOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ)
      (DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) (Fin 3) :=
  withMetricR3Orientation (diagModelMetric hΦ hΨ hΦ_pos hΨ_pos)

@[simp]
theorem diagModelOrientation_orientationAt (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :
    (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos).orientationAt p =
      stdR3Orientation.orientationAt (0 : ℝ × ℝ × ℝ) :=
  withMetricR3Orientation_orientationAt _ p

private lemma diagModelOrthonormalBasis_tsVec (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :
    let b := diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p
    tsVec p.ofWithMetric (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (b 0)) = (1, 0, 0) ∧
      tsVec p.ofWithMetric (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (b 1)) =
        (0, (Φ p.ofWithMetric.1)⁻¹, 0) ∧
      tsVec p.ofWithMetric (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (b 2)) =
        (0, 0, (Ψ p.ofWithMetric.1)⁻¹) := by
  have h (w : R3) : tsVec p.ofWithMetric (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p
      (constField hΦ hΨ hΦ_pos hΨ_pos w p)) = w := by
    rw [tsVec_ofWithMetric]; simp [constField_apply]
  exact ⟨by simpa using h _, by simpa using h _, by simpa using h _⟩

/-- The orthonormal frame `diagModelOrthonormalBasis p` is positively oriented for
`diagModelOrientation`. -/
theorem diagModelOrthonormalBasis_orientation (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :
    (diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p).toBasis.orientation =
      (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos).orientationAt p := by
  refine withMetricR3_basis_orientation p _ ?_
  obtain ⟨hb0, hb1, hb2⟩ := diagModelOrthonormalBasis_tsVec hΦ hΨ hΦ_pos hΨ_pos p
  rw [stdR3Basis_det_eq_coordVolForm, coordVolForm_e0 (by simpa using hb0)]
  simp only [OrthonormalBasis.coe_toBasis, hb1, hb2, mul_zero, sub_zero, one_mul]
  exact mul_pos (inv_pos.mpr (hΦ_pos _)) (inv_pos.mpr (hΨ_pos _))

/-- Explicit Riemannian volume form on `DiagModelManifold`: `vol = Φ(t) Ψ(t) dt ∧ dθ ∧ dz`. -/
theorem riemannianVolumeForm_diagModel (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    riemannianVolumeForm (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos) p v =
      Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1 * coordVolForm.1 p.ofWithMetric
        (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
          TauCeti.WithMetric.ofWithMetric p (v i)) := by
  let b := diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p
  let α : TangentSpace J3 p [⋀^Fin 3]→L[ℝ] ℝ := ((Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1) •
    (coordVolForm.1 p.ofWithMetric : TangentSpace J3 p.ofWithMetric [⋀^Fin 3]→L[ℝ]
      ℝ)).compContinuousLinearMap (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p)
  have hα : α b = 1 := by
    obtain ⟨hb0, hb1, hb2⟩ := diagModelOrthonormalBasis_tsVec hΦ hΨ hΦ_pos hΨ_pos p
    simp only [α, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [show (⇑(mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p) ∘ ⇑b) = fun i ↦ mfderiv J3 J3
      TauCeti.WithMetric.ofWithMetric p (b i) from rfl, coordVolForm_e0 hb0, hb1, hb2]
    simp; field_simp [(hΦ_pos _).ne', (hΨ_pos _).ne']
  exact DFunLike.congr_fun (TauCeti.eq_riemannianVolumeForm_of_apply_orthonormal _ p α b
    (diagModelOrthonormalBasis_orientation hΦ hΨ hΦ_pos hΨ_pos p) hα).symm v

end DiagModelOrientVol

private lemma cylToCart_coordVolForm (p : R3) (v : Fin 3 → TangentSpace J3 p) :
    coordVolForm.1 (cylToCart p) (fun i ↦ mfderiv J3 J3 cylToCart p (v i)) =
      p.1 * coordVolForm.1 p v := by
  rw [coordVolForm_apply, coordVolForm_apply]; simp only [tsVec_apply]
  simp only [mfderiv_cylToCart_apply]
  have hdet (a b c d : ℝ) : (a * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * b) *
        (c * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * d) -
      (c * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * d) *
        (a * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * b) = p.1 * (a * d - c * b) := by
    linear_combination p.1 * (a * d - c * b) * Real.cos_sq_add_sin_sq p.2.1
  rw [hdet, hdet, hdet]; ring
private lemma mfderiv_toWithMetric_cylToCart_apply
    {g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)}
    (p : R3) (v : TangentSpace J3 p) :
    mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) p v =
      mfderiv J3 J3 cylToCart p v := by
  rw [mfderiv_comp p (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
    (contMDiff_cylToCart.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric]; rfl
private lemma toWithMetric_cylToCart_mfderiv_isInvertible
    {g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)}
    {p : R3} (hp : p.1 ≠ 0) :
    (mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) p).IsInvertible := by
  have hsc := Real.cos_sq_add_sin_sq p.2.1
  let inv : R3 →ₗ[ℝ] R3 :=
    { toFun := fun w ↦ (Real.cos p.2.1 * w.1 + Real.sin p.2.1 * w.2.1,
        (-Real.sin p.2.1 / p.1) * w.1 + (Real.cos p.2.1 / p.1) * w.2.1, w.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  let L : R3 ≃L[ℝ] R3 := LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (fderiv ℝ cylToCart p).toLinearMap, invFun := inv
      left_inv := fun v ↦ by
        change inv (fderiv ℝ cylToCart p v) = v; rw [fderiv_cylToCart_apply]
        ext <;> simp only [inv, LinearMap.coe_mk, AddHom.coe_mk] <;>
          [linear_combination v.1 * hsc; (field_simp [hp]; linear_combination p.1 * v.2.1 * hsc)]
      right_inv := fun v ↦ by
        change fderiv ℝ cylToCart p (inv v) = v; rw [fderiv_cylToCart_apply]
        ext <;> simp only [inv, LinearMap.coe_mk, AddHom.coe_mk] <;>
          [(field_simp [hp]; linear_combination v.1 * hsc);
            (field_simp [hp]; linear_combination v.2.1 * hsc)] }
  rw [mfderiv_comp p (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
    (contMDiff_cylToCart.mdifferentiableAt (by simp))]
  exact (by rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨.refl ℝ _, rfl⟩ :
    (mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g) (cylToCart p)).IsInvertible).comp
    ⟨((NormedSpace.fromTangentSpace p).trans L).trans
      (NormedSpace.fromTangentSpace (cylToCart p)).symm, by ext1 v; rw [mfderiv_eq_fderiv]; rfl⟩

section CartCylOrientVol

variable {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
  (hcond : AxisMetricSmoothCond φ ψ)

/-- Canonical orientation on `WithMetric (cartCylMetric φ ψ hφ hψ hcond)`. -/
def cartCylOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ)
      (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)) (Fin 3) :=
  withMetricR3Orientation (cartCylMetric φ ψ hφ hψ hcond)

@[simp]
theorem cartCylOrientation_orientationAt
    (p : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)) :
    (cartCylOrientation hφ hψ hcond).orientationAt p =
      stdR3Orientation.orientationAt (0 : ℝ × ℝ × ℝ) :=
  withMetricR3Orientation_orientationAt _ p

/-- Off-axis Riemannian volume form on `CartCylManifold`: at `cylToCart (t, θ, z)` (`t > 0`),
evaluating on the pushforwards of `(v₀, v₁, v₂)` gives `φ(t) ψ(t) (dx ∧ dy ∧ dz)(v₀, v₁, v₂)`. -/
theorem riemannianVolumeForm_cartCyl_cylToCart
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t, θ, z)) :
    riemannianVolumeForm (cartCylOrientation hφ hψ hcond)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z)))
        (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘ cylToCart)
          (t, θ, z) (v i)) =
      φ t * ψ t * coordVolForm.1 (t, θ, z) v := by
  let g := cartCylMetric φ ψ hφ hψ hcond
  let q := TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, z))
  let push := mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) (t, θ, z)
  let e : Fin 3 → TangentSpace J3 (t, θ, z) := fun i ↦ (NormedSpace.fromTangentSpace
    (t, θ, z)).symm (![(1, 0, 0), (0, (φ t)⁻¹, 0), (0, 0, (ψ t)⁻¹)] i)
  let bv : Fin 3 → TangentSpace J3 q := fun i ↦ push (e i)
  have hm (w : TangentSpace J3 (t, θ, z)) :
      mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric q (push w) =
        mfderiv J3 J3 cylToCart (t, θ, z) w :=
    (TauCeti.WithMetric.mfderiv_ofWithMetric_apply _ _).trans
      (mfderiv_toWithMetric_cylToCart_apply _ w)
  have hφp := hcond.2.2.2.2.2.1 t ht; have hψp := hcond.2.2.2.2.2.2 t
  have hon : Orthonormal ℝ bv := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [real_inner_comm, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.ofWithMetric_toWithMetric, hm (e i), hm (e j),
      cartCylMetric_pullback_cylToCart φ ψ hφ hψ hcond (t, θ, z)]
    fin_cases i <;> fin_cases j <;> simp [e, NormedSpace.fromTangentSpace_symm_apply] <;>
      field_simp [hφp.ne', hψp.ne']
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace J3 q) := OrthonormalBasis.mk hon (le_of_eq
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank <| by
      rw [Fintype.card_fin, (LinearEquiv.finrank_eq
        (tangentSpaceCastModel J3 q).toLinearEquiv).trans finrank_R3]).symm)
  have hb_eq : (b.toBasis : Fin 3 → TangentSpace J3 q) = fun i ↦ push (e i) := funext fun i ↦ by
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_mk]; rfl
  have he_vol : coordVolForm.1 (t, θ, z) e = (φ t)⁻¹ * (ψ t)⁻¹ := by
    rw [coordVolForm_e0 (tsVec_fromTangentSpace_symm (t, θ, z) _)]
    simp [e, tsVec_fromTangentSpace_symm]
  have hbo : b.toBasis.orientation = (cartCylOrientation hφ hψ hcond).orientationAt q := by
    refine withMetricR3_basis_orientation _ _ ?_
    rw [stdR3Basis_det_eq_coordVolForm, hb_eq, show (fun i ↦ mfderiv J3 J3
      TauCeti.WithMetric.ofWithMetric q (push (e i))) = fun i ↦ mfderiv J3 J3 cylToCart (t, θ, z)
      (e i) from funext fun i ↦ hm (e i), cylToCart_coordVolForm, he_vol]
    exact mul_pos ht (mul_pos (inv_pos.mpr hφp) (inv_pos.mpr hψp))
  let α₀ : TangentSpace J3 q [⋀^Fin 3]→L[ℝ] ℝ := (coordVolForm.1 (cylToCart (t, θ, z)) :
    TangentSpace J3 (cylToCart (t, θ, z)) [⋀^Fin 3]→L[ℝ] ℝ).compContinuousLinearMap
      (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric q)
  have hα₀ (w : Fin 3 → TangentSpace J3 (t, θ, z)) :
      α₀ (fun i ↦ push (w i)) = t * coordVolForm.1 (t, θ, z) w := by
    simp only [α₀, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [show (⇑(mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric q) ∘ fun i ↦ push (w i)) =
      fun i ↦ mfderiv J3 J3 cylToCart (t, θ, z) (w i) from funext fun i ↦ hm (w i),
      cylToCart_coordVolForm]
  have hα : ((φ t * ψ t / t) • α₀) b = 1 := by
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      show (b : Fin 3 → _) = fun i ↦ push (e i) from hb_eq, hα₀, he_vol]
    field_simp [ht.ne', hφp.ne', hψp.ne']
  rw [DFunLike.congr_fun (TauCeti.eq_riemannianVolumeForm_of_apply_orthonormal _ q
    ((φ t * ψ t / t) • α₀) b hbo hα).symm (fun i ↦ push (v i)),
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, hα₀]
  field_simp [ht.ne']

/-- Off-axis Riemannian volume form on `CartCylManifold` evaluated on `(∂_t, ∂_θ, ∂_z)` equals
`φ(t) * ψ(t)`. -/
theorem riemannianVolumeForm_cartCyl_cylToCart_basis {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    riemannianVolumeForm (cartCylOrientation hφ hψ hcond)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z)))
        (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘ cylToCart)
          (t, θ, z) ((NormedSpace.fromTangentSpace (t, θ, z)).symm
            (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i))) = φ t * ψ t := by
  rw [riemannianVolumeForm_cartCyl_cylToCart hφ hψ hcond ht θ z,
    coordVolForm_e0 (tsVec_fromTangentSpace_symm (t, θ, z) _)]
  simp [tsVec_fromTangentSpace_symm]

end CartCylOrientVol

end OrientationsAndVolumes

/-! ### Shared Coordinate-Frame Exterior Derivative on `ℝ³` -/

section R3ExtDeriv

private lemma mdifferentiableAt_const_R3 (w p : R3) : MDifferentiableAt J3 J3.tangent
    (fun q : R3 ↦ (⟨q, (NormedSpace.fromTangentSpace q).symm w⟩ : TangentBundle J3 R3)) p := by
  have hcont : ContMDiffAt J3 J3.tangent ∞
      (fun q : R3 ↦ (⟨q, (NormedSpace.fromTangentSpace q).symm w⟩ : TangentBundle J3 R3)) p := by
    rw [Bundle.contMDiffAt_section_iff]
    exact (contMDiffAt_const (c := w)).congr_of_eventuallyEq <| Eventually.of_forall fun y ↦ by
      dsimp only; rw [TangentBundle.trivializationAt_apply]
      simp [chartAt_self_eq, fderivWithin_univ, NormedSpace.fromTangentSpace_symm_apply]
  exact hcont.mdifferentiableAt (by simp)
private lemma mlieBracket_const_R3 (u v : R3) (p : R3) :
    VectorField.mlieBracket J3 (fun q : R3 ↦ (NormedSpace.fromTangentSpace q).symm u)
      (fun q : R3 ↦ (NormedSpace.fromTangentSpace q).symm v) p = 0 := by
  symm; refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt (I := J3) (x := p)
    (mdifferentiableAt_const_R3 u p) (mdifferentiableAt_const_R3 v p) ?_
  have hz (w : R3) : (fun y : R3 ↦ mvfderiv J3 (extChartAt J3 p) y
      ((NormedSpace.fromTangentSpace y).symm w)) = fun _ ↦ w := funext fun y ↦ by
    rw [show (⇑(extChartAt J3 p) : R3 → R3) = id from by ext1 x; simp, mvfderiv_eq_fderiv,
      fderiv_id]; exact (NormedSpace.fromTangentSpace y).apply_symm_apply w
  rw [hz v, hz u]; simp only [mvfderiv_const, zero_apply, map_zero, sub_self]
private lemma mextDeriv_cylB_constFrame (β : SmoothForm J3 R3 ℝ 2) (b : ℝ → ℝ) {s : Set R3}
    {p₀ : R3} (hs : s ∈ 𝓝 p₀) (hb : DifferentiableAt ℝ b p₀.1) (hβ : ∀ q ∈ s, ∀ u₁ u₂ : R3,
      β.1 q ![(NormedSpace.fromTangentSpace q).symm u₁,
        (NormedSpace.fromTangentSpace q).symm u₂] = b q.1 * (u₁.2.1 * u₂.2.2 - u₁.2.2 * u₂.2.1)) :
    TauCeti.mextDeriv β.1 p₀ ![(NormedSpace.fromTangentSpace p₀).symm (1, 0, 0),
        (NormedSpace.fromTangentSpace p₀).symm (0, 1, 0),
        (NormedSpace.fromTangentSpace p₀).symm (0, 0, 1)] = deriv b p₀.1 := by
  let cVec : Fin 3 → R3 := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let V : Fin 3 → (q : R3) → TangentSpace J3 q :=
    fun i q ↦ (NormedSpace.fromTangentSpace q).symm (cVec i)
  have hext := TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero (β.mdifferentiableAt p₀)
    (fun i ↦ mdifferentiableAt_const_R3 (cVec i) p₀) (fun i j ↦ mlieBracket_const_R3 _ _ p₀)
  rw [show (V · p₀) = ![V 0 p₀, V 1 p₀, V 2 p₀] from by ext i; fin_cases i <;> rfl,
    Fin.sum_univ_three] at hext
  have hev (k : Fin 3) (u₁ u₂ : R3) (c : ℝ → ℝ) (hrm : ∀ q, k.removeNth (V · q) =
      ![(NormedSpace.fromTangentSpace q).symm u₁, (NormedSpace.fromTangentSpace q).symm u₂])
      (hc : ∀ q ∈ s, b q.1 * (u₁.2.1 * u₂.2.2 - u₁.2.2 * u₂.2.1) = c q.1) :
      (fun q : R3 ↦ β.1 q (k.removeNth (V · q))) =ᶠ[𝓝 p₀] fun q ↦ c q.1 := by
    filter_upwards [hs] with q hq; rw [hrm q, hβ q hq u₁ u₂, hc q hq]
  have hev0 := hev 0 (0, 1, 0) (0, 0, 1) b
    (fun _ ↦ by ext i; fin_cases i <;> rfl) fun _ _ ↦ by ring
  have hev1 := hev 1 (1, 0, 0) (0, 0, 1) (fun _ ↦ 0)
    (fun _ ↦ by ext i; fin_cases i <;> rfl) fun _ _ ↦ by ring
  have hev2 := hev 2 (1, 0, 0) (0, 1, 0) (fun _ ↦ 0)
    (fun _ ↦ by ext i; fin_cases i <;> rfl) fun _ _ ↦ by ring
  dsimp only [V] at hev0 hev1 hev2
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    Even.neg_one_pow (by decide : Even 2), hev0.mvfderiv_eq, hev1.mvfderiv_eq, hev2.mvfderiv_eq,
    mvfderiv_const, zero_apply, neg_zero, add_zero] at hext
  rw [mvfderiv_eq_fderiv, show (fun q : R3 ↦ b q.1) = b ∘ Prod.fst from rfl,
    (hb.hasDerivAt.comp_hasFDerivAt p₀ hasFDerivAt_fst).fderiv] at hext
  exact hext.trans (by simp [cVec])
private lemma maxwell_pullback_constFrame
    {g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)}
    (o : TauCeti.Manifold.Orientation J3 (TauCeti.WithMetric g) (Fin 3))
    (H : SmoothForm J3 (TauCeti.WithMetric g) ℝ 3) {fM : TauCeti.WithMetric g → ℝ}
    (hfM : ContMDiff J3 𝓘(ℝ) ∞ fM) (φ : R3 → TauCeti.WithMetric g) (hφ : ContMDiff J3 J3 ∞ φ)
    (b : ℝ → ℝ) {s : Set R3} {p₀ : R3} (hs : s ∈ 𝓝 p₀) (hb : DifferentiableAt ℝ b p₀.1)
    (hβ : ∀ q ∈ s, ∀ u₁ u₂ : R3, ((SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H).1
        (φ q) + RoughForm.interior (mgradient J3 fM) H.1 (φ q))
        ![mfderiv J3 J3 φ q ((NormedSpace.fromTangentSpace q).symm u₁),
          mfderiv J3 J3 φ q ((NormedSpace.fromTangentSpace q).symm u₂)] =
      b q.1 * (u₁.2.1 * u₂.2.2 - u₁.2.2 * u₂.2.1)) :
    ((SmoothForm.hodgeLaplacian o (show 3 + 0 = 3 by rfl) H).1 (φ p₀) +
      TauCeti.mlieDerivForm (mgradient J3 fM) H.1 (φ p₀))
      ![mfderiv J3 J3 φ p₀ ((NormedSpace.fromTangentSpace p₀).symm (1, 0, 0)),
        mfderiv J3 J3 φ p₀ ((NormedSpace.fromTangentSpace p₀).symm (0, 1, 0)),
        mfderiv J3 J3 φ p₀ ((NormedSpace.fromTangentSpace p₀).symm (0, 0, 1))] =
      deriv b p₀.1 := by
  let _ : IsManifold J3 (∞ + 1) (TauCeti.WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let β : SmoothForm J3 (TauCeti.WithMetric g) ℝ 2 :=
    SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H + ⟨RoughForm.interior
      (mgradient J3 fM) H.1, (H.isSmoothForm.interior
        (contMDiff_mgradient (I := J3) (n := ∞) hfM)).mem_smoothBundleForms⟩
  have hval := mextDeriv_cylB_constFrame (SmoothForm.mpullback φ hφ β) b hs hb fun q hq u₁ u₂ ↦ by
    rw [SmoothForm.mpullback_apply]
    exact (congrArg _ (by ext i; fin_cases i <;> rfl)).trans (hβ q hq u₁ u₂)
  let v0 : R3 → TangentSpace J3 p₀ := (NormedSpace.fromTangentSpace p₀).symm
  let f0 : Fin 3 → TangentSpace J3 p₀ := ![v0 (1, 0, 0), v0 (0, 1, 0), v0 (0, 0, 1)]
  have hmp := congrArg (fun (α : SmoothForm J3 R3 ℝ (2 + 1)) ↦ α.1 p₀ f0)
    (SmoothForm.mextDerivₗ_mpullback φ hφ 2 β)
  rw [TauCeti.mextDerivₗ_apply, SmoothForm.mpullback_apply, TauCeti.mextDerivₗ_apply,
    show (fun i ↦ mfderiv J3 J3 φ p₀ (f0 i)) = ![mfderiv J3 J3 φ p₀ (v0 (1, 0, 0)),
      mfderiv J3 J3 φ p₀ (v0 (0, 1, 0)), mfderiv J3 J3 φ p₀ (v0 (0, 0, 1))] from by
      ext i; fin_cases i <;> rfl] at hmp
  change ((SmoothForm.hodgeLaplacian o _ H).1 +
    TauCeti.mlieDerivForm (mgradient J3 fM) H.1) (φ p₀) _ = _
  rw [congrFun (hodgeLaplacian_add_mlieDeriv_eq_mextDeriv o H hfM) (φ p₀)]
  exact hmp.symm.trans hval

end R3ExtDeriv

/-! ### Part 2: `DiagModelManifold` Maxwell Reduction (`§3.1`, `\eqref{eq:Hsquared}`) -/

section DiagModelMaxwell

private def radialMapR3 (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p : ℝ × ℝ × ℝ ↦ h p.1, (hh.comp contDiff_fst).contMDiff⟩

variable {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t)

private abbrev DiagM := DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos
private def radialMapDiag (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) :
    C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ u p.ofWithMetric.1,
    ((hu.comp contDiff_fst).contMDiff).comp TauCeti.WithMetric.contMDiff_ofWithMetric⟩

/-- The smooth `3`-form `H = h(t) dt ∧ dθ ∧ dz` on `DiagModelManifold`. -/
def diagModelThreeForm (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) ℝ 3 :=
  SmoothForm.mpullback TauCeti.WithMetric.ofWithMetric TauCeti.WithMetric.contMDiff_ofWithMetric
    (SmoothForm.funSMulₗ (radialMapR3 h hh) coordVolForm)

@[simp]
theorem diagModelThreeForm_apply (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh).1 p v =
      h p.ofWithMetric.1 * coordVolForm.1 p.ofWithMetric (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
        𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.WithMetric.ofWithMetric p (v i)) := by
  rw [diagModelThreeForm, SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ]; simp [radialMapR3]

/-- On `DiagModelManifold`, `h(t) dt ∧ dθ ∧ dz = (h(t) / (Φ(t) Ψ(t))) vol`. -/
theorem diagModel_threeForm_eq_smul_vol (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :
    (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh).1 p =
      (h p.ofWithMetric.1 / (Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1)) •
        riemannianVolumeForm (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos) p := by
  ext v; rw [diagModelThreeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    riemannianVolumeForm_diagModel hΦ hΨ hΦ_pos hΨ_pos p v]
  field_simp [(hΦ_pos _).ne', (hΨ_pos _).ne']

private lemma contDiff_diagModel_u {Φ Ψ h : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun t ↦ h t / (Φ t * Ψ t)) :=
  hh.div (hΦ.mul hΨ) fun t ↦ mul_ne_zero (hΦ_pos t).ne' (hΨ_pos t).ne'

/-- Hodge star of `h(t) dt ∧ dθ ∧ dz` on `DiagModelManifold`: `⋆H = h / (Φ Ψ)`. -/
theorem diagModel_hodgeStar_threeForm (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    SmoothForm.hodgeStar (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
        (show 2 + 1 + 0 = 3 by rfl) (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh) =
      SmoothForm.ofFunction
        (⟨fun p ↦ h p.ofWithMetric.1 / (Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1),
          (((hh.div (hΦ.mul hΨ) fun t ↦ mul_ne_zero (hΦ_pos t).ne' (hΨ_pos t).ne').comp
            contDiff_fst).contMDiff).comp TauCeti.WithMetric.contMDiff_ofWithMetric⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos; 𝓘(ℝ, ℝ), ℝ⟯) :=
  hodgeStar_smul_vol (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
    (radialMapDiag hΦ hΨ hΦ_pos hΨ_pos _ (contDiff_diagModel_u hΦ hΨ hΦ_pos hΨ_pos hh))
    (diagModel_threeForm_eq_smul_vol hΦ hΨ hΦ_pos hΨ_pos h hh)

/-- Reduced gauge `2`-form `δ^g H + ι_{∇f} H` on `DiagModelManifold` (`\eqref{eq:maxred}`). -/
theorem diagModel_codifferential_add_interior_apply (h f : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f)
    (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    let H := diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh
    let fM : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos → ℝ := fun q ↦ f q.ofWithMetric.1
    let u : ℝ → ℝ := fun s ↦ h s / (Φ s * Ψ s)
    let t := p.ofWithMetric.1
    let v' := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v
    let w' := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w
    ((SmoothForm.codifferential (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
        (show 2 + 1 + 0 = 3 by rfl) H).1 p +
      RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) fM) H.1 p) ![v, w] =
      (-deriv u t * (Φ t * Ψ t) + h t * deriv f t) * (v'.2.1 * w'.2.2 - v'.2.2 * w'.2.1) := by
  intro H fM u t v' w'; have hu := contDiff_diagModel_u hΦ hΨ hΦ_pos hΨ_pos hh
  let uMap := radialMapDiag hΦ hΨ hΦ_pos hΨ_pos u hu
  let cVec := constField hΦ hΨ hΦ_pos hΨ_pos (u t * deriv f t - deriv u t, 0, 0) p
  have hv_tan : uMap p • mgradient J3 fM p - mgradient J3 uMap p = cVec := by
    apply (tangentSpaceCastModel J3 p).injective; dsimp only [cVec]
    rw [show (uMap : DiagM hΦ hΨ hΦ_pos hΨ_pos → ℝ) = fun q ↦ u q.ofWithMetric.1 from rfl,
      diagModel_mgradient_radial hΦ hΨ hΦ_pos hΨ_pos hf p,
      diagModel_mgradient_radial hΦ hΨ hΦ_pos hΨ_pos hu p]
    simp only [map_sub, map_smul, constField_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp [t, u]
  have hc0 : tsVec p.ofWithMetric (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p cVec) =
      (u t * deriv f t - deriv u t, 0, 0) := by
    rw [tsVec_ofWithMetric]; simp [cVec, constField_apply]
  rw [codifferential_add_interior_apply_smul_vol (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
      uMap (diagModel_threeForm_eq_smul_vol hΦ hΨ hΦ_pos hΨ_pos h hh) fM p v w, hv_tan,
    riemannianVolumeForm_diagModel hΦ hΨ hΦ_pos hΨ_pos p, coordVolForm_e0 hc0,
    show (![cVec, v, w] : Fin 3 → _) 1 = v from rfl,
    show (![cVec, v, w] : Fin 3 → _) 2 = w from rfl,
    tsVec_ofWithMetric p v, tsVec_ofWithMetric p w]
  change Φ t * Ψ t * _ = _
  linear_combination (v'.2.1 * w'.2.2 - v'.2.2 * w'.2.1) * deriv f t *
    div_mul_cancel₀ (h t) (mul_ne_zero (hΦ_pos t).ne' (hΨ_pos t).ne')

private lemma contDiff_diagB {Φ Ψ h f : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞
      (fun s ↦ -deriv (fun r ↦ h r / (Φ r * Ψ r)) s * (Φ s * Ψ s) + h s * deriv f s) :=
  (((contDiff_infty_iff_deriv.mp (contDiff_diagModel_u hΦ hΨ hΦ_pos hΨ_pos hh)).2.neg).mul
    (hΦ.mul hΨ)).add (hh.mul (contDiff_infty_iff_deriv.mp hf).2)

/-- Evaluating the Maxwell operator `Δ^g H + L_{∇f} H` on `(∂_t, ∂_θ, ∂_z)` on
`DiagModelManifold` gives `b'(t)`. -/
theorem diagModel_maxwell_apply_constField (h f : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :
    let H := diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh
    let fM : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos → ℝ := fun q ↦ f q.ofWithMetric.1
    let u : ℝ → ℝ := fun s ↦ h s / (Φ s * Ψ s)
    ((SmoothForm.hodgeLaplacian (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
        (show 3 + 0 = 3 by rfl) H).1 p +
      TauCeti.mlieDerivForm (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) fM) H.1 p)
      ![constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p,
        constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0) p,
        constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1) p] =
      deriv (fun s ↦ -deriv u s * (Φ s * Ψ s) + h s * deriv f s) p.ofWithMetric.1 := by
  intro H fM u; let b : ℝ → ℝ := fun s ↦ -deriv u s * (Φ s * Ψ s) + h s * deriv f s
  have hfM : ContMDiff J3 𝓘(ℝ) ∞ fM :=
    ((hf.comp contDiff_fst).contMDiff).comp TauCeti.WithMetric.contMDiff_ofWithMetric
  let φ_d : R3 → DiagM hΦ hΨ hΦ_pos hΨ_pos := TauCeti.WithMetric.toWithMetric _
  have hmf (q w : R3) : mfderiv J3 J3 φ_d q ((NormedSpace.fromTangentSpace q).symm w) =
      constField hΦ hΨ hΦ_pos hΨ_pos w (φ_d q) := by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply, constField_apply]; rfl
  have hres := maxwell_pullback_constFrame (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos) H hfM
    φ_d TauCeti.WithMetric.contMDiff_toWithMetric b univ_mem
    (((contDiff_diagB hΦ hΨ hΦ_pos hΨ_pos hh hf).differentiable (by simp)) p.ofWithMetric.1)
    fun q _ u₁ u₂ ↦ by
      have hc := diagModel_codifferential_add_interior_apply hΦ hΨ hΦ_pos hΨ_pos h f hh hf (φ_d q)
        (constField hΦ hΨ hΦ_pos hΨ_pos u₁ (φ_d q)) (constField hΦ hΨ hΦ_pos hΨ_pos u₂ (φ_d q))
      dsimp only at hc; rw [hmf, hmf]; dsimp only [H, fM, b, u]; simpa [constField_apply] using hc
  simpa only [hmf, TauCeti.WithMetric.toWithMetric_ofWithMetric] using hres

private lemma diagModel_maxwell_pt_eq_zero_iff (h f : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hf : ContDiff ℝ ∞ f) (p : DiagM hΦ hΨ hΦ_pos hΨ_pos) :
    (SmoothForm.hodgeLaplacian (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
        (show 3 + 0 = 3 by rfl) (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh)).1 p +
      TauCeti.mlieDerivForm (mgradient J3 fun q : DiagM hΦ hΨ hΦ_pos hΨ_pos ↦ f q.ofWithMetric.1)
        (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh).1 p = 0 ↔
      deriv (fun s ↦ -deriv (fun r ↦ h r / (Φ r * Ψ r)) s * (Φ s * Ψ s) + h s * deriv f s)
        p.ofWithMetric.1 = 0 := by
  constructor
  · intro hp; have hev := congrArg (fun α : TangentSpace J3 p [⋀^Fin 3]→L[ℝ] ℝ ↦
        α ![constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p, constField hΦ hΨ hΦ_pos hΨ_pos
          (0, 1, 0) p, constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1) p]) hp
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hev
    rwa [diagModel_maxwell_apply_constField hΦ hΨ hΦ_pos hΨ_pos h f hh hf p] at hev
  · intro hd; ext v
    let bp : Module.Basis (Fin 3) ℝ (TangentSpace J3 p) :=
      stdR3Basis.map (tangentSpaceCastModel J3 p).symm.toLinearEquiv
    rw [ContinuousAlternatingMap.apply_eq_det_mul _ bp v, show (bp : Fin 3 → TangentSpace J3 p) =
        ![constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p, constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0) p,
          constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1) p] from by
      ext i; simp only [bp, Module.Basis.coe_map, ContinuousLinearEquiv.coe_toLinearEquiv,
        Function.comp_apply, stdR3Basis_apply]; fin_cases i <;> simp [constField_apply],
      diagModel_maxwell_apply_constField hΦ hΨ hΦ_pos hΨ_pos h f hh hf p, hd, mul_zero]; rfl

/-- **Global Maxwell reduction on `DiagModelManifold` (`\eqref{eq:integmaxwellGSS}`)**:
`Δ^g H + L_{∇f} H = 0` iff `-u'(t) Φ(t) Ψ(t) + h(t) f'(t)` is globally constant. -/
theorem diagModel_maxwell_eq_zero_iff (h f : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) :
    let H := diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh
    let fM : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos → ℝ := fun q ↦ f q.ofWithMetric.1
    let u : ℝ → ℝ := fun s ↦ h s / (Φ s * Ψ s)
    ((SmoothForm.hodgeLaplacian (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
        (show 3 + 0 = 3 by rfl) H).1 +
      TauCeti.mlieDerivForm (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) fM) H.1 = 0) ↔
      ∃ ρ : ℝ, ∀ t : ℝ, -deriv u t * (Φ t * Ψ t) + h t * deriv f t = ρ := by
  intro H fM u; let b : ℝ → ℝ := fun s ↦ -deriv u s * (Φ s * Ψ s) + h s * deriv f s
  constructor
  · intro hmax; refine ⟨b 0, fun t ↦ is_const_of_deriv_eq_zero (fun s ↦
      ((contDiff_diagB hΦ hΨ hΦ_pos hΨ_pos hh hf).differentiable (by simp)) s) (fun s ↦
      (diagModel_maxwell_pt_eq_zero_iff hΦ hΨ hΦ_pos hΨ_pos h f hh hf
        (TauCeti.WithMetric.toWithMetric _ (s, 0, 0))).mp
        (congrFun hmax (TauCeti.WithMetric.toWithMetric _ (s, 0, 0)))) t 0⟩
  · rintro ⟨ρ, hρ⟩; funext p
    refine (diagModel_maxwell_pt_eq_zero_iff hΦ hΨ hΦ_pos hΨ_pos h f hh hf p).mpr ?_
    rw [show (fun s ↦ -deriv u s * (Φ s * Ψ s) + h s * deriv f s) = fun _ ↦ ρ from
      funext hρ]; simp

/-- **Local interval Maxwell reduction on `DiagModelManifold`**: on `Ioo a c`,
`Δ^g H + L_{∇f} H = 0` iff `-u'(t) Φ(t) Ψ(t) + h(t) f'(t)` is constant on `Ioo a c`. -/
theorem diagModel_maxwell_eq_zero_on_Ioo_iff (h f : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) (a c : ℝ) :
    let H := diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh
    let fM : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos → ℝ := fun q ↦ f q.ofWithMetric.1
    let u : ℝ → ℝ := fun s ↦ h s / (Φ s * Ψ s)
    (∀ p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos, p.ofWithMetric.1 ∈ Ioo a c →
      (SmoothForm.hodgeLaplacian (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
        (show 3 + 0 = 3 by rfl) H).1 p +
        TauCeti.mlieDerivForm (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) fM) H.1 p = 0) ↔
      ∃ ρ : ℝ, ∀ t ∈ Ioo a c, -deriv u t * (Φ t * Ψ t) + h t * deriv f t = ρ := by
  intro H fM u; let b : ℝ → ℝ := fun s ↦ -deriv u s * (Φ s * Ψ s) + h s * deriv f s
  constructor
  · intro hmax; by_cases hlt : a < c
    · obtain ⟨t₀, ht₀⟩ : (Ioo a c).Nonempty := ⟨(a + c) / 2, by constructor <;> linarith⟩
      refine ⟨b t₀, fun t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun s _ ↦
        (((contDiff_diagB hΦ hΨ hΦ_pos hΨ_pos hh hf).differentiable (by simp))
          s).differentiableWithinAt) (fun s hs ↦ (diagModel_maxwell_pt_eq_zero_iff hΦ hΨ hΦ_pos
        hΨ_pos h f hh hf (TauCeti.WithMetric.toWithMetric _ (s, 0, 0))).mp (hmax _ hs)) ht ht₀⟩
    · exact ⟨0, fun _ ht ↦ absurd (ht.1.trans ht.2) hlt⟩
  · rintro ⟨ρ, hρ⟩ p hp; rw [diagModel_maxwell_pt_eq_zero_iff hΦ hΨ hΦ_pos hΨ_pos h f hh hf p,
      (Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a c,
        isOpen_Ioo.mem_nhds hp, fun s hs ↦ hρ s hs⟩) : deriv b p.ofWithMetric.1 = _)]; simp

/-- Pointwise circular contraction `H ∘_g H` on `DiagModelManifold` (`\eqref{eq:Hsquared}`). -/
theorem diagModel_threeFormCircProd_eq (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    Manifold.threeFormCircProd 𝓘(ℝ, ℝ × ℝ × ℝ)
        (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh) p v w =
      (h p.ofWithMetric.1 / (Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1)) ^ 2 * inner ℝ v w :=
  threeFormCircProd_smul_vol_at (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
    (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh)
    (diagModel_threeForm_eq_smul_vol hΦ hΨ hΦ_pos hΨ_pos h hh p) v w

/-- Pointwise squared norm `|H|_g^2` on `DiagModelManifold`. -/
theorem diagModel_threeFormNormSq_eq (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :
    Manifold.threeFormNormSq 𝓘(ℝ, ℝ × ℝ × ℝ)
        (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh) p =
      (h p.ofWithMetric.1 / (Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1)) ^ 2 :=
  threeFormNormSq_smul_vol_at (diagModelOrientation hΦ hΨ hΦ_pos hΨ_pos)
    (diagModelThreeForm hΦ hΨ hΦ_pos hΨ_pos h hh)
    (diagModel_threeForm_eq_smul_vol hΦ hΨ hΦ_pos hΨ_pos h hh p)

end DiagModelMaxwell

/-! ### Part 3: `CartCylManifold` Maxwell Reduction, Lemma 3.1, and `\eqref{eq:Hsolution}` -/

section CartCylMaxwell

variable {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
  (hcond : AxisMetricSmoothCond φ ψ)

/-- Smooth Cartesian `3`-form pulled back to `TauCeti.WithMetric (cartCylMetric φ ψ ...)`. -/
def cartCylThreeFormWithMetric (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (h3 : AxisThreeFormSmoothCond h) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)) ℝ 3 :=
  SmoothForm.mpullback TauCeti.WithMetric.ofWithMetric TauCeti.WithMetric.contMDiff_ofWithMetric
    (cartCylThreeForm h hh h3)

@[simp]
theorem cartCylThreeFormWithMetric_apply (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (h3 : AxisThreeFormSmoothCond h) (p : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))
    (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 p v =
      (cartCylThreeForm h hh h3).1 p.ofWithMetric (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
        𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.WithMetric.ofWithMetric p (v i)) :=
  SmoothForm.mpullback_apply _ _ _ p v

/-- Smooth radial dilaton potential pulled back to `WithMetric (cartCylMetric φ ψ ...)`. -/
def cartCylPotentialWithMetric (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpot : AxisPotentialSmoothCond f) :
    TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) → ℝ :=
  fun y ↦ cartCylPotential f hf hpot y.ofWithMetric

theorem cartCylPotentialWithMetric_def (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpot : AxisPotentialSmoothCond f) :
    cartCylPotentialWithMetric hφ hψ hcond f hf hpot =
      fun y ↦ cartCylPotential f hf hpot y.ofWithMetric :=
  funext (cartCylPotentialWithMetric.eq_def hφ hψ hcond f hf hpot)

@[simp]
theorem cartCylPotentialWithMetric_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpot : AxisPotentialSmoothCond f) (y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)) :
    cartCylPotentialWithMetric hφ hψ hcond f hf hpot y =
      cartCylPotential f hf hpot y.ofWithMetric :=
  cartCylPotentialWithMetric.eq_def hφ hψ hcond f hf hpot y

theorem contMDiff_cartCylPotentialWithMetric (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpot : AxisPotentialSmoothCond f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (cartCylPotentialWithMetric hφ hψ hcond f hf hpot) := by
  rw [cartCylPotentialWithMetric_def]
  exact (contMDiff_cartCylPotential f hf hpot).comp TauCeti.WithMetric.contMDiff_ofWithMetric

theorem cartCylPotentialWithMetric_cylToCart (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpot : AxisPotentialSmoothCond f) (t θ z : ℝ) :
    cartCylPotentialWithMetric hφ hψ hcond f hf hpot
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z))) =
      f t := by
  rw [cartCylPotentialWithMetric_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  exact cartCylPotential_cylToCart f hf hpot t θ z

section CartCylPrivate

private def cartCylRadDenom (s : ℝ) : ℝ :=
  (odd_contDiff_factor hφ hcond.1).2.choose s * (even_contDiff_factor hψ hcond.2.1).choose s
private lemma cartCylRadDenom_pos {s : ℝ} (hs : 0 ≤ s) : 0 < cartCylRadDenom hφ hψ hcond s := by
  refine mul_pos ?_ ?_
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [(odd_contDiff_factor hφ hcond.1).2.choose_spec.2.2, hcond.2.2.2.1]; norm_num
    · have hfac := (odd_contDiff_factor hφ hcond.1).2.choose_spec.2.1 (Real.sqrt s)
      rw [Real.sq_sqrt hs] at hfac
      exact (pos_iff_pos_of_mul_pos
        (hfac ▸ hcond.2.2.2.2.2.1 _ (Real.sqrt_pos.mpr hs_pos))).mp (Real.sqrt_pos.mpr hs_pos)
  · have hfac := (even_contDiff_factor hψ hcond.2.1).choose_spec.2 (Real.sqrt s)
    rw [Real.sq_sqrt hs] at hfac; exact hfac ▸ hcond.2.2.2.2.2.2 (Real.sqrt s)

variable {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h)

private def cartCylUrad (t : ℝ) : ℝ :=
  (odd_contDiff_factor hh h3.1).2.choose (t ^ 2) / cartCylRadDenom hφ hψ hcond (t ^ 2)
private lemma contDiff_cartCylUrad : ContDiff ℝ ∞ (cartCylUrad hφ hψ hcond hh h3) :=
  ((odd_contDiff_factor hh h3.1).2.choose_spec.1.comp (contDiff_id.pow 2)).div
    (((odd_contDiff_factor hφ hcond.1).2.choose_spec.1.mul
      (even_contDiff_factor hψ hcond.2.1).choose_spec.1).comp (contDiff_id.pow 2))
    fun t ↦ (cartCylRadDenom_pos hφ hψ hcond (sq_nonneg t)).ne'
private lemma axisPotentialSmoothCond_cartCylUrad :
    AxisPotentialSmoothCond (cartCylUrad hφ hψ hcond hh h3) :=
  axisPotentialSmoothCond_of_even (contDiff_cartCylUrad hφ hψ hcond hh h3) fun t ↦ by
    simp [cartCylUrad]
private lemma cartCylUrad_eq_div {t : ℝ} (ht : t ≠ 0) :
    cartCylUrad hφ hψ hcond hh h3 t = h t / (φ t * ψ t) := by
  have hsq : t * cartCylRadDenom hφ hψ hcond (t ^ 2) = φ t * ψ t := by
    dsimp only [cartCylRadDenom]
    rw [← mul_assoc, ← (odd_contDiff_factor hφ hcond.1).2.choose_spec.2.1 t,
      ← (even_contDiff_factor hψ hcond.2.1).choose_spec.2 t]
  dsimp only [cartCylUrad]; rw [← hsq, (odd_contDiff_factor hh h3.1).2.choose_spec.2.1 t]
  field_simp [ht, (cartCylRadDenom_pos hφ hψ hcond (sq_nonneg t)).ne']
private lemma cartCylUrad_eventuallyEq_div {t : ℝ} (ht : 0 < t) :
    (fun s ↦ h s / (φ s * ψ s)) =ᶠ[𝓝 t] cartCylUrad hφ hψ hcond hh h3 :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds ht, fun _ hs ↦
    (cartCylUrad_eq_div hφ hψ hcond hh h3 (ne_of_gt hs)).symm⟩
private def cartCylUMap :
    C^∞⟮J3, TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨cartCylPotentialWithMetric hφ hψ hcond _ (contDiff_cartCylUrad hφ hψ hcond hh h3)
    (axisPotentialSmoothCond_cartCylUrad hφ hψ hcond hh h3),
    contMDiff_cartCylPotentialWithMetric hφ hψ hcond _ _ _⟩
private lemma cartCylUMap_cylToCart (t θ z : ℝ) :
    cartCylUMap hφ hψ hcond hh h3 (TauCeti.WithMetric.toWithMetric
      (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z))) =
      cartCylUrad hφ hψ hcond hh h3 t :=
  cartCylPotentialWithMetric_cylToCart hφ hψ hcond _
    (contDiff_cartCylUrad hφ hψ hcond hh h3)
    (axisPotentialSmoothCond_cartCylUrad hφ hψ hcond hh h3) t θ z

end CartCylPrivate

private lemma eq_toWithMetric_cylToCart_of_offAxis
    (g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x))
    {q : TauCeti.WithMetric g} (hq : (q.ofWithMetric.1, q.ofWithMetric.2.1) ≠ (0, 0)) :
    ∃ (t : ℝ) (_ : 0 < t) (θ : ℝ),
      q = TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, q.ofWithMetric.2.2)) := by
  let t := cylRad q.ofWithMetric; let w : ℂ := ⟨q.ofWithMetric.1, q.ofWithMetric.2.1⟩
  have ht_pos : 0 < t := lt_of_le_of_ne (cylRad_nonneg _) fun ht0 ↦ hq <| by
    have hsq := (cylRad_sq q.ofWithMetric).symm
    rw [show cylRad q.ofWithMetric = 0 from ht0.symm, zero_pow two_ne_zero] at hsq
    exact Prod.ext (by nlinarith) (by nlinarith)
  have hnorm : ‖w‖ = t := by
    dsimp only [t, w]
    rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq (cylRad_nonneg _), cylRad_sq]
    ring_nf
  refine ⟨t, ht_pos, Complex.arg w, TauCeti.WithMetric.ofWithMetric_injective ?_⟩
  rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]
  change (q.ofWithMetric.1, q.ofWithMetric.2.1, q.ofWithMetric.2.2) =
    (t * Real.cos (Complex.arg w), t * Real.sin (Complex.arg w), q.ofWithMetric.2.2)
  simp only [← hnorm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]; rfl

private lemma dense_offAxis_withMetric
    (g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)) :
    Dense {p : TauCeti.WithMetric g | (p.ofWithMetric.1, p.ofWithMetric.2.1) ≠ (0, 0)} := by
  have hd : Dense {p : R3 | (p.1, p.2.1) ≠ (0, 0)} := Metric.dense_iff.mpr fun p ε hε ↦ by
    by_cases hxy : (p.1, p.2.1) = (0, 0)
    · refine ⟨(p.1 + ε / 2, p.2.1, p.2.2), ?_, fun h ↦ by
          have := congrArg Prod.fst h; have := congrArg Prod.fst hxy; linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, hε, and_true]
      rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · exact ⟨p, Metric.mem_ball_self hε, hxy⟩
  rw [show {p : TauCeti.WithMetric g | (p.ofWithMetric.1, p.ofWithMetric.2.1) ≠ (0, 0)} =
      (TauCeti.WithMetric.homeomorph g).symm '' {p : R3 | (p.1, p.2.1) ≠ (0, 0)} from by
    ext p; simp only [Set.mem_ofPred_eq, mem_image, TauCeti.WithMetric.coe_homeomorph_symm]
    exact ⟨fun h ↦ ⟨p.ofWithMetric, h, TauCeti.WithMetric.toWithMetric_ofWithMetric g p⟩,
      fun ⟨q, hq, e⟩ ↦ by simpa [← e, TauCeti.WithMetric.ofWithMetric_toWithMetric] using hq⟩]
  exact (TauCeti.WithMetric.homeomorph g).symm.surjective.denseRange.dense_image
    (TauCeti.WithMetric.homeomorph g).symm.continuous hd

private lemma cartCylThreeFormWithMetric_eq_smul_vol_of_u
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h) (p) :
    (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 p =
      cartCylUMap hφ hψ hcond hh h3 p •
        riemannianVolumeForm (cartCylOrientation hφ hψ hcond) p := by
  let g := cartCylMetric φ ψ hφ hψ hcond; let M := TauCeti.WithMetric g
  let o := cartCylOrientation hφ hψ hcond; let uMap := cartCylUMap hφ hψ hcond hh h3
  let rhsForm : SmoothForm J3 M ℝ 3 := SmoothForm.funSMulₗ uMap
    ⟨riemannianVolumeForm o, (TauCeti.isSmoothForm_riemannianVolumeForm o).mem_smoothBundleForms⟩
  have h_off : ∀ q ∈ {q : M | (q.ofWithMetric.1, q.ofWithMetric.2.1) ≠ (0, 0)},
      (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 q = rhsForm.1 q := by
    rintro q hq; obtain ⟨t, ht, θ, hq_eq⟩ := eq_toWithMetric_cylToCart_of_offAxis g hq; rw [hq_eq]
    let pt := (t, θ, q.ofWithMetric.2.2)
    let p₀ := TauCeti.WithMetric.toWithMetric g (cylToCart pt)
    let push := mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) pt
    obtain ⟨E_inv, hE_inv⟩ :=
      toWithMetric_cylToCart_mfderiv_isInvertible (g := g) (p := pt) ht.ne'
    ext v; rw [show v = fun i ↦ push (E_inv.symm (v i)) from funext fun i ↦ by
      dsimp only [push]; rw [← hE_inv]; exact (E_inv.apply_symm_apply (v i)).symm]
    have hL := mpullback_cylToCart_cartCylThreeForm h hh h3 pt (fun i ↦ E_inv.symm (v i))
    rw [SmoothForm.mpullback_apply] at hL
    change (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 p₀
      (fun i ↦ push (E_inv.symm (v i))) = rhsForm.1 p₀ (fun i ↦ push (E_inv.symm (v i)))
    rw [cartCylThreeFormWithMetric_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      show (fun i ↦ mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p₀ (push (E_inv.symm (v i)))) =
        fun i ↦ mfderiv J3 J3 cylToCart pt (E_inv.symm (v i)) from funext fun i ↦ by
        dsimp only [push]; rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
          mfderiv_toWithMetric_cylToCart_apply], hL]
    dsimp only [rhsForm, pt]
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      show uMap p₀ = cartCylUrad hφ hψ hcond hh h3 t from
        cartCylUMap_cylToCart hφ hψ hcond hh h3 t θ q.ofWithMetric.2.2,
      cartCylUrad_eq_div hφ hψ hcond hh h3 ht.ne',
      riemannianVolumeForm_cartCyl_cylToCart hφ hψ hcond ht θ q.ofWithMetric.2.2]
    field_simp [(hcond.2.2.2.2.2.1 t ht).ne', (hcond.2.2.2.2.2.2 t).ne']
  have hgl := congrArg (fun (α : SmoothForm J3 M ℝ 3) ↦ α.1 p)
    (SmoothBundleForm.eq_of_forall_mem_dense (dense_offAxis_withMetric g) h_off)
  dsimp only [rhsForm] at hgl; rwa [SmoothForm.coe_funSMulₗ] at hgl

/-- **Global smooth volume-form factorization on `CartCylManifold`**:
`cartCylThreeFormWithMetric` equals `u_cart • riemannianVolumeForm cartCylOrientation` globally
on all of `ℝ³`, where `u_cart` is `C^∞` everywhere and equals `h t / (φ t * ψ t)` off-axis. -/
theorem cartCyl_threeForm_eq_smul_vol
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h) :
    ∃ u : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ u ∧
      (∀ p, (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 p =
        u p • riemannianVolumeForm (cartCylOrientation hφ hψ hcond) p) ∧
      (∀ {t : ℝ}, 0 < t → ∀ θ z : ℝ,
        u (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z))) = h t / (φ t * ψ t)) :=
  ⟨cartCylUMap hφ hψ hcond hh h3, (cartCylUMap hφ hψ hcond hh h3).contMDiff,
    cartCylThreeFormWithMetric_eq_smul_vol_of_u hφ hψ hcond h hh h3, fun {t} ht θ z ↦ by
      rw [cartCylUMap_cylToCart]; exact cartCylUrad_eq_div hφ hψ hcond hh h3 ht.ne'⟩

/-- Pointwise circular contraction `H ∘_g H` on `CartCylManifold` off-axis (`t > 0`). -/
theorem cartCyl_threeFormCircProd_cylToCart
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)
      (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z)))) :
    Manifold.threeFormCircProd 𝓘(ℝ, ℝ × ℝ × ℝ) (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z)))
        v w = (h t / (φ t * ψ t)) ^ 2 * inner ℝ v w := by
  obtain ⟨u, _, hvol, hcyl⟩ := cartCyl_threeForm_eq_smul_vol hφ hψ hcond h hh h3
  rw [threeFormCircProd_smul_vol_at (cartCylOrientation hφ hψ hcond) _ (hvol _) v w, hcyl ht θ z]

/-- Pointwise squared norm `|H|_g^2` on `CartCylManifold` off-axis (`t > 0`). -/
theorem cartCyl_threeFormNormSq_cylToCart
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    Manifold.threeFormNormSq 𝓘(ℝ, ℝ × ℝ × ℝ) (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z))) =
      (h t / (φ t * ψ t)) ^ 2 := by
  obtain ⟨u, _, hvol, hcyl⟩ := cartCyl_threeForm_eq_smul_vol hφ hψ hcond h hh h3
  rw [threeFormNormSq_smul_vol_at (cartCylOrientation hφ hψ hcond) _ (hvol _), hcyl ht θ z]

section CartCylMain

variable (h f : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h)
  (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)

/-- Off-axis reduced gauge `2`-form `(δ^g H + ι_{∇f} H)` on `CartCylManifold`
(`\eqref{eq:maxred}`). -/
theorem cartCyl_codifferential_add_interior_cylToCart {t : ℝ} (ht : 0 < t) (θ z : ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t, θ, z)) :
    let g := cartCylMetric φ ψ hφ hψ hcond
    let H_M := cartCylThreeFormWithMetric hφ hψ hcond h hh h3
    let f_M := cartCylPotentialWithMetric hφ hψ hcond f hf hpot
    let p := TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, z))
    let push := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) (t, θ, z)
    ((SmoothForm.codifferential (cartCylOrientation hφ hψ hcond)
        (show 2 + 1 + 0 = 3 by rfl) H_M).1 p +
      RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) f_M) H_M.1 p) ![push v, push w] =
      (-deriv (fun s ↦ h s / (φ s * ψ s)) t * (φ t * ψ t) + h t * deriv f t) *
        (tsVec (t, θ, z) v).2.1 * (tsVec (t, θ, z) w).2.2 -
      (-deriv (fun s ↦ h s / (φ s * ψ s)) t * (φ t * ψ t) + h t * deriv f t) *
        (tsVec (t, θ, z) v).2.2 * (tsVec (t, θ, z) w).2.1 := by
  intro g H_M f_M p push
  let u_rad := cartCylUrad hφ hψ hcond hh h3; let uMap := cartCylUMap hφ hψ hcond hh h3
  let v0 : R3 → TangentSpace J3 (t, θ, z) := (NormedSpace.fromTangentSpace (t, θ, z)).symm
  have hvec_0 : uMap p • mgradient J3 f_M p - mgradient J3 uMap p =
      push (v0 (u_rad t * deriv f t - deriv u_rad t, 0, 0)) := by
    have hgf : mgradient J3 f_M p = push (v0 (deriv f t, 0, 0)) := by
      dsimp only [f_M]; rw [cartCylPotentialWithMetric_def]
      exact cartCyl_mgradient_potential hφ hψ hcond hf hpot ht θ z
    have hgu : mgradient J3 uMap p = push (v0 (deriv u_rad t, 0, 0)) := by
      change mgradient J3 (cartCylPotentialWithMetric hφ hψ hcond u_rad
        (contDiff_cartCylUrad hφ hψ hcond hh h3)
        (axisPotentialSmoothCond_cartCylUrad hφ hψ hcond hh h3)) p = _
      rw [cartCylPotentialWithMetric_def]
      exact cartCyl_mgradient_potential hφ hψ hcond _ _ ht θ z
    rw [hgf, hgu, cartCylUMap_cylToCart, ← map_smul, ← map_sub]
    congr 1; apply (NormedSpace.fromTangentSpace (t, θ, z)).injective
    simp only [v0, map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp [u_rad]
  rw [codifferential_add_interior_apply_smul_vol (cartCylOrientation hφ hψ hcond) uMap
      (cartCylThreeFormWithMetric_eq_smul_vol_of_u hφ hψ hcond h hh h3) f_M p (push v) (push w),
    show ![uMap p • mgradient J3 f_M p - mgradient J3 uMap p, push v, push w] =
      fun i ↦ push (![v0 (u_rad t * deriv f t - deriv u_rad t, 0, 0), v, w] i) from
      by ext i; fin_cases i <;> [exact hvec_0; rfl; rfl],
    riemannianVolumeForm_cartCyl_cylToCart hφ hψ hcond ht θ z,
    coordVolForm_e0 (tsVec_fromTangentSpace_symm (t, θ, z) _),
    show (![v0 (u_rad t * deriv f t - deriv u_rad t, 0, 0), v, w] : Fin 3 → _) 1 = v from rfl,
    show (![v0 (u_rad t * deriv f t - deriv u_rad t, 0, 0), v, w] : Fin 3 → _) 2 = w from rfl,
    (cartCylUrad_eventuallyEq_div hφ hψ hcond hh h3 ht).deriv_eq]
  dsimp only [u_rad]; rw [cartCylUrad_eq_div hφ hψ hcond hh h3 ht.ne']
  field_simp [(hcond.2.2.2.2.2.1 t ht).ne', (hcond.2.2.2.2.2.2 t).ne']; ring

private def cartCylB (s : ℝ) : ℝ :=
  -deriv (cartCylUrad hφ hψ hcond hh h3) s * (φ s * ψ s) + h s * deriv f s
private lemma contDiff_cartCylB (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cartCylB hφ hψ hcond h f hh h3) :=
  (((contDiff_infty_iff_deriv.mp (contDiff_cartCylUrad hφ hψ hcond hh h3)).2.neg).mul
    (hφ.mul hψ)).add (hh.mul (contDiff_infty_iff_deriv.mp hf).2)
private lemma maxwellCoeff_eq_zero_pos
    (hmax : (SmoothForm.hodgeLaplacian (cartCylOrientation hφ hψ hcond) (show 3 + 0 = 3 by rfl)
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)).1 + TauCeti.mlieDerivForm
        (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 = 0) :
    ∀ t > 0, -deriv (fun s ↦ h s / (φ s * ψ s)) t * (φ t * ψ t) + h t * deriv f t = 0 := by
  let g := cartCylMetric φ ψ hφ hψ hcond
  let H_M := cartCylThreeFormWithMetric hφ hψ hcond h hh h3
  let ψ_cyl : R3 → TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g ∘ cylToCart
  let b_rad := cartCylB hφ hψ hcond h f hh h3
  have hb_rad := contDiff_cartCylB hφ hψ hcond h f hh h3 hf
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ t > 0, b_rad t = ρ := by
    refine ⟨b_rad 1, fun t ht ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s _ ↦ ((hb_rad.differentiable (by simp)) s).differentiableWithinAt)
      (fun s hs ↦ ?_) ht zero_lt_one⟩
    have hval := maxwell_pullback_constFrame (cartCylOrientation hφ hψ hcond) H_M
      (contMDiff_cartCylPotentialWithMetric hφ hψ hcond f hf hpot) ψ_cyl
      (TauCeti.WithMetric.contMDiff_toWithMetric.comp contMDiff_cylToCart) b_rad (p₀ := (s, 0, 0))
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hs)
      ((hb_rad.differentiable (by simp)) s) fun q hq u₁ u₂ ↦ by
      have hc := cartCyl_codifferential_add_interior_cylToCart hφ hψ hcond h f hh h3 hf hpot
        hq q.2.1 q.2.2 ((NormedSpace.fromTangentSpace q).symm u₁)
        ((NormedSpace.fromTangentSpace q).symm u₂)
      dsimp only [ψ_cyl, H_M, g, Function.comp_def] at hc ⊢
      rw [show (q.1, q.2.1, q.2.2) = q from rfl] at hc; rw [hc]
      simp only [tsVec_fromTangentSpace_symm, b_rad, cartCylB,
        (cartCylUrad_eventuallyEq_div hφ hψ hcond hh h3 hq).deriv_eq]; ring
    have hp₀ := congrFun hmax (ψ_cyl (s, 0, 0)); simp only [Pi.add_apply, Pi.zero_apply] at hp₀
    change ((SmoothForm.hodgeLaplacian (cartCylOrientation hφ hψ hcond) _ H_M).1
      (ψ_cyl (s, 0, 0)) + TauCeti.mlieDerivForm (mgradient J3 _) H_M.1
      (ψ_cyl (s, 0, 0))) _ = _ at hval
    rw [← hval, hp₀]; rfl
  have hlim2 : Tendsto b_rad (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto b_rad (𝓝[>] 0) (𝓝 (b_rad 0)) :=
      (hb_rad.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have hb0 : b_rad 0 = 0 := by simp [b_rad, cartCylB, hcond.2.2.1, h3.2]
    rwa [hb0] at h0
  intro t ht; rw [(cartCylUrad_eventuallyEq_div hφ hψ hcond hh h3 ht).deriv_eq]
  exact (hρ t ht).trans (tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact (hρ s hs).symm)) hlim2)

/-- **Explicit integration of the cylindrical Maxwell equation (`\eqref{eq:Hsolution}`)**:
any smooth diagonal cylindrical solution to `Δ^g H + L_{∇f} H = 0` satisfies
`h(t) = k * exp(f(t)) * φ(t) * ψ(t)` for some constant `k ∈ ℝ` and all `t ∈ ℝ`. -/
theorem h_eq_exp_mul_of_maxwell
    (hmax : (SmoothForm.hodgeLaplacian (cartCylOrientation hφ hψ hcond) (show 3 + 0 = 3 by rfl)
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)).1 + TauCeti.mlieDerivForm
        (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 = 0) :
    ∃ k : ℝ, ∀ t : ℝ, h t = k * Real.exp (f t) * φ t * ψ t := by
  have hb_zero := maxwellCoeff_eq_zero_pos hφ hψ hcond h f hh h3 hf hpot hmax
  let u_rad := cartCylUrad hφ hψ hcond hh h3
  have hu_rad := contDiff_cartCylUrad hφ hψ hcond hh h3
  let q : ℝ → ℝ := fun t ↦ u_rad t * Real.exp (-f t)
  have hq_diff : ContDiff ℝ ∞ q := hu_rad.mul (Real.contDiff_exp.comp hf.neg)
  have hq_deriv : ∀ t ∈ Ioi (0 : ℝ), deriv q t = 0 := fun t (ht : 0 < t) ↦ by
    have h1 := ((hu_rad.differentiable (by simp)) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ Real.exp (-f s)) (-deriv f t * Real.exp (-f t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-f t)).comp t ((hf.differentiable (by simp)) t).hasDerivAt.neg
    rw [show q = u_rad * fun s ↦ Real.exp (-f s) from rfl, (h1.mul h2).deriv]
    have hbt := hb_zero t ht
    rw [(cartCylUrad_eventuallyEq_div hφ hψ hcond hh h3 ht).deriv_eq] at hbt
    have hφψ_ne := mul_ne_zero (hcond.2.2.2.2.2.1 t ht).ne' (hcond.2.2.2.2.2.2 t).ne'
    have hmul : u_rad t * (φ t * ψ t) = h t := by
      dsimp only [u_rad]
      rw [cartCylUrad_eq_div hφ hψ hcond hh h3 ht.ne', div_mul_cancel₀ _ hφψ_ne]
    rw [mul_right_cancel₀ hφψ_ne (by linear_combination -hbt - deriv f t * hmul :
      deriv u_rad t * (φ t * ψ t) = u_rad t * deriv f t * (φ t * ψ t))]; ring
  refine ⟨q 1, fun t ↦ ?_⟩
  have hpos_eq : ∀ s > 0, h s = q 1 * Real.exp (f s) * φ s * ψ s := fun s hs ↦ by
    have hu_s : u_rad s = q 1 * Real.exp (f s) := by
      rw [← isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun r _ ↦
        ((hq_diff.differentiable (by simp)) r).differentiableWithinAt) hq_deriv hs zero_lt_one]
      simp [q, mul_assoc, ← Real.exp_add]
    dsimp only [u_rad] at hu_s; rw [cartCylUrad_eq_div hφ hψ hcond hh h3 hs.ne'] at hu_s
    calc h s = (h s / (φ s * ψ s)) * (φ s * ψ s) := (div_mul_cancel₀ _
        (mul_ne_zero (hcond.2.2.2.2.2.1 s hs).ne' (hcond.2.2.2.2.2.2 s).ne')).symm
      _ = q 1 * Real.exp (f s) * φ s * ψ s := by rw [hu_s]; ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hneg := hpos_eq (-t) (neg_pos.mpr ht_neg)
    rw [h3.1 t, hcond.1 t, hcond.2.1 t, hpot.1 t] at hneg; linarith
  · simp [h3.2, hcond.2.2.1]
  · exact hpos_eq t ht_pos

/-- **Converse of Lemma 3.1 and `\eqref{eq:Hsquared}`**: if `h(t) = k * exp(f(t)) * φ(t) * ψ(t)`
for all `t : ℝ`, then on all of `CartCylManifold` (including the `z`-axis):
(1) `δ^g H + ι_{∇f} H = 0`, (2) `Δ^g H + L_{∇f} H = 0`, (3) `H ∘_g H = k^2 e^{2f} g`, and
(4) `|H|_g^2 = k^2 e^{2f}`. -/
theorem maxwell_of_h_eq_exp_mul {k : ℝ} (hk : ∀ t : ℝ, h t = k * Real.exp (f t) * φ t * ψ t) :
    let g := cartCylMetric φ ψ hφ hψ hcond; let M := TauCeti.WithMetric g
    let o := cartCylOrientation hφ hψ hcond
    let H_M := cartCylThreeFormWithMetric hφ hψ hcond h hh h3
    let f_M := cartCylPotentialWithMetric hφ hψ hcond f hf hpot
    ((SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H_M).1 +
        RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) f_M) H_M.1 = 0) ∧
      ((SmoothForm.hodgeLaplacian o (show 3 + 0 = 3 by rfl) H_M).1 +
        TauCeti.mlieDerivForm (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) f_M) H_M.1 = 0) ∧
      (∀ (x : M) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x),
        Manifold.threeFormCircProd 𝓘(ℝ, ℝ × ℝ × ℝ) H_M x u v =
          k ^ 2 * Real.exp (2 * f_M x) * inner ℝ u v) ∧
      (∀ (x : M),
        Manifold.threeFormNormSq 𝓘(ℝ, ℝ × ℝ × ℝ) H_M x = k ^ 2 * Real.exp (2 * f_M x)) := by
  intro g M o H_M f_M; let u_exp : M → ℝ := fun q ↦ k * Real.exp (f_M q)
  have hfM : ContMDiff J3 𝓘(ℝ) ∞ f_M := contMDiff_cartCylPotentialWithMetric hφ hψ hcond f hf hpot
  have hu_exp : ContMDiff J3 𝓘(ℝ) ∞ u_exp :=
    contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp hfM)
  let uMap : C^∞⟮J3, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u_exp, hu_exp⟩
  obtain ⟨u, hu_smooth, hu_vol, hu_cyl⟩ := cartCyl_threeForm_eq_smul_vol hφ hψ hcond h hh h3
  have hu_eq : u = u_exp := hu_smooth.continuous.ext_on (dense_offAxis_withMetric g)
    hu_exp.continuous fun q hq ↦ by
      obtain ⟨t, ht, θ, hq_eq⟩ := eq_toWithMetric_cylToCart_of_offAxis g hq
      rw [hq_eq, hu_cyl ht θ q.ofWithMetric.2.2, hk t]
      dsimp only [u_exp, f_M]; rw [cartCylPotentialWithMetric_cylToCart]
      field_simp [(hcond.2.2.2.2.2.1 t ht).ne', (hcond.2.2.2.2.2.2 t).ne']
  have hH_exp : ∀ q : M, H_M.1 q = uMap q • riemannianVolumeForm o q := fun q ↦ by
    dsimp only [uMap, ContMDiffMap.coeFn_mk]; rw [← hu_eq]; exact hu_vol q
  have hgrad_u : mgradient J3 uMap = fun q ↦ uMap q • mgradient J3 f_M q := funext fun q ↦ by
    symm; rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
    rw [real_inner_smul_left, TauCeti.Manifold.inner_mgradient]
    have hmv := congrArg (fun α : TangentSpace J3 q [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![v])
      (TauCeti.mextDeriv_ofFunction_comp_of_hasDerivAt (hfM.mdifferentiableAt (by simp))
        ((Real.hasDerivAt_exp (f_M q)).const_mul k))
    simp only [TauCeti.mextDeriv_ofFunction_apply, ContinuousAlternatingMap.smul_apply] at hmv
    dsimp only [uMap, ContMDiffMap.coeFn_mk, u_exp]; exact hmv.symm
  have hcodiff : (SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H_M).1 +
      RoughForm.interior (mgradient J3 f_M) H_M.1 = 0 := by
    rw [codifferential_add_interior_smul_vol o uMap hH_exp f_M, hgrad_u,
      show (fun x ↦ uMap x • mgradient J3 f_M x - uMap x • mgradient J3 f_M x) =
        (0 : (x : M) → TangentSpace J3 x) from funext fun _ ↦ sub_self _]
    funext q; simp [RoughForm.interior_zero_field]
  have hmax : (SmoothForm.hodgeLaplacian o (show 3 + 0 = 3 by rfl) H_M).1 +
      TauCeti.mlieDerivForm (mgradient J3 f_M) H_M.1 = 0 := by
    let _ : IsManifold J3 (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    rw [hodgeLaplacian_add_mlieDeriv_eq_mextDeriv o H_M hfM,
      show ((SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H_M +
        ⟨RoughForm.interior (mgradient J3 f_M) H_M.1, (H_M.isSmoothForm.interior
          (contMDiff_mgradient (I := J3) (n := ∞) hfM)).mem_smoothBundleForms⟩ :
        SmoothForm J3 M ℝ 2)).1 = 0 from hcodiff, TauCeti.mextDeriv_zero]
  refine ⟨hcodiff, hmax, fun x u v ↦ ?_, fun x ↦ ?_⟩ <;>
    [rw [threeFormCircProd_smul_vol_at o H_M (hH_exp x) u v];
     rw [threeFormNormSq_smul_vol_at o H_M (hH_exp x)]] <;>
    (dsimp only [uMap, ContMDiffMap.coeFn_mk, u_exp]; rw [mul_pow, ← Real.exp_nat_mul]; norm_num)

/-- **Lemma 3.1**: Any smooth diagonal cylindrical solution to the
Maxwell equation `Δ^g H + L_{∇f} H = 0` on `CartCylManifold` satisfies
`δ^g H + ι_{∇f} H = 0` globally on `CartCylManifold` (including on the `z`-axis). -/
theorem lemma_maxwell_cartCyl
    (hmax : (SmoothForm.hodgeLaplacian (cartCylOrientation hφ hψ hcond) (show 3 + 0 = 3 by rfl)
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)).1 + TauCeti.mlieDerivForm
        (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 = 0) :
    (SmoothForm.codifferential (cartCylOrientation hφ hψ hcond) (show 2 + 1 + 0 = 3 by rfl)
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)).1 +
      RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ)
        (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 = 0 := by
  obtain ⟨k, hk⟩ := h_eq_exp_mul_of_maxwell hφ hψ hcond h f hh h3 hf hpot hmax
  exact (maxwell_of_h_eq_exp_mul hφ hψ hcond h f hh h3 hf hpot hk).1

end CartCylMain

end CartCylMaxwell

end Papers.arxiv_2606_03983
