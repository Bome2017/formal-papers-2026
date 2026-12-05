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

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import Papers.arxiv_2610_34820.ChernCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Manifold-Level Chern Connection, Curvature, and Holomorphic Sectional Curvature

Constructs the intrinsic Chern connection `manifoldChernConnection` on a smooth
Riemannian-Hermitian manifold `(M, J, g)` via its fundamental two-form `ω_J`, establishes
existence, uniqueness, smoothness (`ContMDiffCovariantDerivative`), complexified `(1,0)` Chern
curvature `manifoldChernCurv4`, Chern holomorphic sectional curvature `manifoldChernHSC`, and
naturality under surjective local Riemannian isometries that are pseudoholomorphic.

## Main declarations

- `Papers.arxiv_2610_34820.IsManifoldChernConnection`, `manifoldChernConnection`,
  `isManifoldChernConnection_manifoldChernConnection`, `eq_of_isManifoldChernConnection`:
  axiomatic characterization, construction, smoothness, existence, and uniqueness of the Chern
  connection on `(M, J, g)`.
- `Papers.arxiv_2610_34820.tangentOneZero`, `manifoldOneZeroVec`, `manifoldHermitianMetric`,
  `manifoldNormSqOneZero`, `manifoldChernCurv4`, `manifoldChernHSC`, `HasConstManifoldChernHSC`,
  `HasConstantManifoldChernHSC`: pointwise `(1,0)` complexified metric, Chern four-tensor, and
  Chern holomorphic sectional curvature on `(M, J, g)`.
- `Papers.arxiv_2610_34820.nijenhuis_eq_zero_of_isLocalRiemannianIsometry`,
  `hasConstManifoldChernHSC_iff_of_isLocalRiemannianIsometry`,
  `curvatureTensor_eq_zero_iff_of_isLocalRiemannianIsometry`: descent/pullback naturality under
  surjective pseudoholomorphic local Riemannian isometries.

## Source correspondence

- Section 1 (`arXiv:2610.34820`): Hermitian manifold `(M^n, J, g)`, Chern connection `∇`,
  Chern curvature `R`, and Chern holomorphic sectional curvature
  `H(X) = R_{X\bar X X\bar X} / |X|^4` (`0 ≠ X ∈ T^{1,0} M`).
-/

public section

open Bundle FiberBundle VectorField CovariantDerivative TauCeti
open scoped Manifold RealInnerProductSpace TensorProduct ContDiff

namespace Papers.arxiv_2610_34820

section ManifoldChernConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private noncomputable def manifoldChernOneFormDual
    (J : SmoothAlmostComplexStructure I M) (x : M) (v u : TangentSpace I x) :
    TangentSpace I x →L[ℝ] ℝ :=
  have _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstance
  let dω := mextDeriv J.fundamentalTwoForm.1 x
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ -(2⁻¹ : ℝ) * dω ![J x u, v, w]
      map_add' := fun w₁ w₂ ↦ by
        have hup : ∀ w : TangentSpace I x,
            Function.update ![J x u, v, (0 : TangentSpace I x)] 2 w = ![J x u, v, w] := by
          intro w; ext i; fin_cases i <;> rfl
        rw [← hup (w₁ + w₂), ← hup w₁, ← hup w₂, dω.map_update_add]
        ring
      map_smul' := fun r w ↦ by
        have hup : ∀ w' : TangentSpace I x,
            Function.update ![J x u, v, (0 : TangentSpace I x)] 2 w' = ![J x u, v, w'] := by
          intro w'; ext i; fin_cases i <;> rfl
        rw [← hup (r • w), ← hup w, dω.map_update_smul]
        simp only [smul_eq_mul, RingHom.id_apply]; ring }

private lemma manifoldChernOneFormDual_apply (J : SmoothAlmostComplexStructure I M)
    (x : M) (v u w : TangentSpace I x) :
    manifoldChernOneFormDual J x v u w =
      -(2⁻¹ : ℝ) * mextDeriv J.fundamentalTwoForm.1 x ![J x u, v, w] := rfl

private noncomputable def manifoldChernOneForm
    (J : SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let gMet := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ gMet.sharp x (manifoldChernOneFormDual J x v u)
          map_add' := fun u₁ u₂ ↦ by
            rw [← map_add]
            congr 1; ext w
            change manifoldChernOneFormDual J x v (u₁ + u₂) w =
              manifoldChernOneFormDual J x v u₁ w + manifoldChernOneFormDual J x v u₂ w
            rw [manifoldChernOneFormDual_apply, manifoldChernOneFormDual_apply,
              manifoldChernOneFormDual_apply]
            have hup : ∀ a : TangentSpace I x,
                Function.update ![(0 : TangentSpace I x), v, w] 0 a = ![a, v, w] := by
              intro a; ext i; fin_cases i <;> rfl
            rw [show J x (u₁ + u₂) = J x u₁ + J x u₂ from (J.toEndomorphism x).map_add u₁ u₂,
              ← hup (J x u₁ + J x u₂), ← hup (J x u₁), ← hup (J x u₂),
              (mextDeriv J.fundamentalTwoForm.1 x).map_update_add]
            ring
          map_smul' := fun r u ↦ by
            rw [← map_smul]
            congr 1; ext w
            change manifoldChernOneFormDual J x v (r • u) w =
              r * manifoldChernOneFormDual J x v u w
            rw [manifoldChernOneFormDual_apply, manifoldChernOneFormDual_apply]
            have hup : ∀ a : TangentSpace I x,
                Function.update ![(0 : TangentSpace I x), v, w] 0 a = ![a, v, w] := by
              intro a; ext i; fin_cases i <;> rfl
            rw [show J x (r • u) = r • J x u from (J.toEndomorphism x).map_smul r u,
              ← hup (r • J x u), ← hup (J x u),
              (mextDeriv J.fundamentalTwoForm.1 x).map_update_smul]
            simp only [smul_eq_mul]; ring }
      map_add' := fun v₁ v₂ ↦ by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        rw [← map_add]
        congr 1; ext z
        change manifoldChernOneFormDual J x (v₁ + v₂) u z =
          manifoldChernOneFormDual J x v₁ u z + manifoldChernOneFormDual J x v₂ u z
        rw [manifoldChernOneFormDual_apply, manifoldChernOneFormDual_apply,
          manifoldChernOneFormDual_apply]
        have hup : ∀ b : TangentSpace I x,
            Function.update ![J x u, (0 : TangentSpace I x), z] 1 b = ![J x u, b, z] := by
          intro b; ext i; fin_cases i <;> rfl
        rw [← hup (v₁ + v₂), ← hup v₁, ← hup v₂,
          (mextDeriv J.fundamentalTwoForm.1 x).map_update_add]
        ring
      map_smul' := fun r v ↦ by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply]
        rw [← map_smul]
        congr 1; ext z
        change manifoldChernOneFormDual J x (r • v) u z =
          r * manifoldChernOneFormDual J x v u z
        rw [manifoldChernOneFormDual_apply, manifoldChernOneFormDual_apply]
        have hup : ∀ b : TangentSpace I x,
            Function.update ![J x u, (0 : TangentSpace I x), z] 1 b = ![J x u, b, z] := by
          intro b; ext i; fin_cases i <;> rfl
        rw [← hup (r • v), ← hup v, (mextDeriv J.fundamentalTwoForm.1 x).map_update_smul]
        simp only [smul_eq_mul]; ring }

private lemma inner_manifoldChernOneForm (J : SmoothAlmostComplexStructure I M)
    (x : M) (v u w : TangentSpace I x) :
    ⟪manifoldChernOneForm J x v u, w⟫ =
      -(2⁻¹ : ℝ) * mextDeriv J.fundamentalTwoForm.1 x ![J x u, v, w] := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let gMet := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  rw [← TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x]
  change gMet x (gMet.sharp x (manifoldChernOneFormDual J x v u)) w = _
  rw [gMet.apply_sharp_apply]
  exact manifoldChernOneFormDual_apply J x v u w

/-- The intrinsic **Chern connection** `∇^C` on `(M, J, g)`, constructed as
`leviCivitaConnection I M` shifted by the one-form tensor determined by `dω_J`. -/
noncomputable def manifoldChernConnection (J : SmoothAlmostComplexStructure I M) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  (leviCivitaConnection I M).addOneForm (manifoldChernOneForm J)

theorem inner_manifoldChernConnection_sub_leviCivita (J : SmoothAlmostComplexStructure I M)
    (σ : Π x : M, TangentSpace I x) (x : M) (u w : TangentSpace I x) :
    ⟪manifoldChernConnection J σ x u - leviCivitaConnection I M σ x u, w⟫ =
      -(2⁻¹ : ℝ) * mextDeriv J.fundamentalTwoForm.1 x ![J x u, σ x, w] := by
  rw [manifoldChernConnection, CovariantDerivative.addOneForm_apply, add_apply,
    add_sub_cancel_left, inner_manifoldChernOneForm]

private theorem contMDiff_manifoldChernOneForm [T2Space M]
    (J : SmoothAlmostComplexStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x (manifoldChernOneForm J x)) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [TauCeti.Manifold.contMDiff_hom_iff (manifoldChernOneForm J)]
  intro V hV
  rw [TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ manifoldChernOneForm J x (V x))]
  intro U hU
  let gMet := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  have hPhi : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (manifoldChernOneFormDual J x (V x) (U x))) := by
    let Φ : Π x : M, TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x :=
      fun x ↦ manifoldChernOneFormDual J x (V x) (U x)
    rw [TauCeti.Manifold.contMDiff_hom_iff Φ]
    intro W hW
    have hdω : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 3]→L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin 3]→L[ℝ] ℝ) x
          (mextDeriv J.fundamentalTwoForm.1 x)) :=
      TauCeti.SmoothForm.contMDiff_mextDeriv J.fundamentalTwoForm
    have hJU : CMDiff ∞ (T% (fun x ↦ J x (U x))) := J.contMDiff_apply hU
    have hvec : ∀ i : Fin 3, CMDiff ∞ (T% (fun x ↦ ![J x (U x), V x, W x] i)) := fun i ↦ by
      fin_cases i
      · exact hJU
      · exact hV
      · exact hW
    have hval := hdω.continuousAlternatingMap_bundle_apply hvec
    intro x₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    exact ⟨contMDiffAt_id,
      contMDiffAt_const.mul (Bundle.contMDiffAt_totalSpace_iff.mp (hval x₀)).2⟩
  exact gMet.contMDiff_sharp le_rfl hPhi

instance instContMDiffCovariantDerivativeManifoldChernConnection [T2Space M]
    (J : SmoothAlmostComplexStructure I M) :
    ContMDiffCovariantDerivative (manifoldChernConnection J) ∞ := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞ :=
    CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {σ} hσ ↦ ?_⟩
  rw [contMDiffOn_univ] at hσ ⊢
  have hσ_inf : CMDiff ∞ (T% σ) := by simpa using hσ
  have hLC : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (leviCivitaConnection I M σ x)) := by
    have h := (ContMDiffCovariantDerivative.contMDiff (cov := leviCivitaConnection I M)
      (k := ∞)).contMDiff hσ.contMDiffOn
    rwa [contMDiffOn_univ] at h
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (manifoldChernOneForm J x (σ x))) :=
    (contMDiff_manifoldChernOneForm J).clm_bundle_apply hσ_inf
  exact (hLC.add_section hA).congr fun x ↦ by
    simp [manifoldChernConnection, CovariantDerivative.addOneForm_apply]

/-- Axiomatic characterization of the **Chern connection** on a Riemannian-Hermitian manifold
`(M, J, g)`: metric compatibility, `∇ J = 0`, and vanishing `(1,1)`-torsion
`T(J u, v) = T(u, J v)`. -/
@[expose] def IsManifoldChernConnection (J : SmoothAlmostComplexStructure I M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  cov.IsMetricCompatible (M := M) (V := TangentSpace I) ∧
    (∀ (x : M) (u v : TangentSpace I x),
      cov.hom cov J.toEndomorphism x u v = 0) ∧
    (∀ (x : M) (u v : TangentSpace I x),
      cov.torsion x (J x u) v = cov.torsion x u (J x v))

private lemma mextDeriv_fundamentalTwoForm_J_add_J {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (hN : J.nijenhuis = 0)
    (x : M) (u v w : TangentSpace I x) :
    mextDeriv J.fundamentalTwoForm.1 x ![J x u, J x v, w] +
        mextDeriv J.fundamentalTwoForm.1 x ![J x u, v, J x w] =
      2 * ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x u v, w⟫ := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let covLC := leviCivitaConnection I M
  have hLC : covLC.IsLeviCivitaConnection I := isLeviCivitaConnection_leviCivitaConnection I
  let D := covLC.hom covLC J.toEndomorphism x
  have hd1 := hJ.mextDeriv_fundamentalTwoForm_eq hLC x (J x u) (J x v) w
  have hd2 := hJ.mextDeriv_fundamentalTwoForm_eq hLC x (J x u) v (J x w)
  have hN1 : J.nijenhuis x v u = 0 := by rw [hN]; rfl
  have hN2 : J.nijenhuis x w u = 0 := by rw [hN]; rfl
  rw [J.nijenhuis_eq_covariant hLC.torsion x v u] at hN1
  rw [J.nijenhuis_eq_covariant hLC.torsion x w u] at hN2
  have hE1 : ⟪D (J x v) u, J x w⟫ - ⟪D (J x u) v, J x w⟫ + ⟪D u v, w⟫ - ⟪D v u, w⟫ = 0 := by
    have hin := congrArg (fun z ↦ ⟪z, J x w⟫) hN1
    simp only [inner_add_left, inner_sub_left, inner_zero_left, hJ.inner_apply] at hin
    change ⟪D (J x v) u, J x w⟫ - ⟪D (J x u) v, J x w⟫ + (⟪D u v, w⟫ - ⟪D v u, w⟫) = 0 at hin
    linarith
  have hE2 : ⟪D (J x w) u, J x v⟫ + ⟪D (J x u) v, J x w⟫ - ⟪D u v, w⟫ - ⟪D w u, v⟫ = 0 := by
    have hin := congrArg (fun z ↦ ⟪z, J x v⟫) hN2
    simp only [inner_add_left, inner_sub_left, inner_zero_left, hJ.inner_apply] at hin
    have h1 : ⟪D (J x u) w, J x v⟫ = -⟪D (J x u) v, J x w⟫ := by
      rw [hJ.inner_hom_left hLC.isMetricCompatible x (J x u) w (J x v),
        J.hom_apply_apply covLC x (J x u) v, inner_neg_right,
        show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl,
        real_inner_comm (J x w), hJ.inner_apply_right]
      ring
    have h2 : ⟪D u w, v⟫ = -⟪D u v, w⟫ := by
      rw [hJ.inner_hom_left hLC.isMetricCompatible x u w v, real_inner_comm]
    change ⟪D (J x w) u, J x v⟫ - ⟪D (J x u) w, J x v⟫ + (⟪D u w, v⟫ - ⟪D w u, v⟫) = 0 at hin
    linarith
  have ht1 : ⟪D (J x u) (J x v), w⟫ = ⟪D (J x u) v, J x w⟫ := by
    rw [J.hom_apply_apply covLC x (J x u) v, inner_neg_left,
      show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl, hJ.inner_apply_left, neg_neg]
  have ht2 : ⟪D (J x v) w, J x u⟫ = -⟪D (J x v) u, J x w⟫ := by
    rw [hJ.inner_hom_left hLC.isMetricCompatible x (J x v) w (J x u),
      J.hom_apply_apply covLC x (J x v) u, inner_neg_right,
      show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl,
      real_inner_comm (J x w), hJ.inner_apply_right]
    ring
  have ht3 : ⟪D w (J x u), J x v⟫ = -⟪D w u, v⟫ := by
    rw [J.hom_apply_apply covLC x w u, inner_neg_left, hJ.inner_apply]
  have ht5 : ⟪D v (J x w), J x u⟫ = ⟪D v u, w⟫ := by
    rw [J.hom_apply_apply covLC x v w, inner_neg_left, hJ.inner_apply,
      hJ.inner_hom_left hLC.isMetricCompatible x v w u, real_inner_comm, neg_neg]
  have ht6 : ⟪D (J x w) (J x u), v⟫ = ⟪D (J x w) u, J x v⟫ := by
    rw [J.hom_apply_apply covLC x (J x w) u, inner_neg_left,
      show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl, hJ.inner_apply_left, neg_neg]
  change mextDeriv J.fundamentalTwoForm.1 x ![J x u, J x v, w] = _ at hd1
  change mextDeriv J.fundamentalTwoForm.1 x ![J x u, v, J x w] = _ at hd2
  change _ = 2 * ⟪D u v, w⟫
  linarith

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma addOneForm_torsion_eq_of_torsion_zero
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.torsion = 0)
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (a b : TangentSpace I x) :
    (cov.addOneForm A).torsion x a b = A x b a - A x a b := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [CovariantDerivative.torsion_apply_eq_extend, CovariantDerivative.addOneForm_apply,
    CovariantDerivative.addOneForm_apply, add_apply, add_apply,
    extend_apply_self, extend_apply_self]
  have hcov : cov (extend E b) x a - cov (extend E a) x b -
      mlieBracket I (extend E a) (extend E b) x = 0 := by
    have h0 := cov.torsion_apply_eq_extend a b
    rw [ht, Pi.zero_apply, zero_apply, zero_apply, extend_apply_self, extend_apply_self] at h0
    exact h0.symm
  calc cov (extend E b) x a + A x b a - (cov (extend E a) x b + A x a b) -
        mlieBracket I (extend E a) (extend E b) x
      = (cov (extend E b) x a - cov (extend E a) x b -
          mlieBracket I (extend E a) (extend E b) x) + (A x b a - A x a b) := by abel
    _ = A x b a - A x a b := by rw [hcov, zero_add]

/-- **Existence**: on any integrable Riemannian-Hermitian manifold `(M, J, g)`,
`manifoldChernConnection J` satisfies `IsManifoldChernConnection J`. -/
theorem isManifoldChernConnection_manifoldChernConnection
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hN : J.nijenhuis = 0) :
    IsManifoldChernConnection J (manifoldChernConnection J) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hLC : (leviCivitaConnection I M).IsLeviCivitaConnection I :=
    isLeviCivitaConnection_leviCivitaConnection I
  refine ⟨?_, ?_, ?_⟩
  · rw [manifoldChernConnection, hLC.isMetricCompatible.addOneForm_iff]
    intro x X u v
    have h1 : ⟪u, manifoldChernOneForm J x v X⟫ = ⟪manifoldChernOneForm J x v X, u⟫ :=
      real_inner_comm _ _
    rw [h1, inner_manifoldChernOneForm, inner_manifoldChernOneForm]
    have hswap : mextDeriv J.fundamentalTwoForm.1 x ![J x X, v, u] =
        -mextDeriv J.fundamentalTwoForm.1 x ![J x X, u, v] := by
      have hs := (mextDeriv J.fundamentalTwoForm.1 x).map_swap ![J x X, u, v]
        (by decide : (1 : Fin 3) ≠ 2)
      have hvec : ![J x X, u, v] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) = ![J x X, v, u] := by
        ext i; fin_cases i <;> rfl
      rwa [hvec] at hs
    rw [hswap]; ring
  · intro x u v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left]
    let V := extend E v
    have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
    have hJm : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J.toEndomorphism y)) x :=
      J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)
    have hhomC := (manifoldChernConnection J).hom_apply (manifoldChernConnection J) hJm hV u
    have hhomLC := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hV u
    have hVx : V x = v := extend_apply_self E v
    change (manifoldChernConnection J).hom (manifoldChernConnection J) J.toEndomorphism x u (V x) =
      _ at hhomC
    change (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u (V x) =
      _ at hhomLC
    rw [hVx] at hhomC hhomLC
    have hdiff : (manifoldChernConnection J).hom (manifoldChernConnection J)
          J.toEndomorphism x u v =
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v +
          manifoldChernOneForm J x (J x v) u - J x (manifoldChernOneForm J x v u) := by
      rw [hhomC, hhomLC]
      simp only [manifoldChernConnection, CovariantDerivative.addOneForm_apply,
        add_apply, hVx]
      change leviCivitaConnection I M (fun y ↦ J.toEndomorphism y (V y)) x u +
          manifoldChernOneForm J x (J x v) u -
          J.toEndomorphism x (leviCivitaConnection I M V x u + manifoldChernOneForm J x v u) = _
      rw [(J.toEndomorphism x).map_add]
      abel
    rw [hdiff, inner_sub_left, inner_add_left,
      show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl, hJ.inner_apply_left,
      inner_manifoldChernOneForm, inner_manifoldChernOneForm]
    have hid := mextDeriv_fundamentalTwoForm_J_add_J hJ hN x u v w
    linarith
  · intro x u v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [manifoldChernConnection, addOneForm_torsion_eq_of_torsion_zero hLC.torsion,
      addOneForm_torsion_eq_of_torsion_zero hLC.torsion, inner_sub_left, inner_sub_left,
      inner_manifoldChernOneForm, inner_manifoldChernOneForm, inner_manifoldChernOneForm,
      inner_manifoldChernOneForm, show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl,
      J.apply_apply, J.apply_apply]
    have hswap1 : mextDeriv J.fundamentalTwoForm.1 x ![J x v, J x u, w] =
        -mextDeriv J.fundamentalTwoForm.1 x ![J x u, J x v, w] := by
      have hs := (mextDeriv J.fundamentalTwoForm.1 x).map_swap ![J x u, J x v, w]
        (by decide : (0 : Fin 3) ≠ 1)
      have hvec : ![J x u, J x v, w] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![J x v, J x u, w] := by
        ext i; fin_cases i <;> rfl
      rwa [hvec] at hs
    have hswap2 : mextDeriv J.fundamentalTwoForm.1 x ![v, u, w] =
        -mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] := by
      have hs := (mextDeriv J.fundamentalTwoForm.1 x).map_swap ![u, v, w]
        (by decide : (0 : Fin 3) ≠ 1)
      have hvec : ![u, v, w] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![v, u, w] := by
        ext i; fin_cases i <;> rfl
      rwa [hvec] at hs
    have hneg1 : mextDeriv J.fundamentalTwoForm.1 x ![-u, v, w] =
        -mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] := by
      have hup : ∀ a : TangentSpace I x,
          Function.update ![(0 : TangentSpace I x), v, w] 0 a = ![a, v, w] := by
        intro a; ext i; fin_cases i <;> rfl
      rw [← neg_one_smul ℝ u, ← hup ((-1 : ℝ) • u), ← hup u,
        (mextDeriv J.fundamentalTwoForm.1 x).map_update_smul, neg_one_smul]
    have hneg2 : mextDeriv J.fundamentalTwoForm.1 x ![-v, u, w] =
        -mextDeriv J.fundamentalTwoForm.1 x ![v, u, w] := by
      have hup : ∀ a : TangentSpace I x,
          Function.update ![(0 : TangentSpace I x), u, w] 0 a = ![a, u, w] := by
        intro a; ext i; fin_cases i <;> rfl
      rw [← neg_one_smul ℝ v, ← hup ((-1 : ℝ) • v), ← hup v,
        (mextDeriv J.fundamentalTwoForm.1 x).map_update_smul, neg_one_smul]
    rw [hswap1, hneg1, hneg2, hswap2]; ring

/-- **Uniqueness**: any two connections satisfying `IsManifoldChernConnection J` agree on all
differentiable sections. -/
theorem eq_of_isManifoldChernConnection {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian)
    {cov₁ cov₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h₁ : IsManifoldChernConnection J cov₁) (h₂ : IsManifoldChernConnection J cov₂)
    {σ : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x) :
    cov₁ σ x = cov₂ σ x := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let K : TangentSpace I x → TangentSpace I x → TangentSpace I x :=
    fun u v ↦ cov₁.difference cov₂ x v u
  have hK_metric : ∀ u v w : TangentSpace I x, ⟪K u v, w⟫ = -⟪v, K u w⟫ := fun u v w ↦
    eq_neg_of_add_eq_zero_left
      (h₁.1.inner_difference_add_inner_difference_eq_zero h₂.1 x u v w)
  have hK_Jright : ∀ u v : TangentSpace I x, K u (J x v) = J x (K u v) := fun u v ↦ by
    let V := extend E v
    have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
    have hJm : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J.toEndomorphism y)) x :=
      J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)
    have hh1 := cov₁.hom_apply cov₁ hJm hV u
    have hh2 := cov₂.hom_apply cov₂ hJm hV u
    have hVx : V x = v := extend_apply_self E v
    change (cov₁.hom cov₁) J.toEndomorphism x u (V x) =
      cov₁ (fun y ↦ J.toEndomorphism y (V y)) x u - J.toEndomorphism x (cov₁ V x u) at hh1
    change (cov₂.hom cov₂) J.toEndomorphism x u (V x) =
      cov₂ (fun y ↦ J.toEndomorphism y (V y)) x u - J.toEndomorphism x (cov₂ V x u) at hh2
    rw [hVx, h₁.2.1 x u v] at hh1
    rw [hVx, h₂.2.1 x u v] at hh2
    have hc1 : cov₁ (fun y ↦ J.toEndomorphism y (V y)) x u = J x (cov₁ V x u) :=
      sub_eq_zero.mp hh1.symm
    have hc2 : cov₂ (fun y ↦ J.toEndomorphism y (V y)) x u = J x (cov₂ V x u) :=
      sub_eq_zero.mp hh2.symm
    have hsub : cov₁ (fun y ↦ J.toEndomorphism y (V y)) x u -
          cov₂ (fun y ↦ J.toEndomorphism y (V y)) x u =
        J x (cov₁ V x u - cov₂ V x u) := by
      rw [hc1, hc2, ← (J.toEndomorphism x).map_sub]
    have hJV : MDiffAt (T% (fun y ↦ J.toEndomorphism y (V y))) x := J.mdifferentiableAt_apply hV
    have hdV := DFunLike.congr_fun (cov₁.difference_apply cov₂ hV).symm u
    have hdJV := DFunLike.congr_fun (cov₁.difference_apply cov₂ hJV).symm u
    rw [sub_apply, hVx] at hdV
    rw [sub_apply, hVx] at hdJV
    dsimp only [K]
    rw [← hdV, ← hdJV]
    exact hsub
  have hK_tors : ∀ a b : TangentSpace I x, K a b - K b a =
      cov₁.torsion x a b - cov₂.torsion x a b := fun a b ↦ by
    dsimp only [K]
    rw [cov₁.torsion_apply_eq_extend, cov₂.torsion_apply_eq_extend]
    have hda := DFunLike.congr_fun
      (cov₁.difference_apply cov₂ (mdifferentiableAt_extend I E a)).symm b
    have hdb := DFunLike.congr_fun
      (cov₁.difference_apply cov₂ (mdifferentiableAt_extend I E b)).symm a
    rw [sub_apply, extend_apply_self] at hda hdb
    rw [extend_apply_self, extend_apply_self, ← hda, ← hdb]
    abel
  have hK_Jleft : ∀ a b : TangentSpace I x, K (J x a) b = J x (K a b) := fun a b ↦ by
    have ht1 : K (J x a) b - K b (J x a) = K a (J x b) - K (J x b) a := by
      rw [hK_tors, hK_tors, h₁.2.2 x a b, h₂.2.2 x a b]
    have ht2 : K (J x a) (J x b) - K (J x b) (J x a) =
        K a (J x (J x b)) - K (J x (J x b)) a := by
      rw [hK_tors, hK_tors, h₁.2.2 x a (J x b), h₂.2.2 x a (J x b)]
    have hK_neg_right : ∀ u v : TangentSpace I x, K u (-v) = -K u v := fun u v ↦ by
      dsimp only [K]; rw [map_neg, neg_apply]
    have hK_neg_left : ∀ u v : TangentSpace I x, K (-u) v = -K u v := fun u v ↦ by
      dsimp only [K]; rw [map_neg]
    let Jx := J.toEndomorphism x
    rw [show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl] at ht1 ht2 ⊢
    rw [J.apply_apply x b, hK_neg_right a b, hK_neg_left b a,
      hK_Jright (J x a) b, hK_Jright (J x b) a] at ht2
    have ht2' := congrArg Jx ht2
    rw [Jx.map_sub, Jx.map_sub, Jx.map_neg, Jx.map_neg] at ht2'
    rw [show (⇑Jx) = J x from rfl, J.apply_apply, J.apply_apply] at ht2'
    rw [hK_Jright b a, hK_Jright a b] at ht1
    have h2K : (2 : ℝ) • K (J x a) b = (2 : ℝ) • J x (K a b) := by
      have hsub := congrArg₂ (· - ·) ht1 ht2'
      rw [two_smul, two_smul, ← sub_eq_zero]
      rw [← sub_eq_zero] at hsub
      rw [← hsub]
      abel
    exact smul_right_injective (TangentSpace I x) (by norm_num : (2 : ℝ) ≠ 0) h2K
  have hK_zero : ∀ u v : TangentSpace I x, K u v = 0 := fun u v ↦ by
    have hJ0 : ∀ a b : TangentSpace I x, K a (J x b) = 0 := fun a b ↦
      ext_inner_right ℝ fun c ↦ by
        have h1 : ⟪K (J x a) b, c⟫ = ⟪K a (J x b), c⟫ := by rw [hK_Jleft, hK_Jright]
        have h2 : ⟪K (J x a) b, c⟫ = -⟪K a (J x b), c⟫ := by
          calc ⟪K (J x a) b, c⟫
              = -⟪b, K (J x a) c⟫ := hK_metric (J x a) b c
            _ = -⟪b, J x (K a c)⟫ := by rw [hK_Jleft a c]
            _ = ⟪J x b, K a c⟫ := by
                rw [show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl,
                  hJ.inner_apply_right, neg_neg]
            _ = -⟪K a (J x b), c⟫ := by rw [hK_metric a (J x b) c, neg_neg]
        rw [inner_zero_left]
        linarith
    have h := hJ0 u (-J x v)
    have hJv : J x (-(J x v)) = v := by simp [J.apply_apply]
    rwa [show (fun z ↦ ⇑(J.toEndomorphism z)) x = J x by rfl, hJv] at h
  ext u
  rw [← sub_eq_zero, ← sub_apply, ← cov₁.difference_apply cov₂ hσ]
  exact hK_zero u (σ x)

theorem manifoldChernConnection_curvatureTensor_eq_of_isManifoldChernConnection [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hN : J.nijenhuis = 0)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsManifoldChernConnection J cov) (x : M) :
    (manifoldChernConnection J).curvatureTensor x = cov.curvatureTensor x :=
  (manifoldChernConnection J).curvatureTensor_congr
    (fun σ hσ y ↦ eq_of_isManifoldChernConnection hJ
      (isManifoldChernConnection_manifoldChernConnection hJ hN) hcov
      (hσ.mdifferentiableAt (by simp))) x

end ManifoldChernConnection

section ManifoldChernCurvatureAndHSC

section OneZeroFiber

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The fiberwise `(1,0)` tangent space `T^{1,0}_x M` inside `ℂ ⊗[ℝ] TangentSpace I x`. -/
@[expose] noncomputable def tangentOneZero (J : SmoothAlmostComplexStructure I M) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  Module.End.eigenspace ((J.toEndomorphism x).toLinearMap.baseChange ℂ) Complex.I

@[simp] theorem mem_tangentOneZero_iff (J : SmoothAlmostComplexStructure I M) (x : M)
    {Z : ℂ ⊗[ℝ] TangentSpace I x} :
    Z ∈ tangentOneZero J x ↔
      (J.toEndomorphism x).toLinearMap.baseChange ℂ Z = Complex.I • Z :=
  Module.End.mem_eigenspace_iff

/-- The real-linear isomorphism `TangentSpace I x →ₗ[ℝ] tangentOneZero J x` given by
`v ↦ 1 ⊗ v - i ⊗ J_x v`. -/
@[expose] noncomputable def manifoldOneZeroVec (J : SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] tangentOneZero J x where
  toFun v := ⟨(1 : ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J x v, by
    rw [mem_tangentOneZero_iff, map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      smul_sub]
    have hJJ : (J.toEndomorphism x).toLinearMap (J x v) = -v := J.apply_apply x v
    have hJv : (J.toEndomorphism x).toLinearMap v = J x v := rfl
    rw [hJv, hJJ, TensorProduct.tmul_neg, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul]
    abel⟩
  map_add' v₁ v₂ := Subtype.ext <| by
    change (1 : ℂ) ⊗ₜ[ℝ] (v₁ + v₂) - Complex.I ⊗ₜ[ℝ] J x (v₁ + v₂) =
      ((1 : ℂ) ⊗ₜ[ℝ] v₁ - Complex.I ⊗ₜ[ℝ] J x v₁) +
        ((1 : ℂ) ⊗ₜ[ℝ] v₂ - Complex.I ⊗ₜ[ℝ] J x v₂)
    simp only [map_add, TensorProduct.tmul_add]; abel
  map_smul' r v := Subtype.ext <| by
    change (1 : ℂ) ⊗ₜ[ℝ] (r • v) - Complex.I ⊗ₜ[ℝ] J x (r • v) =
      r • ((1 : ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J x v)
    simp only [map_smul, TensorProduct.tmul_smul, smul_sub]

@[simp] theorem coe_manifoldOneZeroVec (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    (manifoldOneZeroVec J x v : ℂ ⊗[ℝ] TangentSpace I x) =
      (1 : ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J x v := rfl

theorem realPart_manifoldOneZeroVec (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    TauCeti.realPart (TangentSpace I x) (manifoldOneZeroVec J x v : ℂ ⊗[ℝ] TangentSpace I x) =
      v := by
  simp

theorem manifoldOneZeroVec_realPart (J : SmoothAlmostComplexStructure I M) (x : M)
    (Z : tangentOneZero J x) :
    manifoldOneZeroVec J x (TauCeti.realPart (TangentSpace I x) Z.1) = Z := by
  apply Subtype.ext
  obtain ⟨u, w, hZ⟩ := TauCeti.exists_one_tmul_add_I_tmul Z.1
  have hu : TauCeti.realPart (TangentSpace I x) Z.1 = u := by
    rw [hZ, map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul]; simp
  have heig := (mem_tangentOneZero_iff J x).mp Z.2
  rw [hZ, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, smul_add,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    Complex.I_mul_I, TensorProduct.neg_tmul] at heig
  have him := congrArg (TauCeti.imaginaryPart (TangentSpace I x)) heig
  simp only [map_add, map_neg, TauCeti.imaginaryPart_tmul, Complex.one_im, Complex.I_im,
    zero_smul, one_smul, zero_add, neg_zero, add_zero] at him
  have hw : w = -J x u := by
    have h1 := congrArg (J x) him
    change J x (J x w) = J x u at h1
    rw [J.apply_apply x w] at h1
    exact neg_eq_iff_eq_neg.mp h1
  rw [coe_manifoldOneZeroVec, hu, hZ, hw, TensorProduct.tmul_neg, sub_eq_add_neg]

theorem manifoldOneZeroVec_bijective (J : SmoothAlmostComplexStructure I M) (x : M) :
    Function.Bijective (manifoldOneZeroVec J x) :=
  ⟨fun _ _ h ↦ by
    simpa using congrArg (fun Z : tangentOneZero J x ↦ TauCeti.realPart (TangentSpace I x) Z.1) h,
   fun Z ↦ ⟨TauCeti.realPart (TangentSpace I x) Z.1, manifoldOneZeroVec_realPart J x Z⟩⟩

end OneZeroFiber

section MetricAndCurvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Fiberwise Hermitian metric `h_x(Z, W) = g_ℂ(Z, \bar W)` on `tangentOneZero J x`. -/
@[expose] noncomputable def manifoldHermitianMetric (J : SmoothAlmostComplexStructure I M) (x : M)
    (Z W : tangentOneZero J x) : ℂ :=
  (innerSL ℝ (E := TangentSpace I x)).toBilinForm.baseChange ℂ
    Z.1 (TauCeti.tmulConj (TangentSpace I x) W.1)

/-- Fiberwise squared `(1,0)` norm `|Z|^2 = Re(h_x(Z, Z))`. -/
@[expose] noncomputable def manifoldNormSqOneZero (J : SmoothAlmostComplexStructure I M) (x : M)
    (Z : tangentOneZero J x) : ℝ :=
  (manifoldHermitianMetric J x Z Z).re

private noncomputable def complexifyOneForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ ((Algebra.linearMap ℝ ℂ).comp T)

@[simp] private lemma complexifyOneForm_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] ℝ) (a : ℂ) (x : V) :
    complexifyOneForm T (a ⊗ₜ[ℝ] x) = a * (T x : ℂ) := by
  simp [complexifyOneForm]

private noncomputable def complexifyTwoForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ
    { toFun := fun v ↦ complexifyOneForm (T v)
      map_add' := fun a b ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c d => simp [map_add, mul_add]
        | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
      map_smul' := fun r a ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c d =>
          simp only [complexifyOneForm_tmul, map_smul, smul_eq_mul, Complex.ofReal_mul,
            RingHom.id_apply, Complex.real_smul, LinearMap.smul_apply]
          ring
        | add z₁ z₂ h₁ h₂ =>
          simp only [map_add, LinearMap.smul_apply] at h₁ h₂ ⊢; rw [h₁, h₂] }

@[simp] private lemma complexifyTwoForm_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : ℂ) (x y : V) :
    complexifyTwoForm T (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = (a * b) * (T x y : ℂ) := by
  simp only [complexifyTwoForm, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, complexifyOneForm_tmul]
  ring

private noncomputable def complexifyThreeForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ
    { toFun := fun v ↦ complexifyTwoForm (T v)
      map_add' := fun a b ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul c d =>
          induction v using TensorProduct.inductionOn with
          | tmul e f => simp [map_add, mul_add]
          | add v₁ v₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | add u₁ u₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
      map_smul' := fun r a ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul c d =>
          induction v using TensorProduct.inductionOn with
          | tmul e f =>
            simp only [complexifyTwoForm_tmul, map_smul, smul_eq_mul, Complex.ofReal_mul,
              RingHom.id_apply, Complex.real_smul, LinearMap.smul_apply]
            ring
          | add v₁ v₂ h₁ h₂ =>
            simp only [map_add, LinearMap.smul_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
        | add u₁ u₂ h₁ h₂ =>
          simp only [map_add, LinearMap.smul_apply, LinearMap.add_apply] at h₁ h₂ ⊢
          rw [h₁, h₂] }

@[simp] private lemma complexifyThreeForm_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b c : ℂ) (x y z : V) :
    complexifyThreeForm T (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) (c ⊗ₜ[ℝ] z) =
      (a * b * c) * (T x y z : ℂ) := by
  simp only [complexifyThreeForm, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, complexifyTwoForm_tmul]
  ring

private noncomputable def complexifyFourForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ
    { toFun := fun v ↦ complexifyThreeForm (T v)
      map_add' := fun a b ↦ LinearMap.ext fun t ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul c d =>
          induction u using TensorProduct.inductionOn with
          | tmul e f =>
            induction v using TensorProduct.inductionOn with
            | tmul g h => simp [map_add, mul_add]
            | add v₁ v₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | add u₁ u₂ h₁ h₂ =>
            simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
        | add t₁ t₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
      map_smul' := fun r a ↦ LinearMap.ext fun t ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul c d =>
          induction u using TensorProduct.inductionOn with
          | tmul e f =>
            induction v using TensorProduct.inductionOn with
            | tmul g h =>
              simp only [complexifyThreeForm_tmul, map_smul, smul_eq_mul, Complex.ofReal_mul,
                RingHom.id_apply, Complex.real_smul, LinearMap.smul_apply]
              ring
            | add v₁ v₂ h₁ h₂ =>
              simp only [map_add, LinearMap.smul_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
          | add u₁ u₂ h₁ h₂ =>
            simp only [map_add, LinearMap.smul_apply, LinearMap.add_apply] at h₁ h₂ ⊢
            rw [h₁, h₂]
        | add t₁ t₂ h₁ h₂ =>
          simp only [map_add, LinearMap.smul_apply, LinearMap.add_apply] at h₁ h₂ ⊢
          rw [h₁, h₂] }

@[simp] private lemma complexifyFourForm_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b c d : ℂ) (x y u v : V) :
    complexifyFourForm T (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) (c ⊗ₜ[ℝ] u) (d ⊗ₜ[ℝ] v) =
      (a * b * c * d) * (T x y u v : ℂ) := by
  simp only [complexifyFourForm, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, complexifyThreeForm_tmul]
  ring

private lemma complexifyFourForm_map {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (φ : V₁ →ₗ[ℝ] V₂)
    (T₁ : V₁ →ₗ[ℝ] V₁ →ₗ[ℝ] V₁ →ₗ[ℝ] V₁ →ₗ[ℝ] ℝ)
    (T₂ : V₂ →ₗ[ℝ] V₂ →ₗ[ℝ] V₂ →ₗ[ℝ] V₂ →ₗ[ℝ] ℝ)
    (hT : ∀ x y u v : V₁, T₂ (φ x) (φ y) (φ u) (φ v) = T₁ x y u v)
    (A B C D : ℂ ⊗[ℝ] V₁) :
    complexifyFourForm T₂ (φ.baseChange ℂ A) (φ.baseChange ℂ B)
        (φ.baseChange ℂ C) (φ.baseChange ℂ D) =
      complexifyFourForm T₁ A B C D := by
  induction A using TensorProduct.inductionOn with
  | tmul a x =>
    induction B using TensorProduct.inductionOn with
    | tmul b y =>
      induction C using TensorProduct.inductionOn with
      | tmul c u =>
        induction D using TensorProduct.inductionOn with
        | tmul d v =>
          simp only [LinearMap.baseChange_tmul, complexifyFourForm_tmul, hT]
        | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | add C₁ C₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | add B₁ B₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | add A₁ A₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

variable [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private noncomputable def manifoldRealCurv4 (J : SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun a ↦
            { toFun := fun b ↦ ⟪(manifoldChernConnection J).curvatureTensor x u v a, b⟫
              map_add' := fun b₁ b₂ ↦ inner_add_right _ b₁ b₂
              map_smul' := fun r b ↦ inner_smul_right _ b r }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
            simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
              inner_add_left]
          map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
            simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, RingHom.id_apply] }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left]
      map_smul' := fun r v ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, RingHom.id_apply] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left]
  map_smul' r u := LinearMap.ext fun v ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left,
      starRingEnd_apply, star_trivial, smul_eq_mul, RingHom.id_apply]

/-- The complexified `(1,0)` Chern curvature four-tensor `R_x(Z, \bar W, U, \bar V)` at `x : M`. -/
noncomputable def manifoldChernCurv4 (J : SmoothAlmostComplexStructure I M) (x : M)
    (Z W U V : tangentOneZero J x) : ℂ :=
  complexifyFourForm (manifoldRealCurv4 J x) Z.1 (TauCeti.tmulConj (TangentSpace I x) W.1)
    U.1 (TauCeti.tmulConj (TangentSpace I x) V.1)

/-- Evaluating `manifoldChernCurv4` via any `ℂ`-multilinear `4`-form on `ℂ ⊗[ℝ] T_x M` that agrees
with `⟪(manifoldChernConnection J).curvatureTensor x a b c, d⟫` on real pure tensors. -/
theorem manifoldChernCurv4_eq_complexify (J : SmoothAlmostComplexStructure I M) (x : M)
    (Φ : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ]
      (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] ℂ)
    (hΦ : ∀ a b c d : TangentSpace I x,
      Φ ((1 : ℂ) ⊗ₜ[ℝ] a) ((1 : ℂ) ⊗ₜ[ℝ] b) ((1 : ℂ) ⊗ₜ[ℝ] c) ((1 : ℂ) ⊗ₜ[ℝ] d) =
        (⟪(manifoldChernConnection J).curvatureTensor x a b c, d⟫ : ℂ))
    (Z W U V : tangentOneZero J x) :
    manifoldChernCurv4 J x Z W U V =
      Φ Z.1 (TauCeti.tmulConj (TangentSpace I x) W.1)
        U.1 (TauCeti.tmulConj (TangentSpace I x) V.1) := by
  have hgen : ∀ A B C D : ℂ ⊗[ℝ] TangentSpace I x,
      complexifyFourForm (manifoldRealCurv4 J x) A B C D = Φ A B C D := by
    intro A B C D
    induction A using TensorProduct.inductionOn with
    | tmul a x₀ =>
      induction B using TensorProduct.inductionOn with
      | tmul b y₀ =>
        induction C using TensorProduct.inductionOn with
        | tmul c u₀ =>
          induction D using TensorProduct.inductionOn with
          | tmul d v₀ =>
            have ha : a ⊗ₜ[ℝ] x₀ = a • ((1 : ℂ) ⊗ₜ[ℝ] x₀) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have hb : b ⊗ₜ[ℝ] y₀ = b • ((1 : ℂ) ⊗ₜ[ℝ] y₀) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have hc : c ⊗ₜ[ℝ] u₀ = c • ((1 : ℂ) ⊗ₜ[ℝ] u₀) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have hd : d ⊗ₜ[ℝ] v₀ = d • ((1 : ℂ) ⊗ₜ[ℝ] v₀) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [complexifyFourForm_tmul, ha, hb, hc, hd]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hΦ]
            change (a * b * c * d) *
                (⟪(manifoldChernConnection J).curvatureTensor x x₀ y₀ u₀, v₀⟫ : ℂ) =
              d * (c * (b * (a *
                (⟪(manifoldChernConnection J).curvatureTensor x x₀ y₀ u₀, v₀⟫ : ℂ))))
            ring
          | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | add C₁ C₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | add B₁ B₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | add A₁ A₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  exact hgen Z.1 (TauCeti.tmulConj (TangentSpace I x) W.1) U.1
    (TauCeti.tmulConj (TangentSpace I x) V.1)

/-- The Chern holomorphic sectional curvature `H_x(Z) = Re(R_x(Z, \bar Z, Z, \bar Z)) / |Z|^4`
at `x : M` in direction `Z ∈ T^{1,0}_x M`. -/
@[expose] noncomputable def manifoldChernHSC (J : SmoothAlmostComplexStructure I M) (x : M)
    (Z : tangentOneZero J x) : ℝ :=
  (manifoldChernCurv4 J x Z Z Z Z).re / (manifoldNormSqOneZero J x Z) ^ 2

theorem manifoldChernHSC_def (J : SmoothAlmostComplexStructure I M) (x : M)
    (Z : tangentOneZero J x) :
    manifoldChernHSC J x Z =
      (manifoldChernCurv4 J x Z Z Z Z).re / (manifoldNormSqOneZero J x Z) ^ 2 := rfl

/-- `(M, J, g)` has constant Chern holomorphic sectional curvature equal to `c : ℝ`. -/
@[expose] def HasConstManifoldChernHSC (J : SmoothAlmostComplexStructure I M) (c : ℝ) : Prop :=
  ∀ (x : M) (Z : tangentOneZero J x), Z ≠ 0 → manifoldChernHSC J x Z = c

/-- `(M, J, g)` has constant Chern holomorphic sectional curvature. -/
@[expose] def HasConstantManifoldChernHSC (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∃ c : ℝ, HasConstManifoldChernHSC J c

end MetricAndCurvature

end ManifoldChernCurvatureAndHSC

section IsometryTransport

variable {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

omit [T2Space M₁] [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [T2Space M₂] [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
/-- A surjective pseudoholomorphic local Riemannian isometry transports vanishing of the
Nijenhuis tensor (`N_{J₁} = 0 → N_{J₂} = 0`). -/
theorem nijenhuis_eq_zero_of_isLocalRiemannianIsometry
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f)
    (hsurj : Function.Surjective f) (hfJ : IsPseudoholomorphic J₁ J₂ f)
    (hN₁ : J₁.nijenhuis = 0) : J₂.nijenhuis = 0 := by
  have _ : CompleteSpace E₁ := FiniteDimensional.completeSpace ℝ E₁
  have _ : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
  have _ : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  ext y v w
  obtain ⟨x, rfl⟩ := hsurj y
  let V₂ := extend E₂ v
  let W₂ := extend E₂ w
  have hV₂m : MDiffAt (T% V₂) (f x) := mdifferentiableAt_extend I₂ E₂ v
  have hW₂m : MDiffAt (T% W₂) (f x) := mdifferentiableAt_extend I₂ E₂ w
  let V₁ := VectorField.mpullback I₁ I₂ f V₂
  let W₁ := VectorField.mpullback I₁ I₂ f W₂
  have hV₁ : MDiffAt (T% V₁) x := hf.mdifferentiableAt_mpullback hV₂m
  have hW₁ : MDiffAt (T% W₁) x := hf.mdifferentiableAt_mpullback hW₂m
  have hJpull : ∀ (Z₂ : Π z : M₂, TangentSpace I₂ z),
      (fun z ↦ J₁ z (VectorField.mpullback I₁ I₂ f Z₂ z)) =
        VectorField.mpullback I₁ I₂ f (fun z ↦ J₂ z (Z₂ z)) := fun Z₂ ↦ funext fun z ↦ by
    apply (hf.mfderiv_injective z)
    rw [hf.mfderiv_apply_mpullback, (hfJ.isPseudoholomorphicAt z).mfderiv_apply_commute,
      hf.mfderiv_apply_mpullback]
  have hbr : ∀ (A₂ B₂ : Π z : M₂, TangentSpace I₂ z),
      MDiffAt (T% A₂) (f x) → MDiffAt (T% B₂) (f x) →
      mfderiv I₁ I₂ f x (mlieBracket I₁ (VectorField.mpullback I₁ I₂ f A₂)
        (VectorField.mpullback I₁ I₂ f B₂) x) = mlieBracket I₂ A₂ B₂ (f x) := by
    intro A₂ B₂ hA₂ hB₂
    have hmp := VectorField.mpullback_mlieBracket (I := I₁) (I' := I₂) (f := f) (x₀ := x)
      hA₂ hB₂ hf.contMDiff.contMDiffAt (by simp)
    rw [← hmp, hf.mfderiv_apply_mpullback]
  have hN1 := congrArg (mfderiv I₁ I₂ f x) (J₁.nijenhuis_apply hV₁ hW₁)
  rw [hN₁, Pi.zero_apply, zero_apply, zero_apply, map_zero, map_sub, map_sub, map_sub] at hN1
  let JV₂ : Π z : M₂, TangentSpace I₂ z := fun z ↦ J₂ z (V₂ z)
  let JW₂ : Π z : M₂, TangentSpace I₂ z := fun z ↦ J₂ z (W₂ z)
  have hJ1V : (fun z ↦ J₁ z (V₁ z)) = VectorField.mpullback I₁ I₂ f JV₂ := hJpull V₂
  have hJ1W : (fun z ↦ J₁ z (W₁ z)) = VectorField.mpullback I₁ I₂ f JW₂ := hJpull W₂
  change 0 = mfderiv I₁ I₂ f x (mlieBracket I₁ (fun z ↦ J₁ z (V₁ z)) (fun z ↦ J₁ z (W₁ z)) x) -
      mfderiv I₁ I₂ f x (mlieBracket I₁ V₁ W₁ x) -
      mfderiv I₁ I₂ f x (J₁ x (mlieBracket I₁ (fun z ↦ J₁ z (V₁ z)) W₁ x)) -
      mfderiv I₁ I₂ f x (J₁ x (mlieBracket I₁ V₁ (fun z ↦ J₁ z (W₁ z)) x)) at hN1
  rw [hJ1V, hJ1W,
    hbr JV₂ JW₂ (J₂.mdifferentiableAt_apply hV₂m) (J₂.mdifferentiableAt_apply hW₂m),
    hbr V₂ W₂ hV₂m hW₂m,
    (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute,
    hbr JV₂ W₂ (J₂.mdifferentiableAt_apply hV₂m) hW₂m,
    (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute,
    hbr V₂ JW₂ hV₂m (J₂.mdifferentiableAt_apply hW₂m)] at hN1
  have hN2 := J₂.nijenhuis_apply hV₂m hW₂m
  change J₂.nijenhuis (f x) (V₂ (f x)) (W₂ (f x)) =
      mlieBracket I₂ JV₂ JW₂ (f x) - mlieBracket I₂ V₂ W₂ (f x) -
        J₂ (f x) (mlieBracket I₂ JV₂ W₂ (f x)) -
        J₂ (f x) (mlieBracket I₂ V₂ JW₂ (f x)) at hN2
  rw [← hN2] at hN1
  have hV₂x : V₂ (f x) = v := extend_apply_self E₂ v
  have hW₂x : W₂ (f x) = w := extend_apply_self E₂ w
  rw [hV₂x, hW₂x] at hN1
  exact hN1.symm

omit [T2Space M₁] [T2Space M₂] in
theorem mfderiv_manifoldChernConnection_mpullback
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) (hfJ : IsPseudoholomorphic J₁ J₂ f)
    {σ : Π y : M₂, TangentSpace I₂ y} {x : M₁} (hσ : MDiffAt (T% σ) (f x))
    (v : TangentSpace I₁ x) :
    mfderiv I₁ I₂ f x (manifoldChernConnection J₁ (VectorField.mpullback I₁ I₂ f σ) x v) =
      manifoldChernConnection J₂ σ (f x) (mfderiv I₁ I₂ f x v) := by
  have _ : CompleteSpace E₁ := FiniteDimensional.completeSpace ℝ E₁
  have _ : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
  have _ : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  simp only [manifoldChernConnection, CovariantDerivative.addOneForm_apply,
    add_apply, map_add]
  congr 1
  · exact hf.mfderiv_leviCivitaConnection_mpullback hσ v
  · refine ext_inner_right ℝ fun w' ↦ ?_
    obtain ⟨w, rfl⟩ := hf.mfderiv_surjective x w'
    rw [hf.inner_mfderiv x, inner_manifoldChernOneForm, inner_manifoldChernOneForm]
    have hform : TauCeti.mpullback I₁ I₂ f J₂.fundamentalTwoForm.1 = J₁.fundamentalTwoForm.1 := by
      ext z a
      have ha : a = ![a 0, a 1] := (FinVec.etaExpand_eq a).symm
      have hvec : (fun i ↦ mfderiv I₁ I₂ f z (![a 0, a 1] i)) =
          ![mfderiv I₁ I₂ f z (a 0), mfderiv I₁ I₂ f z (a 1)] := by
        ext i; fin_cases i <;> rfl
      rw [ha, TauCeti.mpullback_apply, hvec, ← SmoothBundleForm.eval₂_apply,
        ← SmoothBundleForm.eval₂_apply, hJ₂.fundamentalTwoForm_eval₂_eq,
        hJ₁.fundamentalTwoForm_eval₂_eq, ← (hfJ.isPseudoholomorphicAt z).mfderiv_apply_commute,
        hf.inner_mfderiv z]
    have hdω : mextDeriv J₁.fundamentalTwoForm.1 x
          ![J₁ x v, VectorField.mpullback I₁ I₂ f σ x, w] =
        mextDeriv J₂.fundamentalTwoForm.1 (f x)
          ![J₂ (f x) (mfderiv I₁ I₂ f x v), σ (f x), mfderiv I₁ I₂ f x w] := by
      rw [← hform, ← TauCeti.mpullback_mextDeriv_at (hf.contMDiff.contMDiffAt.of_le (by simp))
        (J₂.fundamentalTwoForm.isSmoothForm.contMDiff.contMDiffAt.of_le (by simp)),
        TauCeti.mpullback_apply]
      have hvec : (fun i ↦ mfderiv I₁ I₂ f x
            (![J₁ x v, VectorField.mpullback I₁ I₂ f σ x, w] i)) =
          ![J₂ (f x) (mfderiv I₁ I₂ f x v), σ (f x), mfderiv I₁ I₂ f x w] := by
        ext i; fin_cases i
        · exact (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute v
        · exact hf.mfderiv_apply_mpullback σ x
        · rfl
      rw [hvec]
    rw [hdω]

omit [T2Space M₁] [T2Space M₂] in
private lemma mpullback_manifoldChernConnection_apply
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) (hfJ : IsPseudoholomorphic J₁ J₂ f)
    {σ : Π y : M₂, TangentSpace I₂ y} {x : M₁} (hσ : MDiffAt (T% σ) (f x))
    (V : Π y : M₂, TangentSpace I₂ y) :
    manifoldChernConnection J₁ (VectorField.mpullback I₁ I₂ f σ) x
        (VectorField.mpullback I₁ I₂ f V x) =
      VectorField.mpullback I₁ I₂ f (fun y ↦ manifoldChernConnection J₂ σ y (V y)) x := by
  symm
  rw [hf.mpullback_apply_eq_iff]
  symm
  rw [mfderiv_manifoldChernConnection_mpullback hJ₁ hJ₂ hf hfJ hσ,
    hf.mfderiv_apply_mpullback]

theorem mfderiv_manifoldChernCurvatureTensor
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) (hfJ : IsPseudoholomorphic J₁ J₂ f)
    (x : M₁) (u v w : TangentSpace I₁ x) :
    mfderiv I₁ I₂ f x ((manifoldChernConnection J₁).curvatureTensor x u v w) =
      (manifoldChernConnection J₂).curvatureTensor (f x)
        (mfderiv I₁ I₂ f x u) (mfderiv I₁ I₂ f x v) (mfderiv I₁ I₂ f x w) := by
  have _ : CompleteSpace E₁ := FiniteDimensional.completeSpace ℝ E₁
  have _ : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
  have _ : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, hXu, hXf⟩ := hf.exists_contMDiff_mpullback_apply_eq u
  obtain ⟨Y, hY, hYv, hYf⟩ := hf.exists_contMDiff_mpullback_apply_eq v
  obtain ⟨Z, hZ, hZw, hZf⟩ := hf.exists_contMDiff_mpullback_apply_eq w
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull : ∀ {W : Π y : M₂, TangentSpace I₂ y},
      (fun y ↦ manifoldChernConnection J₁ (VectorField.mpullback I₁ I₂ f Z) y
        (VectorField.mpullback I₁ I₂ f W y)) =
        VectorField.mpullback I₁ I₂ f (fun y ↦ manifoldChernConnection J₂ Z y (W y)) :=
    fun {W} ↦ funext fun y ↦
      mpullback_manifoldChernConnection_apply hJ₁ hJ₂ hf hfJ (hZd (f y)) W
  have hsmooth : ∀ {W : Π y : M₂, TangentSpace I₂ y}, CMDiff ∞ (T% W) →
      MDiff (T% (fun y ↦ manifoldChernConnection J₂ Z y (W y))) := fun hW ↦
    ((manifoldChernConnection J₂).contMDiff_apply hW (by simpa using hZ)).mdifferentiable
      (by simp)
  have hbracket : mlieBracket I₁ (VectorField.mpullback I₁ I₂ f X)
        (VectorField.mpullback I₁ I₂ f Y) x =
      VectorField.mpullback I₁ I₂ f (mlieBracket I₂ X Y) x :=
    (VectorField.mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [← hXf, ← hYf, ← hZf, (manifoldChernConnection J₂).curvatureTensor_apply (f x) hX hY hZ,
    ← hXu, ← hYv, ← hZw, (manifoldChernConnection J₁).curvatureTensor_apply x
      (hf.contMDiff_mpullback hX) (hf.contMDiff_mpullback hY) (hf.contMDiff_mpullback hZ),
    CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    hpull, hpull, hbracket, map_sub, map_sub,
    mfderiv_manifoldChernConnection_mpullback hJ₁ hJ₂ hf hfJ (hsmooth hY (f x)),
    mfderiv_manifoldChernConnection_mpullback hJ₁ hJ₂ hf hfJ (hsmooth hX (f x)),
    mfderiv_manifoldChernConnection_mpullback hJ₁ hJ₂ hf hfJ (hZd (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

theorem curvatureTensor_eq_zero_iff_of_isLocalRiemannianIsometry
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f)
    (hsurj : Function.Surjective f) (hfJ : IsPseudoholomorphic J₁ J₂ f) :
    (∀ x : M₁, (manifoldChernConnection J₁).curvatureTensor x = 0) ↔
      (∀ y : M₂, (manifoldChernConnection J₂).curvatureTensor y = 0) := by
  constructor
  · intro h1 y
    obtain ⟨x, rfl⟩ := hsurj y
    ext u' v' w'
    obtain ⟨u, rfl⟩ := hf.mfderiv_surjective x u'
    obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x v'
    obtain ⟨w, rfl⟩ := hf.mfderiv_surjective x w'
    rw [← mfderiv_manifoldChernCurvatureTensor hJ₁ hJ₂ hf hfJ x u v w, h1 x]
    simp
  · intro h2 x
    ext u v w
    apply hf.mfderiv_injective x
    rw [mfderiv_manifoldChernCurvatureTensor hJ₁ hJ₂ hf hfJ x u v w, h2 (f x)]
    simp

/-- Complex-linear differential `(1,0)` map `T^{1,0}_x M₁ → T^{1,0}_{f(x)} M₂` induced by a
pseudoholomorphic map `f : M₁ → M₂`. -/
noncomputable def mapOneZero {J₁ : SmoothAlmostComplexStructure I₁ M₁}
    {J₂ : SmoothAlmostComplexStructure I₂ M₂} {f : M₁ → M₂}
    (hfJ : IsPseudoholomorphic J₁ J₂ f) (x : M₁) :
    tangentOneZero J₁ x →ₗ[ℂ] tangentOneZero J₂ (f x) where
  toFun Z := ⟨(mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1, by
    obtain ⟨v, hv⟩ := (manifoldOneZeroVec_bijective J₁ x).2 Z
    rw [← hv, coe_manifoldOneZeroVec, map_sub, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe,
      (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute]
    exact (manifoldOneZeroVec J₂ (f x) (mfderiv I₁ I₂ f x v)).2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

omit [FiniteDimensional ℝ E₁] [T2Space M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [FiniteDimensional ℝ E₂] [T2Space M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
theorem mapOneZero_manifoldOneZeroVec {J₁ : SmoothAlmostComplexStructure I₁ M₁}
    {J₂ : SmoothAlmostComplexStructure I₂ M₂} {f : M₁ → M₂}
    (hfJ : IsPseudoholomorphic J₁ J₂ f) (x : M₁) (v : TangentSpace I₁ x) :
    mapOneZero hfJ x (manifoldOneZeroVec J₁ x v) =
      manifoldOneZeroVec J₂ (f x) (mfderiv I₁ I₂ f x v) :=
  Subtype.ext <| by
    change (mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J₁ x v) = _
    rw [coe_manifoldOneZeroVec, map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      ContinuousLinearMap.coe_coe, (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute]

omit [FiniteDimensional ℝ E₁] [T2Space M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [FiniteDimensional ℝ E₂] [T2Space M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
theorem mapOneZero_bijective {J₁ : SmoothAlmostComplexStructure I₁ M₁}
    {J₂ : SmoothAlmostComplexStructure I₂ M₂} {f : M₁ → M₂}
    (hf : IsLocalRiemannianIsometry I₁ I₂ f) (hfJ : IsPseudoholomorphic J₁ J₂ f) (x : M₁) :
    Function.Bijective (mapOneZero hfJ x) := by
  constructor
  · intro Z₁ Z₂ h
    obtain ⟨v₁, rfl⟩ := (manifoldOneZeroVec_bijective J₁ x).2 Z₁
    obtain ⟨v₂, rfl⟩ := (manifoldOneZeroVec_bijective J₁ x).2 Z₂
    rw [mapOneZero_manifoldOneZeroVec, mapOneZero_manifoldOneZeroVec] at h
    have hv := (manifoldOneZeroVec_bijective J₂ (f x)).1 h
    rw [hf.mfderiv_injective x hv]
  · intro W
    obtain ⟨w, rfl⟩ := (manifoldOneZeroVec_bijective J₂ (f x)).2 W
    obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x w
    exact ⟨manifoldOneZeroVec J₁ x v, mapOneZero_manifoldOneZeroVec hfJ x v⟩

private lemma baseChange_tmulConj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (φ : V₁ →ₗ[ℝ] V₂) (Z : ℂ ⊗[ℝ] V₁) :
    φ.baseChange ℂ (TauCeti.tmulConj V₁ Z) = TauCeti.tmulConj V₂ (φ.baseChange ℂ Z) := by
  induction Z using TensorProduct.inductionOn with
  | tmul c v => simp
  | add Z₁ Z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma innerSL_baseChange_map {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] (φ : V₁ →ₗ[ℝ] V₂)
    (hφ : ∀ u v : V₁, ⟪φ u, φ v⟫ = ⟪u, v⟫) (A B : ℂ ⊗[ℝ] V₁) :
    (innerSL ℝ (E := V₂)).toBilinForm.baseChange ℂ (φ.baseChange ℂ A) (φ.baseChange ℂ B) =
      (innerSL ℝ (E := V₁)).toBilinForm.baseChange ℂ A B := by
  induction A using TensorProduct.inductionOn with
  | tmul a u =>
    induction B using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        ContinuousLinearMap.toBilinForm_apply]
      change ((innerSL ℝ (E := V₂)) (φ u) (φ v)) • (a * b) =
        ((innerSL ℝ (E := V₁)) u v) • (a * b)
      simp only [innerSL_apply_apply, hφ]
    | add B₁ B₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add A₁ A₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

theorem manifoldChernHSC_mapOneZero
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) (hfJ : IsPseudoholomorphic J₁ J₂ f)
    (x : M₁) (Z : tangentOneZero J₁ x) :
    manifoldChernHSC J₂ (f x) (mapOneZero hfJ x Z) = manifoldChernHSC J₁ x Z := by
  have hmet : manifoldHermitianMetric J₂ (f x) (mapOneZero hfJ x Z) (mapOneZero hfJ x Z) =
      manifoldHermitianMetric J₁ x Z Z := by
    change (innerSL ℝ (E := TangentSpace I₂ (f x))).toBilinForm.baseChange ℂ
        ((mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1)
        (TauCeti.tmulConj (TangentSpace I₂ (f x))
          ((mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1)) =
      manifoldHermitianMetric J₁ x Z Z
    rw [← baseChange_tmulConj,
      innerSL_baseChange_map (mfderiv I₁ I₂ f x).toLinearMap (hf.inner_mfderiv x)]
    rfl
  have hnorm : manifoldNormSqOneZero J₂ (f x) (mapOneZero hfJ x Z) =
      manifoldNormSqOneZero J₁ x Z := by
    simp only [manifoldNormSqOneZero, hmet]
  have hcurv : manifoldChernCurv4 J₂ (f x) (mapOneZero hfJ x Z) (mapOneZero hfJ x Z)
        (mapOneZero hfJ x Z) (mapOneZero hfJ x Z) =
      manifoldChernCurv4 J₁ x Z Z Z Z := by
    change complexifyFourForm (manifoldRealCurv4 J₂ (f x))
        ((mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1)
        (TauCeti.tmulConj (TangentSpace I₂ (f x))
          ((mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1))
        ((mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1)
        (TauCeti.tmulConj (TangentSpace I₂ (f x))
          ((mfderiv I₁ I₂ f x).toLinearMap.baseChange ℂ Z.1)) =
      manifoldChernCurv4 J₁ x Z Z Z Z
    rw [← baseChange_tmulConj]
    refine complexifyFourForm_map (mfderiv I₁ I₂ f x).toLinearMap
      (manifoldRealCurv4 J₁ x) (manifoldRealCurv4 J₂ (f x)) (fun a b c d ↦ ?_) _ _ _ _
    change ⟪(manifoldChernConnection J₂).curvatureTensor (f x)
        (mfderiv I₁ I₂ f x a) (mfderiv I₁ I₂ f x b) (mfderiv I₁ I₂ f x c),
        mfderiv I₁ I₂ f x d⟫ =
      ⟪(manifoldChernConnection J₁).curvatureTensor x a b c, d⟫
    rw [← mfderiv_manifoldChernCurvatureTensor hJ₁ hJ₂ hf hfJ x a b c, hf.inner_mfderiv x]
  rw [manifoldChernHSC, manifoldChernHSC, hnorm, hcurv]

theorem hasConstManifoldChernHSC_iff_of_isLocalRiemannianIsometry
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f)
    (hsurj : Function.Surjective f) (hfJ : IsPseudoholomorphic J₁ J₂ f) (c : ℝ) :
    HasConstManifoldChernHSC J₁ c ↔ HasConstManifoldChernHSC J₂ c := by
  constructor
  · intro h1 y W hW
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨Z, rfl⟩ := (mapOneZero_bijective hf hfJ x).2 W
    have hZ : Z ≠ 0 := fun h0 ↦ hW (by rw [h0, map_zero])
    rw [manifoldChernHSC_mapOneZero hJ₁ hJ₂ hf hfJ x Z]
    exact h1 x Z hZ
  · intro h2 x Z hZ
    have hW : mapOneZero hfJ x Z ≠ 0 := fun h0 ↦
      hZ ((mapOneZero_bijective hf hfJ x).1 (h0.trans (map_zero _).symm))
    rw [← manifoldChernHSC_mapOneZero hJ₁ hJ₂ hf hfJ x Z]
    exact h2 (f x) (mapOneZero hfJ x Z) hW

theorem hasConstantManifoldChernHSC_iff_of_isLocalRiemannianIsometry
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian)
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f)
    (hsurj : Function.Surjective f) (hfJ : IsPseudoholomorphic J₁ J₂ f) :
    HasConstantManifoldChernHSC J₁ ↔ HasConstantManifoldChernHSC J₂ :=
  exists_congr fun c ↦
    hasConstManifoldChernHSC_iff_of_isLocalRiemannianIsometry hJ₁ hJ₂ hf hsurj hfJ c

end IsometryTransport

end Papers.arxiv_2610_34820
