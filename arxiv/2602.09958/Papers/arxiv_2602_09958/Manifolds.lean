module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Papers.arxiv_2602_09958.Defs

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Papers.arxiv_2602_09958.ComplexQuotient
import Papers.arxiv_2602_09958.PathDependent
import Papers.arxiv_2602_09958.RealQuotient

/-!
# Smooth Manifold Generalizations of Multivariable l'Hôpital Rules

This module formalizes Section 5 (`sec:Generalizations`) of Albert Chern and Sadashige Ishida,
*l'Hôpital rules for complex-valued functions in higher dimensions* (`arXiv:2602.09958v1`),
extending the multivariable real quotient theorem (Theorem 2), the path-dependent complex l'Hôpital
rule (Theorem 3), and the continuous complex quotient characterization (Theorem 4 and Corollary 1)
from open subsets of Banach spaces to arbitrary boundaryless `C^k` (`1 ≤ k`, including `k = ∞`)
manifolds modeled on a real Banach space `E`, under standard Lean axioms.

## Main declarations

- `HasRealSimpleZerosM`, `HasComplexSimpleZerosM`, `derivRatioM`, `derivRatioMatrixM`,
  `ComplexLinearlyRelatedM`: manifold analogues of simple zeros, derivative ratios, and complex
  linearity.
- `mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm`,
  `mfderiv_eq_fderiv_comp_extChartAt_symm`, `mvfderiv_eq_fderiv_comp_extChartAt_symm`,
  `derivRatioM_eq_of_comp`, `derivRatioM_eq_derivRatio_chart_at`,
  `derivRatioM_eq_derivRatio_chart`, `derivRatioMatrixM_eq_derivRatioMatrix_chart`,
  `mvfderiv_eq_derivRatioM_comp`: chart-transfer bridges.
- `real_quotient_manifold_contDiff`, `real_quotient_manifold_smooth`: real smooth quotient on
  `C^k` and `C^∞` manifolds.
- `path_dependent_lhopital_manifold_limit`, `path_dependent_lhopital_manifold_local_contDiff`,
  `path_dependent_lhopital_manifold_local_smooth`,
  `path_dependent_lhopital_manifold_global_contDiff`: path-dependent complex l'Hôpital rule on
  `C^k` and `C^∞` manifolds.
- `complex_quotient_manifold_iff`, `complexLinearlyRelatedM_equivalence_c1`: continuous complex
  quotient characterization and equivalence relation on `C¹` manifolds.

## Source correspondence

- Section 5 (`sec:Generalizations`, lines 345–350): manifold generalizations of Theorems 2, 3, and
  4 (and Corollary 1) at full `C^k` (`1 ≤ k`) and `C^∞` regularity.

## Formalization Notes

None (the local/global regularity distinction for Theorem 3 recorded in `PathDependent.lean`
carries over to manifolds via `path_dependent_lhopital_manifold_local_contDiff` and
`path_dependent_lhopital_manifold_global_contDiff`).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2602_09958

section DefsAndBridges

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]

/-! ### Manifold definitions -/

/-- A real-valued function on `M` has simple zeros if `mfderiv f a ≠ 0` at every zero `a : M`. -/
def HasRealSimpleZerosM (f : M → ℝ) : Prop :=
  ∀ a : M, f a = 0 → mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f a ≠ 0

/-- Unfolding lemma for `HasRealSimpleZerosM`. -/
@[simp, grind =]
theorem hasRealSimpleZerosM_iff {f : M → ℝ} :
    HasRealSimpleZerosM (E := E) f ↔
      ∀ a : M, f a = 0 → mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f a ≠ 0 := Iff.rfl

/-- A complex-valued function on `M` has simple zeros if `mfderiv f a` is surjective at every
zero `a : M`. -/
def HasComplexSimpleZerosM (f : M → ℂ) : Prop :=
  ∀ a : M, f a = 0 → Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) f a)

/-- Unfolding lemma for `HasComplexSimpleZerosM`. -/
@[simp, grind =]
theorem hasComplexSimpleZerosM_iff {f : M → ℂ} :
    HasComplexSimpleZerosM (E := E) f ↔
      ∀ a : M, f a = 0 → Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) f a) := Iff.rfl

/-- The ratio of manifold derivatives `(Df / Dg)_a : ℂ →L[ℝ] ℂ`, defined as the unique `ℝ`-linear
endomorphism of `ℂ` satisfying `mvfderiv (𝓘(ℝ, E)) f a = A ∘L mvfderiv (𝓘(ℝ, E)) g a` when it
exists (and `0` otherwise). -/
noncomputable def derivRatioM (f g : M → ℂ) (a : M) : ℂ →L[ℝ] ℂ := by
  classical
  exact if h : ∃ A : ℂ →L[ℝ] ℂ, mvfderiv (𝓘(ℝ, E)) f a = A.comp (mvfderiv (𝓘(ℝ, E)) g a) then
    h.choose
  else 0

/-- The `2 × 2` real matrix `(Df / Dg)_a ∈ ℝ^{2 × 2}` representing `derivRatioM f g a`. -/
noncomputable def derivRatioMatrixM (f g : M → ℂ) (a : M) : Matrix (Fin 2) (Fin 2) ℝ :=
  toComplexMatrix (derivRatioM (E := E) f g a)

/-- Definitional equation for `derivRatioMatrixM`. -/
theorem derivRatioMatrixM_def (f g : M → ℂ) (a : M) :
    derivRatioMatrixM (E := E) f g a = toComplexMatrix (derivRatioM (E := E) f g a) := by rfl

/-- Complex linearity relation on `M`: `derivRatioMatrixM f g a` is a scaled rotation at every
zero `a : M` of `f`. -/
def ComplexLinearlyRelatedM (f g : M → ℂ) : Prop :=
  ∀ a : M, f a = 0 → IsScaledRotation (derivRatioMatrixM (E := E) f g a)

/-- Unfolding lemma for `ComplexLinearlyRelatedM`. -/
@[simp, grind =]
theorem complexLinearlyRelatedM_iff {f g : M → ℂ} :
    ComplexLinearlyRelatedM (E := E) f g ↔
      ∀ a : M, f a = 0 → IsScaledRotation (derivRatioMatrixM (E := E) f g a) := Iff.rfl

/-! ### Chart-bridge lemmas -/

private lemma enat_coe_ne_zero {k : ℕ∞} (hk : 1 ≤ k) : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := fun h0 ↦
  absurd ((by exact_mod_cast h0 : k = 0) ▸ hk) (by decide)

/-- Manifold differentiability of `f : M → F` at `a` is equivalent to Fréchet differentiability
of `f ∘ (extChartAt (𝓘(ℝ, E)) a).symm` at `extChartAt (𝓘(ℝ, E)) a a`. -/
theorem mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm {f : M → F} {a : M} :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a ↔
      DifferentiableAt ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a) := by
  rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
  have hwr : writtenInExtChartAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) a f = f ∘ (extChartAt (𝓘(ℝ, E)) a).symm := by
    ext y; simp [writtenInExtChartAt]
  rw [hwr]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  refine (h.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℝ, E)) a)).congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)] with x hx
  simp only [Function.comp_apply, PartialEquiv.left_inv _ hx]

/-- Identification of `mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a` with
`fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a)` conjugated by the model
tangent-space casts. -/
theorem mfderiv_eq_fderiv_comp_extChartAt_symm (f : M → F) (a : M) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a)).comp
          (tangentSpaceCastModel (𝓘(ℝ, E)) a).toContinuousLinearMap) := by
  by_cases hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a
  · have hwr : writtenInExtChartAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) a f =
        f ∘ (extChartAt (𝓘(ℝ, E)) a).symm := by ext y; simp [writtenInExtChartAt]
    rw [hf.mfderiv, hwr, ModelWithCorners.range_eq_univ, fderivWithin_univ]; rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt
        (mt mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr hf)]
    simp

/-- Identification of `mvfderiv (𝓘(ℝ, E)) f a` with
`fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a)` composed with
`tangentSpaceCastModel (𝓘(ℝ, E)) a`. -/
theorem mvfderiv_eq_fderiv_comp_extChartAt_symm (f : M → F) (a : M) :
    mvfderiv (𝓘(ℝ, E)) f a =
      (fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a)).comp
        (tangentSpaceCastModel (𝓘(ℝ, E)) a).toContinuousLinearMap := by
  ext v; simp [mvfderiv, mfderiv_eq_fderiv_comp_extChartAt_symm]

private lemma mvfderiv_ne_zero_iff_mfderiv {f : M → F} {a : M} :
    mvfderiv (𝓘(ℝ, E)) f a ≠ 0 ↔ mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a ≠ 0 :=
  ⟨fun hne h0 ↦ hne (by simp [mvfderiv, h0]), fun hne h0 ↦ hne <| by
    ext v
    have hv := DFunLike.congr_fun h0 v
    simp only [mvfderiv, ContinuousLinearMap.comp_apply, zero_apply] at hv
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a)).injective (by simpa using hv)⟩

private lemma mvfderiv_surjective_iff_mfderiv {f : M → F} {a : M} :
    Function.Surjective (mvfderiv (𝓘(ℝ, E)) f a) ↔
      Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a) :=
  ⟨fun hs w ↦ let ⟨v, hv⟩ := hs (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a) w)
    ⟨v, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a)).injective hv⟩,
   fun hs w ↦ let ⟨v, hv⟩ := hs ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a)).symm w)
    ⟨v, by simp [mvfderiv, hv]⟩⟩

private lemma chart_symm_deriv_equiv [IsManifold (𝓘(ℝ, E)) 1 M]
    (x : M) {y : E} (hy : y ∈ (extChartAt (𝓘(ℝ, E)) x).target) :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) x).symm y ∧
      ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) x).symm y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap).comp
        (mvfderiv (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) x) ((extChartAt (𝓘(ℝ, E)) x).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ, E)) ((extChartAt (𝓘(ℝ, E)) x).symm y)) := by
  have hmd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x) hy
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hmd
  have h2 := mfderivWithin_extend_symm_comp_mfderiv_extend
    (I := 𝓘(ℝ, E)) (IsManifold.chart_mem_maximalAtlas x) hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h2
  exact ⟨hmd, by ext v; exact DFunLike.congr_fun h2 v⟩

private lemma fderiv_comp_extChartAt_symm_eq [IsManifold (𝓘(ℝ, E)) 1 M]
    (x : M) {y : E} (hy : y ∈ (extChartAt (𝓘(ℝ, E)) x).target)
    {f : M → F} (hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) f ((extChartAt (𝓘(ℝ, E)) x).symm y)) :
    fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) y =
      (mvfderiv (𝓘(ℝ, E)) f ((extChartAt (𝓘(ℝ, E)) x).symm y)).comp
        ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) x).symm y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap) := by
  have hcomp := mvfderiv_comp y hf (chart_symm_deriv_equiv (E := E) x hy).1
  have hfd : mvfderiv (𝓘(ℝ, E)) (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) y =
      (fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap := mvfderiv_eq_fderiv
  ext v
  have hv := DFunLike.congr_fun (hfd.symm.trans hcomp)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv ⊢
  exact hv

private lemma mvfderiv_eq_fderiv_comp_chart_inv [IsManifold (𝓘(ℝ, E)) 1 M]
    (x : M) {y : E} (hy : y ∈ (extChartAt (𝓘(ℝ, E)) x).target)
    {f : M → F} (hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) f ((extChartAt (𝓘(ℝ, E)) x).symm y)) :
    mvfderiv (𝓘(ℝ, E)) f ((extChartAt (𝓘(ℝ, E)) x).symm y) =
      (fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) y).comp
        (mvfderiv (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) x) ((extChartAt (𝓘(ℝ, E)) x).symm y)) := by
  rw [fderiv_comp_extChartAt_symm_eq (E := E) x hy hf, ContinuousLinearMap.comp_assoc,
    (chart_symm_deriv_equiv (E := E) x hy).2, ContinuousLinearMap.comp_id]

private lemma contDiffOn_comp_extChartAt_symm {n : ℕ∞ω} [IsManifold (𝓘(ℝ, E)) n M]
    {f : M → F} (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) n f) (x : M) :
    ContDiffOn ℝ n (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) (extChartAt (𝓘(ℝ, E)) x).target :=
  contMDiffOn_iff_contDiffOn.mp
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x))

private lemma hasRealSimpleZeros_comp_extChartAt_symm [IsManifold (𝓘(ℝ, E)) 1 M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) 1 f)
    (hfs : HasRealSimpleZerosM (E := E) f) (x : M) :
    HasRealSimpleZeros (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) (extChartAt (𝓘(ℝ, E)) x).target :=
  hasRealSimpleZeros_iff.mpr fun y hy hfy h0 ↦ by
    have hmv := mvfderiv_eq_fderiv_comp_chart_inv (E := E) x hy (hf.mdifferentiable one_ne_zero _)
    rw [h0, ContinuousLinearMap.zero_comp] at hmv
    exact (mvfderiv_ne_zero_iff_mfderiv.mpr (hfs _ hfy)) hmv

private lemma hasComplexSimpleZeros_comp_extChartAt_symm [IsManifold (𝓘(ℝ, E)) 1 M]
    {f : M → ℂ} (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f)
    (hfs : HasComplexSimpleZerosM (E := E) f) (x : M) :
    HasComplexSimpleZeros (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) (extChartAt (𝓘(ℝ, E)) x).target :=
  hasComplexSimpleZeros_iff.mpr fun y hy hfy ↦ by
    rw [fderiv_comp_extChartAt_symm_eq (E := E) x hy (hf.mdifferentiable one_ne_zero _)]
    exact (mvfderiv_surjective_iff_mfderiv.mpr (hfs _ hfy)).comp fun v ↦
      ⟨mvfderiv (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) x) ((extChartAt (𝓘(ℝ, E)) x).symm y) v,
        DFunLike.congr_fun (chart_symm_deriv_equiv (E := E) x hy).2 v⟩

private lemma deriv_comp_eq_mvfderiv_apply {g : M → ℂ} {γ : ℝ → M} {t : ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) g (γ t))
    (hγ : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t) :
    deriv (g ∘ γ) t =
      mvfderiv (𝓘(ℝ, E)) g (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) := by
  have hcomp := mvfderiv_comp t hg hγ
  have hfd : mvfderiv (𝓘(ℝ, ℝ)) (g ∘ γ) t =
      (fderiv ℝ (g ∘ γ) t).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).toContinuousLinearMap :=
    mvfderiv_eq_fderiv
  simpa [fderiv_apply_one_eq_deriv] using
    DFunLike.congr_fun (hfd.symm.trans hcomp) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)

private lemma deriv_chart_curve_eq [IsManifold (𝓘(ℝ, E)) 1 M]
    {g : M → ℂ} (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    {γ : ℝ → M} (hγ : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0) :
    fderiv ℝ (g ∘ (extChartAt (𝓘(ℝ, E)) (γ 0)).symm) ((extChartAt (𝓘(ℝ, E)) (γ 0)) (γ 0))
        (deriv (extChartAt (𝓘(ℝ, E)) (γ 0) ∘ γ) 0) =
      mvfderiv (𝓘(ℝ, E)) g (γ 0)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) := by
  have he_src := mem_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0)
  have hge_diff := ((contDiffOn_comp_extChartAt_symm hg (γ 0)).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (γ 0)).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℝ, E)) (γ 0)))).differentiableAt one_ne_zero
  have he_md : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) (γ 0)) (γ 0) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by rwa [← extChartAt_source (𝓘(ℝ, E))])
  have hγe_diff := mdifferentiableAt_iff_differentiableAt.mp (he_md.comp 0 hγ)
  have hchain := (hge_diff.hasFDerivAt.comp_hasDerivAt 0 hγe_diff.hasDerivAt).deriv
  have hev : (g ∘ (extChartAt (𝓘(ℝ, E)) (γ 0)).symm) ∘ (extChartAt (𝓘(ℝ, E)) (γ 0) ∘ γ) =ᶠ[𝓝 0]
      g ∘ γ := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0)).mem_nhds he_src)] with t ht
    simp only [Function.comp_apply, (extChartAt (𝓘(ℝ, E)) (γ 0)).left_inv ht]
  rw [← hchain, hev.deriv_eq,
    deriv_comp_eq_mvfderiv_apply (hg.mdifferentiable one_ne_zero (γ 0)) hγ]

/-- Uniqueness characterization of `derivRatioM`. -/
theorem derivRatioM_eq_of_comp {f g : M → ℂ} {a : M}
    (hsurj : Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) g a))
    {A : ℂ →L[ℝ] ℂ} (hA : mvfderiv (𝓘(ℝ, E)) f a = A.comp (mvfderiv (𝓘(ℝ, E)) g a)) :
    derivRatioM (E := E) f g a = A := by
  classical
  have hex : ∃ B : ℂ →L[ℝ] ℂ, mvfderiv (𝓘(ℝ, E)) f a = B.comp (mvfderiv (𝓘(ℝ, E)) g a) := ⟨A, hA⟩
  have hspec := hex.choose_spec
  change (if h : ∃ B : ℂ →L[ℝ] ℂ,
      mvfderiv (𝓘(ℝ, E)) f a = B.comp (mvfderiv (𝓘(ℝ, E)) g a) then h.choose else 0) = A
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  ext z
  obtain ⟨v, rfl⟩ := mvfderiv_surjective_iff_mfderiv.mpr hsurj z
  exact (DFunLike.congr_fun hspec v).symm.trans (DFunLike.congr_fun hA v)

end DefsAndBridges

section CompleteManifold

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Chart-transfer lemma for `derivRatioM` at any point `y` in the target of an extended chart. -/
theorem derivRatioM_eq_derivRatio_chart_at [IsManifold (𝓘(ℝ, E)) 1 M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0)
    (x : M) {y : E} (hy : y ∈ (extChartAt (𝓘(ℝ, E)) x).target)
    (hfy : f ((extChartAt (𝓘(ℝ, E)) x).symm y) = 0) :
    derivRatioM (E := E) f g ((extChartAt (𝓘(ℝ, E)) x).symm y) =
      derivRatio (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) (g ∘ (extChartAt (𝓘(ℝ, E)) x).symm) y := by
  have hcomp_chart := fderiv_eq_derivRatio_comp (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
    (contDiffOn_comp_extChartAt_symm hf x) (contDiffOn_comp_extChartAt_symm hg x)
    (hasComplexSimpleZeros_comp_extChartAt_symm hf hfs x)
    (hasComplexSimpleZeros_comp_extChartAt_symm hg hgs x)
    (zeroSet_eq_iff.mpr fun z _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) x).symm z)) hy hfy
  refine derivRatioM_eq_of_comp (hgs _ ((hzero _).mp hfy)) ?_
  rw [mvfderiv_eq_fderiv_comp_chart_inv (E := E) x hy (hf.mdifferentiable one_ne_zero _),
    mvfderiv_eq_fderiv_comp_chart_inv (E := E) x hy (hg.mdifferentiable one_ne_zero _),
    hcomp_chart, ContinuousLinearMap.comp_assoc]

/-- Chart identification for `derivRatioM` at a common simple zero `a : M`. -/
theorem derivRatioM_eq_derivRatio_chart [IsManifold (𝓘(ℝ, E)) 1 M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0) {a : M} (hfa : f a = 0) :
    derivRatioM (E := E) f g a =
      derivRatio (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm)
        (g ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a) := by
  have hinv := (extChartAt (𝓘(ℝ, E)) a).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)
  have h := derivRatioM_eq_derivRatio_chart_at hf hg hfs hgs hzero a
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) a) (by rwa [hinv])
  rwa [hinv] at h

/-- Chart identification for `derivRatioMatrixM` at a common simple zero `a : M`. -/
theorem derivRatioMatrixM_eq_derivRatioMatrix_chart [IsManifold (𝓘(ℝ, E)) 1 M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0) {a : M} (hfa : f a = 0) :
    derivRatioMatrixM (E := E) f g a =
      derivRatioMatrix (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm)
        (g ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (extChartAt (𝓘(ℝ, E)) a a) := by
  rw [derivRatioMatrixM_def, derivRatioMatrix_def,
    derivRatioM_eq_derivRatio_chart hf hg hfs hgs hzero hfa]

/-- Defining factorization `mvfderiv (𝓘(ℝ, E)) f a = (derivRatioM f g a) ∘L mvfderiv g a` at a
common simple zero `a : M`. -/
theorem mvfderiv_eq_derivRatioM_comp [IsManifold (𝓘(ℝ, E)) 1 M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0) {a : M} (hfa : f a = 0) :
    mvfderiv (𝓘(ℝ, E)) f a = (derivRatioM (E := E) f g a).comp (mvfderiv (𝓘(ℝ, E)) g a) := by
  have hinv := (extChartAt (𝓘(ℝ, E)) a).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)
  have hcomp := fderiv_eq_derivRatio_comp (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a)
    (contDiffOn_comp_extChartAt_symm hf a) (contDiffOn_comp_extChartAt_symm hg a)
    (hasComplexSimpleZeros_comp_extChartAt_symm hf hfs a)
    (hasComplexSimpleZeros_comp_extChartAt_symm hg hgs a)
    (zeroSet_eq_iff.mpr fun z _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) a).symm z))
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) a) (by change f _ = 0; rwa [hinv])
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm, mvfderiv_eq_fderiv_comp_extChartAt_symm,
    derivRatioM_eq_derivRatio_chart hf hg hfs hgs hzero hfa, ← ContinuousLinearMap.comp_assoc,
    ← hcomp]

/-! ### Smooth quotient of real-valued functions on manifolds -/

private lemma real_smul_eq_of_clm_ne_zero {V : Type*}
    [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    {L : V →L[ℝ] ℝ} (hL : L ≠ 0) {c₁ c₂ : ℝ} (h : c₁ • L = c₂ • L) : c₁ = c₂ := by
  obtain ⟨v, hv⟩ : ∃ v : V, L v ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (ContinuousLinearMap.ext hall)
  have hval := DFunLike.congr_fun h v
  simp only [smul_apply, smul_eq_mul] at hval
  exact mul_right_cancel₀ hv hval

/-- Real quotient regularity on `C^k` manifolds: for `C^k` (`1 ≤ k`) real-valued functions
`f, g : M → ℝ` on a boundaryless `C^k` manifold with simple zeros and identical zero sets, there
exists a nowhere-vanishing `φ ∈ C^{k - 1}(M; ℝ)` with `f = g * φ` on `M` and
`mfderiv f a = φ a • mfderiv g a` at every common zero `a : M`. -/
theorem real_quotient_manifold_contDiff {k : ℕ∞} (hk : 1 ≤ k) [IsManifold (𝓘(ℝ, E)) k M]
    {f g : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) k f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) k g)
    (hfs : HasRealSimpleZerosM (E := E) f) (hgs : HasRealSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0) :
    ∃ φ : M → ℝ,
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ((k - 1 : ℕ∞) : ℕ∞ω) φ ∧
        (∀ a : M, φ a ≠ 0) ∧
        (∀ a : M, f a = g a * φ a) ∧
        (∀ a : M, f a = 0 →
          mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f a = φ a • mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) g a) := by
  classical
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have : IsManifold (𝓘(ℝ, E)) 1 M := IsManifold.of_le hk1
  have hf1 := hf.of_le hk1
  have hg1 := hg.of_le hk1
  let lam : M → ℝ := fun a ↦
    if h : ∃ c : ℝ, mvfderiv (𝓘(ℝ, E)) f a = c • mvfderiv (𝓘(ℝ, E)) g a then h.choose else 0
  let φ : M → ℝ := fun a ↦ if g a = 0 then lam a else f a / g a
  have hchart : ∀ a : M, ∃ φe : E → ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φe (extChartAt (𝓘(ℝ, E)) a).target ∧
      (∀ y ∈ (extChartAt (𝓘(ℝ, E)) a).target, φe y ≠ 0) ∧
      (∀ y ∈ (extChartAt (𝓘(ℝ, E)) a).target, φ ((extChartAt (𝓘(ℝ, E)) a).symm y) = φe y) ∧
      (∀ y ∈ (extChartAt (𝓘(ℝ, E)) a).target, f ((extChartAt (𝓘(ℝ, E)) a).symm y) = 0 →
        mvfderiv (𝓘(ℝ, E)) f ((extChartAt (𝓘(ℝ, E)) a).symm y) =
          φe y • mvfderiv (𝓘(ℝ, E)) g ((extChartAt (𝓘(ℝ, E)) a).symm y)) := fun a ↦ by
    obtain ⟨φe, hφe_cd, hφe_ne, hφe_fac, hφe_der⟩ := real_quotient_nD_contDiff
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a) hk
      (contDiffOn_comp_extChartAt_symm hf a) (contDiffOn_comp_extChartAt_symm hg a)
      (hasRealSimpleZeros_comp_extChartAt_symm hf1 hfs a)
      (hasRealSimpleZeros_comp_extChartAt_symm hg1 hgs a)
      (zeroSet_eq_iff.mpr fun y _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) a).symm y))
    have hmv_der : ∀ y ∈ (extChartAt (𝓘(ℝ, E)) a).target,
        f ((extChartAt (𝓘(ℝ, E)) a).symm y) = 0 →
        mvfderiv (𝓘(ℝ, E)) f ((extChartAt (𝓘(ℝ, E)) a).symm y) =
          φe y • mvfderiv (𝓘(ℝ, E)) g ((extChartAt (𝓘(ℝ, E)) a).symm y) := fun y hy hfy ↦ by
      rw [mvfderiv_eq_fderiv_comp_chart_inv (E := E) a hy (hf1.mdifferentiable one_ne_zero _),
        mvfderiv_eq_fderiv_comp_chart_inv (E := E) a hy (hg1.mdifferentiable one_ne_zero _),
        hφe_der y hy hfy, ContinuousLinearMap.smul_comp]
    refine ⟨φe, hφe_cd, hφe_ne, fun y hy ↦ ?_, hmv_der⟩
    by_cases hgy : g ((extChartAt (𝓘(ℝ, E)) a).symm y) = 0
    · have hmv := hmv_der y hy ((hzero _).mpr hgy)
      have hex : ∃ c : ℝ, mvfderiv (𝓘(ℝ, E)) f ((extChartAt (𝓘(ℝ, E)) a).symm y) =
          c • mvfderiv (𝓘(ℝ, E)) g ((extChartAt (𝓘(ℝ, E)) a).symm y) := ⟨φe y, hmv⟩
      have hspec : mvfderiv (𝓘(ℝ, E)) f ((extChartAt (𝓘(ℝ, E)) a).symm y) =
          lam ((extChartAt (𝓘(ℝ, E)) a).symm y) •
            mvfderiv (𝓘(ℝ, E)) g ((extChartAt (𝓘(ℝ, E)) a).symm y) := by
        dsimp only [lam]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
      have hlam_eq := real_smul_eq_of_clm_ne_zero
        (mvfderiv_ne_zero_iff_mfderiv.mpr (hgs _ hgy)) (hspec.symm.trans hmv)
      dsimp only [φ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgy h), hlam_eq]
    · dsimp only [φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgy)]
      exact ((eq_div_iff hgy).mpr ((mul_comm _ _).trans (hφe_fac y hy).symm)).symm
  refine ⟨φ, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a hfa ↦ ?_⟩
  · obtain ⟨φe, hφe_cd, _, hφe_eq, _⟩ := hchart a
    have hφe_at : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ((k - 1 : ℕ∞) : ℕ∞ω) φe
        ((extChartAt (𝓘(ℝ, E)) a) a) :=
      (hφe_cd.contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a).mem_nhds
        (mem_extChartAt_target (I := 𝓘(ℝ, E)) a))).contMDiffAt
    refine (hφe_at.comp a (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)] with x hx
    have h := hφe_eq _ ((extChartAt (𝓘(ℝ, E)) a).map_source hx)
    rwa [(extChartAt (𝓘(ℝ, E)) a).left_inv hx] at h
  · obtain ⟨φe, _, hφe_ne, hφe_eq, _⟩ := hchart a
    have h := hφe_eq _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a)
    rw [(extChartAt (𝓘(ℝ, E)) a).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)] at h
    exact h.symm ▸ hφe_ne _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a)
  · by_cases hga : g a = 0
    · rw [(hzero a).mpr hga, hga, zero_mul]
    · dsimp only [φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hga), mul_div_cancel₀ _ hga]
  · obtain ⟨φe, _, _, hφe_eq, hmv_der⟩ := hchart a
    have hinv := (extChartAt (𝓘(ℝ, E)) a).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)
    have hφa : φ a = φe ((extChartAt (𝓘(ℝ, E)) a) a) := by
      have h := hφe_eq _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a); rwa [hinv] at h
    have hmv : mvfderiv (𝓘(ℝ, E)) f a = φ a • mvfderiv (𝓘(ℝ, E)) g a := by
      have h := hmv_der _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a) (by rwa [hinv])
      rwa [hinv, ← hφa] at h
    ext v; exact DFunLike.congr_fun hmv v

/-- Smooth (`C^∞`) specialization of `real_quotient_manifold_contDiff`. -/
theorem real_quotient_manifold_smooth [IsManifold (𝓘(ℝ, E)) ∞ M]
    {f g : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ g)
    (hfs : HasRealSimpleZerosM (E := E) f) (hgs : HasRealSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0) :
    ∃ φ : M → ℝ,
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ φ ∧
        (∀ a : M, φ a ≠ 0) ∧
        (∀ a : M, f a = g a * φ a) ∧
        (∀ a : M, f a = 0 →
          mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f a = φ a • mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) g a) := by
  simpa using real_quotient_manifold_contDiff (k := (⊤ : ℕ∞)) le_top hf hg hfs hgs hzero

/-! ### Path-dependent complex l'Hôpital rule on manifolds -/

/-- Path-dependent complex l'Hôpital directional limit on a boundaryless `C¹` manifold: along any
path `γ : ℝ → M` differentiable at `0` with `f (γ 0) = 0` and transversal velocity
`g'γ := mvfderiv g (γ 0) (γ'(0)) ≠ 0`, `f (γ t) / g (γ t)` converges as `t → 0` to
`g'γ⁻¹ * ofComplexMatrix (derivRatioMatrixM f g (γ 0)) g'γ`. -/
theorem path_dependent_lhopital_manifold_limit [IsManifold (𝓘(ℝ, E)) 1 M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0)
    {γ : ℝ → M} (hγ : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0) (hγ0 : f (γ 0) = 0)
    (htrans : mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) ≠ 0) :
    let g'γ : ℂ := mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))
    Tendsto (fun t ↦ f (γ t) / g (γ t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (g'γ⁻¹ * ofComplexMatrix (derivRatioMatrixM (E := E) f g (γ 0)) g'γ)) := by
  intro g'γ
  have he_src := mem_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hγ.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0)).mem_nhds he_src))
  have hmaps_src : Set.MapsTo γ (Set.Ioo (-r) r) (extChartAt (𝓘(ℝ, E)) (γ 0)).source := fun t ht ↦
    hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  have he_md : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (extChartAt (𝓘(ℝ, E)) (γ 0)) (γ 0) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by rwa [← extChartAt_source (𝓘(ℝ, E))])
  have hvel := deriv_chart_curve_eq hg hγ
  have hlim := path_dependent_lhopital_limit_matrix (γ := extChartAt (𝓘(ℝ, E)) (γ 0) ∘ γ)
    (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (γ 0))
    (contDiffOn_comp_extChartAt_symm hf (γ 0)) (contDiffOn_comp_extChartAt_symm hg (γ 0))
    (hasComplexSimpleZeros_comp_extChartAt_symm hf hfs (γ 0))
    (hasComplexSimpleZeros_comp_extChartAt_symm hg hgs (γ 0))
    (zeroSet_eq_iff.mpr fun y _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) (γ 0)).symm y)) hr
    (fun t ht ↦ (extChartAt (𝓘(ℝ, E)) (γ 0)).map_source (hmaps_src ht))
    (mdifferentiableAt_iff_differentiableAt.mp (he_md.comp 0 hγ))
    (by simp only [Function.comp_apply]; rwa [(extChartAt (𝓘(ℝ, E)) (γ 0)).left_inv he_src])
    (by change fderiv ℝ _ ((extChartAt (𝓘(ℝ, E)) (γ 0)) (γ 0)) _ ≠ 0; rwa [hvel])
  simp only [Function.comp_apply] at hlim
  rw [hvel, ← derivRatioMatrixM_eq_derivRatioMatrix_chart hf hg hfs hgs hzero hγ0] at hlim
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩)] with t ht
  rw [(extChartAt (𝓘(ℝ, E)) (γ 0)).left_inv (hmaps_src ht)]

/-- Sharp local regularity of the quotient along a transversal `C^k` (`1 ≤ k`) path on a `C^k`
manifold: there exist `0 < δ ≤ ε` and a nowhere-vanishing `φ ∈ C^{k - 1}((-δ, δ); ℂ)` such that
`f (γ t) = g (γ t) * φ t` on `(-δ, δ)` and `φ 0` equals the path-dependent l'Hôpital limit. -/
theorem path_dependent_lhopital_manifold_local_contDiff
    {k : ℕ∞} (hk : 1 ≤ k) [IsManifold (𝓘(ℝ, E)) k M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) k f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) k g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M}
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) k γ (Set.Ioo (-ε) ε)) (hγ0 : f (γ 0) = 0)
    (htrans : mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) ≠ 0) :
    let g'γ : ℂ := mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∃ φ : ℝ → ℂ,
        ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ (Set.Ioo (-δ) δ) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, φ t ≠ 0) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, f (γ t) = g (γ t) * φ t) ∧
          φ 0 = g'γ⁻¹ * ofComplexMatrix (derivRatioMatrixM (E := E) f g (γ 0)) g'γ := by
  intro g'γ
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have : IsManifold (𝓘(ℝ, E)) 1 M := IsManifold.of_le hk1
  have hf1 := hf.of_le hk1
  have hg1 := hg.of_le hk1
  have hγ_md := (hγ.contMDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)).mdifferentiableAt
    (enat_coe_ne_zero hk)
  have he_src := mem_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hγ_md.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0)).mem_nhds he_src))
  let ε₁ : ℝ := min ε r
  have hε₁_le : ε₁ ≤ ε := min_le_left ε r
  have hmaps_src : Set.MapsTo γ (Set.Ioo (-ε₁) ε₁) (extChartAt (𝓘(ℝ, E)) (γ 0)).source :=
    fun t ht ↦ hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hε₁r : ε₁ ≤ r := min_le_right ε r
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hγe_cd : ContDiffOn ℝ k (extChartAt (𝓘(ℝ, E)) (γ 0) ∘ γ) (Set.Ioo (-ε₁) ε₁) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := γ 0)).comp
      (hγ.mono (Set.Ioo_subset_Ioo (neg_le_neg hε₁_le) hε₁_le)) fun t ht ↦ by
        rw [← extChartAt_source (𝓘(ℝ, E))]; exact hmaps_src ht)
  have hvel := deriv_chart_curve_eq hg1 hγ_md
  obtain ⟨δ, hδ_pos, hδ_le₁, φ, hφ_cd, hφ_ne, hφ_eq, hφ0⟩ :=
    path_dependent_lhopital_local_contDiff (γ := extChartAt (𝓘(ℝ, E)) (γ 0) ∘ γ)
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (γ 0)) hk
      (contDiffOn_comp_extChartAt_symm hf (γ 0)) (contDiffOn_comp_extChartAt_symm hg (γ 0))
      (hasComplexSimpleZeros_comp_extChartAt_symm hf1 hfs (γ 0))
      (hasComplexSimpleZeros_comp_extChartAt_symm hg1 hgs (γ 0))
      (zeroSet_eq_iff.mpr fun y _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) (γ 0)).symm y)) (lt_min hε hr)
      (fun t ht ↦ (extChartAt (𝓘(ℝ, E)) (γ 0)).map_source (hmaps_src ht)) hγe_cd
      (by simp only [Function.comp_apply]; rwa [(extChartAt (𝓘(ℝ, E)) (γ 0)).left_inv he_src])
      (by change fderiv ℝ _ ((extChartAt (𝓘(ℝ, E)) (γ 0)) (γ 0)) _ ≠ 0; rwa [hvel])
  refine ⟨δ, hδ_pos, hδ_le₁.trans hε₁_le, φ, hφ_cd, hφ_ne, fun t ht ↦ ?_, ?_⟩
  · have h := hφ_eq t ht
    simp only [Function.comp_apply] at h
    rwa [(extChartAt (𝓘(ℝ, E)) (γ 0)).left_inv
      (hmaps_src (Set.Ioo_subset_Ioo (neg_le_neg hδ_le₁) hδ_le₁ ht))] at h
  · simp only [Function.comp_apply] at hφ0
    rw [hφ0, hvel, ← derivRatioMatrixM_eq_derivRatioMatrix_chart hf1 hg1 hfs hgs hzero hγ0]

/-- Smooth (`k = ∞`) specialization of `path_dependent_lhopital_manifold_local_contDiff`. -/
theorem path_dependent_lhopital_manifold_local_smooth [IsManifold (𝓘(ℝ, E)) ∞ M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) ∞ f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) ∞ g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M}
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ γ (Set.Ioo (-ε) ε)) (hγ0 : f (γ 0) = 0)
    (htrans : mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) ≠ 0) :
    let g'γ : ℂ := mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∃ φ : ℝ → ℂ,
        ContDiffOn ℝ ∞ φ (Set.Ioo (-δ) δ) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, φ t ≠ 0) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, f (γ t) = g (γ t) * φ t) ∧
          φ 0 = g'γ⁻¹ * ofComplexMatrix (derivRatioMatrixM (E := E) f g (γ 0)) g'γ := by
  simpa using path_dependent_lhopital_manifold_local_contDiff (k := (⊤ : ℕ∞)) le_top
    hf hg hfs hgs hzero hε hγ hγ0 htrans

/-- Sharp global regularity along a `C^k` (`1 ≤ k`) path on a `C^k` manifold: if `γ` is
transversal to the common zero set at every zero in `(-ε, ε)`, there exists a nowhere-vanishing
`φ ∈ C^{k - 1}((-ε, ε); ℂ)` on the entire interval with `f (γ t) = g (γ t) * φ t` and `φ 0`
equal to the path-dependent l'Hôpital limit. -/
theorem path_dependent_lhopital_manifold_global_contDiff
    {k : ℕ∞} (hk : 1 ≤ k) [IsManifold (𝓘(ℝ, E)) k M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) k f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) k g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M}
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) k γ (Set.Ioo (-ε) ε)) (hγ0 : f (γ 0) = 0)
    (htrans_all : ∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = 0 →
      mvfderiv (𝓘(ℝ, E)) g (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) ≠ 0) :
    let g'γ : ℂ := mvfderiv (𝓘(ℝ, E)) g (γ 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))
    ∃ φ : ℝ → ℂ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, φ t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = g (γ t) * φ t) ∧
        φ 0 = g'γ⁻¹ * ofComplexMatrix (derivRatioMatrixM (E := E) f g (γ 0)) g'γ := by
  intro g'γ
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have : IsManifold (𝓘(ℝ, E)) 1 M := IsManifold.of_le hk1
  have hf1 := hf.of_le hk1
  have hg1 := hg.of_le hk1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hder_eq : ∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = 0 →
      deriv (f ∘ γ) t = derivRatioM (E := E) f g (γ t) (deriv (g ∘ γ) t) := fun t ht hft ↦ by
    have hγt := (hγ.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (enat_coe_ne_zero hk)
    rw [deriv_comp_eq_mvfderiv_apply (hf1.mdifferentiable one_ne_zero (γ t)) hγt,
      deriv_comp_eq_mvfderiv_apply (hg1.mdifferentiable one_ne_zero (γ t)) hγt]
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
      (mvfderiv_eq_derivRatioM_comp hf1 hg1 hfs hgs hzero hft)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
  have hgγ_simple : HasComplexSimpleZeros1D (g ∘ γ) (Set.Ioo (-ε) ε) :=
    hasComplexSimpleZeros1D_iff.mpr fun t ht hgt ↦ by
      have hγt := (hγ.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (enat_coe_ne_zero hk)
      rw [deriv_comp_eq_mvfderiv_apply (hg1.mdifferentiable one_ne_zero (γ t)) hγt]
      exact htrans_all t ht ((hzero (γ t)).mpr hgt)
  have hfγ_simple : HasComplexSimpleZeros1D (f ∘ γ) (Set.Ioo (-ε) ε) :=
    hasComplexSimpleZeros1D_iff.mpr fun t ht hft ↦ by
      have hdg := hasComplexSimpleZeros1D_iff.mp hgγ_simple t ht ((hzero (γ t)).mp hft)
      have hinv := (extChartAt (𝓘(ℝ, E)) (γ t)).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) _)
      have hbij : Function.Bijective (derivRatioM (E := E) f g (γ t)) := by
        rw [derivRatioM_eq_derivRatio_chart hf1 hg1 hfs hgs hzero hft]
        exact derivRatio_bijective (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (γ t))
          (contDiffOn_comp_extChartAt_symm hf1 (γ t)) (contDiffOn_comp_extChartAt_symm hg1 (γ t))
          (hasComplexSimpleZeros_comp_extChartAt_symm hf1 hfs (γ t))
          (hasComplexSimpleZeros_comp_extChartAt_symm hg1 hgs (γ t))
          (zeroSet_eq_iff.mpr fun y _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) (γ t)).symm y))
          (mem_extChartAt_target (I := 𝓘(ℝ, E)) (γ t)) (by change f _ = 0; rwa [hinv])
      rw [hder_eq t ht hft]
      exact fun h0 ↦ hdg (hbij.1 (h0.trans (map_zero _).symm))
  obtain ⟨φ, hφ_cd, hφ_ne, hφ_eq, hφ_zero⟩ := complex_quotient_oneD_contDiff isOpen_Ioo hk
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hγ))
    (contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn hγ))
    hfγ_simple hgγ_simple (zeroSet_eq_iff.mpr fun t _ ↦ hzero (γ t))
  refine ⟨φ, hφ_cd, hφ_ne, hφ_eq, ?_⟩
  have hγ_md := (hγ.contMDiffAt (isOpen_Ioo.mem_nhds h0_mem)).mdifferentiableAt
    (enat_coe_ne_zero hk)
  rw [hφ_zero 0 h0_mem hγ0, hder_eq 0 h0_mem hγ0,
    deriv_comp_eq_mvfderiv_apply (hg1.mdifferentiable one_ne_zero (γ 0)) hγ_md,
    div_eq_inv_mul, derivRatioMatrixM_def, ofComplexMatrix_toComplexMatrix]

/-! ### Continuous quotient of complex-valued functions on manifolds -/

/-- Continuous quotient characterization on `C¹` manifolds: for `C¹` complex-valued functions
`f, g : M → ℂ` with simple zeros and a common zero set on a boundaryless `C¹` manifold `M`, there
exists a continuous nowhere-vanishing quotient `φ : M → ℂ` with `f = g * φ` iff `f` and `g` are
complex linearly related on `M`. -/
theorem complex_quotient_manifold_iff [IsManifold (𝓘(ℝ, E)) 1 M]
    {f g : M → ℂ}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 g)
    (hfs : HasComplexSimpleZerosM (E := E) f) (hgs : HasComplexSimpleZerosM (E := E) g)
    (hzero : ∀ a : M, f a = 0 ↔ g a = 0) :
    (∃ φ : M → ℂ, Continuous φ ∧ (∀ a : M, φ a ≠ 0) ∧ ∀ a : M, f a = g a * φ a) ↔
      ComplexLinearlyRelatedM (E := E) f g := by
  constructor
  · rintro ⟨φ, hφ_cont, hφ_ne, hφ_fac⟩
    refine complexLinearlyRelatedM_iff.mpr fun a hfa ↦ ?_
    have hclr_e := (complex_quotient_nD_iff (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a)
      (contDiffOn_comp_extChartAt_symm hf a) (contDiffOn_comp_extChartAt_symm hg a)
      (hasComplexSimpleZeros_comp_extChartAt_symm hf hfs a)
      (hasComplexSimpleZeros_comp_extChartAt_symm hg hgs a)
      (zeroSet_eq_iff.mpr fun y _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) a).symm y))).mp
      ⟨φ ∘ (extChartAt (𝓘(ℝ, E)) a).symm,
        hφ_cont.comp_continuousOn (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) a),
        fun y _ ↦ hφ_ne _, fun y _ ↦ hφ_fac _⟩
    have hinv := (extChartAt (𝓘(ℝ, E)) a).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)
    rw [derivRatioMatrixM_eq_derivRatioMatrix_chart hf hg hfs hgs hzero hfa]
    exact complexLinearlyRelated_iff.mp hclr_e _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a)
      (by change f _ = 0; rwa [hinv])
  · intro hclr
    classical
    let φ : M → ℂ := fun a ↦ if g a = 0 then derivRatioM (E := E) f g a 1 else f a / g a
    have hchart : ∀ a : M, ∃ φe : E → ℂ,
        ContinuousOn φe (extChartAt (𝓘(ℝ, E)) a).target ∧
        (∀ y ∈ (extChartAt (𝓘(ℝ, E)) a).target, φe y ≠ 0) ∧
        (∀ y ∈ (extChartAt (𝓘(ℝ, E)) a).target, φ ((extChartAt (𝓘(ℝ, E)) a).symm y) = φe y) := by
      intro a
      have hclr_e : ComplexLinearlyRelated (extChartAt (𝓘(ℝ, E)) a).target
          (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) (g ∘ (extChartAt (𝓘(ℝ, E)) a).symm) :=
        complexLinearlyRelated_iff.mpr fun y hy hfy ↦ by
          rw [derivRatioMatrix_def,
            ← derivRatioM_eq_derivRatio_chart_at hf hg hfs hgs hzero a hy hfy,
            ← derivRatioMatrixM_def]
          exact hclr _ hfy
      obtain ⟨φe, hφe_cont, hφe_ne, hφe_fac⟩ :=
        (complex_quotient_nD_iff (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a)
          (contDiffOn_comp_extChartAt_symm hf a) (contDiffOn_comp_extChartAt_symm hg a)
          (hasComplexSimpleZeros_comp_extChartAt_symm hf hfs a)
          (hasComplexSimpleZeros_comp_extChartAt_symm hg hgs a)
          (zeroSet_eq_iff.mpr fun y _ ↦ hzero ((extChartAt (𝓘(ℝ, E)) a).symm y))).mpr hclr_e
      refine ⟨φe, hφe_cont, hφe_ne, fun y hy ↦ ?_⟩
      by_cases hgy : g ((extChartAt (𝓘(ℝ, E)) a).symm y) = 0
      · have hfy : f ((extChartAt (𝓘(ℝ, E)) a).symm y) = 0 := (hzero _).mpr hgy
        have hfd := complex_quotient_nD_fderiv_eq (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a)
          (contDiffOn_comp_extChartAt_symm hg a) hφe_cont hφe_fac hy hgy
        have hcomp : fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) a).symm) y =
            (φe y • ContinuousLinearMap.id ℝ ℂ).comp
              (fderiv ℝ (g ∘ (extChartAt (𝓘(ℝ, E)) a).symm) y) := by
          ext v; simpa using DFunLike.congr_fun hfd v
        have hratio := derivRatio_eq_of_comp (hasComplexSimpleZeros_iff.mp
          (hasComplexSimpleZeros_comp_extChartAt_symm hg hgs a) y hy hgy) hcomp
        dsimp only [φ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgy h),
          derivRatioM_eq_derivRatio_chart_at hf hg hfs hgs hzero a hy hfy, hratio]
        simp
      · dsimp only [φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgy)]
        exact ((eq_div_iff hgy).mpr ((mul_comm _ _).trans (hφe_fac y hy).symm)).symm
    refine ⟨φ, continuous_iff_continuousAt.mpr fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨φe, hφe_cont, _, hφe_eq⟩ := hchart a
      have hcomp : ContinuousAt (φe ∘ extChartAt (𝓘(ℝ, E)) a) a :=
        (hφe_cont.continuousAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a).mem_nhds
          (mem_extChartAt_target (I := 𝓘(ℝ, E)) a))).comp
          (continuousAt_extChartAt (I := 𝓘(ℝ, E)) a)
      refine hcomp.congr ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)] with x hx
      have h := hφe_eq _ ((extChartAt (𝓘(ℝ, E)) a).map_source hx)
      rw [(extChartAt (𝓘(ℝ, E)) a).left_inv hx] at h
      exact h.symm
    · obtain ⟨φe, _, hφe_ne, hφe_eq⟩ := hchart a
      have h := hφe_eq _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a)
      rw [(extChartAt (𝓘(ℝ, E)) a).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)] at h
      exact h.symm ▸ hφe_ne _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) a)
    · by_cases hga : g a = 0
      · rw [(hzero a).mpr hga, hga, zero_mul]
      · dsimp only [φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hga), mul_div_cancel₀ _ hga]

/-- Complex linearity is an equivalence relation on `C¹(M; ℂ)` functions sharing a common simple
zero set `Γ ⊆ M`. -/
theorem complexLinearlyRelatedM_equivalence_c1 [IsManifold (𝓘(ℝ, E)) 1 M] (Γ : Set M) :
    Equivalence (fun f g : {f : M → ℂ //
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) 1 f ∧ HasComplexSimpleZerosM (E := E) f ∧
        {a : M | f a = 0} = Γ} ↦
      ComplexLinearlyRelatedM (E := E) f.1 g.1) := by
  have hzero_of : ∀ {u v : M → ℂ}, {a : M | u a = 0} = Γ → {a : M | v a = 0} = Γ →
      ∀ a : M, u a = 0 ↔ v a = 0 := fun {u v} hu hv a ↦ Set.ext_iff.mp (hu.trans hv.symm) a
  refine ⟨fun f ↦ ?_, fun {f g} hfg ↦ ?_, fun {f g h} hfg hgh ↦ ?_⟩
  · rw [← complex_quotient_manifold_iff f.2.1 f.2.1 f.2.2.1 f.2.2.1 (fun _ ↦ Iff.rfl)]
    exact ⟨fun _ ↦ 1, continuous_const, fun _ ↦ one_ne_zero, fun _ ↦ (mul_one _).symm⟩
  · have hzero := hzero_of f.2.2.2 g.2.2.2
    obtain ⟨φ, hφ_cont, hφ_ne, hfac⟩ :=
      (complex_quotient_manifold_iff f.2.1 g.2.1 f.2.2.1 g.2.2.1 hzero).mpr hfg
    rw [← complex_quotient_manifold_iff g.2.1 f.2.1 g.2.2.1 f.2.2.1 fun a ↦ (hzero a).symm]
    exact ⟨fun a ↦ (φ a)⁻¹, hφ_cont.inv₀ hφ_ne, fun a ↦ inv_ne_zero (hφ_ne a),
      fun a ↦ by rw [hfac a, mul_assoc, mul_inv_cancel₀ (hφ_ne a), mul_one]⟩
  · have hzero_fg := hzero_of f.2.2.2 g.2.2.2
    have hzero_gh := hzero_of g.2.2.2 h.2.2.2
    obtain ⟨φ₁, hφ₁_cont, hφ₁_ne, hfac₁⟩ :=
      (complex_quotient_manifold_iff f.2.1 g.2.1 f.2.2.1 g.2.2.1 hzero_fg).mpr hfg
    obtain ⟨φ₂, hφ₂_cont, hφ₂_ne, hfac₂⟩ :=
      (complex_quotient_manifold_iff g.2.1 h.2.1 g.2.2.1 h.2.2.1 hzero_gh).mpr hgh
    rw [← complex_quotient_manifold_iff f.2.1 h.2.1 f.2.2.1 h.2.2.1
      fun a ↦ (hzero_fg a).trans (hzero_gh a)]
    exact ⟨fun a ↦ φ₂ a * φ₁ a, hφ₂_cont.mul hφ₁_cont,
      fun a ↦ mul_ne_zero (hφ₂_ne a) (hφ₁_ne a),
      fun a ↦ by rw [hfac₁ a, hfac₂ a, mul_assoc]⟩

end CompleteManifold

end Papers.arxiv_2602_09958
