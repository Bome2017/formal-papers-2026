module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.CMCBernstein

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Spacelike CMC Surfaces, `SL(2, ℂ)` Invariance, and Chart-to-Graph Reparametrization

This module provides the conformal reparametrization and ambient-isometry infrastructure needed
for Corollary 1.1 (`\label{Coro:202603071137AM}`) of Akamine–Lee–Yang (`arXiv:2603.17727v1`):

1. **Spacelike CMC surfaces and `SL(2, ℂ)` / conjugation invariance**: `IsSpacelikeCMCSurface`,
   continuity and invariance of the first fundamental form, lightlike Gauss map, mean curvature,
   and Gaussian curvature under `sl2Action A` and domain conjugation `z ↦ star z`.
2. **Holomorphic reparametrization & chart-to-graph bridge**: invariance of `meanCurvature` and
   `gaussianCurvature` under local holomorphic reparametrizations
   (`meanCurvature_and_gaussianCurvature_comp_holo`), local injectivity of conformal immersions
   into `puncturedLightConePos` (`chart_local_injOn_of_punctured`), and local `C³` regularity and
   CMC `H` inheritance for graphs obtained from bijective ideal-boundary projections
   (`chart_to_graph_local_cmc`).

## Main declarations

* `IsSpacelikeCMCSurface`: `C³` spacelike CMC `H` surface (without boundary) in `ℚ³₊`.
* `isSpacelikeCMCSurface_sl2Action`, `gaussianCurvature_sl2Action`, `meanCurvature_sl2Action`:
  invariance under `SL(2, ℂ)` ambient isometries.
* `meanCurvature_and_gaussianCurvature_comp_holo`: invariance of mean and Gaussian curvature under
  local holomorphic changes of conformal coordinate.
* `chart_local_injOn_of_punctured`, `chart_to_graph_local_cmc`: local injectivity and graph
  regularity/mean-curvature transfer from local conformal CMC charts.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 2.4 & Section 4.2 (supporting reparametrization step for Corollary 1.1).

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. Spacelike CMC Surfaces and Ambient Congruence / Conjugation Invariance -/

section SpacelikeSurfaceDefs

/-- A subset `S ⊆ ℚ³₊` is a `C³` spacelike CMC `H` surface (without boundary) if every point
`p ∈ S` has an open ambient neighborhood `V` whose intersection `S ∩ V` is parametrized by a local
`C³` conformal spacelike immersion `X : U → S` (`w₀ ∈ U`, `X w₀ = p`, `S ∩ V ⊆ X '' U`) with
lightlike Gauss map `G`, conformal factor `ω`, and constant mean curvature `H`. -/
@[expose] def IsSpacelikeCMCSurface (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) (H : ℝ) : Prop :=
  S ⊆ lightConePos ∧ ∀ p ∈ S, ∃ (U : Set ℂ) (w₀ : ℂ)
    (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ),
      w₀ ∈ U ∧ X w₀ = p ∧ Set.MapsTo X U S ∧
      (∃ V : Set (Matrix (Fin 2) (Fin 2) ℂ), IsOpen V ∧ p ∈ V ∧ S ∩ V ⊆ X '' U) ∧
      IsConformalLightConeImmersionOn X ω U ∧
      IsLightlikeGaussMapOn X G U ∧
      IsCMCSurfaceOn X G ω H U

lemma isSpacelikeCMCSurface_def (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) (H : ℝ) :
    IsSpacelikeCMCSurface S H ↔
      S ⊆ lightConePos ∧ ∀ p ∈ S, ∃ (U : Set ℂ) (w₀ : ℂ)
        (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ),
          w₀ ∈ U ∧ X w₀ = p ∧ Set.MapsTo X U S ∧
          (∃ V : Set (Matrix (Fin 2) (Fin 2) ℂ), IsOpen V ∧ p ∈ V ∧ S ∩ V ⊆ X '' U) ∧
          IsConformalLightConeImmersionOn X ω U ∧
          IsLightlikeGaussMapOn X G U ∧
          IsCMCSurfaceOn X G ω H U := Iff.rfl

private def sl2ActionCLE (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ≃L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := sl2Action A
      invFun := sl2Action A⁻¹
      left_inv := sl2Action_inv_sl2Action A
      right_inv := sl2Action_sl2Action_inv A
      map_add' := fun M N ↦ by simp [sl2Action_def, mul_add, add_mul]
      map_smul' := fun c M ↦ by
        simp only [sl2Action_def, RingHom.id_apply]
        ext i j; simp [Matrix.mul_apply]; ring }
  e.toContinuousLinearEquiv

private lemma sl2ActionCLE_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : sl2ActionCLE A M = sl2Action A M := rfl

lemma sl2Action_continuous (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Continuous (sl2Action A) := (sl2ActionCLE A).continuous

private lemma clm_comp_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E ≃L[ℂ] E) (X : ℂ → E) (z : ℂ) :
    fderiv ℝ (fun w ↦ T (X w)) z =
      (T.toContinuousLinearMap.restrictScalars ℝ).comp (fderiv ℝ X z) := by
  let TR : E ≃L[ℝ] E := T.restrictScalars ℝ
  have hcomp_eq : (fun w ↦ T (X w)) = ⇑TR.toContinuousLinearMap ∘ X := rfl
  rw [hcomp_eq]
  by_cases hXd : DifferentiableAt ℝ X z
  · exact (TR.toContinuousLinearMap.hasFDerivAt.comp z hXd.hasFDerivAt).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (⇑TR.toContinuousLinearMap ∘ X) z := fun h ↦ hXd (by
      have heq : X = ⇑TR.symm.toContinuousLinearMap ∘ (⇑TR.toContinuousLinearMap ∘ X) :=
        funext fun w ↦ by simp
      rw [heq]; exact TR.symm.toContinuousLinearMap.differentiableAt.comp z h)
    rw [fderiv_zero_of_not_differentiableAt hXd, fderiv_zero_of_not_differentiableAt hnd,
      ContinuousLinearMap.comp_zero]

private lemma partialU_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E ≃L[ℂ] E) (X : ℂ → E) (z : ℂ) :
    partialU (fun w ↦ T (X w)) z = T (partialU X z) := by
  rw [partialU_def, partialU_def, clm_comp_fderiv T X z]; rfl

private lemma partialV_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E ≃L[ℂ] E) (X : ℂ → E) (z : ℂ) :
    partialV (fun w ↦ T (X w)) z = T (partialV X z) := by
  rw [partialV_def, partialV_def, clm_comp_fderiv T X z]; rfl

private lemma sl2Action_partialU (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    partialU (fun w ↦ sl2Action A (X w)) z = sl2Action A (partialU X z) :=
  partialU_comp_clm (sl2ActionCLE A) X z

private lemma sl2Action_partialV (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    partialV (fun w ↦ sl2Action A (X w)) z = sl2Action A (partialV X z) :=
  partialV_comp_clm (sl2ActionCLE A) X z

private lemma sl2Action_derivZ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    derivZ (fun w ↦ sl2Action A (X w)) z = sl2Action A (derivZ X z) := by
  rw [derivZ_eq_partialU_sub_partialV, derivZ_eq_partialU_sub_partialV,
    sl2Action_partialU, sl2Action_partialV]
  rw [← sl2ActionCLE_apply A, ← sl2ActionCLE_apply A, ← sl2ActionCLE_apply A,
    ← map_smul, ← map_sub, ← map_smul]

private lemma sl2Action_derivZbar (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    derivZbar (fun w ↦ sl2Action A (X w)) z = sl2Action A (derivZbar X z) := by
  rw [derivZbar_eq_partialU_add_partialV, derivZbar_eq_partialU_add_partialV,
    sl2Action_partialU, sl2Action_partialV]
  rw [← sl2ActionCLE_apply A, ← sl2ActionCLE_apply A, ← sl2ActionCLE_apply A,
    ← map_smul, ← map_add, ← map_smul]

private lemma sl2Action_derivZZ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    derivZZ (fun w ↦ sl2Action A (X w)) z = sl2Action A (derivZZ X z) := by
  rw [derivZZ_def, show derivZ (fun w ↦ sl2Action A (X w)) = fun w ↦ sl2Action A (derivZ X w)
    from funext (sl2Action_derivZ A X), sl2Action_derivZ, derivZZ_def]

private lemma sl2Action_derivZZbar (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    derivZZbar (fun w ↦ sl2Action A (X w)) z = sl2Action A (derivZZbar X z) := by
  rw [derivZZbar_def, show derivZ (fun w ↦ sl2Action A (X w)) = fun w ↦ sl2Action A (derivZ X w)
    from funext (sl2Action_derivZ A X), sl2Action_derivZbar, derivZZbar_def]

lemma isConformalLightConeImmersionOn_sl2Action
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U) :
    IsConformalLightConeImmersionOn (fun w ↦ sl2Action A (X w)) ω U := by
  rcases hX with ⟨hUo, hXcd, hωcd, hXpos, hff⟩
  refine ⟨hUo, ((sl2ActionCLE A).restrictScalars ℝ).contDiff.comp_contDiffOn hXcd,
    hωcd, fun z hz ↦ (sl2Action_mem_lightConePos_iff A).mpr (hXpos z hz), fun z hz ↦ ?_⟩
  rw [← hff z hz, firstFundForm_def, firstFundForm_def]
  simp only [sl2Action_partialU, sl2Action_partialV, hermInner_sl2Action]

lemma isLightlikeGaussMapOn_sl2Action
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set ℂ} (hG : IsLightlikeGaussMapOn X G U) :
    IsLightlikeGaussMapOn (fun w ↦ sl2Action A (X w)) (fun w ↦ sl2Action A (G w)) U := by
  intro z hz
  obtain ⟨hGz, hGu, hGv, hGX⟩ := hG z hz
  refine ⟨(sl2Action_mem_lightConeNeg_iff A).mpr hGz, ?_, ?_, ?_⟩
  · rwa [sl2Action_partialU, hermInner_sl2Action]
  · rwa [sl2Action_partialV, hermInner_sl2Action]
  · rwa [hermInner_sl2Action]

lemma meanCurvature_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (z : ℂ) :
    meanCurvature (fun w ↦ sl2Action A (X w)) (fun w ↦ sl2Action A (G w)) ω z =
      meanCurvature X G ω z := by
  rw [meanCurvature_def, meanCurvature_def, sl2Action_derivZZbar, hermInnerC_sl2Action]

lemma gaussianCurvature_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (z : ℂ) :
    gaussianCurvature (fun w ↦ sl2Action A (X w)) (fun w ↦ sl2Action A (G w)) ω z =
      gaussianCurvature X G ω z := by
  rw [gaussianCurvature_def, gaussianCurvature_def, meanCurvature_sl2Action,
    hopfDiff_def, hopfDiff_def, sl2Action_derivZZ, hermInnerC_sl2Action]

theorem isSpacelikeCMCSurface_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} {H : ℝ} (hS : IsSpacelikeCMCSurface S H) :
    IsSpacelikeCMCSurface (sl2Action A '' S) H := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (sl2Action_mem_lightConePos_iff A).mpr (hS.1 hp)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, w₀, X, G, ω, hw₀, hXw₀, hmaps, ⟨V, hVo, hpV, hSV⟩, hX, hG, hcmc⟩ := hS.2 p hp
    refine ⟨U, w₀, fun w ↦ sl2Action A (X w), fun w ↦ sl2Action A (G w), ω, hw₀,
      by dsimp only; rw [hXw₀], fun w hw ↦ ⟨X w, hmaps hw, rfl⟩,
      ⟨sl2Action A⁻¹ ⁻¹' V, ?_, ?_, ?_⟩,
      isConformalLightConeImmersionOn_sl2Action A hX, isLightlikeGaussMapOn_sl2Action A hG,
      fun z hz ↦ by rw [meanCurvature_sl2Action]; exact hcmc z hz⟩
    · exact hVo.preimage (sl2Action_continuous A⁻¹)
    · rwa [Set.mem_preimage, sl2Action_inv_sl2Action]
    · rintro _ ⟨⟨q, hqS, rfl⟩, hqV⟩
      rw [Set.mem_preimage, sl2Action_inv_sl2Action] at hqV
      obtain ⟨w, hwU, hwq⟩ := hSV ⟨hqS, hqV⟩
      exact ⟨w, hwU, by dsimp only; rw [hwq]⟩

private lemma fderiv_comp_conjCLE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (star w)) z = (fderiv ℝ f (star z)).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
  have hcomp_eq : (fun w ↦ f (star w)) = f ∘ ⇑conjCLE.toContinuousLinearMap := rfl
  rw [hcomp_eq]
  by_cases hfd : DifferentiableAt ℝ f (star z)
  · exact (hfd.hasFDerivAt.comp z conjCLE.toContinuousLinearMap.hasFDerivAt).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (f ∘ ⇑conjCLE.toContinuousLinearMap) z := fun h ↦ hfd (by
      have heq : f = (f ∘ ⇑conjCLE.toContinuousLinearMap) ∘ ⇑conjCLE.toContinuousLinearMap :=
        funext fun w ↦ by simp
      rw [heq]
      exact (show DifferentiableAt ℝ (f ∘ ⇑conjCLE.toContinuousLinearMap)
        (conjCLE.toContinuousLinearMap (star z)) by simpa using h).comp
        (star z) conjCLE.toContinuousLinearMap.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hfd, fderiv_zero_of_not_differentiableAt hnd,
      ContinuousLinearMap.zero_comp]

private lemma partialU_comp_star {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ → F) (z : ℂ) : partialU (fun w ↦ f (star w)) z = partialU f (star z) := by
  rw [partialU_def, partialU_def, fderiv_comp_conjCLE]; simp

private lemma partialV_comp_star {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ → F) (z : ℂ) : partialV (fun w ↦ f (star w)) z = -partialV f (star z) := by
  rw [partialV_def, partialV_def, fderiv_comp_conjCLE]; simp

private lemma derivZ_comp_star {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ → F) (z : ℂ) : derivZ (fun w ↦ f (star w)) z = derivZbar f (star z) := by
  rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV,
    partialU_comp_star, partialV_comp_star]
  simp only [smul_neg, sub_neg_eq_add]

private lemma derivZbar_comp_star {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ → F) (z : ℂ) : derivZbar (fun w ↦ f (star w)) z = derivZ f (star z) := by
  rw [derivZbar_eq_partialU_add_partialV, derivZ_eq_partialU_sub_partialV,
    partialU_comp_star, partialV_comp_star]
  simp only [smul_neg, ← sub_eq_add_neg]

private lemma derivZZbar_comp_star {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {z : ℂ} (hf : ContDiffAt ℝ 2 f (star z)) :
    derivZZbar (fun w ↦ f (star w)) z = derivZZbar f (star z) := by
  rw [derivZZbar_def, show derivZ (fun w ↦ f (star w)) = fun w ↦ derivZbar f (star w)
    from funext (derivZ_comp_star f), derivZbar_comp_star, derivZ_derivZbar_comm hf]

private lemma isConformalLightConeImmersionOn_comp_star
    {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ} {U : Set ℂ}
    (hX : IsConformalLightConeImmersionOn X ω U) :
    IsConformalLightConeImmersionOn (fun w ↦ X (star w)) (fun w ↦ ω (star w)) (star ⁻¹' U) := by
  rcases hX with ⟨hUo, hXcd, hωcd, hXpos, hff⟩
  refine ⟨hUo.preimage conjCLE.continuous,
    hXcd.comp conjCLE.contDiff.contDiffOn (mapsTo_preimage _ _),
    hωcd.comp conjCLE.contDiff.contDiffOn (mapsTo_preimage _ _),
    fun z hz ↦ hXpos (star z) hz, fun z hz ↦ ?_⟩
  have hfz := hff (star z) hz
  have huu := congrFun (congrFun hfz 0) 0
  have huv := congrFun (congrFun hfz 0) 1
  have hvv := congrFun (congrFun hfz 1) 1
  simp only [firstFundForm_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
    Fin.reduceEq, mul_zero] at huu huv hvv
  simp only [firstFundForm_def, partialU_comp_star, partialV_comp_star,
    hermInner_neg_left, hermInner_neg_right, neg_neg,
    hermInner_comm (partialV X (star z)) (partialU X (star z)), huu, huv, hvv, neg_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isLightlikeGaussMapOn_comp_star {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hG : IsLightlikeGaussMapOn X G U) :
    IsLightlikeGaussMapOn (fun w ↦ X (star w)) (fun w ↦ G (star w)) (star ⁻¹' U) := by
  intro z hz
  obtain ⟨hGz, hGu, hGv, hGX⟩ := hG (star z) hz
  refine ⟨hGz, ?_, ?_, hGX⟩
  · rw [partialU_comp_star]; exact hGu
  · rw [partialV_comp_star, hermInner_neg_right, hGv, neg_zero]

private lemma meanCurvature_comp_star {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ}
    {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U) {z : ℂ} (hz : star z ∈ U) :
    meanCurvature (fun w ↦ X (star w)) (fun w ↦ G (star w)) (fun w ↦ ω (star w)) z =
      meanCurvature X G ω (star z) := by
  have hcd : ContDiffAt ℝ 2 X (star z) :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
  rw [meanCurvature_def, meanCurvature_def, derivZZbar_comp_star hcd]

end SpacelikeSurfaceDefs

/-! ### 2. Holomorphic Reparametrization and Chart-to-Graph Bridge -/

section ChartToGraph

private lemma fderiv_eq_derivZ_add_derivZbar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : ℂ → E) (w v : ℂ) :
    fderiv ℝ Y w v = v • derivZ Y w + star v • derivZbar Y w := by
  have hf : fderiv ℝ Y w v = v.re • partialU Y w + v.im • partialV Y w := by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, partialU_def, partialV_def]
  rw [hf, partialU_eq_derivZ_add_derivZbar, partialV_eq_I_smul_derivZ_sub_derivZbar]
  have hv1 : (v.re : ℂ) + (v.im : ℂ) * Complex.I = v := by apply Complex.ext <;> simp
  have hv2 : (v.re : ℂ) - (v.im : ℂ) * Complex.I = star v := by apply Complex.ext <;> simp
  have h1 : (v.re : ℂ) • (derivZ Y w + derivZbar Y w) +
      (v.im : ℂ) • (Complex.I • (derivZ Y w - derivZbar Y w)) =
      ((v.re : ℂ) + (v.im : ℂ) * Complex.I) • derivZ Y w +
      ((v.re : ℂ) - (v.im : ℂ) * Complex.I) • derivZbar Y w := by module
  rw [hv1, hv2] at h1
  exact h1

private lemma fderiv_holo_eq {φ : ℂ → ℂ} {z : ℂ} (hφ : derivZbar φ z = 0) (v : ℂ) :
    fderiv ℝ φ z v = derivZ φ z * v := by
  rw [fderiv_eq_derivZ_add_derivZbar, hφ, smul_zero, add_zero, smul_eq_mul, mul_comm]

private lemma partialU_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : ℂ → E} {φ : ℂ → ℂ} {z : ℂ} (hYd : DifferentiableAt ℝ Y (φ z))
    (hφd : DifferentiableAt ℝ φ z) (hφ_hol : derivZbar φ z = 0) :
    partialU (Y ∘ φ) z =
      (derivZ φ z).re • partialU Y (φ z) + (derivZ φ z).im • partialV Y (φ z) := by
  have hcomp := hYd.hasFDerivAt.comp z hφd.hasFDerivAt
  rw [partialU_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    show fderiv ℝ φ z 1 = derivZ φ z by rw [fderiv_holo_eq hφ_hol, mul_one]]
  have h1 : derivZ φ z = (derivZ φ z).re • (1 : ℂ) + (derivZ φ z).im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [h1]
  rw [map_add, map_smul, map_smul, partialU_def, partialV_def]

private lemma partialV_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : ℂ → E} {φ : ℂ → ℂ} {z : ℂ} (hYd : DifferentiableAt ℝ Y (φ z))
    (hφd : DifferentiableAt ℝ φ z) (hφ_hol : derivZbar φ z = 0) :
    partialV (Y ∘ φ) z =
      (-(derivZ φ z).im) • partialU Y (φ z) + (derivZ φ z).re • partialV Y (φ z) := by
  have hcomp := hYd.hasFDerivAt.comp z hφd.hasFDerivAt
  rw [partialV_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    show fderiv ℝ φ z Complex.I = derivZ φ z * Complex.I by rw [fderiv_holo_eq hφ_hol]]
  have h1 : derivZ φ z * Complex.I =
      (-(derivZ φ z).im) • (1 : ℂ) + (derivZ φ z).re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [h1]
  rw [map_add, map_smul, map_smul, partialU_def, partialV_def]

private lemma derivZ_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : ℂ → E} {φ : ℂ → ℂ} {z : ℂ} (hYd : DifferentiableAt ℝ Y (φ z))
    (hφd : DifferentiableAt ℝ φ z) (hφ_hol : derivZbar φ z = 0) :
    derivZ (Y ∘ φ) z = derivZ φ z • derivZ Y (φ z) := by
  have hcomp := (hYd.hasFDerivAt.comp z hφd.hasFDerivAt).fderiv
  rw [derivZ_eq_fderiv, hcomp]
  simp only [ContinuousLinearMap.comp_apply, fderiv_holo_eq hφ_hol, mul_one]
  rw [fderiv_eq_derivZ_add_derivZbar Y (φ z) (derivZ φ z),
    fderiv_eq_derivZ_add_derivZbar Y (φ z) (derivZ φ z * Complex.I), star_mul,
    show star Complex.I = -Complex.I by simp]
  have hc1 : Complex.I • ((derivZ φ z * Complex.I) • derivZ Y (φ z) +
      (-Complex.I * star (derivZ φ z)) • derivZbar Y (φ z)) =
      (-derivZ φ z) • derivZ Y (φ z) + star (derivZ φ z) • derivZbar Y (φ z) := by
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      calc Complex.I * (derivZ φ z * Complex.I) = Complex.I * Complex.I * derivZ φ z := by ring
        _ = -derivZ φ z := by rw [Complex.I_mul_I]; ring
    · congr 1
      calc Complex.I * (-Complex.I * star (derivZ φ z))
          = -(Complex.I * Complex.I) * star (derivZ φ z) := by ring
        _ = star (derivZ φ z) := by rw [Complex.I_mul_I]; ring
  change (2 : ℂ)⁻¹ • (_ - _) = _
  rw [hc1]
  module

private lemma derivZbar_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : ℂ → E} {φ : ℂ → ℂ} {z : ℂ} (hYd : DifferentiableAt ℝ Y (φ z))
    (hφd : DifferentiableAt ℝ φ z) (hφ_hol : derivZbar φ z = 0) :
    derivZbar (Y ∘ φ) z = star (derivZ φ z) • derivZbar Y (φ z) := by
  have hcomp := (hYd.hasFDerivAt.comp z hφd.hasFDerivAt).fderiv
  rw [derivZbar_eq_fderiv, hcomp]
  simp only [ContinuousLinearMap.comp_apply, fderiv_holo_eq hφ_hol, mul_one]
  rw [fderiv_eq_derivZ_add_derivZbar Y (φ z) (derivZ φ z),
    fderiv_eq_derivZ_add_derivZbar Y (φ z) (derivZ φ z * Complex.I), star_mul,
    show star Complex.I = -Complex.I by simp]
  have hc1 : Complex.I • ((derivZ φ z * Complex.I) • derivZ Y (φ z) +
      (-Complex.I * star (derivZ φ z)) • derivZbar Y (φ z)) =
      (-derivZ φ z) • derivZ Y (φ z) + star (derivZ φ z) • derivZbar Y (φ z) := by
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      calc Complex.I * (derivZ φ z * Complex.I) = Complex.I * Complex.I * derivZ φ z := by ring
        _ = -derivZ φ z := by rw [Complex.I_mul_I]; ring
    · congr 1
      calc Complex.I * (-Complex.I * star (derivZ φ z))
          = -(Complex.I * Complex.I) * star (derivZ φ z) := by ring
        _ = star (derivZ φ z) := by rw [Complex.I_mul_I]; ring
  change (2 : ℂ)⁻¹ • (_ + _) = _
  rw [hc1]
  module

private lemma derivZZ_and_derivZZbar_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : ℂ → E} {φ : ℂ → ℂ} {z : ℂ} (hYcd : ContDiffAt ℝ 2 Y (φ z))
    (hφcd : ContDiffAt ℝ 2 φ z) (hφ_hol : ∀ᶠ w in 𝓝 z, derivZbar φ w = 0) :
    derivZZ (Y ∘ φ) z = derivZZ φ z • derivZ Y (φ z) + (derivZ φ z) ^ 2 • derivZZ Y (φ z) ∧
      derivZZbar (Y ∘ φ) z = ((‖derivZ φ z‖ ^ 2 : ℝ) : ℂ) • derivZZbar Y (φ z) := by
  have hφ_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 φ w := hφcd.eventually (by norm_num)
  have hY_ev : ∀ᶠ w in 𝓝 (φ z), ContDiffAt ℝ 2 Y w := hYcd.eventually (by norm_num)
  have hY_ev_comp : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 Y (φ w) :=
    (hφcd.continuousAt).eventually hY_ev
  have hev_Z : derivZ (Y ∘ φ) =ᶠ[𝓝 z] fun w ↦ derivZ φ w • derivZ Y (φ w) := by
    filter_upwards [hφ_ev, hφ_hol, hY_ev_comp] with w hwφ hwhol hwY
    exact derivZ_comp_holo (hwY.differentiableAt (by norm_num))
      (hwφ.differentiableAt (by norm_num)) hwhol
  have hφz_d : DifferentiableAt ℝ (derivZ φ) z := by
    have h1 := ((hφcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    exact (((h1.clm_apply (differentiableAt_const 1)).sub
      ((h1.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simpa [Pi.smul_apply, Pi.sub_apply] using derivZ_eq_fderiv φ w)
  have hYz_d : DifferentiableAt ℝ (derivZ Y) (φ z) := by
    have h1 := ((hYcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    exact (((h1.clm_apply (differentiableAt_const 1)).sub
      ((h1.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simpa [Pi.smul_apply, Pi.sub_apply] using derivZ_eq_fderiv Y w)
  have hYz_comp_d : DifferentiableAt ℝ (fun w ↦ derivZ Y (φ w)) z :=
    hYz_d.comp z (hφcd.differentiableAt (by norm_num))
  have hφ_zzb : derivZZbar φ z = 0 := by
    rw [← derivZ_derivZbar_comm hφcd, Filter.EventuallyEq.derivZ_eq hφ_hol, derivZ_const]
  have hnorm : derivZ φ z * star (derivZ φ z) = ((‖derivZ φ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rw [derivZZ_def, Filter.EventuallyEq.derivZ_eq hev_Z, derivZ_smul hφz_d hYz_comp_d,
      show (fun w ↦ derivZ Y (φ w)) = derivZ Y ∘ φ from rfl,
      derivZ_comp_holo hYz_d (hφcd.differentiableAt (by norm_num)) hφ_hol.self_of_nhds,
      smul_smul, ← sq, derivZZ_def, derivZZ_def, add_comm]
  · rw [derivZZbar_def, Filter.EventuallyEq.derivZbar_eq hev_Z, derivZbar_smul hφz_d hYz_comp_d,
      show (fun w ↦ derivZ Y (φ w)) = derivZ Y ∘ φ from rfl,
      derivZbar_comp_holo hYz_d (hφcd.differentiableAt (by norm_num)) hφ_hol.self_of_nhds,
      ← derivZZbar_def φ z, hφ_zzb, zero_smul, add_zero, smul_smul, hnorm, ← derivZZbar_def]

private lemma isHermitian_partialU_and_partialV {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set ℂ} (hUo : IsOpen U) (hXd : DifferentiableOn ℝ X U)
    (hXH : ∀ w ∈ U, (X w).IsHermitian) {w : ℂ} (hw : w ∈ U) :
    (partialU X w).IsHermitian ∧ (partialV X w).IsHermitian := by
  have hev : (fun y ↦ star (X y)) =ᶠ[𝓝 w] X :=
    Filter.Eventually.mono (hUo.mem_nhds hw) fun y hy ↦ (hXH y hy).eq
  have hXd_w : DifferentiableAt ℝ X w := hXd.differentiableAt (hUo.mem_nhds hw)
  have hfd : fderiv ℝ (⇑(starL ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ) ∘ X) w =
      (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X w) :=
    ((starL ℝ).toContinuousLinearMap.hasFDerivAt.comp w hXd_w.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ star (X y)) w =
      (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X w) at hfd
  rw [hev.fderiv_eq] at hfd
  refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_,
    Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_⟩
  · exact (congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L 1) hfd).symm
  · exact (congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L Complex.I) hfd).symm

lemma meanCurvature_and_gaussianCurvature_comp_holo
    {X G Y G_Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω_X ω_Y : ℂ → ℝ} {U W : Set ℂ}
    {φ : ℂ → ℂ} {z₀ : ℂ} (hX : IsConformalLightConeImmersionOn X ω_X U)
    (hG : IsLightlikeGaussMapOn X G U) (hY : IsConformalLightConeImmersionOn Y ω_Y W)
    (hG_Y : IsLightlikeGaussMapOn Y G_Y W) (hz₀W : z₀ ∈ W) (hφU : φ z₀ ∈ U)
    (hφcd : ContDiffAt ℝ 2 φ z₀) (hφ_hol : ∀ᶠ z in 𝓝 z₀, derivZbar φ z = 0)
    (hφ_ne : derivZ φ z₀ ≠ 0) (hYX : Y =ᶠ[𝓝 z₀] X ∘ φ) :
    meanCurvature Y G_Y ω_Y z₀ = meanCurvature X G ω_X (φ z₀) ∧
      gaussianCurvature Y G_Y ω_Y z₀ = gaussianCurvature X G ω_X (φ z₀) := by
  have hXcd2 : ContDiffAt ℝ 2 X (φ z₀) :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hφU)).of_le (by norm_num)
  have hXd : DifferentiableAt ℝ X (φ z₀) := hXcd2.differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ φ z₀ := hφcd.differentiableAt (by norm_num)
  have hGY_eq : G_Y z₀ = G (φ z₀) := by
    have hev_all : ∀ᶠ z in 𝓝 z₀, z ∈ W ∧ φ z ∈ U ∧ ContDiffAt ℝ 2 φ z ∧
        derivZbar φ z = 0 ∧ Y z = X (φ z) :=
      Filter.Eventually.and (hY.1.mem_nhds hz₀W)
        ((hφcd.continuousAt.eventually (hX.1.mem_nhds hφU)).and
          ((hφcd.eventually (by norm_num)).and (hφ_hol.and hYX)))
    rcases _root_.eventually_nhds_iff.mp hev_all with ⟨W₀, hW₀, hW₀o, hz₀W₀⟩
    have hW₀W : W₀ ⊆ W := fun z hz ↦ (hW₀ z hz).1
    have hY₀ : IsConformalLightConeImmersionOn Y ω_Y W₀ :=
      ⟨hW₀o, hY.2.1.mono hW₀W, hY.2.2.1.mono hW₀W, fun z hz ↦ hY.2.2.2.1 z (hW₀W hz),
        fun z hz ↦ hY.2.2.2.2 z (hW₀W hz)⟩
    have hG_Y₀ : IsLightlikeGaussMapOn Y G_Y W₀ := fun z hz ↦ hG_Y z (hW₀W hz)
    have hG_comp : IsLightlikeGaussMapOn Y (G ∘ φ) W₀ := by
      intro z hz
      obtain ⟨-, hφzU, hφz_cd, hφz_hol, hYz_eq⟩ := hW₀ z hz
      obtain ⟨hGz, hGu, hGv, hGX⟩ := hG (φ z) hφzU
      have hev_z : Y =ᶠ[𝓝 z] X ∘ φ :=
        Filter.Eventually.mono (hW₀o.mem_nhds hz) fun w hw ↦ (hW₀ w hw).2.2.2.2
      have hXdz : DifferentiableAt ℝ X (φ z) :=
        (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hφzU)
      have hφdz : DifferentiableAt ℝ φ z := hφz_cd.differentiableAt (by norm_num)
      have hpu : partialU Y z = partialU (X ∘ φ) z :=
        congrArg (fun L ↦ L 1) (hev_z.fderiv_eq (𝕜 := ℝ))
      have hpv : partialV Y z = partialV (X ∘ φ) z :=
        congrArg (fun L ↦ L Complex.I) (hev_z.fderiv_eq (𝕜 := ℝ))
      refine ⟨hGz, ?_, ?_, ?_⟩
      · rw [hpu, partialU_comp_holo hXdz hφdz hφz_hol, hermInner_add_right,
          hermInner_smul_right, hermInner_smul_right]
        dsimp only [Function.comp_def]; rw [hGu, hGv]; ring
      · rw [hpv, partialV_comp_holo hXdz hφdz hφz_hol, hermInner_add_right,
          hermInner_smul_right, hermInner_smul_right]
        dsimp only [Function.comp_def]; rw [hGu, hGv]; ring
      · change hermInner (G (φ z)) (Y z) = 1
        rw [hYz_eq]; exact hGX
    exact unique_lightlikeGaussMapAt hY₀ hG_Y₀ hG_comp hz₀W₀
  have hnorm_ne : ‖derivZ φ z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hφ_ne
  have hexp_rel : Real.exp (2 * ω_Y z₀) =
      ‖derivZ φ z₀‖ ^ 2 * Real.exp (2 * ω_X (φ z₀)) := by
    have hffY := hY.2.2.2.2 z₀ hz₀W
    have hffX := hX.2.2.2.2 (φ z₀) hφU
    have huuY : hermInner (partialU Y z₀) (partialU Y z₀) = Real.exp (2 * ω_Y z₀) := by
      simpa [firstFundForm_def] using congrFun (congrFun hffY 0) 0
    have huuX : hermInner (partialU X (φ z₀)) (partialU X (φ z₀)) = Real.exp (2 * ω_X (φ z₀)) := by
      simpa [firstFundForm_def] using congrFun (congrFun hffX 0) 0
    have huvX : hermInner (partialU X (φ z₀)) (partialV X (φ z₀)) = 0 := by
      simpa [firstFundForm_def] using congrFun (congrFun hffX 0) 1
    have hvvX : hermInner (partialV X (φ z₀)) (partialV X (φ z₀)) = Real.exp (2 * ω_X (φ z₀)) := by
      simpa [firstFundForm_def] using congrFun (congrFun hffX 1) 1
    have hpu : partialU Y z₀ = partialU (X ∘ φ) z₀ :=
      congrArg (fun L ↦ L 1) (hYX.fderiv_eq (𝕜 := ℝ))
    rw [← huuY, hpu, partialU_comp_holo hXd hφd hφ_hol.self_of_nhds,
      hermInner_add_left, hermInner_add_right, hermInner_add_right,
      hermInner_smul_left, hermInner_smul_right, hermInner_smul_left, hermInner_smul_right,
      hermInner_smul_left, hermInner_smul_right, hermInner_smul_left, hermInner_smul_right,
      hermInner_comm (partialV X (φ z₀)) (partialU X (φ z₀)), huuX, huvX, hvvX]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hexp_m2 : Real.exp (-2 * ω_Y z₀) =
      (‖derivZ φ z₀‖ ^ 2)⁻¹ * Real.exp (-2 * ω_X (φ z₀)) := by
    have h1 : Real.exp (-2 * ω_Y z₀) = (Real.exp (2 * ω_Y z₀))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h2 : Real.exp (-2 * ω_X (φ z₀)) = (Real.exp (2 * ω_X (φ z₀)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h1, h2, hexp_rel, mul_inv]
  have hexp_m4 : Real.exp (-4 * ω_Y z₀) =
      (‖derivZ φ z₀‖ ^ 4)⁻¹ * Real.exp (-4 * ω_X (φ z₀)) := by
    have h4Y : Real.exp (-4 * ω_Y z₀) = (Real.exp (-2 * ω_Y z₀)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4X : Real.exp (-4 * ω_X (φ z₀)) = (Real.exp (-2 * ω_X (φ z₀))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4Y, h4X, hexp_m2]; ring
  obtain ⟨hZZ, hZZb⟩ := derivZZ_and_derivZZbar_comp_holo hXcd2 hφcd hφ_hol
  have hYzz : derivZZ Y z₀ = derivZZ (X ∘ φ) z₀ := Filter.EventuallyEq.derivZZ_eq hYX
  have hYzzb : derivZZbar Y z₀ = derivZZbar (X ∘ φ) z₀ := Filter.EventuallyEq.derivZZbar_eq hYX
  have hH_eq : meanCurvature Y G_Y ω_Y z₀ = meanCurvature X G ω_X (φ z₀) := by
    rw [meanCurvature_def, meanCurvature_def, hGY_eq, hYzzb, hZZb,
      hermInnerC_smul_right, hexp_m2]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hnorm_ne]
  refine ⟨hH_eq, ?_⟩
  have hG_Xz : hermInnerC (G (φ z₀)) (derivZ X (φ z₀)) = 0 := by
    obtain ⟨hpuH, hpvH⟩ := isHermitian_partialU_and_partialV hX.1
      (hX.2.1.differentiableOn (by norm_num))
      (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hφU
    have hGH : (G (φ z₀)).IsHermitian := (mem_lightConeNeg_iff.mp (hG (φ z₀) hφU).1).1
    have hGu : hermInnerC (G (φ z₀)) (partialU X (φ z₀)) = 0 := by
      rw [hermInnerC_of_isHermitian hGH hpuH, (hG (φ z₀) hφU).2.1, Complex.ofReal_zero]
    have hGv : hermInnerC (G (φ z₀)) (partialV X (φ z₀)) = 0 := by
      rw [hermInnerC_of_isHermitian hGH hpvH, (hG (φ z₀) hφU).2.2.1, Complex.ofReal_zero]
    rw [derivZ_eq_partialU_sub_partialV, hermInnerC_smul_right, hermInnerC_sub_right,
      hermInnerC_smul_right, hGu, hGv]; ring
  have hQ_eq : hopfDiff Y G_Y z₀ = (derivZ φ z₀) ^ 2 * hopfDiff X G (φ z₀) := by
    rw [hopfDiff_def, hopfDiff_def, hGY_eq, hYzz, hZZ, hermInnerC_add_right,
      hermInnerC_smul_right, hermInnerC_smul_right, hG_Xz, mul_zero, zero_add]
  rw [gaussianCurvature_def, gaussianCurvature_def, hH_eq, hQ_eq, norm_mul, norm_pow,
    mul_pow, hexp_m4]
  have h4 : (‖derivZ φ z₀‖ ^ 2) ^ 2 = ‖derivZ φ z₀‖ ^ 4 := by ring
  rw [h4]; field_simp [hnorm_ne]

private lemma eq_I_mul_or_neg_I_mul_of_norm_eq_perp {a b : ℂ} {L : ℝ} (ha : ‖a‖ = L)
    (hb : ‖b‖ = L) (hperp : a.re * b.re + a.im * b.im = 0) :
    b = Complex.I * a ∨ b = -Complex.I * a := by
  have ha2 : a.re ^ 2 + a.im ^ 2 = L ^ 2 := by
    have h := Complex.normSq_apply a
    rw [Complex.normSq_eq_norm_sq, ha] at h; linarith
  have hb2 : b.re ^ 2 + b.im ^ 2 = L ^ 2 := by
    have h := Complex.normSq_apply b
    rw [Complex.normSq_eq_norm_sq, hb] at h; linarith
  have hid : (a.re * b.im - a.im * b.re) ^ 2 + (a.re * b.re + a.im * b.im) ^ 2 =
      (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) := by ring
  rw [hperp, ha2, hb2, zero_pow two_ne_zero, add_zero, ← mul_pow] at hid
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hid with hpos | hneg
  · left
    have hsum : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by nlinarith
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
  · right
    have hsum : (b.re - a.im) ^ 2 + (b.im + a.re) ^ 2 = 0 := by nlinarith
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]

private lemma chart_f_norm_and_perp {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ}
    {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hpunc : ∀ w ∈ U, X w ∈ puncturedLightConePos) :
    let t : ℂ → ℝ := fun w ↦ ((X w 1 1).re)⁻¹
    let f : ℂ → ℂ := fun w ↦ X w 0 1 / ((X w 1 1).re : ℂ)
    (∀ w ∈ U, 0 < t w ∧ X w = halfSpaceMap (f w).re (f w).im (t w)) ∧
      ContDiffOn ℝ 3 t U ∧ ContDiffOn ℝ 3 f U ∧
      ∀ w ∈ U, ‖partialU f w‖ = t w * Real.exp (ω w) ∧
        ‖partialV f w‖ = t w * Real.exp (ω w) ∧
        (partialU f w = 0 → False) ∧
        (partialV f w = Complex.I * partialU f w ∨
          partialV f w = -Complex.I * partialU f w) := by
  intro t f
  have h11_pos : ∀ w ∈ U, 0 < (X w 1 1).re := fun w hw ↦
    (mem_puncturedLightConePos_iff.mp (hpunc w hw)).2
  have hX_repr : ∀ w ∈ U, 0 < t w ∧ X w = halfSpaceMap (f w).re (f w).im (t w) := by
    intro w hw
    have ht : 0 < t w := inv_pos.mpr (h11_pos w hw)
    refine ⟨ht, ?_⟩
    let uv := halfSpaceEquiv.symm ⟨X w, hpunc w hw⟩
    have hp := halfSpaceEquiv.apply_symm_apply ⟨X w, hpunc w hw⟩
    have hval := (halfSpaceEquiv_apply_coe uv).symm.trans (congrArg Subtype.val hp)
    have hval' : halfSpaceMap uv.1 uv.2.1 uv.2.2.1 = X w := hval
    have h11 : (X w 1 1).re = (uv.2.2.1)⁻¹ := by
      rw [← hval', halfSpaceMap_def, halfSpaceMapC_def]
      simp [Complex.real_smul, halfSpaceBase_one_one]
    have h01 : X w 0 1 = (uv.2.2.1)⁻¹ * ((uv.1 : ℂ) + Complex.I * (uv.2.1 : ℂ)) := by
      rw [← hval', halfSpaceMap_def, halfSpaceMapC_def]
      simp [Complex.real_smul, halfSpaceBase_zero_one]; ring
    have ht_eq : t w = uv.2.2.1 := by dsimp only [t]; rw [h11, inv_inv]
    have hf_eq : f w = (uv.1 : ℂ) + Complex.I * (uv.2.1 : ℂ) := by
      dsimp only [f]; rw [h11, h01, Complex.ofReal_inv]
      have hne : (uv.2.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr uv.2.2.2.ne'
      field_simp [hne]
    have hf_re : (f w).re = uv.1 := by rw [hf_eq]; simp
    have hf_im : (f w).im = uv.2.1 := by rw [hf_eq]; simp
    rw [hf_re, hf_im, ht_eq]
    exact hval'.symm
  have hX01_cd : ContDiffOn ℝ 3 (fun w ↦ X w 0 1) U :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp hX.2.1 0) 1)
  have hX11_cd : ContDiffOn ℝ 3 (fun w ↦ (X w 1 1).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp (contDiffOn_pi.mp hX.2.1 1) 1)
  have ht_cd : ContDiffOn ℝ 3 t U := hX11_cd.inv fun w hw ↦ (h11_pos w hw).ne'
  have hf_cd : ContDiffOn ℝ 3 f U :=
    (ht_cd.smul hX01_cd).congr fun w _ ↦ by
      change X w 0 1 / ↑(X w 1 1).re = (X w 1 1).re⁻¹ • X w 0 1
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  refine ⟨hX_repr, ht_cd, hf_cd, ?_⟩
  intro w hw
  have hUo : IsOpen U := hX.1
  have hXd : DifferentiableAt ℝ X w :=
    (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)
  have htd : DifferentiableAt ℝ t w :=
    (ht_cd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)
  have hfd : DifferentiableAt ℝ f w :=
    (hf_cd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)
  have hud : DifferentiableAt ℝ (fun y ↦ (f y).re) w := Complex.reCLM.differentiableAt.comp w hfd
  have hvd : DifferentiableAt ℝ (fun y ↦ (f y).im) w := Complex.imCLM.differentiableAt.comp w hfd
  have hcurve (d : ℂ) :
      let γ : ℝ → ℂ := fun r ↦ w + (r : ℂ) * d
      hermInner (fderiv ℝ X w d) (fderiv ℝ X w d) =
        ((fderiv ℝ f w d).re ^ 2 + (fderiv ℝ f w d).im ^ 2) / (t w) ^ 2 := by
    intro γ
    have hγ0 : HasDerivAt γ d 0 := by
      have hre : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) 0 := by
        have hsm := (hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)
        have hfn : (fun r : ℝ ↦ id r • (1 : ℂ)) = fun r : ℝ ↦ (r : ℂ) := by
          ext r; simp [Complex.real_smul]
        rw [hfn, one_smul] at hsm
        exact hsm
      have hadd := (hasDerivAt_const (0 : ℝ) w).add (hre.mul_const d)
      rw [zero_add, one_mul] at hadd
      exact hadd
    have hγ0_eq : γ 0 = w := by simp [γ]
    have hγ_cont : ContinuousAt γ 0 := hγ0.continuousAt
    have hγU : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ U :=
      hγ_cont.eventually (hUo.mem_nhds (by simpa [γ] using hw))
    have hXγ_eq : (fun r ↦ halfSpaceMap (f (γ r)).re (f (γ r)).im (t (γ r))) =ᶠ[𝓝 (0 : ℝ)]
        (X ∘ γ) :=
      Filter.Eventually.mono hγU fun r hr ↦ (hX_repr (γ r) hr).2.symm
    have hud0 : DifferentiableAt ℝ (fun y ↦ (f y).re) (γ 0) := hγ0_eq.symm ▸ hud
    have hvd0 : DifferentiableAt ℝ (fun y ↦ (f y).im) (γ 0) := hγ0_eq.symm ▸ hvd
    have htd0 : DifferentiableAt ℝ t (γ 0) := hγ0_eq.symm ▸ htd
    have ht0 : 0 < t (γ 0) := hγ0_eq.symm ▸ (hX_repr w hw).1
    have hp := halfSpaceMetric_pullback (hud0.comp 0 hγ0.differentiableAt)
      (hvd0.comp 0 hγ0.differentiableAt) (htd0.comp 0 hγ0.differentiableAt) ht0
    have hderiv_X : deriv (X ∘ γ) 0 = fderiv ℝ X w d := by
      have hXd0 : DifferentiableAt ℝ X (γ 0) := hγ0_eq.symm ▸ hXd
      have hd := hXd0.hasFDerivAt.comp_hasDerivAt 0 hγ0
      rw [hγ0_eq] at hd
      exact hd.deriv
    have hderiv_u : deriv (fun r ↦ (f (γ r)).re) 0 = (fderiv ℝ f w d).re := by
      have hfd0 : DifferentiableAt ℝ f (γ 0) := hγ0_eq.symm ▸ hfd
      have hd := (Complex.reCLM.hasFDerivAt.comp (γ 0) hfd0.hasFDerivAt).comp_hasDerivAt 0 hγ0
      rw [hγ0_eq] at hd
      simpa [Function.comp_def] using hd.deriv
    have hderiv_v : deriv (fun r ↦ (f (γ r)).im) 0 = (fderiv ℝ f w d).im := by
      have hfd0 : DifferentiableAt ℝ f (γ 0) := hγ0_eq.symm ▸ hfd
      have hd := (Complex.imCLM.hasFDerivAt.comp (γ 0) hfd0.hasFDerivAt).comp_hasDerivAt 0 hγ0
      rw [hγ0_eq] at hd
      simpa [Function.comp_def] using hd.deriv
    have hX_deriv : deriv (fun r ↦ halfSpaceMap (f (γ r)).re (f (γ r)).im (t (γ r))) 0 =
        fderiv ℝ X w d :=
      hXγ_eq.deriv_eq.trans hderiv_X
    dsimp only [Function.comp_def] at hp
    rw [hX_deriv, hderiv_u, hderiv_v, hγ0_eq] at hp
    exact hp
  have hffw := hX.2.2.2.2 w hw
  have huu : hermInner (partialU X w) (partialU X w) = Real.exp (2 * ω w) := by
    simpa [firstFundForm_def] using congrFun (congrFun hffw 0) 0
  have huv : hermInner (partialU X w) (partialV X w) = 0 := by
    simpa [firstFundForm_def] using congrFun (congrFun hffw 0) 1
  have hvv : hermInner (partialV X w) (partialV X w) = Real.exp (2 * ω w) := by
    simpa [firstFundForm_def] using congrFun (congrFun hffw 1) 1
  have ht_pos : 0 < t w := (hX_repr w hw).1
  have hL_pos : 0 < t w * Real.exp (ω w) := mul_pos ht_pos (Real.exp_pos _)
  have h1 := hcurve 1
  have hI := hcurve Complex.I
  have h1I := hcurve (1 + Complex.I)
  change hermInner (partialU X w) (partialU X w) =
    ((partialU f w).re ^ 2 + (partialU f w).im ^ 2) / t w ^ 2 at h1
  rw [huu] at h1
  change hermInner (partialV X w) (partialV X w) =
    ((partialV f w).re ^ 2 + (partialV f w).im ^ 2) / t w ^ 2 at hI
  rw [hvv] at hI
  have hsum_X : fderiv ℝ X w (1 + Complex.I) = partialU X w + partialV X w := by
    change fderiv ℝ X w (1 + Complex.I) = fderiv ℝ X w 1 + fderiv ℝ X w Complex.I
    exact map_add (fderiv ℝ X w) 1 Complex.I
  have hsum_f : fderiv ℝ f w (1 + Complex.I) = partialU f w + partialV f w := by
    change fderiv ℝ f w (1 + Complex.I) = fderiv ℝ f w 1 + fderiv ℝ f w Complex.I
    exact map_add (fderiv ℝ f w) 1 Complex.I
  rw [hsum_X, hsum_f, hermInner_add_left, hermInner_add_right, hermInner_add_right,
    huu, hvv, huv, hermInner_comm (partialV X w) (partialU X w), huv] at h1I
  have hexp2 : Real.exp (2 * ω w) = (Real.exp (ω w)) ^ 2 := by
    rw [show (2 : ℝ) * ω w = ((2 : ℕ) : ℝ) * ω w by norm_num, Real.exp_nat_mul]
  have hnorm_u_sq : ‖partialU f w‖ ^ 2 = (t w * Real.exp (ω w)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have h1' : (partialU f w).re ^ 2 + (partialU f w).im ^ 2 = (t w) ^ 2 * Real.exp (2 * ω w) := by
      field_simp [ht_pos.ne'] at h1 ⊢; linarith
    rw [h1', hexp2]; ring
  have hnorm_v_sq : ‖partialV f w‖ ^ 2 = (t w * Real.exp (ω w)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have hI' : (partialV f w).re ^ 2 + (partialV f w).im ^ 2 = (t w) ^ 2 * Real.exp (2 * ω w) := by
      field_simp [ht_pos.ne'] at hI ⊢; linarith
    rw [hI', hexp2]; ring
  have hnorm_u : ‖partialU f w‖ = t w * Real.exp (ω w) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_u_sq, Real.sqrt_sq hL_pos.le]
  have hnorm_v : ‖partialV f w‖ = t w * Real.exp (ω w) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_v_sq, Real.sqrt_sq hL_pos.le]
  have hperp :
      (partialU f w).re * (partialV f w).re + (partialU f w).im * (partialV f w).im = 0 := by
    have h1I' : (partialU f w + partialV f w).re ^ 2 + (partialU f w + partialV f w).im ^ 2 =
        2 * (t w) ^ 2 * Real.exp (2 * ω w) := by
      field_simp [ht_pos.ne'] at h1I ⊢; linarith
    rw [Complex.add_re, Complex.add_im] at h1I'
    have hu_sq :
        (partialU f w).re ^ 2 + (partialU f w).im ^ 2 = (t w) ^ 2 * Real.exp (2 * ω w) := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_u_sq, hexp2]; ring
    have hv_sq :
        (partialV f w).re ^ 2 + (partialV f w).im ^ 2 = (t w) ^ 2 * Real.exp (2 * ω w) := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_v_sq, hexp2]; ring
    nlinarith
  refine ⟨hnorm_u, hnorm_v, fun h0 ↦ ?_,
    eq_I_mul_or_neg_I_mul_of_norm_eq_perp hnorm_u hnorm_v hperp⟩
  rw [h0, norm_zero] at hnorm_u
  linarith

private def mulLeftRealCLE {a : ℂ} (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ a * v
      invFun := fun v ↦ a⁻¹ * v
      left_inv := fun v ↦ by simp [← mul_assoc, inv_mul_cancel₀ ha]
      right_inv := fun v ↦ by simp [← mul_assoc, mul_inv_cancel₀ ha]
      map_add' := fun u v ↦ mul_add a u v
      map_smul' := fun r v ↦ by simp [Complex.real_smul]; ring }
  e.toContinuousLinearEquiv

private def mulStarLeftRealCLE {a : ℂ} (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ a * star v
      invFun := fun v ↦ star (a⁻¹ * v)
      left_inv := fun v ↦ by simp [← mul_assoc, inv_mul_cancel₀ ha]
      right_inv := fun v ↦ by simp [← mul_assoc, mul_inv_cancel₀ ha]
      map_add' := fun u v ↦ by simp [mul_add]
      map_smul' := fun r v ↦ by simp [Complex.real_smul]; ring }
  e.toContinuousLinearEquiv

lemma chart_local_injOn_of_punctured {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ}
    {U : Set ℂ} {w₀ : ℂ} (hX : IsConformalLightConeImmersionOn X ω U) (hw₀ : w₀ ∈ U)
    (hpunc : X w₀ ∈ puncturedLightConePos) :
    ∃ δ > 0, ball w₀ δ ⊆ U ∧ Set.InjOn X (ball w₀ δ) := by
  let U₁ : Set ℂ := U ∩ { w | 0 < (X w 1 1).re }
  have hX_cont : ContinuousOn X U := hX.2.1.continuousOn
  have h11_open : IsOpen { w : ℂ | w ∈ U ∧ 0 < (X w 1 1).re } := by
    have hcont : ContinuousOn (fun w ↦ (X w 1 1).re) U :=
      Complex.continuous_re.comp_continuousOn ((continuous_apply 1).comp_continuousOn
        ((continuous_apply 1).comp_continuousOn hX_cont))
    exact hcont.isOpen_inter_preimage hX.1 isOpen_Ioi
  have hU₁_open : IsOpen U₁ := h11_open
  have hw₀U₁ : w₀ ∈ U₁ := ⟨hw₀, (mem_puncturedLightConePos_iff.mp hpunc).2⟩
  have hX₁ : IsConformalLightConeImmersionOn X ω U₁ :=
    ⟨hU₁_open, hX.2.1.mono inter_subset_left, hX.2.2.1.mono inter_subset_left,
      fun w hw ↦ hX.2.2.2.1 w hw.1, fun w hw ↦ hX.2.2.2.2 w hw.1⟩
  have hpunc₁ : ∀ w ∈ U₁, X w ∈ puncturedLightConePos := fun w hw ↦
    mem_puncturedLightConePos_iff.mpr ⟨hX.2.2.2.1 w hw.1, hw.2⟩
  obtain ⟨_, _, hf_cd, hprop⟩ := chart_f_norm_and_perp hX₁ hpunc₁
  let f : ℂ → ℂ := fun w ↦ X w 0 1 / ((X w 1 1).re : ℂ)
  obtain ⟨_, _, ha_ne, hdir⟩ := hprop w₀ hw₀U₁
  have hfd_w₀ : DifferentiableAt ℝ f w₀ :=
    (hf_cd.differentiableOn (by norm_num)).differentiableAt (hU₁_open.mem_nhds hw₀U₁)
  have hfcd_w₀ : ContDiffAt ℝ 3 f w₀ := hf_cd.contDiffAt (hU₁_open.mem_nhds hw₀U₁)
  have hlin_f (v : ℂ) : fderiv ℝ f w₀ v = v.re • partialU f w₀ + v.im • partialV f w₀ := by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, partialU_def, partialV_def]
  rcases hdir with hdir | hdir
  · have ha : partialU f w₀ ≠ 0 := ha_ne
    change partialV f w₀ = Complex.I * partialU f w₀ at hdir
    let f' : ℂ ≃L[ℝ] ℂ := mulLeftRealCLE ha
    have hf' : HasFDerivAt f (f' : ℂ →L[ℝ] ℂ) w₀ := by
      convert hfd_w₀.hasFDerivAt using 1
      ext v
      rw [ContinuousLinearEquiv.coe_coe]
      dsimp [f', mulLeftRealCLE]
      rw [hlin_f v, hdir]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
    let e := hfcd_w₀.toOpenPartialHomeomorph f hf' (by norm_num)
    have hnhds : U₁ ∩ e.source ∈ 𝓝 w₀ :=
      (hU₁_open.inter e.open_source).mem_nhds
        ⟨hw₀U₁, hfcd_w₀.mem_toOpenPartialHomeomorph_source hf' (by norm_num)⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ_pos, hδ_sub.trans (inter_subset_left.trans inter_subset_left), ?_⟩
    intro w₁ hw₁ w₂ hw₂ hXw
    have he1 : w₁ ∈ e.source := (hδ_sub hw₁).2
    have he2 : w₂ ∈ e.source := (hδ_sub hw₂).2
    have hf12 : f w₁ = f w₂ := by simp only [f, hXw]
    exact e.injOn he1 he2 hf12
  · have ha : partialU f w₀ ≠ 0 := ha_ne
    change partialV f w₀ = -Complex.I * partialU f w₀ at hdir
    let f' : ℂ ≃L[ℝ] ℂ := mulStarLeftRealCLE ha
    have hf' : HasFDerivAt f (f' : ℂ →L[ℝ] ℂ) w₀ := by
      convert hfd_w₀.hasFDerivAt using 1
      ext v
      rw [ContinuousLinearEquiv.coe_coe]
      dsimp [f', mulStarLeftRealCLE]
      rw [hlin_f v, hdir]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] <;>
        ring
    let e := hfcd_w₀.toOpenPartialHomeomorph f hf' (by norm_num)
    have hnhds : U₁ ∩ e.source ∈ 𝓝 w₀ :=
      (hU₁_open.inter e.open_source).mem_nhds
        ⟨hw₀U₁, hfcd_w₀.mem_toOpenPartialHomeomorph_source hf' (by norm_num)⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ_pos, hδ_sub.trans (inter_subset_left.trans inter_subset_left), ?_⟩
    intro w₁ hw₁ w₂ hw₂ hXw
    have he1 : w₁ ∈ e.source := (hδ_sub hw₁).2
    have he2 : w₂ ∈ e.source := (hδ_sub hw₂).2
    have hf12 : f w₁ = f w₂ := by simp only [f, hXw]
    exact e.injOn he1 he2 hf12

private lemma chart_to_graph_oriented {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} {H : ℝ}
    (hS_sub : S ⊆ lightConePos) {τ : ℂ → ℝ} (hτ_pos : ∀ z : ℂ, 0 < τ z)
    (hrange : ∀ z : ℂ, horosphereGraph τ z ∈ S)
    (hinj : ∀ p ∈ S, ∀ q ∈ S,
      (hp : p ∈ lightConePos) → (hq : q ∈ lightConePos) →
        idealProj ⟨p, hp⟩ = idealProj ⟨q, hq⟩ → p = q)
    {U : Set ℂ} {w₀ : ℂ} {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ}
    {z₀ : ℂ} (hw₀ : w₀ ∈ U) (hXw₀ : X w₀ = horosphereGraph τ z₀)
    (hmaps : Set.MapsTo X U S) (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hcmc : IsCMCSurfaceOn X G ω H U)
    (hpunc : ∀ w ∈ U, X w ∈ puncturedLightConePos)
    (hdir₀ : partialV (fun w ↦ X w 0 1 / ((X w 1 1).re : ℂ)) w₀ =
      Complex.I * partialU (fun w ↦ X w 0 1 / ((X w 1 1).re : ℂ)) w₀) :
    ContDiffAt ℝ 3 τ z₀ ∧
      meanCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z₀ = H := by
  let t : ℂ → ℝ := fun w ↦ ((X w 1 1).re)⁻¹
  let f : ℂ → ℂ := fun w ↦ X w 0 1 / ((X w 1 1).re : ℂ)
  obtain ⟨hX_repr, ht_cd, hf_cd, hprop⟩ := chart_f_norm_and_perp hX hpunc
  obtain ⟨_, _, ha_ne, _⟩ := hprop w₀ hw₀
  have hfw₀ : f w₀ = z₀ := by
    dsimp only [f]
    rw [hXw₀, horosphereGraph_apply]
    simp only [Matrix.smul_apply, halfSpaceBase_zero_one, halfSpaceBase_one_one,
      Complex.real_smul, mul_one, Complex.ofReal_re]
    have hne : (((τ z₀)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (hτ_pos z₀).ne')
    calc (((τ z₀)⁻¹ : ℝ) : ℂ) * z₀ / (((τ z₀)⁻¹ : ℝ) : ℂ)
        = z₀ * (((τ z₀)⁻¹ : ℝ) : ℂ) / (((τ z₀)⁻¹ : ℝ) : ℂ) := by ring
      _ = z₀ := mul_div_cancel_right₀ z₀ hne
  have hfd_w₀ : DifferentiableAt ℝ f w₀ :=
    (hf_cd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hw₀)
  have hfcd_w₀ : ContDiffAt ℝ 3 f w₀ := hf_cd.contDiffAt (hX.1.mem_nhds hw₀)
  have hlin_f (v : ℂ) : fderiv ℝ f w₀ v = v.re • partialU f w₀ + v.im • partialV f w₀ := by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, partialU_def, partialV_def]
  let f' : ℂ ≃L[ℝ] ℂ := mulLeftRealCLE ha_ne
  have hf' : HasFDerivAt f (f' : ℂ →L[ℝ] ℂ) w₀ := by
    convert hfd_w₀.hasFDerivAt using 1
    ext v
    rw [ContinuousLinearEquiv.coe_coe]
    dsimp [f', mulLeftRealCLE]
    have hdir0' : partialV f w₀ = Complex.I * partialU f w₀ := hdir₀
    rw [hlin_f v, hdir0']
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
  let φ : ℂ → ℂ := hfcd_w₀.localInverse hf' (by norm_num)
  have hφ_cd3 : ContDiffAt ℝ 3 φ z₀ := by
    rw [← hfw₀]; exact hfcd_w₀.to_localInverse hf' (by norm_num)
  have hφ_z₀ : φ z₀ = w₀ := by
    rw [← hfw₀]; exact hfcd_w₀.localInverse_apply_image hf' (by norm_num)
  have hφ_right : ∀ᶠ z in 𝓝 z₀, f (φ z) = z := by
    rw [← hfw₀]; exact (hfcd_w₀.hasStrictFDerivAt hf' (by norm_num)).eventually_right_inverse
  have hφ_tend : Tendsto φ (𝓝 z₀) (𝓝 w₀) := by
    rw [← hfw₀]; exact (hfcd_w₀.hasStrictFDerivAt hf' (by norm_num)).localInverse_tendsto
  have hdir_ev : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ partialV f w = Complex.I * partialU f w := by
    have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) w₀ := hfcd_w₀.fderiv_right (m := 2) (by norm_num)
    have hpu_cont : ContinuousAt (partialU f) w₀ :=
      (hf1.continuousAt.clm_apply continuousAt_const)
    have hpv_cont : ContinuousAt (partialV f) w₀ :=
      (hf1.continuousAt.clm_apply continuousAt_const)
    have hneq : partialV f w₀ ≠ -Complex.I * partialU f w₀ := by
      rw [show partialV f w₀ = Complex.I * partialU f w₀ from hdir₀]; intro h
      have h1 : (2 * Complex.I) * partialU f w₀ = 0 := by linear_combination h
      rcases mul_eq_zero.mp h1 with h2i | hu0
      · have : (2 * Complex.I).im = 0 := congrArg Complex.im h2i
        simp at this
      · exact ha_ne hu0
    have hne_ev : ∀ᶠ w in 𝓝 w₀, partialV f w ≠ -Complex.I * partialU f w := by
      have hc_ne : partialV f w₀ - (-Complex.I * partialU f w₀) ≠ 0 := sub_ne_zero.mpr hneq
      filter_upwards [(hpv_cont.sub (continuousAt_const.mul hpu_cont)).eventually_ne hc_ne] with
        w hw
      exact sub_ne_zero.mp hw
    filter_upwards [hX.1.mem_nhds hw₀, hne_ev] with w hwU hwne
    refine ⟨hwU, ?_⟩
    rcases (hprop w hwU).2.2.2 with h1 | h2
    · exact h1
    · exact absurd h2 hwne
  have hφ_ev : ∀ᶠ z in 𝓝 z₀, φ z ∈ U ∧ partialV f (φ z) = Complex.I * partialU f (φ z) ∧
      f (φ z) = z := by
    filter_upwards [hφ_tend.eventually hdir_ev, hφ_right] with z h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hτ_eq_ev : τ =ᶠ[𝓝 z₀] (t ∘ φ) := by
    filter_upwards [hφ_ev] with z ⟨hφU, _, hfz⟩
    have hX_mem : X (φ z) ∈ S := hmaps hφU
    have hX_eq : X (φ z) = halfSpaceMapC z (t (φ z)) := by
      have h1 := (hX_repr (φ z) hφU).2
      dsimp only at h1
      dsimp only [f] at hfz
      rw [hfz, halfSpaceMap_def, show (z.re : ℂ) + Complex.I * (z.im : ℂ) = z from by
        rw [mul_comm Complex.I]; exact Complex.re_add_im z] at h1
      exact h1
    have hproj : idealProj ⟨X (φ z), hS_sub hX_mem⟩ =
        idealProj ⟨horosphereGraph τ z, hS_sub (hrange z)⟩ := by
      rw [idealProj_eq_iff]
      refine ⟨(t (φ z))⁻¹ * τ z, mul_pos (inv_pos.mpr (hX_repr (φ z) hφU).1) (hτ_pos z), ?_⟩
      calc X (φ z) = halfSpaceMapC z (t (φ z)) := hX_eq
        _ = ((t (φ z))⁻¹ : ℝ) • halfSpaceBase z := halfSpaceMapC_def z _
        _ = ((t (φ z))⁻¹ * τ z) • ((τ z)⁻¹ • halfSpaceBase z) := by
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hτ_pos z).ne', mul_one]
        _ = ((t (φ z))⁻¹ * τ z) • horosphereGraph τ z := by rw [← horosphereGraph_apply]
    have hX_g := hinj _ hX_mem _ (hrange z) (hS_sub hX_mem) (hS_sub (hrange z)) hproj
    have h11 := congrArg Complex.re (congrFun (congrFun hX_g 1) 1)
    rw [hX_eq, halfSpaceMapC_def, horosphereGraph_apply] at h11
    simp only [Matrix.smul_apply, halfSpaceBase_one_one, Complex.real_smul, mul_one,
      Complex.ofReal_re] at h11
    exact (inv_inj.mp h11).symm
  have hτ_cd_z₀ : ContDiffAt ℝ 3 τ z₀ :=
    ((ht_cd.contDiffAt (hX.1.mem_nhds (hφ_z₀ ▸ hw₀))).comp z₀ hφ_cd3).congr_of_eventuallyEq
      hτ_eq_ev
  refine ⟨hτ_cd_z₀, ?_⟩
  have hτ_ev3 : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 3 τ z ∧ φ z ∈ U ∧
      partialV f (φ z) = Complex.I * partialU f (φ z) ∧ f (φ z) = z ∧ τ z = t (φ z) := by
    filter_upwards [hτ_cd_z₀.eventually (by norm_num), hφ_ev, hτ_eq_ev] with z h1 h2 h3
    exact ⟨h1, h2.1, h2.2.1, h2.2.2, h3⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hτ_ev3
  let B₀ : Set ℂ := ball z₀ r₀
  have hB₀_open : IsOpen B₀ := isOpen_ball
  have hz₀_B₀ : z₀ ∈ B₀ := mem_ball_self hr₀_pos
  have hτ_cd_B₀ : ContDiffOn ℝ 3 τ B₀ := fun z hz ↦ (hr₀_sub hz).1.contDiffWithinAt
  have hτ_B₀ : IsHorosphereGraphOn τ B₀ :=
    isHorosphereGraphOn_iff.mpr ⟨hB₀_open, hτ_cd_B₀.of_le (by norm_num), fun z _ ↦ hτ_pos z⟩
  have hY_conf : IsConformalLightConeImmersionOn (horosphereGraph τ)
      (fun w ↦ -Real.log (τ w)) B₀ :=
    isConformalLightConeImmersionOn_horosphereGraph hB₀_open hτ_cd_B₀
      fun z _ ↦ hτ_pos z
  have hY_G : IsLightlikeGaussMapOn (horosphereGraph τ) (graphGaussMap τ) B₀ :=
    isLightlikeGaussMapOn_graphGaussMap hτ_B₀
  have hφ_cd2 : ContDiffAt ℝ 2 φ z₀ := hφ_cd3.of_le (by norm_num)
  have hφ_ev_cd2 : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 φ z := hφ_cd2.eventually (by norm_num)
  rcases _root_.eventually_nhds_iff.mp hφ_right with ⟨W₀, hW₀, hW₀o, hz₀W₀⟩
  have hφ_hol : ∀ᶠ z in 𝓝 z₀, derivZbar φ z = 0 := by
    filter_upwards [hφ_ev, hφ_ev_cd2, hW₀o.eventually_mem hz₀W₀] with z hz hcd2 hzW₀
    have hφU : φ z ∈ U := hz.1
    have hdir_z : partialV f (φ z) = Complex.I * partialU f (φ z) := hz.2.1
    have hf_d_φz : DifferentiableAt ℝ f (φ z) :=
      (hf_cd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hφU)
    have hφ_dz : DifferentiableAt ℝ φ z := hcd2.differentiableAt (by norm_num)
    have hid_ev : (f ∘ φ) =ᶠ[𝓝 z] (fun x ↦ x) :=
      Filter.Eventually.mono (hW₀o.mem_nhds hzW₀) fun w hw ↦ hW₀ w hw
    have hcomp_fd : (fderiv ℝ f (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := (hf_d_φz.hasFDerivAt.comp z hφ_dz.hasFDerivAt).fderiv
      rw [hid_ev.fderiv_eq (𝕜 := ℝ), fderiv_fun_id] at h1
      exact h1.symm
    have hdir_z' := hdir_z
    rw [partialV_def, partialU_def] at hdir_z'
    have hlin_fz (v : ℂ) : fderiv ℝ f (φ z) v = partialU f (φ z) * v := by
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, hdir_z', partialU_def f (φ z)]
      conv_rhs => rw [hv]
      simp only [Complex.real_smul]; ring
    have ha_z_ne : partialU f (φ z) ≠ 0 := (hprop (φ z) hφU).2.2.1
    have h1_eq : partialU f (φ z) * partialU φ z = 1 := by
      have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hcomp_fd
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hlin_fz] at h
      rw [partialU_def]
      exact h
    have hI_eq : partialU f (φ z) * partialV φ z = Complex.I := by
      have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hcomp_fd
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hlin_fz] at h
      rw [partialV_def]
      exact h
    have hpV_eq : partialV φ z = Complex.I * partialU φ z := by
      apply mul_left_cancel₀ ha_z_ne
      calc partialU f (φ z) * partialV φ z = Complex.I := hI_eq
        _ = Complex.I * (partialU f (φ z) * partialU φ z) := by rw [h1_eq, mul_one]
        _ = partialU f (φ z) * (Complex.I * partialU φ z) := by ring
    rw [derivZbar_eq_partialU_add_partialV, hpV_eq, smul_eq_mul, smul_eq_mul]
    calc (2 : ℂ)⁻¹ * (partialU φ z + Complex.I * (Complex.I * partialU φ z))
        = (2 : ℂ)⁻¹ * ((1 + Complex.I * Complex.I) * partialU φ z) := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  have hφ_z_ne : derivZ φ z₀ ≠ 0 := by
    have hf_d_w₀ : DifferentiableAt ℝ f w₀ := hfd_w₀
    have hφ_dz₀ : DifferentiableAt ℝ φ z₀ := hφ_cd2.differentiableAt (by norm_num)
    have hid_ev₀ : (f ∘ φ) =ᶠ[𝓝 z₀] (fun x ↦ x) := hφ_right
    have hcomp_fd : (fderiv ℝ f (φ z₀)).comp (fderiv ℝ φ z₀) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← hφ_z₀] at hf_d_w₀
      have h1 := (hf_d_w₀.hasFDerivAt.comp z₀ hφ_dz₀.hasFDerivAt).fderiv
      rw [hid_ev₀.fderiv_eq (𝕜 := ℝ), fderiv_fun_id] at h1
      exact h1.symm
    have hdir₀' : partialV f w₀ = Complex.I * partialU f w₀ := hdir₀
    rw [partialV_def, partialU_def] at hdir₀'
    have hlin_fz (v : ℂ) : fderiv ℝ f (φ z₀) v = partialU f w₀ * v := by
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hv]
      rw [hφ_z₀, map_add, map_smul, map_smul, hdir₀', partialU_def f w₀]
      conv_rhs => rw [hv]
      simp only [Complex.real_smul]; ring
    have h1_eq : partialU f w₀ * partialU φ z₀ = 1 := by
      have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hcomp_fd
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hlin_fz] at h
      rw [partialU_def]
      exact h
    have hpU_eq : partialU φ z₀ = derivZ φ z₀ := by
      rw [partialU_eq_derivZ_add_derivZbar, hφ_hol.self_of_nhds, add_zero]
    rw [hpU_eq] at h1_eq
    exact right_ne_zero_of_mul_eq_one h1_eq
  have hYX : horosphereGraph τ =ᶠ[𝓝 z₀] X ∘ φ := by
    filter_upwards [hτ_ev3] with z hz
    obtain ⟨_, hφU, _, hfz, hτt⟩ := hz
    have h1 := (hX_repr (φ z) hφU).2
    dsimp only at h1
    dsimp only [f] at hfz
    dsimp only [t] at hτt
    rw [hfz, halfSpaceMap_def, show (z.re : ℂ) + Complex.I * (z.im : ℂ) = z from by
      rw [mul_comm Complex.I]; exact Complex.re_add_im z, ← hτt, ← horosphereGraph_def] at h1
    exact h1.symm
  have hcurv := (meanCurvature_and_gaussianCurvature_comp_holo hX hG hY_conf hY_G hz₀_B₀
    (hφ_z₀.symm ▸ hw₀) hφ_cd2 hφ_hol hφ_z_ne hYX).1
  rw [hcurv, hφ_z₀]
  exact hcmc w₀ hw₀

lemma chart_to_graph_local_cmc {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} {H : ℝ}
    (hS : IsSpacelikeCMCSurface S H) {τ : ℂ → ℝ} (hτ_pos : ∀ z : ℂ, 0 < τ z)
    (hrange : ∀ z : ℂ, horosphereGraph τ z ∈ S)
    (hinj : ∀ p ∈ S, ∀ q ∈ S,
      (hp : p ∈ lightConePos) → (hq : q ∈ lightConePos) →
        idealProj ⟨p, hp⟩ = idealProj ⟨q, hq⟩ → p = q)
    (z₀ : ℂ) :
    ContDiffAt ℝ 3 τ z₀ ∧
      meanCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z₀ = H := by
  obtain ⟨U, w₀, X, G, ω, hw₀, hXw₀, hmaps, _, hX, hG, hcmc⟩ :=
    hS.2 (horosphereGraph τ z₀) (hrange z₀)
  let U₁ : Set ℂ := { w | w ∈ U ∧ 0 < (X w 1 1).re }
  have h11_cont : ContinuousOn (fun w ↦ (X w 1 1).re) U :=
    Complex.continuous_re.comp_continuousOn ((continuous_apply 1).comp_continuousOn
      ((continuous_apply 1).comp_continuousOn hX.2.1.continuousOn))
  have hU₁_open : IsOpen U₁ := h11_cont.isOpen_inter_preimage hX.1 isOpen_Ioi
  have hw₀U₁ : w₀ ∈ U₁ := by
    refine ⟨hw₀, ?_⟩
    rw [hXw₀, horosphereGraph_apply]
    simp [Complex.real_smul, hτ_pos z₀]
  have hU₁U : U₁ ⊆ U := fun _ hw ↦ hw.1
  have hX₁ : IsConformalLightConeImmersionOn X ω U₁ :=
    ⟨hU₁_open, hX.2.1.mono hU₁U, hX.2.2.1.mono hU₁U, fun w hw ↦ hX.2.2.2.1 w hw.1,
      fun w hw ↦ hX.2.2.2.2 w hw.1⟩
  have hG₁ : IsLightlikeGaussMapOn X G U₁ := fun w hw ↦ hG w hw.1
  have hcmc₁ : IsCMCSurfaceOn X G ω H U₁ := fun w hw ↦ hcmc w hw.1
  have hpunc₁ : ∀ w ∈ U₁, X w ∈ puncturedLightConePos := fun w hw ↦
    mem_puncturedLightConePos_iff.mpr ⟨hX.2.2.2.1 w hw.1, hw.2⟩
  obtain ⟨_, _, _, hprop⟩ := chart_f_norm_and_perp hX₁ hpunc₁
  rcases (hprop w₀ hw₀U₁).2.2.2 with hdir | hdir
  · exact chart_to_graph_oriented hS.1 hτ_pos hrange hinj hw₀U₁ hXw₀ (hmaps.mono hU₁U Subset.rfl)
      hX₁ hG₁ hcmc₁ hpunc₁ hdir
  · let X' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ X (star w)
    let G' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ G (star w)
    let ω' : ℂ → ℝ := fun w ↦ ω (star w)
    let U₁' : Set ℂ := star ⁻¹' U₁
    let w₀' : ℂ := star w₀
    have hw₀' : w₀' ∈ U₁' := by simp [U₁', w₀', hw₀U₁]
    have hX'w₀ : X' w₀' = horosphereGraph τ z₀ := by simp [X', w₀', hXw₀]
    have hX' : IsConformalLightConeImmersionOn X' ω' U₁' :=
      isConformalLightConeImmersionOn_comp_star hX₁
    have hG' : IsLightlikeGaussMapOn X' G' U₁' := isLightlikeGaussMapOn_comp_star hG₁
    have hcmc' : IsCMCSurfaceOn X' G' ω' H U₁' := fun w hw ↦ by
      change meanCurvature (fun y ↦ X (star y)) (fun y ↦ G (star y)) (fun y ↦ ω (star y)) w = H
      rw [meanCurvature_comp_star hX₁ hw]
      exact hcmc₁ (star w) hw
    have hpunc' : ∀ w ∈ U₁', X' w ∈ puncturedLightConePos := fun w hw ↦ hpunc₁ (star w) hw
    have hdir' : partialV (fun w ↦ X' w 0 1 / ((X' w 1 1).re : ℂ)) w₀' =
        Complex.I * partialU (fun w ↦ X' w 0 1 / ((X' w 1 1).re : ℂ)) w₀' := by
      have hf_eq : (fun w ↦ X' w 0 1 / ((X' w 1 1).re : ℂ)) =
          fun w ↦ (fun y ↦ X y 0 1 / ((X y 1 1).re : ℂ)) (star w) := rfl
      have h1 := partialV_comp_star (fun y ↦ X y 0 1 / ((X y 1 1).re : ℂ)) w₀'
      have h2 := partialU_comp_star (fun y ↦ X y 0 1 / ((X y 1 1).re : ℂ)) w₀'
      rw [hf_eq, h1, h2]
      have hst : star w₀' = w₀ := star_star w₀
      rw [hst, hdir]; ring
    exact chart_to_graph_oriented hS.1 hτ_pos hrange hinj hw₀' hX'w₀
      (fun w hw ↦ hmaps (hU₁U hw)) hX' hG' hcmc' hpunc' hdir'

end ChartToGraph

end Papers.arxiv_2603_17727
