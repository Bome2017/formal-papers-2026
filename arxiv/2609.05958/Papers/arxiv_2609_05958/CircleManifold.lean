/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Papers.arxiv_2609_05958.CircleBracket
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Classification of Closed One-Manifolds and Diffeomorphism Transport of Lie Brackets

Formalization of the diffeomorphism classification of closed connected smooth one-manifolds
(`M ≃ₘ^∞ AddCircle L`) and pullback transport of Lie brackets from Section 1 of
`main.tex` (Zeyu Zeng, *Single Lie Brackets on Closed Manifolds*,
lines 43–51 `\label{thm:main}` and lines 79–117).

## Main declarations

* `Manifold.exists_diffeomorph_addCircle_of_finrank_eq_one` and
  `Manifold.nonempty_diffeomorph_addCircle_of_finrank_eq_one`: every closed connected smooth
  one-manifold is smoothly diffeomorphic to `AddCircle L`.
* `VectorField.mlieBracket_mpullback_diffeomorph` and
  `VectorField.mpullback_diffeomorph_mpullback_symm`: pullback of Lie brackets and round-trip
  pullback along smooth diffeomorphisms.
* `Manifold.exists_mlieBracket_eq_of_finrank_eq_one`: every smooth vector field on a closed
  connected smooth one-manifold is a single Lie bracket.

## Source correspondence

* `main.tex`, Section 1, lines 43–51 (`\label{thm:main}`) and
  lines 79–117 (one-dimensional case on `ℝ / Lℤ`).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace Manifold

private lemma unitVec_eq_or_eq_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hdim : Module.finrank ℝ F = 1) {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    v = u ∨ v = -u := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hdim
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hspan : Submodule.span ℝ {u} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hu0, hdim]
  have hmem : v ∈ Submodule.span ℝ {u} := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : |c| = 1 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
    exact hv
  rcases abs_eq zero_le_one |>.mp hc with rfl | rfl
  · exact Or.inl (one_smul ℝ u)
  · exact Or.inr (neg_one_smul ℝ u)

private lemma isLocalDiffeomorph_proj_sphereBundle
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hdim : Module.finrank ℝ E = 1) :
    let := TauCeti.sphereBundleChartedSpace (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
      contMDiff_const (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) (fun _ ↦ zero_lt_one)
    IsLocalDiffeomorph (𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - 1) → ℝ)) I ∞
      (fun p : {p : TangentBundle I M // ‖p.2‖ = 1} ↦ p.1.proj) := by
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  let := TauCeti.sphereBundleChartedSpace (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  have := TauCeti.isManifold_sphereBundle (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  have hemb := TauCeti.isSmoothEmbedding_coe_sphereBundle (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - 1) → ℝ)
  have hπcont : ContMDiff J I ∞
      (fun p : {p : TangentBundle I M // ‖p.2‖ = 1} ↦ p.1.proj) :=
    (Bundle.contMDiff_proj (IB := I) (F := E) (TangentSpace I : M → Type _)).comp
      hemb.contMDiff
  have hdimJ : Module.finrank ℝ (Fin (Module.finrank ℝ (E × E) - 1) → ℝ) =
      Module.finrank ℝ E := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, hdim]
  refine fun p ↦ TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hπcont.contMDiffOn
    isOpen_univ (Set.mem_univ p) BoundarylessManifold.isInteriorPoint h1le ?_ hdimJ
  intro v₁ v₂ hv
  have hlin : mfderiv J I (fun q : {q : TangentBundle I M // ‖q.2‖ = 1} ↦ q.1.proj) p
      (v₁ - v₂) = 0 := by
    rw [map_sub, hv, sub_self]
  suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
  set v := v₁ - v₂
  set w : TangentSpace (I.prod 𝓘(ℝ, E)) p.1 :=
    mfderiv J (I.prod 𝓘(ℝ, E))
      (Subtype.val : {q : TangentBundle I M // ‖q.2‖ = 1} → TangentBundle I M) p v
  have hcomp : mfderiv (I.prod 𝓘(ℝ, E)) I (Bundle.TotalSpace.proj : TangentBundle I M → M)
      p.1 w = 0 := by
    have h1 := mfderiv_comp p
      ((Bundle.contMDiff_proj (IB := I) (F := E) (n := ∞)
        (TangentSpace I : M → Type _)).mdifferentiable (by simp) p.1)
      (hemb.contMDiff.mdifferentiable (by simp) p)
    have h2 := DFunLike.congr_fun h1 v
    change mfderiv J I (fun q : {q : TangentBundle I M // ‖q.2‖ = 1} ↦ q.1.proj) p v =
      mfderiv (I.prod 𝓘(ℝ, E)) I TotalSpace.proj p.1 w at h2
    rw [← h2, hlin]
  rw [Bundle.mfderiv_proj] at hcomp
  have hw1 : w.1 = 0 := hcomp
  let w₂ : TangentSpace I p.1.proj := tangentSpaceCastModel I p.1.proj |>.symm w.2
  have hdimT : Module.finrank ℝ (TangentSpace I p.1.proj) = 1 := hdim
  have hw2 : w₂ = 0 := by
    by_contra hw2_ne
    have hspan : Submodule.span ℝ {p.1.2} = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hp0 : p.1.2 ≠ 0 := by
        intro h
        have hnorm := p.2
        rw [h, norm_zero] at hnorm
        exact zero_ne_one hnorm
      rw [finrank_span_singleton hp0, hdimT]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_top : w₂ ∈ Submodule.span ℝ {p.1.2})
    have hc_ne : c ≠ 0 := by
      rintro rfl
      exact hw2_ne (hc.symm.trans (zero_smul ℝ p.1.2))
    let γ₀ : ℝ → TangentBundle I M := fun r ↦ TotalSpace.mk' E p.1.proj (r • p.1.2)
    have hγ₀_1 : γ₀ 1 = p.1 := by simp [γ₀]
    have hcurve : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) γ₀ 1
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((0 : E), (trivializationAt E (TangentSpace I) p.1.proj p.1).2)) := by
      have hc0 := Bundle.TotalSpace.hasMFDerivAt_smul_curve (𝕜 := ℝ) (F := E) (IB := I) p.1
        (hasDerivAt_id (1 : ℝ))
      simpa only [id_eq, one_smul] using hc0
    have htriv : (trivializationAt E (TangentSpace I) p.1.proj p.1).2 =
        tangentSpaceCastModel I p.1.proj p.1.2 := by
      have hlin := TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self
        (𝕜 := ℝ) (I := I) p.1.proj p.1.2
      have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1.proj
      have happ := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (trivializationAt E (TangentSpace I) p.1.proj) hmem p.1.2
      exact happ.symm.trans hlin
    have hw_eq : c • (((1 : ℝ →L[ℝ] ℝ).smulRight
        ((0 : E), (trivializationAt E (TangentSpace I) p.1.proj p.1).2)) 1) = w := by
      rw [htriv]
      have hw2_eq : w.2 = c • tangentSpaceCastModel I p.1.proj p.1.2 := by
        have h1 := congrArg (tangentSpaceCastModel I p.1.proj) hc.symm
        simpa [w₂] using h1
      ext
      · simp [hw1]
      · simp [hw2_eq]
    let f : TangentBundle I M → ℝ := TauCeti.sphereBundleEquation (fun _ : M ↦ (1 : ℝ))
    have hf_diff : MDifferentiableAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) f p.1 :=
      ((TauCeti.contMDiff_sphereBundleEquation (I := I) (F := E) (n := ∞)
        (V := (TangentSpace I : M → Type _)) contMDiff_const).mdifferentiable (by simp)) p.1
    have hfc_zero : f ∘ (Subtype.val : {q : TangentBundle I M // ‖q.2‖ = 1} → TangentBundle I M) =
        fun _ ↦ (0 : ℝ) := by
      funext q
      exact (TauCeti.sphereBundleEquation_eq_zero_iff (fun _ : M ↦ (1 : ℝ)) q.1 zero_le_one).mpr
        q.2
    have hfw : mvfderiv (I.prod 𝓘(ℝ, E)) f p.1 w = 0 := by
      have h1 := mfderiv_comp p hf_diff (hemb.contMDiff.mdifferentiable (by simp) p)
      have h2 := DFunLike.congr_fun h1 v
      rw [hfc_zero, mfderiv_const, zero_apply] at h2
      exact h2.symm
    have hfg : f ∘ γ₀ = fun r : ℝ ↦ r ^ 2 - 1 := by
      funext r
      simp [f, γ₀, norm_smul, p.2, mul_one, Real.norm_eq_abs, sq_abs]
    have hd : HasDerivAt (f ∘ γ₀) 2 1 := by
      rw [hfg]
      simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).sub_const (1 : ℝ)
    have hf_γ₀ : MDifferentiableAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) f (γ₀ 1) := hγ₀_1.symm ▸ hf_diff
    have hchain := mvfderiv_comp_apply (I := I.prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (1 : ℝ)
      hf_γ₀ hcurve.mdifferentiableAt ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1)
    rw [mvfderiv_eq_fderiv, hd.hasFDerivAt.fderiv, hcurve.mfderiv] at hchain
    have hlhs : ((ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).toContinuousLinearMap)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1) : ℝ) = 2 := by
      simp [NormedSpace.fromTangentSpace, tangentSpaceCastModel]
    have hrhs : c * mvfderiv (I.prod 𝓘(ℝ, E)) f (γ₀ 1)
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          ((0 : E), (trivializationAt E (TangentSpace I) p.1.proj p.1).2))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1)) = 0 := by
      let u1 : TangentSpace (I.prod 𝓘(ℝ, E)) (γ₀ 1) :=
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((0 : E), (trivializationAt E (TangentSpace I) p.1.proj p.1).2))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1)
      let up : TangentSpace (I.prod 𝓘(ℝ, E)) p.1 :=
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((0 : E), (trivializationAt E (TangentSpace I) p.1.proj p.1).2)) 1
      have hpt : mvfderiv (I.prod 𝓘(ℝ, E)) f (γ₀ 1) u1 =
          mvfderiv (I.prod 𝓘(ℝ, E)) f p.1 up := by
        have hcongr := DFunLike.congr_fun
          (mfderiv_congr_point (I := I.prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (f := f) hγ₀_1)
          (up : E × E)
        exact hcongr
      change c * mvfderiv (I.prod 𝓘(ℝ, E)) f (γ₀ 1) u1 = 0
      rw [hpt, ← smul_eq_mul, ← map_smul]
      have hcup : c • up = w := hw_eq
      rw [hcup, hfw]
    have hchain' : (2 : ℝ) = mvfderiv (I.prod 𝓘(ℝ, E)) f (γ₀ 1)
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          ((0 : E), (trivializationAt E (TangentSpace I) p.1.proj p.1).2))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1)) :=
      hlhs.symm.trans hchain
    rw [← hchain', mul_two] at hrhs
    exact hc_ne (by linarith)
  have hw0 : w = 0 := Prod.ext hw1 (congrArg (tangentSpaceCastModel I p.1.proj) hw2)
  exact (hemb.isImmersion.isDiffImmersionAt (by simp) p).mfderiv_injective
    (hw0.trans (map_zero _).symm)

private lemma exists_addCircle_diffeomorph_timeVectorField
    {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
    [TopologicalSpace C] [ChartedSpace H C] [IsManifold J ∞ C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hdim : Module.finrank ℝ E = 1)
    {V : (x : C) → TangentSpace J x}
    (hV : ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle J C)))
    (hVne : ∀ x : C, V x ≠ 0) :
    ∃ (L₀ : ℝ) (_ : Fact (0 < L₀)) (ψ : AddCircle L₀ ≃ₘ^∞⟮𝓘(ℝ), J⟯ C),
      ∀ x : AddCircle L₀, mfderiv 𝓘(ℝ) J ψ x (AddCircle.timeVectorField L₀ x) = V (ψ x) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hV1 : ContMDiff J J.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle J C)) :=
    hV.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcomplete : TauCeti.IsCompleteVectorField V :=
    TauCeti.isCompleteVectorField_of_compactSpace hV1
  let φ := TauCeti.globalFlow V hV1 hcomplete
  have hflow_cont : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × C ↦ φ p.1 p.2) :=
    TauCeti.contMDiff_globalFlow_uncurry hcomplete (n := ⊤) (by simp) hV
  have horbit_loc : ∀ y : C, IsLocalDiffeomorph 𝓘(ℝ) J ∞ (fun t : ℝ ↦ φ t y) := by
    intro y t
    have hcurve : ContMDiff 𝓘(ℝ) J ∞ (fun s : ℝ ↦ φ s y) :=
      hflow_cont.comp (contMDiff_id.prodMk contMDiff_const)
    have hder : HasMFDerivAt 𝓘(ℝ) J (fun s : ℝ ↦ φ s y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ t y))) :=
      TauCeti.isMIntegralCurve_globalFlow hV1 hcomplete y t
    have hinj : Function.Injective (mfderiv 𝓘(ℝ) J (fun s : ℝ ↦ φ s y) t) := by
      rw [hder.mfderiv]
      intro a b hab
      let a' : ℝ := a
      let b' : ℝ := b
      change a' • V (φ t y) = b' • V (φ t y) at hab
      exact smul_left_injective ℝ (hVne (φ t y)) hab
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hcurve.contMDiffOn
      isOpen_univ (Set.mem_univ t) BoundarylessManifold.isInteriorPoint
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) hinj (by rw [Module.finrank_self, hdim])
  let c₀ : C := Classical.arbitrary C
  let γ : ℝ → C := fun t ↦ φ t c₀
  have hγ_loc : IsLocalDiffeomorph 𝓘(ℝ) J ∞ γ := horbit_loc c₀
  have hγ_surj : Function.Surjective γ := by
    have hUopen : IsOpen (Set.range γ) := hγ_loc.isOpen_range
    have hUcopen : IsOpen (Set.range γ)ᶜ := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      refine Filter.mem_of_superset ((horbit_loc y).isOpen_range.mem_nhds
        ⟨0, Flow.map_zero_apply φ y⟩) ?_
      rintro z ⟨t, rfl⟩ hz
      obtain ⟨s, hs⟩ := hz
      apply hy
      refine ⟨s - t, ?_⟩
      change φ s c₀ = φ t y at hs
      change φ (s - t) c₀ = y
      calc φ (s - t) c₀ = φ (-t + s) c₀ := by ring_nf
        _ = φ (-t) (φ s c₀) := Flow.map_add φ (-t) s c₀
        _ = φ (-t) (φ t y) := by rw [hs]
        _ = φ (-t + t) y := (Flow.map_add φ (-t) t y).symm
        _ = y := by simp
    have hUclopen : IsClopen (Set.range γ) := ⟨isOpen_compl_iff.mp hUcopen, hUopen⟩
    have hUeq : Set.range γ = Set.univ :=
      hUclopen.eq_univ ⟨c₀, 0, Flow.map_zero_apply φ c₀⟩
    exact Set.range_eq_univ.mp hUeq
  have hγ_not_inj : ¬ Function.Injective γ := by
    intro hinj
    let d : ℝ ≃ₘ^∞⟮𝓘(ℝ), J⟯ C := hγ_loc.diffeomorphOfBijective ⟨hinj, hγ_surj⟩
    have : CompactSpace ℝ := d.toHomeomorph.symm.compactSpace
    exact not_compactSpace_iff.mpr inferInstance this
  let Λ : AddSubgroup ℝ :=
    { carrier := {t : ℝ | φ t c₀ = c₀}
      zero_mem' := by simp [φ]
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Flow.map_add, hb, ha]
      neg_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc φ (-a) c₀ = φ (-a) (φ a c₀) := by rw [ha]
          _ = φ (-a + a) c₀ := (Flow.map_add φ (-a) a c₀).symm
          _ = c₀ := by simp }
  have hΛ_not_dense : ¬ Dense (Λ : Set ℝ) := by
    obtain ⟨U, hU, hinjU⟩ := (hγ_loc 0).exists_mem_nhds_injOn
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    intro hdense
    obtain ⟨t, htΛ, htball⟩ := hdense.exists_mem_open (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) ε))
      ⟨ε / 2, half_pos hε, by linarith⟩
    have ht0 : t ≠ 0 := htball.1.ne'
    have htb : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htball.1]
      exact htball.2
    have h0b : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
    exact ht0 (hinjU (hball htb) (hball h0b) (htΛ.trans (Flow.map_zero_apply φ c₀).symm))
  have hΛ_cyc : IsAddCyclic Λ := AddSubgroup.dense_or_isCyclic Λ |>.resolve_left hΛ_not_dense
  obtain ⟨L₁, hL₁⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq Λ).mp hΛ_cyc
  have hL₁_ne : L₁ ≠ 0 := by
    rintro rfl
    rw [AddSubgroup.zmultiples_zero_eq_bot] at hL₁
    apply hγ_not_inj
    intro t₁ t₂ ht
    change φ t₁ c₀ = φ t₂ c₀ at ht
    have hsub : t₁ - t₂ ∈ Λ := by
      change φ (t₁ - t₂) c₀ = c₀
      calc φ (t₁ - t₂) c₀ = φ (-t₂ + t₁) c₀ := by ring_nf
        _ = φ (-t₂) (φ t₁ c₀) := Flow.map_add φ (-t₂) t₁ c₀
        _ = φ (-t₂) (φ t₂ c₀) := by rw [ht]
        _ = φ (-t₂ + t₂) c₀ := (Flow.map_add φ (-t₂) t₂ c₀).symm
        _ = c₀ := by simp
    rw [← hL₁] at hsub
    exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hsub)
  let L₀ : ℝ := |L₁|
  have hL₀pos : Fact (0 < L₀) := ⟨abs_pos.mpr hL₁_ne⟩
  have hΛ_eq : Λ = AddSubgroup.zmultiples L₀ := by
    rcases abs_cases L₁ with ⟨h1, _⟩ | ⟨h1, _⟩
    · simpa [L₀, h1] using hL₁.symm
    · simpa [L₀, h1, AddSubgroup.zmultiples_neg] using hL₁.symm
  have hγ_per : Function.Periodic γ L₀ := fun t ↦ by
    have hmem : L₀ ∈ Λ := hΛ_eq ▸ AddSubgroup.mem_zmultiples L₀
    change φ (t + L₀) c₀ = φ t c₀
    rw [Flow.map_add, (hmem : φ L₀ c₀ = c₀)]
  let ψ₀ : AddCircle L₀ → C := hγ_per.lift
  have hψ₀_comp : ψ₀ ∘ ((↑) : ℝ → AddCircle L₀) = γ := funext hγ_per.lift_coe
  have hψ₀_surj : Function.Surjective ψ₀ := fun y ↦ by
    obtain ⟨t, rfl⟩ := hγ_surj y
    exact ⟨t, hγ_per.lift_coe t⟩
  have hψ₀_inj : Function.Injective ψ₀ := by
    intro x₁ x₂ hx
    obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
    obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
    dsimp only [ψ₀] at hx
    rw [hγ_per.lift_coe, hγ_per.lift_coe] at hx
    have hmem : t₁ - t₂ ∈ Λ := by
      change φ t₁ c₀ = φ t₂ c₀ at hx
      change φ (t₁ - t₂) c₀ = c₀
      calc φ (t₁ - t₂) c₀ = φ (-t₂ + t₁) c₀ := by ring_nf
        _ = φ (-t₂) (φ t₁ c₀) := Flow.map_add φ (-t₂) t₁ c₀
        _ = φ (-t₂) (φ t₂ c₀) := by rw [hx]
        _ = φ (-t₂ + t₂) c₀ := (Flow.map_add φ (-t₂) t₂ c₀).symm
        _ = c₀ := by simp
    rw [hΛ_eq, AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
      ⟨-k, by rw [neg_smul, hk]; abel⟩)
  have hψ₀_loc : IsLocalDiffeomorph 𝓘(ℝ) J ∞ ψ₀ := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ) J ∞ (ψ₀ ∘ ((↑) : ℝ → AddCircle L₀)) t := by
      rw [hψ₀_comp]
      exact hγ_loc t
    exact hcomp.of_comp_right (AddCircle.isLocalDiffeomorph_coe L₀ ∞ t)
  let ψ : AddCircle L₀ ≃ₘ^∞⟮𝓘(ℝ), J⟯ C := hψ₀_loc.diffeomorphOfBijective ⟨hψ₀_inj, hψ₀_surj⟩
  refine ⟨L₀, hL₀pos, ψ, fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hψ_coe : (ψ : AddCircle L₀ → C) = ψ₀ := IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hder_γ : HasMFDerivAt 𝓘(ℝ) J γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) :=
    TauCeti.isMIntegralCurve_globalFlow hV1 hcomplete c₀ t
  have hcomp_der := DFunLike.congr_fun
    (mfderiv_comp t (ψ.mdifferentiable (by simp) (t : AddCircle L₀))
      (AddCircle.hasMFDerivAt_coe L₀ t).mdifferentiableAt) (1 : ℝ)
  change (mfderiv 𝓘(ℝ) J (⇑ψ ∘ ((↑) : ℝ → AddCircle L₀)) t) (1 : ℝ) =
    (mfderiv 𝓘(ℝ) J ψ (t : AddCircle L₀))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle L₀) t (1 : ℝ)) at hcomp_der
  have hcoe_eq : (⇑ψ ∘ ((↑) : ℝ → AddCircle L₀)) = γ := by rw [hψ_coe, hψ₀_comp]
  rw [hcoe_eq, hder_γ.mfderiv] at hcomp_der
  have hcoe_one : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle L₀) t (1 : ℝ) =
      AddCircle.timeVectorField L₀ (t : AddCircle L₀) := by
    rw [AddCircle.mfderiv_coe, AddCircle.timeVectorField_apply]
    rfl
  rw [hcoe_one] at hcomp_der
  have hsmul : ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) (1 : ℝ) = V (γ t) := by simp
  have hval := hcomp_der.symm.trans hsmul
  have hγ_eq : γ t = ψ (t : AddCircle L₀) := (congrFun hcoe_eq t).symm
  rwa [hγ_eq] at hval

private lemma contMDiff_sphereBundleLiftField
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' H' B : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {ι : B → {p : TangentBundle I M // ‖p.2‖ = 1}}
    (hι : ContMDiff J (I.prod 𝓘(ℝ, E)) ∞ (fun b : B ↦ (ι b).1))
    (hπ_loc : IsLocalDiffeomorph J I ∞ (fun b : B ↦ (ι b).1.proj)) :
    ContMDiff J J.tangent ∞
      (fun b : B ↦
        (⟨b, (mfderiv J I (fun q : B ↦ (ι q).1.proj) b).inverse (ι b).1.2⟩ :
          TangentBundle J B)) := by
  let projB : B → M := fun b ↦ (ι b).1.proj
  intro q₀
  have hq₀ := hπ_loc q₀
  have hinv_sm : ContMDiffAt (I.prod 𝓘(ℝ, E)) J.tangent ∞
      (tangentMap I J hq₀.localInverse) (ι q₀).1 :=
    hq₀.contMDiffAt_localInverse.contMDiffAt_tangentMap (m := ∞) (n := ∞) (by simp)
  refine (hinv_sm.comp q₀ (hι q₀)).congr_of_eventuallyEq ?_
  have hev_l : (hq₀.localInverse ∘ projB) =ᶠ[𝓝 q₀] id := hq₀.localInverse_eventuallyEq_left
  have hsrc : ∀ᶠ b : B in 𝓝 q₀, projB b ∈ hq₀.localInverse.source :=
    hπ_loc.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hq₀.localInverse_open_source.mem_nhds hq₀.localInverse_mem_source)
  have hmem_r : ∀ᶠ y : M in 𝓝 (projB q₀), (projB ∘ hq₀.localInverse) =ᶠ[𝓝 y] id :=
    hq₀.localInverse_eventuallyEq_right.eventuallyEq_nhds
  filter_upwards [hev_l, hev_l.eventuallyEq_nhds,
    hπ_loc.contMDiff.continuous.continuousAt.eventually hmem_r, hsrc] with b hbL hbL' hbR hbs
  have hmd1 : MDifferentiableAt J I projB b := hπ_loc.contMDiff.mdifferentiable (by simp) b
  have hmd2 : MDifferentiableAt I J hq₀.localInverse (projB b) :=
    (hq₀.localInverse.contMDiffOn_toFun.contMDiffAt
      (hq₀.localInverse_open_source.mem_nhds hbs)).mdifferentiableAt (by simp)
  have hL : (mfderiv I J hq₀.localInverse (projB b)).comp (mfderiv J I projB b) =
      ContinuousLinearMap.id ℝ (TangentSpace J b) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := DFunLike.congr_fun (mfderiv_comp b hmd2 hmd1) v
    have h2 := DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := J) (I' := J) hbL') v
    have hidB : mfderiv J J (id : B → B) b = ContinuousLinearMap.id ℝ (TangentSpace J b) :=
      mfderiv_id
    have h3 : (tangentSpaceCast J ((hq₀.localInverse ∘ projB) b) (id b))
        (mfderiv J J (id : B → B) b v) =
        (ContinuousLinearMap.id ℝ (TangentSpace J b)) v := by
      rw [hidB]
      rfl
    exact (h1.symm.trans h2).trans h3
  have hR : (mfderiv J I projB (hq₀.localInverse (projB b))).comp
      (mfderiv I J hq₀.localInverse (projB b)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (projB b)) := by
    have hmd1' : MDifferentiableAt J I projB (hq₀.localInverse (projB b)) :=
      hπ_loc.contMDiff.mdifferentiable (by simp) _
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 := DFunLike.congr_fun (mfderiv_comp (projB b) hmd1' hmd2) w
    have h2 := DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) hbR) w
    have hidM : mfderiv I I (id : M → M) (projB b) =
        ContinuousLinearMap.id ℝ (TangentSpace I (projB b)) :=
      mfderiv_id
    have h3 : (tangentSpaceCast I (projB (hq₀.localInverse (projB b))) (id (projB b)))
        (mfderiv I I (id : M → M) (projB b) w) =
        (ContinuousLinearMap.id ℝ (TangentSpace I (projB b))) w := by
      rw [hidM]
      rfl
    exact (h1.symm.trans h2).trans h3
  have hb_eq : hq₀.localInverse (projB b) = b := hbL
  let fL : TangentSpace I (projB b) →L[ℝ] TangentSpace J b :=
    mfderiv I J hq₀.localInverse (projB b)
  have hL' : fL.comp (mfderiv J I projB b) = ContinuousLinearMap.id ℝ (TangentSpace J b) := hL
  have hR' : (mfderiv J I projB b).comp fL =
      ContinuousLinearMap.id ℝ (TangentSpace I (projB b)) := by
    rw [← hb_eq]
    exact hR
  have hinv_eq : (mfderiv J I projB b).inverse = fL := ContinuousLinearMap.inverse_eq hR' hL'
  exact TotalSpace.ext hb_eq.symm
    (heq_of_eq (by change (mfderiv J I projB b).inverse (ι b).1.2 = fL (ι b).1.2; rw [hinv_eq]))

private lemma antipodal_not_mem_connectedComponent
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hdim : Module.finrank ℝ E = 1)
    (p₀ : {p : TangentBundle I M // ‖p.2‖ = 1}) :
    let := TauCeti.sphereBundleChartedSpace (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
      contMDiff_const (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) (fun _ ↦ zero_lt_one)
    ∀ p ∈ connectedComponent p₀,
      (⟨⟨p.1.proj, -p.1.2⟩, by simpa using p.2⟩ : {p : TangentBundle I M // ‖p.2‖ = 1}) ∉
        connectedComponent p₀ := by
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  let := TauCeti.sphereBundleChartedSpace (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  have := TauCeti.isManifold_sphereBundle (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  have hemb := TauCeti.isSmoothEmbedding_coe_sphereBundle (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (r := fun _ : M ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - 1) → ℝ)
  let SM := {p : TangentBundle I M // ‖p.2‖ = 1}
  have hπ_loc : IsLocalDiffeomorph J I ∞ (fun p : SM ↦ p.1.proj) :=
    isLocalDiffeomorph_proj_sphereBundle hdim
  let τ : SM → SM := fun p ↦ ⟨⟨p.1.proj, -p.1.2⟩, by simpa using p.2⟩
  have hτ_cont : Continuous τ := by
    have hsub : ContMDiff J (I.prod 𝓘(ℝ, E)) 0
        (fun p : SM ↦ TotalSpace.mk' E p.1.proj ((-1 : ℝ) • p.1.2)) :=
      (contMDiff_const (n := 0) (c := (-1 : ℝ))).smul_totalSpace (hemb.contMDiff.of_le (by simp))
    refine Continuous.subtype_mk ?_ _
    convert hsub.continuous using 1
    ext p <;> simp
  have hπτ : (fun p : SM ↦ p.1.proj) ∘ τ = fun p : SM ↦ p.1.proj := rfl
  have hτ_sm : ContMDiff J J ∞ τ :=
    ContMDiff.of_comp_isLocalDiffeomorph hπ_loc hτ_cont (hπτ ▸ hπ_loc.contMDiff)
  intro _
  have hτ_fix : ∀ p : SM, τ p ≠ p := fun p hp ↦ by
    have h2 : -p.1.2 = p.1.2 := congrArg (fun q : SM ↦ q.1.2) hp
    have hp0 : p.1.2 = 0 := by
      have h2p : (2 : ℝ) • p.1.2 = 0 := by
        calc (2 : ℝ) • p.1.2 = p.1.2 + p.1.2 := two_smul ℝ p.1.2
          _ = -p.1.2 + p.1.2 := by nth_rw 1 [← h2]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2p).resolve_left (by norm_num)
    have hnorm := p.2
    simp [hp0] at hnorm
  have := FiniteDimensional.completeSpace ℝ E
  have : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  have : T2Space SM := inferInstance
  have hSM_cpt : CompactSpace SM := by
    rw [← isCompact_univ_iff]
    have hK_cpt : IsCompact {p : TangentBundle I M | ‖p.2‖ = 1} := by
      have hclosed : IsClosed {p : TangentBundle I M | ‖p.2‖ = 1} :=
        isClosed_eq (TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _))
          continuous_const
      exact (TauCeti.isCompact_setOf_norm_le_bundle (F := E) (V := (TangentSpace I : M → Type _))
        continuous_const).of_isClosed_subset hclosed fun _ hp ↦ le_of_eq hp
    rw [Subtype.isCompact_iff, Set.image_univ, Subtype.range_coe_subtype]
    exact hK_cpt
  have : LocallyPathConnectedSpace SM := J.locallyPathConnectedSpace_of_chartedSpace SM
  let U : TopologicalSpace.Opens SM := ⟨connectedComponent p₀, isOpen_connectedComponent⟩
  have hU_conn : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have hU_cpt : CompactSpace U :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let Vsm : (p : SM) → TangentSpace J p :=
    fun p ↦ (mfderiv J I (fun q : SM ↦ q.1.proj) p).inverse p.1.2
  have hVsm_sm : ContMDiff J J.tangent ∞ (fun p : SM ↦ (⟨p, Vsm p⟩ : TangentBundle J SM)) :=
    contMDiff_sphereBundleLiftField (ι := id) hemb.contMDiff hπ_loc
  have hVsm_ne : ∀ p : SM, Vsm p ≠ 0 := fun p h0 ↦ by
    have h1 := (hπ_loc p).isInvertible_mfderiv (by simp) |>.self_apply_inverse p.1.2
    change mfderiv J I (fun q : SM ↦ q.1.proj) p (Vsm p) = p.1.2 at h1
    rw [h0, map_zero] at h1
    have hnorm := p.2
    rw [← h1, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hτ_Vsm : ∀ p : SM, mfderiv J J τ p (Vsm p) = -Vsm (τ p) := fun p ↦ by
    have hinj := ((hπ_loc (τ p)).isInvertible_mfderiv (by simp)).injective
    apply hinj
    have hcomp := mfderiv_comp p (hπ_loc.contMDiff.mdifferentiable (by simp) (τ p))
      (hτ_sm.mdifferentiable (by simp) p)
    have h1 := DFunLike.congr_fun hcomp (Vsm p)
    change mfderiv J I ((fun q : SM ↦ q.1.proj) ∘ τ) p (Vsm p) =
      mfderiv J I (fun q : SM ↦ q.1.proj) (τ p) (mfderiv J J τ p (Vsm p)) at h1
    rw [hπτ] at h1
    rw [← h1, map_neg]
    have hinv1 := ((hπ_loc p).isInvertible_mfderiv (by simp)).self_apply_inverse p.1.2
    have hinv2 := ((hπ_loc (τ p)).isInvertible_mfderiv (by simp)).self_apply_inverse (τ p).1.2
    change mfderiv J I (fun q : SM ↦ q.1.proj) p (Vsm p) = p.1.2 at hinv1
    change mfderiv J I (fun q : SM ↦ q.1.proj) (τ p) (Vsm (τ p)) = -p.1.2 at hinv2
    rw [hinv1, hinv2, neg_neg]
  intro p hp hτp
  have hpres : ∀ q : U, τ q.1 ∈ U := fun q ↦ by
    have hconn : IsConnected (τ '' connectedComponent p₀) :=
      isConnected_connectedComponent.image τ hτ_cont.continuousOn
    have hsub : τ '' connectedComponent p₀ ⊆ connectedComponent p₀ := by
      have hc_eq : connectedComponent (τ p) = connectedComponent p₀ :=
        connectedComponent_eq_iff_mem.mpr hτp
      exact (hconn.isPreconnected.subset_connectedComponent ⟨p, hp, rfl⟩).trans hc_eq.subset
    exact hsub ⟨q.1, q.2, rfl⟩
  let τU : U → U := fun q ↦ ⟨τ q.1, hpres q⟩
  have hτU_cont : Continuous τU := Continuous.subtype_mk (hτ_cont.comp continuous_subtype_val) _
  have hinc_loc : IsLocalDiffeomorph J J ∞ (Subtype.val : U → SM) :=
    TauCeti.isLocalDiffeomorph_subtype_val
  have hτU_sm : ContMDiff J J ∞ τU :=
    ContMDiff.of_comp_isLocalDiffeomorph hinc_loc hτU_cont (hτ_sm.comp hinc_loc.contMDiff)
  let τU_diff : U ≃ₘ^∞⟮J, J⟯ U :=
    { toFun := τU
      invFun := τU
      left_inv := fun q ↦ Subtype.ext (by ext <;> simp [τU, τ])
      right_inv := fun q ↦ Subtype.ext (by ext <;> simp [τU, τ])
      contMDiff_toFun := hτU_sm
      contMDiff_invFun := hτU_sm }
  let VU : (q : U) → TangentSpace J q := VectorField.mpullback J J (Subtype.val : U → SM) Vsm
  have hVU_sm : ContMDiff J J.tangent ∞ (fun q ↦ (⟨q, VU q⟩ : TangentBundle J U)) :=
    hVsm_sm.mpullback_vectorField hinc_loc.contMDiff
      (fun q ↦ (hinc_loc q).isInvertible_mfderiv (by simp)) (by simp)
  have hVU_ne : ∀ q : U, VU q ≠ 0 := fun q h0 ↦ by
    have h1 := ((hinc_loc q).isInvertible_mfderiv (by simp)).self_apply_inverse (Vsm q.1)
    change mfderiv J J (Subtype.val : U → SM) q (VU q) = Vsm q.1 at h1
    rw [h0, map_zero] at h1
    exact hVsm_ne q.1 h1.symm
  have hdimF : Module.finrank ℝ (Fin (Module.finrank ℝ (E × E) - 1) → ℝ) = 1 := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, hdim]
  obtain ⟨L₀, hL₀, ψ, hψV⟩ := exists_addCircle_diffeomorph_timeVectorField hdimF hVU_sm hVU_ne
  let σ : AddCircle L₀ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle L₀ := (ψ.trans τU_diff).trans ψ.symm
  have hσ_fix : ∀ x : AddCircle L₀, σ x ≠ x := fun x hx ↦ by
    have hx' := congrArg (fun z : AddCircle L₀ ↦ (ψ z).1) hx
    change (ψ (ψ.symm (τU (ψ x)))).1 = (ψ x).1 at hx'
    rw [ψ.apply_symm_apply] at hx'
    exact hτ_fix (ψ x).1 hx'
  have hσ_der : ∀ x : AddCircle L₀,
      mfderiv 𝓘(ℝ) 𝓘(ℝ) σ x (AddCircle.timeVectorField L₀ x) = (-1 : ℝ) := fun x ↦ by
    have hVτU : ∀ q : U, mfderiv J J τU q (VU q) = -VU (τU q) := fun q ↦ by
      have hinj := ((hinc_loc (τU q)).isInvertible_mfderiv (by simp)).injective
      apply hinj
      have hcomp := mfderiv_comp q (hinc_loc.contMDiff.mdifferentiable (by simp) (τU q))
        (hτU_sm.mdifferentiable (by simp) q)
      have h1 := DFunLike.congr_fun hcomp (VU q)
      change mfderiv J J (Subtype.val ∘ τU) q (VU q) =
        mfderiv J J Subtype.val (τU q) (mfderiv J J τU q (VU q)) at h1
      have hsub : ((Subtype.val : U → SM) ∘ τU) = τ ∘ (Subtype.val : U → SM) := rfl
      rw [← h1, hsub]
      have hcomp2 := mfderiv_comp q (hτ_sm.mdifferentiable (by simp) q.1)
        (hinc_loc.contMDiff.mdifferentiable (by simp) q)
      have h2 := DFunLike.congr_fun hcomp2 (VU q)
      change mfderiv J J (τ ∘ Subtype.val) q (VU q) =
        mfderiv J J τ q.1 (mfderiv J J Subtype.val q (VU q)) at h2
      have hvq : mfderiv J J (Subtype.val : U → SM) q (VU q) = Vsm q.1 :=
        ((hinc_loc q).isInvertible_mfderiv (by simp)).self_apply_inverse (Vsm q.1)
      have hvτq : mfderiv J J (Subtype.val : U → SM) (τU q) (VU (τU q)) = Vsm (τ q.1) :=
        ((hinc_loc (τU q)).isInvertible_mfderiv (by simp)).self_apply_inverse (Vsm (τ q.1))
      rw [h2, hvq, hτ_Vsm, map_neg, hvτq]
    have hψ1 : mfderiv 𝓘(ℝ) J ψ x (AddCircle.timeVectorField L₀ x) = VU (ψ x) := hψV x
    have hψ2 : mfderiv J 𝓘(ℝ) ψ.symm (τU (ψ x)) (VU (τU (ψ x))) = (1 : ℝ) := by
      have h := hψV (ψ.symm (τU (ψ x)))
      rw [ψ.apply_symm_apply] at h
      rw [← h]
      have h2 := ψ.mfderiv_symm_apply_mfderiv_apply (by simp) (ψ.symm (τU (ψ x)))
        (AddCircle.timeVectorField L₀ (ψ.symm (τU (ψ x))))
      rw [ψ.apply_symm_apply] at h2
      exact h2.trans (AddCircle.timeVectorField_apply L₀ _)
    have hσcomp : ⇑σ = ⇑ψ.symm ∘ ⇑τU_diff ∘ ⇑ψ := rfl
    have hder := DFunLike.congr_fun
      (mfderiv_comp x (ψ.symm.mdifferentiable (by simp) _)
        ((τU_diff.mdifferentiable (by simp) _).comp x (ψ.mdifferentiable (by simp) x)))
      (AddCircle.timeVectorField L₀ x)
    have hder2 := DFunLike.congr_fun
      (mfderiv_comp x (τU_diff.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) x))
      (AddCircle.timeVectorField L₀ x)
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) (⇑ψ.symm ∘ (⇑τU_diff ∘ ⇑ψ)) x (AddCircle.timeVectorField L₀ x) =
      mfderiv J 𝓘(ℝ) ψ.symm (τU (ψ x))
        (mfderiv 𝓘(ℝ) J (⇑τU_diff ∘ ⇑ψ) x (AddCircle.timeVectorField L₀ x)) at hder
    change mfderiv 𝓘(ℝ) J (⇑τU_diff ∘ ⇑ψ) x (AddCircle.timeVectorField L₀ x) =
      mfderiv J J τU (ψ x) (mfderiv 𝓘(ℝ) J ψ x (AddCircle.timeVectorField L₀ x)) at hder2
    rw [hσcomp, hder, hder2, hψ1, hVτU, map_neg, hψ2]
    rfl
  obtain ⟨F, hFsm, hFσ, -⟩ := σ.exists_addCircle_lift (by simp)
  have hFderiv : ∀ t : ℝ, deriv F t = -1 := fun t ↦ by
    have hhas := AddCircle.hasMFDerivAt_of_comp_coe_eq (funext hFσ)
      ((hFsm.differentiable (by simp) t).hasDerivAt.hasFDerivAt)
    have h1 := DFunLike.congr_fun hhas.mfderiv
      (AddCircle.timeVectorField L₀ (t : AddCircle L₀))
    rw [hσ_der (t : AddCircle L₀)] at h1
    have hrhs : ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F t))
        (AddCircle.timeVectorField L₀ (t : AddCircle L₀)) : ℝ) = deriv F t := by
      rw [AddCircle.timeVectorField_apply]
      simp
    exact (h1.trans hrhs).symm
  have hFconst : ∀ t : ℝ, F t + t = F 0 + 0 := fun t ↦ by
    refine is_const_of_deriv_eq_zero ((hFsm.differentiable (by simp)).add differentiable_id)
      (fun s ↦ ?_) t 0
    have hds : HasDerivAt (fun u ↦ F u + u) (deriv F s + 1) s :=
      ((hFsm.differentiable (by simp) s).hasDerivAt).add (hasDerivAt_id s)
    change deriv (fun u ↦ F u + u) s = 0
    rw [hds.deriv, hFderiv s, neg_add_cancel]
  let t₀ : ℝ := F 0 / 2
  have ht₀ : F t₀ = t₀ := by
    have h0 := hFconst t₀
    simp only [t₀] at h0 ⊢
    linarith
  exact hσ_fix (t₀ : AddCircle L₀) (by rw [hFσ t₀, ht₀])

/-- Every closed connected smooth one-manifold is smoothly diffeomorphic to `AddCircle L` for
some `L > 0`. -/
theorem exists_diffeomorph_addCircle_of_finrank_eq_one
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 1) :
    ∃ (L : ℝ) (_ : Fact (0 < L)), Nonempty (M ≃ₘ^∞⟮I, 𝓘(ℝ)⟯ AddCircle L) := by
  have hfinE : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : SecondCountableTopology H := I.toHomeomorph.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := I) (n := (⊤ : ℕ∞)) (F := E) (E := (TangentSpace I : M → Type _))
  let M₀ := TauCeti.WithMetric g
  have hM₀_t2 : T2Space M₀ := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  have hM₀_conn : ConnectedSpace M₀ :=
    { isPreconnected_univ := by
        simpa only [Set.image_univ,
          (TauCeti.WithMetric.homeomorph g).symm.surjective.range_eq] using
          isPreconnected_univ.image _
            (TauCeti.WithMetric.homeomorph g).symm.continuous.continuousOn
      toNonempty := ⟨TauCeti.WithMetric.toWithMetric g (Classical.arbitrary M)⟩ }
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  let := TauCeti.sphereBundleChartedSpace (I := I) (F := E)
    (V := (TangentSpace I : M₀ → Type _)) (r := fun _ : M₀ ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  have := TauCeti.isManifold_sphereBundle (I := I) (F := E)
    (V := (TangentSpace I : M₀ → Type _)) (r := fun _ : M₀ ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  have hemb := TauCeti.isSmoothEmbedding_coe_sphereBundle (I := I) (F := E)
    (V := (TangentSpace I : M₀ → Type _)) (r := fun _ : M₀ ↦ (1 : ℝ)) (n := ∞)
    contMDiff_const h1le (fun _ ↦ zero_lt_one)
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - 1) → ℝ)
  let SM := {p : TangentBundle I M₀ // ‖p.2‖ = 1}
  let x₀ : M₀ := Classical.arbitrary M₀
  have hT_nontriv : Nontrivial (TangentSpace I x₀) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℝ) (M := TangentSpace I x₀) (n := 0) hdim
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : TangentSpace I x₀)
  let u₁ : TangentSpace I x₀ := ‖u₀‖⁻¹ • u₀
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  let p₀ : SM := ⟨⟨x₀, u₁⟩, hu₁⟩
  have : T2Space (TangentBundle I M₀) := TauCeti.FiberBundle.t2Space_totalSpace
  have : T2Space SM := inferInstance
  have : LocallyPathConnectedSpace SM := J.locallyPathConnectedSpace_of_chartedSpace SM
  let U : TopologicalSpace.Opens SM := ⟨connectedComponent p₀, isOpen_connectedComponent⟩
  have hU_conn : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have hSM_cpt : CompactSpace SM := by
    rw [← isCompact_univ_iff]
    have hK_cpt : IsCompact {p : TangentBundle I M₀ | ‖p.2‖ = 1} := by
      have hclosed : IsClosed {p : TangentBundle I M₀ | ‖p.2‖ = 1} :=
        isClosed_eq (TauCeti.continuous_norm_bundle E (TangentSpace I : M₀ → Type _))
          continuous_const
      exact (TauCeti.isCompact_setOf_norm_le_bundle (F := E) (V := (TangentSpace I : M₀ → Type _))
        continuous_const).of_isClosed_subset hclosed fun _ hp ↦ le_of_eq hp
    rw [Subtype.isCompact_iff, Set.image_univ, Subtype.range_coe_subtype]
    exact hK_cpt
  have hU_cpt : CompactSpace U :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have hπ_loc : IsLocalDiffeomorph J I ∞ (fun p : SM ↦ p.1.proj) :=
    isLocalDiffeomorph_proj_sphereBundle hdim
  have hinc_loc : IsLocalDiffeomorph J J ∞ (Subtype.val : U → SM) :=
    TauCeti.isLocalDiffeomorph_subtype_val
  let πU : U → M₀ := (fun p : SM ↦ p.1.proj) ∘ Subtype.val
  have hπU_loc : IsLocalDiffeomorph J I ∞ πU := fun q ↦ by
    have hq : IsLocalDiffeomorphAt J J ∞ (Subtype.val : U → SM) q := hinc_loc q
    exact hq.comp (hg := hπ_loc q.1)
  have hπU_surj : Function.Surjective πU := by
    have hclopen : IsClopen (Set.range πU) := by
      refine ⟨?_, hπU_loc.isOpen_range⟩
      have hc : IsCompact (Set.range πU) := by
        simpa using isCompact_univ.image hπU_loc.contMDiff.continuous
      exact hc.isClosed
    have hne : (Set.range πU).Nonempty := ⟨πU ⟨p₀, mem_connectedComponent⟩, ⟨_, rfl⟩⟩
    exact Set.range_eq_univ.mp (hclopen.eq_univ hne)
  have hπU_inj : Function.Injective πU := by
    rintro ⟨⟨⟨x₁, v₁⟩, hv₁⟩, hq₁⟩ ⟨⟨⟨x₂, v₂⟩, hv₂⟩, hq₂⟩ hq
    change x₁ = x₂ at hq
    subst hq
    have hdimT : Module.finrank ℝ (TangentSpace I x₁) = 1 := hdim
    rcases unitVec_eq_or_eq_neg hdimT hv₁ hv₂ with hpos | hneg
    · exact Subtype.ext (Subtype.ext (congrArg (TotalSpace.mk' E x₁) hpos.symm))
    · exfalso
      have hτ : (⟨⟨x₁, -v₁⟩, by simpa using hv₁⟩ : SM) = ⟨⟨x₁, v₂⟩, hv₂⟩ :=
        Subtype.ext (congrArg (TotalSpace.mk' E x₁) hneg.symm)
      rw [← hτ] at hq₂
      exact antipodal_not_mem_connectedComponent hdim p₀ ⟨⟨x₁, v₁⟩, hv₁⟩ hq₁ hq₂
  let πU_diff : U ≃ₘ^∞⟮J, I⟯ M₀ := hπU_loc.diffeomorphOfBijective ⟨hπU_inj, hπU_surj⟩
  have hπU_sm : ∀ q : U, (mfderiv J I πU q).inverse q.1.1.2 ≠ 0 := fun q h0 ↦ by
    have h1 := ((hπU_loc q).isInvertible_mfderiv (by simp)).self_apply_inverse q.1.1.2
    rw [h0, map_zero] at h1
    have hnorm := q.1.2
    rw [← h1, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let V : (q : U) → TangentSpace J q := fun q ↦ (mfderiv J I πU q).inverse q.1.1.2
  have hV_sm : ContMDiff J J.tangent ∞ (fun q : U ↦ (⟨q, V q⟩ : TangentBundle J U)) :=
    contMDiff_sphereBundleLiftField (ι := Subtype.val)
      (hemb.contMDiff.comp hinc_loc.contMDiff) hπU_loc
  have hdimF : Module.finrank ℝ (Fin (Module.finrank ℝ (E × E) - 1) → ℝ) = 1 := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, hdim]
  obtain ⟨L₀, hL₀, ψ, -⟩ := exists_addCircle_diffeomorph_timeVectorField hdimF hV_sm hπU_sm
  exact ⟨L₀, hL₀, ⟨((TauCeti.WithMetric.diffeomorph g ∞).symm.trans πU_diff.symm).trans ψ.symm⟩⟩

/-- Every closed connected smooth one-manifold is smoothly diffeomorphic to `AddCircle L` for
every `L > 0`. -/
theorem nonempty_diffeomorph_addCircle_of_finrank_eq_one
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 1) (L : ℝ) [Fact (0 < L)] :
    Nonempty (M ≃ₘ^∞⟮I, 𝓘(ℝ)⟯ AddCircle L) := by
  obtain ⟨L₀, hL₀, ⟨Φ⟩⟩ := exists_diffeomorph_addCircle_of_finrank_eq_one (I := I) (M := M) hdim
  exact ⟨Φ.trans (AddCircle.diffeomorphAddCircle L₀ L ∞)⟩

end Manifold

namespace VectorField

/-- Pulling back a Lie bracket along a smooth diffeomorphism commutes with `mlieBracket`. -/
theorem mlieBracket_mpullback_diffeomorph
    {E E' H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (Y' Z' : Cₛ^∞⟮J; E', TangentSpace J (M := N)⟯) :
    VectorField.mlieBracket I (VectorField.mpullback I J Φ Y')
      (VectorField.mpullback I J Φ Z') =
      VectorField.mpullback I J Φ (VectorField.mlieBracket J Y' Z') := by
  funext x
  have hIs2M : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hIs2N : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  exact (VectorField.mpullback_mlieBracket (I := I) (I' := J) (f := Φ)
    (V := Y') (W := Z') (x₀ := x) (n := ∞)
    Y'.mdifferentiableAt Z'.mdifferentiableAt (Φ.contMDiff x) (by simp)).symm

/-- Transporting a vector field along `Φ.symm` and back along `Φ` recovers the original field. -/
theorem mpullback_diffeomorph_mpullback_symm
    {E E' H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (X : Π x : M, TangentSpace I x) :
    VectorField.mpullback I J Φ (VectorField.mpullback J I Φ.symm X) = X := by
  funext x
  rw [VectorField.mpullback_apply, VectorField.mpullback_apply, Φ.symm_apply_apply]
  have hL : (mfderiv J I Φ.symm (Φ x)).comp (mfderiv I J Φ x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    ext v
    exact Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x v
  have hR : (mfderiv I J Φ x).comp (mfderiv J I Φ.symm (Φ x)) =
      ContinuousLinearMap.id ℝ (TangentSpace J (Φ x)) := by
    ext v
    exact Φ.mfderiv_apply_mfderiv_symm_apply (by simp) x v
  rw [ContinuousLinearMap.inverse_eq hR hL, ContinuousLinearMap.inverse_eq hL hR]
  exact Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x (X x)

/-- If every smooth vector field on `N` is a single Lie bracket and `M ≃ₘ^∞ N`, then every
smooth vector field on `M` is a single Lie bracket. -/
private theorem exists_mlieBracket_eq_of_diffeomorph
    {E E' H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hN : ∀ X' : Cₛ^∞⟮J; E', TangentSpace J (M := N)⟯,
      ∃ Y' Z' : Cₛ^∞⟮J; E', TangentSpace J (M := N)⟯,
        VectorField.mlieBracket J Y' Z' = ⇑X')
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ∃ Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯,
      VectorField.mlieBracket I Y Z = ⇑X := by
  let X' : Cₛ^∞⟮J; E', TangentSpace J (M := N)⟯ :=
    ⟨VectorField.mpullback J I Φ.symm X,
      X.contMDiff.mpullback_vectorField Φ.symm.contMDiff
        (fun y ↦ Φ.symm.isInvertible_mfderiv (by simp)) (by simp)⟩
  obtain ⟨Y', Z', hYZ'⟩ := hN X'
  refine ⟨⟨VectorField.mpullback I J Φ Y',
      Y'.contMDiff.mpullback_vectorField Φ.contMDiff
        (fun x ↦ Φ.isInvertible_mfderiv (by simp)) (by simp)⟩,
    ⟨VectorField.mpullback I J Φ Z',
      Z'.contMDiff.mpullback_vectorField Φ.contMDiff
        (fun x ↦ Φ.isInvertible_mfderiv (by simp)) (by simp)⟩, ?_⟩
  change VectorField.mlieBracket I (VectorField.mpullback I J Φ Y')
    (VectorField.mpullback I J Φ Z') = ⇑X
  rw [mlieBracket_mpullback_diffeomorph Φ Y' Z', hYZ']
  exact mpullback_diffeomorph_mpullback_symm Φ X

end VectorField

namespace Manifold

/-- **One-dimensional case of single Lie brackets on closed connected manifolds.** Every smooth
vector field on a closed connected smooth one-manifold is a single Lie bracket `[Y, Z]` of smooth
vector fields. -/
theorem exists_mlieBracket_eq_of_finrank_eq_one
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ∃ Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯,
      VectorField.mlieBracket I Y Z = ⇑X := by
  have hfinE : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL, ⟨Φ⟩⟩ := exists_diffeomorph_addCircle_of_finrank_eq_one (I := I) (M := M) hdim
  exact VectorField.exists_mlieBracket_eq_of_diffeomorph Φ
    (fun X' ↦ AddCircle.exists_mlieBracket_eq X') X

end Manifold

end Papers.arxiv_2609_05958
