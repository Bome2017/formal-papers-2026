module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Papers.arxiv_2610_16208.Defs
public import Papers.arxiv_2610_16208.Mollifier
public import Papers.arxiv_2610_16208.DeRhamSimplex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Mollifier independence, Brouwer degree, and integrality of intersection numbers

This module proves the Section 1 properties of the intersection number `X_U` from Alexis Drouot,
*Geometric bulk conductances in even dimensions* (`arXiv:2610.16208v1`), under standard Lean
axioms: independence of the radial mollifier `η`, equality with the canonical intersection number,
identification with the Brouwer degree `deg(F_U, B(0, R), p)` for `p ∈ (0, 1)^d`, and integrality
`X_U ∈ ℤ`.

## Main declarations

* `Papers.«arxiv-2610.16208».intersectionNumberWith_eq_of_isRadialMollifier`
* `Papers.«arxiv-2610.16208».intersectionNumberWith_eq_canonical`
* `Papers.«arxiv-2610.16208».intersectionNumberWith_eq_brouwerDegree`
* `Papers.«arxiv-2610.16208».exists_int_intersectionNumberWith`
* `Papers.«arxiv-2610.16208».exists_int_intersectionNumber`

## Source correspondence

* `cochain_note.tex:253-257` (`\label{def:X}`): independence of `η`, Brouwer degree relation, and
  integrality `X_U ∈ ℤ`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Manifold

namespace Papers.arxiv_2610_16208

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev openCube (d : ℕ) : Set (Euc d) :=
  {z : Euc d | ∀ j : Fin d, z j ∈ Set.Ioo (0 : ℝ) 1}

/-! ### Mollifier independence -/

/-- For a transverse family `U`, `intersectionNumberWith η U` is independent of the radial
mollifier `η`. -/
theorem intersectionNumberWith_eq_of_isRadialMollifier {d : ℕ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη₁ : IsRadialMollifier η₁) (hη₂ : IsRadialMollifier η₂)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    intersectionNumberWith η₁ U = intersectionNumberWith η₂ U := by
  rw [intersectionNumberWith_def, intersectionNumberWith_def]
  rcases d with _ | m
  · have h1 : smoothedJacobian η₁ U = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      rw [smoothedJacobian_def, linearMap_det_eq_matrix_det]; exact Matrix.det_isEmpty
    have h2 : smoothedJacobian η₂ U = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      rw [smoothedJacobian_def, linearMap_det_eq_matrix_det]; exact Matrix.det_isEmpty
    rw [h1, h2]
  · have hUm : ∀ j, MeasurableSet (U j) := fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
    let E := Euc (m + 1)
    let H : E × ℝ → E := fun p ↦ (1 - p.2) • smoothedMap η₁ U p.1 + p.2 • smoothedMap η₂ U p.1
    have hH_cd : ContDiff ℝ ∞ H :=
      ((contDiff_const.sub contDiff_snd).smul
        ((contDiff_smoothedMap hη₁ hUm).comp contDiff_fst)).add
        (contDiff_snd.smul ((contDiff_smoothedMap hη₂ hUm).comp contDiff_fst))
    let Ω : E × ℝ → (E × ℝ) [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
      fun p ↦ (stdVolumeForm (m + 1)).compContinuousLinearMap (fderiv ℝ H p)
    have hΩ_cd : ContDiff ℝ ∞ Ω :=
      ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
        (E := E × ℝ) (F := E) (G := ℝ) (ι := Fin (m + 1)) ∞).comp
        (hH_cd.fderiv_right (m := ∞) (by simp))).clm_apply contDiff_const
    have hβ_deriv : extDeriv (TauCeti.cylinderHomotopy Ω) =
        fun x ↦ (smoothedJacobian η₂ U x - smoothedJacobian η₁ U x) • stdVolumeForm (m + 1) := by
      funext x
      have hhom := TauCeti.extDeriv_cylinderHomotopy_add_cylinderHomotopy_extDeriv
        (hΩ_cd.of_le (by simp)) x
      have hΩ_closed : extDeriv Ω = 0 := funext fun p ↦
        extDeriv_pullback_stdVolumeForm (hH_cd.of_le (by simp)) p
      rw [hΩ_closed, TauCeti.cylinderHomotopy_zero, Pi.zero_apply, add_zero] at hhom
      have hH_slice (s : ℝ) (F : E → E) (hcomp : H ∘ (fun y ↦ (y, s)) = F) :
          (fderiv ℝ H (x, s)).comp (.inl ℝ E ℝ) = fderiv ℝ F x := by
        have hd := ((hH_cd.differentiable (by simp) (x, s)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)).fderiv
        simpa [hcomp] using hd.symm
      have h1 := hH_slice 1 (smoothedMap η₂ U) (funext fun y ↦ by simp [H])
      have h0 := hH_slice 0 (smoothedMap η₁ U) (funext fun y ↦ by simp [H])
      rw [hhom]; dsimp only [Ω]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, h1,
        ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, h0,
        stdVolumeForm_compContinuousLinearMap, stdVolumeForm_compContinuousLinearMap,
        ← smoothedJacobian_def, ← smoothedJacobian_def, sub_smul]
    obtain ⟨R, -, hR⟩ := exists_norm_le_of_transverse hU
    have hβ_supp : HasCompactSupport (TauCeti.cylinderHomotopy Ω) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine hR x fun j ↦ ?_; by_contra! hge; apply Function.mem_support.mp hx
      have hind := indicator_eq_const_on_ball_of_one_le_infEdist hge
      have hconst_both : ∃ (C₀ δ : ℝ), 0 < δ ∧
          ∀ z ∈ Metric.ball x δ,
            smoothedIndicator η₁ (U j) z = C₀ ∧ smoothedIndicator η₂ (U j) z = C₀ := by
        by_cases hxU : x ∈ U j
        · obtain ⟨δ₁, hδ₁, hc₁⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη₁
            (hind.1 hxU)
          obtain ⟨δ₂, hδ₂, hc₂⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη₂
            (hind.1 hxU)
          exact ⟨1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦
            ⟨hc₁ z (Metric.ball_subset_ball (min_le_left _ _) hz),
             hc₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩⟩
        · obtain ⟨δ₁, hδ₁, hc₁⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη₁
            (hind.2 hxU)
          obtain ⟨δ₂, hδ₂, hc₂⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη₂
            (hind.2 hxU)
          exact ⟨0, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦
            ⟨hc₁ z (Metric.ball_subset_ball (min_le_left _ _) hz),
             hc₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩⟩
      obtain ⟨C₀, δ, hδ, hcz⟩ := hconst_both
      have hΩ0 : ∀ s : ℝ, Ω (x, s) = 0 := fun s ↦
        stdVolumeForm_compContinuousLinearMap_eq_zero_of_proj _ j fun v ↦ by
          have hev : (fun p : E × ℝ ↦ H p j) =ᶠ[𝓝 (x, s)] fun _ ↦ C₀ := by
            filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds
              ⟨Metric.mem_ball_self hδ, mem_univ s⟩] with p hp
            have ⟨h1, h2⟩ := hcz p.1 hp.1
            simp only [H, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smoothedMap_apply]
            rw [h1, h2]; ring
          have hf0 : fderiv ℝ (fun p : E × ℝ ↦ H p j) (x, s) = 0 := by
            rw [hev.fderiv_eq]; exact fderiv_const_apply _
          have hfp := ((EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp (x, s)
            (hH_cd.differentiable (by simp) (x, s)).hasFDerivAt).fderiv
          simpa using congrArg (fun L : E × ℝ →L[ℝ] ℝ ↦ L v) (hfp.symm.trans hf0)
      rw [TauCeti.cylinderHomotopy_congr (ω₂ := 0) fun s _ ↦ hΩ0 s,
        TauCeti.cylinderHomotopy_zero, Pi.zero_apply]
    have hint_diff := integral_eq_zero_of_extDeriv_eq_smul
      (TauCeti.contDiff_cylinderHomotopy (hΩ_cd : ContDiff ℝ (⊤ : ℕ∞) Ω)) hβ_supp hβ_deriv
    rw [integral_sub (integrable_smoothedJacobian hη₂ hU) (integrable_smoothedJacobian hη₁ hU),
      sub_eq_zero] at hint_diff
    exact hint_diff.symm

/-- For a transverse family `U` and radial mollifier `η`, `intersectionNumberWith η U` equals the
canonical `intersectionNumber U`. -/
theorem intersectionNumberWith_eq_canonical {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsTransverse U) :
    intersectionNumberWith η U = intersectionNumber U := by
  rw [intersectionNumber_def]
  exact intersectionNumberWith_eq_of_isRadialMollifier hη
    (isRadialMollifier_canonicalMollifier d) hU

/-! ### Geometry of the open unit cube and Jacobian vanishing outside it -/

private lemma isOpen_openCube (d : ℕ) : IsOpen (openCube d) := by
  rw [show openCube d = ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Ioo (0 : ℝ) 1 from by
    ext z; simp [openCube]]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous

private lemma convex_openCube (d : ℕ) : Convex ℝ (openCube d) := by
  rw [show openCube d = ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Ioo (0 : ℝ) 1 from by
    ext z; simp [openCube]]
  exact convex_iInter fun j ↦ (convex_Ioo (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).toLinearMap

private lemma nonempty_openCube (d : ℕ) : (openCube d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), fun _ ↦ by norm_num⟩

private lemma smoothedJacobian_eq_zero_of_notMem_openCube {m : ℕ} {η : Euc (m + 1) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin (m + 1) → Set (Euc (m + 1))}
    (hUm : ∀ j, MeasurableSet (U j)) {x : Euc (m + 1)}
    (hx : smoothedMap η U x ∉ openCube (m + 1)) :
    smoothedJacobian η U x = 0 := by
  simp only [openCube, mem_ofPred_eq, not_forall, Set.mem_Ioo, not_and_or, not_lt,
    smoothedMap_apply] at hx
  obtain ⟨j, hj⟩ := hx
  have h0 : 0 ≤ smoothedIndicator η (U j) x := smoothedIndicator_nonneg hη (U j) x
  have h1 : smoothedIndicator η (U j) x ≤ 1 := smoothedIndicator_le_one hη (U j) x
  have hf0 : fderiv ℝ (smoothedIndicator η (U j)) x = 0 := by
    rcases hj with hj0 | hj1
    · have hmin : IsLocalMin (smoothedIndicator η (U j)) x :=
        Filter.Eventually.of_forall fun y ↦ (le_antisymm hj0 h0).symm ▸
          smoothedIndicator_nonneg hη (U j) y
      exact hmin.fderiv_eq_zero
    · have hmax : IsLocalMax (smoothedIndicator η (U j)) x :=
        Filter.Eventually.of_forall fun y ↦ (smoothedIndicator_le_one hη (U j) y).trans
          (le_antisymm h1 hj1).symm.le
      exact hmax.fderiv_eq_zero
  rw [smoothedJacobian_def, linearMap_det_eq_matrix_det]
  refine Matrix.det_eq_zero_of_row_eq_zero j fun k ↦ ?_
  have hdiff := ((contDiff_smoothedMap hη hUm).differentiable (by simp) x).hasFDerivAt
  have hproj := ((EuclideanSpace.proj j : Euc (m + 1) →L[ℝ] ℝ).hasFDerivAt.comp x hdiff).fderiv
  have heq : (EuclideanSpace.proj j : Euc (m + 1) →L[ℝ] ℝ) ∘ smoothedMap η U =
      smoothedIndicator η (U j) := funext fun z ↦ by simp
  rw [heq, hf0] at hproj
  simpa using (congrArg (fun L : Euc (m + 1) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hproj).symm

/-! ### Brouwer degree invariance on `(0, 1)^d` and regular-value computation -/

private lemma brouwerDegree_smoothedMap_eq_of_mem_openCube {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (Euc d)} (hUm : ∀ j, MeasurableSet (U j))
    {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → smoothedMap η U x ∉ openCube d)
    {p₁ p₂ : Euc d} (hp₁ : p₁ ∈ openCube d) (hp₂ : p₂ ∈ openCube d) :
    TauCeti.brouwerDegree (smoothedMap η U) (Metric.ball 0 R) p₁ =
      TauCeti.brouwerDegree (smoothedMap η U) (Metric.ball 0 R) p₂ := by
  let F := smoothedMap η U
  have hF_cont : Continuous F := (contDiff_smoothedMap hη hUm).continuous
  rw [← TauCeti.brouwerDegree_sub_const F (Metric.ball 0 R) p₁,
    ← TauCeti.brouwerDegree_sub_const F (Metric.ball 0 R) p₂]
  refine TauCeti.brouwerDegree_eq_of_segment_ne Metric.isOpen_ball Metric.isBounded_ball
    (hF_cont.sub continuous_const).continuousOn (hF_cont.sub continuous_const).continuousOn
    fun t ht x hx heq ↦ ?_
  have hxs : x ∈ Metric.sphere (0 : Euc d) R := Metric.frontier_ball_subset_sphere hx
  rw [Metric.mem_sphere, dist_zero_right] at hxs
  have hcomb : (1 - t) • (F x - p₁) + t • (F x - p₂) = F x - ((1 - t) • p₁ + t • p₂) := by
    module
  rw [hcomb, sub_eq_zero] at heq
  have hmem : (1 - t) • p₁ + t • p₂ ∈ openCube d :=
    (convex_openCube d) hp₁ hp₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [← heq] at hmem
  exact hR x hxs.ge hmem

private lemma det_ne_zero_of_surjective {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA : Function.Surjective A) : A.det ≠ 0 := by
  rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
    LinearMap.ker_eq_bot]
  exact LinearMap.injective_iff_surjective.mpr hA

private lemma integralTopForm_stdVolumeForm_eq_zero {m : ℕ} {g : Euc (m + 1) → ℝ}
    (hg_supp : HasCompactSupport g) (hg_int : ∫ y, g y = 0)
    (φ_E : TauCeti.SmoothForm 𝓘(ℝ, Euc (m + 1)) (Euc (m + 1)) ℝ (m + 1))
    (hφ_eq : ∀ y, φ_E.1 y = g y • stdVolumeForm (m + 1)) :
    TauCeti.integralTopForm
      (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, Euc (m + 1)))
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.orientation
        (by simp : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (Euc (m + 1))))
      φ_E.1 = 0 := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hk : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (Euc (m + 1)) := by simp
  have hφ_supp : HasCompactSupport (β := Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) φ_E.1 := by
    have hfun : (φ_E.1 : Euc (m + 1) → Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
        fun y ↦ g y • stdVolumeForm (m + 1) := funext hφ_eq
    rw [hfun]
    exact hg_supp.comp_left (g := fun c : ℝ ↦ c • stdVolumeForm (m + 1)) (zero_smul ℝ _)
  have h3 := TauCeti.integralTopForm_model_eq_integral b.toBasis.orientation hk
    (φ_E.isSmoothForm.of_le (by simp)) hφ_supp b.toBasis rfl
  rw [h3, OrthonormalBasis.addHaar_eq_volume b,
    show (fun y : Euc (m + 1) ↦ φ_E.1 y b.toBasis) = g from funext fun y ↦ by
      have hval := congrArg (fun α : Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ α b.toBasis)
        (hφ_eq y)
      exact hval.trans (by simp [b]),
    hg_int]

private lemma exists_opens_primitive_openCube {m : ℕ} {g : Euc (m + 1) → ℝ}
    (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ openCube (m + 1))
    (hg_int : ∫ y, g y = 0)
    (φ_E : TauCeti.SmoothForm 𝓘(ℝ, Euc (m + 1)) (Euc (m + 1)) ℝ (m + 1))
    (hφ_eq : ∀ y, φ_E.1 y = g y • stdVolumeForm (m + 1)) :
    ∃ ψ_top : TauCeti.compactlySupportedForms 𝓘(ℝ, Euc (m + 1))
        (⊤ : TopologicalSpace.Opens (Euc (m + 1))) m,
      tsupport (α := Euc (m + 1) [⋀^Fin m]→L[ℝ] ℝ) ψ_top.1.1 ⊆
          {x | (x : Euc (m + 1)) ∈ openCube (m + 1)} ∧
        TauCeti.mextDeriv ψ_top.1.1 =
          TauCeti.mpullback 𝓘(ℝ, Euc (m + 1)) 𝓘(ℝ, Euc (m + 1))
            (Diffeomorph.ofTop (I := 𝓘(ℝ, Euc (m + 1))) (n := ∞) ⊤ rfl) φ_E.1 := by
  let O : TopologicalSpace.Opens (Euc (m + 1)) := ⟨openCube (m + 1), isOpen_openCube (m + 1)⟩
  have hfun : (φ_E.1 : Euc (m + 1) → Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      fun y ↦ g y • stdVolumeForm (m + 1) := funext hφ_eq
  have hφ_supp : HasCompactSupport (β := Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) φ_E.1 := by
    rw [hfun]
    exact hg_supp.comp_left (g := fun c : ℝ ↦ c • stdVolumeForm (m + 1)) (zero_smul ℝ _)
  have hφ_sub : tsupport (α := Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) φ_E.1 ⊆ O := by
    rw [hfun]
    exact (tsupport_comp_subset (g := fun c : ℝ ↦ c • stdVolumeForm (m + 1))
      (zero_smul ℝ _) g).trans hg_sub
  let Φ : (⊤ : TopologicalSpace.Opens (Euc (m + 1))) ≃ₘ⟮𝓘(ℝ, Euc (m + 1)),
      𝓘(ℝ, Euc (m + 1))⟯ (Euc (m + 1)) := Diffeomorph.ofTop ⊤ rfl
  let φ_top : TauCeti.SmoothForm 𝓘(ℝ, Euc (m + 1))
      (⊤ : TopologicalSpace.Opens (Euc (m + 1))) ℝ (m + 1) :=
    TauCeti.SmoothForm.mpullback Φ Φ.contMDiff φ_E
  have hφ_top_coe : (φ_top : TauCeti.RoughForm 𝓘(ℝ, Euc (m + 1))
      (⊤ : TopologicalSpace.Opens (Euc (m + 1))) ℝ (m + 1)) =
      TauCeti.mpullback 𝓘(ℝ, Euc (m + 1)) 𝓘(ℝ, Euc (m + 1)) Subtype.val φ_E.1 := by
    dsimp only [φ_top]
    rw [TauCeti.SmoothForm.coe_mpullback, Diffeomorph.coe_ofTop]
  have hφ_top_supp : tsupport (α := Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) φ_top.1 ⊆
      Φ ⁻¹' tsupport (α := Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ) φ_E.1 := by
    rw [TauCeti.SmoothForm.coe_mpullback]
    exact TauCeti.RoughForm.tsupport_mpullback_subset_preimage Φ.continuous φ_E.1
  have hφ_top_cs : φ_top ∈ TauCeti.compactlySupportedForms 𝓘(ℝ, Euc (m + 1))
      (⊤ : TopologicalSpace.Opens (Euc (m + 1))) (m + 1) :=
    (TauCeti.mem_compactlySupportedForms 𝓘(ℝ, Euc (m + 1))).mpr
      ((Φ.toHomeomorph.isCompact_preimage.mpr hφ_supp).of_isClosed_subset
        (_root_.isClosed_tsupport _) hφ_top_supp)
  obtain ⟨φ_O, hφ_O⟩ :=
    (TauCeti.compactlySupportedForms.mem_range_extendByZero_iff (le_top : O ≤ ⊤)
      (φ := ⟨φ_top, hφ_top_cs⟩)).mpr fun x hx ↦ by
      have hx' := hφ_sub (hφ_top_supp hx)
      simpa [Φ, Diffeomorph.ofTop_apply] using hx'
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hk : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (Euc (m + 1)) := by simp
  let o := TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, Euc (m + 1))) b.toBasis.orientation hk
  have hO_int : TauCeti.integralTopForm (o.restrict O) φ_O.1.1 = 0 := by
    have h1 := TauCeti.integralTopForm_extendByZero o (le_top : O ≤ ⊤)
      ((TauCeti.mem_compactlySupportedForms 𝓘(ℝ, Euc (m + 1))).mp φ_O.2)
    have hext : TauCeti.RoughForm.extendByZero
        (⊤ : TopologicalSpace.Opens (Euc (m + 1))) φ_O.1.1 = φ_top.1 := by
      have hc := congrArg (fun f : TauCeti.compactlySupportedForms 𝓘(ℝ, Euc (m + 1))
          (⊤ : TopologicalSpace.Opens (Euc (m + 1))) (m + 1) ↦ f.1.1) hφ_O
      simpa only [TauCeti.compactlySupportedForms.coe_extendByZero] using hc
    rw [hext, hφ_top_coe] at h1
    have h2 := TauCeti.integralTopForm_mpullback_subtypeVal o
      (⊤ : TopologicalSpace.Opens (Euc (m + 1))) (φ := φ_E.1) (by simp)
    have hE_int := integralTopForm_stdVolumeForm_eq_zero hg_supp hg_int φ_E hφ_eq
    exact h1.symm.trans (h2.trans hE_int)
  have : PreconnectedSpace O := Subtype.preconnectedSpace (convex_openCube (m + 1)).isPreconnected
  have : BoundarylessManifold 𝓘(ℝ, Euc (m + 1)) O :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Euc (m + 1))) (n := ∞)
      (U := O)).boundarylessManifold (by simp)
  have : SigmaCompactSpace O := by
    have : SecondCountableTopology O := inferInstance
    have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (Euc (m + 1)) O
    infer_instance
  have hexact : φ_O.1 ∈ TauCeti.exactCompactlySupportedForms 𝓘(ℝ, Euc (m + 1)) O (m + 1) :=
    (TauCeti.mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero (o.restrict O)
      φ_O.2).mpr hO_int
  rw [TauCeti.exactCompactlySupportedForms_succ 𝓘(ℝ, Euc (m + 1)) m] at hexact
  obtain ⟨ψ_O, hψ_O_cs, hψ_O_eq⟩ := hexact
  let ψ_cs : TauCeti.compactlySupportedForms 𝓘(ℝ, Euc (m + 1)) O m := ⟨ψ_O, hψ_O_cs⟩
  let ψ_top := TauCeti.compactlySupportedForms.extendByZero (le_top : O ≤ ⊤) m ψ_cs
  refine ⟨ψ_top, ?_, ?_⟩
  · exact (TauCeti.compactlySupportedForms.mem_range_extendByZero_iff (le_top : O ≤ ⊤)
      (φ := ψ_top)).mp ⟨ψ_cs, rfl⟩
  · have hc := congrArg (fun f : TauCeti.compactlySupportedForms 𝓘(ℝ, Euc (m + 1))
        (⊤ : TopologicalSpace.Opens (Euc (m + 1))) (m + 1) ↦ f.1.1) hφ_O
    rw [TauCeti.compactlySupportedForms.coe_extendByZero] at hc
    have hmext : TauCeti.mextDeriv ψ_top.1.1 =
        TauCeti.RoughForm.extendByZero (⊤ : TopologicalSpace.Opens (Euc (m + 1)))
          (TauCeti.mextDeriv ψ_cs.1.1) := by
      have hd := congrArg (fun f : TauCeti.compactlySupportedForms 𝓘(ℝ, Euc (m + 1))
          (⊤ : TopologicalSpace.Opens (Euc (m + 1))) (m + 1) ↦ f.1.1)
        (TauCeti.compactlySupportedForms.mextDerivₗ_extendByZero (I := 𝓘(ℝ, Euc (m + 1)))
          (le_top : O ≤ ⊤) m ψ_cs)
      dsimp only [ψ_top]
      simpa only [TauCeti.compactlySupportedForms.coe_mextDerivₗ,
        TauCeti.mextDerivₗ_apply, TauCeti.compactlySupportedForms.coe_extendByZero] using hd
    have hψO : TauCeti.mextDeriv ψ_cs.1.1 = φ_O.1.1 := by
      have h1 := congrArg (fun f : TauCeti.SmoothForm 𝓘(ℝ, Euc (m + 1)) O ℝ (m + 1) ↦ f.1)
        hψ_O_eq
      rwa [TauCeti.mextDerivₗ_apply] at h1
    rw [hmext, hψO, hc]
    dsimp only [φ_top]
    rw [TauCeti.SmoothForm.coe_mpullback]

private lemma exists_compactSupported_primitive_openCube {m : ℕ} {g : Euc (m + 1) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openCube (m + 1)) (hg_int : ∫ y, g y = 0) :
    ∃ β : Euc (m + 1) → Euc (m + 1) [⋀^Fin m]→L[ℝ] ℝ,
      ContDiff ℝ ∞ β ∧ tsupport β ⊆ openCube (m + 1) ∧
        extDeriv β = fun y ↦ g y • stdVolumeForm (m + 1) := by
  let φ_fun : Euc (m + 1) → Euc (m + 1) [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
    fun y ↦ g y • stdVolumeForm (m + 1)
  have hφ_cd : ContDiff ℝ ∞ φ_fun := hg_cd.smul contDiff_const
  let φ_E : TauCeti.SmoothForm 𝓘(ℝ, Euc (m + 1)) (Euc (m + 1)) ℝ (m + 1) :=
    ⟨φ_fun, (TauCeti.isSmoothForm_modelSpace_iff.mpr hφ_cd).mem_smoothBundleForms⟩
  obtain ⟨ψ_top, hψ_sub, hψ_deriv⟩ :=
    exists_opens_primitive_openCube hg_supp hg_sub hg_int φ_E (fun _ ↦ rfl)
  let Φ : (⊤ : TopologicalSpace.Opens (Euc (m + 1))) ≃ₘ⟮𝓘(ℝ, Euc (m + 1)),
      𝓘(ℝ, Euc (m + 1))⟯ (Euc (m + 1)) := Diffeomorph.ofTop ⊤ rfl
  let β_form := TauCeti.SmoothForm.mpullback Φ.symm Φ.symm.contMDiff ψ_top.1
  refine ⟨β_form.1, TauCeti.isSmoothForm_modelSpace_iff.mp β_form.isSmoothForm,
    ?_, funext fun y ↦ ?_⟩
  · have hsub1 : tsupport (α := Euc (m + 1) [⋀^Fin m]→L[ℝ] ℝ) β_form.1 ⊆
        Φ.symm ⁻¹' tsupport (α := Euc (m + 1) [⋀^Fin m]→L[ℝ] ℝ) ψ_top.1.1 := by
      dsimp only [β_form]
      rw [TauCeti.SmoothForm.coe_mpullback]
      exact TauCeti.RoughForm.tsupport_mpullback_subset_preimage Φ.symm.continuous ψ_top.1.1
    intro y hy
    have hy' := hψ_sub (hsub1 hy)
    have hyeq : (Φ.symm y : Euc (m + 1)) = y := Diffeomorph.coe_ofTop_symm_apply y
    rwa [← hyeq]
  · rw [← TauCeti.mextDeriv_eq_extDeriv β_form.1 y]
    have h1 : TauCeti.mextDeriv β_form.1 =
        TauCeti.mpullback 𝓘(ℝ, Euc (m + 1)) 𝓘(ℝ, Euc (m + 1)) Φ.symm
          (TauCeti.mextDeriv ψ_top.1.1) := by
      dsimp only [β_form]
      rw [TauCeti.SmoothForm.coe_mpullback]
      have hψs : TauCeti.IsSmoothBundleForm 𝓘(ℝ, Euc (m + 1)) ℝ
          (Bundle.Trivial ↥(⊤ : TopologicalSpace.Opens (Euc (m + 1))) ℝ) 1 ψ_top.1.1 :=
        (TauCeti.isSmoothBundleForm_def 1 ψ_top.1.1).mpr (ψ_top.1.contMDiff.of_le (by simp))
      exact (TauCeti.mpullback_mextDeriv (Φ.symm.contMDiff.of_le (by simp)) hψs).symm
    rw [h1, hψ_deriv, TauCeti.mpullback_symm_mpullback (n := ∞) (by simp) Φ]

private lemma integral_mul_smoothedJacobian_eq_of_integral_eq {m : ℕ}
    {η : Euc (m + 1) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin (m + 1) → Set (Euc (m + 1))} (hU : IsTransverse U)
    {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → smoothedMap η U x ∉ openCube (m + 1))
    {g₁ g₂ : Euc (m + 1) → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₁_sub : tsupport g₁ ⊆ openCube (m + 1))
    (hg₂ : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂)
    (hg₂_sub : tsupport g₂ ⊆ openCube (m + 1))
    (hint : ∫ y, g₁ y = ∫ y, g₂ y) :
    ∫ z, g₁ (smoothedMap η U z) * smoothedJacobian η U z =
      ∫ z, g₂ (smoothedMap η U z) * smoothedJacobian η U z := by
  let E := Euc (m + 1)
  let F := smoothedMap η U
  have hUm : ∀ j, MeasurableSet (U j) := fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
  have hF_cd : ContDiff ℝ ∞ F := contDiff_smoothedMap hη hUm
  obtain ⟨β, hβ_cd, hβ_sub, hβ_deriv⟩ := exists_compactSupported_primitive_openCube
    (hg₁.sub hg₂) (hg₁_supp.sub hg₂_supp)
    ((tsupport_sub g₁ g₂).trans (union_subset hg₁_sub hg₂_sub))
    (by
      have hi1 : Integrable g₁ := hg₁.continuous.integrable_of_hasCompactSupport hg₁_supp
      have hi2 : Integrable g₂ := hg₂.continuous.integrable_of_hasCompactSupport hg₂_supp
      rw [integral_sub hi1 hi2, hint, sub_self])
  let γ : E → E [⋀^Fin m]→L[ℝ] ℝ := fun z ↦ (β (F z)).compContinuousLinearMap (fderiv ℝ F z)
  have hγ_cd : ContDiff ℝ ∞ γ :=
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (E := E) (F := E) (G := ℝ) (ι := Fin m) ∞).comp
      (hF_cd.fderiv_right (m := ∞) (by simp))).clm_apply (hβ_cd.comp hF_cd)
  have hγ_supp : HasCompactSupport γ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hRz
    apply Function.mem_support.mp hz
    have hnot : F z ∉ tsupport β := fun hmem ↦ hR z hRz.le (hβ_sub hmem)
    dsimp only [γ]
    rw [image_eq_zero_of_notMem_tsupport hnot]
    ext v; simp
  have hγ_deriv : extDeriv γ =
      fun z ↦ ((g₁ (F z) - g₂ (F z)) * smoothedJacobian η U z) • stdVolumeForm (m + 1) := by
    funext z
    have hpb := extDeriv_pullback (hβ_cd.differentiable (by simp) (F z))
      (hF_cd.contDiffAt (x := z)) (by simp)
    change extDeriv γ z = _ at hpb
    rw [hpb, hβ_deriv]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hsv := congrArg (fun (α : E [⋀^Fin (m + 1)]→L[ℝ] ℝ) ↦ α v)
      (stdVolumeForm_compContinuousLinearMap (fderiv ℝ F z))
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hsv
    rw [hsv, smoothedJacobian_def]; dsimp only [F]; ring
  have hint0 := integral_eq_zero_of_extDeriv_eq_smul hγ_cd hγ_supp hγ_deriv
  have hi (g : E → ℝ) (hg : ContDiff ℝ ∞ g) :
      Integrable (fun z ↦ g (F z) * smoothedJacobian η U z) :=
    ((hg.continuous.comp hF_cd.continuous).mul
      (contDiff_smoothedJacobian hη hUm).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothedJacobian hη hU).mul_left)
  have heq : (fun z ↦ (g₁ (F z) - g₂ (F z)) * smoothedJacobian η U z) =
      fun z ↦ g₁ (F z) * smoothedJacobian η U z - g₂ (F z) * smoothedJacobian η U z :=
    funext fun z ↦ sub_mul _ _ _
  rw [heq, integral_sub (hi g₁ hg₁) (hi g₂ hg₂), sub_eq_zero] at hint0
  exact hint0

private lemma sign_mul_abs_self (a : ℝ) : ((SignType.sign a : ℤ) : ℝ) * |a| = a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [sign_neg h, abs_of_neg h]; norm_num
  · simp
  · rw [sign_pos h, abs_of_pos h]; norm_num

private lemma integral_bump_mul_smoothedJacobian_eq_brouwerDegree {m : ℕ}
    {η : Euc (m + 1) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin (m + 1) → Set (Euc (m + 1))} (hU : IsTransverse U)
    {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → smoothedMap η U x ∉ openCube (m + 1)) :
    ∃ (p₀ : Euc (m + 1)) (ρ₁ : Euc (m + 1) → ℝ),
      p₀ ∈ openCube (m + 1) ∧ ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁ ∧
      tsupport ρ₁ ⊆ openCube (m + 1) ∧ (∫ y, ρ₁ y = 1) ∧
      ∫ z, ρ₁ (smoothedMap η U z) * smoothedJacobian η U z =
        (TauCeti.brouwerDegree (smoothedMap η U) (Metric.ball 0 R) p₀ : ℝ) := by
  let E := Euc (m + 1)
  let F := smoothedMap η U
  have hUm : ∀ j, MeasurableSet (U j) := fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
  have hF_cd : ContDiff ℝ ∞ F := contDiff_smoothedMap hη hUm
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by simp)
  have hF_cont : Continuous F := hF_cd.continuous
  have hdense : Dense (F '' {x | ¬ Function.Surjective (fderiv ℝ F x)})ᶜ :=
    hF_diff.dense_compl_image_criticalPoints rfl
  obtain ⟨p₀, hp₀_cube, hp₀_reg⟩ :=
    hdense.inter_open_nonempty (openCube (m + 1)) (isOpen_openCube (m + 1)) (nonempty_openCube _)
  have hp₀_fr : p₀ ∉ F '' frontier (Metric.ball 0 R) := by
    rintro ⟨x, hx, rfl⟩
    have hxs : x ∈ Metric.sphere (0 : E) R := Metric.frontier_ball_subset_sphere hx
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    exact hR x hxs.ge hp₀_cube
  have hderiv : ∀ x ∈ Metric.ball (0 : E) R, F x = p₀ → HasFDerivAt F (fderiv ℝ F x) x :=
    fun x _ _ ↦ (hF_diff x).hasFDerivAt
  have hdet : ∀ x ∈ Metric.ball (0 : E) R, F x = p₀ → (fderiv ℝ F x).det ≠ 0 := fun x _ hFx ↦ by
    apply det_ne_zero_of_surjective
    by_contra hns
    exact hp₀_reg ⟨x, hns, hFx⟩
  let hfin := TauCeti.finite_zeros_of_hasFDerivAt Metric.isOpen_ball Metric.isBounded_ball
    hF_cont.continuousOn hp₀_fr hderiv hdet
  let S : Finset E := hfin.toFinset
  have hS_mem (x : E) : x ∈ S ↔ x ∈ Metric.ball (0 : E) R ∧ F x = p₀ := by
    dsimp only [S]
    rw [Finite.mem_toFinset]
    rfl
  have hdeg : TauCeti.brouwerDegree F (Metric.ball 0 R) p₀ =
      ∑ x ∈ S, (SignType.sign (fderiv ℝ F x).det : ℤ) :=
    TauCeti.brouwerDegree_eq_sum_sign_det Metric.isOpen_ball Metric.isBounded_ball
      hF_cont.continuousOn hp₀_fr hderiv hdet
  have hW_ex (x : E) (hx : x ∈ S) : ∃ δ : ℝ, 0 < δ ∧
      Metric.ball x δ ⊆ Metric.ball 0 R ∧ InjOn F (Metric.ball x δ) ∧
      IsOpen (F '' Metric.ball x δ) ∧
      (∀ y ∈ S, y ≠ x → Metric.ball x δ ⊆ Metric.ball x (dist x y / 2)) ∧
      (∀ z ∈ Metric.ball x δ,
        SignType.sign (fderiv ℝ F z).det = SignType.sign (fderiv ℝ F x).det) := by
    have hx_zero := (hS_mem x).1 hx
    have hx_det : (fderiv ℝ F x).det ≠ 0 := hdet x hx_zero.1 hx_zero.2
    let f' := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero hx_det
    have hstrict : HasStrictFDerivAt F (f' : E →L[ℝ] E) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hF_cd.contDiffAt.hasStrictFDerivAt (hF_diff x).hasFDerivAt (by simp)
    let e := hstrict.toOpenPartialHomeomorph F
    have he_src : ∀ᶠ z in 𝓝 x, z ∈ e.source :=
      e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
    have hR_nhds : ∀ᶠ z in 𝓝 x, z ∈ Metric.ball (0 : E) R :=
      Metric.isOpen_ball.mem_nhds hx_zero.1
    have hsign_nhds : ∀ᶠ z in 𝓝 x,
        SignType.sign (fderiv ℝ F z).det = SignType.sign (fderiv ℝ F x).det := by
      have hdet_cont : Continuous (fun z : E ↦ (fderiv ℝ F z).det) :=
        ContinuousLinearMap.continuous_det.comp (hF_cd.continuous_fderiv (by simp))
      rcases lt_or_gt_of_ne hx_det with hneg | hpos
      · filter_upwards [(isOpen_Iio.preimage hdet_cont).mem_nhds hneg] with z hz
        rw [sign_neg hz, sign_neg hneg]
      · filter_upwards [(isOpen_Ioi.preimage hdet_cont).mem_nhds hpos] with z hz
        rw [sign_pos hz, sign_pos hpos]
    have hsep_nhds : ∀ᶠ z in 𝓝 x, ∀ y ∈ S, y ≠ x → z ∈ Metric.ball x (dist x y / 2) :=
      (Filter.eventually_all_finset S).mpr fun y _ ↦ by
        by_cases hyx : y = x
        · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hyx hne
        · exact Filter.Eventually.mono
            (Metric.ball_mem_nhds x (half_pos (dist_pos.mpr (Ne.symm hyx)))) fun _ hz _ ↦ hz
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.mem_nhds_iff.mp (he_src.and (hR_nhds.and (hsign_nhds.and hsep_nhds)))
    have hsub_src : Metric.ball x δ ⊆ e.source := fun z hz ↦ (hδ hz).1
    have he_coe : (e : E → E) = F := hstrict.toOpenPartialHomeomorph_coe
    refine ⟨δ, hδ_pos, fun z hz ↦ (hδ hz).2.1, ?_, ?_,
      fun y hy hyx z hz ↦ (hδ hz).2.2.2 y hy hyx, fun z hz ↦ (hδ hz).2.2.1⟩
    · have hinj := e.injOn.mono hsub_src
      rwa [he_coe] at hinj
    · have hopen := e.isOpen_image_of_subset_source Metric.isOpen_ball hsub_src
      rwa [he_coe] at hopen
  classical
  let δ (x : E) : ℝ := if hx : x ∈ S then (hW_ex x hx).choose else 1
  have hδ_pos (x : E) (hx : x ∈ S) : 0 < δ x := by
    dsimp only [δ]; split_ifs
    exact (hW_ex x hx).choose_spec.1
  let W (x : E) : Set E := Metric.ball x (δ x)
  have hW_inj (x : E) (hx : x ∈ S) : InjOn F (W x) := by
    dsimp only [W, δ]; split_ifs
    exact (hW_ex x hx).choose_spec.2.2.1
  have hW_open (x : E) (hx : x ∈ S) : IsOpen (F '' W x) := by
    dsimp only [W, δ]; split_ifs
    exact (hW_ex x hx).choose_spec.2.2.2.1
  have hW_sep (x : E) (hx : x ∈ S) :
      ∀ y ∈ S, y ≠ x → W x ⊆ Metric.ball x (dist x y / 2) := by
    dsimp only [W, δ]; split_ifs
    exact (hW_ex x hx).choose_spec.2.2.2.2.1
  have hW_sign (x : E) (hx : x ∈ S) :
      ∀ z ∈ W x, SignType.sign (fderiv ℝ F z).det = SignType.sign (fderiv ℝ F x).det := by
    dsimp only [W, δ]; split_ifs
    exact (hW_ex x hx).choose_spec.2.2.2.2.2
  have hW_disj : (S : Set E).Pairwise (Function.onFun Disjoint W) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_iff]
    intro z ⟨hzx, hzy⟩
    have h1 := hW_sep x hx y hy hxy.symm hzx
    have h2 := hW_sep y hy x hx hxy hzy
    rw [Metric.mem_ball] at h1 h2
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm] at h1
    rw [dist_comm y x] at h2
    linarith
  let U_W : Set E := ⋃ x ∈ S, W x
  have hU_W_open : IsOpen U_W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let K : Set E := Metric.closedBall 0 R \ U_W
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).diff hU_W_open
  have hp₀_not_K : p₀ ∈ (F '' K)ᶜ := by
    rintro ⟨x, ⟨hx_cb, hx_notU⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx_cb
    have hx_lt : ‖x‖ < R := by
      by_contra! hle
      exact hR x hle hp₀_cube
    have hx_S : x ∈ S :=
      (hS_mem x).2 ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx_lt, rfl⟩
    exact hx_notU (Set.mem_biUnion hx_S (Metric.mem_ball_self (hδ_pos x hx_S)))
  have hV_open : IsOpen (openCube (m + 1) ∩ (F '' K)ᶜ ∩ ⋂ x ∈ S, F '' W x) :=
    ((isOpen_openCube (m + 1)).inter (hK_comp.image hF_cont).isClosed.isOpen_compl).inter
      (S.finite_toSet.isOpen_biInter fun x hx ↦ hW_open x hx)
  have hp₀_mem_V : p₀ ∈ openCube (m + 1) ∩ (F '' K)ᶜ ∩ ⋂ x ∈ S, F '' W x := by
    refine ⟨⟨hp₀_cube, hp₀_not_K⟩, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
    exact ⟨x, Metric.mem_ball_self (hδ_pos x hx), ((hS_mem x).1 hx).2⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open p₀ hp₀_mem_V
  let hη₀ := (isRadialMollifier_iff _).mp (isRadialMollifier_canonicalMollifier (m + 1))
  let ρ₁ : E → ℝ := fun y ↦ (r ^ (m + 1))⁻¹ * canonicalMollifier (m + 1) (r⁻¹ • (y - p₀))
  have hρ₁_cd : ContDiff ℝ ∞ ρ₁ :=
    contDiff_const.mul (hη₀.1.comp ((contDiff_const (c := r⁻¹)).smul
      ((contDiff_id (𝕜 := ℝ)).sub contDiff_const)))
  have hρ₁_ball : tsupport ρ₁ ⊆ Metric.ball p₀ r := by
    let T : E → E := fun y ↦ r⁻¹ • (y - p₀)
    have hT_cont : Continuous T :=
      (continuous_const : Continuous fun _ : E ↦ r⁻¹).smul (continuous_id.sub continuous_const)
    have hsub1 : tsupport ρ₁ ⊆ T ⁻¹' tsupport (canonicalMollifier (m + 1)) :=
      closure_minimal (fun y hy ↦ by
        rw [Function.mem_support] at hy
        exact subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hy)))
        ((isClosed_tsupport _).preimage hT_cont)
    refine hsub1.trans fun y hy ↦ ?_
    have hyb := hη₀.2.1 hy
    rw [Metric.mem_ball, dist_zero_right] at hyb
    rw [Metric.mem_ball, dist_eq_norm]
    have hny : ‖T y‖ = r⁻¹ * ‖y - p₀‖ := by
      simp [T, norm_smul, abs_of_pos hr_pos]
    rwa [hny, inv_mul_lt_iff₀ hr_pos, mul_one] at hyb
  have hρ₁_supp : HasCompactSupport ρ₁ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall p₀ r) (isClosed_tsupport _)
      (hρ₁_ball.trans Metric.ball_subset_closedBall)
  have hρ₁_cube : tsupport ρ₁ ⊆ openCube (m + 1) := hρ₁_ball.trans fun _ hy ↦ (hr_sub hy).1.1
  have hρ₁_int : ∫ y, ρ₁ y = 1 := by
    simp only [ρ₁]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun y : E ↦ canonicalMollifier (m + 1) (r⁻¹ • y)) p₀,
      MeasureTheory.Measure.integral_comp_smul_of_nonneg volume (canonicalMollifier (m + 1)) r⁻¹
        (hR := (inv_pos.mpr hr_pos).le),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, hη₀.2.2.2.2, mul_one,
      inv_mul_cancel₀ (pow_ne_zero _ hr_pos.ne')]
  have hρ₁_UW : ∀ z ∉ U_W, ρ₁ (F z) * smoothedJacobian η U z = 0 := fun z hz ↦ by
    have hF_not : F z ∉ Metric.ball p₀ r := fun hmem ↦ by
      have hFz_cube : F z ∈ openCube (m + 1) := (hr_sub hmem).1.1
      have hFz_notK : F z ∉ F '' K := (hr_sub hmem).1.2
      have hz_lt : ‖z‖ < R := by
        by_contra! hle
        exact hR z hle hFz_cube
      exact hFz_notK ⟨z, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_lt.le, hz⟩, rfl⟩
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hF_not (hρ₁_ball hm), zero_mul]
  have hint_fn : Integrable (fun z ↦ ρ₁ (F z) * smoothedJacobian η U z) :=
    ((hρ₁_cd.continuous.comp hF_cont).mul
      (contDiff_smoothedJacobian hη hUm).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_smoothedJacobian hη hU).mul_left
  have hint_eq : ∫ z, ρ₁ (F z) * smoothedJacobian η U z =
      ∑ x ∈ S, ∫ z in W x, ρ₁ (F z) * smoothedJacobian η U z := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hρ₁_UW]
    exact MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_ball) hW_disj
      fun _ _ ↦ hint_fn.integrableOn
  have hterm (x : E) (hx : x ∈ S) :
      ∫ z in W x, ρ₁ (F z) * smoothedJacobian η U z =
        ((SignType.sign (fderiv ℝ F x).det : ℤ) : ℝ) := by
    have hcongr : EqOn (fun z ↦ ρ₁ (F z) * smoothedJacobian η U z)
        (fun z ↦ ((SignType.sign (fderiv ℝ F x).det : ℤ) : ℝ) *
          (|(fderiv ℝ F z).det| • ρ₁ (F z))) (W x) := fun z hz ↦ by
      have hj : smoothedJacobian η U z = (fderiv ℝ F z).det := by
        rw [smoothedJacobian_def]
      dsimp only
      rw [hj, smul_eq_mul]
      conv_lhs => rw [← sign_mul_abs_self (fderiv ℝ F z).det, hW_sign x hx z hz]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball hcongr,
      MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
        (fun z _ ↦ (hF_diff z).hasFDerivAt.hasFDerivWithinAt) (hW_inj x hx) ρ₁,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hy (Set.mem_iInter₂.mp (hr_sub (hρ₁_ball hm)).2 x hx)),
      hρ₁_int, mul_one]
  refine ⟨p₀, ρ₁, hp₀_cube, hρ₁_cd, hρ₁_supp, hρ₁_cube, hρ₁_int, ?_⟩
  rw [hint_eq, Finset.sum_congr rfl hterm, hdeg, Int.cast_sum]

/-! ### Main Brouwer degree and integrality theorems -/

/-- For a transverse family `U`, a radial mollifier `η`, a radius `R` outside which
`smoothedMap η U` avoids `(0, 1)^d`, and any target point `p ∈ (0, 1)^d`,
`intersectionNumberWith η U` equals the Brouwer degree `deg(smoothedMap η U, B(0, R), p)`. -/
theorem intersectionNumberWith_eq_brouwerDegree {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U)
    {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ →
      smoothedMap η U x ∉ {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Ioo (0 : ℝ) 1})
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Ioo (0 : ℝ) 1}) :
    intersectionNumberWith η U =
      (TauCeti.brouwerDegree (smoothedMap η U) (Metric.ball 0 R) p : ℝ) := by
  rcases d with _ | m
  · have hR_pos : 0 < R := by
      by_contra! hle
      exact hR 0 (by simpa using hle) (fun j ↦ Fin.elim0 j)
    have hU0 : U = halfSpaceFamily 0 := funext fun j ↦ Fin.elim0 j
    rw [hU0, intersectionNumberWith_halfSpaceFamily hη]
    have hF : smoothedMap η (halfSpaceFamily 0) = id :=
      funext fun x ↦ Subsingleton.elim _ _
    have hp0 : p ∈ Metric.ball (0 : Euc 0) R := by
      rw [Metric.mem_ball, dist_zero_right, Subsingleton.elim p 0, norm_zero]
      exact hR_pos
    rw [hF, TauCeti.brouwerDegree_id_of_mem Metric.isOpen_ball hp0]
    norm_num
  · have hUm : ∀ j, MeasurableSet (U j) :=
      fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
    let E := Euc (m + 1)
    let F := smoothedMap η U
    have hF_cont : Continuous F := (contDiff_smoothedMap hη hUm).continuous
    obtain ⟨p₀, ρ₁, hp₀_cube, hρ₁_cd, hρ₁_supp, hρ₁_sub, hρ₁_int, hdeg_eq⟩ :=
      integral_bump_mul_smoothedJacobian_eq_brouwerDegree hη hU hR
    let deg : ℝ := (TauCeti.brouwerDegree F (Metric.ball 0 R) p₀ : ℝ)
    let χ (n : ℕ) (t : ℝ) : ℝ :=
      Real.smoothTransition (((n : ℝ) + 5) * t - 1) *
        Real.smoothTransition (((n : ℝ) + 5) * (1 - t) - 1)
    have hχ_cd (n : ℕ) : ContDiff ℝ ∞ (χ n) :=
      ((Real.smoothTransition.contDiff (n := ⊤)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        ((Real.smoothTransition.contDiff (n := ⊤)).comp
          ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))
    have hχ_nonneg (n : ℕ) (t : ℝ) : 0 ≤ χ n t :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hχ_le_one (n : ℕ) (t : ℝ) : χ n t ≤ 1 := by
      nlinarith [Real.smoothTransition.nonneg (((n : ℝ) + 5) * t - 1),
        Real.smoothTransition.le_one (((n : ℝ) + 5) * t - 1),
        Real.smoothTransition.nonneg (((n : ℝ) + 5) * (1 - t) - 1),
        Real.smoothTransition.le_one (((n : ℝ) + 5) * (1 - t) - 1)]
    have hχ_zero_left (n : ℕ) {t : ℝ} (ht : t ≤ 1 / ((n : ℝ) + 5)) : χ n t = 0 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have hle : ((n : ℝ) + 5) * t - 1 ≤ 0 := by
        have := mul_le_mul_of_nonneg_left ht hpos.le
        rw [mul_one_div_cancel hpos.ne'] at this
        linarith
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
    have hχ_zero_right (n : ℕ) {t : ℝ} (ht : 1 - 1 / ((n : ℝ) + 5) ≤ t) : χ n t = 0 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have h1 : 1 - t ≤ 1 / ((n : ℝ) + 5) := by linarith
      have hle : ((n : ℝ) + 5) * (1 - t) - 1 ≤ 0 := by
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [mul_one_div_cancel hpos.ne'] at this
        linarith
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
    have hχ_one (n : ℕ) {t : ℝ} (ht1 : 2 / ((n : ℝ) + 5) ≤ t)
        (ht2 : t ≤ 1 - 2 / ((n : ℝ) + 5)) : χ n t = 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have ha : 1 ≤ ((n : ℝ) + 5) * t - 1 := by
        have := mul_le_mul_of_nonneg_left ht1 hpos.le
        rw [mul_div_cancel₀ _ hpos.ne'] at this
        linarith
      have hb : 1 ≤ ((n : ℝ) + 5) * (1 - t) - 1 := by
        have h1 : 2 / ((n : ℝ) + 5) ≤ 1 - t := by linarith
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [mul_div_cancel₀ _ hpos.ne'] at this
        linarith
      simp [χ, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb]
    have hχ_tendsto (t : ℝ) :
        Tendsto (fun n ↦ χ n t) atTop
          (𝓝 ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t)) := by
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / t)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (1 - t))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
        have hn1 : (2 : ℝ) / t < (n : ℝ) + 5 := by
          have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
          linarith [hN₁]
        have hn2 : (2 : ℝ) / (1 - t) < (n : ℝ) + 5 := by
          have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
          linarith [hN₂]
        refine (hχ_one n ?_ ?_).symm
        · rw [div_le_iff₀ (by positivity)]
          exact ((div_lt_iff₀ ht.1).mp hn1).le.trans_eq (mul_comm _ _)
        · have : 2 / ((n : ℝ) + 5) ≤ 1 - t := by
            rw [div_le_iff₀ (by positivity)]
            exact ((div_lt_iff₀ (sub_pos.mpr ht.2)).mp hn2).le.trans_eq (mul_comm _ _)
          linarith
      · rw [Set.indicator_of_notMem ht]
        have h0 : ∀ n, χ n t = 0 := fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
          rcases not_and_or.mp (Set.mem_Ioo.not.mp ht) with h | h
          · exact hχ_zero_left n (by linarith [not_lt.mp h])
          · exact hχ_zero_right n (by linarith [not_lt.mp h])
        simp [h0]
    have hχ_int_tendsto : Tendsto (fun n ↦ ∫ t : ℝ, χ n t) atTop (𝓝 1) := by
      let bound : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
      have hbound_int : Integrable bound :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
          measurableSet_Ioo
      have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence bound
        (fun n ↦ (hχ_cd n).continuous.aestronglyMeasurable) hbound_int
        (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg n t)]
          dsimp only [bound]
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
          · rw [Set.indicator_of_mem ht]; exact hχ_le_one n t
          · rw [Set.indicator_of_notMem ht]
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
            rcases not_and_or.mp (Set.mem_Ioo.not.mp ht) with h | h
            · exact (hχ_zero_left n (by linarith [not_lt.mp h])).le
            · exact (hχ_zero_right n (by linarith [not_lt.mp h])).le)
        (Filter.Eventually.of_forall hχ_tendsto)
      have hbi : ∫ t : ℝ, bound t = 1 := by
        simp [bound, integral_indicator measurableSet_Ioo]
      rwa [hbi] at hdom
    let g (n : ℕ) (y : E) : ℝ := ∏ j : Fin (m + 1), χ n (y j)
    have hg_cd (n : ℕ) : ContDiff ℝ ∞ (g n) :=
      contDiff_prod fun j _ ↦ (hχ_cd n).comp (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff
    have hg_sub (n : ℕ) : tsupport (g n) ⊆
        {y : E | ∀ j : Fin (m + 1),
          y j ∈ Set.Icc (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))} := by
      refine closure_minimal (fun y hy j ↦ ?_) ?_
      · rw [Function.mem_support] at hy
        have hnz : χ n (y j) ≠ 0 := fun h0 ↦ hy (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        exact ⟨by by_contra! h; exact hnz (hχ_zero_left n h.le),
          by by_contra! h; exact hnz (hχ_zero_right n h.le)⟩
      · rw [show {y : E | ∀ j : Fin (m + 1),
            y j ∈ Set.Icc (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))} =
          ⋂ j : Fin (m + 1), (EuclideanSpace.proj j) ⁻¹'
            Set.Icc (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5)) from by ext y; simp]
        exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
    have hg_cube (n : ℕ) : tsupport (g n) ⊆ openCube (m + 1) :=
      (hg_sub n).trans fun y hy j ↦
        ⟨lt_of_lt_of_le (by positivity) (hy j).1,
          lt_of_le_of_lt (hy j).2
            (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 5) by positivity])⟩
    have hg_supp (n : ℕ) : HasCompactSupport (g n) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (Real.sqrt (m + 1))) fun y hy ↦ ?_
      have hyc := (hg_cube n) (subset_tsupport _ hy)
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt <|
        (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (show (∑ _j : Fin (m + 1), (1 : ℝ)) = m + 1 by simp)
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [(hyc j).1, (hyc j).2]
    let c (n : ℕ) : ℝ := ∫ y : E, g n y
    have hc_eq (n : ℕ) : c n = (∫ t : ℝ, χ n t) ^ (m + 1) := by
      dsimp only [c, g]
      rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).integral_comp'
        (f := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
        (fun y : E ↦ ∏ j, χ n (y j))]
      simp only [MeasurableEquiv.toLp_apply]
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
      simp
    have hc_tendsto : Tendsto c atTop (𝓝 1) := by
      rw [show c = fun n ↦ (∫ t : ℝ, χ n t) ^ (m + 1) from funext hc_eq]
      simpa using hχ_int_tendsto.pow (m + 1)
    have hint_g_ev : ∀ᶠ n in atTop,
        ∫ z, g n (F z) * smoothedJacobian η U z = c n * deg := by
      filter_upwards [hc_tendsto.eventually_ne one_ne_zero] with n hcn
      have hnorm_eq : ∫ y, (c n)⁻¹ * g n y = 1 := by
        rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hcn]
      have hcomp := integral_mul_smoothedJacobian_eq_of_integral_eq hη hU hR
        ((contDiff_const.mul (hg_cd n)) : ContDiff ℝ ∞ (fun y ↦ (c n)⁻¹ * g n y))
        (hg_supp n).mul_left
        ((tsupport_comp_subset (mul_zero ((c n)⁻¹)) (g n)).trans (hg_cube n))
        hρ₁_cd hρ₁_supp hρ₁_sub (hnorm_eq.trans hρ₁_int.symm)
      rw [hdeg_eq] at hcomp
      have hlhs : ∫ z, ((c n)⁻¹ * g n (F z)) * smoothedJacobian η U z =
          (c n)⁻¹ * ∫ z, g n (F z) * smoothedJacobian η U z := by
        simp_rw [mul_assoc]
        exact MeasureTheory.integral_const_mul (c n)⁻¹ _
      rw [hlhs] at hcomp
      exact (inv_mul_eq_iff_eq_mul₀ hcn).mp hcomp
    have hint_g_tendsto :
        Tendsto (fun n ↦ ∫ z, g n (F z) * smoothedJacobian η U z) atTop
          (𝓝 (intersectionNumberWith η U)) := by
      rw [intersectionNumberWith_def]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun z ↦ ‖smoothedJacobian η U z‖)
        (fun n ↦ (((hg_cd n).continuous.comp hF_cont).mul
          (contDiff_smoothedJacobian hη hUm).continuous).aestronglyMeasurable)
        (integrable_smoothedJacobian hη hU).norm
        (fun n ↦ Filter.Eventually.of_forall fun z ↦ ?_)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg
          (Finset.prod_nonneg fun j _ ↦ hχ_nonneg n (F z j))]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Finset.prod_le_one₀ (fun j _ ↦ hχ_nonneg n (F z j))
            (fun j _ ↦ hχ_le_one n (F z j)))
      · by_cases hFz : F z ∈ openCube (m + 1)
        · have hprod : Tendsto (fun n ↦ g n (F z)) atTop (𝓝 1) := by
            have h1 : (1 : ℝ) = ∏ _j : Fin (m + 1), (1 : ℝ) := by simp
            rw [h1]
            exact tendsto_finsetProd _ fun j _ ↦ by
              simpa [Set.indicator_of_mem (hFz j)] using hχ_tendsto (F z j)
          simpa using hprod.mul_const (smoothedJacobian η U z)
        · have hj0 : smoothedJacobian η U z = 0 :=
            smoothedJacobian_eq_zero_of_notMem_openCube hη hUm hFz
          simp [hj0]
    have hdeg_eq_int : intersectionNumberWith η U = deg := by
      refine tendsto_nhds_unique hint_g_tendsto ?_
      have hlim : Tendsto (fun n ↦ c n * deg) atTop (𝓝 deg) := by
        simpa using hc_tendsto.mul_const deg
      exact hlim.congr' (hint_g_ev.mono fun _ h ↦ h.symm)
    rw [hdeg_eq_int]
    exact congrArg ((↑) : ℤ → ℝ)
      (brouwerDegree_smoothedMap_eq_of_mem_openCube hη hUm hR hp₀_cube hp)

/-- For a transverse family `U` and radial mollifier `η`, `intersectionNumberWith η U` is an
integer. -/
theorem exists_int_intersectionNumberWith {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ k : ℤ, intersectionNumberWith η U = k := by
  obtain ⟨R, -, hR⟩ := smoothedMap_notMem_openCube_of_norm_ge hη hU
  let p : Euc d := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hp : p ∈ openCube d := fun _ ↦ by norm_num
  exact ⟨TauCeti.brouwerDegree (smoothedMap η U) (Metric.ball 0 R) p,
    intersectionNumberWith_eq_brouwerDegree hη hU hR hp⟩

/-- For a transverse family `U`, the canonical intersection number `intersectionNumber U` is an
integer. -/
theorem exists_int_intersectionNumber {d : ℕ}
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ k : ℤ, intersectionNumber U = k := by
  rw [intersectionNumber_def]
  exact exists_int_intersectionNumberWith (isRadialMollifier_canonicalMollifier d) hU

end Papers.arxiv_2610_16208

end
