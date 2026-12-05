module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Sæbye Carøe, Mirza
   Karamehmedović, Pierre Maréchal, "Interpolating between Tikhonov regularization and
   spectral cutoff", arXiv:2602.09505 (v1), https://arxiv.org/abs/2602.09505v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Spectrum
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra
import TauCeti.Topology.ContinuousMap.CompactlySupported

/-!
# Self-Adjoint Multiplication Operator Spectral Theorem on Separable Hilbert Spaces

This file establishes under standard Lean axioms that every bounded self-adjoint operator
`A : F →L[𝕜] F` on a separable `RCLike` Hilbert space `F` is unitarily equivalent to a bounded
real multiplication operator on `Lp 𝕜 2 μ` for a sigma-finite (in fact finite) Borel measure `μ`
on the Polish Borel space `ℕ × ℝ`. When `A` is positive and injective, the multiplier
`σ : ℕ × ℝ → ℝ` can be chosen bounded, Borel measurable, and strictly positive everywhere.

## Main declarations

* `Papers.arxiv_2602_09505.exists_selfAdjoint_l2MultEquiv`: unitary equivalence of a bounded
  self-adjoint operator on a separable Hilbert space with a bounded real multiplication operator
  on `Lp 𝕜 2 μ` over `ℕ × ℝ`.
* `Papers.arxiv_2602_09505.exists_positive_injective_l2MultEquiv`: positive injective
  specialization yielding a strictly positive bounded Borel multiplier `σ : ℕ × ℝ → ℝ`.

## Source correspondence

* Spectral engine underlying the singular value expansion of injective bounded operators on
  separable Hilbert spaces in `main.tex` (Section 2.1).
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousMap TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace CompactlySupported ContinuousFunctionalCalculus lp

namespace Papers.arxiv_2602_09505

section CyclicModel

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Real-part projection `C(X, 𝕜) → C(X, ℝ)`. -/
private def reContMap {X : Type*} [TopologicalSpace X] (f : C(X, 𝕜)) : C(X, ℝ) :=
  ⟨fun x ↦ RCLike.re (f x), RCLike.continuous_re.comp f.continuous⟩

/-- Imaginary-part projection `C(X, 𝕜) → C(X, ℝ)`. -/
private def imContMap {X : Type*} [TopologicalSpace X] (f : C(X, 𝕜)) : C(X, ℝ) :=
  ⟨fun x ↦ RCLike.im (f x), RCLike.continuous_im.comp f.continuous⟩

@[simp]
private lemma reContMap_apply {X : Type*} [TopologicalSpace X] (f : C(X, 𝕜)) (x : X) :
    reContMap f x = RCLike.re (f x) := rfl

@[simp]
private lemma imContMap_apply {X : Type*} [TopologicalSpace X] (f : C(X, 𝕜)) (x : X) :
    imContMap f x = RCLike.im (f x) := rfl

private lemma im_eq_zero_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0) (z : 𝕜) :
    RCLike.im z = 0 := by
  have h := RCLike.I_im z; simp [hI] at h; exact h.symm

/-- Extension of the real continuous functional calculus `C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (F →L[𝕜] F)`
to a `𝕜`-linear `⋆`-algebra homomorphism `C(spectrum ℝ A, 𝕜) →⋆ₐ[𝕜] (F →L[𝕜] F)`. -/
private def cfcRCLikeHom {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    C(spectrum ℝ A, 𝕜) →⋆ₐ[𝕜] (F →L[𝕜] F) where
  toFun f := cfcHom hA (reContMap f) + (RCLike.I : 𝕜) • cfcHom hA (imContMap f)
  map_one' := by
    have hre : reContMap (1 : C(spectrum ℝ A, 𝕜)) = 1 := by ext x; simp
    have him : imContMap (1 : C(spectrum ℝ A, 𝕜)) = 0 := by ext x; simp
    rw [hre, him, map_one, map_zero, smul_zero, add_zero]
  map_mul' f g := by
    have hre : reContMap (f * g) = reContMap f * reContMap g - imContMap f * imContMap g := by
      ext x; simp [RCLike.mul_re]
    have him : imContMap (f * g) = reContMap f * imContMap g + imContMap f * reContMap g := by
      ext x; simp [RCLike.mul_im]
    by_cases hI : (RCLike.I : 𝕜) = 0
    · have himf : imContMap f = 0 := by ext x; simp [im_eq_zero_of_I_eq_zero hI]
      have himg : imContMap g = 0 := by ext x; simp [im_eq_zero_of_I_eq_zero hI]
      rw [hre, himf, himg, hI]; simp [map_mul]
    · have hII : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I_of_ne_zero hI
      rw [hre, him, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
      ext v
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add, map_smul,
        smul_add, smul_smul, hII, neg_one_smul]
      abel
  map_zero' := by
    have hre : reContMap (0 : C(spectrum ℝ A, 𝕜)) = 0 := by ext x; simp
    have him : imContMap (0 : C(spectrum ℝ A, 𝕜)) = 0 := by ext x; simp
    rw [hre, him, map_zero, smul_zero, add_zero]
  map_add' f g := by
    have hre : reContMap (f + g) = reContMap f + reContMap g := by ext x; simp
    have him : imContMap (f + g) = imContMap f + imContMap g := by ext x; simp
    rw [hre, him, map_add, map_add, smul_add]; abel
  commutes' c := by
    have hre : reContMap (algebraMap 𝕜 C(spectrum ℝ A, 𝕜) c) =
        algebraMap ℝ C(spectrum ℝ A, ℝ) (RCLike.re c) := by
      ext x; simp [Algebra.algebraMap_eq_smul_one]
    have him : imContMap (algebraMap 𝕜 C(spectrum ℝ A, 𝕜) c) =
        algebraMap ℝ C(spectrum ℝ A, ℝ) (RCLike.im c) := by
      ext x; simp [Algebra.algebraMap_eq_smul_one]
    rw [hre, him, AlgHomClass.commutes, AlgHomClass.commutes]
    ext v
    have h_alg (r : ℝ) : (algebraMap ℝ (F →L[𝕜] F) r) v = (r : 𝕜) • v := by
      rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul 𝕜 r,
        RCLike.algebraMap_eq_ofReal, _root_.smul_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
    rw [_root_.add_apply, _root_.smul_apply, h_alg, h_alg, Algebra.algebraMap_eq_smul_one,
      _root_.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      smul_smul, mul_comm (RCLike.I : 𝕜), ← add_smul, RCLike.re_add_im]
  map_star' f := by
    have hre : reContMap (star f) = reContMap f := by ext x; simp
    have him : imContMap (star f) = -imContMap f := by ext x; simp
    have hs1 : IsSelfAdjoint (cfcHom hA (reContMap f)) := cfcHom_predicate hA (reContMap f)
    have hs2 : IsSelfAdjoint (cfcHom hA (imContMap f)) := cfcHom_predicate hA (imContMap f)
    rw [hre, him, map_neg, smul_neg, star_add, hs1.star_eq, star_smul, hs2.star_eq]
    simp [RCLike.star_def, RCLike.conj_I, neg_smul]

private lemma cfcRCLikeHom_realToRCLike {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (g : C(spectrum ℝ A, ℝ)) :
    cfcRCLikeHom hA (g.realToRCLike 𝕜) = cfcHom hA g := by
  have hre : reContMap (g.realToRCLike 𝕜) = g := by ext x; simp
  have him : imContMap (g.realToRCLike 𝕜) = 0 := by ext x; simp
  simp [cfcRCLikeHom, hre, him]

omit [CompleteSpace F] in
/-- Coordinate continuous function `x ↦ (x : 𝕜)` on `spectrum ℝ A`. -/
private def coordContMap (A : F →L[𝕜] F) : C(spectrum ℝ A, 𝕜) :=
  ⟨fun x : spectrum ℝ A ↦ ((x : ℝ) : 𝕜), RCLike.continuous_ofReal.comp continuous_subtype_val⟩

omit [CompleteSpace F] in
@[simp]
private lemma coordContMap_apply (A : F →L[𝕜] F) (x : spectrum ℝ A) :
    coordContMap A x = ((x : ℝ) : 𝕜) := rfl

private lemma cfcRCLikeHom_coord {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    cfcRCLikeHom hA (coordContMap A) = A := by
  have hid : coordContMap (𝕜 := 𝕜) A =
      ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)).realToRCLike 𝕜 := by ext x; rfl
  rw [hid, cfcRCLikeHom_realToRCLike, cfcHom_id]

private lemma norm_sq_cfcRCLikeHom_apply {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (ξ : F) (f : C(spectrum ℝ A, 𝕜)) :
    ‖cfcRCLikeHom hA f ξ‖ ^ 2 = RCLike.re ⟪ξ, cfcRCLikeHom hA (star f * f) ξ⟫_𝕜 := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, ← map_star, ← map_mul]

/-- Positive functional on `C_c(spectrum ℝ A, ℝ)` associated with `ξ : F`. -/
private def diagFunctional {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    C_c(spectrum ℝ A, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun g : C_c(spectrum ℝ A, ℝ) ↦ RCLike.re ⟪ξ, cfcHom hA g.toContinuousMap ξ⟫_𝕜
      map_add' := fun g h ↦ by
        rw [CompactlySupportedContinuousMap.toContinuousMap_add, map_add,
          _root_.add_apply, inner_add_right, map_add]
      map_smul' := fun c g ↦ by
        rw [CompactlySupportedContinuousMap.toContinuousMap_smul, map_smul,
          ← IsScalarTower.algebraMap_smul 𝕜 c, RCLike.algebraMap_eq_ofReal,
          _root_.smul_apply, inner_smul_right]
        simp }
    fun (g : C_c(spectrum ℝ A, ℝ)) hg ↦ by
      have hpos_op : 0 ≤ cfcHom hA g.toContinuousMap := map_nonneg (cfcHom hA) fun x ↦ hg x
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos_op).re_inner_nonneg_right ξ

/-- Diagonal Riesz measure on `spectrum ℝ A` associated with `ξ : F`. -/
private def diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    Measure (spectrum ℝ A) :=
  RealRMK.rieszMeasure (diagFunctional hA ξ)

private instance isFiniteMeasure_diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    IsFiniteMeasure (diagMeasure hA ξ) := by
  dsimp [diagMeasure]; infer_instance

private instance regular_diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    (diagMeasure hA ξ).Regular := by
  dsimp [diagMeasure]; infer_instance

private lemma ofReal_integral_diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (g : C(spectrum ℝ A, ℝ)) :
    ((∫ x, g x ∂(diagMeasure hA ξ) : ℝ) : 𝕜) = ⟪ξ, cfcHom hA g ξ⟫_𝕜 := by
  have h : ∫ x, g x ∂(diagMeasure hA ξ) = RCLike.re ⟪ξ, cfcHom hA g ξ⟫_𝕜 :=
    RealRMK.integral_rieszMeasure (diagFunctional hA ξ) ⟨g, .of_compactSpace _⟩
  rw [h]
  exact RCLike.conj_eq_iff_re.mp
    ((inner_conj_symm _ _).trans ((cfcHom_predicate hA g).isSymmetric ξ ξ))

private lemma integral_diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    ∫ x, f x ∂(diagMeasure hA ξ) = ⟪ξ, cfcRCLikeHom hA f ξ⟫_𝕜 := by
  let φ : C(spectrum ℝ A, 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun h := ⟪ξ, cfcRCLikeHom hA h ξ⟫_𝕜
      map_add' h₁ h₂ := by simp [map_add, inner_add_right]
      map_smul' c h₁ := by simp [map_smul, inner_smul_right] }
  exact (φ.apply_eq_integral_of_forall_realToRCLike
    (fun g ↦ by
      change ⟪ξ, cfcRCLikeHom hA (g.realToRCLike 𝕜) ξ⟫_𝕜 = _
      rw [cfcRCLikeHom_realToRCLike, ofReal_integral_diagMeasure]) f).symm

private lemma diagMeasure_univ_eq {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    diagMeasure hA ξ Set.univ = ENNReal.ofReal (‖ξ‖ ^ 2) := by
  have h1 := integral_diagMeasure hA ξ 1
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K] at h1
  have hre := congrArg RCLike.re h1
  simp only [ContinuousMap.one_apply, integral_const, Measure.real,
    RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re, RCLike.re_ofReal_pow] at hre
  rw [← ENNReal.ofReal_toReal (measure_ne_top (diagMeasure hA ξ) Set.univ), hre]

private lemma integral_norm_sq_diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    ∫ x, ‖f x‖ ^ 2 ∂(diagMeasure hA ξ) = ‖cfcRCLikeHom hA f ξ‖ ^ 2 := by
  let sqMap : C(spectrum ℝ A, ℝ) :=
    ⟨fun x ↦ ‖f x‖ ^ 2, (continuous_norm.comp f.continuous).pow 2⟩
  have hsf : star f * f = sqMap.realToRCLike 𝕜 := by
    ext x; simp [sqMap, RCLike.star_def, RCLike.conj_mul]
  rw [norm_sq_cfcRCLikeHom_apply, hsf, cfcRCLikeHom_realToRCLike]
  simpa [sqMap] using congrArg RCLike.re (ofReal_integral_diagMeasure hA ξ sqMap)

private lemma norm_cfcRCLikeHom_eq_norm_toLp {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    ‖cfcRCLikeHom hA f ξ‖ = ‖ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f‖ := by
  have hsq : ‖ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f‖ ^ 2 =
      ∫ x, ‖f x‖ ^ 2 ∂(diagMeasure hA ξ) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def]
    have hcoe := ContinuousMap.coeFn_toLp (p := 2) (μ := diagMeasure hA ξ) (𝕜 := 𝕜) f
    have hint_eq : ∫ x, ⟪(ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f) x,
        (ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f) x⟫_𝕜 ∂(diagMeasure hA ξ) =
        ∫ x, ((‖f x‖ ^ 2 : ℝ) : 𝕜) ∂(diagMeasure hA ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [hint_eq]
    have hf_int : Integrable (fun x : spectrum ℝ A ↦ ‖f x‖ ^ 2) (diagMeasure hA ξ) :=
      ((continuous_norm.comp f.continuous).pow 2).integrable_of_compactSpace
    simpa using ((RCLike.reCLM (K := 𝕜)).integral_comp_comm (hf_int.ofReal (𝕜 := 𝕜))).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq.trans
    (integral_norm_sq_diagMeasure hA ξ f)).symm

/-- Evaluation linear map `f ↦ Φ(f)ξ` from `C(spectrum ℝ A, 𝕜)` into `F`. -/
private def cfcOrbitMap {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    C(spectrum ℝ A, 𝕜) →ₗ[𝕜] F where
  toFun f := cfcRCLikeHom hA f ξ
  map_add' f g := by simp [map_add]
  map_smul' c f := by simp [map_smul]

/-- Closed cyclic subspace generated by `A` and `ξ : F`. -/
private def cyclicSubspace {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) : Submodule 𝕜 F :=
  (LinearMap.range (cfcOrbitMap hA ξ)).topologicalClosure

private instance completeSpace_cyclicSubspace {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    CompleteSpace (cyclicSubspace hA ξ) :=
  Submodule.topologicalClosure.completeSpace _

private lemma self_mem_cyclicSubspace {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    ξ ∈ cyclicSubspace hA ξ :=
  Submodule.le_topologicalClosure _ ⟨1, by simp [cfcOrbitMap]⟩

private lemma cfcRCLikeHom_mem_cyclicSubspace {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    cfcRCLikeHom hA f ξ ∈ cyclicSubspace hA ξ :=
  Submodule.le_topologicalClosure _ ⟨f, rfl⟩

/-- `cfcOrbitMap` restricted to land in `cyclicSubspace hA ξ`. -/
private def cfcOrbitToCyclic {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    C(spectrum ℝ A, 𝕜) →ₗ[𝕜] cyclicSubspace hA ξ :=
  (cfcOrbitMap hA ξ).codRestrict (cyclicSubspace hA ξ) (cfcRCLikeHom_mem_cyclicSubspace hA ξ)

private lemma denseRange_toLp_diagMeasure {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    DenseRange ((ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 :
      C(spectrum ℝ A, 𝕜) →L[𝕜] Lp 𝕜 2 (diagMeasure hA ξ)).toLinearMap) := by
  change DenseRange (ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 :
    C(spectrum ℝ A, 𝕜) →L[𝕜] Lp 𝕜 2 (diagMeasure hA ξ))
  exact ContinuousMap.toLp_denseRange (α := spectrum ℝ A) (E := 𝕜) (p := 2)
    (diagMeasure hA ξ) 𝕜 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

/-- Linear isometry from `Lp 𝕜 2 (diagMeasure hA ξ)` into `cyclicSubspace hA ξ`. -/
private def cyclicIsometry {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    Lp 𝕜 2 (diagMeasure hA ξ) →ₗᵢ[𝕜] cyclicSubspace hA ξ :=
  (cfcOrbitToCyclic hA ξ).extendOfIsometry (denseRange_toLp_diagMeasure hA ξ) fun f ↦
    norm_cfcRCLikeHom_eq_norm_toLp hA ξ f

@[simp]
private lemma cyclicIsometry_toLp {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    (cyclicIsometry hA ξ (ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f) : F) =
      cfcRCLikeHom hA f ξ :=
  congrArg Subtype.val <| LinearMap.extendOfIsometry_eq (cfcOrbitToCyclic hA ξ)
    (denseRange_toLp_diagMeasure hA ξ) (fun g ↦ norm_cfcRCLikeHom_eq_norm_toLp hA ξ g) f

/-- Unitary equivalence between `Lp 𝕜 2 (diagMeasure hA ξ)` and `cyclicSubspace hA ξ`. -/
private def cyclicUnitary {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    Lp 𝕜 2 (diagMeasure hA ξ) ≃ₗᵢ[𝕜] cyclicSubspace hA ξ :=
  LinearIsometryEquiv.ofSurjective (cyclicIsometry hA ξ) <| by
    intro y
    have hclosed : IsClosed (Set.range (cyclicIsometry hA ξ)) :=
      (cyclicIsometry hA ξ).isometry.isUniformInducing.isComplete_range.isClosed
    have hy_cl : (y : F) ∈ closure (Set.range fun f : C(spectrum ℝ A, 𝕜) ↦ cfcRCLikeHom hA f ξ) :=
      y.2
    have hsub : y ∈ closure (Set.range fun f : C(spectrum ℝ A, 𝕜) ↦
        (⟨cfcRCLikeHom hA f ξ, cfcRCLikeHom_mem_cyclicSubspace hA ξ f⟩ : cyclicSubspace hA ξ)) := by
      rw [Metric.mem_closure_iff] at hy_cl ⊢
      intro ε hε
      obtain ⟨_, ⟨f, rfl⟩, hf⟩ := hy_cl ε hε
      exact ⟨⟨cfcRCLikeHom hA f ξ, cfcRCLikeHom_mem_cyclicSubspace hA ξ f⟩, ⟨f, rfl⟩, hf⟩
    refine closure_minimal ?_ hclosed hsub
    rintro _ ⟨f, rfl⟩
    exact ⟨ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f, Subtype.ext (cyclicIsometry_toLp hA ξ f)⟩

@[simp]
private lemma cyclicUnitary_toLp {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    (cyclicUnitary hA ξ (ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f) : F) =
      cfcRCLikeHom hA f ξ :=
  cyclicIsometry_toLp hA ξ f

private lemma spectrum_abs_le_opNorm {A : F →L[𝕜] F} (x : spectrum ℝ A) :
    |(x : ℝ)| ≤ ‖A‖ := by
  rcases subsingleton_or_nontrivial F with hsub | _
  · exfalso
    exact x.2 ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · have hle := spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem 𝕜 x.2)
    rwa [RCLike.norm_ofReal] at hle

private lemma memLp_coord_mul {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (h : Lp 𝕜 2 (diagMeasure hA ξ)) :
    MemLp (fun x : spectrum ℝ A ↦ ((x : ℝ) : 𝕜) * h x) 2 (diagMeasure hA ξ) := by
  have h_top : MemLp (fun x : spectrum ℝ A ↦ ((x : ℝ) : 𝕜)) ∞ (diagMeasure hA ξ) :=
    memLp_top_of_bound
      (RCLike.continuous_ofReal.comp continuous_subtype_val).aestronglyMeasurable ‖A‖
      (.of_forall fun x ↦ by rw [RCLike.norm_ofReal]; exact spectrum_abs_le_opNorm x)
  exact h_top.mul (Lp.memLp h)

/-- Bounded coordinate multiplication operator `(h x ↦ (x : ℝ) • h x)` on
`Lp 𝕜 2 (diagMeasure hA ξ)`. -/
private def cyclicCoordMult {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F) :
    Lp 𝕜 2 (diagMeasure hA ξ) →L[𝕜] Lp 𝕜 2 (diagMeasure hA ξ) :=
  LinearMap.mkContinuous
    { toFun h := (memLp_coord_mul hA ξ h).toLp _
      map_add' h₁ h₂ := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
        simp only [Pi.add_apply, hx, mul_add]
      map_smul' c h := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c h] with x hx
        simp only [Pi.smul_apply, hx, smul_eq_mul, mul_left_comm] }
    ‖A‖ fun h ↦ by
      change ‖(memLp_coord_mul hA ξ h).toLp _‖ ≤ ‖A‖ * ‖h‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle' : eLpNorm (fun x : spectrum ℝ A ↦ ((x : ℝ) : 𝕜) * h x) 2 (diagMeasure hA ξ) ≤
          ‖A‖₊ • eLpNorm h 2 (diagMeasure hA ξ) :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          (memLp_coord_mul hA ξ h).aestronglyMeasurable
          (.of_forall fun x ↦ by
            change ‖((x : ℝ) : 𝕜) * h x‖ ≤ ‖A‖ * ‖h x‖
            rw [norm_mul, RCLike.norm_ofReal]
            exact mul_le_mul_of_nonneg_right (spectrum_abs_le_opNorm x) (norm_nonneg _)) 2
      have hle : eLpNorm (fun x : spectrum ℝ A ↦ ((x : ℝ) : 𝕜) * h x) 2 (diagMeasure hA ξ) ≤
          (‖A‖₊ : ℝ≥0∞) * eLpNorm h 2 (diagMeasure hA ξ) := by
        rwa [ENNReal.smul_def, smul_eq_mul] at hle'
      calc (eLpNorm (fun x : spectrum ℝ A ↦ ((x : ℝ) : 𝕜) * h x) 2 (diagMeasure hA ξ)).toReal
          ≤ ((‖A‖₊ : ℝ≥0∞) * eLpNorm h 2 (diagMeasure hA ξ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top h)) hle
        _ = ‖A‖ * (eLpNorm h 2 (diagMeasure hA ξ)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]

private lemma cyclicCoordMult_coeFn {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (h : Lp 𝕜 2 (diagMeasure hA ξ)) :
    ⇑(cyclicCoordMult hA ξ h) =ᵐ[diagMeasure hA ξ] fun x ↦ ((x : ℝ) : 𝕜) * h x :=
  MemLp.coeFn_toLp (memLp_coord_mul hA ξ h)

private lemma cyclicCoordMult_toLp {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (f : C(spectrum ℝ A, 𝕜)) :
    cyclicCoordMult hA ξ (ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f) =
      ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 (coordContMap A * f) := by
  rw [Lp.ext_iff]
  filter_upwards [cyclicCoordMult_coeFn hA ξ (ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f),
    ContinuousMap.coeFn_toLp (p := 2) (μ := diagMeasure hA ξ) (𝕜 := 𝕜) f,
    ContinuousMap.coeFn_toLp (p := 2) (μ := diagMeasure hA ξ) (𝕜 := 𝕜) (coordContMap A * f)]
    with x hx hf hcf
  rw [hx, hf, hcf, ContinuousMap.mul_apply, coordContMap_apply]

/-- `cyclicUnitary` intertwines `A` with coordinate multiplication on
`Lp 𝕜 2 (diagMeasure hA ξ)`. -/
private lemma apply_cyclicUnitary_eq {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (ξ : F)
    (h : Lp 𝕜 2 (diagMeasure hA ξ)) :
    A (cyclicUnitary hA ξ h) = (cyclicUnitary hA ξ (cyclicCoordMult hA ξ h) : F) := by
  refine (denseRange_toLp_diagMeasure hA ξ).induction_on h (isClosed_eq
    (A.continuous.comp ((cyclicSubspace hA ξ).subtypeL.continuous.comp
      (cyclicUnitary hA ξ).continuous))
    ((cyclicSubspace hA ξ).subtypeL.continuous.comp
      ((cyclicUnitary hA ξ).continuous.comp (cyclicCoordMult hA ξ).continuous))) ?_
  intro f
  let u := ContinuousMap.toLp 2 (diagMeasure hA ξ) 𝕜 f
  change A (cyclicUnitary hA ξ u) = (cyclicUnitary hA ξ (cyclicCoordMult hA ξ u) : F)
  rw [cyclicCoordMult_toLp, cyclicUnitary_toLp, cyclicUnitary_toLp, map_mul,
    cfcRCLikeHom_coord hA, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Orthogonality lemma: if `η ∈ (cyclicSubspace hA ξ)ᗮ`, then the cyclic subspaces of `ξ` and `η`
are mutually orthogonal. -/
private lemma cyclicSubspace_isOrtho {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) {ξ η : F}
    (hη : η ∈ (cyclicSubspace hA ξ)ᗮ) :
    (cyclicSubspace hA ξ).IsOrtho (cyclicSubspace hA η) := by
  rw [Submodule.IsOrtho]
  have horth_eq : (cyclicSubspace hA η)ᗮ = (LinearMap.range (cfcOrbitMap hA η))ᗮ :=
    Submodule.orthogonal_closure _
  rw [horth_eq]
  intro u hu
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨g, rfl⟩
  change ⟪cfcRCLikeHom hA g η, u⟫_𝕜 = 0
  have hu' : ∀ v ∈ cyclicSubspace hA ξ, ⟪v, cfcRCLikeHom hA g η⟫_𝕜 = 0 := by
    intro v hv
    have hclosed : IsClosed {w : F | ⟪w, cfcRCLikeHom hA g η⟫_𝕜 = 0} :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    refine closure_minimal ?_ hclosed hv
    rintro _ ⟨f, rfl⟩
    change ⟪cfcRCLikeHom hA f ξ, cfcRCLikeHom hA g η⟫_𝕜 = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    exact Submodule.inner_right_of_mem_orthogonal
      (cfcRCLikeHom_mem_cyclicSubspace hA ξ (star g * f)) hη
  rw [← inner_eq_zero_symm]
  exact hu' u hu

end CyclicModel

section ExhaustionAndAssembly

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Inductive pair `(M_n, hM_n)` for countable orthogonal cyclic exhaustion of a separable
Hilbert space `F`. -/
private def cyclicExhaustionStep [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    ℕ → Σ M : Submodule 𝕜 F, PLift (CompleteSpace M)
  | 0 => ⟨⊥, .up inferInstance⟩
  | n + 1 =>
    let prev := cyclicExhaustionStep hA n
    let M := prev.1
    let _ : CompleteSpace M := prev.2.down
    let ξ := Mᗮ.starProjection (denseSeq F n)
    ⟨(M ⊔ cyclicSubspace hA ξ).topologicalClosure,
      .up (Submodule.topologicalClosure.completeSpace _)⟩

/-- Cumulative closed subspace `M_n` at step `n` of the cyclic exhaustion. -/
private def exhaustionSubmodule [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (n : ℕ) : Submodule 𝕜 F := (cyclicExhaustionStep hA n).1

private instance completeSpace_exhaustionSubmodule [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) : CompleteSpace (exhaustionSubmodule hA n) :=
  (cyclicExhaustionStep hA n).2.down

/-- `n`-th orthogonal cyclic generator `ξ_n = P_{M_n^⊥}(denseSeq F n)`. -/
private def exhaustionGen [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) (n : ℕ) : F :=
  (exhaustionSubmodule hA n)ᗮ.starProjection (denseSeq F n)

private lemma exhaustionSubmodule_zero [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    exhaustionSubmodule hA 0 = ⊥ := rfl

private lemma exhaustionSubmodule_succ [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (n : ℕ) : exhaustionSubmodule hA (n + 1) =
      (exhaustionSubmodule hA n ⊔ cyclicSubspace hA (exhaustionGen hA n)).topologicalClosure := rfl

private lemma exhaustionGen_mem_orthogonal [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) : exhaustionGen hA n ∈ (exhaustionSubmodule hA n)ᗮ :=
  Submodule.starProjection_apply_mem _ _

private lemma exhaustionSubmodule_mono [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    Monotone (exhaustionSubmodule hA) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [exhaustionSubmodule_succ]; exact le_sup_left.trans (Submodule.le_topologicalClosure _)

private lemma cyclicSubspace_le_exhaustionSubmodule_succ [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) :
    cyclicSubspace hA (exhaustionGen hA n) ≤ exhaustionSubmodule hA (n + 1) := by
  rw [exhaustionSubmodule_succ]; exact le_sup_right.trans (Submodule.le_topologicalClosure _)

private lemma denseSeq_mem_exhaustionSubmodule_succ [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) : denseSeq F n ∈ exhaustionSubmodule hA (n + 1) := by
  let M := exhaustionSubmodule hA n
  have hdecomp : denseSeq F n = M.starProjection (denseSeq F n) + exhaustionGen hA n := by
    simp [exhaustionGen, M, Submodule.starProjection_orthogonal_val]
  rw [hdecomp]
  exact Submodule.add_mem _
    (exhaustionSubmodule_mono hA (Nat.le_succ n) (Submodule.starProjection_apply_mem _ _))
    (cyclicSubspace_le_exhaustionSubmodule_succ hA n (self_mem_cyclicSubspace hA _))

private lemma exhaustionSubmodule_le_closure_iSup [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) : exhaustionSubmodule hA n ≤
      (⨆ k : ℕ, cyclicSubspace hA (exhaustionGen hA k)).topologicalClosure := by
  induction n with
  | zero => rw [exhaustionSubmodule_zero]; exact bot_le
  | succ n ih =>
    rw [exhaustionSubmodule_succ]
    refine Submodule.topologicalClosure_minimal _ (sup_le ih ?_)
      (Submodule.isClosed_topologicalClosure _)
    exact (le_iSup (fun k : ℕ ↦ cyclicSubspace hA (exhaustionGen hA k)) n).trans
      (Submodule.le_topologicalClosure _)

/-- Scaled generator `(2⁻¹) ^ (n + 1) * (‖ξ_n‖ + 1)⁻¹ • ξ_n` so that the summed diagonal measure on
`ℕ × ℝ` is finite (and hence sigma-finite) without altering cyclic subspaces. -/
private def scaledExhaustionGen [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (n : ℕ) : F :=
  let ξ := exhaustionGen hA n
  (((2⁻¹ : ℝ) ^ (n + 1) * (‖ξ‖ + 1)⁻¹ : ℝ) : 𝕜) • ξ

private lemma cyclicSubspace_scaledExhaustionGen [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) :
    cyclicSubspace hA (scaledExhaustionGen hA n) = cyclicSubspace hA (exhaustionGen hA n) := by
  set c : 𝕜 := (((2⁻¹ : ℝ) ^ (n + 1) * (‖exhaustionGen hA n‖ + 1)⁻¹ : ℝ) : 𝕜)
  have hpos : 0 < (2⁻¹ : ℝ) ^ (n + 1) * (‖exhaustionGen hA n‖ + 1)⁻¹ := by positivity
  have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
  have hrange : LinearMap.range (cfcOrbitMap hA (c • exhaustionGen hA n)) =
      LinearMap.range (cfcOrbitMap hA (exhaustionGen hA n)) := by
    ext v; constructor
    · rintro ⟨f, rfl⟩; exact ⟨c • f, by simp [cfcOrbitMap, map_smul]⟩
    · rintro ⟨f, rfl⟩
      exact ⟨c⁻¹ • f, by simp [cfcOrbitMap, map_smul, smul_smul, inv_mul_cancel₀ hc]⟩
  simp only [cyclicSubspace, scaledExhaustionGen, c, hrange]

private lemma norm_scaledExhaustionGen_le [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) :
    ‖scaledExhaustionGen hA n‖ ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
  set ξ := exhaustionGen hA n
  have hpos : 0 ≤ (2⁻¹ : ℝ) ^ (n + 1) * (‖ξ‖ + 1)⁻¹ := by positivity
  rw [scaledExhaustionGen, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hpos, mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  linarith [norm_nonneg ξ]

private lemma orthogonalFamily_cyclicSubspace_scaledGen [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) :
    OrthogonalFamily 𝕜 (fun n : ℕ ↦ cyclicSubspace hA (scaledExhaustionGen hA n))
      (fun n : ℕ ↦ (cyclicSubspace hA (scaledExhaustionGen hA n)).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro i j hij
  dsimp only [Function.onFun]
  rw [cyclicSubspace_scaledExhaustionGen, cyclicSubspace_scaledExhaustionGen]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact cyclicSubspace_isOrtho hA <| Submodule.orthogonal_le
      ((cyclicSubspace_le_exhaustionSubmodule_succ hA i).trans (exhaustionSubmodule_mono hA hlt))
      (exhaustionGen_mem_orthogonal hA j)
  · exact (cyclicSubspace_isOrtho hA <| Submodule.orthogonal_le
      ((cyclicSubspace_le_exhaustionSubmodule_succ hA j).trans (exhaustionSubmodule_mono hA hgt))
      (exhaustionGen_mem_orthogonal hA i)).symm

private lemma isHilbertSum_scaledGen [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    IsHilbertSum 𝕜 (fun n : ℕ ↦ cyclicSubspace hA (scaledExhaustionGen hA n))
      (fun n : ℕ ↦ (cyclicSubspace hA (scaledExhaustionGen hA n)).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_cyclicSubspace_scaledGen hA) ?_
  rw [iSup_congr (cyclicSubspace_scaledExhaustionGen hA)]
  intro x _
  have hsub : Set.range (denseSeq F) ⊆
      ((⨆ n : ℕ, cyclicSubspace hA (exhaustionGen hA n)).topologicalClosure : Set F) := by
    rintro _ ⟨n, rfl⟩
    exact exhaustionSubmodule_le_closure_iSup hA (n + 1)
      (denseSeq_mem_exhaustionSubmodule_succ hA n)
  have hcl := closure_mono hsub (denseRange_denseSeq F x)
  rwa [(Submodule.isClosed_topologicalClosure _).closure_eq] at hcl

/-- Measurable embedding `x ↦ (n, (x : ℝ))` of `spectrum ℝ A` into the `n`-th slice of `ℕ × ℝ`. -/
private def sliceEmbed (A : F →L[𝕜] F) (n : ℕ) (x : spectrum ℝ A) : ℕ × ℝ := (n, (x : ℝ))

private lemma measurableEmbedding_sliceEmbed (A : F →L[𝕜] F) (n : ℕ) :
    MeasurableEmbedding (sliceEmbed A n) := by
  have hcpct : IsCompact (spectrum ℝ A) :=
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) A
  exact (measurableEmbedding_prodMk_left n).comp
    (MeasurableEmbedding.subtype_coe hcpct.isClosed.measurableSet)

/-- `n`-th slice pushforward measure on `ℕ × ℝ`. -/
private def sliceMeasure [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (n : ℕ) : Measure (ℕ × ℝ) :=
  Measure.map (sliceEmbed A n) (diagMeasure hA (scaledExhaustionGen hA n))

/-- Countable sum of slice diagonal measures on `ℕ × ℝ`. -/
private def spectralSumMeasure [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    Measure (ℕ × ℝ) := Measure.sum (sliceMeasure hA)

private lemma sliceMeasure_le_spectralSumMeasure [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ) : sliceMeasure hA n ≤ spectralSumMeasure hA :=
  Measure.le_sum (sliceMeasure hA) n

private instance isFiniteMeasure_spectralSumMeasure [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) :
    IsFiniteMeasure (spectralSumMeasure hA) := by
  constructor
  rw [spectralSumMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun n : ℕ ↦ sliceMeasure hA n Set.univ) ≤
      fun n : ℕ ↦ ENNReal.ofReal ((4⁻¹ : ℝ) ^ (n + 1)) := by
    intro n
    dsimp only [sliceMeasure]
    rw [Measure.map_apply (measurableEmbedding_sliceEmbed A n).measurable MeasurableSet.univ,
      Set.preimage_univ, diagMeasure_univ_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := norm_scaledExhaustionGen_le hA n
    have hpow : ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2 = (4⁻¹ : ℝ) ^ (n + 1) := by
      rw [pow_right_comm]; norm_num
    exact (sq_le_sq' (by linarith [norm_nonneg (scaledExhaustionGen hA n)]) hle).trans_eq hpow
  calc ∑' n : ℕ, sliceMeasure hA n Set.univ
      ≤ ∑' n : ℕ, ENNReal.ofReal ((4⁻¹ : ℝ) ^ (n + 1)) := tsum_le_tsum hterm
    _ < ∞ := by
      have hsum : Summable (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ (n + 1)) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
          (add_left_injective 1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top

/-- Pullback of `h : Lp 𝕜 2 (spectralSumMeasure hA)` to the `n`-th slice. -/
private lemma memLp_slicePullback [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (h : Lp 𝕜 2 (spectralSumMeasure hA)) (n : ℕ) :
    MemLp ((h : ℕ × ℝ → 𝕜) ∘ sliceEmbed A n) 2 (diagMeasure hA (scaledExhaustionGen hA n)) := by
  rw [← (measurableEmbedding_sliceEmbed A n).memLp_map_measure_iff]
  exact (Lp.memLp h).mono_measure (sliceMeasure_le_spectralSumMeasure hA n)

private lemma hasSum_slicePullback_sq [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (h : Lp 𝕜 2 (spectralSumMeasure hA)) :
    HasSum (fun n : ℕ ↦ ‖(memLp_slicePullback hA h n).toLp _‖ ^ 2) (‖h‖ ^ 2) := by
  have hint : Integrable (fun p : ℕ × ℝ ↦ ‖h p‖ ^ 2) (spectralSumMeasure hA) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ p, ‖h p‖ ^ 2 ∂(sliceMeasure hA n))
      (∫ p, ‖h p‖ ^ 2 ∂(spectralSumMeasure hA)) :=
    hasSum_integral_measure hint
  have hnorm_h : ‖h‖ ^ 2 = ∫ p, ‖h p‖ ^ 2 ∂(spectralSumMeasure hA) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def]
    have heq : ∫ p, ⟪h p, h p⟫_𝕜 ∂(spectralSumMeasure hA) =
        ∫ p, ((‖h p‖ ^ 2 : ℝ) : 𝕜) ∂(spectralSumMeasure hA) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [heq]
    simpa using ((RCLike.reCLM (K := 𝕜)).integral_comp_comm (hint.ofReal (𝕜 := 𝕜))).symm
  have hterm : ∀ n : ℕ, ‖(memLp_slicePullback hA h n).toLp _‖ ^ 2 =
      ∫ p, ‖h p‖ ^ 2 ∂(sliceMeasure hA n) := by
    intro n
    set hn := (memLp_slicePullback hA h n).toLp _
    have hcoe := MemLp.coeFn_toLp (memLp_slicePullback hA h n)
    have hint_n : Integrable (fun x : spectrum ℝ A ↦ ‖h (sliceEmbed A n x)‖ ^ 2)
        (diagMeasure hA (scaledExhaustionGen hA n)) :=
      (memLp_two_iff_integrable_sq_norm
        (memLp_slicePullback hA h n).aestronglyMeasurable).mp (memLp_slicePullback hA h n)
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def]
    have heq : ∫ x, ⟪hn x, hn x⟫_𝕜 ∂(diagMeasure hA (scaledExhaustionGen hA n)) =
        ∫ x, ((‖h (sliceEmbed A n x)‖ ^ 2 : ℝ) : 𝕜)
          ∂(diagMeasure hA (scaledExhaustionGen hA n)) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, Function.comp_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [heq]
    have hre : RCLike.re (∫ x, ((‖h (sliceEmbed A n x)‖ ^ 2 : ℝ) : 𝕜)
        ∂(diagMeasure hA (scaledExhaustionGen hA n))) =
        ∫ x, ‖h (sliceEmbed A n x)‖ ^ 2 ∂(diagMeasure hA (scaledExhaustionGen hA n)) := by
      simpa using ((RCLike.reCLM (K := 𝕜)).integral_comp_comm (hint_n.ofReal (𝕜 := 𝕜))).symm
    rw [hre]
    exact ((measurableEmbedding_sliceEmbed A n).integral_map (fun p : ℕ × ℝ ↦ ‖h p‖ ^ 2)).symm
  rw [hnorm_h]
  exact hsum_int.congr_fun hterm

private lemma memℓp_slicePullback [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (h : Lp 𝕜 2 (spectralSumMeasure hA)) :
    Memℓp (fun n : ℕ ↦ (memLp_slicePullback hA h n).toLp _) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), h2]
  simpa [Real.rpow_two] using (hasSum_slicePullback_sq hA h).summable

/-- Direct-sum decomposition linear isometry from `Lp 𝕜 2 (spectralSumMeasure hA)` to the Hilbert
direct sum `lp (fun n ↦ Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) 2`. -/
private def l2SumToLpIso [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    Lp 𝕜 2 (spectralSumMeasure hA) →ₗᵢ[𝕜]
      lp (fun n : ℕ ↦ Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) 2 where
  toFun h := ⟨fun n ↦ (memLp_slicePullback hA h n).toLp _, memℓp_slicePullback hA h⟩
  map_add' h₁ h₂ := Subtype.ext <| funext fun n ↦ by
    change (memLp_slicePullback hA (h₁ + h₂) n).toLp _ =
      (memLp_slicePullback hA h₁ n).toLp _ + (memLp_slicePullback hA h₂ n).toLp _
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    have hadd_ae : ∀ᵐ p ∂sliceMeasure hA n, (h₁ + h₂) p = h₁ p + h₂ p :=
      (Lp.coeFn_add h₁ h₂).filter_mono (ae_mono (sliceMeasure_le_spectralSumMeasure hA n))
    exact (MeasurableEmbedding.ae_map_iff (measurableEmbedding_sliceEmbed A n)).mp hadd_ae
  map_smul' c h := Subtype.ext <| funext fun n ↦ by
    change (memLp_slicePullback hA (c • h) n).toLp _ = c • (memLp_slicePullback hA h n).toLp _
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    have hsm_ae : ∀ᵐ p ∂sliceMeasure hA n, (c • h) p = c • h p :=
      (Lp.coeFn_smul c h).filter_mono (ae_mono (sliceMeasure_le_spectralSumMeasure hA n))
    exact (MeasurableEmbedding.ae_map_iff (measurableEmbedding_sliceEmbed A n)).mp hsm_ae
  norm_map' h := by
    let w : lp (fun n : ℕ ↦ Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) 2 :=
      ⟨fun n ↦ (memLp_slicePullback hA h n).toLp _, memℓp_slicePullback hA h⟩
    change ‖w‖ = ‖h‖
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg h)).mp ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hw_sum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    rw [h2, Real.rpow_two] at hw_sum
    simp_rw [Real.rpow_two] at hw_sum
    exact hw_sum.trans (hasSum_slicePullback_sq hA h).tsum_eq

@[simp]
private lemma l2SumToLpIso_apply [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (h : Lp 𝕜 2 (spectralSumMeasure hA)) (n : ℕ) :
    l2SumToLpIso hA h n = (memLp_slicePullback hA h n).toLp _ := rfl

/-- Extension of `g : Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))` by zero outside the
`n`-th slice of `ℕ × ℝ`. -/
private def sliceZeroExtend [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (n : ℕ) (g : Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) : ℕ × ℝ → 𝕜 :=
  Function.extend (sliceEmbed A n) (fun x ↦ g x) 0

private lemma sliceZeroExtend_apply_same [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ)
    (g : Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) (x : spectrum ℝ A) :
    sliceZeroExtend hA n g (sliceEmbed A n x) = g x :=
  (measurableEmbedding_sliceEmbed A n).injective.extend_apply _ _ x

private lemma sliceZeroExtend_apply_ne [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) {n m : ℕ} (hnm : m ≠ n)
    (g : Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) (x : spectrum ℝ A) :
    sliceZeroExtend hA n g (sliceEmbed A m x) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨_, hy⟩; exact hnm (congrArg Prod.fst hy).symm

private lemma memLp_sliceZeroExtend [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A)
    (n : ℕ) (g : Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) :
    MemLp (sliceZeroExtend hA n g) 2 (spectralSumMeasure hA) := by
  have haesm : AEStronglyMeasurable (sliceZeroExtend hA n g) (spectralSumMeasure hA) := by
    refine AEStronglyMeasurable.sum_measure fun m ↦ ?_
    rw [sliceMeasure, (measurableEmbedding_sliceEmbed A m).aestronglyMeasurable_map_iff]
    by_cases hmn : m = n
    · subst hmn
      have heq : sliceZeroExtend hA m g ∘ sliceEmbed A m = fun x ↦ g x :=
        funext (sliceZeroExtend_apply_same hA m g)
      rw [heq]
      exact Lp.aestronglyMeasurable g
    · have heq : sliceZeroExtend hA n g ∘ sliceEmbed A m = 0 :=
        funext (sliceZeroExtend_apply_ne hA hmn g)
      rw [heq]
      exact aestronglyMeasurable_zero
  rw [memLp_two_iff_integrable_sq_norm haesm]
  refine integrable_sum_measure (fun m ↦ ?_) ?_
  · rw [sliceMeasure, (measurableEmbedding_sliceEmbed A m).integrable_map_iff]
    by_cases hmn : m = n
    · subst hmn
      have heq : (fun p ↦ ‖sliceZeroExtend hA m g p‖ ^ 2) ∘ sliceEmbed A m =
          fun x ↦ ‖g x‖ ^ 2 := by ext x; simp [sliceZeroExtend_apply_same]
      rw [heq]
      exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    · have heq : (fun p ↦ ‖sliceZeroExtend hA n g p‖ ^ 2) ∘ sliceEmbed A m = 0 := by
        ext x; simp [sliceZeroExtend_apply_ne hA hmn]
      rw [heq]
      exact integrable_zero _ _ _
  · refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
    have hmn : m ≠ n := Finset.notMem_singleton.mp hm
    rw [sliceMeasure, (measurableEmbedding_sliceEmbed A m).integral_map]
    simp [sliceZeroExtend_apply_ne hA hmn]

private lemma l2SumToLpIso_toLp_sliceZeroExtend [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (n : ℕ)
    (g : Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) :
    l2SumToLpIso hA ((memLp_sliceZeroExtend hA n g).toLp _) = lp.single 2 n g := by
  refine lp.ext <| funext fun m ↦ ?_
  rw [l2SumToLpIso_apply]
  have hcoe : ∀ᵐ p ∂sliceMeasure hA m,
      ((memLp_sliceZeroExtend hA n g).toLp _) p = sliceZeroExtend hA n g p :=
    (MemLp.coeFn_toLp (memLp_sliceZeroExtend hA n g)).filter_mono
      (ae_mono (sliceMeasure_le_spectralSumMeasure hA m))
  have hcoe_pull : ∀ᵐ x ∂diagMeasure hA (scaledExhaustionGen hA m),
      ((memLp_sliceZeroExtend hA n g).toLp _) (sliceEmbed A m x) =
        sliceZeroExtend hA n g (sliceEmbed A m x) :=
    (MeasurableEmbedding.ae_map_iff (measurableEmbedding_sliceEmbed A m)).mp hcoe
  by_cases hmn : m = n
  · subst hmn
    rw [lp.single_apply_self, Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
      (memLp_slicePullback hA ((memLp_sliceZeroExtend hA m g).toLp _) m), hcoe_pull]
      with x hx₁ hx₂
    rw [hx₁, Function.comp_apply, hx₂, sliceZeroExtend_apply_same]
  · rw [lp.single_apply, Pi.single_eq_of_ne hmn, Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
      (memLp_slicePullback hA ((memLp_sliceZeroExtend hA n g).toLp _) m), hcoe_pull,
      Lp.coeFn_zero 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA m))]
      with x hx₁ hx₂ hz
    rw [hx₁, Function.comp_apply, hx₂, sliceZeroExtend_apply_ne hA hmn, hz, Pi.zero_apply]

/-- Unitary equivalence between `Lp 𝕜 2 (spectralSumMeasure hA)` and the `ℓ²` direct sum of
slice `L²` spaces. -/
private def l2SumUnitary [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    Lp 𝕜 2 (spectralSumMeasure hA) ≃ₗᵢ[𝕜]
      lp (fun n : ℕ ↦ Lp 𝕜 2 (diagMeasure hA (scaledExhaustionGen hA n))) 2 :=
  LinearIsometryEquiv.ofSurjective (l2SumToLpIso hA) <| by
    intro w
    have hclosed : IsClosed (Set.range (l2SumToLpIso hA)) :=
      (l2SumToLpIso hA).isometry.isUniformInducing.isComplete_range.isClosed
    refine hclosed.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) w)
      (Eventually.of_forall fun s ↦ ?_)
    refine ⟨∑ n ∈ s, (memLp_sliceZeroExtend hA n (w n)).toLp _, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ l2SumToLpIso_toLp_sliceZeroExtend hA n (w n)

private lemma memℓp_lpCongr {ι : Type*} {E G : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] G i) (x : lp E 2) :
    Memℓp (fun i ↦ e i (x i)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), h2]
  have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [h2] at hx
  simpa [(e _).norm_map] using hx

/-- Coordinatewise `LinearIsometryEquiv` between `lp E 2` and `lp G 2`. -/
private def lpCongrLinearIsometryEquiv {ι : Type*} {E G : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] G i) :
    lp E 2 ≃ₗᵢ[𝕜] lp G 2 where
  toFun x := ⟨fun i ↦ e i (x i), memℓp_lpCongr e x⟩
  invFun y := ⟨fun i ↦ (e i).symm (y i), memℓp_lpCongr (fun i ↦ (e i).symm) y⟩
  map_add' x₁ x₂ := Subtype.ext <| funext fun i ↦ (e i).map_add (x₁ i) (x₂ i)
  map_smul' c x := Subtype.ext <| funext fun i ↦ (e i).map_smul c (x i)
  left_inv x := Subtype.ext <| funext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := Subtype.ext <| funext fun i ↦ (e i).apply_symm_apply (y i)
  norm_map' x := by
    let y : lp G 2 := ⟨fun i ↦ e i (x i), memℓp_lpCongr e x⟩
    change ‖y‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
    have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    rw [h2, Real.rpow_two] at hy hx
    rw [hy, hx]
    congr 1 with i
    simp [y, (e i).norm_map]

/-- Unitary equivalence `Lp 𝕜 2 (spectralSumMeasure hA) ≃ₗᵢ[𝕜] F` for self-adjoint `A`. -/
private def spectralUnitary [SeparableSpace F] {A : F →L[𝕜] F} (hA : IsSelfAdjoint A) :
    Lp 𝕜 2 (spectralSumMeasure hA) ≃ₗᵢ[𝕜] F :=
  (l2SumUnitary hA).trans <|
    (lpCongrLinearIsometryEquiv fun n ↦ cyclicUnitary hA (scaledExhaustionGen hA n)).trans
      (isHilbertSum_scaledGen hA).linearIsometryEquiv.symm

omit [CompleteSpace F] in
/-- Bounded Borel multiplier `σ₀(n, t) = t` for `|t| ≤ ‖A‖` and `0` otherwise. -/
private def selfAdjointMultiplier (A : F →L[𝕜] F) (p : ℕ × ℝ) : ℝ :=
  if |p.2| ≤ ‖A‖ then p.2 else 0

omit [CompleteSpace F] in
private lemma measurable_selfAdjointMultiplier (A : F →L[𝕜] F) :
    Measurable (selfAdjointMultiplier A) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    measurable_snd measurable_const

omit [CompleteSpace F] in
private lemma abs_selfAdjointMultiplier_le (A : F →L[𝕜] F) (p : ℕ × ℝ) :
    |selfAdjointMultiplier A p| ≤ ‖A‖ := by
  dsimp [selfAdjointMultiplier]
  split_ifs with h
  · exact h
  · simp

private lemma selfAdjointMultiplier_sliceEmbed (A : F →L[𝕜] F) (n : ℕ) (x : spectrum ℝ A) :
    selfAdjointMultiplier A (sliceEmbed A n x) = (x : ℝ) := by
  dsimp [selfAdjointMultiplier, sliceEmbed]
  rw [ite_eq_left_iff]
  intro hnot
  exact absurd (spectrum_abs_le_opNorm x) hnot

omit [CompleteSpace F] in
private lemma memLp_top_selfAdjointMultiplier (A : F →L[𝕜] F) (μ : Measure (ℕ × ℝ)) :
    MemLp (selfAdjointMultiplier A) ∞ μ :=
  memLp_top_of_bound (measurable_selfAdjointMultiplier A).aestronglyMeasurable ‖A‖
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_selfAdjointMultiplier_le A p)

omit [CompleteSpace F] in
private lemma memLp_two_selfAdjointMultiplier_mul (A : F →L[𝕜] F) (μ : Measure (ℕ × ℝ))
    (h : Lp 𝕜 2 μ) :
    MemLp (fun p : ℕ × ℝ ↦ (selfAdjointMultiplier A p : 𝕜) * h p) 2 μ := by
  have h_top : MemLp (fun p : ℕ × ℝ ↦ (selfAdjointMultiplier A p : 𝕜)) ∞ μ :=
    memLp_top_of_bound
      (RCLike.continuous_ofReal.measurable.comp
        (measurable_selfAdjointMultiplier A)).aestronglyMeasurable ‖A‖
      (.of_forall fun p ↦ by rw [RCLike.norm_ofReal]; exact abs_selfAdjointMultiplier_le A p)
  exact h_top.mul (Lp.memLp h)

private lemma l2SumToLpIso_selfAdjointMultiplier_mul [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (h : Lp 𝕜 2 (spectralSumMeasure hA)) (n : ℕ) :
    l2SumToLpIso hA ((memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h).toLp _) n =
      cyclicCoordMult hA (scaledExhaustionGen hA n) (l2SumToLpIso hA h n) := by
  set Mh := (memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h).toLp _
  rw [l2SumToLpIso_apply, l2SumToLpIso_apply, Lp.ext_iff]
  have hcoe_M : ∀ᵐ p ∂sliceMeasure hA n, Mh p = (selfAdjointMultiplier A p : 𝕜) * h p :=
    (MemLp.coeFn_toLp (memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h)).filter_mono
      (ae_mono (sliceMeasure_le_spectralSumMeasure hA n))
  have hpull_M : ∀ᵐ x ∂diagMeasure hA (scaledExhaustionGen hA n),
      Mh (sliceEmbed A n x) =
        (selfAdjointMultiplier A (sliceEmbed A n x) : 𝕜) * h (sliceEmbed A n x) :=
    (MeasurableEmbedding.ae_map_iff (measurableEmbedding_sliceEmbed A n)).mp hcoe_M
  filter_upwards [MemLp.coeFn_toLp (memLp_slicePullback hA Mh n), hpull_M,
    cyclicCoordMult_coeFn hA (scaledExhaustionGen hA n) ((memLp_slicePullback hA h n).toLp _),
    MemLp.coeFn_toLp (memLp_slicePullback hA h n)] with x hx₁ hx₂ hx₃ hx₄
  rw [hx₁, Function.comp_apply, hx₂, selfAdjointMultiplier_sliceEmbed, hx₃, hx₄,
    Function.comp_apply]

private lemma apply_spectralUnitary_eq [SeparableSpace F] {A : F →L[𝕜] F}
    (hA : IsSelfAdjoint A) (h : Lp 𝕜 2 (spectralSumMeasure hA)) :
    A (spectralUnitary hA h) =
      spectralUnitary hA
        ((memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h).toLp _) := by
  set Mh := (memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h).toLp _
  let U := l2SumUnitary hA
  let C := lpCongrLinearIsometryEquiv fun n ↦ cyclicUnitary hA (scaledExhaustionGen hA n)
  let S := isHilbertSum_scaledGen hA
  have hS_h : HasSum (fun n : ℕ ↦ (C (U h) n : F)) (spectralUnitary hA h) :=
    S.hasSum_linearIsometryEquiv_symm (C (U h))
  have hS_Mh : HasSum (fun n : ℕ ↦ (C (U Mh) n : F)) (spectralUnitary hA Mh) :=
    S.hasSum_linearIsometryEquiv_symm (C (U Mh))
  have hA_sum : HasSum (fun n : ℕ ↦ A (C (U h) n : F)) (A (spectralUnitary hA h)) :=
    hS_h.mapL A
  have hterm : (fun n : ℕ ↦ A (C (U h) n : F)) = fun n : ℕ ↦ (C (U Mh) n : F) := by
    ext n
    change A (cyclicUnitary hA (scaledExhaustionGen hA n) (l2SumToLpIso hA h n)) =
      (cyclicUnitary hA (scaledExhaustionGen hA n) (l2SumToLpIso hA Mh n) : F)
    rw [l2SumToLpIso_selfAdjointMultiplier_mul, apply_cyclicUnitary_eq]
  rw [hterm] at hA_sum
  exact hA_sum.unique hS_Mh

/-- Every bounded self-adjoint operator `A : F →L[𝕜] F` on a separable `RCLike` Hilbert space `F`
is unitarily equivalent to a bounded Borel real multiplication operator on `Lp 𝕜 2 μ` for a finite
(hence sigma-finite) Borel measure `μ` on the Polish Borel space `ℕ × ℝ`. -/
theorem exists_selfAdjoint_l2MultEquiv [SeparableSpace F] (A : F →L[𝕜] F) (hA : IsSelfAdjoint A) :
    ∃ (μ : Measure (ℕ × ℝ)) (_ : IsFiniteMeasure μ) (_ : SigmaFinite μ)
      (V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F) (σ₀ : ℕ × ℝ → ℝ),
      Measurable σ₀ ∧ MemLp σ₀ ∞ μ ∧ MemLp (fun p ↦ (σ₀ p : 𝕜)) ∞ μ ∧
      (∀ p, |σ₀ p| ≤ ‖A‖) ∧
      (∀ h : Lp 𝕜 2 μ, ∀ᵐ p ∂μ, (V.symm (A (V h))) p = (σ₀ p : 𝕜) * h p) := by
  refine ⟨spectralSumMeasure hA, inferInstance, inferInstance, spectralUnitary hA,
    selfAdjointMultiplier A, measurable_selfAdjointMultiplier A,
    memLp_top_selfAdjointMultiplier A _, ?_, abs_selfAdjointMultiplier_le A, fun h ↦ ?_⟩
  · exact memLp_top_of_bound
      (RCLike.continuous_ofReal.measurable.comp
        (measurable_selfAdjointMultiplier A)).aestronglyMeasurable ‖A‖
      (.of_forall fun p ↦ by rw [RCLike.norm_ofReal]; exact abs_selfAdjointMultiplier_le A p)
  · have heq : (spectralUnitary hA).symm (A (spectralUnitary hA h)) =
        (memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h).toLp _ := by
      rw [apply_spectralUnitary_eq hA h, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact MemLp.coeFn_toLp (memLp_two_selfAdjointMultiplier_mul A (spectralSumMeasure hA) h)

/-! ### Positive Injective Specialization -/

private lemma spectrum_nonneg_of_isPositive {A : F →L[𝕜] F} (hpos : A.IsPositive)
    (x : spectrum ℝ A) : 0 ≤ (x : ℝ) :=
  spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos) x.2

private lemma ae_spectralSumMeasure_mem_Icc [SeparableSpace F] {A : F →L[𝕜] F}
    (hpos : A.IsPositive) :
    ∀ᵐ p ∂(spectralSumMeasure hpos.isSelfAdjoint), 0 ≤ p.2 ∧ p.2 ≤ ‖A‖ := by
  rw [spectralSumMeasure, Measure.ae_sum_iff]
  intro n
  have hmeas : MeasurableSet {p : ℕ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ ‖A‖} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  rw [sliceMeasure, ae_map_iff (measurableEmbedding_sliceEmbed A n).measurable.aemeasurable hmeas]
  exact Eventually.of_forall fun x ↦
    ⟨spectrum_nonneg_of_isPositive hpos x, (le_abs_self _).trans (spectrum_abs_le_opNorm x)⟩

private lemma spectralSumMeasure_zero_fiber_eq_zero [SeparableSpace F] {A : F →L[𝕜] F}
    (hpos : A.IsPositive) (hinj : Function.Injective A) :
    spectralSumMeasure hpos.isSelfAdjoint (Set.univ ×ˢ ({0} : Set ℝ)) = 0 := by
  let hA := hpos.isSelfAdjoint
  let μ := spectralSumMeasure hA
  let V := spectralUnitary hA
  let S : Set (ℕ × ℝ) := Set.univ ×ˢ ({0} : Set ℝ)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton 0)
  by_contra hne
  have hfin : μ S ≠ ∞ := measure_ne_top μ S
  let ind : Lp 𝕜 2 μ := indicatorConstLp 2 hS_meas hfin (1 : 𝕜)
  have hind_ne : ind ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul] at hn
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hne hfin) _).ne' hn
  have hV_ne : V ind ≠ 0 := fun h0 ↦ hind_ne (V.injective (by simpa using h0))
  have hAV_zero : A (V ind) = 0 := by
    apply V.symm.injective
    rw [map_zero, Lp.ext_iff]
    have hmult : ∀ᵐ p ∂μ, (V.symm (A (V ind))) p = (selfAdjointMultiplier A p : 𝕜) * ind p := by
      have heq : V.symm (A (V ind)) = (memLp_two_selfAdjointMultiplier_mul A μ ind).toLp _ := by
        rw [apply_spectralUnitary_eq hA ind, LinearIsometryEquiv.symm_apply_apply]
      rw [heq]
      exact MemLp.coeFn_toLp (memLp_two_selfAdjointMultiplier_mul A μ ind)
    filter_upwards [hmult, indicatorConstLp_coeFn (p := 2) (hs := hS_meas) (hμs := hfin)
      (c := (1 : 𝕜)), Lp.coeFn_zero 𝕜 2 μ] with p hp hind hz
    rw [hp, hind, hz, Pi.zero_apply]
    by_cases hpS : p ∈ S
    · rcases hpS with ⟨_, hp0⟩
      rw [Set.mem_singleton_iff] at hp0
      simp [selfAdjointMultiplier, hp0]
    · simp [Set.indicator_of_notMem hpS]
  exact hV_ne (hinj (by rw [hAV_zero, map_zero]))

omit [CompleteSpace F] in
/-- Strictly positive bounded Borel multiplier for a positive injective operator `A`:
`σ(n, t) = t` when `0 < t ≤ ‖A‖`, and `1` otherwise. -/
private def posInjectiveMultiplier (A : F →L[𝕜] F) (p : ℕ × ℝ) : ℝ :=
  if 0 < p.2 ∧ p.2 ≤ ‖A‖ then p.2 else 1

omit [CompleteSpace F] in
private lemma measurable_posInjectiveMultiplier (A : F →L[𝕜] F) :
    Measurable (posInjectiveMultiplier A) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
    measurable_snd measurable_const

omit [CompleteSpace F] in
private lemma posInjectiveMultiplier_pos (A : F →L[𝕜] F) (p : ℕ × ℝ) :
    0 < posInjectiveMultiplier A p := by
  dsimp [posInjectiveMultiplier]; split_ifs with h; exacts [h.1, zero_lt_one]

omit [CompleteSpace F] in
private lemma posInjectiveMultiplier_le (A : F →L[𝕜] F) (p : ℕ × ℝ) :
    posInjectiveMultiplier A p ≤ max ‖A‖ 1 := by
  dsimp [posInjectiveMultiplier]
  split_ifs with h
  · exact h.2.trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Positive injective specialization of the multiplication-operator spectral theorem:
for every bounded, positive (`A.IsPositive`), injective operator `A : F →L[𝕜] F` on a separable
`RCLike` Hilbert space `F`, there exist a finite (hence sigma-finite) Borel measure `μ` on the
Polish Borel space `ℕ × ℝ`, a unitary equivalence `V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F`, and a Borel measurable
multiplier `σ : ℕ × ℝ → ℝ` that is strictly positive everywhere, bounded above by `max ‖A‖ 1`,
and intertwines `A` with pointwise multiplication by `σ` on `Lp 𝕜 2 μ`. -/
theorem exists_positive_injective_l2MultEquiv [SeparableSpace F] (A : F →L[𝕜] F)
    (hpos : A.IsPositive) (hinj : Function.Injective A) :
    ∃ (μ : Measure (ℕ × ℝ)) (_ : IsFiniteMeasure μ) (_ : SigmaFinite μ)
      (V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F) (σ : ℕ × ℝ → ℝ),
      Measurable σ ∧ MemLp σ ∞ μ ∧ MemLp (fun p ↦ (σ p : 𝕜)) ∞ μ ∧
      (∀ p, 0 < σ p) ∧ (∀ p, σ p ≤ max ‖A‖ 1) ∧
      (∀ h : Lp 𝕜 2 μ, ∀ᵐ p ∂μ, (V.symm (A (V h))) p = (σ p : 𝕜) * h p) := by
  let hA := hpos.isSelfAdjoint
  let μ := spectralSumMeasure hA
  let V := spectralUnitary hA
  let σ := posInjectiveMultiplier A
  have hσ_meas : Measurable σ := measurable_posInjectiveMultiplier A
  have hσ_pos : ∀ p, 0 < σ p := posInjectiveMultiplier_pos A
  have hσ_le : ∀ p, σ p ≤ max ‖A‖ 1 := posInjectiveMultiplier_le A
  have hσ_top : MemLp σ ∞ μ :=
    memLp_top_of_bound hσ_meas.aestronglyMeasurable (max ‖A‖ 1)
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_of_pos (hσ_pos p)]; exact hσ_le p)
  have hσ_top_K : MemLp (fun p ↦ (σ p : 𝕜)) ∞ μ :=
    memLp_top_of_bound
      (RCLike.continuous_ofReal.measurable.comp hσ_meas).aestronglyMeasurable (max ‖A‖ 1)
      (.of_forall fun p ↦ by rw [RCLike.norm_ofReal, abs_of_pos (hσ_pos p)]; exact hσ_le p)
  have h_ae_ne_zero : ∀ᵐ p ∂μ, p.2 ≠ 0 := by
    rw [ae_iff]
    have hsub : {p : ℕ × ℝ | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨_, _⟩; simp
    rw [hsub]
    exact spectralSumMeasure_zero_fiber_eq_zero hpos hinj
  have hσ_eq_ae : ∀ᵐ p ∂μ, σ p = selfAdjointMultiplier A p := by
    filter_upwards [ae_spectralSumMeasure_mem_Icc hpos, h_ae_ne_zero] with p hp hne0
    have hgt : 0 < p.2 := lt_of_le_of_ne hp.1 (Ne.symm hne0)
    have habs : |p.2| ≤ ‖A‖ := by rw [abs_of_pos hgt]; exact hp.2
    simp [σ, posInjectiveMultiplier, selfAdjointMultiplier, hgt, hp.2, habs]
  refine ⟨μ, inferInstance, inferInstance, V, σ, hσ_meas, hσ_top, hσ_top_K,
    hσ_pos, hσ_le, fun h ↦ ?_⟩
  have h0 : ∀ᵐ p ∂μ, (V.symm (A (V h))) p = (selfAdjointMultiplier A p : 𝕜) * h p := by
    have heq : V.symm (A (V h)) = (memLp_two_selfAdjointMultiplier_mul A μ h).toLp _ := by
      rw [apply_spectralUnitary_eq hA h, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact MemLp.coeFn_toLp (memLp_two_selfAdjointMultiplier_mul A μ h)
  filter_upwards [h0, hσ_eq_ae] with p hp hσp
  rw [hp, hσp]

end ExhaustionAndAssembly

end Papers.arxiv_2602_09505
