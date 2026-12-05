module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Papers.arxiv_2607_23192.MusicalIsomorphism
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Differential Arrays and the Smooth Musical Isomorphism on Riemannian Submanifolds

This file formalizes the manifold bundle of `k`-differential arrays and the smooth musical
isomorphism `♯ : Ω^k(M) ≃ₗ[ℝ] Γ(Λ^k TM)` from Section 2 of Alvaro Almeida Gomez and
Jorge Duque Franco, *Data-Driven Diffusion Processes on Differential Forms via the Projected
Ambient Connection Laplacian* (`arXiv:2607.23192`).

For a smooth Riemannian manifold `(M, I)` equipped with a `C^∞` isometric immersion
`ι : M → EuclideanSpace ℝ (Fin n)`, fiberwise application of `musicalArrayEquiv` to
`dι_x(T_x M)` yields a smooth linear equivalence `musicalSharpEquiv` between smooth
differential `k`-forms `TauCeti.SmoothForm I M ℝ k` and smooth `k`-differential arrays
`DiffArray I ι k`.

## Main declarations

* `Papers.«arxiv-2607.23192».DifferentialArray.tangentSubspace`,
  `Papers.«arxiv-2607.23192».DifferentialArray.diffArrayFiber`,
  `Papers.«arxiv-2607.23192».DifferentialArray.IsDiffArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.diffArrays`,
  `Papers.«arxiv-2607.23192».DifferentialArray.DiffArray`:
  `k`-differential arrays on an immersed Riemannian submanifold.
* `Papers.«arxiv-2607.23192».DifferentialArray.tangentSubspaceIsometryEquiv`,
  `Papers.«arxiv-2607.23192».DifferentialArray.pushforwardAlternatingForm`,
  `Papers.«arxiv-2607.23192».DifferentialArray.existsUnique_musicalSharp_pointwise`,
  `Papers.«arxiv-2607.23192».DifferentialArray.musicalSharpFun`,
  `Papers.«arxiv-2607.23192».DifferentialArray.contMDiff_musicalSharp`,
  `Papers.«arxiv-2607.23192».DifferentialArray.isSmoothForm_musicalFlat`,
  `Papers.«arxiv-2607.23192».DifferentialArray.musicalSharpEquiv`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_musicalSharpEquiv_apply`:
  smooth musical isomorphism `♯ : Ω^k(M) ≃ₗ[ℝ] Γ(Λ^k TM)` and Frobenius–Gram identity.

## Source correspondence

* `cor:musical-manifold` and `eq:musical-pointwise` (`main.tex` lines 437–454):
  `existsUnique_musicalSharp_pointwise`, `contMDiff_musicalSharp`.
* `def:k-diff-array` and `eq:sharp-map` (`main.tex` lines 456–477):
  `IsDiffArray`, `DiffArray`, `musicalSharpEquiv`.
-/

@[expose] public section

noncomputable section

open Bundle Function Matrix Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2607_23192.DifferentialArray

/-! ### 1. Differential arrays and the smooth musical isomorphism on Riemannian submanifolds -/

section Submanifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The embedded tangent subspace `dι_x(T_x M) ⊆ ℝⁿ` at `x : M` under a map
`ι : M → EuclideanSpace ℝ (Fin n)` (using `mvfderiv I ι x` so the codomain is directly
`EuclideanSpace ℝ (Fin n)`). -/
def tangentSubspace {n : ℕ} (I : ModelWithCorners ℝ E H) (ι : M → EuclideanSpace ℝ (Fin n))
    (x : M) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (mvfderiv I ι x).toLinearMap

/-- Definitional formula for `tangentSubspace`, expressed in terms of `mvfderiv`. -/
theorem tangentSubspace_def {n : ℕ} (I : ModelWithCorners ℝ E H)
    (ι : M → EuclideanSpace ℝ (Fin n)) (x : M) :
    tangentSubspace I ι x =
      LinearMap.range (mvfderiv I ι x).toLinearMap := by
  rfl

/-- For every tangent vector `v : TangentSpace I x`, `dι_x(v)` belongs to
`tangentSubspace I ι x`. -/
theorem mfderiv_mem_tangentSubspace {n : ℕ} (I : ModelWithCorners ℝ E H)
    (ι : M → EuclideanSpace ℝ (Fin n)) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x v ∈ tangentSubspace I ι x :=
  ⟨v, mvfderiv_apply_eq_mfderiv_apply ι x v⟩

/-- The fiber `Λ^k (dι_x(T_x M)) ⊆ KArray n k` of alternating `k`-arrays over `x : M`. -/
abbrev diffArrayFiber {n : ℕ} (I : ModelWithCorners ℝ E H) (ι : M → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (x : M) : Submodule ℝ (KArray n k) :=
  alternatingArraySubspace (tangentSubspace I ι x) k

/-- Definitional formula for `diffArrayFiber`. -/
theorem diffArrayFiber_def {n : ℕ} (I : ModelWithCorners ℝ E H)
    (ι : M → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : M) :
    diffArrayFiber I ι k x = alternatingArraySubspace (tangentSubspace I ι x) k := by
  rfl

/-- A map `W : M → KArray n k` is a *`k`-differential array* (`def:k-diff-array`,
`main.tex` lines 456–461, 507) if it is `C^∞`-smooth into the ambient array space `KArray n k`
and takes values fiberwise in `Λ^k (dι_x(T_x M))`. -/
def IsDiffArray {n : ℕ} (I : ModelWithCorners ℝ E H) (ι : M → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (W : M → KArray n k) : Prop :=
  ContMDiff I 𝓘(ℝ, KArray n k) ∞ W ∧ ∀ x, W x ∈ diffArrayFiber I ι k x

/-- Definitional characterization of `IsDiffArray`. -/
@[simp, grind =]
theorem isDiffArray_iff {n : ℕ} {I : ModelWithCorners ℝ E H} {ι : M → EuclideanSpace ℝ (Fin n)}
    {k : ℕ} {W : M → KArray n k} :
    IsDiffArray I ι k W ↔
      ContMDiff I 𝓘(ℝ, KArray n k) ∞ W ∧ ∀ x, W x ∈ diffArrayFiber I ι k x :=
  Iff.rfl

/-- The `ℝ`-submodule of smooth `k`-differential arrays inside `M → KArray n k`. -/
def diffArrays {n : ℕ} (I : ModelWithCorners ℝ E H) (ι : M → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Submodule ℝ (M → KArray n k) where
  carrier := {W | IsDiffArray I ι k W}
  zero_mem' := ⟨contMDiff_const, fun x ↦ Submodule.zero_mem (diffArrayFiber I ι k x)⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun x ↦ Submodule.add_mem _ (h₁.2 x) (h₂.2 x)⟩
  smul_mem' c _ hW :=
    ⟨(ContinuousLinearMap.lsmul ℝ ℝ c : KArray n k →L[ℝ] KArray n k).contDiff.comp_contMDiff hW.1,
      fun x ↦ Submodule.smul_mem _ c (hW.2 x)⟩

@[simp, grind =]
theorem mem_diffArrays_iff {n : ℕ} {I : ModelWithCorners ℝ E H}
    {ι : M → EuclideanSpace ℝ (Fin n)} {k : ℕ} {W : M → KArray n k} :
    W ∈ diffArrays I ι k ↔ IsDiffArray I ι k W :=
  Iff.rfl

/-- Bundled carrier `Γ(Λ^k TM)` of smooth `k`-differential arrays on `M`. -/
abbrev DiffArray {n : ℕ} (I : ModelWithCorners ℝ E H) (ι : M → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Type _ :=
  ↥(diffArrays I ι k)

namespace DiffArray

/-- Every `DiffArray` is `C^∞`-smooth into `KArray n k`. -/
theorem contMDiff {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)} (W : DiffArray I ι k) :
    ContMDiff I 𝓘(ℝ, KArray n k) ∞ W.1 :=
  W.2.1

/-- Every `DiffArray` is continuous into `KArray n k`. -/
theorem continuous {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)} (W : DiffArray I ι k) :
    Continuous W.1 :=
  W.contMDiff.continuous

/-- Fiber membership `W.1 x ∈ diffArrayFiber I ι k x` at every point `x : M`. -/
theorem mem_fiber {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)} (W : DiffArray I ι k) (x : M) :
    W.1 x ∈ diffArrayFiber I ι k x :=
  W.2.2 x

/-- Fiber evaluation of `W : DiffArray I ι k` at `x` as an element of `diffArrayFiber I ι k x`. -/
def fiberVal {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)} (W : DiffArray I ι k) (x : M) :
    diffArrayFiber I ι k x :=
  ⟨W.1 x, W.mem_fiber x⟩

@[simp]
theorem coe_fiberVal {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)} (W : DiffArray I ι k) (x : M) :
    (W.fiberVal x : KArray n k) = W.1 x := by
  rfl

@[ext]
theorem ext {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)} {W₁ W₂ : DiffArray I ι k}
    (h : ∀ x, W₁.1 x = W₂.1 x) : W₁ = W₂ :=
  Subtype.ext (funext h)

end DiffArray

section PointwiseImmersion

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Under an isometric immersion `ι : M → ℝⁿ`, `dι_x` gives a linear isometric equivalence
between `TangentSpace I x` and the embedded tangent subspace `tangentSubspace I ι x`. -/
def tangentSubspaceIsometryEquiv {n : ℕ} {r : ℕ∞ω} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι) (x : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] tangentSubspace I ι x :=
  LinearIsometry.equivRange
    { toLinearMap := (mvfderiv I ι x).toLinearMap
      norm_map' := fun v ↦ by
        change ‖mvfderiv I ι x v‖ = ‖v‖
        rw [← TauCeti.norm_mfderiv_eq_norm_mvfderiv]
        exact hι.norm_mfderiv x v }

@[simp, grind =]
theorem coe_tangentSubspaceIsometryEquiv_apply {n : ℕ} {r : ℕ∞ω}
    {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι)
    (x : M) (v : TangentSpace I x) :
    (tangentSubspaceIsometryEquiv hι x v : EuclideanSpace ℝ (Fin n)) =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x v := by
  change mvfderiv I ι x v = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x v
  exact mvfderiv_apply_eq_mfderiv_apply ι x v

/-- Transporting an alternating `k`-form on `TangentSpace I x` to `tangentSubspace I ι x` along
`tangentSubspaceIsometryEquiv hι x`. -/
def pushforwardAlternatingForm [FiniteDimensional ℝ E] {n : ℕ} {r : ℕ∞ω}
    {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι) (k : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (tangentSubspace I ι x [⋀^Fin k]→L[ℝ] ℝ) where
  toFun α :=
    α.compContinuousLinearMap (tangentSubspaceIsometryEquiv hι x).symm.toContinuousLinearMap
  map_add' α β := by ext v; simp
  map_smul' c α := by ext v; simp
  invFun β :=
    β.compContinuousLinearMap (tangentSubspaceIsometryEquiv hι x).toContinuousLinearMap
  left_inv α := by
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact (tangentSubspaceIsometryEquiv hι x).symm_apply_apply (v i)
  right_inv β := by
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact (tangentSubspaceIsometryEquiv hι x).apply_symm_apply (v i)

@[simp]
theorem pushforwardAlternatingForm_apply_tangent [FiniteDimensional ℝ E] {n k : ℕ} {r : ℕ∞ω}
    {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι)
    (x : M) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → TangentSpace I x) :
    pushforwardAlternatingForm hι k x α (fun i ↦ tangentSubspaceIsometryEquiv hι x (v i)) =
      α v := by
  change α (fun i ↦ (tangentSubspaceIsometryEquiv hι x).symm
    (tangentSubspaceIsometryEquiv hι x (v i))) = α v
  congr 1
  funext i
  exact (tangentSubspaceIsometryEquiv hι x).symm_apply_apply (v i)

/-- **Pointwise musical correspondence on an immersed Riemannian submanifold**
(`cor:musical-manifold` pointwise part, `eq:musical-pointwise`, `main.tex` lines 437–452):
for every `x : M` and `α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ`, there exists a unique alternating
array `W_x ∈ diffArrayFiber I ι k x` such that
`α(v₁, …, vₖ) = ⟪W_x, dι_x(v₁) ⊗ ⋯ ⊗ dι_x(vₖ)⟫_F` for all `v₁, …, vₖ ∈ T_x M`. -/
theorem existsUnique_musicalSharp_pointwise [FiniteDimensional ℝ E] {n : ℕ} {r : ℕ∞ω}
    {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι) (k : ℕ) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    ∃! Wx : diffArrayFiber I ι k x,
      ∀ v : Fin k → TangentSpace I x,
        α v = ⟪(Wx : KArray n k),
          vecTensorProd fun i ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (v i)⟫ := by
  let β := pushforwardAlternatingForm hι k x α
  obtain ⟨Wx, hWx, huniq⟩ := existsUnique_musicalArray (tangentSubspace I ι x) k β
  refine ⟨Wx, fun v ↦ ?_, fun Wy hWy ↦ huniq Wy fun w ↦ ?_⟩
  · have hv := hWx (fun i ↦ tangentSubspaceIsometryEquiv hι x (v i))
    simpa [β] using hv
  · have hw := hWy (fun i ↦ (tangentSubspaceIsometryEquiv hι x).symm (w i))
    have hβ : β w = α (fun i ↦ (tangentSubspaceIsometryEquiv hι x).symm (w i)) := rfl
    rw [hβ, hw]
    congr 2
    funext i
    have happ := coe_tangentSubspaceIsometryEquiv_apply hι x
      ((tangentSubspaceIsometryEquiv hι x).symm (w i))
    rw [← happ, (tangentSubspaceIsometryEquiv hι x).apply_symm_apply]

/-- The pointwise musical sharp map sending a smooth `k`-form `φ` at `x : M` to its representing
array in `KArray n k`. -/
def musicalSharpFun [FiniteDimensional ℝ E] [IsManifold I 1 M] {n : ℕ} {r : ℕ∞ω}
    {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι) (k : ℕ)
    (φ : TauCeti.SmoothForm I M ℝ k) (x : M) : KArray n k :=
  (musicalArrayEquiv (tangentSubspace I ι x) k (pushforwardAlternatingForm hι k x (φ.1 x)) :
    KArray n k)

/-- At each `x : M`, `musicalSharpFun hι k φ x` belongs to `diffArrayFiber I ι k x`. -/
theorem musicalSharpFun_mem_diffArrayFiber [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {n : ℕ} {r : ℕ∞ω} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι) (k : ℕ)
    (φ : TauCeti.SmoothForm I M ℝ k) (x : M) :
    musicalSharpFun hι k φ x ∈ diffArrayFiber I ι k x :=
  (musicalArrayEquiv (tangentSubspace I ι x) k (pushforwardAlternatingForm hι k x (φ.1 x))).2

/-- Pairing `musicalSharpFun hι k φ x` with `dι_x(v₁) ⊗ ⋯ ⊗ dι_x(vₖ)` recovers `φ.1 x v`. -/
@[simp]
theorem inner_musicalSharpFun_vecTensorProd [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {n k : ℕ} {r : ℕ∞ω} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι)
    (φ : TauCeti.SmoothForm I M ℝ k) (x : M) (v : Fin k → TangentSpace I x) :
    ⟪musicalSharpFun hι k φ x,
      vecTensorProd fun i ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (v i)⟫ = φ.1 x v := by
  have h := inner_musicalArrayEquiv_vecTensorProd (tangentSubspace I ι x)
    (pushforwardAlternatingForm hι k x (φ.1 x))
    (fun i ↦ tangentSubspaceIsometryEquiv hι x (v i))
  simpa [musicalSharpFun] using h

end PointwiseImmersion

section SmoothImmersion

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Smoothness of the musical array section** (`cor:musical-manifold` smoothness part,
`main.tex` line 453): for a `C^∞` isometric immersion `ι : M → ℝⁿ` and a smooth differential
`k`-form `φ`, the section `x ↦ musicalSharpFun hι k φ x` is `C^∞`-smooth on `M`. -/
theorem contMDiff_musicalSharp {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι) (k : ℕ)
    (φ : TauCeti.SmoothForm I M ℝ k) :
    ContMDiff I 𝓘(ℝ, KArray n k) ∞ (musicalSharpFun hι k φ) := by
  classical
  open scoped Topology in
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let c := Module.finBasis ℝ E
  let v : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y := fun i y ↦
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hv (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (v i y)) x₀ :=
    (e.contMDiffOn_orthonormalBasis c i).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
  let u : Fin (Module.finrank ℝ E) → M → EuclideanSpace ℝ (Fin n) := fun i y ↦
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι y (v i y)
  have hu (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (u i) x₀ := by
    have hdm : ContMDiff I.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun p : TangentBundle I M ↦ mvfderiv I ι p.1 p.2) :=
      hι.contMDiff.contMDiff_mvfderiv_apply (by simp)
    have hcomp := (hdm.contMDiffAt).comp x₀ (hv i)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact mvfderiv_apply_eq_mfderiv_apply ι y (v i y)
  have hφ_val (J : MultiIndex (Module.finrank ℝ E) k) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ φ.1 y (fun r ↦ v (multiIndexFun J r) y)) x₀ :=
    (contMDiffAt_totalSpace_iff.1 ((φ.contMDiff x₀).continuousAlternatingMap_bundle_apply
      (fun r ↦ hv (multiIndexFun J r)))).2
  have hsmul : ContDiff ℝ ∞ (fun p : ℝ × KArray n k ↦ p.1 • p.2) :=
    isBoundedBilinearMap_smul.contDiff
  have hsum : ContMDiffAt I 𝓘(ℝ, KArray n k) ∞
      (fun y ↦ ∑ J : MultiIndex (Module.finrank ℝ E) k,
        (Real.sqrt (Nat.factorial k : ℝ) * φ.1 y (fun r ↦ v (multiIndexFun J r) y)) •
          wedgeArray (fun r ↦ u (multiIndexFun J r) y)) x₀ := by
    refine contMDiffAt_finsetSum fun J _ ↦ ?_
    exact hsmul.contDiffAt.comp_contMDiffAt
      ((contMDiffAt_const.mul (hφ_val J)).prodMk_space
        (contMDiffAt_wedgeArray fun r ↦ hu (multiIndexFun J r)))
  have heq (y : M) (hy : y ∈ e.baseSet) :
      (∑ J : MultiIndex (Module.finrank ℝ E) k,
        (Real.sqrt (Nat.factorial k : ℝ) * φ.1 y (fun r ↦ v (multiIndexFun J r) y)) •
          wedgeArray (fun r ↦ u (multiIndexFun J r) y)) =
        musicalSharpFun hι k φ y := by
    let b_y : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (tangentSubspace I ι y) :=
      (e.orthonormalBasis c ⟨y, hy⟩).map (tangentSubspaceIsometryEquiv hι y)
    rw [musicalSharpFun, coe_musicalArrayEquiv_eq_sum_orthonormalBasis b_y]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hv_eq (r : Fin k) :
        v (multiIndexFun J r) y = e.orthonormalBasis c ⟨y, hy⟩ (multiIndexFun J r) :=
      dite_eq_left hy
    have hb_eq (r : Fin k) :
        b_y (multiIndexFun J r) =
          tangentSubspaceIsometryEquiv hι y (e.orthonormalBasis c ⟨y, hy⟩ (multiIndexFun J r)) :=
      rfl
    have hcoeff : φ.1 y (fun r ↦ v (multiIndexFun J r) y) =
        pushforwardAlternatingForm hι k y (φ.1 y) (fun r ↦ b_y (multiIndexFun J r)) := by
      simp_rw [hv_eq, hb_eq]
      exact (pushforwardAlternatingForm_apply_tangent hι y (φ.1 y) _).symm
    have hwedge : (fun r ↦ u (multiIndexFun J r) y) =
        fun r ↦ (b_y (multiIndexFun J r) : EuclideanSpace ℝ (Fin n)) := by
      ext r j
      simp [u, hv_eq, hb_eq]
    rw [hcoeff, hwedge]
  exact hsum.congr_of_eventuallyEq
    (Filter.mem_of_superset (e.open_baseSet.mem_nhds hx₀) fun y hy ↦ (heq y hy).symm)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of the inverse musical map sending a smooth `k`-differential array `W` to a smooth
differential `k`-form on `M`. -/
theorem isSmoothForm_musicalFlat {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι) (k : ℕ)
    (W : DiffArray I ι k) :
    TauCeti.IsSmoothForm I ∞ (fun x ↦
      (pushforwardAlternatingForm hι k x).symm
        ((musicalArrayEquiv (tangentSubspace I ι x) k).symm (W.fiberVal x))) := by
  open scoped Topology in
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ w
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe (r : Fin k) :
      ContMDiffAt I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (e.symmL ℝ y (w r))) x₀ := by
    rw [contMDiffAt_section_iff]
    have hval (y : M) (hy : y ∈ e.baseSet) :
        (e ⟨y, e.symmL ℝ y (w r)⟩).2 = w r := by
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy, e.continuousLinearMapAt_symmL hy]
    have hev : (fun y ↦ (e ⟨y, e.symmL ℝ y (w r)⟩).2) =ᶠ[𝓝 x₀] fun _ ↦ w r := by
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
      exact hval y hy
    exact (contMDiffAt_const (c := w r)).congr_of_eventuallyEq hev
  have hu (r : Fin k) :
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun y ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι y (e.symmL ℝ y (w r))) x₀ := by
    have hdm : ContMDiff I.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun p : TangentBundle I M ↦ mvfderiv I ι p.1 p.2) :=
      hι.contMDiff.contMDiff_mvfderiv_apply (by simp)
    refine ((hdm.contMDiffAt).comp x₀ (hframe r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ mvfderiv_apply_eq_mfderiv_apply ι y _)
  have htensor : ContMDiffAt I 𝓘(ℝ, KArray n k) ∞
      (fun y ↦ vecTensorProd fun r ↦
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι y (e.symmL ℝ y (w r))) x₀ :=
    contMDiffAt_vecTensorProd hu
  have hbilin : ContDiff ℝ ∞ (fun p : KArray n k × KArray n k ↦ ⟪p.1, p.2⟫) :=
    isBoundedBilinearMap_inner.contDiff
  have hinner : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ⟪W.1 y, vecTensorProd fun r ↦
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι y (e.symmL ℝ y (w r))⟫) x₀ :=
    hbilin.contDiffAt.comp_contMDiffAt ((W.contMDiff x₀).prodMk_space htensor)
  refine hinner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [e, pushforwardAlternatingForm]

/-- **Smooth musical isomorphism `♯ : Ω^k(M) ≃ₗ[ℝ] Γ(Λ^k TM)`**
(`cor:musical-manifold` and `eq:sharp-map`, `main.tex` lines 437–477):
for a smooth Riemannian manifold `(M, I)` and a `C^∞` isometric immersion
`ι : M → EuclideanSpace ℝ (Fin n)`, smooth differential `k`-forms `TauCeti.SmoothForm I M ℝ k`
are linearly isomorphic to smooth `k`-differential arrays `DiffArray I ι k`. -/
def musicalSharpEquiv {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι) (k : ℕ) :
    TauCeti.SmoothForm I M ℝ k ≃ₗ[ℝ] DiffArray I ι k where
  toFun φ := ⟨musicalSharpFun hι k φ, contMDiff_musicalSharp hι k φ,
    musicalSharpFun_mem_diffArrayFiber hι k φ⟩
  map_add' φ₁ φ₂ := by
    apply DiffArray.ext
    intro x
    change (musicalArrayEquiv (tangentSubspace I ι x) k
        (pushforwardAlternatingForm hι k x ((φ₁ + φ₂).1 x)) : KArray n k) =
      (musicalArrayEquiv (tangentSubspace I ι x) k
          (pushforwardAlternatingForm hι k x (φ₁.1 x)) : KArray n k) +
        (musicalArrayEquiv (tangentSubspace I ι x) k
          (pushforwardAlternatingForm hι k x (φ₂.1 x)) : KArray n k)
    rw [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, map_add, map_add, Submodule.coe_add]
  map_smul' c φ := by
    apply DiffArray.ext
    intro x
    change (musicalArrayEquiv (tangentSubspace I ι x) k
        (pushforwardAlternatingForm hι k x ((c • φ).1 x)) : KArray n k) =
      c • (musicalArrayEquiv (tangentSubspace I ι x) k
        (pushforwardAlternatingForm hι k x (φ.1 x)) : KArray n k)
    have hsmul : (c • φ).1 x = c • φ.1 x := rfl
    rw [hsmul, map_smul, map_smul, SetLike.val_smul]
  invFun W := ⟨fun x ↦ (pushforwardAlternatingForm hι k x).symm
      ((musicalArrayEquiv (tangentSubspace I ι x) k).symm (W.fiberVal x)),
    (isSmoothForm_musicalFlat hι k W).mem_smoothBundleForms⟩
  left_inv φ := by
    ext x v
    change ((pushforwardAlternatingForm hι k x).symm
        ((musicalArrayEquiv (tangentSubspace I ι x) k).symm
          (musicalArrayEquiv (tangentSubspace I ι x) k
            (pushforwardAlternatingForm hι k x (φ.1 x))))) v = φ.1 x v
    simp
  right_inv W := by
    apply DiffArray.ext
    intro x
    change (musicalArrayEquiv (tangentSubspace I ι x) k
        (pushforwardAlternatingForm hι k x
          ((pushforwardAlternatingForm hι k x).symm
            ((musicalArrayEquiv (tangentSubspace I ι x) k).symm (W.fiberVal x)))) :
        KArray n k) = W.1 x
    simp

/-- Pointwise evaluation identity for `musicalSharpEquiv` (`eq:musical-pointwise`, `eq:sharp-map`):
`φ_x(v₁, …, vₖ) = ⟪(φ^♯)_x, dι_x(v₁) ⊗ ⋯ ⊗ dι_x(vₖ)⟫_F`. -/
@[simp]
theorem inner_musicalSharpEquiv_vecTensorProd {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    (φ : TauCeti.SmoothForm I M ℝ k) (x : M) (v : Fin k → TangentSpace I x) :
    ⟪(musicalSharpEquiv hι k φ).1 x,
      vecTensorProd fun r ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (v r)⟫ = φ.1 x v :=
  inner_musicalSharpFun_vecTensorProd hι φ x v

/-- Applying `(musicalSharpEquiv hι k).symm` to `W : DiffArray I ι k` evaluates `W` on
pushed-forward tangent vectors. -/
@[simp, grind =]
theorem musicalSharpEquiv_symm_apply {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    (W : DiffArray I ι k) (x : M) (v : Fin k → TangentSpace I x) :
    ((musicalSharpEquiv hι k).symm W).1 x v =
      ⟪W.1 x, vecTensorProd fun r ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (v r)⟫ := by
  simp [musicalSharpEquiv, pushforwardAlternatingForm]

/-- Pointwise Frobenius inner product of `φ₁^♯` and `φ₂^♯` equals `k!` times the intrinsic Gram
pairing `TauCeti.alternatingFormInner (TangentSpace I x) k (φ₁.1 x) (φ₂.1 x)`. -/
theorem inner_musicalSharpEquiv_apply {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    (φ₁ φ₂ : TauCeti.SmoothForm I M ℝ k) (x : M) :
    ⟪(musicalSharpEquiv hι k φ₁).1 x, (musicalSharpEquiv hι k φ₂).1 x⟫ =
      (Nat.factorial k : ℝ) *
        TauCeti.alternatingFormInner (TangentSpace I x) k (φ₁.1 x) (φ₂.1 x) := by
  have h1 : (musicalSharpEquiv hι k φ₁).1 x =
      (musicalArrayEquiv (tangentSubspace I ι x) k
        (pushforwardAlternatingForm hι k x (φ₁.1 x)) : KArray n k) := rfl
  have h2 : (musicalSharpEquiv hι k φ₂).1 x =
      (musicalArrayEquiv (tangentSubspace I ι x) k
        (pushforwardAlternatingForm hι k x (φ₂.1 x)) : KArray n k) := rfl
  rw [h1, h2, inner_musicalArrayEquiv]
  congr 1
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let b' := b.map (tangentSubspaceIsometryEquiv hι x)
  rw [TauCeti.alternatingFormInner_eq_sum b', TauCeti.alternatingFormInner_eq_sum b]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have heq (γ : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
      pushforwardAlternatingForm hι k x γ (b' ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        γ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) :=
    pushforwardAlternatingForm_apply_tangent hι x γ _
  rw [heq (φ₁.1 x), heq (φ₂.1 x)]

end SmoothImmersion

end Submanifold

end Papers.arxiv_2607_23192.DifferentialArray

end
