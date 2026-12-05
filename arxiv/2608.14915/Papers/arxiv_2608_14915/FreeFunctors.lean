module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Papers.arxiv_2608_14915.PosetDefs
public import Papers.arxiv_2608_14915.PresentationCones

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Persistence Representations and Free Functors on $[0, \infty)^\ell$

This module formalizes finite-dimensional persistence representations of $[0, \infty)^\ell$ over a
field $K$, single-generator free functors $K(v, -)$ for $v \in [0, \infty)^\ell_\infty$, the Yoneda
linear isomorphism $\mathrm{Nat}(K(v, -), X) \simeq_K X(v)$, projectivity of $K(v, -)$, free
functors on parameter tuples, the matrix Hom isomorphism via $\mathcal{S}_P$, and generating
sequences.

## Main declarations

- `Persistence.Rep`, `Persistence.Rep.evalMap`, `Persistence.Rep.appMap`, `Persistence.Rep.hom_ext`,
  `Persistence.Rep.mono_iff`, `Persistence.Rep.epi_iff`, `Persistence.Rep.isIso_iff`.
- `Persistence.freeOne`, `Persistence.isZero_freeOne_top`, `Persistence.freeOneObjLinearEquiv`,
  `Persistence.freeOneGen`, `Persistence.freeOneIncl`, `Persistence.yonedaHom`,
  `Persistence.yonedaLinearEquiv`, `Persistence.freeOneHomLinearEquiv`,
  `Persistence.instProjectiveFreeOne`.
- `Persistence.freeTuple`, `Persistence.IsFreeRep`, `Persistence.freeTupleHomLinearEquiv`,
  `Persistence.freeTupleHomOfCone`, `Persistence.Generates`,
  `Persistence.generates_iff_forall_mem_span`.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{dfgsfdhfg}`: `Persistence.Rep`, `Persistence.Rep.evalMap`, `Persistence.Rep.appMap`,
    `Persistence.Rep.mono_iff`, `Persistence.Rep.epi_iff`, `Persistence.Rep.isIso_iff`.
  - `\label{sadgsdgfhjfg}`: `Persistence.freeOne`, `Persistence.isZero_freeOne_top`,
    `Persistence.freeOneObjLinearEquiv`, `Persistence.freeOne_evalMap_of_le`,
    `Persistence.isZero_freeOne_obj_of_not_le`, `Persistence.freeOneGen`, `Persistence.freeOneIncl`,
    `Persistence.yonedaHom`, `Persistence.yonedaLinearEquiv`, `Persistence.freeOneHomLinearEquiv`,
    `Persistence.subsingleton_freeOne_hom`, `Persistence.freeTuple`, `Persistence.IsFreeRep`,
    `Persistence.freeTupleHomLinearEquiv`, `Persistence.freeTupleHomOfCone`,
    `Persistence.Generates`, `Persistence.generates_iff_forall_mem_span`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal
noncomputable section

namespace Papers.arxiv_2608_14915.Persistence

open CategoryTheory CategoryTheory.Limits ZeroObject

scoped[Papers.arxiv_2608_14915.Persistence]
  attribute [instance] CategoryTheory.Abelian.hasFiniteBiproducts

universe u

namespace ParamPoset
variable {ℓ : ℕ}

/-- Unique morphism `v ⟶ w` in the product category `ParamPoset ℓ` induced by `v ≤ w`. -/
def homOfLE {v w : ParamPoset ℓ} (h : v ≤ w) : v ⟶ w := fun i ↦ CategoryTheory.homOfLE (h i)

/-- Coordinatewise inequality `v ≤ w` extracted from a morphism `v ⟶ w` in `ParamPoset ℓ`. -/
lemma leOfHom {v w : ParamPoset ℓ} (f : v ⟶ w) : v ≤ w := fun i ↦ CategoryTheory.leOfHom (f i)

@[simp] lemma homOfLE_refl (v : ParamPoset ℓ) : homOfLE (le_refl v) = 𝟙 v := rfl
@[simp] lemma homOfLE_comp {u v w : ParamPoset ℓ} (h₁ : u ≤ v) (h₂ : v ≤ w) :
    homOfLE h₁ ≫ homOfLE h₂ = homOfLE (h₁.trans h₂) := rfl
@[simp] lemma homOfLE_leOfHom {v w : ParamPoset ℓ} (f : v ⟶ w) : homOfLE (leOfHom f) = f := rfl
end ParamPoset

/-- The abelian `K`-linear category of persistence representations `[0, ∞)^ℓ ⥤ FGModuleCat.{u} K`
taking values in finite-dimensional `K`-vector spaces. -/
abbrev Rep (K : Type u) [Field K] (ℓ : ℕ) : Type (u + 1) := ParamPoset ℓ ⥤ FGModuleCat.{u} K

section FGModuleCatHelpers
variable {K : Type u} [Field K]

private lemma fgModuleCat_mono_iff {V W : FGModuleCat.{u} K} (g : V ⟶ W) :
    Mono g ↔ Function.Injective g.hom.hom :=
  ⟨fun _ ↦ (ModuleCat.mono_iff_injective g.hom).mp
      (inferInstanceAs <| Mono ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).map g)),
    fun h ↦ (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective g.hom).mpr h)⟩

private lemma fgModuleCat_epi_iff {V W : FGModuleCat.{u} K} (g : V ⟶ W) :
    Epi g ↔ Function.Surjective g.hom.hom :=
  ⟨fun _ ↦ (ModuleCat.epi_iff_surjective g.hom).mp
      (inferInstanceAs <| Epi ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).map g)),
    fun h ↦ (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).epi_of_epi_map
      ((ModuleCat.epi_iff_surjective g.hom).mpr h)⟩

private lemma fgModuleCat_isIso_iff {V W : FGModuleCat.{u} K} (g : V ⟶ W) :
    IsIso g ↔ Function.Bijective g.hom.hom := by
  rw [isIso_iff_mono_and_epi, fgModuleCat_mono_iff, fgModuleCat_epi_iff, Function.Bijective]

private lemma fgModuleCat_isZero_iff (V : FGModuleCat.{u} K) :
    IsZero V ↔ Subsingleton V := by
  refine ⟨fun hV ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ⟨fun W ↦ ⟨⟨0⟩, fun f ↦ ?_⟩, fun W ↦ ⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩
  · let f : FGModuleCat.of K K ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton K V x)
    let g : FGModuleCat.of K K ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton K V y)
    have h1 : f.hom.hom (1 : K) = g.hom.hom (1 : K) := by rw [hV.eq_of_tgt f g]
    exact (one_smul K x).symm.trans (h1.trans (one_smul K y))
  · ext x; rw [Subsingleton.elim x 0, map_zero]; rfl
  · ext x; exact Subsingleton.elim _ _

end FGModuleCatHelpers

namespace Rep

section Basic

variable {K : Type u} [Field K] {ℓ : ℕ}

/-- Linear transition map `X(v ≤ w) : X(v) →ₗ[K] X(w)` of a representation `X : Rep K ℓ`. -/
def evalMap (X : Rep K ℓ) {v w : ParamPoset ℓ} (h : v ≤ w) : X.obj v →ₗ[K] X.obj w :=
  (X.map (ParamPoset.homOfLE h)).hom.hom

lemma evalMap_def (X : Rep K ℓ) {v w : ParamPoset ℓ} (h : v ≤ w) :
    evalMap X h = (X.map (ParamPoset.homOfLE h)).hom.hom := rfl

@[simp] lemma evalMap_refl (X : Rep K ℓ) (v : ParamPoset ℓ) :
    evalMap X (le_refl v) = LinearMap.id := by simp [evalMap]

lemma evalMap_trans (X : Rep K ℓ) {u v w : ParamPoset ℓ} (h₁ : u ≤ v) (h₂ : v ≤ w) :
    evalMap X (h₁.trans h₂) = (evalMap X h₂).comp (evalMap X h₁) := by
  rw [evalMap, ← ParamPoset.homOfLE_comp, X.map_comp, FGModuleCat.hom_hom_comp]; rfl

@[simp] lemma evalMap_comp_apply (X : Rep K ℓ) {u v w : ParamPoset ℓ} (h₁ : u ≤ v) (h₂ : v ≤ w)
    (x : X.obj u) : evalMap X h₂ (evalMap X h₁ x) = evalMap X (h₁.trans h₂) x :=
  LinearMap.congr_fun (evalMap_trans X h₁ h₂).symm x

/-- Linear component map `f_v : X(v) →ₗ[K] Y(v)` of a natural transformation `f : X ⟶ Y`. -/
def appMap {X Y : Rep K ℓ} (f : X ⟶ Y) (v : ParamPoset ℓ) : X.obj v →ₗ[K] Y.obj v :=
  (f.app v).hom.hom

lemma appMap_def {X Y : Rep K ℓ} (f : X ⟶ Y) (v : ParamPoset ℓ) :
    appMap f v = (f.app v).hom.hom := rfl
@[simp] lemma appMap_id (X : Rep K ℓ) (v : ParamPoset ℓ) : appMap (𝟙 X) v = LinearMap.id := rfl
@[simp] lemma appMap_comp {X Y Z : Rep K ℓ} (f : X ⟶ Y) (g : Y ⟶ Z) (v : ParamPoset ℓ) :
    appMap (f ≫ g) v = (appMap g v).comp (appMap f v) := rfl
lemma appMap_comp_apply {X Y Z : Rep K ℓ} (f : X ⟶ Y) (g : Y ⟶ Z) (v : ParamPoset ℓ)
    (x : X.obj v) : appMap (f ≫ g) v x = appMap g v (appMap f v x) := rfl
@[simp] lemma appMap_zero (X Y : Rep K ℓ) (v : ParamPoset ℓ) : appMap (0 : X ⟶ Y) v = 0 := rfl
@[simp] lemma appMap_add {X Y : Rep K ℓ} (f g : X ⟶ Y) (v : ParamPoset ℓ) :
    appMap (f + g) v = appMap f v + appMap g v := rfl
@[simp] lemma appMap_neg {X Y : Rep K ℓ} (f : X ⟶ Y) (v : ParamPoset ℓ) :
    appMap (-f) v = -appMap f v := rfl
@[simp] lemma appMap_sub {X Y : Rep K ℓ} (f g : X ⟶ Y) (v : ParamPoset ℓ) :
    appMap (f - g) v = appMap f v - appMap g v := rfl
@[simp] lemma appMap_smul {X Y : Rep K ℓ} (c : K) (f : X ⟶ Y) (v : ParamPoset ℓ) :
    appMap (c • f) v = c • appMap f v := rfl

/-- Bundled `K`-linear evaluation map `(X ⟶ Y) →ₗ[K] (X.obj v →ₗ[K] Y.obj v)` at `v`. -/
def appLinearMap (X Y : Rep K ℓ) (v : ParamPoset ℓ) : (X ⟶ Y) →ₗ[K] (X.obj v →ₗ[K] Y.obj v) :=
  { toFun := fun f ↦ appMap f v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] lemma appLinearMap_apply {X Y : Rep K ℓ} (v : ParamPoset ℓ) (f : X ⟶ Y) :
    appLinearMap X Y v f = appMap f v := rfl
@[simp] lemma appMap_sum {ι : Type*} {X Y : Rep K ℓ} (s : Finset ι) (f : ι → (X ⟶ Y))
    (v : ParamPoset ℓ) : appMap (∑ i ∈ s, f i) v = ∑ i ∈ s, appMap (f i) v :=
  map_sum (appLinearMap X Y v) f s
lemma appMap_comp_evalMap {X Y : Rep K ℓ} (f : X ⟶ Y) {v w : ParamPoset ℓ} (h : v ≤ w) :
    (appMap f w).comp (evalMap X h) = (evalMap Y h).comp (appMap f v) :=
  congrArg (fun g ↦ g.hom.hom) (f.naturality (ParamPoset.homOfLE h))
@[simp] lemma appMap_evalMap {X Y : Rep K ℓ} (f : X ⟶ Y) {v w : ParamPoset ℓ} (h : v ≤ w)
    (x : X.obj v) : appMap f w (evalMap X h x) = evalMap Y h (appMap f v x) :=
  LinearMap.congr_fun (appMap_comp_evalMap f h) x

/-- Two morphisms in `Rep K ℓ` are equal iff their component linear maps agree on all elements. -/
@[scoped ext] theorem hom_ext {X Y : Rep K ℓ} {f g : X ⟶ Y}
    (h : ∀ (v : ParamPoset ℓ) (x : X.obj v), appMap f v x = appMap g v x) : f = g := by
  ext v : 2; apply FGModuleCat.hom_ext; ext x; exact h v x

/-- A morphism in `Rep K ℓ` is a monomorphism iff it is pointwise injective. -/
theorem mono_iff {X Y : Rep K ℓ} (f : X ⟶ Y) :
    Mono f ↔ ∀ v : ParamPoset ℓ, Function.Injective (appMap f v) :=
  (NatTrans.mono_iff_mono_app f).trans (forall_congr' fun v ↦ fgModuleCat_mono_iff (f.app v))

/-- A morphism in `Rep K ℓ` is an epimorphism iff it is pointwise surjective. -/
theorem epi_iff {X Y : Rep K ℓ} (f : X ⟶ Y) :
    Epi f ↔ ∀ v : ParamPoset ℓ, Function.Surjective (appMap f v) :=
  (NatTrans.epi_iff_epi_app f).trans (forall_congr' fun v ↦ fgModuleCat_epi_iff (f.app v))

/-- A morphism in `Rep K ℓ` is an isomorphism iff it is pointwise bijective. -/
theorem isIso_iff {X Y : Rep K ℓ} (f : X ⟶ Y) :
    IsIso f ↔ ∀ v : ParamPoset ℓ, Function.Bijective (appMap f v) :=
  (NatTrans.isIso_iff_isIso_app f).trans (forall_congr' fun v ↦ fgModuleCat_isIso_iff (f.app v))

/-- A representation `X : Rep K ℓ` is a zero object iff every vector space `X(v)` is trivial. -/
theorem isZero_iff (X : Rep K ℓ) : IsZero X ↔ ∀ v : ParamPoset ℓ, Subsingleton (X.obj v) :=
  (Functor.isZero_iff X).trans (forall_congr' fun v ↦ fgModuleCat_isZero_iff (X.obj v))

end Basic

end Rep

section FreeOne

/-- Underlying finitely supported module carrier `PLift (v ≤ ↑x) →₀ K` of `K(v, x)`. -/
abbrev freeOneCarrier (K : Type u) [Field K] {ℓ : ℕ} (v : ExtParamPoset ℓ)
    (x : ParamPoset ℓ) : Type u := PLift (v ≤ (x : ExtParamPoset ℓ)) →₀ K

/-- The functor `K(v, -) : [0, ∞)^ℓ ⥤ FGModuleCat K` for `v ∈ [0, ∞)^ℓ_∞`, constructed uniformly
without case-splitting as `x ↦ (PLift (v ≤ ↑x) →₀ K)`. -/
def freeOne (K : Type u) [Field K] (ℓ : ℕ) (v : ExtParamPoset ℓ) : Rep K ℓ where
  obj x := FGModuleCat.of K (freeOneCarrier K v x)
  map f := FGModuleCat.ofHom (Finsupp.lmapDomain K K
    (fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom f))⟩))
  map_id x := FGModuleCat.hom_ext <| by
    have hid : (fun h : PLift (v ≤ (x : ExtParamPoset ℓ)) ↦
        (⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom (𝟙 x)))⟩ :
          PLift (v ≤ (x : ExtParamPoset ℓ)))) = _root_.id := by funext ⟨_⟩; rfl
    change Finsupp.lmapDomain K K _ = LinearMap.id; rw [hid, Finsupp.lmapDomain_id]
  map_comp {x y z} f g := FGModuleCat.hom_ext <| by
    let s₁ : PLift (v ≤ ↑x) → PLift (v ≤ ↑y) :=
      fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom f))⟩
    let s₂ : PLift (v ≤ ↑y) → PLift (v ≤ ↑z) :=
      fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom g))⟩
    exact Finsupp.lmapDomain_comp K K s₁ s₂

variable (K : Type u) [Field K] (ℓ : ℕ)

/-- Definitional `K`-linear identification `(freeOne K ℓ v).obj x ≃ₗ[K] freeOneCarrier K v x`. -/
def freeOneCarrierEquiv {v : ExtParamPoset ℓ} {x : ParamPoset ℓ} :
    ((freeOne K ℓ v).obj x) ≃ₗ[K] freeOneCarrier K v x := LinearEquiv.refl K _
private lemma freeOneCarrierEquiv_evalMap {v : ExtParamPoset ℓ} {x y : ParamPoset ℓ}
    (hxy : x ≤ y) (φ : (freeOne K ℓ v).obj x) :
    freeOneCarrierEquiv K ℓ (Rep.evalMap (freeOne K ℓ v) hxy φ) =
      Finsupp.mapDomain (fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr hxy)⟩)
        (freeOneCarrierEquiv K ℓ φ) := rfl

/-- At `v = ⊤` (`∞`), `K(∞, -)` is the zero functor. -/
theorem isZero_freeOne_top : IsZero (freeOne K ℓ ⊤) := by
  rw [Rep.isZero_iff]; intro x
  have : IsEmpty (PLift ((⊤ : ExtParamPoset ℓ) ≤ ↑x)) := ⟨fun ⟨h⟩ ↦ WithTop.not_top_le_coe x h⟩
  exact (freeOneCarrierEquiv K ℓ (v := ⊤) (x := x)).toEquiv.subsingleton

/-- When `¬ (v ≤ ↑x)`, the vector space `K(v, x)` is trivial. -/
theorem subsingleton_freeOne_obj_of_not_le {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (h : ¬ v ≤ (x : ExtParamPoset ℓ)) : Subsingleton ((freeOne K ℓ v).obj x) := by
  have : IsEmpty (PLift (v ≤ (x : ExtParamPoset ℓ))) := ⟨fun ⟨hle⟩ ↦ h hle⟩
  exact (freeOneCarrierEquiv K ℓ (v := v) (x := x)).toEquiv.subsingleton

/-- When `¬ (v ≤ ↑x)`, the object `K(v, x)` in `FGModuleCat K` is a zero object. -/
theorem isZero_freeOne_obj_of_not_le {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (h : ¬ v ≤ (x : ExtParamPoset ℓ)) : IsZero ((freeOne K ℓ v).obj x) :=
  (fgModuleCat_isZero_iff _).mpr (subsingleton_freeOne_obj_of_not_le K ℓ h)

/-- When `¬ (v ≤ ↑x)`, `K(v, x)` has dimension `0`. -/
@[simp] theorem finrank_freeOne_obj_of_not_le {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (h : ¬ v ≤ (x : ExtParamPoset ℓ)) : Module.finrank K ((freeOne K ℓ v).obj x) = 0 := by
  have := subsingleton_freeOne_obj_of_not_le K ℓ h; exact Module.finrank_zero_of_subsingleton

/-- When `¬ (v ≤ ↑x)`, the transition map `K(v, x ≤ y)` is the zero linear map. -/
theorem freeOne_evalMap_of_not_le {v : ExtParamPoset ℓ} {x y : ParamPoset ℓ} (hxy : x ≤ y)
    (hx : ¬ v ≤ (x : ExtParamPoset ℓ)) : Rep.evalMap (freeOne K ℓ v) hxy = 0 := by
  have := subsingleton_freeOne_obj_of_not_le K ℓ hx
  ext φ; rw [Subsingleton.elim φ 0, map_zero, LinearMap.zero_apply]

/-- Canonical `K`-linear isomorphism `K(v, x) ≃ₗ[K] K` whenever `v ≤ ↑x`. -/
def freeOneObjLinearEquiv {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (hvx : v ≤ (x : ExtParamPoset ℓ)) : ((freeOne K ℓ v).obj x) ≃ₗ[K] K :=
  (freeOneCarrierEquiv K ℓ).trans
    { toFun := fun φ ↦ φ ⟨hvx⟩, map_add' := fun φ ψ ↦ Finsupp.add_apply φ ψ ⟨hvx⟩
      map_smul' := fun c φ ↦ Finsupp.smul_apply c φ ⟨hvx⟩, invFun := fun c ↦ Finsupp.single ⟨hvx⟩ c
      left_inv := fun φ ↦ by ext ⟨_⟩; simp
      right_inv := fun c ↦ by simp }

private lemma freeOneObjLinearEquiv_eq {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (hvx : v ≤ (x : ExtParamPoset ℓ)) (φ : (freeOne K ℓ v).obj x) :
    freeOneObjLinearEquiv K ℓ hvx φ = (freeOneCarrierEquiv K ℓ φ) ⟨hvx⟩ := rfl
private lemma freeOneCarrierEquiv_freeOneObjLinearEquiv_symm {v : ExtParamPoset ℓ}
    {x : ParamPoset ℓ} (hvx : v ≤ (x : ExtParamPoset ℓ)) (c : K) :
    freeOneCarrierEquiv K ℓ ((freeOneObjLinearEquiv K ℓ hvx).symm c) =
      Finsupp.single ⟨hvx⟩ c := rfl

/-- When `v ≤ ↑x` and `x ≤ y`, the transition `K(v, x ≤ y)` corresponds to `id : K →ₗ[K] K`
under `freeOneObjLinearEquiv`. -/
@[simp] theorem freeOne_evalMap_of_le {v : ExtParamPoset ℓ} {x y : ParamPoset ℓ} (hxy : x ≤ y)
    (hvx : v ≤ (x : ExtParamPoset ℓ)) :
    (freeOneObjLinearEquiv K ℓ (hvx.trans (WithTop.coe_le_coe.mpr hxy))).toLinearMap.comp
      (Rep.evalMap (freeOne K ℓ v) hxy) = (freeOneObjLinearEquiv K ℓ hvx).toLinearMap := by
  ext φ; rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    freeOneObjLinearEquiv_eq, freeOneObjLinearEquiv_eq, freeOneCarrierEquiv_evalMap]
  let ψ := freeOneCarrierEquiv K ℓ φ
  have hψ : ψ = Finsupp.single ⟨hvx⟩ (ψ ⟨hvx⟩) := by ext ⟨_⟩; simp
  let step : PLift (v ≤ ↑x) → PLift (v ≤ ↑y) :=
    fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr hxy)⟩
  change (Finsupp.mapDomain step ψ) (step ⟨hvx⟩) = ψ ⟨hvx⟩; conv_lhs => rw [hψ]
  simp

/-- When `v ≤ ↑x` and `x ≤ y`, the transition morphism `K(v, x ≤ y)` is an isomorphism. -/
theorem isIso_freeOne_map_of_le {v : ExtParamPoset ℓ} {x y : ParamPoset ℓ} (hxy : x ≤ y)
    (hvx : v ≤ (x : ExtParamPoset ℓ)) : IsIso ((freeOne K ℓ v).map (ParamPoset.homOfLE hxy)) := by
  rw [fgModuleCat_isIso_iff]
  let e₁ := freeOneObjLinearEquiv K ℓ hvx
  let e₂ := freeOneObjLinearEquiv K ℓ (hvx.trans (WithTop.coe_le_coe.mpr hxy))
  have heq : Rep.evalMap (freeOne K ℓ v) hxy = (e₁.trans e₂.symm).toLinearMap := by
    ext φ; apply e₂.injective
    simpa [e₁, e₂] using LinearMap.congr_fun (freeOne_evalMap_of_le K ℓ hxy hvx) φ
  change Function.Bijective (Rep.evalMap (freeOne K ℓ v) hxy); rw [heq]
  exact (e₁.trans e₂.symm).bijective

/-- When `v ≤ ↑x`, `K(v, x)` has dimension `1`. -/
@[simp] theorem finrank_freeOne_obj_of_le {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (hvx : v ≤ (x : ExtParamPoset ℓ)) : Module.finrank K ((freeOne K ℓ v).obj x) = 1 :=
  (freeOneObjLinearEquiv K ℓ hvx).finrank_eq.trans (Module.finrank_self K)

/-- The canonical generator `1 ∈ K(v, v)` for a finite parameter `v ∈ [0, ∞)^ℓ`. -/
def freeOneGen (v : ParamPoset ℓ) : (freeOne K ℓ (v : ExtParamPoset ℓ)).obj v :=
  (freeOneObjLinearEquiv K ℓ (le_rfl : (v : ExtParamPoset ℓ) ≤ ↑v)).symm 1

@[simp] lemma freeOneObjLinearEquiv_freeOneGen (v : ParamPoset ℓ) :
    freeOneObjLinearEquiv K ℓ (le_rfl : (v : ExtParamPoset ℓ) ≤ ↑v) (freeOneGen K ℓ v) = 1 :=
  (freeOneObjLinearEquiv K ℓ (le_rfl : (v : ExtParamPoset ℓ) ≤ ↑v)).apply_symm_apply 1
lemma freeOneGen_ne_zero (v : ParamPoset ℓ) : freeOneGen K ℓ v ≠ 0 := fun h ↦
  one_ne_zero (α := K) <| by simpa [h] using (freeOneObjLinearEquiv_freeOneGen K ℓ v).symm

@[simp] lemma freeOne_evalMap_freeOneGen {v x : ParamPoset ℓ} (hvx : v ≤ x) :
    Rep.evalMap (freeOne K ℓ (v : ExtParamPoset ℓ)) hvx (freeOneGen K ℓ v) =
      (freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hvx)).symm 1 := by
  apply (freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hvx)).injective
  have h := LinearMap.congr_fun (freeOne_evalMap_of_le K ℓ hvx
    (le_rfl : (v : ExtParamPoset ℓ) ≤ ↑v)) (freeOneGen K ℓ v)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe] at h
  rw [h, freeOneObjLinearEquiv_freeOneGen, LinearEquiv.apply_symm_apply]
lemma freeOne_obj_eq_smul_evalMap_gen {v x : ParamPoset ℓ} (hvx : v ≤ x)
    (φ : (freeOne K ℓ (v : ExtParamPoset ℓ)).obj x) :
    φ = freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hvx) φ •
      Rep.evalMap (freeOne K ℓ (v : ExtParamPoset ℓ)) hvx (freeOneGen K ℓ v) := by
  apply (freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hvx)).injective
  rw [map_smul, freeOne_evalMap_freeOneGen, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Canonical subfunctor inclusion `K(w, -) ↪ K(v, -)` whenever `v ≤ w` in `[0, ∞)^ℓ_∞`. -/
def freeOneIncl {v w : ExtParamPoset ℓ} (hvw : v ≤ w) : freeOne K ℓ w ⟶ freeOne K ℓ v where
  app x := FGModuleCat.ofHom ((freeOneCarrierEquiv K ℓ).symm.toLinearMap.comp
    ((Finsupp.lmapDomain K K (fun h : PLift (w ≤ ↑x) ↦ ⟨hvw.trans h.down⟩)).comp
      (freeOneCarrierEquiv K ℓ).toLinearMap))
  naturality x y f := FGModuleCat.hom_ext <| by
    ext φ; apply (freeOneCarrierEquiv K ℓ (v := v) (x := y)).injective
    let iX : PLift (w ≤ ↑x) → PLift (v ≤ ↑x) := fun h ↦ ⟨hvw.trans h.down⟩
    let iY : PLift (w ≤ ↑y) → PLift (v ≤ ↑y) := fun h ↦ ⟨hvw.trans h.down⟩
    let mV : PLift (v ≤ ↑x) → PLift (v ≤ ↑y) :=
      fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom f))⟩
    let mW : PLift (w ≤ ↑x) → PLift (w ≤ ↑y) :=
      fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom f))⟩
    change (Finsupp.lmapDomain K K iY).comp (Finsupp.lmapDomain K K mW) (freeOneCarrierEquiv K ℓ φ)
      = (Finsupp.lmapDomain K K mV).comp (Finsupp.lmapDomain K K iX) (freeOneCarrierEquiv K ℓ φ)
    rw [← Finsupp.lmapDomain_comp K K, ← Finsupp.lmapDomain_comp K K]; rfl

private lemma freeOneCarrierEquiv_appMap_freeOneIncl {v w : ExtParamPoset ℓ} (hvw : v ≤ w)
    {x : ParamPoset ℓ} (φ : (freeOne K ℓ w).obj x) :
    freeOneCarrierEquiv K ℓ (Rep.appMap (freeOneIncl K ℓ hvw) x φ) =
      Finsupp.mapDomain (fun h : PLift (w ≤ ↑x) ↦ ⟨hvw.trans h.down⟩)
        (freeOneCarrierEquiv K ℓ φ) := rfl

@[simp] lemma freeOneIncl_app_symm {v w : ExtParamPoset ℓ} (hvw : v ≤ w) {x : ParamPoset ℓ}
    (hwx : w ≤ (x : ExtParamPoset ℓ)) (c : K) :
    Rep.appMap (freeOneIncl K ℓ hvw) x ((freeOneObjLinearEquiv K ℓ hwx).symm c) =
      (freeOneObjLinearEquiv K ℓ (hvw.trans hwx)).symm c := by
  apply (freeOneCarrierEquiv K ℓ).injective
  rw [freeOneCarrierEquiv_appMap_freeOneIncl, freeOneCarrierEquiv_freeOneObjLinearEquiv_symm,
    freeOneCarrierEquiv_freeOneObjLinearEquiv_symm, Finsupp.mapDomain_single]

@[simp] lemma freeOneIncl_app_freeOneGen {v w : ParamPoset ℓ} (hvw : v ≤ w) :
    Rep.appMap (freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hvw)) w (freeOneGen K ℓ w) =
      (freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hvw)).symm 1 := by simp [freeOneGen]

/-- The inclusion `K(v, -) ↪ K(v, -)` at reflexivity is the identity natural transformation. -/
@[simp] theorem freeOneIncl_refl (v : ExtParamPoset ℓ) :
    freeOneIncl K ℓ (le_refl v) = 𝟙 (freeOne K ℓ v) := by
  apply Rep.hom_ext; intro x φ; apply (freeOneCarrierEquiv K ℓ).injective
  rw [freeOneCarrierEquiv_appMap_freeOneIncl, Rep.appMap_id, LinearMap.id_apply]
  have hid : (fun h : PLift (v ≤ ↑x) ↦ (⟨(le_refl v).trans h.down⟩ : PLift (v ≤ ↑x))) =
      _root_.id := by funext ⟨_⟩; rfl
  rw [hid, Finsupp.mapDomain_id]

/-- Composition of parameter inclusions `K(w, -) ↪ K(v, -) ↪ K(u, -)` for `u ≤ v ≤ w`. -/
@[simp, reassoc] theorem freeOneIncl_comp {u v w : ExtParamPoset ℓ} (huv : u ≤ v) (hvw : v ≤ w) :
    freeOneIncl K ℓ hvw ≫ freeOneIncl K ℓ huv = freeOneIncl K ℓ (huv.trans hvw) := by
  apply Rep.hom_ext; intro x φ; apply (freeOneCarrierEquiv K ℓ).injective
  rw [Rep.appMap_comp_apply, freeOneCarrierEquiv_appMap_freeOneIncl,
    freeOneCarrierEquiv_appMap_freeOneIncl, freeOneCarrierEquiv_appMap_freeOneIncl]
  exact Finsupp.mapDomain_comp.symm

/-- The inclusion `freeOneIncl K ℓ hvw : K(w, -) ⟶ K(v, -)` is a monomorphism. -/
instance instMonoFreeOneIncl {v w : ExtParamPoset ℓ} (hvw : v ≤ w) :
    Mono (freeOneIncl K ℓ hvw) := by
  rw [Rep.mono_iff]; intro x φ ψ hφψ
  by_cases hwx : w ≤ (x : ExtParamPoset ℓ)
  · apply (freeOneObjLinearEquiv K ℓ hwx).injective
    have hφ := (LinearEquiv.symm_apply_apply (freeOneObjLinearEquiv K ℓ hwx) φ).symm
    have hψ := (LinearEquiv.symm_apply_apply (freeOneObjLinearEquiv K ℓ hwx) ψ).symm
    rw [hφ, hψ, freeOneIncl_app_symm, freeOneIncl_app_symm] at hφψ
    exact (freeOneObjLinearEquiv K ℓ (hvw.trans hwx)).symm.injective hφψ
  · have := subsingleton_freeOne_obj_of_not_le K ℓ hwx; exact Subsingleton.elim φ ψ

end FreeOne

section Yoneda
variable (K : Type u) [Field K] (ℓ : ℕ)

/-- Natural transformation `K(v, -) ⟶ X` corresponding to `m ∈ X(v)` for `v ∈ [0, ∞)^ℓ`. -/
def yonedaHom (v : ParamPoset ℓ) (X : Rep K ℓ) (m : X.obj v) :
    freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ X where
  app x := FGModuleCat.ofHom ((Finsupp.linearCombination K
    (fun h : PLift ((v : ExtParamPoset ℓ) ≤ ↑x) ↦
      Rep.evalMap X (WithTop.coe_le_coe.mp h.down) m)).comp (freeOneCarrierEquiv K ℓ).toLinearMap)
  naturality x y f := FGModuleCat.hom_ext <| by
    ext φ
    exact LinearMap.congr_fun (Finsupp.lmapDomain_linearCombination (R := K)
      (v := fun h : PLift ((v : ExtParamPoset ℓ) ≤ ↑x) ↦
        Rep.evalMap X (WithTop.coe_le_coe.mp h.down) m)
      (v' := fun h : PLift ((v : ExtParamPoset ℓ) ≤ ↑y) ↦
        Rep.evalMap X (WithTop.coe_le_coe.mp h.down) m)
      (fun h ↦ ⟨h.down.trans (WithTop.coe_le_coe.mpr (ParamPoset.leOfHom f))⟩)
      (Rep.evalMap X (ParamPoset.leOfHom f))
      fun h ↦ Rep.evalMap_comp_apply X (WithTop.coe_le_coe.mp h.down) (ParamPoset.leOfHom f) m)
      (freeOneCarrierEquiv K ℓ φ)

@[simp] lemma yonedaHom_app_symm (v : ParamPoset ℓ) (X : Rep K ℓ) (m : X.obj v)
    {x : ParamPoset ℓ} (hvx : (v : ExtParamPoset ℓ) ≤ ↑x) (c : K) :
    Rep.appMap (yonedaHom K ℓ v X m) x ((freeOneObjLinearEquiv K ℓ hvx).symm c) =
      c • Rep.evalMap X (WithTop.coe_le_coe.mp hvx) m := by
  change Finsupp.linearCombination K
    (fun h : PLift ((v : ExtParamPoset ℓ) ≤ ↑x) ↦ Rep.evalMap X (WithTop.coe_le_coe.mp h.down) m)
    (freeOneCarrierEquiv K ℓ ((freeOneObjLinearEquiv K ℓ hvx).symm c)) = _
  rw [freeOneCarrierEquiv_freeOneObjLinearEquiv_symm]; simp

@[simp] lemma yonedaHom_app_gen (v : ParamPoset ℓ) (X : Rep K ℓ) (m : X.obj v) :
    Rep.appMap (yonedaHom K ℓ v X m) v (freeOneGen K ℓ v) = m := by simp [freeOneGen]

/-- The Yoneda `K`-linear isomorphism `(K(v, -) ⟶ X) ≃ₗ[K] X(v)` sending `φ ↦ φ_v(1)`. -/
def yonedaLinearEquiv (v : ParamPoset ℓ) (X : Rep K ℓ) :
    (freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ X) ≃ₗ[K] X.obj v where
  toFun φ := Rep.appMap φ v (freeOneGen K ℓ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := yonedaHom K ℓ v X m
  left_inv φ := by
    apply Rep.hom_ext; intro x ψ; dsimp only
    by_cases hvx : v ≤ x
    · rw [freeOne_obj_eq_smul_evalMap_gen K ℓ hvx ψ, map_smul, map_smul,
        Rep.appMap_evalMap, Rep.appMap_evalMap, yonedaHom_app_gen]
    · have := subsingleton_freeOne_obj_of_not_le K ℓ
        (v := (v : ExtParamPoset ℓ)) (x := x) (by simpa [WithTop.coe_le_coe] using hvx)
      rw [Subsingleton.elim ψ 0, map_zero, map_zero]
  right_inv m := yonedaHom_app_gen K ℓ v X m

@[simp] lemma yonedaLinearEquiv_apply (v : ParamPoset ℓ) (X : Rep K ℓ)
    (φ : freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ X) :
    yonedaLinearEquiv K ℓ v X φ = Rep.appMap φ v (freeOneGen K ℓ v) := rfl

@[simp] lemma yonedaLinearEquiv_symm_apply (v : ParamPoset ℓ) (X : Rep K ℓ) (m : X.obj v) :
    (yonedaLinearEquiv K ℓ v X).symm m = yonedaHom K ℓ v X m := rfl

@[simp] lemma yonedaHom_comp (v : ParamPoset ℓ) {X Y : Rep K ℓ} (m : X.obj v) (f : X ⟶ Y) :
    yonedaHom K ℓ v X m ≫ f = yonedaHom K ℓ v Y (Rep.appMap f v m) := by
  apply (yonedaLinearEquiv K ℓ v Y).injective
  rw [yonedaLinearEquiv_apply, yonedaLinearEquiv_apply, Rep.appMap_comp_apply,
    yonedaHom_app_gen, yonedaHom_app_gen]

@[simp] lemma freeOneIncl_comp_yonedaHom {v w : ParamPoset ℓ} (hvw : v ≤ w) (X : Rep K ℓ)
    (m : X.obj v) :
    freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hvw) ≫ yonedaHom K ℓ v X m =
      yonedaHom K ℓ w X (Rep.evalMap X hvw m) := by
  apply (yonedaLinearEquiv K ℓ w X).injective
  rw [yonedaLinearEquiv_apply, yonedaLinearEquiv_apply, Rep.appMap_comp_apply,
    yonedaHom_app_gen, freeOneIncl_app_freeOneGen K ℓ hvw, yonedaHom_app_symm, one_smul]

/-- When `w ≤ v` in `[0, ∞)^ℓ`, `Nat(K(v, -), K(w, -)) ≃ₗ[K] K`, sending `freeOneIncl` to `1`. -/
def freeOneHomLinearEquiv {v w : ParamPoset ℓ} (hwv : w ≤ v) :
    (freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) ≃ₗ[K] K :=
  (yonedaLinearEquiv K ℓ v (freeOne K ℓ (w : ExtParamPoset ℓ))).trans
    (freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hwv))

@[simp] lemma freeOneHomLinearEquiv_freeOneIncl {v w : ParamPoset ℓ} (hwv : w ≤ v) :
    freeOneHomLinearEquiv K ℓ hwv (freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hwv)) = 1 := by
  change freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hwv)
    (Rep.appMap (freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hwv)) v (freeOneGen K ℓ v)) = 1
  rw [freeOneIncl_app_freeOneGen K ℓ hwv, LinearEquiv.apply_symm_apply]

@[simp] lemma freeOneHomLinearEquiv_symm_apply {v w : ParamPoset ℓ} (hwv : w ≤ v) (c : K) :
    (freeOneHomLinearEquiv K ℓ hwv).symm c =
      c • freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hwv) := by
  apply (freeOneHomLinearEquiv K ℓ hwv).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, freeOneHomLinearEquiv_freeOneIncl,
    smul_eq_mul, mul_one]

/-- When `¬ (w ≤ v)` in `[0, ∞)^ℓ`, `Nat(K(v, -), K(w, -)) = 0`. -/
theorem subsingleton_freeOne_hom {v w : ParamPoset ℓ} (h : ¬ w ≤ v) :
    Subsingleton (freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) := by
  have := subsingleton_freeOne_obj_of_not_le K ℓ
    (v := (w : ExtParamPoset ℓ)) (x := v) (by simpa [WithTop.coe_le_coe] using h)
  exact (yonedaLinearEquiv K ℓ v (freeOne K ℓ (w : ExtParamPoset ℓ))).toEquiv.subsingleton

/-- When `¬ (w ≤ v)` in `[0, ∞)^ℓ`, every morphism `K(v, -) ⟶ K(w, -)` is zero. -/
theorem freeOne_hom_eq_zero_of_not_le {v w : ParamPoset ℓ} (h : ¬ w ≤ v)
    (f : freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) : f = 0 :=
  @Subsingleton.elim _ (subsingleton_freeOne_hom K ℓ h) f 0

/-- Uniform `K`-linear scalar extraction `(K(v, -) ⟶ K(w, -)) →ₗ[K] K` returning the scalar
multiple of `K(v, -) ↪ K(w, -)` when `w ≤ v` and `0` otherwise. -/
def freeOneHomScalar (v w : ParamPoset ℓ) :
    (freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) →ₗ[K] K :=
  (Finsupp.linearCombination K (fun _ : PLift ((w : ExtParamPoset ℓ) ≤ ↑v) ↦ (1 : K))).comp
    ((freeOneCarrierEquiv K ℓ).toLinearMap.comp
      (yonedaLinearEquiv K ℓ v (freeOne K ℓ (w : ExtParamPoset ℓ))).toLinearMap)

lemma freeOneHomScalar_eq_of_le {v w : ParamPoset ℓ} (hwv : w ≤ v)
    (f : freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) :
    freeOneHomScalar K ℓ v w f = freeOneHomLinearEquiv K ℓ hwv f := by
  let φ := freeOneCarrierEquiv K ℓ (yonedaLinearEquiv K ℓ v (freeOne K ℓ ↑w) f)
  have hφ : φ = Finsupp.single ⟨WithTop.coe_le_coe.mpr hwv⟩ (φ ⟨WithTop.coe_le_coe.mpr hwv⟩) := by
    ext ⟨_⟩; simp
  change Finsupp.linearCombination K _ φ = φ ⟨WithTop.coe_le_coe.mpr hwv⟩
  conv_lhs => rw [hφ]
  simp

lemma freeOneHomScalar_eq_zero_of_not_le {v w : ParamPoset ℓ} (h : ¬ w ≤ v)
    (f : freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) :
    freeOneHomScalar K ℓ v w f = 0 := by rw [freeOne_hom_eq_zero_of_not_le K ℓ h f, map_zero]

lemma le_of_freeOneHomScalar_ne_zero {v w : ParamPoset ℓ}
    {f : freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)}
    (hf : freeOneHomScalar K ℓ v w f ≠ 0) : w ≤ v := by
  by_contra hnot; exact hf (freeOneHomScalar_eq_zero_of_not_le K ℓ hnot f)

lemma eq_smul_freeOneIncl_of_le {v w : ParamPoset ℓ} (hwv : w ≤ v)
    (f : freeOne K ℓ (v : ExtParamPoset ℓ) ⟶ freeOne K ℓ (w : ExtParamPoset ℓ)) :
    f = freeOneHomScalar K ℓ v w f • freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hwv) := by
  rw [freeOneHomScalar_eq_of_le K ℓ hwv, ← freeOneHomLinearEquiv_symm_apply K ℓ hwv,
    LinearEquiv.symm_apply_apply]

/-- Every single-generator functor `K(v, -)` (`v ∈ [0, ∞)^ℓ_∞`) lifts morphisms across
epimorphisms in `Rep K ℓ`. -/
theorem freeOne_exists_lift_of_epi (v : ExtParamPoset ℓ) {Y Z : Rep K ℓ} (p : Y ⟶ Z) [Epi p]
    (g : freeOne K ℓ v ⟶ Z) : ∃ f : freeOne K ℓ v ⟶ Y, f ≫ p = g := by
  induction v using WithTop.recTopCoe with
  | top => exact ⟨0, (isZero_freeOne_top K ℓ).eq_of_src _ _⟩
  | coe v₀ =>
    obtain ⟨y, hy⟩ := (Rep.epi_iff p).mp inferInstance v₀ (yonedaLinearEquiv K ℓ v₀ Z g)
    exact ⟨yonedaHom K ℓ v₀ Y y, by
      rw [yonedaHom_comp, hy, ← yonedaLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply]⟩

/-- `K(v, -)` is a projective object in `Rep K ℓ` for every `v ∈ [0, ∞)^ℓ_∞`. -/
instance instProjectiveFreeOne (v : ExtParamPoset ℓ) : Projective (freeOne K ℓ v) where
  factors g p _ := freeOne_exists_lift_of_epi K ℓ v p g

end Yoneda

section FreeTuples
variable (K : Type u) [Field K] (ℓ : ℕ)

/-- Free functor `⨁_{j=1}^m K(v_j, -)` associated with a tuple `v : ParamTuple ℓ m`. -/
abbrev freeTuple {m : ℕ} (v : ParamTuple ℓ m) : Rep K ℓ :=
  ⨁ fun j : Fin m ↦ freeOne K ℓ (v j : ExtParamPoset ℓ)

variable {K ℓ} in
/-- A representation `X : Rep K ℓ` is free if it is isomorphic to `freeTuple K ℓ v` for some
tuple `v : ParamTuple ℓ m`. -/
def IsFreeRep (X : Rep K ℓ) : Prop :=
  ∃ (m : ℕ) (v : ParamTuple ℓ m), Nonempty (freeTuple K ℓ v ≅ X)

/-- Every `freeTuple K ℓ v` lifts morphisms across epimorphisms in `Rep K ℓ`. -/
theorem freeTuple_exists_lift_of_epi {m : ℕ} (v : ParamTuple ℓ m) {Y Z : Rep K ℓ}
    (p : Y ⟶ Z) [Epi p] (g : freeTuple K ℓ v ⟶ Z) : ∃ f : freeTuple K ℓ v ⟶ Y, f ≫ p = g := by
  choose f hf using fun j : Fin m ↦ freeOne_exists_lift_of_epi K ℓ ↑(v j) p
    (biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j ≫ g)
  exact ⟨biproduct.desc f, biproduct.hom_ext' _ _ fun j ↦ by rw [biproduct.ι_desc_assoc, hf]⟩

/-- The `K`-subspace of `n × m` matrices `M` satisfying `(v, w) ∈ presentationCone ℓ M`. -/
def freeTupleHomSubmodule {m n : ℕ} (v : ParamTuple ℓ m) (w : ParamTuple ℓ n) :
    Submodule K (Matrix (Fin n) (Fin m) K) where
  carrier := {M | (v, w) ∈ presentationCone ℓ M}
  zero_mem' := by simp
  add_mem' {M₁ M₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, mem_presentationCone_iff] at h₁ h₂ ⊢
    intro i j hij
    by_cases hM₁ : M₁ i j = 0
    · exact h₂ i j (by simpa [hM₁] using hij)
    · exact h₁ i j hM₁
  smul_mem' _ {M} hM := by
    rw [Set.mem_ofPred_eq, mem_presentationCone_iff] at hM ⊢
    exact fun i j hij ↦ hM i j (right_ne_zero_of_mul hij)

@[simp] lemma mem_freeTupleHomSubmodule_iff {m n : ℕ} (v : ParamTuple ℓ m) (w : ParamTuple ℓ n)
    (M : Matrix (Fin n) (Fin m) K) :
    M ∈ freeTupleHomSubmodule K ℓ v w ↔ (v, w) ∈ presentationCone ℓ M := Iff.rfl

/-- Component morphism `K(v_j, -) ⟶ K(w_i, -)` induced by the `(i, j)` entry of `P` on `S_P`. -/
def coneEntryHom {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (j : Fin m) (i : Fin n) :
    freeOne K ℓ (p.1 j : ExtParamPoset ℓ) ⟶ freeOne K ℓ (p.2 i : ExtParamPoset ℓ) := by
  classical
  exact if hP : P i j = 0 then 0
    else P i j • freeOneIncl K ℓ
      (WithTop.coe_le_coe.mpr ((mem_presentationCone_iff ℓ P p).mp hp i j hP))

lemma coneEntryHom_of_eq_zero {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    {j : Fin m} {i : Fin n} (h0 : P i j = 0) : coneEntryHom K ℓ hp j i = 0 := by
  simp [coneEntryHom, h0]

lemma coneEntryHom_of_le {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    {j : Fin m} {i : Fin n} (hle : p.2 i ≤ p.1 j) :
    coneEntryHom K ℓ hp j i = P i j • freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hle) := by
  classical
  by_cases hP : P i j = 0 <;> simp [coneEntryHom, hP]

@[simp] lemma freeOneHomScalar_coneEntryHom {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (j : Fin m) (i : Fin n) :
    freeOneHomScalar K ℓ (p.1 j) (p.2 i) (coneEntryHom K ℓ hp j i) = P i j := by
  by_cases hP : P i j = 0
  · rw [coneEntryHom_of_eq_zero K ℓ hp hP, map_zero, hP]
  · have hle : p.2 i ≤ p.1 j := (mem_presentationCone_iff ℓ P p).mp hp i j hP
    rw [coneEntryHom_of_le K ℓ hp hle, map_smul, freeOneHomScalar_eq_of_le K ℓ hle,
      freeOneHomLinearEquiv_freeOneIncl, smul_eq_mul, mul_one]

/-- Morphism `freeTuple K ℓ p.1 ⟶ freeTuple K ℓ p.2` determined by `P` and
`p = (v, w) ∈ presentationCone ℓ P`. -/
def freeTupleHomOfCone {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P) :
    freeTuple K ℓ p.1 ⟶ freeTuple K ℓ p.2 :=
  biproduct.matrix (coneEntryHom K ℓ hp)

@[simp] lemma ι_freeTupleHomOfCone_π {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (j : Fin m) (i : Fin n) :
    biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(p.1 j')) j ≫ freeTupleHomOfCone K ℓ hp ≫
      biproduct.π (fun i' : Fin n ↦ freeOne K ℓ ↑(p.2 i')) i = coneEntryHom K ℓ hp j i := by
  simp [freeTupleHomOfCone]

/-- Naturality of `freeTupleHomOfCone` with respect to parameter inclusions on `S_P`. -/
theorem map_freeOneIncl_comp_freeTupleHomOfCone {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p q : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (hq : q ∈ presentationCone ℓ P) (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    biproduct.map (fun j : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (h₁ j))) ≫
      freeTupleHomOfCone K ℓ hp = freeTupleHomOfCone K ℓ hq ≫
        biproduct.map (fun i : Fin n ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (h₂ i))) := by
  rw [freeTupleHomOfCone, freeTupleHomOfCone, biproduct.map_matrix, biproduct.matrix_map]
  congr 1; funext j i
  by_cases hP : P i j = 0
  · simp [coneEntryHom_of_eq_zero K ℓ hp hP, coneEntryHom_of_eq_zero K ℓ hq hP]
  · rw [coneEntryHom_of_le K ℓ hp ((mem_presentationCone_iff ℓ P p).mp hp i j hP),
      coneEntryHom_of_le K ℓ hq ((mem_presentationCone_iff ℓ P q).mp hq i j hP),
      Linear.comp_smul, Linear.smul_comp, freeOneIncl_comp, freeOneIncl_comp]

/-- Underlying `n × m` matrix of a morphism `f : freeTuple K ℓ v ⟶ freeTuple K ℓ w`. -/
def freeTupleMatrix {m n : ℕ} {v : ParamTuple ℓ m} {w : ParamTuple ℓ n}
    (f : freeTuple K ℓ v ⟶ freeTuple K ℓ w) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j ↦ freeOneHomScalar K ℓ (v j) (w i)
    (biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j ≫ f ≫
      biproduct.π (fun i' : Fin n ↦ freeOne K ℓ ↑(w i')) i)

@[simp] lemma freeTupleMatrix_apply {m n : ℕ} {v : ParamTuple ℓ m} {w : ParamTuple ℓ n}
    (f : freeTuple K ℓ v ⟶ freeTuple K ℓ w) (i : Fin n) (j : Fin m) :
    freeTupleMatrix K ℓ f i j = freeOneHomScalar K ℓ (v j) (w i)
      (biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j ≫ f ≫
        biproduct.π (fun i' : Fin n ↦ freeOne K ℓ ↑(w i')) i) := rfl

lemma freeTupleMatrix_mem_presentationCone {m n : ℕ} {v : ParamTuple ℓ m} {w : ParamTuple ℓ n}
    (f : freeTuple K ℓ v ⟶ freeTuple K ℓ w) :
    (v, w) ∈ presentationCone ℓ (freeTupleMatrix K ℓ f) :=
  (mem_presentationCone_iff ℓ _ _).mpr fun _ _ hij ↦
    le_of_freeOneHomScalar_ne_zero K ℓ (by simpa using hij)

/-- Matrix isomorphism `(freeTuple K ℓ v ⟶ freeTuple K ℓ w) ≃ₗ[K] ↥(freeTupleHomSubmodule K ℓ v w)`
identifying morphisms between free functors with `n × m` matrices `M` on `presentationCone ℓ M`. -/
def freeTupleHomLinearEquiv {m n : ℕ} (v : ParamTuple ℓ m) (w : ParamTuple ℓ n) :
    (freeTuple K ℓ v ⟶ freeTuple K ℓ w) ≃ₗ[K] ↥(freeTupleHomSubmodule K ℓ v w) where
  toFun f := ⟨freeTupleMatrix K ℓ f,
    (mem_freeTupleHomSubmodule_iff K ℓ v w _).mpr (freeTupleMatrix_mem_presentationCone K ℓ f)⟩
  map_add' f g := by ext i j; simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by ext i j; simp [Linear.smul_comp, Linear.comp_smul]
  invFun M := freeTupleHomOfCone K ℓ ((mem_freeTupleHomSubmodule_iff K ℓ v w M.1).mp M.2)
  left_inv f := by
    apply biproduct.hom_ext; intro i; apply biproduct.hom_ext'; intro j; dsimp only
    rw [ι_freeTupleHomOfCone_π K ℓ (p := (v, w)) (freeTupleMatrix_mem_presentationCone K ℓ f) j i]
    set g := biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j ≫ f ≫
      biproduct.π (fun i' : Fin n ↦ freeOne K ℓ ↑(w i')) i
    by_cases hle : w i ≤ v j
    · rw [coneEntryHom_of_le K ℓ (freeTupleMatrix_mem_presentationCone K ℓ f) hle,
        freeTupleMatrix_apply]
      exact (eq_smul_freeOneIncl_of_le K ℓ hle g).symm
    · have hg0 : g = 0 := freeOne_hom_eq_zero_of_not_le K ℓ hle g
      have hM0 : freeTupleMatrix K ℓ f i j = 0 := by
        rw [freeTupleMatrix_apply]
        exact (congrArg (freeOneHomScalar K ℓ (v j) (w i)) hg0).trans (map_zero _)
      rw [coneEntryHom_of_eq_zero K ℓ (freeTupleMatrix_mem_presentationCone K ℓ f) hM0, hg0]
  right_inv M := by
    ext i j; dsimp only [freeTupleMatrix_apply]
    rw [ι_freeTupleHomOfCone_π K ℓ (p := (v, w))
      ((mem_freeTupleHomSubmodule_iff K ℓ v w M.1).mp M.2) j i]
    exact freeOneHomScalar_coneEntryHom K ℓ
      ((mem_freeTupleHomSubmodule_iff K ℓ v w M.1).mp M.2) j i

@[simp] lemma freeTupleHomLinearEquiv_symm_apply {m n : ℕ} (v : ParamTuple ℓ m)
    (w : ParamTuple ℓ n) (M : ↥(freeTupleHomSubmodule K ℓ v w)) :
    (freeTupleHomLinearEquiv K ℓ v w).symm M =
      freeTupleHomOfCone K ℓ ((mem_freeTupleHomSubmodule_iff K ℓ v w M.1).mp M.2) := rfl

@[simp] lemma freeTupleHomLinearEquiv_freeTupleHomOfCone {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P) :
    ((freeTupleHomLinearEquiv K ℓ p.1 p.2 (freeTupleHomOfCone K ℓ hp) :
      ↥(freeTupleHomSubmodule K ℓ p.1 p.2)) : Matrix (Fin n) (Fin m) K) = P := by
  ext i j; change freeTupleMatrix K ℓ (freeTupleHomOfCone K ℓ hp) i j = P i j
  rw [freeTupleMatrix_apply, ι_freeTupleHomOfCone_π]
  exact freeOneHomScalar_coneEntryHom K ℓ hp j i

end FreeTuples

section Generates
variable {K : Type u} [Field K] {ℓ : ℕ}

/-- Canonical morphism `[x_i | i ∈ I] : ⨁_{i ∈ I} K(v_i, -) ⟶ X` induced by `x_i ∈ X(v_i)`. -/
def generatorDesc {I : Type*} [Finite I] (X : Rep K ℓ) (v : I → ParamPoset ℓ)
    (x : ∀ i, X.obj (v i)) : (⨁ fun i : I ↦ freeOne K ℓ (v i : ExtParamPoset ℓ)) ⟶ X :=
  biproduct.desc fun i : I ↦ yonedaHom K ℓ (v i) X (x i)

/-- Pointwise range of `generatorDesc X v x` at `u` equals the `K`-span of `X(v_i ≤ u)(x_i)`. -/
theorem range_appMap_generatorDesc {I : Type*} [Finite I] (X : Rep K ℓ) (v : I → ParamPoset ℓ)
    (x : ∀ i, X.obj (v i)) (u : ParamPoset ℓ) :
    LinearMap.range (Rep.appMap (generatorDesc X v x) u) =
      Submodule.span K {y : X.obj u | ∃ (i : I) (h : v i ≤ u), Rep.evalMap X h (x i) = y} := by
  cases nonempty_fintype I
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hdesc : generatorDesc X v x =
        ∑ i : I, biproduct.π (fun j : I ↦ freeOne K ℓ ↑(v j)) i ≫ yonedaHom K ℓ (v i) X (x i) :=
      biproduct.desc_eq
    have hz : Rep.appMap (generatorDesc X v x) u z =
        ∑ i : I, Rep.appMap (yonedaHom K ℓ (v i) X (x i)) u
          (Rep.appMap (biproduct.π (fun j : I ↦ freeOne K ℓ ↑(v j)) i) u z) := by
      rw [hdesc, Rep.appMap_sum, LinearMap.coe_sum, Finset.sum_apply]; rfl
    rw [hz]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    set φ := Rep.appMap (biproduct.π (fun j : I ↦ freeOne K ℓ ↑(v j)) i) u z
    by_cases hvi : v i ≤ u
    · rw [freeOne_obj_eq_smul_evalMap_gen K ℓ hvi φ, map_smul, Rep.appMap_evalMap,
        yonedaHom_app_gen]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hvi, rfl⟩)
    · have := subsingleton_freeOne_obj_of_not_le K ℓ
        (v := (v i : ExtParamPoset ℓ)) (x := u) (by simpa [WithTop.coe_le_coe] using hvi)
      rw [Subsingleton.elim φ 0, map_zero]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hvi, rfl⟩
    refine ⟨Rep.appMap (biproduct.ι (fun j : I ↦ freeOne K ℓ ↑(v j)) i) u
      ((freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hvi)).symm 1), ?_⟩
    rw [← Rep.appMap_comp_apply, generatorDesc, biproduct.ι_desc, yonedaHom_app_symm, one_smul]

/-- A finite family `(x_i ∈ X(v_i))_{i ∈ I}` generates `X : Rep K ℓ` if
`[x_i | i ∈ I] : ⨁_{i ∈ I} K(v_i, -) ⟶ X` is an epimorphism. -/
def Generates {I : Type*} [Finite I] (X : Rep K ℓ) (v : I → ParamPoset ℓ)
    (x : ∀ i, X.obj (v i)) : Prop := Epi (generatorDesc X v x)

lemma generates_def {I : Type*} [Finite I] (X : Rep K ℓ) (v : I → ParamPoset ℓ)
    (x : ∀ i, X.obj (v i)) : Generates X v x ↔ Epi (generatorDesc X v x) := Iff.rfl

/-- A finite family `(x_i ∈ X(v_i))_{i ∈ I}` generates `X` iff at every `u`, `X(u)` is spanned by
the pushed elements `X(v_i ≤ u)(x_i)` for `v_i ≤ u`. -/
theorem generates_iff_forall_mem_span {I : Type*} [Finite I] (X : Rep K ℓ)
    (v : I → ParamPoset ℓ) (x : ∀ i, X.obj (v i)) :
    Generates X v x ↔ ∀ u : ParamPoset ℓ, (⊤ : Submodule K (X.obj u)) ≤
      Submodule.span K {y : X.obj u | ∃ (i : I) (h : v i ≤ u), Rep.evalMap X h (x i) = y} := by
  rw [generates_def, Rep.epi_iff]
  refine forall_congr' fun u ↦ ?_
  rw [← LinearMap.range_eq_top, range_appMap_generatorDesc, top_le_iff]

end Generates

end Papers.arxiv_2608_14915.Persistence
