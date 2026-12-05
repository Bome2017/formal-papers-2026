module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kopylov, Max Zinchenko, "Some
   remarks about integral categories", arXiv:2606.21248, https://arxiv.org/abs/2606.21248, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.08.014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Ambient Diagram Category and Rickard's One-Sided Integral Category

This module formalizes the construction and right-exactness properties of Jeremy Rickard's
preabelian category from Section 5 of *Some Remarks about Integral Categories*
(`arXiv:2606.21248`, `integral_cat.tex`), under standard Lean
axioms:

1. **Ambient abelian category of two-step diagrams (`TwoStepDiagram k`)**: for any field `k`, the
   category of diagrams $U \xrightarrow{\alpha} V \xrightarrow{\beta} W$ of `k`-vector spaces
   realized as `ComposableArrows (ModuleCat.{u} k) 2` has componentwise kernels, cokernels,
   monomorphisms, epimorphisms, and strictness (coimage–image comparison isomorphisms), and is
   therefore abelian.
2. **Rickard's full subcategory (`RickardCat k`)**: the full subcategory of `TwoStepDiagram k`
   cut out by `isRickardObj k`, requiring $V = \mathrm{im}\,\alpha + \ker\,\beta$. It is closed
   under quotients (hence cokernels), zero, and finite direct sums (biproducts), admits explicit
   kernels via `kernelSubmodule` and `kernelObj`, and is therefore `IsPreabelian`.
3. **Monomorphism reflection, right integrality, and right quasi-abelianity**: a morphism in
   `RickardCat k` is a monomorphism if and only if its image in `TwoStepDiagram k` is a
   monomorphism, pushouts coincide with ambient pushouts, every monomorphism is normal, and
   `RickardCat k` satisfies `IsRightIntegral`, `IsNormalMonoCategory`, and `IsRightQuasiAbelian`.

## Main declarations

- `TwoStepDiagram`, `TwoStepDiagram.kernelObjIso`, `TwoStepDiagram.cokernelObjIso`,
  `TwoStepDiagram.mono_iff`, `TwoStepDiagram.epi_iff`,
  `TwoStepDiagram.isIso_coimageImageComparison_iff`,
  `TwoStepDiagram.forall_isIso_coimageImageComparison`, `TwoStepDiagram.nonempty_abelian`.
- `isRickardObj`, `isRickardObj_def`, `isRickardObj_iff`, `isRickardObj_iff_forall`,
  `RickardCat`, `RickardCat.incl`, `RickardCat.instIsClosedUnderQuotientsIsRickardObj`,
  `RickardCat.instContainsZeroIsRickardObj`, `RickardCat.isRickardObj_biprod_eq`,
  `RickardCat.instHasFiniteBiproducts`.
- `RickardCat.kernelSubmodule`, `RickardCat.kernelDiagram`, `RickardCat.kernelObj`,
  `RickardCat.kernelInclusion`, `RickardCat.kernelFork`, `RickardCat.kernelLift`,
  `RickardCat.isLimitKernelFork`, `RickardCat.instHasKernels`,
  `RickardCat.kernelIsoKernelObj`, `RickardCat.instIsPreabelian`.
- `RickardCat.mono_iff_mono_incl`, `RickardCat.instPreservesMonomorphismsIncl`,
  `RickardCat.isPushout_map_iff`, `RickardCat.instIsRightIntegral`,
  `RickardCat.nonempty_normalMono_of_mono`, `RickardCat.instIsNormalMonoCategory`,
  `RickardCat.instIsRightQuasiAbelian`.

## Source correspondence

References `integral_cat.tex`, Section 5:
- Ambient abelian category $\mathcal{C}$ (diagram `(1)`, componentwise kernels/cokernels,
  strictness, and abelianity): `TwoStepDiagram`, `TwoStepDiagram.kernelObjIso`,
  `TwoStepDiagram.cokernelObjIso`, `TwoStepDiagram.mono_iff`, `TwoStepDiagram.epi_iff`,
  `TwoStepDiagram.isIso_coimageImageComparison_iff`,
  `TwoStepDiagram.forall_isIso_coimageImageComparison`, `TwoStepDiagram.nonempty_abelian`.
- Rickard's subcategory $\mathcal{D}$ ($V = \mathrm{im}\,\alpha + \ker\,\beta$), quotient closure,
  explicit kernels, and preabelian structure: `isRickardObj`, `RickardCat`,
  `RickardCat.instIsClosedUnderQuotientsIsRickardObj`, `RickardCat.kernelObj`,
  `RickardCat.isLimitKernelFork`, `RickardCat.instHasKernels`, `RickardCat.instIsPreabelian`.
- Monomorphism reflection and direct-sum closure: `RickardCat.mono_iff_mono_incl`,
  `RickardCat.isRickardObj_biprod_eq`,
  `RickardCat.instIsClosedUnderBinaryProductsIsRickardObj`,
  `RickardCat.instIsClosedUnderFiniteProductsIsRickardObj`,
  `RickardCat.instHasFiniteBiproducts`.
- Right integrality and right quasi-abelianity of $\mathcal{D}$:
  `RickardCat.isPushout_map_iff`, `RickardCat.instIsRightIntegral`,
  `RickardCat.nonempty_normalMono_of_mono`, `RickardCat.instIsNormalMonoCategory`,
  `RickardCat.instIsRightQuasiAbelian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21248

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  PaperLib.CategoryTheory.Preabelian
open scoped ZeroObject

/-! ### Part 1: The Ambient Abelian Category `TwoStepDiagram k` ($\mathcal{C}$) -/

section AmbientDiagramCategory

universe u

/-- The ambient abelian category $\mathcal{C}$ of two-step diagrams
$U \xrightarrow{\alpha} V \xrightarrow{\beta} W$ of vector spaces over a field `k`, realized as
`ComposableArrows (ModuleCat.{u} k) 2` (`Fin 3 ⥤ ModuleCat.{u} k`). -/
abbrev TwoStepDiagram (k : Type u) [Field k] : Type (u + 1) :=
  ComposableArrows (ModuleCat.{u} k) 2

namespace TwoStepDiagram

variable {k : Type u} [Field k]

/-- Construct a two-step diagram $U \xrightarrow{\alpha} V \xrightarrow{\beta} W$ in
`TwoStepDiagram k`. -/
abbrev mk (U V W : ModuleCat.{u} k) (α : U ⟶ V) (β : V ⟶ W) : TwoStepDiagram k :=
  ComposableArrows.mk₂ α β

/-- The first vector space $U$ of a two-step diagram $U \to V \to W$. -/
abbrev objU (X : TwoStepDiagram k) : ModuleCat.{u} k := X.obj 0

/-- The middle vector space $V$ of a two-step diagram $U \to V \to W$. -/
abbrev objV (X : TwoStepDiagram k) : ModuleCat.{u} k := X.obj 1

/-- The third vector space $W$ of a two-step diagram $U \to V \to W$. -/
abbrev objW (X : TwoStepDiagram k) : ModuleCat.{u} k := X.obj 2

/-- The first linear map $\alpha : U \to V$ of a two-step diagram. -/
abbrev α (X : TwoStepDiagram k) : X.objU ⟶ X.objV := X.map' 0 1

/-- The second linear map $\beta : V \to W$ of a two-step diagram. -/
abbrev β (X : TwoStepDiagram k) : X.objV ⟶ X.objW := X.map' 1 2

/-- Construct a morphism $(f, g, h) : X \to Y$ in `TwoStepDiagram k` from component linear maps
commuting with the diagram arrows. -/
abbrev homMk {X Y : TwoStepDiagram k}
    (f : X.objU ⟶ Y.objU) (g : X.objV ⟶ Y.objV) (h : X.objW ⟶ Y.objW)
    (wf : X.α ≫ g = f ≫ Y.α := by cat_disch)
    (wg : X.β ≫ h = g ≫ Y.β := by cat_disch) : X ⟶ Y :=
  ComposableArrows.homMk₂ f g h wf wg

/-- The first component $f : U \to U'$ of a morphism in `TwoStepDiagram k`. -/
abbrev homF {X Y : TwoStepDiagram k} (φ : X ⟶ Y) : X.objU ⟶ Y.objU := φ.app 0

/-- The middle component $g : V \to V'$ of a morphism in `TwoStepDiagram k`. -/
abbrev homG {X Y : TwoStepDiagram k} (φ : X ⟶ Y) : X.objV ⟶ Y.objV := φ.app 1

/-- The third component $h : W \to W'$ of a morphism in `TwoStepDiagram k`. -/
abbrev homH {X Y : TwoStepDiagram k} (φ : X ⟶ Y) : X.objW ⟶ Y.objW := φ.app 2

/-- Componentwise kernel isomorphism: for any morphism $\varphi : X \to Y$ in `TwoStepDiagram k`,
the $i$-th object of `kernel φ` is canonically isomorphic to `kernel (φ.app i)`. -/
def kernelObjIso {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (i : Fin 3) :
    (kernel φ).obj i ≅ kernel (φ.app i) :=
  PreservesKernel.iso ((evaluation (Fin 3) (ModuleCat.{u} k)).obj i) φ

/-- Compatibility of `kernelObjIso` (forward direction) with the kernel inclusions. -/
@[reassoc (attr := simp)]
lemma kernelObjIso_hom_comp_ι {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (i : Fin 3) :
    (kernelObjIso φ i).hom ≫ kernel.ι (φ.app i) = (kernel.ι φ).app i := by
  dsimp [kernelObjIso]
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι φ ((evaluation (Fin 3) (ModuleCat.{u} k)).obj i)

/-- Compatibility of `kernelObjIso` (inverse direction) with the kernel inclusions. -/
@[reassoc (attr := simp)]
lemma kernelObjIso_inv_comp_ι {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (i : Fin 3) :
    (kernelObjIso φ i).inv ≫ (kernel.ι φ).app i = kernel.ι (φ.app i) :=
  PreservesKernel.iso_inv_ι ((evaluation (Fin 3) (ModuleCat.{u} k)).obj i) φ

/-- Componentwise cokernel isomorphism: for any morphism $\varphi : X \to Y$ in
`TwoStepDiagram k`, the $i$-th object of `cokernel φ` is canonically isomorphic to
`cokernel (φ.app i)`. -/
def cokernelObjIso {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (i : Fin 3) :
    (cokernel φ).obj i ≅ cokernel (φ.app i) :=
  PreservesCokernel.iso ((evaluation (Fin 3) (ModuleCat.{u} k)).obj i) φ

/-- Compatibility of `cokernelObjIso` (forward direction) with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma π_comp_cokernelObjIso_hom {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (i : Fin 3) :
    (cokernel.π φ).app i ≫ (cokernelObjIso φ i).hom = cokernel.π (φ.app i) :=
  PreservesCokernel.π_iso_hom ((evaluation (Fin 3) (ModuleCat.{u} k)).obj i) φ

/-- Compatibility of `cokernelObjIso` (inverse direction) with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma π_comp_cokernelObjIso_inv {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (i : Fin 3) :
    cokernel.π (φ.app i) ≫ (cokernelObjIso φ i).inv = (cokernel.π φ).app i := by
  rw [Iso.comp_inv_eq, π_comp_cokernelObjIso_hom]

/-- A morphism $(f, g, h)$ in `TwoStepDiagram k` is a monomorphism iff `f`, `g`, and `h` are
monomorphisms in `ModuleCat.{u} k`. -/
lemma mono_iff {X Y : TwoStepDiagram k} (φ : X ⟶ Y) :
    Mono φ ↔ Mono (homF φ) ∧ Mono (homG φ) ∧ Mono (homH φ) := by
  rw [NatTrans.mono_iff_mono_app]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ by fin_cases i <;> assumption⟩

/-- A morphism $(f, g, h)$ in `TwoStepDiagram k` is an epimorphism iff `f`, `g`, and `h` are
epimorphisms in `ModuleCat.{u} k`. -/
lemma epi_iff {X Y : TwoStepDiagram k} (φ : X ⟶ Y) :
    Epi φ ↔ Epi (homF φ) ∧ Epi (homG φ) ∧ Epi (homH φ) := by
  rw [NatTrans.epi_iff_epi_app]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Componentwise strictness: a morphism $(f, g, h)$ in `TwoStepDiagram k` has an isomorphism as
its coimage–image comparison iff `f`, `g`, and `h` do in `ModuleCat.{u} k`. -/
theorem isIso_coimageImageComparison_iff {X Y : TwoStepDiagram k} (φ : X ⟶ Y) :
    IsIso (Abelian.coimageImageComparison φ) ↔
      IsIso (Abelian.coimageImageComparison (homF φ)) ∧
      IsIso (Abelian.coimageImageComparison (homG φ)) ∧
      IsIso (Abelian.coimageImageComparison (homH φ)) := by
  have happ : ∀ i : Fin 3, IsIso ((Abelian.coimageImageComparison φ).app i) ↔
      IsIso (Abelian.coimageImageComparison (φ.app i)) := fun i ↦ by
    rw [Abelian.FunctorCategory.coimageImageComparison_app']
    refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
    have h1 : IsIso (Abelian.coimageImageComparison (φ.app i) ≫
        (Abelian.FunctorCategory.imageObjIso φ i).inv) :=
      IsIso.of_isIso_comp_left (Abelian.FunctorCategory.coimageObjIso φ i).hom _
    exact IsIso.of_isIso_comp_right (Abelian.coimageImageComparison (φ.app i))
      (Abelian.FunctorCategory.imageObjIso φ i).inv
  rw [NatTrans.isIso_iff_isIso_app]
  exact ⟨fun h ↦ ⟨(happ 0).mp (h 0), (happ 1).mp (h 1), (happ 2).mp (h 2)⟩,
    fun ⟨h₀, h₁, h₂⟩ i ↦ (happ i).mpr (by fin_cases i <;> assumption)⟩

/-- Every morphism in `TwoStepDiagram k` has an isomorphism as its coimage–image comparison
(since `ModuleCat.{u} k` is abelian, hence every component is strict). -/
theorem forall_isIso_coimageImageComparison {X Y : TwoStepDiagram k} (φ : X ⟶ Y) :
    IsIso (Abelian.coimageImageComparison φ) :=
  (isIso_coimageImageComparison_iff φ).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- `TwoStepDiagram k` is an abelian category, deduced from componentwise strictness via
`Abelian.ofCoimageImageComparisonIsIso`. -/
theorem nonempty_abelian : Nonempty (Abelian (TwoStepDiagram k)) :=
  have : ∀ {X Y : TwoStepDiagram k} (φ : X ⟶ Y), IsIso (Abelian.coimageImageComparison φ) :=
    fun φ ↦ forall_isIso_coimageImageComparison φ
  ⟨Abelian.ofCoimageImageComparisonIsIso⟩

end TwoStepDiagram

end AmbientDiagramCategory

/-! ### Part 2: Rickard's Subcategory `RickardCat k` ($\mathcal{D}$) -/

section RickardCategory

universe u

/-- The object property on `TwoStepDiagram k` selecting diagrams
$U \xrightarrow{\alpha} V \xrightarrow{\beta} W$ with $V = \mathrm{im}\,\alpha + \ker\,\beta$. -/
def isRickardObj (k : Type u) [Field k] : ObjectProperty (TwoStepDiagram k) :=
  fun X ↦ LinearMap.range X.α.hom ⊔ LinearMap.ker X.β.hom = ⊤

/-- Characterization of `isRickardObj k X` as the submodule equality
$\mathrm{im}\,\alpha + \ker\,\beta = V$. -/
@[simp, grind =]
lemma isRickardObj_iff (k : Type u) [Field k] (X : TwoStepDiagram k) :
    isRickardObj k X ↔ LinearMap.range X.α.hom ⊔ LinearMap.ker X.β.hom = ⊤ :=
  Iff.rfl

/-- Unfolding identity for `isRickardObj`. -/
lemma isRickardObj_def (k : Type u) [Field k] (X : TwoStepDiagram k) :
    isRickardObj k X = (LinearMap.range X.α.hom ⊔ LinearMap.ker X.β.hom = ⊤) :=
  propext (isRickardObj_iff k X)

/-- Elementwise characterization of `isRickardObj k X`: every $v \in V$ decomposes as
$\alpha(u) + z$ with $u \in U$ and $\beta(z) = 0$. -/
lemma isRickardObj_iff_forall {k : Type u} [Field k] (X : TwoStepDiagram k) :
    isRickardObj k X ↔
      ∀ v : X.objV, ∃ (u : X.objU) (z : X.objV), X.β z = 0 ∧ X.α u + z = v := by
  rw [isRickardObj_iff, Submodule.eq_top_iff']
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (h v)
    obtain ⟨u, rfl⟩ := hy
    exact ⟨u, z, LinearMap.mem_ker.mp hz, hyz⟩
  · obtain ⟨u, z, hz, rfl⟩ := h v
    exact Submodule.mem_sup.mpr ⟨X.α u, ⟨u, rfl⟩, z, LinearMap.mem_ker.mpr hz, rfl⟩

/-- Rickard's subcategory $\mathcal{D}$ of `TwoStepDiagram k`, consisting of all two-step
diagrams $U \xrightarrow{\alpha} V \xrightarrow{\beta} W$ with
$V = \mathrm{im}\,\alpha + \ker\,\beta$. -/
abbrev RickardCat (k : Type u) [Field k] : Type (u + 1) :=
  (isRickardObj k).FullSubcategory

namespace RickardCat

/-- The full and faithful inclusion functor `RickardCat k ⥤ TwoStepDiagram k`. -/
abbrev incl (k : Type u) [Field k] : RickardCat k ⥤ TwoStepDiagram k :=
  (isRickardObj k).ι

section ImplicitField

variable {k : Type u} [Field k]

/-- Construct an object of `RickardCat k` from a diagram in `TwoStepDiagram k` satisfying
`isRickardObj k`. -/
abbrev mk {X : TwoStepDiagram k} (h : isRickardObj k X) : RickardCat k := ⟨X, h⟩

/-- Construct an object of `RickardCat k` from vector spaces $U, V, W$ and arrows
$\alpha : U \to V$, $\beta : V \to W$ satisfying $V = \mathrm{im}\,\alpha + \ker\,\beta$. -/
abbrev of (U V W : ModuleCat.{u} k) (α : U ⟶ V) (β : V ⟶ W)
    (h : LinearMap.range α.hom ⊔ LinearMap.ker β.hom = ⊤) : RickardCat k :=
  ⟨TwoStepDiagram.mk U V W α β, (isRickardObj_iff k (TwoStepDiagram.mk U V W α β)).mpr h⟩

/-- Construct a morphism in `RickardCat k` from a morphism between underlying two-step
diagrams. -/
abbrev homMk {X Y : RickardCat k} (φ : X.obj ⟶ Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk φ

/-- Componentwise extensionality for morphisms in `RickardCat k`. -/
@[ext]
lemma hom_ext {X Y : RickardCat k} {φ ψ : X ⟶ Y}
    (h₀ : φ.hom.app 0 = ψ.hom.app 0) (h₁ : φ.hom.app 1 = ψ.hom.app 1)
    (h₂ : φ.hom.app 2 = ψ.hom.app 2) : φ = ψ :=
  ObjectProperty.hom_ext _ (ComposableArrows.hom_ext₂ h₀ h₁ h₂)

/-- Naturality of a morphism in `TwoStepDiagram k` at the first arrow `0 ≤ 1`. -/
lemma nat_app_zero_one {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (u : X.objU) :
    (φ.app 1) (X.α u) = Y.α ((φ.app 0) u) := by
  have h := ConcreteCategory.congr_hom (φ.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 1))) u
  change (X.α ≫ φ.app 1) u = (φ.app 0 ≫ Y.α) u at h
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- Naturality of a morphism in `TwoStepDiagram k` at the second arrow `1 ≤ 2`. -/
lemma nat_app_one_two {X Y : TwoStepDiagram k} (φ : X ⟶ Y) (v : X.objV) :
    (φ.app 2) (X.β v) = Y.β ((φ.app 1) v) := by
  have h := ConcreteCategory.congr_hom (φ.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))) v
  change (X.β ≫ φ.app 2) v = (φ.app 1 ≫ Y.β) v at h
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- `isRickardObj k` is closed under quotients in `TwoStepDiagram k`. Consequently, cokernels in
`RickardCat k` exist and coincide with those in `TwoStepDiagram k`. -/
instance instIsClosedUnderQuotientsIsRickardObj :
    (isRickardObj k).IsClosedUnderQuotients where
  prop_of_epi {X Y} p hp hX := by
    rw [isRickardObj_iff_forall] at hX ⊢
    have hsurj : Function.Surjective (p.app 1) :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    intro v'
    obtain ⟨v, rfl⟩ := hsurj v'
    obtain ⟨u, z, hz, rfl⟩ := hX v
    refine ⟨(p.app 0) u, (p.app 1) z, ?_, ?_⟩
    · rw [← nat_app_one_two p z, hz, map_zero]
    · rw [map_add, nat_app_zero_one p u]

/-- `isRickardObj k` contains the zero diagram of `TwoStepDiagram k`. -/
instance instContainsZeroIsRickardObj : (isRickardObj k).ContainsZero := by
  refine ⟨0, isZero_zero (TwoStepDiagram k), ?_⟩
  rw [isRickardObj_iff_forall]
  have hsub : Subsingleton ((0 : TwoStepDiagram k).obj 1) :=
    ModuleCat.subsingleton_of_isZero (((evaluation (Fin 3) (ModuleCat.{u} k)).obj 1).map_isZero
      (isZero_zero _))
  intro v
  exact ⟨0, 0, by simp, Subsingleton.elim _ _⟩

private lemma isRickardObj_of_binaryBicone {X Y P : TwoStepDiagram k}
    (b : BinaryBicone X Y) (hb : b.IsBilimit) (hp : P = b.pt)
    (hX : isRickardObj k X) (hY : isRickardObj k Y) :
    isRickardObj k P := by
  subst hp
  rw [isRickardObj_iff_forall] at hX hY ⊢
  intro v
  obtain ⟨u₁, z₁, hz₁, hv₁⟩ := hX ((b.fst.app 1) v)
  obtain ⟨u₂, z₂, hz₂, hv₂⟩ := hY ((b.snd.app 1) v)
  refine ⟨(b.inl.app 0) u₁ + (b.inr.app 0) u₂, (b.inl.app 1) z₁ + (b.inr.app 1) z₂, ?_, ?_⟩
  · rw [map_add, ← nat_app_one_two b.inl z₁, ← nat_app_one_two b.inr z₂, hz₁, hz₂, map_zero,
      map_zero, add_zero]
  · have htot : (b.fst.app 1) ≫ (b.inl.app 1) + (b.snd.app 1) ≫ (b.inr.app 1) =
        𝟙 (b.pt.obj 1) := by
      have h := congr_app (IsBilimit.binary_total hb) 1
      simpa using h
    have hv : (b.inl.app 1) ((b.fst.app 1) v) + (b.inr.app 1) ((b.snd.app 1) v) = v := by
      have h := ConcreteCategory.congr_hom htot v
      simpa using h
    calc
      b.pt.α ((b.inl.app 0) u₁ + (b.inr.app 0) u₂) + ((b.inl.app 1) z₁ + (b.inr.app 1) z₂)
        = (b.pt.α ((b.inl.app 0) u₁) + (b.inl.app 1) z₁) +
            (b.pt.α ((b.inr.app 0) u₂) + (b.inr.app 1) z₂) := by
          rw [map_add]; abel
      _ = (b.inl.app 1) (X.α u₁ + z₁) + (b.inr.app 1) (Y.α u₂ + z₂) := by
          rw [← nat_app_zero_one b.inl u₁, ← nat_app_zero_one b.inr u₂, map_add, map_add]
      _ = v := by rw [hv₁, hv₂, hv]

/-- Direct-sum closure in `TwoStepDiagram k`: for objects `X` and `Y` satisfying `isRickardObj k`,
their biproduct `X ⊞ Y` also satisfies `isRickardObj k` and
$\mathrm{im}(\alpha_1 \oplus \alpha_2) + \ker(\beta_1 \oplus \beta_2) = \top$ in
`(X ⊞ Y).objV`. -/
theorem isRickardObj_biprod_eq {X Y : TwoStepDiagram k}
    (hX : isRickardObj k X) (hY : isRickardObj k Y) :
    isRickardObj k (X ⊞ Y) ∧
      LinearMap.range (X ⊞ Y).α.hom ⊔ LinearMap.ker (X ⊞ Y).β.hom = ⊤ :=
  have h : isRickardObj k (X ⊞ Y) :=
    isRickardObj_of_binaryBicone (BinaryBiproduct.bicone X Y)
      (BinaryBiproduct.isBilimit X Y) rfl hX hY
  ⟨h, (isRickardObj_iff k (X ⊞ Y)).mp h⟩

/-- `isRickardObj k` is closed under binary products in `TwoStepDiagram k`. -/
instance instIsClosedUnderBinaryProductsIsRickardObj :
    (isRickardObj k).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro P ⟨p⟩
    let X := p.diag.obj ⟨WalkingPair.left⟩
    let Y := p.diag.obj ⟨WalkingPair.right⟩
    have hX : isRickardObj k X := p.prop_diag_obj ⟨WalkingPair.left⟩
    have hY : isRickardObj k Y := p.prop_diag_obj ⟨WalkingPair.right⟩
    let c : BinaryFan X Y :=
      BinaryFan.mk (p.π.app ⟨WalkingPair.left⟩) (p.π.app ⟨WalkingPair.right⟩)
    have hc : IsLimit c :=
      BinaryFan.IsLimit.mk c
        (fun {W} f g ↦ p.isLimit.lift ⟨W,
          { app := fun j ↦ match j with
              | ⟨WalkingPair.left⟩ => f
              | ⟨WalkingPair.right⟩ => g
            naturality := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨⟨rfl⟩⟩ <;> simp }⟩)
        (fun {W} f g ↦ p.isLimit.fac _ ⟨WalkingPair.left⟩)
        (fun {W} f g ↦ p.isLimit.fac _ ⟨WalkingPair.right⟩)
        (fun {W} f g m hm₁ hm₂ ↦ p.isLimit.uniq ⟨W, _⟩ m (by
          rintro ⟨_ | _⟩
          · exact hm₁
          · exact hm₂))
    exact isRickardObj_of_binaryBicone (BinaryBicone.ofLimitCone hc)
      (binaryBiconeIsBilimitOfLimitConeOfIsLimit hc) rfl hX hY

/-- `isRickardObj k` is closed under finite products in `TwoStepDiagram k`. -/
instance instIsClosedUnderFiniteProductsIsRickardObj :
    (isRickardObj k).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- `RickardCat k` has all finite biproducts, inherited from `TwoStepDiagram k`. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts (RickardCat k) :=
  have : HasFiniteBiproducts (TwoStepDiagram k) :=
    Limits.HasFiniteBiproducts.of_hasFiniteProducts
  inferInstance

/-- The distinguished submodule $V_K = \mathrm{im}\,\alpha'' + \ker\,\beta''$ of the middle term
`(kernel φ.hom).obj 1` of the ambient kernel of a morphism `φ` in `RickardCat k`. -/
def kernelSubmodule {X Y : RickardCat k} (φ : X ⟶ Y) : Submodule k ((kernel φ.hom).obj 1) :=
  LinearMap.range (kernel φ.hom).α.hom ⊔ LinearMap.ker (kernel φ.hom).β.hom

/-- The ambient two-step diagram of the kernel of `φ` in `RickardCat k`, obtained by replacing
the middle term `(kernel φ.hom).obj 1` with `kernelSubmodule φ`. -/
def kernelDiagram {X Y : RickardCat k} (φ : X ⟶ Y) : TwoStepDiagram k :=
  TwoStepDiagram.mk ((kernel φ.hom).obj 0) (ModuleCat.of k (kernelSubmodule φ))
    ((kernel φ.hom).obj 2)
    (ModuleCat.ofHom ((kernel φ.hom).α.hom.codRestrict (kernelSubmodule φ) fun u ↦
      Submodule.mem_sup_left ⟨u, rfl⟩))
    (ModuleCat.ofHom ((kernel φ.hom).β.hom.comp (kernelSubmodule φ).subtype))

/-- `kernelDiagram φ` lies in Rickard's subcategory `isRickardObj k`. -/
lemma isRickardObj_kernelDiagram {X Y : RickardCat k} (φ : X ⟶ Y) :
    isRickardObj k (kernelDiagram φ) := by
  rw [isRickardObj_iff_forall]
  rintro ⟨v, hv⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Submodule.mem_sup.mp hv
  obtain ⟨u, rfl⟩ := hv₁
  exact ⟨u, ⟨v₂, Submodule.mem_sup_right hv₂⟩, LinearMap.mem_ker.mp hv₂, Subtype.ext hv12⟩

/-- The explicit kernel object of a morphism `φ` in `RickardCat k`. -/
@[expose]
def kernelObj {X Y : RickardCat k} (φ : X ⟶ Y) : RickardCat k :=
  mk (isRickardObj_kernelDiagram φ)

/-- The canonical monomorphism from `kernelDiagram φ` into the ambient kernel `kernel φ.hom`. -/
def kernelInclusion {X Y : RickardCat k} (φ : X ⟶ Y) : kernelDiagram φ ⟶ kernel φ.hom :=
  TwoStepDiagram.homMk (𝟙 _) (ModuleCat.ofHom (kernelSubmodule φ).subtype) (𝟙 _)
    (by ext u; rfl) (by ext v; rfl)

/-- The canonical inclusion `kernelInclusion φ : kernelDiagram φ ⟶ kernel φ.hom` is a
monomorphism in `TwoStepDiagram k`. -/
lemma mono_kernelInclusion {X Y : RickardCat k} (φ : X ⟶ Y) : Mono (kernelInclusion φ) := by
  rw [TwoStepDiagram.mono_iff]
  refine ⟨(ModuleCat.mono_iff_injective _).mpr fun a b hab ↦ hab,
    (ModuleCat.mono_iff_injective _).mpr Subtype.coe_injective,
    (ModuleCat.mono_iff_injective _).mpr fun a b hab ↦ hab⟩

/-- The explicit kernel fork of a morphism `φ` in `RickardCat k` supported on `kernelObj φ`. -/
@[expose]
def kernelFork {X Y : RickardCat k} (φ : X ⟶ Y) : KernelFork φ :=
  KernelFork.ofι (Z := kernelObj φ) (homMk (kernelInclusion φ ≫ kernel.ι φ.hom)) <| by
    apply ObjectProperty.hom_ext
    change (kernelInclusion φ ≫ kernel.ι φ.hom) ≫ φ.hom = 0
    rw [Category.assoc, kernel.condition, comp_zero]

/-- Elements in the image of the ambient kernel lift from a Rickard object land in
`kernelSubmodule φ`. -/
lemma kernel_lift_app_one_mem {X Y Z : RickardCat k} {φ : X ⟶ Y} {s : Z ⟶ X}
    (hs : s ≫ φ = 0) (v : Z.obj.objV) :
    ((kernel.lift φ.hom s.hom (congrArg InducedCategory.Hom.hom hs)).app 1) v ∈
      kernelSubmodule φ := by
  let l : Z.obj ⟶ kernel φ.hom := kernel.lift φ.hom s.hom (congrArg InducedCategory.Hom.hom hs)
  obtain ⟨u, z, hz, rfl⟩ := (isRickardObj_iff_forall Z.obj).mp Z.property v
  rw [map_add, nat_app_zero_one l u]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨(l.app 0) u, rfl⟩)
    (Submodule.mem_sup_right ?_)
  rw [LinearMap.mem_ker, ← nat_app_one_two l z, hz, map_zero]

/-- The induced kernel lift `Z ⟶ kernelObj φ` for a morphism `s : Z ⟶ X` satisfying
`s ≫ φ = 0` in `RickardCat k`. -/
def kernelLift {X Y Z : RickardCat k} {φ : X ⟶ Y} (s : Z ⟶ X) (hs : s ≫ φ = 0) :
    Z ⟶ kernelObj φ :=
  let l : Z.obj ⟶ kernel φ.hom := kernel.lift φ.hom s.hom (congrArg InducedCategory.Hom.hom hs)
  homMk (X := Z) (Y := kernelObj φ) (TwoStepDiagram.homMk (l.app 0)
    (ModuleCat.ofHom ((l.app 1).hom.codRestrict (kernelSubmodule φ) (kernel_lift_app_one_mem hs)))
    (l.app 2)
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro u; apply Subtype.ext
      change (l.app 1) (Z.obj.α u) = (kernel φ.hom).α ((l.app 0) u)
      exact nat_app_zero_one l u)
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
      change (l.app 2) (Z.obj.β v) = (kernel φ.hom).β ((l.app 1) v)
      exact nat_app_one_two l v))

/-- Composing `kernelLift s hs` with `kernelInclusion φ` recovers the ambient kernel lift. -/
lemma kernelLift_comp_inclusion {X Y Z : RickardCat k} {φ : X ⟶ Y} (s : Z ⟶ X) (hs : s ≫ φ = 0) :
    (kernelLift s hs).hom ≫ kernelInclusion φ =
      kernel.lift φ.hom s.hom (congrArg InducedCategory.Hom.hom hs) := by
  apply ComposableArrows.hom_ext₂
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro u; rfl
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; rfl

/-- `kernelFork φ` is a limiting kernel fork of `φ` in `RickardCat k`. -/
def isLimitKernelFork {X Y : RickardCat k} (φ : X ⟶ Y) : IsLimit (kernelFork φ) := by
  have hmono : Mono (kernelInclusion φ) := mono_kernelInclusion φ
  refine KernelFork.IsLimit.ofι (f := φ) (kernelFork φ).ι (KernelFork.condition _)
    (fun {Z} s hs ↦ kernelLift s hs)
    (fun {Z} s hs ↦ by
      apply ObjectProperty.hom_ext
      change ((kernelLift s hs).hom ≫ kernelInclusion φ) ≫ kernel.ι φ.hom = s.hom
      rw [kernelLift_comp_inclusion, kernel.lift_ι])
    (fun {Z} s hs m hm ↦ by
      apply ObjectProperty.hom_ext
      let m' : Z.obj ⟶ kernelDiagram φ := m.hom
      have hm' : (m' ≫ kernelInclusion φ) ≫ kernel.ι φ.hom = s.hom := by
        change (m ≫ (kernelFork φ).ι).hom = s.hom
        exact congrArg InducedCategory.Hom.hom hm
      have hmeq : m' ≫ kernelInclusion φ =
          kernel.lift φ.hom s.hom (congrArg InducedCategory.Hom.hom hs) := by
        rw [← cancel_mono (kernel.ι φ.hom), hm', kernel.lift_ι]
      exact (cancel_mono (kernelInclusion φ)).mp
        (hmeq.trans (kernelLift_comp_inclusion s hs).symm))

/-- `RickardCat k` has all kernels, computed via `kernelObj`. -/
instance instHasKernels : HasKernels (RickardCat k) where
  has_limit φ := HasLimit.mk ⟨_, isLimitKernelFork φ⟩

/-- Canonical isomorphism identifying `kernel φ` with `kernelObj φ` in `RickardCat k`. -/
def kernelIsoKernelObj {X Y : RickardCat k} (φ : X ⟶ Y) : kernel φ ≅ kernelObj φ :=
  limit.isoLimitCone ⟨kernelFork φ, isLimitKernelFork φ⟩

/-- Compatibility of `kernelIsoKernelObj` with the kernel inclusion. -/
@[reassoc]
lemma kernelIsoKernelObj_hom_comp_ι {X Y : RickardCat k} (φ : X ⟶ Y) :
    (kernelIsoKernelObj φ).hom ≫ (kernelFork φ).ι = kernel.ι φ :=
  limit.isoLimitCone_hom_π ⟨kernelFork φ, isLimitKernelFork φ⟩ WalkingParallelPair.zero

/-- `RickardCat k` is a preabelian category. -/
instance instIsPreabelian : PaperLib.CategoryTheory.Preabelian.IsPreabelian (RickardCat k) where
  hasFiniteProducts := inferInstance
  hasKernels := inferInstance
  hasCokernels := inferInstance

end ImplicitField

section RightExactness

variable {k : Type u} [Field k]

/-- A morphism in `RickardCat k` ($\mathcal{D}$) is a monomorphism iff its underlying morphism in
`TwoStepDiagram k` ($\mathcal{C}$) is a monomorphism. -/
theorem mono_iff_mono_incl {X Y : RickardCat k} (φ : X ⟶ Y) :
    Mono φ ↔ Mono ((incl k).map φ) := by
  refine ⟨fun hmono ↦ ?_, fun hmono ↦ (incl k).mono_of_mono_map hmono⟩
  have hι0 : (kernelFork φ).ι = 0 := (cancel_mono φ).mp (by simp)
  have hinc0 : kernelInclusion φ ≫ kernel.ι φ.hom = 0 := by
    have h := congrArg InducedCategory.Hom.hom hι0
    change kernelInclusion φ ≫ kernel.ι φ.hom = 0 at h
    exact h
  have hinc_zero : kernelInclusion φ = 0 :=
    (cancel_mono (kernel.ι φ.hom)).mp (by simpa using hinc0)
  have hsub_of_id : ∀ {M : ModuleCat.{u} k}, 𝟙 M = 0 → Subsingleton M := fun hid ↦ ⟨fun a b ↦ by
    have ha : a = 0 := by simpa using ConcreteCategory.congr_hom hid a
    have hb : b = 0 := by simpa using ConcreteCategory.congr_hom hid b
    exact ha.trans hb.symm⟩
  have hsub0 : Subsingleton ((kernel φ.hom).obj 0) := hsub_of_id (congr_app hinc_zero 0)
  have hsub2 : Subsingleton ((kernel φ.hom).obj 2) := hsub_of_id (congr_app hinc_zero 2)
  have hsub_bot : kernelSubmodule φ = ⊥ := by
    rw [eq_bot_iff]
    rintro v hv
    have h1 : ModuleCat.ofHom (kernelSubmodule φ).subtype = 0 := congr_app hinc_zero 1
    simpa using ConcreteCategory.congr_hom h1 ⟨v, hv⟩
  have hsub1 : Subsingleton ((kernel φ.hom).obj 1) := ⟨fun a b ↦ by
    have hmem : ∀ x : (kernel φ.hom).obj 1, x ∈ kernelSubmodule φ := fun x ↦
      Submodule.mem_sup_right (LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
    have ha : a = 0 := by have h := hmem a; rwa [hsub_bot] at h
    have hb : b = 0 := by have h := hmem b; rwa [hsub_bot] at h
    exact ha.trans hb.symm⟩
  have hk_zero : kernel.ι φ.hom = 0 := by
    apply ComposableArrows.hom_ext₂
    · exact (ModuleCat.isZero_of_subsingleton ((kernel φ.hom).obj 0)).eq_of_src _ _
    · exact (ModuleCat.isZero_of_subsingleton ((kernel φ.hom).obj 1)).eq_of_src _ _
    · exact (ModuleCat.isZero_of_subsingleton ((kernel φ.hom).obj 2)).eq_of_src _ _
  exact Preadditive.mono_of_kernel_zero hk_zero

/-- The inclusion functor `incl k : RickardCat k ⥤ TwoStepDiagram k` preserves monomorphisms. -/
instance instPreservesMonomorphismsIncl : (incl k).PreservesMonomorphisms where
  preserves φ _ := (mono_iff_mono_incl φ).mp inferInstance

/-- Pushout squares in `RickardCat k` ($\mathcal{D}$) coincide with pushout squares in
`TwoStepDiagram k` ($\mathcal{C}$). -/
theorem isPushout_map_iff {X Y Z P : RickardCat k} {f : X ⟶ Y} {g : X ⟶ Z}
    {inl : Y ⟶ P} {inr : Z ⟶ P} (h : f ≫ inl = g ≫ inr) :
    IsPushout ((incl k).map f) ((incl k).map g) ((incl k).map inl) ((incl k).map inr) ↔
      IsPushout f g inl inr :=
  IsPushout.map_iff (incl k) h

/-- `RickardCat k` ($\mathcal{D}$) is right integral: pushouts of monomorphisms are
monomorphisms. -/
instance instIsRightIntegral :
    PaperLib.CategoryTheory.Preabelian.IsRightIntegral (RickardCat k) where
  mono_of_isPushout_of_mono {X Y Z P f g inl inr} sq hf := by
    have hf' : Mono ((incl k).map f) := (mono_iff_mono_incl f).mp hf
    have sq' : IsPushout ((incl k).map f) ((incl k).map g)
        ((incl k).map inl) ((incl k).map inr) :=
      (isPushout_map_iff sq.w).mpr sq
    have hInt : PaperLib.CategoryTheory.Preabelian.IsIntegral (TwoStepDiagram k) :=
      PaperLib.CategoryTheory.Preabelian.isIntegral_of_abelian
    have hinr' : Mono ((incl k).map inr) := hInt.mono_of_isPushout_of_mono sq' hf'
    exact (mono_iff_mono_incl inr).mpr hinr'

/-- Every monomorphism in `RickardCat k` ($\mathcal{D}$) is a normal monomorphism (kernel of its
own cokernel). -/
theorem nonempty_normalMono_of_mono {X Y : RickardCat k} (j : X ⟶ Y) [Mono j] :
    Nonempty (NormalMono j) := by
  have hj' : Mono ((incl k).map j) := (mono_iff_mono_incl j).mp inferInstance
  have hc_incl : IsColimit (CokernelCofork.ofπ ((incl k).map (cokernel.π j))
      (by rw [← (incl k).map_comp, cokernel.condition, (incl k).map_zero])) :=
    isColimitOfHasCokernelOfPreservesColimit (incl k) j
  have hk_incl : IsLimit (KernelFork.ofι ((incl k).map j)
      (by rw [← (incl k).map_comp, cokernel.condition, (incl k).map_zero])) :=
    Abelian.monoIsKernelOfCokernel _ hc_incl
  have hk : IsLimit (KernelFork.ofι j (cokernel.condition j)) :=
    isLimitOfReflects (incl k) ((KernelFork.isLimitMapConeEquiv _ _).symm hk_incl)
  exact ⟨{ Z := cokernel j, g := cokernel.π j, w := cokernel.condition j, isLimit := hk }⟩

/-- Every monomorphism in `RickardCat k` ($\mathcal{D}$) is normal. -/
instance instIsNormalMonoCategory : IsNormalMonoCategory (RickardCat k) where
  normalMonoOfMono j _ := nonempty_normalMono_of_mono j

/-- `RickardCat k` ($\mathcal{D}$) is right quasi-abelian: pushouts of normal monomorphisms are
normal monomorphisms. -/
instance instIsRightQuasiAbelian :
    PaperLib.CategoryTheory.Preabelian.IsRightQuasiAbelian (RickardCat k) where
  normalMono_of_isPushout_of_normalMono {_ _ _ _ f _ _ inr} sq hf := by
    have := hf.some
    have hinr : Mono inr :=
      PaperLib.CategoryTheory.Preabelian.IsRightIntegral.mono_of_isPushout_of_mono sq inferInstance
    exact nonempty_normalMono_of_mono inr

end RightExactness

end RickardCat

end RickardCategory

end Papers.arxiv_2606_21248
