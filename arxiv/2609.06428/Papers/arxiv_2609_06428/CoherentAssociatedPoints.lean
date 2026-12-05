module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Stalk

import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Noetherianity, Support, and Associated Points of Coherent Sheaves

For a Noetherian scheme `X`, this module establishes the foundational coherent-sheaf machinery for
Section 8.5 (`\label{L:OneAss}`) of Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma*
(`arXiv:2609.06428v1`):

- **Coherence of quasi-coherent subsheaves and Noetherianity**: on a locally Noetherian scheme `X`,
  quasi-coherent subsheaves of coherent sheaves are coherent
  (`isCoherent_of_mono_of_isLocallyNoetherian`), and on a Noetherian scheme `X`, every object of
  `CoherentSheaf X` is Noetherian (`instIsNoetherianObjectCoherentSheaf`).
- **Stalk support and associated points**: stalk support (`support`), associated points
  (`associatedPoints`), finiteness (`finite_associatedPoints`), closure decomposition
  (`support_eq_biUnion_closure_associatedPoints`), and emptiness iff zero
  (`associatedPoints_eq_empty_iff_isZero`).
- **Ideal-sheaf filtrations and single-associated-point subsheaves (`\label{L:OneAss}`)**:
  `subschemeQuot`, `idealSmul`, power-annihilator bounds, and Artin–Rees construction of a coherent
  subsheaf with singleton associated-point set (`exists_mono_associatedPoints_eq_singleton`,
  `exists_subobject_associatedPoints_eq_singleton`).

## Main declarations

- `isCoherent_of_mono_of_isLocallyNoetherian`
- `instIsNoetherianObjectCoherentSheaf`, `support`, `associatedPoints`,
  `mem_associatedPoints_iff_of_mem`, `finite_associatedPoints`,
  `support_eq_biUnion_closure_associatedPoints`, `associatedPoints_eq_empty_iff_isZero`
- `subschemeQuot`, `idealSmul`, `exists_pow_le_annihilator_of_support_subset`
- `exists_mono_associatedPoints_eq_singleton`, `exists_subobject_associatedPoints_eq_singleton`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace ZeroObject
  TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

/-! ### 1. Coherence of Quasi-Coherent Subsheaves and Noetherianity of `CoherentSheaf X` -/

/-- On a locally Noetherian scheme `X`, every quasi-coherent subobject of a coherent `𝒪_X`-module
is coherent. -/
theorem isCoherent_of_mono_of_isLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    {K M : X.Modules} (i : K ⟶ M) [Mono i] [K.IsQuasicoherent] [M.IsCoherent] :
    K.IsCoherent := by
  have : K.IsFiniteType := Scheme.Modules.isFiniteType_of_finite_sections K fun U hU ↦ by
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : Module.Finite Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj M) :=
      M.finite_sections_of_isAffineOpen U hU
    have hmono : Mono (C := SheafOfModules X.ringCatSheaf) i :=
      inferInstanceAs (Mono (C := X.Modules) i)
    have hmap := (SheafOfModules.evaluation X.ringCatSheaf (op U)).map_mono i
    exact Module.Finite.of_injective (((Scheme.Modules.sectionsFunctor U).map i).hom)
      ((ModuleCat.mono_iff_injective _).mp hmap)
  exact Scheme.Modules.isCoherent_of_mono_of_isFiniteType i

noncomputable section CoherentFoundations

/-- Canonical full-subcategory inclusion `CoherentSheaf X ⥤ X.Modules`. -/
abbrev cohι (X : Scheme.{u}) : CoherentSheaf X ⥤ X.Modules :=
  (Scheme.Modules.isCoherent X).ι

theorem isQuasicoherent_cohι_obj {X : Scheme.{u}} (F : CoherentSheaf X) :
    ((cohι X).obj F).IsQuasicoherent :=
  inferInstanceAs F.obj.IsQuasicoherent

/-- Bundle a coherent `𝒪_X`-module `M` as an object of `CoherentSheaf X`. -/
def mkCoh {X : Scheme.{u}} (M : X.Modules) [hM : M.IsCoherent] : CoherentSheaf X :=
  ⟨M, hM⟩

theorem isZero_iff_isZero_obj {X : Scheme.{u}} (F : CoherentSheaf X) :
    IsZero F ↔ IsZero F.obj := by
  refine ⟨fun h ↦ (cohι X).map_isZero h, fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact (Scheme.Modules.isCoherent X).fullyFaithfulι.map_injective h

theorem mono_iff_mono_obj {X : Scheme.{u}} {F G : CoherentSheaf X} (f : F ⟶ G) :
    Mono f ↔ Mono ((cohι X).map f) :=
  ⟨fun _ ↦ (cohι X).map_mono f, fun _ ↦ (cohι X).mono_of_mono_map ‹_›⟩

theorem epi_iff_epi_obj {X : Scheme.{u}} {F G : CoherentSheaf X} (f : F ⟶ G) :
    Epi f ↔ Epi ((cohι X).map f) :=
  ⟨fun _ ↦ (cohι X).map_epi f, fun _ ↦ (cohι X).epi_of_epi_map ‹_›⟩

theorem injective_app_of_mono {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (U : X.Opens) : Function.Injective (((Scheme.Modules.sectionsFunctor U).map f).hom) := by
  have : Mono (C := SheafOfModules X.ringCatSheaf) f := inferInstanceAs (Mono (C := X.Modules) f)
  exact (ModuleCat.mono_iff_injective _).mp
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map_mono f)

theorem isZero_of_subsingleton_sections {X : Scheme.{u}} [IsNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent]
    (h : ∀ j : X.affineCover.finiteSubcover.I₀,
      Subsingleton Γ(M, (X.affineCover.finiteSubcover.f j).opensRange)) :
    IsZero M := by
  let 𝒰 := X.affineCover.finiteSubcover
  have hiso0 : IsIso (0 : M ⟶ M) :=
    Scheme.Modules.Hom.isIso_of_bijective_app _ (fun j ↦ isAffineOpen_opensRange _)
      (Scheme.OpenCover.iSup_opensRange 𝒰) fun j ↦
      ⟨fun a b _ ↦ @Subsingleton.elim _ (h j) a b,
       fun b ↦ ⟨0, @Subsingleton.elim _ (h j) _ b⟩⟩
  rw [IsZero.iff_id_eq_zero, ← @IsIso.hom_inv_id _ _ _ _ (0 : M ⟶ M) hiso0, zero_comp]

theorem shortExact_sections_affine {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) :
    let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((Scheme.Modules.sectionsFunctor U).map S.f).hom
    let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((Scheme.Modules.sectionsFunctor U).map S.g).hom
    Function.Injective fU ∧ Function.Surjective gU ∧ Function.Exact fU gU := by
  let E := Scheme.Modules.sectionsFunctor U
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have : Epi S.g := hS.epi_g
  exact ⟨(ModuleCat.mono_iff_injective (E.map S.f)).mp hleft.2,
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1⟩

/-- On a Noetherian scheme `X`, every object of `CoherentSheaf X` satisfies the ascending chain
condition on subobjects. -/
scoped instance instIsNoetherianObjectCoherentSheaf {X : Scheme.{u}} [IsNoetherian X]
    (F : CoherentSheaf X) : IsNoetherianObject F := by
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro c
  let 𝒰 := X.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let U : 𝒰.I₀ → X.Opens := fun k ↦ (𝒰.f k).opensRange
  have hU : ∀ k, IsAffineOpen (U k) := fun k ↦ isAffineOpen_opensRange _
  let submod (S : Subobject F) (k : 𝒰.I₀) : Submodule Γ(X, U k) Γ(F.obj, U k) :=
    LinearMap.range (((Scheme.Modules.sectionsFunctor (U k)).map ((cohι X).map S.arrow)).hom)
  have hmono_sub (k : 𝒰.I₀) : Monotone (fun n : ℕ ↦ submod (c n) k) := by
    intro n m hnm
    rintro _ ⟨x, rfl⟩
    refine ⟨((Scheme.Modules.sectionsFunctor (U k)).map
      ((cohι X).map (Subobject.ofLE (c n) (c m) (c.monotone hnm)))).hom x, ?_⟩
    have hfac : (cohι X).map (Subobject.ofLE (c n) (c m) (c.monotone hnm)) ≫
        (cohι X).map (c m).arrow = (cohι X).map (c n).arrow := by
      rw [← (cohι X).map_comp, Subobject.ofLE_arrow]
    exact ConcreteCategory.congr_hom
      (congrArg (Scheme.Modules.sectionsFunctor (U k)).map hfac) x
  have hstab_k : ∀ k : 𝒰.I₀, ∃ nk : ℕ, ∀ m : ℕ, nk ≤ m → submod (c nk) k = submod (c m) k :=
    fun k ↦ by
      have : IsNoetherianRing Γ(X, U k) := IsLocallyNoetherian.component_noetherian ⟨U k, hU k⟩
      have : Module.Finite Γ(X, U k) Γ(F.obj, U k) :=
        F.obj.finite_sections_of_isAffineOpen (U k) (hU k)
      exact monotone_stabilizes_iff_noetherian.mpr inferInstance
        ⟨fun n ↦ submod (c n) k, hmono_sub k⟩
  choose nk hnk using hstab_k
  let N : ℕ := Finset.univ.sup nk
  refine ⟨N, fun m hm ↦ le_antisymm (c.monotone hm) ?_⟩
  let u : (c N : CoherentSheaf X) ⟶ (c m : CoherentSheaf X) :=
    Subobject.ofLE (c N) (c m) (c.monotone hm)
  suffices IsIso u from Subobject.le_of_comm (inv u) (by simp [u])
  have hbij : ∀ k : 𝒰.I₀, Function.Bijective (((cohι X).map u).app (U k)) := fun k ↦ by
    refine ⟨injective_app_of_mono ((cohι X).map u) (U k), fun y ↦ ?_⟩
    have hN_le : nk k ≤ N := Finset.le_sup (Finset.mem_univ k)
    have hy_mem : (((Scheme.Modules.sectionsFunctor (U k)).map
        ((cohι X).map (c m).arrow)).hom y) ∈ submod (c N) k := by
      rw [(hnk k N hN_le).symm.trans (hnk k m (hN_le.trans hm))]; exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy_mem
    refine ⟨x, injective_app_of_mono ((cohι X).map (c m).arrow) (U k) ?_⟩
    have hfac : (cohι X).map u ≫ (cohι X).map (c m).arrow = (cohι X).map (c N).arrow := by
      rw [← (cohι X).map_comp, Subobject.ofLE_arrow]
    exact (ConcreteCategory.congr_hom
      (congrArg (Scheme.Modules.sectionsFunctor (U k)).map hfac) x).trans hx
  have : ((cohι X).obj (c N : CoherentSheaf X)).IsQuasicoherent := isQuasicoherent_cohι_obj _
  have : ((cohι X).obj (c m : CoherentSheaf X)).IsQuasicoherent := isQuasicoherent_cohι_obj _
  have : IsIso ((cohι X).map u) := Scheme.Modules.Hom.isIso_of_bijective_app ((cohι X).map u) hU
    (Scheme.OpenCover.iSup_opensRange 𝒰) hbij
  exact isIso_of_fully_faithful (cohι X) u

/-! ### 2. Stalk Support and Associated Points of Coherent Sheaves -/

/-- Set-theoretic stalk support `{x : X | Nontrivial (F.obj.presheaf.stalk x)}` of a coherent
`𝒪_X`-module `F`. -/
def support {X : Scheme.{u}} (F : CoherentSheaf X) : Set X :=
  {x : X | Nontrivial (F.obj.presheaf.stalk x)}

/-- Unfolding identity for `support`. -/
theorem support_def {X : Scheme.{u}} (F : CoherentSheaf X) :
    support F = {x : X | Nontrivial (F.obj.presheaf.stalk x)} := rfl

/-- Pointwise membership criterion for `support`. -/
@[simp, grind =]
theorem mem_support_iff {X : Scheme.{u}} (F : CoherentSheaf X) (x : X) :
    x ∈ support F ↔ Nontrivial (F.obj.presheaf.stalk x) := Iff.rfl

/-- Over an affine open `U` containing `x`, `x ∈ support F` if and only if the prime ideal of
`Γ(X, U)` at `x` lies in `Module.support Γ(X, U) Γ(F.obj, U)`. -/
theorem mem_support_iff_of_mem {X : Scheme.{u}} (F : CoherentSheaf X) {U : X.affineOpens}
    {x : X} (hxU : x ∈ U.1) :
    x ∈ support F ↔ U.2.primeIdealOf ⟨x, hxU⟩ ∈ Module.support Γ(X, U) Γ(F.obj, U) := by
  let ux : U.1 := ⟨x, hxU⟩
  let _ := X.presheaf.algebra_section_stalk ux
  let _ := F.obj.moduleSectionStalk ux
  have := F.obj.isLocalizedModule_germₗ ux U.2
  exact (IsLocalizedModule.iso (U.2.primeIdealOf ux).asIdeal.primeCompl
    (F.obj.germₗ ux)).toEquiv.symm.nontrivial_congr

/-- The stalk support of any coherent `𝒪_X`-module is closed in `X`. -/
theorem isClosed_support {X : Scheme.{u}} (F : CoherentSheaf X) : IsClosed (support F) :=
  Scheme.Modules.isClosed_setOf_nontrivial_stalk_of_isFiniteType F.obj

/-- A coherent `𝒪_X`-module has empty support if and only if it is a zero object. -/
theorem support_eq_empty_iff_isZero {X : Scheme.{u}} (F : CoherentSheaf X) :
    support F = ∅ ↔ IsZero F := by
  rw [isZero_iff_isZero_obj, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun hZero x hx ↦
    (not_nontrivial_iff_subsingleton.mpr (Scheme.Modules.subsingleton_stalk_of_isZero hZero x)) hx⟩
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    TopCat.Presheaf.section_ext
      (⟨F.obj.presheaf, F.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X)
      U s 0 fun y _ ↦ @Subsingleton.elim _ (not_nontrivial_iff_subsingleton.mp (h y)) _ _

/-- Isomorphic coherent sheaves have equal supports. -/
theorem support_of_iso {X : Scheme.{u}} {F G : CoherentSheaf X} (e : F ≅ G) :
    support F = support G := by
  ext x
  let eObj : F.obj ≅ G.obj := (cohι X).mapIso e
  exact (Scheme.Modules.stalkLinearEquivOfIso eObj x).toEquiv.nontrivial_congr

/-- Support is monotone along monomorphisms in `CoherentSheaf X`. -/
theorem support_mono {X : Scheme.{u}} {G F : CoherentSheaf X} (i : G ⟶ F) [Mono i] :
    support G ⊆ support F := fun x hx ↦ by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  rw [mem_support_iff_of_mem _ (U := ⟨U, hU⟩) hxU] at hx ⊢
  exact Module.support_subset_of_injective _ (injective_app_of_mono ((cohι X).map i) U) hx

/-- Support is reverse-monotone along epimorphisms in `CoherentSheaf X`. -/
theorem support_epi {X : Scheme.{u}} {F Q : CoherentSheaf X} (π : F ⟶ Q) [Epi π] :
    support Q ⊆ support F := fun x hx ↦ by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  rw [mem_support_iff_of_mem _ (U := ⟨U, hU⟩) hxU] at hx ⊢
  have : ((cohι X).obj F).IsQuasicoherent := isQuasicoherent_cohι_obj F
  have : ((cohι X).obj Q).IsQuasicoherent := isQuasicoherent_cohι_obj Q
  have : Epi ((cohι X).map π) := (cohι X).map_epi π
  exact Module.support_subset_of_surjective
    (((Scheme.Modules.sectionsFunctor U).map ((cohι X).map π)).hom)
    (((cohι X).map π).app_surjective_of_epi_of_isAffineOpen U hU) hx

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `CoherentSheaf X`,
`support X₂ = support X₁ ∪ support X₃`. -/
theorem support_shortExact {X : Scheme.{u}} {S : ShortComplex (CoherentSheaf X)}
    (hS : S.ShortExact) : support S.X₂ = support S.X₁ ∪ support S.X₃ := by
  have hS' : (S.map (cohι X)).ShortExact := hS.map_of_exact (cohι X)
  have : (S.map (cohι X)).X₂.IsQuasicoherent := isQuasicoherent_cohι_obj S.X₂
  have : (S.map (cohι X)).X₃.IsQuasicoherent := isQuasicoherent_cohι_obj S.X₃
  ext x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [Set.mem_union, mem_support_iff_of_mem _ (U := U') hxU,
    mem_support_iff_of_mem _ (U := U') hxU, mem_support_iff_of_mem _ (U := U') hxU, ← Set.mem_union]
  obtain ⟨hinj, hsurj, hex⟩ := shortExact_sections_affine hS' U hU
  exact Iff.of_eq (congrArg (U'.2.primeIdealOf ⟨x, hxU⟩ ∈ ·)
    (Module.support_of_exact hex hinj hsurj))

/-- The set of **associated points** of a coherent `𝒪_X`-module `F`: the points `x : X` at which
the maximal ideal `𝔪_x` of the stalk `𝒪_{X, x}` is an associated prime of `F_x`. -/
def associatedPoints {X : Scheme.{u}} (F : CoherentSheaf X) : Set X :=
  {x : X | IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∈
    associatedPrimes (X.presheaf.stalk x) (F.obj.presheaf.stalk x)}

/-- Unfolding identity for `associatedPoints`. -/
theorem associatedPoints_def {X : Scheme.{u}} (F : CoherentSheaf X) :
    associatedPoints F = {x : X | IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∈
      associatedPrimes (X.presheaf.stalk x) (F.obj.presheaf.stalk x)} := rfl

/-- Pointwise membership criterion for `associatedPoints`. -/
@[simp, grind =]
theorem mem_associatedPoints_iff {X : Scheme.{u}} (F : CoherentSheaf X) (x : X) :
    x ∈ associatedPoints F ↔
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∈
        associatedPrimes (X.presheaf.stalk x) (F.obj.presheaf.stalk x) := Iff.rfl

/-- Isomorphic coherent sheaves have the same associated points. -/
theorem associatedPoints_of_iso {X : Scheme.{u}} {F G : CoherentSheaf X} (e : F ≅ G) :
    associatedPoints F = associatedPoints G := by
  ext x; simp only [mem_associatedPoints_iff]
  let eObj : F.obj ≅ G.obj := (cohι X).mapIso e
  exact Iff.of_eq (congrArg (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∈ ·)
    (LinearEquiv.AssociatedPrimes.eq (Scheme.Modules.stalkLinearEquivOfIso eObj x)))

/-- A monomorphism `G ⟶ F` in `CoherentSheaf X` induces `associatedPoints G ⊆ associatedPoints F`.
-/
theorem associatedPoints_mono {X : Scheme.{u}} {G F : CoherentSheaf X} (i : G ⟶ F) [Mono i] :
    associatedPoints G ⊆ associatedPoints F := fun x hx ↦ by
  have : Mono ((cohι X).map i) := (cohι X).map_mono i
  have hinj : Function.Injective (Scheme.Modules.stalkMap ((cohι X).map i) x) := by
    rw [Scheme.Modules.injective_stalkMap_iff_subsingleton_kernel_stalk]
    exact Scheme.Modules.subsingleton_stalk_of_isZero (Limits.isZero_kernel_of_mono _) x
  exact associatedPrimes.subset_of_injective hinj hx

/-- Every associated point of a coherent sheaf lies in its support. -/
theorem associatedPoints_subset_support {X : Scheme.{u}} (F : CoherentSheaf X) :
    associatedPoints F ⊆ support F := fun x hx ↦ by
  rw [mem_support_iff, ← not_subsingleton_iff_nontrivial]
  intro hsub
  rw [mem_associatedPoints_iff, associatedPrimes.eq_empty_of_subsingleton] at hx
  exact hx

/-- **Affine-open characterization of associated points**: on a locally Noetherian scheme `X`,
for an affine open `U` and `x ∈ U`, `x ∈ associatedPoints F` if and only if the prime ideal of
`Γ(X, U)` corresponding to `x` belongs to `associatedPrimes Γ(X, U) Γ(F.obj, U)`. -/
theorem mem_associatedPoints_iff_of_mem {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : CoherentSheaf X) {U : X.affineOpens} {x : X} (hxU : x ∈ U.1) :
    x ∈ associatedPoints F ↔
      (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal ∈ associatedPrimes Γ(X, U) Γ(F.obj, U) := by
  let ux : U.1 := ⟨x, hxU⟩
  let p := U.2.primeIdealOf ux
  let _ := X.presheaf.algebra_section_stalk ux
  let _ := F.obj.moduleSectionStalk ux
  have := F.obj.isScalarTower_sectionStalk ux
  have := U.2.isLocalization_stalk ux
  have := F.obj.isLocalizedModule_germₗ ux U.2
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  open Module.associatedPrimes in
  have hloc := preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
    p.asIdeal.primeCompl (X.presheaf.stalk x) (F.obj.germₗ ux)
  rw [mem_associatedPoints_iff, ← hloc, Set.mem_preimage]
  have hunder : Ideal.comap (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) = p.asIdeal :=
    IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk x) p.asIdeal
  exact Iff.of_eq (congrArg (· ∈ associatedPrimes Γ(X, U) Γ(F.obj, U)) hunder)

/-- On a Noetherian scheme `X`, a coherent `𝒪_X`-module has only finitely many associated points. -/
theorem finite_associatedPoints {X : Scheme.{u}} [IsNoetherian X] (F : CoherentSheaf X) :
    (associatedPoints F).Finite := by
  let 𝒰 := X.affineCover.finiteSubcover
  have hcov : associatedPoints F = ⋃ k : 𝒰.I₀, associatedPoints F ∩ (𝒰.f k).opensRange := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ ⟨𝒰.idx x, hx, 𝒰.covers x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcov]
  refine Set.finite_iUnion fun k ↦ ?_
  have hUk : IsAffineOpen (𝒰.f k).opensRange := isAffineOpen_opensRange _
  let U : X.affineOpens := ⟨(𝒰.f k).opensRange, hUk⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have : Module.Finite Γ(X, U) Γ(F.obj, U) := F.obj.finite_sections_of_isAffineOpen U.1 hUk
  let _ : Finite ↥(associatedPrimes Γ(X, U) Γ(F.obj, U)) :=
    (associatedPrimes.finite Γ(X, U) Γ(F.obj, U)).to_subtype
  refine (Set.finite_range
    (fun P : ↥(associatedPrimes Γ(X, U) Γ(F.obj, U)) ↦ hUk.fromSpec ⟨P.1, P.2.isPrime⟩)).subset ?_
  rintro x ⟨hxAss, hxU⟩
  exact ⟨⟨(hUk.primeIdealOf ⟨x, hxU⟩).asIdeal,
      (mem_associatedPoints_iff_of_mem F (U := U) hxU).mp hxAss⟩,
    hUk.fromSpec_primeIdealOf ⟨x, hxU⟩⟩

/-- On a locally Noetherian scheme `X`, the support of any coherent `𝒪_X`-module `F` is the union
of the closures of its associated points. -/
theorem support_eq_biUnion_closure_associatedPoints {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : CoherentSheaf X) :
    support F = ⋃ x ∈ associatedPoints F, closure {x} := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.iUnion₂_subset fun x hx ↦
    (isClosed_support F).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (associatedPoints_subset_support F hx)))
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  let U' : X.affineOpens := ⟨U, hU⟩
  let uy : U'.1 := ⟨y, hyU⟩
  let q := hU.primeIdealOf uy
  let _ := X.presheaf.algebra_section_stalk uy
  let _ := F.obj.moduleSectionStalk uy
  have := F.obj.isScalarTower_sectionStalk uy
  have := hU.isLocalization_stalk uy
  have := F.obj.isLocalizedModule_germₗ uy hU
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsNoetherianRing Γ(X, U') := IsLocallyNoetherian.component_noetherian U'
  have : Nontrivial (F.obj.presheaf.stalk y) := hy
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty (X.presheaf.stalk y) (F.obj.presheaf.stalk y)
  have hP_prime : P.IsPrime := hP.isPrime
  open Module.associatedPrimes in
  have hloc := preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
    q.asIdeal.primeCompl (X.presheaf.stalk y) (F.obj.germₗ uy)
  have hP_comap : P.comap (algebraMap Γ(X, U') (X.presheaf.stalk y)) ∈
      associatedPrimes Γ(X, U') Γ(F.obj, U') := by rwa [← hloc] at hP
  let p : PrimeSpectrum Γ(X, U') :=
    ⟨P.comap (algebraMap Γ(X, U') (X.presheaf.stalk y)), hP_comap.isPrime⟩
  have hpq : p ≤ q := (Ideal.comap_mono (IsLocalRing.le_maximalIdeal hP_prime.ne_top)).trans_eq
    (IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk y) q.asIdeal)
  let x : X := hU.fromSpec p
  have hxU : x ∈ U := by change x ∈ (U : Set X); rw [← hU.range_fromSpec]; exact ⟨p, rfl⟩
  have hp_eq : hU.primeIdealOf ⟨x, hxU⟩ = p :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨x, hxU⟩)
  have hxAss : x ∈ associatedPoints F := by
    rw [mem_associatedPoints_iff_of_mem F (U := U') hxU]
    change (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ∈ _; rw [hp_eq]; exact hP_comap
  have hmap := ((PrimeSpectrum.le_iff_specializes p q).mp hpq).map hU.fromSpec.continuous
  rw [hU.fromSpec_primeIdealOf uy] at hmap
  exact Set.mem_biUnion hxAss (specializes_iff_mem_closure.mp hmap)

/-- On a locally Noetherian scheme `X`, a coherent `𝒪_X`-module has no associated points if and
only if it is a zero object. -/
theorem associatedPoints_eq_empty_iff_isZero {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : CoherentSheaf X) :
    associatedPoints F = ∅ ↔ IsZero F :=
  ⟨fun h ↦ by
      rw [← support_eq_empty_iff_isZero, support_eq_biUnion_closure_associatedPoints, h]; simp,
   fun hZ ↦ Set.eq_empty_of_subset (associatedPoints_subset_support F)
    ((support_eq_empty_iff_isZero F).mpr hZ)⟩

/-! ### 3. Ideal-Sheaf Quotient and Scalar-Multiple Subobjects on Noetherian Schemes -/

section IdealSheafFiltration

/-- Quotient coherent sheaf `F / (I • F)` pushed forward from the closed subscheme `I.subscheme`. -/
def subschemeQuot {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) : CoherentSheaf X :=
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : ((Scheme.Modules.pullback I.subschemeι).obj F.obj).IsCoherent :=
    Scheme.Modules.instIsCoherentPullbackObj I.subschemeι F.obj
  ⟨(Scheme.Modules.pushforward I.subschemeι).obj
    ((Scheme.Modules.pullback I.subschemeι).obj F.obj),
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι _⟩

/-- Canonical quotient epimorphism `F ⟶ subschemeQuot I F`. -/
def subschemeQuotπ {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) : F ⟶ subschemeQuot I F :=
  ObjectProperty.homMk ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F.obj)

private def subschemePullbackEquiv {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (V : X.affineOpens) (hV : IsAffineOpen V.1) :
    let _ := (I.subschemeι.app V.1).hom.toAlgebra
    Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V.1) ⊗[Γ(X, V.1)] Γ(F.obj, V.1) ≃ₗ[Γ(X, V.1)]
      Γ((subschemeQuot I F).obj, V.1) := by
  let i := I.subschemeι
  let _ := (i.app V.1).hom.toAlgebra
  let eBase := i.pullbackSectionsEquiv F.obj hV (hV.preimage i)
  exact
    { eBase.toAddEquiv with
      map_smul' := fun r z ↦ (eBase.map_smul (i.app V.1 r) z).trans
        (TauCeti.AlgebraicGeometry.pushforward_obj_smul i
          ((Scheme.Modules.pullback i).obj F.obj) r (eBase z)).symm }

private def subschemeRingQuotEquiv {X : Scheme.{u}} (I : X.IdealSheafData)
    (V : X.affineOpens) (hV : IsAffineOpen V.1) :
    let _ := (I.subschemeι.app V.1).hom.toAlgebra
    Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V.1) ≃ₐ[Γ(X, V.1)]
      (Γ(X, V.1) ⧸ RingHom.ker (Algebra.ofId Γ(X, V.1) Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V.1))) :=
  let _ := (I.subschemeι.app V.1).hom.toAlgebra
  have hsurj : Function.Surjective
      (Algebra.ofId Γ(X, V.1) Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V.1)) :=
    I.subschemeι.app_surjective V.1 hV
  (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm

private def subschemeQuotSectionsEquivAux {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (V : X.affineOpens) (hV : IsAffineOpen V.1) :
    Γ((subschemeQuot I F).obj, V.1) ≃ₗ[Γ(X, V.1)]
      (Γ(F.obj, V.1) ⧸ (I.ideal V • (⊤ : Submodule Γ(X, V.1) Γ(F.obj, V.1)))) :=
  let _ := (I.subschemeι.app V.1).hom.toAlgebra
  have hker : RingHom.ker
      (Algebra.ofId Γ(X, V.1) Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V.1)) = I.ideal V :=
    I.ker_subschemeι_app V
  (subschemePullbackEquiv I F V hV).symm ≪≫ₗ
    (subschemeRingQuotEquiv I V hV).toLinearEquiv.rTensor Γ(F.obj, V.1) ≪≫ₗ
    TensorProduct.quotTensorEquivQuotSMul Γ(F.obj, V.1) _ ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (congrArg (· • ⊤) hker)

/-- Identification of sections of `subschemeQuot I F` over an affine open `V` with
`Γ(F.obj, V) ⧸ (I(V) • ⊤)`. -/
@[no_expose]
def subschemeQuotSectionsEquiv {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (V : X.affineOpens) (hV : IsAffineOpen V.1) :
    Γ((subschemeQuot I F).obj, V.1) ≃ₗ[Γ(X, V.1)]
      (Γ(F.obj, V.1) ⧸ (I.ideal V • (⊤ : Submodule Γ(X, V.1) Γ(F.obj, V.1)))) :=
  subschemeQuotSectionsEquivAux I F V hV

/-- Action of `subschemeQuotSectionsEquiv` on the image of `subschemeQuotπ`. -/
theorem subschemeQuotSectionsEquiv_π_apply {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (V : X.affineOpens) (hV : IsAffineOpen V.1)
    (s : Γ(F.obj, V.1)) :
    subschemeQuotSectionsEquiv I F V hV (((cohι X).map (subschemeQuotπ I F)).app V.1 s) =
      Submodule.Quotient.mk s := by
  let i := I.subschemeι
  let _ := (i.app V.1).hom.toAlgebra
  let e₀ := subschemeRingQuotEquiv I V hV
  have hker : RingHom.ker (Algebra.ofId Γ(X, V.1) Γ(I.subscheme, i ⁻¹ᵁ V.1)) = I.ideal V :=
    I.ker_subschemeι_app V
  have happ : ((cohι X).map (subschemeQuotπ I F)).app V.1 s = i.pullbackSections F.obj V.1 s :=
    (i.pullbackSections_apply F.obj V.1 s).symm
  have hpull : (subschemePullbackEquiv I F V hV).symm (i.pullbackSections F.obj V.1 s) =
      (1 : Γ(I.subscheme, i ⁻¹ᵁ V.1)) ⊗ₜ[Γ(X, V.1)] s :=
    i.pullbackSectionsEquiv_symm_pullbackSections F.obj hV (hV.preimage i) s
  rw [happ]
  change Submodule.quotEquivOfEq _ _ (congrArg (· • ⊤) hker)
    (TensorProduct.quotTensorEquivQuotSMul Γ(F.obj, V.1) _
      ((e₀.toLinearEquiv.rTensor Γ(F.obj, V.1))
        ((subschemePullbackEquiv I F V hV).symm (i.pullbackSections F.obj V.1 s)))) = _
  rw [hpull, LinearEquiv.rTensor_tmul]
  change Submodule.quotEquivOfEq _ _ _
    (TensorProduct.quotTensorEquivQuotSMul Γ(F.obj, V.1) _ (e₀ 1 ⊗ₜ[Γ(X, V.1)] s)) = _
  rw [map_one e₀, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk]

/-- `subschemeQuotπ I F` is an epimorphism in `CoherentSheaf X`. -/
instance instEpiSubschemeQuotπ {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) : Epi (subschemeQuotπ I F) := by
  rw [epi_iff_epi_obj]
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU y ↦ ?_
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (subschemeQuotSectionsEquiv I F ⟨U, hU⟩ hU y)
  exact ⟨s, (subschemeQuotSectionsEquiv I F ⟨U, hU⟩ hU).injective
    ((subschemeQuotSectionsEquiv_π_apply I F ⟨U, hU⟩ hU s).trans hs)⟩

/-- Coherent ideal-multiple subsheaf `I • F := kernel (subschemeQuotπ I F)`. -/
def idealSmul {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) : CoherentSheaf X := kernel (subschemeQuotπ I F)

/-- Canonical monomorphism `idealSmul I F ⟶ F`. -/
def idealSmulι {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) : idealSmul I F ⟶ F :=
  kernel.ι (subschemeQuotπ I F)

/-- `idealSmulι I F` is a monomorphism. -/
instance instMonoIdealSmulι {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) : Mono (idealSmulι I F) :=
  inferInstanceAs (Mono (kernel.ι (subschemeQuotπ I F)))

/-- Short exact sequence `0 ⟶ idealSmul I F ⟶ F ⟶ subschemeQuot I F ⟶ 0` in `CoherentSheaf X`. -/
theorem shortExact_idealSmul {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) :
    (ShortComplex.mk (idealSmulι I F) (subschemeQuotπ I F)
      (kernel.condition (subschemeQuotπ I F))).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
    mono_f := inferInstance
    epi_g := inferInstance }

private lemma range_idealSmulι_app {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (V : X.affineOpens) :
    LinearMap.range (((Scheme.Modules.sectionsFunctor V.1).map
      ((cohι X).map (idealSmulι I F))).hom) = I.ideal V • (⊤ : Submodule Γ(X, V) Γ(F.obj, V)) := by
  let S := ShortComplex.mk (idealSmulι I F) (subschemeQuotπ I F)
    (kernel.condition (subschemeQuotπ I F))
  have hS : (S.map (cohι X)).ShortExact := (shortExact_idealSmul I F).map_of_exact (cohι X)
  have : (S.map (cohι X)).X₂.IsQuasicoherent := isQuasicoherent_cohι_obj F
  have : (S.map (cohι X)).X₃.IsQuasicoherent := isQuasicoherent_cohι_obj (subschemeQuot I F)
  have hV : IsAffineOpen V.1 := V.2
  obtain ⟨_, _, hex⟩ := shortExact_sections_affine hS V.1 hV
  ext s; let s' : Γ(F.obj, V.1) := s
  refine (hex s').symm.trans ?_
  change ((cohι X).map (subschemeQuotπ I F)).app V.1 s' = 0 ↔ s' ∈ I.ideal V • ⊤
  rw [← (subschemeQuotSectionsEquiv I F V hV).map_eq_zero_iff,
    subschemeQuotSectionsEquiv_π_apply I F V hV s', Submodule.Quotient.mk_eq_zero]; rfl

/-- Identification of sections of `idealSmul I F` over an affine open `V` with `I(V) • ⊤`. -/
@[no_expose]
def idealSmulSectionsEquiv {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (V : X.affineOpens) :
    Γ((idealSmul I F).obj, V) ≃ₗ[Γ(X, V)]
      ↥(I.ideal V • (⊤ : Submodule Γ(X, V) Γ(F.obj, V))) :=
  (LinearEquiv.ofInjective
    (((Scheme.Modules.sectionsFunctor V.1).map ((cohι X).map (idealSmulι I F))).hom)
    (injective_app_of_mono ((cohι X).map (idealSmulι I F)) V.1)).trans
    (LinearEquiv.ofEq _ _ (range_idealSmulι_app I F V))

theorem ideal_le_primeIdealOf_iff_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ↔ x ∈ (I.support : Set X) := by
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU,
    Scheme.mem_zeroLocus_iff]
  refine ⟨fun hle r hr hxbas ↦
      ((hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩ r).mp hxbas) (hle hr),
    fun hzl r hr ↦ ?_⟩
  by_contra hrp
  exact hzl r hr ((hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩ r).mpr hrp)

theorem support_subschemeQuot {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) :
    support (subschemeQuot I F) = support F ∩ (I.support : Set X) := by
  ext x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let V : X.affineOpens := ⟨U, hU⟩
  have := F.obj.finite_sections_of_isAffineOpen U hU
  rw [Set.mem_inter_iff, mem_support_iff_of_mem _ (U := V) hxU,
    mem_support_iff_of_mem _ (U := V) hxU,
    LinearEquiv.support_eq (subschemeQuotSectionsEquiv I F V hU), Module.support_quotient,
    Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  exact and_congr_right fun _ ↦ ideal_le_primeIdealOf_iff_mem_support I hU hxU

theorem exists_pow_le_annihilator_of_support_subset {X : Scheme.{u}} [IsNoetherian X]
    (I : X.IdealSheafData) (F : CoherentSheaf X) (hsupp : support F ⊆ (I.support : Set X)) :
    ∃ k : ℕ, ∀ V : X.affineOpens,
      (I.ideal V) ^ k ≤ Module.annihilator Γ(X, V) Γ(F.obj, V) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let W : 𝒰.I₀ → X.affineOpens := fun j ↦ ⟨(𝒰.f j).opensRange, isAffineOpen_opensRange _⟩
  have hex_j : ∀ j : 𝒰.I₀, ∃ kj : ℕ,
      (I.ideal (W j)) ^ kj ≤ Module.annihilator Γ(X, W j) Γ(F.obj, W j) := fun j ↦ by
    let V := W j
    have hV : IsAffineOpen V.1 := V.2
    have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
    have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
    have : Module.Finite Γ(X, V) Γ(F.obj, V) := F.obj.finite_sections_of_isAffineOpen V.1 hV
    have hzl : PrimeSpectrum.zeroLocus (Module.annihilator Γ(X, V) Γ(F.obj, V) : Set Γ(X, V)) ⊆
        PrimeSpectrum.zeroLocus (I.ideal V : Set Γ(X, V)) := by
      rw [← Module.support_eq_zeroLocus, ← I.fromSpec_preimage_support hV]
      intro p hp
      let x := hV.fromSpec p
      have hxV : x ∈ V.1 := by
        change x ∈ (V.1 : Set X); rw [← hV.range_fromSpec]; exact ⟨p, rfl⟩
      have hp_eq : hV.primeIdealOf ⟨x, hxV⟩ = p :=
        hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨x, hxV⟩)
      exact hsupp ((mem_support_iff_of_mem F (U := V) hxV).mpr (hp_eq ▸ hp))
    rw [PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hzl
    exact Ideal.exists_pow_le_of_le_radical_of_fg hzl (IsNoetherian.noetherian _)
  choose kj hkj using hex_j
  let k : ℕ := Finset.univ.sup kj
  refine ⟨k, fun V ↦ ?_⟩
  have hZero : IsZero (idealSmul (I ^ k) F).obj := isZero_of_subsingleton_sections _ fun j ↦ by
    have hk_le : kj j ≤ k := Finset.le_sup (Finset.mem_univ j)
    have hpow_le : (I ^ k).ideal (W j) ≤ Module.annihilator Γ(X, W j) Γ(F.obj, W j) := by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
      exact (Ideal.pow_le_pow_right hk_le).trans (hkj j)
    have hbot : (I ^ k).ideal (W j) • (⊤ : Submodule Γ(X, W j) Γ(F.obj, W j)) = ⊥ :=
      eq_bot_iff.mpr ((Submodule.smul_mono_left hpow_le).trans_eq
        (by rw [← Submodule.annihilator_top, Submodule.annihilator_smul]))
    have : Subsingleton ↥((I ^ k).ideal (W j) • (⊤ : Submodule Γ(X, W j) Γ(F.obj, W j))) := by
      rw [hbot]; infer_instance
    exact (idealSmulSectionsEquiv (I ^ k) F (W j)).toEquiv.subsingleton
  have hsub_V : Subsingleton Γ((idealSmul (I ^ k) F).obj, V) :=
    subsingleton_iff_forall_eq 0 |>.mpr fun s ↦
      ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app V.1) (hZero.eq_of_src (𝟙 _) 0)) s
  have hbot_V : (I ^ k).ideal V • (⊤ : Submodule Γ(X, V) Γ(F.obj, V)) = ⊥ :=
    eq_bot_iff.mpr fun m hm ↦ congrArg Subtype.val
      (@Subsingleton.elim _ ((idealSmulSectionsEquiv (I ^ k) F V).symm.toEquiv.subsingleton)
        (⟨m, hm⟩ : ↥((I ^ k).ideal V • (⊤ : Submodule Γ(X, V) Γ(F.obj, V)))) 0)
  intro r hr; rw [Module.mem_annihilator]; intro m
  have hrm : r • m ∈ (I ^ k).ideal V • (⊤ : Submodule Γ(X, V) Γ(F.obj, V)) := by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Submodule.smul_mem_smul hr trivial
  rwa [hbot_V, Submodule.mem_bot] at hrm

end IdealSheafFiltration

/-! ### 4. Coherent Subsheaf with a Single Associated Point -/

section SingleAssociatedPoint

private def idealPowerTorsion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) : Submodule R M where
  carrier := {m : M | ∃ d : ℕ, ∀ r ∈ I ^ d, r • m = 0}
  zero_mem' := ⟨0, fun _ _ ↦ smul_zero _⟩
  add_mem' := by
    rintro m₁ m₂ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
    exact ⟨d₁ + d₂, fun r hr ↦ by
      rw [smul_add, hd₁ r (Ideal.pow_le_pow_right (Nat.le_add_right d₁ d₂) hr),
        hd₂ r (Ideal.pow_le_pow_right (Nat.le_add_left d₂ d₁) hr), add_zero]⟩
  smul_mem' := by
    rintro c m ⟨d, hd⟩
    exact ⟨d, fun r hr ↦ by rw [smul_comm, hd r hr, smul_zero]⟩

private lemma exists_pow_smul_idealPowerTorsion_eq_bot {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) :
    ∃ N : ℕ, ∀ n ≥ N, (I ^ n • (⊤ : Submodule R M)) ⊓ idealPowerTorsion (M := M) I = ⊥ := by
  classical
  let A := idealPowerTorsion (M := M) I
  have hNoeth : IsNoetherian R M := inferInstance
  obtain ⟨s, hs⟩ := hNoeth.noetherian A
  have hex_d : ∀ m : s, ∃ dm : ℕ, ∀ r ∈ I ^ dm, r • (m : M) = 0 := fun m ↦ by
    have hmA : (m : M) ∈ A := by rw [← hs]; exact Submodule.subset_span m.2
    exact hmA
  choose dm hdm using hex_d
  let D : ℕ := s.attach.sup dm
  have hDA : I ^ D • A = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    refine Submodule.smul_induction_on hz (fun r hr a ha ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
    rw [← hs] at ha
    refine Submodule.span_induction (p := fun w _ ↦ r • w = 0)
      (fun w hw ↦ hdm ⟨w, hw⟩ r
        (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_attach s ⟨w, hw⟩)) hr))
      (smul_zero r) (fun _ _ _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
      (fun _ _ _ hw ↦ by rw [smul_comm, hw, smul_zero]) ha
  obtain ⟨K, hK⟩ := I.exists_pow_inf_eq_pow_smul A
  refine ⟨K + D, fun n hn ↦ ?_⟩
  rw [hK n (Nat.le_of_add_right_le hn), eq_bot_iff]
  exact (Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) inf_le_right).trans_eq hDA

private lemma exists_submodule_mod_associatedPrimes_singleton {R : CommRingCat.{u}}
    [IsNoetherianRing R] (N : ModuleCat.{u} R) {P : Ideal R} (hP : P ∈ associatedPrimes R N) :
    ∃ (K : ModuleCat.{u} R) (inc : K ⟶ N),
      Mono inc ∧ associatedPrimes R K = {P} := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨hP_prime, m₀, hm₀⟩ := hP
  let N₀ : Submodule R N := R ∙ m₀
  let K : ModuleCat.{u} R := ModuleCat.of R N₀
  let φ : R →ₗ[R] N₀ := (LinearMap.toSpanSingleton R N m₀).codRestrict N₀ fun r ↦
    Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  have hker : LinearMap.ker φ = P := by
    ext r; rw [LinearMap.mem_ker, Subtype.ext_iff, hm₀, Submodule.mem_colon_singleton]; rfl
  have hsurj : Function.Surjective φ := fun ⟨_, hy⟩ ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨r, rfl⟩
  let eQuot : (R ⧸ P) ≃ₗ[R] K :=
    (Submodule.quotEquivOfEq _ _ hker).symm.trans (φ.quotKerEquivOfSurjective hsurj)
  refine ⟨K, ModuleCat.ofHom N₀.subtype,
    (ModuleCat.mono_iff_injective _).mpr N₀.injective_subtype, ?_⟩
  rw [← LinearEquiv.AssociatedPrimes.eq eQuot,
    associatedPrimes.eq_singleton_of_isPrimary hP_prime.isPrimary, hP_prime.radical]

/-- On a Noetherian scheme `X`, for every coherent `𝒪_X`-module `F` and every associated point
`x ∈ associatedPoints F`, there exists a coherent subsheaf `i : G ⟶ F` (`Mono i`) whose set of
associated points is `{x}` (`\label{L:OneAss}`). -/
theorem exists_mono_associatedPoints_eq_singleton {X : Scheme.{u}} [IsNoetherian X]
    (F : CoherentSheaf X) {x : X} (hx : x ∈ associatedPoints F) :
    ∃ (G : CoherentSheaf X) (i : G ⟶ F), Mono i ∧ associatedPoints G = {x} := by
  obtain ⟨U₀, hU₀, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let U : X.affineOpens := ⟨U₀, hU₀⟩
  let R := Γ(X, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let p := hU₀.primeIdealOf ⟨x, hxU⟩
  let j : Spec R ⟶ X := hU₀.fromSpec
  have : IsOpenImmersion j := hU₀.isOpenImmersion_fromSpec
  let eSecSpec : Γ(F.obj, U) ≃ₗ[R] (moduleSpecΓFunctor (R := R)).obj (F.obj.restrict j) :=
    (hU₀.restrictFromSpecCompModuleSpecΓFunctorIso.app F.obj).symm.toLinearEquiv
  have hp_Spec : p.asIdeal ∈
      associatedPrimes R ((moduleSpecΓFunctor (R := R)).obj (F.obj.restrict j)) := by
    rw [← LinearEquiv.AssociatedPrimes.eq eSecSpec]
    exact (mem_associatedPoints_iff_of_mem F (U := U) hxU).mp hx
  obtain ⟨K_mod, inc_mod, _, hass_K⟩ :=
    exists_submodule_mod_associatedPrimes_singleton _ hp_Spec
  have hIsoFromTilde : IsIso (F.obj.restrict j).fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) (F.obj.restrict j)
  let eFromTilde : tilde ((moduleSpecΓFunctor (R := R)).obj (F.obj.restrict j)) ≅
      F.obj.restrict j := @asIso _ _ _ _ (F.obj.restrict j).fromTildeΓ hIsoFromTilde
  let i_Spec : (tilde K_mod : (Spec R).Modules) ⟶ F.obj.restrict j :=
    tilde.map inc_mod ≫ eFromTilde.hom
  have : Mono i_Spec := mono_comp _ _
  obtain ⟨G₀_mod, _, i₀_mod, _, e₀, -, -⟩ :=
    Scheme.Modules.exists_mono_restrict_iso_of_isQuasicoherent j i_Spec
  have : G₀_mod.IsCoherent := isCoherent_of_mono_of_isLocallyNoetherian i₀_mod
  let G₀ : CoherentSheaf X := mkCoh G₀_mod
  let i₀ : G₀ ⟶ F := ObjectProperty.homMk i₀_mod
  have : Mono i₀ := (mono_iff_mono_obj i₀).mpr (show Mono i₀_mod from inferInstance)
  let eG₀U : Γ(G₀.obj, U) ≃ₗ[R] K_mod :=
    (hU₀.restrictFromSpecCompModuleSpecΓFunctorIso.app G₀.obj).symm.toLinearEquiv.trans
      (((moduleSpecΓFunctor (R := R)).mapIso e₀).toLinearEquiv.trans
        (((tilde.toTildeΓNatIso (R := R)).app K_mod).symm.toLinearEquiv))
  have hass_G₀U : associatedPrimes R Γ(G₀.obj, U) = {p.asIdeal} := by
    rw [LinearEquiv.AssociatedPrimes.eq eG₀U, hass_K]
  let J : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨(U₀ : Set X)ᶜ, U₀.isOpen.isClosed_compl⟩
  let 𝒰 := X.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let V : 𝒰.I₀ → X.affineOpens := fun k ↦ ⟨(𝒰.f k).opensRange, isAffineOpen_opensRange _⟩
  have hex_Nk : ∀ k : 𝒰.I₀, ∃ Nk : ℕ, ∀ n ≥ Nk,
      (J.ideal (V k) ^ n • (⊤ : Submodule Γ(X, V k) Γ(G₀.obj, V k))) ⊓
        idealPowerTorsion (M := Γ(G₀.obj, V k)) (J.ideal (V k)) = ⊥ := fun k ↦ by
    have : IsNoetherianRing Γ(X, V k) := IsLocallyNoetherian.component_noetherian (V k)
    have : Module.Finite Γ(X, V k) Γ(G₀.obj, V k) :=
      G₀.obj.finite_sections_of_isAffineOpen (V k).1 (V k).2
    exact exists_pow_smul_idealPowerTorsion_eq_bot (J.ideal (V k))
  choose Nk hNk using hex_Nk
  let N : ℕ := Finset.univ.sup Nk
  let G : CoherentSheaf X := idealSmul (J ^ N) G₀
  refine ⟨G, idealSmulι (J ^ N) G₀ ≫ i₀, mono_comp _ _, ?_⟩
  have hJU_top : (J ^ N).ideal U = ⊤ := by
    have hJ_top : J.ideal U = ⊤ := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Closeds.coe_mk]
      generalize_proofs hAffU
      rw [PrimeSpectrum.vanishingIdeal_eq_top_iff, Set.eq_empty_iff_forall_notMem]
      intro q hq
      have hmem : hAffU.fromSpec q ∈ (U₀ : Set X) := by
        rw [← hAffU.range_fromSpec]; exact ⟨q, rfl⟩
      exact hq hmem
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hJ_top, Ideal.top_pow]
  have htop_smul : (J ^ N).ideal U • (⊤ : Submodule R Γ(G₀.obj, U)) = ⊤ := by
    rw [hJU_top, Submodule.top_smul]
  let eGU : Γ(G.obj, U) ≃ₗ[R] Γ(G₀.obj, U) :=
    (idealSmulSectionsEquiv (J ^ N) G₀ U).trans
      ((LinearEquiv.ofEq _ _ htop_smul).trans Submodule.topEquiv)
  have hass_GU : associatedPrimes R Γ(G.obj, U) = {p.asIdeal} := by
    rw [LinearEquiv.AssociatedPrimes.eq eGU, hass_G₀U]
  ext y; rw [Set.mem_singleton_iff]
  refine ⟨fun hyG ↦ ?_, fun hyeq ↦ ?_⟩
  · by_cases hyU : y ∈ U₀
    · rw [mem_associatedPoints_iff_of_mem G (U := U) hyU, hass_GU, Set.mem_singleton_iff] at hyG
      have hspec_eq := congrArg hU₀.fromSpec (PrimeSpectrum.ext hyG : hU₀.primeIdealOf ⟨y, hyU⟩ = p)
      rwa [hU₀.fromSpec_primeIdealOf ⟨y, hyU⟩, hU₀.fromSpec_primeIdealOf ⟨x, hxU⟩] at hspec_eq
    · let k : 𝒰.I₀ := 𝒰.idx y
      have hyV : y ∈ (V k).1 := 𝒰.covers y
      have hVk : IsAffineOpen (V k).1 := (V k).2
      have : IsNoetherianRing Γ(X, V k) := IsLocallyNoetherian.component_noetherian (V k)
      let q := hVk.primeIdealOf ⟨y, hyV⟩
      have hJ_le_q : J.ideal (V k) ≤ q.asIdeal :=
        (ideal_le_primeIdealOf_iff_mem_support J hVk hyV).mpr
          (by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hyU)
      have hq_ass : q.asIdeal ∈ associatedPrimes Γ(X, V k)
          ↥((J ^ N).ideal (V k) • (⊤ : Submodule Γ(X, V k) Γ(G₀.obj, V k))) := by
        rw [← LinearEquiv.AssociatedPrimes.eq (idealSmulSectionsEquiv (J ^ N) G₀ (V k))]
        exact (mem_associatedPoints_iff_of_mem G (U := V k) hyV).mp hyG
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hq_ass
      obtain ⟨hq_prime, w, hw⟩ := hq_ass
      have hw_ne : w ≠ 0 := fun hw0 ↦ hq_prime.ne_top <| eq_top_iff.mpr fun a _ ↦ by
        rw [hw, hw0, Submodule.mem_colon_singleton, smul_zero, Submodule.mem_bot]
      have hw_tors : (w : Γ(G₀.obj, V k)) ∈
          idealPowerTorsion (M := Γ(G₀.obj, V k)) (J.ideal (V k)) :=
        ⟨1, fun r hr ↦ by
          rw [pow_one] at hr
          have hrq : r ∈ (⊥ : Submodule Γ(X, V k) _).colon {w} := hw ▸ hJ_le_q hr
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hrq
          exact congrArg Subtype.val hrq⟩
      have hw_pow : (w : Γ(G₀.obj, V k)) ∈
          J.ideal (V k) ^ N • (⊤ : Submodule Γ(X, V k) Γ(G₀.obj, V k)) := by
        change (w : Γ(G₀.obj, V k)) ∈ (J ^ N).ideal (V k) • ⊤; exact w.2
      have hw_in_bot : (w : Γ(G₀.obj, V k)) ∈ (⊥ : Submodule Γ(X, V k) Γ(G₀.obj, V k)) := by
        rw [← hNk k N (Finset.le_sup (Finset.mem_univ k))]; exact ⟨hw_pow, hw_tors⟩
      rw [Submodule.mem_bot] at hw_in_bot
      exact False.elim (hw_ne (Subtype.ext hw_in_bot))
  · subst hyeq
    rw [mem_associatedPoints_iff_of_mem G (U := U) hxU, hass_GU]
    exact Set.mem_singleton p.asIdeal

/-- Subobject formulation of `exists_mono_associatedPoints_eq_singleton`: for every
`x ∈ associatedPoints F` on a Noetherian scheme `X`, there exists `G : Subobject F` with
`associatedPoints (G : CoherentSheaf X) = {x}`. -/
theorem exists_subobject_associatedPoints_eq_singleton {X : Scheme.{u}} [IsNoetherian X]
    (F : CoherentSheaf X) {x : X} (hx : x ∈ associatedPoints F) :
    ∃ G : Subobject F, associatedPoints (G : CoherentSheaf X) = {x} := by
  obtain ⟨G₀, i, _, hG₀⟩ := exists_mono_associatedPoints_eq_singleton F hx
  exact ⟨Subobject.mk i, (associatedPoints_of_iso (Subobject.underlyingIso i)).trans hG₀⟩

end SingleAssociatedPoint

end CoherentFoundations

end Papers.arxiv_2609_06428
