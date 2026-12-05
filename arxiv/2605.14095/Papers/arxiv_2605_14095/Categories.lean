module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cocke, Mark L. Lewis, and
   Ryan McCulloch, "The category of centralizer lattices of groups", arXiv:2605.14095 (v1),
   https://arxiv.org/abs/2605.14095. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Category.Grp.Basic
public import Papers.arxiv_2605_14095.Defs

/-!
# The Category of Centralizer-Respecting Group Homomorphisms and the Centralizer Lattice Functor

This module formalizes Section 3 (`\label{sec: categories}`) and Theorem B
(`\label{prevtheorem: functor}`) of William Cocke, Mark L. Lewis, and Ryan McCulloch,
*"The category of centralizer lattices of groups"* (`arXiv:2605.14095v1`), over arbitrary groups in
standard Lean axioms:

- **The category $\mathbf{Groups}_{\mathbf{crh}}$** (`CrhGrpCat`): bundled groups equipped with
  centralizer-respecting group homomorphisms (`IsCentralizerRespecting`) as morphisms,
  together with its faithful forgetful functor `CrhGrpCat.forgetToGrpCat` to `GrpCat` and the
  characterization of categorical isomorphisms via group isomorphisms (`MulEquiv`), bijectivity, or
  injectivity alone (since every morphism in `CrhGrpCat` is surjective).
- **The category $\mathbf{CentLattices}$** (`CentralizerLatticeCat`): centralizer lattices
  $\mathcal{C}(G)$ of groups equipped with centralizer lattice homomorphisms
  (`CentralizerLatticeHom`) as morphisms, together with the equivalence between categorical
  isomorphisms and `CentralizerLatticeIso`s and the bijectivity criterion for `IsIso`.
- **The centralizer lattice functor $\mathcal{C}$** (`CrhGrpCat.centralizerLatticeFunctor`): the
  covariant functor $\mathcal{C} : \mathbf{Groups}_{\mathbf{crh}} \to \mathbf{CentLattices}$
  sending $G \mapsto \mathcal{C}(G)$ and $\phi \mapsto \mathcal{C}_\phi$, compatibility with group
  isomorphisms, and a concrete non-faithfulness witness on the cyclic group of order $3$.

## Main declarations

- `CrhGrpCat`, `CrhGrpCat.Hom`, `CrhGrpCat.of`, `CrhGrpCat.ofHom`, `CrhGrpCat.forgetToGrpCat`,
  `CrhGrpCat.ofMulEquivIso`, `CrhGrpCat.isoToMulEquiv`, `CrhGrpCat.isoEquiv`,
  `CrhGrpCat.isIso_iff_bijective`, `CrhGrpCat.isIso_iff_injective`.
- `CentralizerLatticeCat`, `CentralizerLatticeCat.Hom`, `CentralizerLatticeCat.of`,
  `CentralizerLatticeCat.ofHom`, `CentralizerLatticeIso.toCentralizerLatticeCatIso`,
  `CentralizerLatticeCat.isoToCentralizerLatticeIso`, `CentralizerLatticeCat.isoEquiv`,
  `CentralizerLatticeCat.isIso_iff_bijective`.
- `CrhGrpCat.centralizerLatticeFunctor`, `CrhGrpCat.centralizerLatticeFunctor_map_id_eq`,
  `CrhGrpCat.centralizerLatticeFunctor_map_comp_eq`,
  `CrhGrpCat.centralizerLatticeFunctor_mapIso_ofMulEquivIso`,
  `CrhGrpCat.not_faithful_centralizerLatticeFunctor`.

## Source correspondence

- `main.tex` (`\label{sec: categories}`, `\label{lem: crh_category}`,
  Lemma 3.1): `CrhGrpCat`, `CrhGrpCat.Hom`, `CrhGrpCat.Hom.isCentralizerRespecting`,
  `CrhGrpCat.Hom.surjective`, `CrhGrpCat.instCategory`, `CrhGrpCat.of`, `CrhGrpCat.ofHom`,
  `CrhGrpCat.forgetToGrpCat`, `CrhGrpCat.instFaithfulForgetToGrpCat`, `CrhGrpCat.ofMulEquivIso`,
  `CrhGrpCat.isoToMulEquiv`, `CrhGrpCat.isoEquiv`, `CrhGrpCat.isIso_iff_bijective`,
  `CrhGrpCat.isIso_iff_injective`.
- `main.tex` (`\label{sec: categories}`, Definition 3.2):
  `CentralizerLatticeCat`, `CentralizerLatticeCat.Hom`, `CentralizerLatticeCat.instCategory`,
  `CentralizerLatticeCat.of`, `CentralizerLatticeCat.ofHom`,
  `CentralizerLatticeIso.toCentralizerLatticeCatIso`,
  `CentralizerLatticeCat.isoToCentralizerLatticeIso`, `CentralizerLatticeCat.isoEquiv`,
  `CentralizerLatticeCat.isIso_iff_bijective`.
- `main.tex` (`\label{prevtheorem: functor}`, Theorem B):
  `CrhGrpCat.centralizerLatticeFunctor`, `CrhGrpCat.centralizerLatticeFunctor_def`,
  `CrhGrpCat.centralizerLatticeFunctor_obj`, `CrhGrpCat.centralizerLatticeFunctor_map`,
  `CrhGrpCat.centralizerLatticeFunctor_map_ofHom`,
  `CrhGrpCat.centralizerLatticeFunctor_map_id_eq`,
  `CrhGrpCat.centralizerLatticeFunctor_map_comp_eq`,
  `CrhGrpCat.centralizerLatticeFunctor_mapIso_ofMulEquivIso`,
  `CrhGrpCat.not_faithful_centralizerLatticeFunctor`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_14095

open CategoryTheory Subgroup

/-! ### 1. The Category $\mathbf{Groups}_{\mathbf{crh}}$ (`CrhGrpCat`) -/

/-- Bundled category $\mathbf{Groups}_{\mathbf{crh}}$ whose objects are groups and whose morphisms
are centralizer-respecting group homomorphisms. -/
structure CrhGrpCat : Type (u + 1) where
  /-- The underlying group carrier type. -/
  (carrier : Type u)
  /-- The group structure on `carrier`. -/
  [str : Group carrier]

attribute [local instance] CrhGrpCat.str

namespace CrhGrpCat

/-- Coercion from an object of `CrhGrpCat` to its underlying group carrier type. -/
instance instCoeSort : CoeSort CrhGrpCat.{u} (Type u) :=
  ⟨CrhGrpCat.carrier⟩

attribute [coe] CrhGrpCat.carrier

/-- Construct a bundled object of `CrhGrpCat` from a group `G`. -/
abbrev of (G : Type u) [Group G] : CrhGrpCat.{u} := ⟨G⟩

/-- Coercing `CrhGrpCat.of G` to a type recovers `G`. -/
theorem coe_of (G : Type u) [Group G] : ↑(of G) = G := rfl

/-- `CrhGrpCat` is inhabited by the trivial group on `PUnit`. -/
instance instInhabited : Inhabited CrhGrpCat.{u} :=
  ⟨of PUnit⟩

end CrhGrpCat

/-- Morphisms in `CrhGrpCat`, consisting of a group homomorphism `hom : X →* Y` together with a
proof that `hom` is centralizer-respecting. -/
@[ext]
structure CrhGrpCat.Hom (X Y : CrhGrpCat.{u}) where
  /-- The underlying group homomorphism. -/
  hom : X →* Y
  /-- Proof that `hom` is a centralizer-respecting homomorphism. -/
  isCentralizerRespecting' : IsCentralizerRespecting hom

namespace CrhGrpCat

section Category

/-- Every morphism in `CrhGrpCat` has a centralizer-respecting underlying group homomorphism. -/
theorem Hom.isCentralizerRespecting {X Y : CrhGrpCat.{u}} (f : Hom X Y) :
    IsCentralizerRespecting f.hom :=
  f.isCentralizerRespecting'

/-- The underlying group homomorphism of every morphism in `CrhGrpCat` is surjective. -/
theorem Hom.surjective {X Y : CrhGrpCat.{u}} (f : Hom X Y) :
    Function.Surjective f.hom :=
  f.isCentralizerRespecting.surjective

/-- Category structure on `CrhGrpCat`, with identity given by `MonoidHom.id` and composition given
by composition of centralizer-respecting group homomorphisms. -/
instance instCategory : Category CrhGrpCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨MonoidHom.id X, IsCentralizerRespecting.id X⟩
  comp f g := ⟨g.hom.comp f.hom, g.isCentralizerRespecting.comp f.isCentralizerRespecting⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Bundle a centralizer-respecting group homomorphism `ϕ : G →* H` as a morphism
`of G ⟶ of H` in `CrhGrpCat`. -/
def ofHom {G H : Type u} [Group G] [Group H] (ϕ : G →* H)
    (hϕ : IsCentralizerRespecting ϕ) : of G ⟶ of H :=
  ⟨ϕ, hϕ⟩

/-- Definitional expansion of `CrhGrpCat.ofHom`. -/
theorem ofHom_def {G H : Type u} [Group G] [Group H] (ϕ : G →* H)
    (hϕ : IsCentralizerRespecting ϕ) :
    ofHom ϕ hϕ = ⟨ϕ, hϕ⟩ := rfl

@[simp, grind =]
theorem hom_id (X : CrhGrpCat.{u}) :
    (𝟙 X : X ⟶ X).hom = MonoidHom.id X := rfl

@[simp, grind =]
theorem hom_comp {X Y Z : CrhGrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp, grind =]
theorem hom_ofHom {G H : Type u} [Group G] [Group H] (ϕ : G →* H)
    (hϕ : IsCentralizerRespecting ϕ) :
    (ofHom ϕ hϕ).hom = ϕ := rfl

@[simp, grind =]
theorem ofHom_id {G : Type u} [Group G]
    (h : IsCentralizerRespecting (MonoidHom.id G)) :
    ofHom (MonoidHom.id G) h = 𝟙 (of G) := rfl

@[simp, grind =]
theorem ofHom_comp {G H K : Type u} [Group G] [Group H] [Group K]
    (ϕ : G →* H) (hϕ : IsCentralizerRespecting ϕ)
    (ψ : H →* K) (hψ : IsCentralizerRespecting ψ) :
    ofHom (ψ.comp ϕ) (hψ.comp hϕ) = ofHom ϕ hϕ ≫ ofHom ψ hψ := rfl

/-- Two morphisms in `CrhGrpCat` are equal iff their underlying `MonoidHom`s are equal. -/
@[ext]
theorem hom_ext {X Y : CrhGrpCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

end Category

section ForgetfulFunctor

/-- Forgetful functor from `CrhGrpCat` to `GrpCat` sending each group to itself and forgetting the
centralizer-respecting condition on morphisms. -/
def forgetToGrpCat : CrhGrpCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of X
  map f := GrpCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional expansion of `CrhGrpCat.forgetToGrpCat`. -/
theorem forgetToGrpCat_def :
    forgetToGrpCat.{u} =
      { obj := fun X ↦ GrpCat.of X
        map := fun f ↦ GrpCat.ofHom f.hom
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

@[simp]
theorem forgetToGrpCat_obj (X : CrhGrpCat.{u}) :
    forgetToGrpCat.obj X = GrpCat.of X := rfl

@[simp]
theorem forgetToGrpCat_map {X Y : CrhGrpCat.{u}} (f : X ⟶ Y) :
    forgetToGrpCat.map f = GrpCat.ofHom f.hom := rfl

/-- The forgetful functor `CrhGrpCat.forgetToGrpCat` to `GrpCat` is faithful. -/
instance instFaithfulForgetToGrpCat : Functor.Faithful forgetToGrpCat.{u} where
  map_injective h := hom_ext (congrArg GrpCat.Hom.hom h)

end ForgetfulFunctor

section Iso

/-- Construct an isomorphism `of G ≅ of H` in `CrhGrpCat` from a group isomorphism `e : G ≃* H`. -/
def ofMulEquivIso {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : of G ≅ of H where
  hom := ofHom (e : G →* H) (isCentralizerRespecting_of_mulEquiv e)
  inv := ofHom (e.symm : H →* G) (isCentralizerRespecting_of_mulEquiv e.symm)
  hom_inv_id := by
    ext : 1
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    ext : 1
    ext y
    exact e.apply_symm_apply y

/-- Definitional expansion of `CrhGrpCat.ofMulEquivIso`. -/
theorem ofMulEquivIso_def {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    ofMulEquivIso e =
      { hom := ofHom (e : G →* H) (isCentralizerRespecting_of_mulEquiv e)
        inv := ofHom (e.symm : H →* G) (isCentralizerRespecting_of_mulEquiv e.symm)
        hom_inv_id := (ofMulEquivIso e).hom_inv_id
        inv_hom_id := (ofMulEquivIso e).inv_hom_id } := rfl

@[simp, grind =]
theorem ofMulEquivIso_hom {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (ofMulEquivIso e).hom = ofHom (e : G →* H) (isCentralizerRespecting_of_mulEquiv e) := rfl

@[simp, grind =]
theorem ofMulEquivIso_inv {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (ofMulEquivIso e).inv =
      ofHom (e.symm : H →* G) (isCentralizerRespecting_of_mulEquiv e.symm) := rfl

/-- Extract a group isomorphism `X ≃* Y` from an isomorphism `e : X ≅ Y` in `CrhGrpCat`. -/
def isoToMulEquiv {X Y : CrhGrpCat.{u}} (e : X ≅ Y) : X ≃* Y :=
  MonoidHom.toMulEquiv e.hom.hom e.inv.hom
    (congrArg Hom.hom e.hom_inv_id)
    (congrArg Hom.hom e.inv_hom_id)

/-- Definitional expansion of `CrhGrpCat.isoToMulEquiv`. -/
theorem isoToMulEquiv_def {X Y : CrhGrpCat.{u}} (e : X ≅ Y) :
    isoToMulEquiv e =
      MonoidHom.toMulEquiv e.hom.hom e.inv.hom
        (congrArg Hom.hom e.hom_inv_id)
        (congrArg Hom.hom e.inv_hom_id) := rfl

@[simp, grind =]
theorem coe_isoToMulEquiv {X Y : CrhGrpCat.{u}} (e : X ≅ Y) :
    (isoToMulEquiv e : X →* Y) = e.hom.hom := rfl

@[simp, grind =]
theorem symm_isoToMulEquiv {X Y : CrhGrpCat.{u}} (e : X ≅ Y) :
    (isoToMulEquiv e).symm = isoToMulEquiv e.symm := rfl

/-- Equivalence between categorical isomorphisms `of G ≅ of H` in `CrhGrpCat` and group
isomorphisms `G ≃* H`. -/
def isoEquiv {G H : Type u} [Group G] [Group H] : (of G ≅ of H) ≃ (G ≃* H) where
  toFun := isoToMulEquiv
  invFun := ofMulEquivIso
  left_inv e := by
    ext : 1
    rfl
  right_inv e := by
    ext x
    rfl

/-- Definitional expansion of `CrhGrpCat.isoEquiv`. -/
theorem isoEquiv_def {G H : Type u} [Group G] [Group H] :
    (isoEquiv : (of G ≅ of H) ≃ (G ≃* H)) =
      { toFun := isoToMulEquiv
        invFun := ofMulEquivIso
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ MulEquiv.ext fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem isoEquiv_apply {G H : Type u} [Group G] [Group H] (e : of G ≅ of H) :
    isoEquiv e = isoToMulEquiv e := rfl

@[simp, grind =]
theorem isoEquiv_symm_apply {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    isoEquiv.symm e = ofMulEquivIso e := rfl

/-- A morphism `f : X ⟶ Y` in `CrhGrpCat` is an isomorphism if and only if its underlying group
homomorphism `f.hom` is bijective. -/
theorem isIso_iff_bijective {X Y : CrhGrpCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ ?_⟩
  · exact (isoToMulEquiv (asIso f)).bijective
  · let e : X ≃* Y := MulEquiv.ofBijective f.hom hf
    refine ⟨⟨⟨(e.symm : Y →* X), isCentralizerRespecting_of_mulEquiv e.symm⟩, ?_, ?_⟩⟩
    · ext : 1
      ext x
      exact e.symm_apply_apply x
    · ext : 1
      ext y
      exact e.apply_symm_apply y

/-- Because every morphism in `CrhGrpCat` is surjective, a morphism `f : X ⟶ Y` in `CrhGrpCat` is
an isomorphism if and only if its underlying group homomorphism `f.hom` is injective. -/
theorem isIso_iff_injective {X Y : CrhGrpCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Injective f.hom := by
  rw [isIso_iff_bijective]
  exact ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, f.surjective⟩⟩

end Iso

end CrhGrpCat

/-! ### 2. The Category $\mathbf{CentLattices}$ (`CentralizerLatticeCat`) -/

/-- Bundled category $\mathbf{CentLattices}$ whose objects are centralizer lattices
$\mathcal{C}(G)$ of groups $G$ and whose morphisms are centralizer lattice homomorphisms. -/
structure CentralizerLatticeCat : Type (u + 1) where
  /-- The group whose centralizer lattice forms the object. -/
  (carrier : Type u)
  /-- The group structure on `carrier`. -/
  [str : Group carrier]

attribute [local instance] CentralizerLatticeCat.str

namespace CentralizerLatticeCat

/-- Coercion from an object `L` of `CentralizerLatticeCat` to its underlying centralizer lattice
`CentralizerLattice L.carrier`. -/
instance instCoeSort : CoeSort CentralizerLatticeCat.{u} (Type u) where
  coe L := CentralizerLattice L.carrier

/-- Construct a bundled object $\mathcal{C}(G)$ of `CentralizerLatticeCat` from a group `G`. -/
abbrev of (G : Type u) [Group G] : CentralizerLatticeCat.{u} := ⟨G⟩

/-- Coercing `CentralizerLatticeCat.of G` to a type yields `CentralizerLattice G`. -/
theorem coe_of (G : Type u) [Group G] : ↑(of G) = CentralizerLattice G := rfl

/-- `CentralizerLatticeCat` is inhabited by $\mathcal{C}(\mathrm{PUnit})$. -/
instance instInhabited : Inhabited CentralizerLatticeCat.{u} :=
  ⟨of PUnit⟩

end CentralizerLatticeCat

/-- Morphisms in `CentralizerLatticeCat`, consisting of a `CentralizerLatticeHom` between the
centralizer lattices of the underlying groups. -/
@[ext]
structure CentralizerLatticeCat.Hom (L M : CentralizerLatticeCat.{u}) where
  /-- The underlying centralizer lattice homomorphism. -/
  hom : CentralizerLatticeHom L.carrier M.carrier

namespace CentralizerLatticeCat

section Category

/-- Category structure on `CentralizerLatticeCat`, with identity `CentralizerLatticeHom.id` and
composition `CentralizerLatticeHom.comp`. -/
instance instCategory : Category CentralizerLatticeCat.{u} where
  Hom L M := Hom L M
  id L := ⟨CentralizerLatticeHom.id L.carrier⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp f := Hom.ext (CentralizerLatticeHom.comp_id f.hom)
  comp_id f := Hom.ext (CentralizerLatticeHom.id_comp f.hom)
  assoc f g h := Hom.ext (CentralizerLatticeHom.comp_assoc h.hom g.hom f.hom)

/-- Bundle a `CentralizerLatticeHom G H` as a morphism `of G ⟶ of H` in `CentralizerLatticeCat`. -/
def ofHom {G H : Type u} [Group G] [Group H] (f : CentralizerLatticeHom G H) :
    of G ⟶ of H :=
  ⟨f⟩

/-- Definitional expansion of `CentralizerLatticeCat.ofHom`. -/
theorem ofHom_def {G H : Type u} [Group G] [Group H] (f : CentralizerLatticeHom G H) :
    ofHom f = ⟨f⟩ := rfl

@[simp, grind =]
theorem hom_id (L : CentralizerLatticeCat.{u}) :
    (𝟙 L : L ⟶ L).hom = CentralizerLatticeHom.id L.carrier := rfl

@[simp, grind =]
theorem hom_comp {L M N : CentralizerLatticeCat.{u}} (f : L ⟶ M) (g : M ⟶ N) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp, grind =]
theorem hom_ofHom {G H : Type u} [Group G] [Group H] (f : CentralizerLatticeHom G H) :
    (ofHom f).hom = f := rfl

@[simp, grind =]
theorem ofHom_id {G : Type u} [Group G] :
    ofHom (CentralizerLatticeHom.id G) = 𝟙 (of G) := rfl

@[simp, grind =]
theorem ofHom_comp {G H K : Type u} [Group G] [Group H] [Group K]
    (f : CentralizerLatticeHom G H) (g : CentralizerLatticeHom H K) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Two morphisms in `CentralizerLatticeCat` are equal iff their underlying
`CentralizerLatticeHom`s are equal. -/
@[ext]
theorem hom_ext {L M : CentralizerLatticeCat.{u}} {f g : L ⟶ M} (hf : f.hom = g.hom) :
    f = g :=
  Hom.ext hf

end Category

end CentralizerLatticeCat

section Iso

/-- Construct an isomorphism `of G ≅ of H` in `CentralizerLatticeCat` from a
`CentralizerLatticeIso G H`. -/
def CentralizerLatticeIso.toCentralizerLatticeCatIso
    {G H : Type u} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    CentralizerLatticeCat.of G ≅ CentralizerLatticeCat.of H where
  hom := CentralizerLatticeCat.ofHom e.toCentralizerLatticeHom
  inv := CentralizerLatticeCat.ofHom e.symm.toCentralizerLatticeHom
  hom_inv_id := by
    ext : 1
    simp
  inv_hom_id := by
    ext : 1
    simp

/-- Definitional expansion of `CentralizerLatticeIso.toCentralizerLatticeCatIso`. -/
theorem CentralizerLatticeIso.toCentralizerLatticeCatIso_def
    {G H : Type u} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    e.toCentralizerLatticeCatIso =
      { hom := CentralizerLatticeCat.ofHom e.toCentralizerLatticeHom
        inv := CentralizerLatticeCat.ofHom e.symm.toCentralizerLatticeHom
        hom_inv_id := e.toCentralizerLatticeCatIso.hom_inv_id
        inv_hom_id := e.toCentralizerLatticeCatIso.inv_hom_id } := rfl

@[simp, grind =]
theorem CentralizerLatticeIso.toCentralizerLatticeCatIso_hom
    {G H : Type u} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    e.toCentralizerLatticeCatIso.hom = CentralizerLatticeCat.ofHom e.toCentralizerLatticeHom := rfl

@[simp, grind =]
theorem CentralizerLatticeIso.toCentralizerLatticeCatIso_inv
    {G H : Type u} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    e.toCentralizerLatticeCatIso.inv =
      CentralizerLatticeCat.ofHom e.symm.toCentralizerLatticeHom := rfl

end Iso

namespace CentralizerLatticeCat

section Iso

/-- Extract a `CentralizerLatticeIso L.carrier M.carrier` from an isomorphism `e : L ≅ M` in
`CentralizerLatticeCat`. -/
def isoToCentralizerLatticeIso {L M : CentralizerLatticeCat.{u}} (e : L ≅ M) :
    CentralizerLatticeIso L.carrier M.carrier where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv C := by
    have h := congrArg Hom.hom e.hom_inv_id
    exact (CentralizerLatticeHom.comp_apply _ _ C).symm.trans (DFunLike.congr_fun h C)
  right_inv D := by
    have h := congrArg Hom.hom e.inv_hom_id
    exact (CentralizerLatticeHom.comp_apply _ _ D).symm.trans (DFunLike.congr_fun h D)
  map_rel_iff' {C D} := by
    refine ⟨fun h ↦ ?_, fun h ↦ e.hom.hom.monotone h⟩
    have hinv := e.inv.hom.monotone h
    have hC := DFunLike.congr_fun (congrArg Hom.hom e.hom_inv_id) C
    have hD := DFunLike.congr_fun (congrArg Hom.hom e.hom_inv_id) D
    simpa using hC.symm.trans_le (hinv.trans_eq hD)
  map_centralizer' C := e.hom.hom.map_centralizer C

/-- Definitional expansion of `CentralizerLatticeCat.isoToCentralizerLatticeIso`. -/
theorem isoToCentralizerLatticeIso_def {L M : CentralizerLatticeCat.{u}} (e : L ≅ M) :
    isoToCentralizerLatticeIso e =
      { toFun := e.hom.hom
        invFun := e.inv.hom
        left_inv := (isoToCentralizerLatticeIso e).left_inv
        right_inv := (isoToCentralizerLatticeIso e).right_inv
        map_rel_iff' := (isoToCentralizerLatticeIso e).map_rel_iff'
        map_centralizer' := fun C ↦ e.hom.hom.map_centralizer C } := rfl

@[simp, grind =]
theorem coe_isoToCentralizerLatticeIso {L M : CentralizerLatticeCat.{u}} (e : L ≅ M) :
    ⇑(isoToCentralizerLatticeIso e) = ⇑e.hom.hom := rfl

@[simp, grind =]
theorem toCentralizerLatticeHom_isoToCentralizerLatticeIso
    {L M : CentralizerLatticeCat.{u}} (e : L ≅ M) :
    (isoToCentralizerLatticeIso e).toCentralizerLatticeHom = e.hom.hom := by
  ext C
  rfl

/-- Equivalence between categorical isomorphisms `of G ≅ of H` in `CentralizerLatticeCat` and
centralizer lattice isomorphisms `CentralizerLatticeIso G H`. -/
def isoEquiv {G H : Type u} [Group G] [Group H] :
    (of G ≅ of H) ≃ CentralizerLatticeIso G H where
  toFun := isoToCentralizerLatticeIso
  invFun := CentralizerLatticeIso.toCentralizerLatticeCatIso
  left_inv e := by
    ext : 1
    ext : 1
    ext C
    rfl
  right_inv e := by
    ext C
    rfl

/-- Definitional expansion of `CentralizerLatticeCat.isoEquiv`. -/
theorem isoEquiv_def {G H : Type u} [Group G] [Group H] :
    (isoEquiv : (of G ≅ of H) ≃ CentralizerLatticeIso G H) =
      { toFun := isoToCentralizerLatticeIso
        invFun := CentralizerLatticeIso.toCentralizerLatticeCatIso
        left_inv := isoEquiv.left_inv
        right_inv := isoEquiv.right_inv } := rfl

@[simp, grind =]
theorem isoEquiv_apply {G H : Type u} [Group G] [Group H] (e : of G ≅ of H) :
    isoEquiv e = isoToCentralizerLatticeIso e := rfl

@[simp, grind =]
theorem isoEquiv_symm_apply {G H : Type u} [Group G] [Group H]
    (e : CentralizerLatticeIso G H) :
    isoEquiv.symm e = e.toCentralizerLatticeCatIso := rfl

/-- A morphism `f : L ⟶ M` in `CentralizerLatticeCat` is an isomorphism if and only if its
underlying centralizer lattice homomorphism `f.hom` is bijective. -/
theorem isIso_iff_bijective {L M : CentralizerLatticeCat.{u}} (f : L ⟶ M) :
    IsIso f ↔ Function.Bijective f.hom := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ ?_⟩
  · exact (isoToCentralizerLatticeIso (asIso f)).bijective
  · let e := CentralizerLatticeIso.ofBijective f.hom hf
    refine ⟨⟨⟨e.symm.toCentralizerLatticeHom⟩, ?_, ?_⟩⟩
    · apply hom_ext
      rw [hom_comp, hom_id, ← CentralizerLatticeIso.toCentralizerLatticeHom_ofBijective f.hom hf]
      exact e.symm_comp_toCentralizerLatticeHom
    · apply hom_ext
      rw [hom_comp, hom_id, ← CentralizerLatticeIso.toCentralizerLatticeHom_ofBijective f.hom hf]
      exact e.toCentralizerLatticeHom_comp_symm

end Iso

end CentralizerLatticeCat

/-! ### 3. The Functor $\mathcal{C} : \mathbf{Groups}_{\mathbf{crh}} \to \mathbf{CentLattices}$ -/

namespace CrhGrpCat

section CentralizerLatticeFunctor

/-- **Centralizer lattice functor** $\mathcal{C} : \mathbf{Groups}_{\mathbf{crh}} \to
\mathbf{CentLattices}$ sending each group $G$ to its centralizer lattice $\mathcal{C}(G)$ and each
centralizer-respecting group homomorphism $\phi : G \to H$ to the induced centralizer lattice
homomorphism $\mathcal{C}_\phi : \mathcal{C}(G) \to \mathcal{C}(H)$. -/
def centralizerLatticeFunctor : CrhGrpCat.{u} ⥤ CentralizerLatticeCat.{u} where
  obj X := CentralizerLatticeCat.of X.carrier
  map f := CentralizerLatticeCat.ofHom f.isCentralizerRespecting.centralizerLatticeHom
  map_id X := by
    change CentralizerLatticeCat.ofHom
      (IsCentralizerRespecting.id X.carrier).centralizerLatticeHom =
      𝟙 (CentralizerLatticeCat.of X.carrier)
    rw [IsCentralizerRespecting.centralizerLatticeHom_id,
      CentralizerLatticeCat.ofHom_id]
  map_comp f g := by
    change CentralizerLatticeCat.ofHom
      (g.isCentralizerRespecting.comp f.isCentralizerRespecting).centralizerLatticeHom =
      CentralizerLatticeCat.ofHom f.isCentralizerRespecting.centralizerLatticeHom ≫
        CentralizerLatticeCat.ofHom g.isCentralizerRespecting.centralizerLatticeHom
    rw [IsCentralizerRespecting.centralizerLatticeHom_comp,
      CentralizerLatticeCat.ofHom_comp]

/-- Definitional expansion of `CrhGrpCat.centralizerLatticeFunctor`. -/
theorem centralizerLatticeFunctor_def :
    centralizerLatticeFunctor.{u} =
      { obj := fun X ↦ CentralizerLatticeCat.of X.carrier
        map := fun f ↦
          CentralizerLatticeCat.ofHom f.isCentralizerRespecting.centralizerLatticeHom
        map_id := centralizerLatticeFunctor.map_id
        map_comp := centralizerLatticeFunctor.map_comp } := rfl

@[simp, grind =]
theorem centralizerLatticeFunctor_obj (X : CrhGrpCat.{u}) :
    centralizerLatticeFunctor.obj X = CentralizerLatticeCat.of X.carrier := rfl

@[simp, grind =]
theorem centralizerLatticeFunctor_map {X Y : CrhGrpCat.{u}} (f : X ⟶ Y) :
    centralizerLatticeFunctor.map f =
      CentralizerLatticeCat.ofHom f.isCentralizerRespecting.centralizerLatticeHom := rfl

@[simp, grind =]
theorem centralizerLatticeFunctor_map_ofHom {G H : Type u} [Group G] [Group H]
    (ϕ : G →* H) (hϕ : IsCentralizerRespecting ϕ) :
    centralizerLatticeFunctor.map (ofHom ϕ hϕ) =
      CentralizerLatticeCat.ofHom hϕ.centralizerLatticeHom := rfl

/-- Identity law for the centralizer lattice functor $\mathcal{C}$:
$\mathcal{C}(1_X) = 1_{\mathcal{C}(X)}$. -/
theorem centralizerLatticeFunctor_map_id_eq (X : CrhGrpCat.{u}) :
    centralizerLatticeFunctor.map (𝟙 X) = 𝟙 (CentralizerLatticeCat.of X.carrier) :=
  centralizerLatticeFunctor.map_id X

/-- Composition law for the centralizer lattice functor $\mathcal{C}$:
$\mathcal{C}(f \gg g) = \mathcal{C}(f) \gg \mathcal{C}(g)$. -/
theorem centralizerLatticeFunctor_map_comp_eq {X Y Z : CrhGrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    centralizerLatticeFunctor.map (f ≫ g) =
      centralizerLatticeFunctor.map f ≫ centralizerLatticeFunctor.map g :=
  centralizerLatticeFunctor.map_comp f g

/-- On a group isomorphism `e : G ≃* H`, the functor `centralizerLatticeFunctor` sends
`ofMulEquivIso e` to `(centralizerLatticeIsoOfMulEquiv e).toCentralizerLatticeCatIso`. -/
@[simp, grind =]
theorem centralizerLatticeFunctor_mapIso_ofMulEquivIso
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    centralizerLatticeFunctor.mapIso (ofMulEquivIso e) =
      (centralizerLatticeIsoOfMulEquiv e).toCentralizerLatticeCatIso := by
  ext : 1
  simp

/-- The centralizer lattice functor $\mathcal{C} : \mathbf{Groups}_{\mathbf{crh}} \to
\mathbf{CentLattices}$ is **not** faithful: on the abelian group $\mathbb{Z}/3\mathbb{Z}$, the
identity automorphism and inversion are distinct centralizer-respecting morphisms that induce the
same map on the subsingleton centralizer lattice $\mathcal{C}(\mathbb{Z}/3\mathbb{Z})$. -/
theorem not_faithful_centralizerLatticeFunctor :
    ¬ Functor.Faithful centralizerLatticeFunctor.{0} := by
  intro hFaithful
  let G := Multiplicative (ZMod 3)
  let f : of G ⟶ of G :=
    ofHom (MulEquiv.refl G : G →* G) (isCentralizerRespecting_of_mulEquiv (MulEquiv.refl G))
  let g : of G ⟶ of G :=
    ofHom (MulEquiv.inv G : G →* G) (isCentralizerRespecting_of_mulEquiv (MulEquiv.inv G))
  have hne : f ≠ g := by
    intro hfg
    have hx := DFunLike.congr_fun (congrArg Hom.hom hfg) (Multiplicative.ofAdd (1 : ZMod 3))
    change Multiplicative.ofAdd (1 : ZMod 3) = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ at hx
    rw [← ofAdd_neg] at hx
    have h1 : (1 : ZMod 3) = -1 := Multiplicative.ofAdd.injective hx
    revert h1
    decide
  have hsub : Subsingleton (CentralizerLattice G) :=
    CentralizerLattice.subsingleton_iff_isMulCommutative.mpr inferInstance
  have hmap : centralizerLatticeFunctor.map f = centralizerLatticeFunctor.map g :=
    CentralizerLatticeCat.hom_ext
      (CentralizerLatticeHom.ext fun _ ↦ @Subsingleton.elim (CentralizerLattice G) hsub _ _)
  exact hne (hFaithful.map_injective hmap)

end CentralizerLatticeFunctor

end CrhGrpCat

end Papers.arxiv_2605_14095
