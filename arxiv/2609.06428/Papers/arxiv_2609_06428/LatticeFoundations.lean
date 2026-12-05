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

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Thin
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.WellFounded

import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Order-Theoretic Foundations and the Locally Ordered 2-Category `SupCat`

This module develops the pure order-theoretic and bicategorical foundations for the complete-lattice
models of the two-categorical Snake Lemma:

1. **Locally ordered bicategories and `SupCat.{u}`**: the
   `CategoryTheory.Bicategory.IsLocallyOrdered` class, collapsing invertible 2-cells to equalities
   of 1-cells; the strict locally ordered 2-category `SupCat.{u}` of complete lattices,
   join-preserving maps (`sSupHom`), and pointwise order 2-cells; the characterization of `sSupHom`
   maps as left adjoints (Galois connections); and the down-segment, up-segment, and interval
   complete-lattice constructions (`iicIncl`, `iciProj`, `antinormalSupMap`, `transpositionMap`).
2. **Birkhoff's pentagon criterion, modular pairs, and finite-length rigidity**: Birkhoff's
   characterization of modularity by absence of pentagons and by bijectivity of all transpositions;
   the five-element pentagon complete lattice `PentagonN5` witnessing asymmetry of transposition
   bijectivity; modular and dual modular pairs (`IsModularPair`, `IsDualModularPair`),
   transposition-symmetry (`IsTranspositionSymmetric`), and the characterization of transposition
   bijectivity in terms of modular/dual-modular pairs; and the finite-length theorem proving that
   any complete lattice with ascending and descending chain conditions (in particular, finite Krull
   dimension) that is transposition-symmetric is modular.

## Main declarations

- `CategoryTheory.Bicategory.IsLocallyOrdered`, `CategoryTheory.Bicategory.eq_of_iso`
- `SupCat`, `SupCat.instBicategory`, `SupCat.instStrict`, `SupCat.instIsLocallyOrdered`
- `sSupHom.exists_galoisConnection_iff`, `sSupHom.iicIncl`, `sSupHom.iciProj`,
  `sSupHom.antinormalSupMap`, `sSupHom.transpositionMap`
- `instCompleteLatticeSetIci`, `Set.Icc.completeLatticeOfLe`
- `isModularLattice_iff_not_exists_pentagon`,
  `isModularLattice_iff_forall_bijective_transpositionMap`
- `PentagonN5`, `PentagonN5.bijective_transpositionMap_y_z`,
  `PentagonN5.not_bijective_transpositionMap_z_y`, `PentagonN5.not_isTranspositionSymmetric`
- `IsModularPair`, `IsDualModularPair`, `IsTranspositionSymmetric`
- `bijective_transpositionMap_iff_isModularPair_and_isDualModularPair`,
  `isTranspositionSymmetric_of_symm`
- `Order.wellFoundedLT_and_wellFoundedGT_of_krullDim_ne_top`,
  `isModularLattice_of_isUpperModular_of_isLowerModular`,
  `isModularLattice_of_isTranspositionSymmetric`

## Source correspondence

- `\label{Rem Locally Ordered}`: `CategoryTheory.Bicategory.eq_of_iso`,
  `CategoryTheory.Bicategory.hom_eq_eqToHom_of_iso`
- `\label{P:SupModular}`: `isModularLattice_iff_not_exists_pentagon`,
  `isModularLattice_iff_forall_bijective_transpositionMap`
- `\label{P:SupNotDPN}`: `PentagonN5`, `PentagonN5.bijective_transpositionMap_y_z`,
  `PentagonN5.not_bijective_transpositionMap_z_y`, `PentagonN5.not_isTranspositionSymmetric`
- `\label{L:ModularPairs}`: `bijective_transpositionMap_iff_isModularPair_and_isDualModularPair`,
  `isTranspositionSymmetric_of_symm`
- `\label{P:FiniteLength}`: `Order.wellFoundedLT_and_wellFoundedGT_of_krullDim_ne_top`,
  `isModularLattice_of_isTranspositionSymmetric`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory

universe u

/-! ## 1. Locally Ordered Bicategories -/

namespace Bicategory

/-- A bicategory is *locally ordered* when each hom-category is thin (at most one 2-cell between
any parallel 1-cells) and skeletal (parallel 1-cells carrying 2-cells in both directions are
equal). -/
class IsLocallyOrdered (B : Type*) [Bicategory B] : Prop where
  /-- Each hom-category is thin. -/
  thin : ∀ a b : B, Quiver.IsThin (a ⟶ b)
  /-- Antisymmetry of existence of 2-cells between parallel 1-cells. -/
  antisymm : ∀ {a b : B} {f g : a ⟶ b}, Nonempty (f ⟶ g) → Nonempty (g ⟶ f) → f = g

attribute [scoped instance] IsLocallyOrdered.thin

/-- In a locally ordered bicategory, any two parallel 2-cells are equal. -/
theorem twoHom_eq {B : Type*} [Bicategory B] [IsLocallyOrdered B]
    {a b : B} {f g : a ⟶ b} (α β : f ⟶ g) : α = β := Subsingleton.elim α β

/-- In a locally ordered bicategory, isomorphic parallel 1-cells are equal. -/
theorem eq_of_iso {B : Type*} [Bicategory B] [IsLocallyOrdered B]
    {a b : B} {f g : a ⟶ b} (e : f ≅ g) : f = g :=
  IsLocallyOrdered.antisymm ⟨e.hom⟩ ⟨e.inv⟩

/-- In a locally ordered bicategory, the forward morphism of any 2-isomorphism is `eqToHom`. -/
theorem hom_eq_eqToHom_of_iso {B : Type*} [Bicategory B] [IsLocallyOrdered B]
    {a b : B} {f g : a ⟶ b} (e : f ≅ g) : e.hom = eqToHom (eq_of_iso e) :=
  Subsingleton.elim _ _

end Bicategory

/-! ## 2. Complete Lattice Structures on Up-Segments and Intervals -/

section SetIci

variable {L : Type*} [CompleteLattice L] {s : L}

/-- Up-segments `Set.Ici s` in a complete lattice form a complete lattice whose nonempty joins
agree with joins in `L` and whose empty join is `s`. -/
scoped instance instCompleteLatticeSetIci : CompleteLattice (Set.Ici s) where
  sSup S := ⟨s ⊔ sSup ((↑) '' S), le_sup_left⟩
  sInf S := ⟨sInf ((↑) '' S), le_sInf fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
  isLUB_sSup _ :=
    ⟨fun _ hx ↦ le_sup_of_le_right (le_sSup (Set.mem_image_of_mem Subtype.val hx)),
      fun b hb ↦ sup_le b.2 (sSup_le fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ hb hx)⟩
  isGLB_sInf _ := .of_image Subtype.coe_le_coe (isGLB_sInf _)
  le_top _ := le_top
  bot_le x := x.2

@[scoped simp, scoped grind =]
theorem Set.Ici.coe_sSup (S : Set (Set.Ici s)) : (↑(sSup S) : L) = s ⊔ sSup ((↑) '' S) := rfl

@[scoped simp, scoped grind =]
theorem Set.Ici.coe_sInf (S : Set (Set.Ici s)) : (↑(sInf S) : L) = sInf ((↑) '' S) := rfl

end SetIci

section SetIcc

variable {L : Type*} [CompleteLattice L]

/-- Helper instance supplying `Fact (a ⊓ b ≤ a)` for transposition intervals. -/
scoped instance instFactInfLeLeft (a b : L) : Fact (a ⊓ b ≤ a) := ⟨inf_le_left⟩

/-- Helper instance supplying `Fact (b ≤ a ⊔ b)` for transposition intervals. -/
scoped instance instFactLeSupRight (a b : L) : Fact (b ≤ a ⊔ b) := ⟨le_sup_right⟩

/-- Helper instance supplying `Fact (a ≤ a ⊔ b)` for transposition intervals. -/
scoped instance instFactLeSupLeft (a b : L) : Fact (a ≤ a ⊔ b) := ⟨le_sup_left⟩

/-- Helper instance supplying `Fact (a ⊓ b ≤ b)` for transposition intervals. -/
scoped instance instFactInfLeRight (a b : L) : Fact (a ⊓ b ≤ b) := ⟨inf_le_right⟩

/-- Explicit `CompleteLattice` structure on a closed interval `Set.Icc a b` given `a ≤ b`,
agreeing with `Set.Icc.completeLattice` via `Fact (a ≤ b)`. -/
@[instance_reducible]
noncomputable def Set.Icc.completeLatticeOfLe {a b : L} (h : a ≤ b) :
    CompleteLattice (Set.Icc a b) :=
  let _ : Fact (a ≤ b) := ⟨h⟩; inferInstance

@[scoped simp]
theorem Set.Icc.coe_sSup_eq {a b : L} [Fact (a ≤ b)] (S : Set (Set.Icc a b)) :
    (↑(sSup S) : L) = a ⊔ sSup ((↑) '' S) := by
  by_cases hS : S = ∅
  · subst hS; simp only [sSup_empty, _root_.Set.Icc.coe_bot, Set.image_empty, sup_bot_eq]
  · have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
    rw [_root_.Set.Icc.coe_sSup (Fact.out : a ≤ b) hne]; obtain ⟨x, hx⟩ := hne
    exact (sup_eq_right.mpr (x.2.1.trans (le_sSup (Set.mem_image_of_mem Subtype.val hx)))).symm

@[scoped simp]
theorem Set.Icc.coe_sInf_eq {a b : L} [Fact (a ≤ b)] (S : Set (Set.Icc a b)) :
    (↑(sInf S) : L) = b ⊓ sInf ((↑) '' S) := by
  by_cases hS : S = ∅
  · subst hS; simp only [sInf_empty, _root_.Set.Icc.coe_top, Set.image_empty, inf_top_eq]
  · have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
    rw [_root_.Set.Icc.coe_sInf (Fact.out : a ≤ b) hne]; obtain ⟨x, hx⟩ := hne
    exact (inf_eq_right.mpr ((sInf_le (Set.mem_image_of_mem Subtype.val hx)).trans x.2.2)).symm

end SetIcc

/-! ## 3. The Locally Ordered Strict 2-Category `SupCat` -/

/-- Bundled complete lattices forming the objects of the locally ordered strict 2-category
`SupCat.{u}` of complete lattices and join-preserving maps. -/
structure SupCat.{v} where
  /-- Construct a bundled object of `SupCat` from a type equipped with `CompleteLattice`. -/
  of ::
  /-- The underlying complete lattice carrier. -/
  carrier : Type v
  [str : CompleteLattice carrier]

attribute [scoped instance] SupCat.str

namespace SupCat

instance : CoeSort SupCat.{u} (Type u) := ⟨SupCat.carrier⟩

@[simp] theorem coe_of (L : Type u) [CompleteLattice L] : ↥(SupCat.of L) = L := rfl

instance : Inhabited SupCat.{u} := ⟨SupCat.of PUnit⟩

/-- 1-cells in `SupCat` are `sSupHom` maps (join-preserving maps), with identity and composition
defined on the nose. -/
instance instCategoryStruct : CategoryStruct.{u} SupCat.{u} where
  Hom L M := sSupHom L M
  id L := sSupHom.id L
  comp f g := g.comp f

/-- Underlying `sSupHom` of a 1-cell in `SupCat`. -/
abbrev hom {L M : SupCat.{u}} (f : L ⟶ M) : sSupHom L M := f

@[simp] theorem id_apply (L : SupCat.{u}) (x : L) : (hom (𝟙 L)) x = x := rfl

@[simp] theorem comp_apply {L M N : SupCat.{u}} (f : L ⟶ M) (g : M ⟶ N) (x : L) :
    (hom (f ≫ g)) x = (hom g) ((hom f) x) := rfl

/-- Each hom-poset `L ⟶ M` in `SupCat` is a small category with 2-cells `PLift (f ≤ g)`. -/
instance instHomCategory (L M : SupCat.{u}) : Category.{0} (L ⟶ M) where
  Hom f g := PLift (hom f ≤ hom g); id _ := ⟨le_rfl⟩; comp α β := ⟨α.down.trans β.down⟩

/-- Extract the underlying pointwise inequality from a 2-cell in `SupCat`. -/
theorem le_of_twoHom {L M : SupCat.{u}} {f g : L ⟶ M} (α : f ⟶ g) : hom f ≤ hom g := α.down

/-- Construct a 2-cell in `SupCat` from a pointwise inequality of `sSupHom` maps. -/
def twoHomOfLe {L M : SupCat.{u}} {f g : L ⟶ M} (h : hom f ≤ hom g) : f ⟶ g := ⟨h⟩

/-- The strict bicategory structure on `SupCat.{u}`, with 2-cells given by the pointwise order on
join-preserving maps. -/
instance instBicategory : CategoryTheory.Bicategory.{0, u} SupCat.{u} where
  homCategory := instHomCategory
  whiskerLeft f _ _ α := twoHomOfLe (fun x ↦ α.down ((hom f) x))
  whiskerRight {_ _ _} _ _ α h := twoHomOfLe (fun x ↦ (OrderHomClass.mono (hom h)) (α.down x))
  associator _ _ _ := eqToIso (_root_.sSupHom.ext fun _ ↦ rfl)
  leftUnitor _ := eqToIso (_root_.sSupHom.ext fun _ ↦ rfl)
  rightUnitor _ := eqToIso (_root_.sSupHom.ext fun _ ↦ rfl)
  whiskerLeft_id := (by intros; rfl); whiskerLeft_comp := (by intros; rfl)
  id_whiskerLeft := (by intros; rfl); comp_whiskerLeft := (by intros; rfl)
  id_whiskerRight := (by intros; rfl); comp_whiskerRight := (by intros; rfl)
  whiskerRight_id := (by intros; rfl); whiskerRight_comp := (by intros; rfl)
  whisker_assoc := (by intros; rfl); whisker_exchange := (by intros; rfl)
  pentagon := (by intros; rfl); triangle := (by intros; rfl)

/-- `SupCat.{u}` is a strict 2-category. -/
instance instStrict : CategoryTheory.Bicategory.Strict SupCat.{u} where
  id_comp _ := _root_.sSupHom.ext fun _ ↦ rfl; comp_id _ := _root_.sSupHom.ext fun _ ↦ rfl
  assoc _ _ _ := _root_.sSupHom.ext fun _ ↦ rfl
  leftUnitor_eqToIso _ := (by ext; rfl); rightUnitor_eqToIso _ := (by ext; rfl)
  associator_eqToIso _ _ _ := (by ext; rfl)

/-- `SupCat.{u}` is locally ordered. -/
instance instIsLocallyOrdered : Bicategory.IsLocallyOrdered SupCat.{u} where
  thin _ _ _ _ := ⟨fun α β ↦ by cases α; cases β; rfl⟩
  antisymm {L M _ _} hfg hgf :=
    le_antisymm (α := sSupHom L M) (le_of_twoHom hfg.some) (le_of_twoHom hgf.some)

end SupCat

/-! ## 4. Join-Preserving Maps, Galois Connections, and Segment Maps -/

namespace sSupHom

section Galois

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- The right adjoint of a `sSupHom` map `f : L → M`, sending `y : M` to
`sSup {x : L | f x ≤ y}`. -/
def rightAdjoint (f : sSupHom L M) (y : M) : L := sSup {x : L | f x ≤ y}

/-- Definitional formula for `sSupHom.rightAdjoint`. -/
theorem rightAdjoint_def (f : sSupHom L M) (y : M) :
    rightAdjoint f y = sSup {x : L | f x ≤ y} := rfl

/-- Every `sSupHom` between complete lattices is left adjoint to `rightAdjoint f`. -/
theorem galoisConnection_rightAdjoint (f : sSupHom L M) : GaloisConnection f (rightAdjoint f) := by
  intro x y; refine ⟨fun hxy ↦ le_sSup hxy, fun hxy ↦ ?_⟩
  calc f x ≤ f (sSup {z : L | f z ≤ y}) := OrderHomClass.mono f hxy
    _ = sSup (f '' {z : L | f z ≤ y}) := map_sSup f _
    _ ≤ y := sSup_le fun _ ⟨_, hz, hze⟩ ↦ hze ▸ hz

/-- A function between complete lattices preserves all suprema if and only if it is a left adjoint
(part of a Galois connection). -/
theorem exists_galoisConnection_iff (f : L → M) :
    (∀ s : Set L, f (sSup s) = sSup (f '' s)) ↔ ∃ g : M → L, GaloisConnection f g :=
  ⟨fun hf ↦ let f' : sSupHom L M := ⟨f, hf⟩; ⟨rightAdjoint f', galoisConnection_rightAdjoint f'⟩,
    fun ⟨_, gc⟩ _ ↦ gc.l_sSup_eq_sSup_image⟩

/-- A monotone map between complete lattices preserves all suprema iff it is a left adjoint. -/
theorem monotone_and_map_sSup_iff_exists_galoisConnection (f : L → M) :
    (Monotone f ∧ ∀ s : Set L, f (sSup s) = sSup (f '' s)) ↔
      ∃ g : M → L, GaloisConnection f g :=
  ⟨fun ⟨_, hf⟩ ↦ (exists_galoisConnection_iff f).mp hf,
    fun ⟨_, gc⟩ ↦ ⟨gc.monotone_l, fun _ ↦ gc.l_sSup_eq_sSup_image⟩⟩

/-- Turn a left adjoint of a Galois connection between complete lattices into a `sSupHom`. -/
def ofGaloisConnection {f : L → M} {g : M → L} (gc : GaloisConnection f g) : sSupHom L M where
  toFun := f; map_sSup' _ := gc.l_sSup_eq_sSup_image

@[simp, grind =]
theorem ofGaloisConnection_apply {f : L → M} {g : M → L} (gc : GaloisConnection f g) (x : L) :
    ofGaloisConnection gc x = f x := rfl

end Galois

section SegmentMaps

variable {L : Type*} [CompleteLattice L]

/-- The inclusion of the down-segment `Set.Iic a` into `L` as a `sSupHom`. -/
def iicIncl (a : L) : sSupHom (Set.Iic a) L where toFun x := x.1; map_sSup' _ := rfl

@[simp, grind =] theorem iicIncl_apply (a : L) (x : Set.Iic a) : iicIncl a x = x.1 := rfl

/-- The projection `y ↦ y ⊔ s` from `L` onto the up-segment `Set.Ici s` as a `sSupHom`. -/
def iciProj (s : L) : sSupHom L (Set.Ici s) where
  toFun y := ⟨y ⊔ s, le_sup_right⟩
  map_sSup' S := by
    apply Subtype.ext
    change sSup S ⊔ s = s ⊔ sSup ((↑) '' ((fun y : L ↦ (⟨y ⊔ s, le_sup_right⟩ : Set.Ici s)) '' S))
    rw [sup_comm (sSup S) s]
    refine le_antisymm
      (sup_le le_sup_left (sSup_le fun x hx ↦ le_sup_left.trans (le_sup_of_le_right
        (le_sSup ⟨⟨x ⊔ s, le_sup_right⟩, ⟨x, hx, rfl⟩, rfl⟩))))
      (sup_le le_sup_left (sSup_le fun y hy ↦ by
        rcases hy with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact sup_le (le_sup_of_le_right (le_sSup hx)) le_sup_left))

@[simp, grind =] theorem iciProj_apply (s : L) (y : L) : (iciProj s y : L) = y ⊔ s := rfl

/-- The antinormal join-preserving map `c_{a,b} : Set.Iic a → Set.Ici b` sending `x ↦ x ⊔ b`. -/
def antinormalSupMap (a b : L) : sSupHom (Set.Iic a) (Set.Ici b) := (iciProj b).comp (iicIncl a)

/-- Definitional formula for `sSupHom.antinormalSupMap`. -/
theorem antinormalSupMap_def (a b : L) :
    antinormalSupMap a b = (iciProj b).comp (iicIncl a) := rfl

@[simp, grind =]
theorem antinormalSupMap_apply (a b : L) (x : Set.Iic a) :
    (antinormalSupMap a b x : L) = x.1 ⊔ b := rfl

/-- The right adjoint of `transpositionMap a b`, sending `z ∈ [b, a ⊔ b]` to
`z ⊓ a ∈ [a ⊓ b, a]`. -/
def transpositionAdjoint (a b : L) (z : Set.Icc b (a ⊔ b)) : Set.Icc (a ⊓ b) a :=
  ⟨z.1 ⊓ a, le_inf (inf_le_right.trans z.2.1) inf_le_left, inf_le_right⟩

@[simp, grind =]
theorem transpositionAdjoint_apply (a b : L) (z : Set.Icc b (a ⊔ b)) :
    (transpositionAdjoint a b z : L) = z.1 ⊓ a := rfl

/-- The transposition map `[a ⊓ b, a] → [b, a ⊔ b]` sending `y ↦ y ⊔ b`, bundled as a `sSupHom`. -/
noncomputable def transpositionMap (a b : L) :
    sSupHom (Set.Icc (a ⊓ b) a) (Set.Icc b (a ⊔ b)) where
  toFun y := ⟨y.1 ⊔ b, le_sup_right, sup_le_sup_right y.2.2 b⟩
  map_sSup' S := by
    have gc : GaloisConnection
        (fun y : Set.Icc (a ⊓ b) a ↦
          (⟨y.1 ⊔ b, le_sup_right, sup_le_sup_right y.2.2 b⟩ : Set.Icc b (a ⊔ b)))
        (transpositionAdjoint a b) := fun y z ↦ by
      change y.1 ⊔ b ≤ z.1 ↔ y.1 ≤ z.1 ⊓ a
      exact ⟨fun h ↦ le_inf (le_sup_left.trans h) y.2.2,
        fun h ↦ sup_le (h.trans inf_le_left) z.2.1⟩
    exact gc.l_sSup_eq_sSup_image

@[simp, grind =]
theorem transpositionMap_apply (a b : L) (y : Set.Icc (a ⊓ b) a) :
    (transpositionMap a b y : L) = y.1 ⊔ b := rfl

/-- `transpositionMap a b` and `transpositionAdjoint a b` form a Galois connection. -/
theorem galoisConnection_transpositionMap (a b : L) :
    GaloisConnection (transpositionMap a b) (transpositionAdjoint a b) := fun y z ↦ by
  change y.1 ⊔ b ≤ z.1 ↔ y.1 ≤ z.1 ⊓ a
  exact ⟨fun h ↦ le_inf (le_sup_left.trans h) y.2.2, fun h ↦ sup_le (h.trans inf_le_left) z.2.1⟩

end SegmentMaps

end sSupHom

/-! ## 5. Birkhoff's Pentagon Characterization of Modular Lattices -/

section BirkhoffPentagon

/-- Birkhoff's pentagon characterization: a lattice is modular if and only if it contains no
pentagon `u < w`, `v` with `u ⊔ v = w ⊔ v` and `u ⊓ v = w ⊓ v`. -/
theorem isModularLattice_iff_not_exists_pentagon {L : Type*} [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ u w v : L, u < w ∧ u ⊔ v = w ⊔ v ∧ u ⊓ v = w ⊓ v := by
  constructor
  · intro _ ⟨u, w, _, huw, hsup, hinf⟩
    exact huw.ne (eq_of_le_of_inf_le_of_sup_le huw.le (le_of_eq hinf.symm) (le_of_eq hsup.symm))
  · intro hno; refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
    by_contra hnot; apply hno
    refine ⟨x ⊔ (y ⊓ z), (x ⊔ y) ⊓ z, y, lt_of_le_of_ne hle (fun h ↦ hnot (le_of_eq h.symm)),
      le_antisymm (sup_le_sup_right hle y)
        (sup_le (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
          le_sup_right),
      le_antisymm (inf_le_inf_right y hle)
        (le_inf (le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
          inf_le_right)⟩

/-- A complete lattice `L` is modular if and only if every transposition map
`transpositionMap a b : [a ⊓ b, a] → [b, a ⊔ b]` is bijective. -/
theorem isModularLattice_iff_forall_bijective_transpositionMap {L : Type*} [CompleteLattice L] :
    IsModularLattice L ↔ ∀ a b : L, Function.Bijective (sSupHom.transpositionMap a b) := by
  constructor
  · intro _ a b
    have hfun : (sSupHom.transpositionMap a b : Set.Icc (a ⊓ b) a → Set.Icc b (a ⊔ b)) =
        (infIccOrderIsoIccSup a b : Set.Icc (a ⊓ b) a → Set.Icc b (a ⊔ b)) := by ext y; rfl
    rw [hfun]; exact (infIccOrderIsoIccSup a b).bijective
  · intro hbij; rw [isModularLattice_iff_not_exists_pentagon]
    rintro ⟨u, w, v, huw, hsup, hinf⟩
    exact (fun heq ↦ huw.ne (congrArg Subtype.val heq) :
        (⟨u, hinf.symm ▸ inf_le_left, huw.le⟩ : Set.Icc (w ⊓ v) w) ≠ ⟨w, inf_le_left, le_rfl⟩)
      ((hbij w v).1 (Subtype.ext hsup))

end BirkhoffPentagon

/-! ## 6. Modular Pairs, Dual Modular Pairs, and Transposition-Symmetry -/

section ModularPairs

/-- A pair `(a, b)` in a lattice is a *modular pair*, written `M(a, b)`, when
`(c ⊔ a) ⊓ b = c ⊔ (a ⊓ b)` for all `c ≤ b`. -/
def IsModularPair {L : Type*} [Lattice L] (a b : L) : Prop :=
  ∀ c : L, c ≤ b → (c ⊔ a) ⊓ b = c ⊔ (a ⊓ b)

/-- A pair `(a, b)` in a lattice is a *dual modular pair*, written `M*(a, b)`, when
`(c ⊓ a) ⊔ b = c ⊓ (a ⊔ b)` for all `c ≥ b`. -/
def IsDualModularPair {L : Type*} [Lattice L] (a b : L) : Prop :=
  ∀ c : L, b ≤ c → (c ⊓ a) ⊔ b = c ⊓ (a ⊔ b)

/-- Definitional unfolding of `IsModularPair`. -/
theorem isModularPair_def {L : Type*} [Lattice L] (a b : L) :
    IsModularPair a b ↔ ∀ c : L, c ≤ b → (c ⊔ a) ⊓ b = c ⊔ (a ⊓ b) := Iff.rfl

/-- Definitional unfolding of `IsDualModularPair`. -/
theorem isDualModularPair_def {L : Type*} [Lattice L] (a b : L) :
    IsDualModularPair a b ↔ ∀ c : L, b ≤ c → (c ⊓ a) ⊔ b = c ⊓ (a ⊔ b) := Iff.rfl

/-- Dualization exchanges modular pairs and dual modular pairs. -/
theorem isModularPair_toDual_iff {L : Type*} [Lattice L] (a b : L) :
    IsModularPair (OrderDual.toDual a) (OrderDual.toDual b) ↔ IsDualModularPair a b := Iff.rfl

/-- Dualization exchanges dual modular pairs and modular pairs. -/
theorem isDualModularPair_toDual_iff {L : Type*} [Lattice L] (a b : L) :
    IsDualModularPair (OrderDual.toDual a) (OrderDual.toDual b) ↔ IsModularPair a b := Iff.rfl

/-- A lattice is modular if and only if every pair is a modular pair. -/
theorem isModularLattice_iff_forall_isModularPair {L : Type*} [Lattice L] :
    IsModularLattice L ↔ ∀ a b : L, IsModularPair a b :=
  ⟨fun _ _ _ _ hcb ↦ sup_inf_assoc_of_le _ hcb,
    fun h ↦ ⟨fun {_} y {_} hxz ↦ le_of_eq (h y _ _ hxz)⟩⟩

/-- A complete lattice is *transposition-symmetric* when `transpositionMap a b` is bijective if
and only if `transpositionMap b a` is bijective, for all `a, b : L`. -/
def IsTranspositionSymmetric (L : Type*) [CompleteLattice L] : Prop :=
  ∀ a b : L, Function.Bijective (sSupHom.transpositionMap a b) ↔
    Function.Bijective (sSupHom.transpositionMap b a)

/-- Definitional unfolding of `IsTranspositionSymmetric`. -/
theorem isTranspositionSymmetric_def {L : Type*} [CompleteLattice L] :
    IsTranspositionSymmetric L ↔
      ∀ a b : L, Function.Bijective (sSupHom.transpositionMap a b) ↔
        Function.Bijective (sSupHom.transpositionMap b a) := Iff.rfl

/-- A bijective `sSupHom` between complete lattices has `g ∘ f = id` and `f ∘ g = id` for its
right adjoint `g` — equivalently, `f` is an order isomorphism. -/
theorem bijective_iff_left_right_inv_of_galoisConnection
    {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    {f : sSupHom α β} {g : β → α} (gc : GaloisConnection f g) :
    Function.Bijective f ↔ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  refine ⟨fun hbij ↦ ?_, fun ⟨hl, hr⟩ ↦ Function.bijective_iff_has_inverse.mpr ⟨g, hl, hr⟩⟩
  have hmono : ∀ x₁ x₂ : α, f x₁ ≤ f x₂ → x₁ ≤ x₂ := fun x₁ x₂ hle ↦
    le_sup_left.trans (le_of_eq (hbij.1 (by rw [map_sup, sup_eq_right.mpr hle])))
  have hunit : ∀ x, g (f x) = x := fun x ↦ le_antisymm (hmono _ _ (gc.l_u_le _)) (gc.le_u_l x)
  exact ⟨hunit, fun y ↦ by obtain ⟨x, rfl⟩ := hbij.2 y; rw [hunit x]⟩

/-- **Lemma (`\label{L:ModularPairs}`)**: In a complete lattice `L`, the transposition
`[a ⊓ b, a] → [b, a ⊔ b]` is bijective if and only if `M(b, a)` and `M*(a, b)` both hold. -/
theorem bijective_transpositionMap_iff_isModularPair_and_isDualModularPair
    {L : Type*} [CompleteLattice L] (a b : L) :
    Function.Bijective (sSupHom.transpositionMap a b) ↔
      IsModularPair b a ∧ IsDualModularPair a b := by
  rw [bijective_iff_left_right_inv_of_galoisConnection
    (sSupHom.galoisConnection_transpositionMap a b)]
  refine and_congr ⟨fun h c hca ↦ ?_, fun h x ↦ Subtype.ext ?_⟩
    ⟨fun h c hbc ↦ ?_, fun h z ↦ Subtype.ext ?_⟩
  · have hxe := congrArg Subtype.val (h ⟨c ⊔ (a ⊓ b), le_sup_right, sup_le hca inf_le_left⟩)
    simp only [sSupHom.transpositionAdjoint_apply, sSupHom.transpositionMap_apply] at hxe
    rwa [sup_assoc, sup_eq_right.mpr (inf_le_right : a ⊓ b ≤ b), inf_comm a b] at hxe
  · simp only [sSupHom.transpositionAdjoint_apply, sSupHom.transpositionMap_apply]
    rw [h x.1 x.2.2, inf_comm b a, sup_eq_left.mpr x.2.1]
  · have hze := congrArg Subtype.val (h ⟨c ⊓ (a ⊔ b), le_inf hbc le_sup_right, inf_le_right⟩)
    simp only [sSupHom.transpositionAdjoint_apply, sSupHom.transpositionMap_apply] at hze
    rwa [inf_assoc, inf_eq_right.mpr (le_sup_left : a ≤ a ⊔ b)] at hze
  · simp only [sSupHom.transpositionAdjoint_apply, sSupHom.transpositionMap_apply]
    rw [h z.1 z.2.1, inf_eq_left.mpr z.2.2]

/-- If both `IsModularPair` and `IsDualModularPair` are symmetric relations on a complete lattice
`L`, then `L` is transposition-symmetric. -/
theorem isTranspositionSymmetric_of_symm {L : Type*} [CompleteLattice L]
    (hM : ∀ a b : L, IsModularPair a b → IsModularPair b a)
    (hMs : ∀ a b : L, IsDualModularPair a b → IsDualModularPair b a) :
    IsTranspositionSymmetric L := fun a b ↦ by
  rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
    bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hM b a h1, hMs a b h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hM a b h1, hMs b a h2⟩⟩

end ModularPairs

/-! ## 7. The Five-Element Pentagon Complete Lattice `PentagonN5` -/

/-- The five-element non-modular pentagon lattice `N₅ = {⊥, x, z, y, ⊤}` with
`⊥ < x < z < ⊤` and `y` incomparable to `x` and `z`. -/
inductive PentagonN5 : Type
  /-- The bottom element `⊥`. -/ | bot |
  /-- The lower element `x` on the three-element chain. -/ x |
  /-- The upper element `z` on the three-element chain. -/ z |
  /-- The side element `y` incomparable to `x` and `z`. -/ y |
  /-- The top element `⊤`. -/ top
  deriving DecidableEq

namespace PentagonN5

/-- Enumeration of the five elements of `PentagonN5`. -/
instance instFintype : Fintype PentagonN5 where
  elems := {.bot, .x, .z, .y, .top}; complete a := by cases a <;> simp

/-- Boolean partial order on `PentagonN5`. -/
def leBool : PentagonN5 → PentagonN5 → Bool
  | .bot, _ | _, .top | .x, .x | .x, .z | .z, .z | .y, .y => true | _, _ => false

/-- Binary join operation on `PentagonN5`. -/
def supFun : PentagonN5 → PentagonN5 → PentagonN5
  | .bot, b => b | a, .bot => a | .top, _ | _, .top => .top
  | .x, .x => .x | .x, .z | .z, .x | .z, .z => .z | .y, .y => .y | _, _ => .top

/-- Binary meet operation on `PentagonN5`. -/
def infFun : PentagonN5 → PentagonN5 → PentagonN5
  | .top, b => b | a, .top => a | .bot, _ | _, .bot => .bot
  | .x, .x | .x, .z | .z, .x => .x | .z, .z => .z | .y, .y => .y | _, _ => .bot

/-- Boolean strict order on `PentagonN5`. -/
def ltBool : PentagonN5 → PentagonN5 → Bool
  | .bot, .bot => false
  | .bot, _ | .x, .z | .x, .top | .z, .top | .y, .top => true
  | _, _ => false

/-- Lattice structure on `PentagonN5`, induced from its finite order operations. -/
instance instLattice : Lattice PentagonN5 where
  le a b := leBool a b = true; lt a b := ltBool a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide
  sup := supFun; le_sup_left a b := (by cases a <;> cases b <;> decide)
  le_sup_right a b := (by cases a <;> cases b <;> decide)
  sup_le a b c := (by cases a <;> cases b <;> cases c <;> decide)
  inf := infFun; inf_le_left a b := (by cases a <;> cases b <;> decide)
  inf_le_right a b := (by cases a <;> cases b <;> decide)
  le_inf a b c := (by cases a <;> cases b <;> cases c <;> decide)

instance instDecidableLE : DecidableRel (· ≤ · : PentagonN5 → PentagonN5 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leBool a b = true))

instance instDecidableLT : DecidableRel (· < · : PentagonN5 → PentagonN5 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (ltBool a b = true))

instance instBoundedOrder : BoundedOrder PentagonN5 where
  top := .top; le_top a := (by cases a <;> rfl); bot := .bot; bot_le a := (by cases a <;> rfl)

/-- `CompleteLattice` instance on the finite bounded lattice `PentagonN5`. -/
noncomputable instance instCompleteLattice : CompleteLattice PentagonN5 :=
  Fintype.toCompleteLattice PentagonN5

/-- `PentagonN5` is not modular. -/
theorem not_isModularLattice : ¬ IsModularLattice PentagonN5 := by
  rw [isModularLattice_iff_not_exists_pentagon]; push Not; exact ⟨.x, .z, .y, by decide, rfl, rfl⟩

/-- On `PentagonN5`, the transposition `[y ⊓ z, y] → [z, y ⊔ z]` is bijective
(an isomorphism of two-element chains `{⊥, y} → {z, ⊤}`). -/
theorem bijective_transpositionMap_y_z :
    Function.Bijective (sSupHom.transpositionMap PentagonN5.y PentagonN5.z) := by
  rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;> (cases c <;> first | rfl | exact absurd hc (by decide))

/-- On `PentagonN5`, the transposition `[z ⊓ y, z] → [y, z ⊔ y]` is not bijective
(it maps the three-element chain `{⊥, x, z}` to the two-element chain `{y, ⊤}`). -/
theorem not_bijective_transpositionMap_z_y :
    ¬ Function.Bijective (sSupHom.transpositionMap PentagonN5.z PentagonN5.y) := fun hbij ↦
  (fun h ↦ PentagonN5.noConfusion (congrArg Subtype.val h) :
      (⟨.x, by decide, by decide⟩ : Set.Icc (PentagonN5.z ⊓ .y) .z) ≠ ⟨.z, by decide, by decide⟩)
    (hbij.1 (Subtype.ext rfl))

/-- `PentagonN5` is not transposition-symmetric. -/
theorem not_isTranspositionSymmetric : ¬ IsTranspositionSymmetric PentagonN5 := fun hsymm ↦
  not_bijective_transpositionMap_z_y
    ((hsymm PentagonN5.y PentagonN5.z).mp bijective_transpositionMap_y_z)

end PentagonN5

/-! ## 8. Finite-Length Transposition-Symmetric Lattices Are Modular -/

section FiniteLength

private theorem wellFoundedLT_of_krullDim_ne_top
    {β : Type*} [Preorder β] (hβ : Order.krullDim β ≠ ⊤) : WellFoundedLT β := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  cases hk : Order.krullDim β with
  | bot => exact (Order.krullDim_eq_bot_iff.mp hk).false (f 0)
  | coe e =>
    cases e with
    | top => exact absurd hk hβ
    | coe n =>
      let p : LTSeries β :=
        { length := n + 1, toFun := fun i ↦ f (n + 1 - i.1)
          step := fun i ↦ by
            have hi : i.1 + 1 ≤ n + 1 := i.2
            have hsub : n + 1 - i.1 = (n + 1 - (i.1 + 1)) + 1 := by omega
            change f (n + 1 - i.1) < f (n + 1 - (i.1 + 1))
            rw [hsub]; exact hf (n + 1 - (i.1 + 1)) }
      have hle := Order.LTSeries.length_le_krullDim p; rw [hk] at hle
      have hnat := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle)
      have hp_len : p.length = n + 1 := rfl; omega

/-- A preorder of finite Krull dimension satisfies both `WellFoundedLT` and `WellFoundedGT`. -/
theorem Order.wellFoundedLT_and_wellFoundedGT_of_krullDim_ne_top
    {α : Type*} [Preorder α] (h : Order.krullDim α ≠ ⊤) : WellFoundedLT α ∧ WellFoundedGT α :=
  ⟨wellFoundedLT_of_krullDim_ne_top h,
    @wellFoundedLT_of_krullDim_ne_top αᵒᵈ _ (by rwa [Order.krullDim_orderDual])⟩

/-- Transposition-symmetry is inherited by closed intervals `Set.Icc p q`. -/
theorem isTranspositionSymmetric_Icc {L : Type*} [CompleteLattice L]
    (hL : IsTranspositionSymmetric L) {p q : L} [Fact (p ≤ q)] :
    IsTranspositionSymmetric (Set.Icc p q) := by
  have hM : ∀ a b : Set.Icc p q, IsModularPair a b ↔ IsModularPair (a : L) (b : L) := fun a b ↦
    ⟨fun h c hcb ↦ by
      have hstep := congrArg Subtype.val
        (h ⟨c ⊔ p, le_sup_right, sup_le (hcb.trans b.2.2) Fact.out⟩ (sup_le hcb b.2.1))
      change (c ⊔ p ⊔ a.1) ⊓ b.1 = (c ⊔ p) ⊔ (a.1 ⊓ b.1) at hstep
      rwa [sup_assoc, sup_eq_right.mpr a.2.1, sup_assoc, sup_eq_right.mpr (le_inf a.2.1 b.2.1)]
        at hstep, fun h c hcb ↦ Subtype.ext (h c.1 hcb)⟩
  have hMs : ∀ a b : Set.Icc p q, IsDualModularPair a b ↔ IsDualModularPair (a : L) (b : L) :=
    fun a b ↦ ⟨fun h c hbc ↦ by
      have hstep := congrArg Subtype.val
        (h ⟨c ⊓ q, le_inf (b.2.1.trans hbc) Fact.out, inf_le_right⟩ (le_inf hbc b.2.2))
      change (c ⊓ q ⊓ a.1) ⊔ b.1 = (c ⊓ q) ⊓ (a.1 ⊔ b.1) at hstep
      rwa [inf_assoc, inf_eq_right.mpr a.2.2, inf_assoc, inf_eq_right.mpr (sup_le a.2.2 b.2.2)]
        at hstep, fun h c hbc ↦ Subtype.ext (h c.1 hbc)⟩
  intro a b
  rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
    bijective_transpositionMap_iff_isModularPair_and_isDualModularPair, hM, hMs, hM, hMs,
    ← bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
    ← bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
  exact hL a.1 b.1

/-- Transposition-symmetry is invariant under passing to the order dual `Lᵒᵈ`. -/
theorem isTranspositionSymmetric_orderDual {L : Type*} [CompleteLattice L]
    (hL : IsTranspositionSymmetric L) : IsTranspositionSymmetric Lᵒᵈ := by
  intro a b
  rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
    bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
  change (IsDualModularPair (OrderDual.ofDual b) (OrderDual.ofDual a) ∧
      IsModularPair (OrderDual.ofDual a) (OrderDual.ofDual b)) ↔
    (IsDualModularPair (OrderDual.ofDual a) (OrderDual.ofDual b) ∧
      IsModularPair (OrderDual.ofDual b) (OrderDual.ofDual a))
  rw [and_comm (a := IsDualModularPair (OrderDual.ofDual b) (OrderDual.ofDual a)),
    and_comm (a := IsDualModularPair (OrderDual.ofDual a) (OrderDual.ofDual b)),
    ← bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
    ← bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
  exact hL (OrderDual.ofDual b) (OrderDual.ofDual a)

/-- A complete lattice with ascending chain condition (`WellFoundedGT`) that is
transposition-symmetric is upper semimodular (`IsUpperModularLattice`). -/
theorem isUpperModularLattice_of_isTranspositionSymmetric {L : Type*} [CompleteLattice L]
    [WellFoundedGT L] (hL : IsTranspositionSymmetric L) : IsUpperModularLattice L := by
  refine ⟨fun {a b} hcov ↦ ?_⟩; by_contra hnot
  have hlt_b : b < a ⊔ b := lt_of_le_of_ne le_sup_right fun hba ↦
    hcov.ne (inf_eq_left.mpr (le_sup_left.trans (le_of_eq hba.symm)))
  have hnot_cov := hnot; rw [covBy_iff_lt_and_eq_or_eq] at hnot_cov; push Not at hnot_cov
  obtain ⟨w, hbw, hwt, hne1, hne2⟩ := hnot_cov hlt_b
  obtain ⟨B, ⟨hwB, hB_top⟩, hB_max⟩ := WellFounded.has_min (wellFounded_gt (α := L))
    {t : L | w ≤ t ∧ t < a ⊔ b} ⟨w, le_rfl, lt_of_le_of_ne hwt hne2⟩
  have hbB : b < B := (lt_of_le_of_ne hbw (Ne.symm hne1)).trans_le hwB
  have hBa_inf : B ⊓ a = a ⊓ b := by
    rcases hcov.eq_or_eq (le_inf (inf_le_right.trans hbB.le) inf_le_left) inf_le_right with h | h
    · exact h
    · exact absurd (sup_le ((le_of_eq h.symm).trans inf_le_left) hbB.le) hB_top.not_ge
  have haB_inf : a ⊓ B = a ⊓ b := by rw [inf_comm, hBa_inf]
  have haB_sup : a ⊔ B = a ⊔ b :=
    le_antisymm (sup_le le_sup_left hB_top.le) (sup_le le_sup_left (hbB.le.trans le_sup_right))
  have hB_cov : B ⋖ a ⊔ b := ⟨hB_top, fun c hBc hc_top ↦ hB_max c ⟨hwB.trans hBc.le, hc_top⟩ hBc⟩
  have hnot_Ba : ¬ Function.Bijective (sSupHom.transpositionMap B a) := by
    rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]; rintro ⟨hMaB, _⟩
    have hbad := hMaB b hbB.le
    rw [sup_comm b a, inf_eq_right.mpr hB_top.le, haB_inf, sup_eq_left.mpr inf_le_right] at hbad
    exact hbB.ne' hbad
  apply fun h ↦ hnot_Ba ((hL a B).mp h)
  rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
  refine ⟨fun c hca ↦ ?_, fun c hBc ↦ ?_⟩
  · rcases hcov.eq_or_eq (le_sup_right : a ⊓ b ≤ c ⊔ (a ⊓ b)) (sup_le hca inf_le_left) with h | h
    · have hcb : c ≤ b := (le_sup_left.trans (le_of_eq h)).trans inf_le_right
      rw [sup_eq_right.mpr (hcb.trans hbB.le), inf_comm B a, haB_inf,
        sup_eq_right.mpr (le_inf hca hcb)]
    · have hca' : c ⊔ B = a ⊔ b := le_antisymm (sup_le (hca.trans le_sup_left) hB_top.le) <| by
        have : c ⊔ (a ⊓ b) ⊔ B ≤ c ⊔ B :=
          sup_le (sup_le le_sup_left ((inf_le_right.trans hbB.le).trans le_sup_right)) le_sup_right
        rwa [h, haB_sup] at this
      rw [hca', inf_eq_right.mpr le_sup_left, inf_comm B a, haB_inf, h]
  · rcases hB_cov.eq_or_eq (le_inf hBc hB_top.le : B ≤ c ⊓ (a ⊔ b)) inf_le_right with h | h
    · rw [sup_eq_right.mpr ((inf_le_inf_left c le_sup_left).trans (le_of_eq h)), haB_sup, ← h]
    · rw [inf_eq_right.mpr ((le_sup_left.trans (le_of_eq h.symm)).trans inf_le_left), haB_sup, h]

/-- Dual version: a complete lattice with descending chain condition (`WellFoundedLT`) that is
transposition-symmetric is lower semimodular (`IsLowerModularLattice`). -/
theorem isLowerModularLattice_of_isTranspositionSymmetric {L : Type*} [CompleteLattice L]
    [WellFoundedLT L] (hL : IsTranspositionSymmetric L) : IsLowerModularLattice L :=
  have hup : IsUpperModularLattice Lᵒᵈ :=
    isUpperModularLattice_of_isTranspositionSymmetric (isTranspositionSymmetric_orderDual hL)
  ⟨fun hcov ↦ (hup.covBy_sup_of_inf_covBy hcov.toDual).ofDual⟩

private theorem covBy_cons {L : Type*} [PartialOrder L] (q : LTSeries L) (u : L)
    (hrel : u < q.head) (hcov_u : u ⋖ q.head)
    (hq_cov : ∀ i : Fin q.length, q i.castSucc ⋖ q i.succ) :
    ∀ i : Fin (q.cons u hrel).length,
      (q.cons u hrel) i.castSucc ⋖ (q.cons u hrel) i.succ := fun i ↦ by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hcast0 : (q.cons u hrel) i.castSucc = u := by
      have : i.castSucc = Fin.cast (by simp only [RelSeries.cons_length]; omega)
          (0 : Fin (1 + q.length + 1)) := Fin.ext hi0
      rw [this]; rfl
    have hsucc0 : (q.cons u hrel) i.succ = q 0 := by
      have hi_eq : i.succ = Fin.cast (by simp only [RelSeries.cons_length])
          (Fin.succ (0 : Fin (q.length + 1))) := Fin.ext (by simp [hi0])
      rw [hi_eq, RelSeries.cons_cast_succ]
    rw [hcast0, hsucc0]; exact hcov_u
  · have hjlt : i.1 - 1 < q.length := by
      have := i.2; simp only [RelSeries.cons_length] at this; omega
    let j : Fin q.length := ⟨i.1 - 1, hjlt⟩
    rw [show (q.cons u hrel) i.castSucc = q j.castSucc by
        rw [show i.castSucc = Fin.cast (by simp only [RelSeries.cons_length])
          (Fin.succ j.castSucc) from Fin.ext (by simp [j]; omega), RelSeries.cons_cast_succ],
      show (q.cons u hrel) i.succ = q j.succ by
        rw [show i.succ = Fin.cast (by simp only [RelSeries.cons_length])
          (Fin.succ j.succ) from Fin.ext (by simp [j]; omega), RelSeries.cons_cast_succ]]
    exact hq_cov j

private theorem exists_covBy_series {L : Type*} [PartialOrder L] [WellFoundedLT L] [WellFoundedGT L]
    {u v : L} (huv : u ≤ v) :
    ∃ q : LTSeries L,
      q.head = u ∧ q.last = v ∧ ∀ i : Fin q.length, q i.castSucc ⋖ q i.succ := by
  induction u using WellFoundedGT.induction with
  | ind u ihu =>
    by_cases huv_eq : u = v
    · subst huv_eq; exact ⟨RelSeries.singleton _ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨c, ⟨huc, hcv⟩, hc_min⟩ :=
        WellFounded.has_min (wellFounded_lt (α := L)) {z : L | u < z ∧ z ≤ v}
          ⟨v, lt_of_le_of_ne huv huv_eq, le_rfl⟩
      have hcov_c : u ⋖ c := ⟨huc, fun d hud hdc ↦ hc_min d ⟨hud, hdc.le.trans hcv⟩ hdc⟩
      obtain ⟨q, hq_head, hq_last, hq_cov⟩ := ihu c huc hcv
      exact ⟨q.cons u (by rw [hq_head]; exact huc), rfl,
        (RelSeries.last_cons _ _ _).trans hq_last,
        covBy_cons q u (by rw [hq_head]; exact huc) (hq_head ▸ hcov_c) hq_cov⟩

private theorem exists_unique_covBy_length {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] {x y : L} (hxy : x ≤ y) :
    ∃ n : ℕ, ∀ (p : LTSeries L),
      p.head = x → p.last = y → (∀ i : Fin p.length, p i.castSucc ⋖ p i.succ) → p.length = n := by
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    by_cases heq : x = y
    · subst heq; refine ⟨0, fun p hhead hlast _ ↦ ?_⟩
      by_contra hne
      have hlt : p.head < p.last := p.strictMono (Nat.pos_of_ne_zero hne)
      rw [hhead, hlast] at hlt; exact lt_irrefl x hlt
    · obtain ⟨a, ⟨hxa, hay⟩, ha_min⟩ :=
        WellFounded.has_min (wellFounded_lt (α := L)) {z : L | x < z ∧ z ≤ y}
          ⟨y, lt_of_le_of_ne hxy heq, le_rfl⟩
      have hcov_a : x ⋖ a := ⟨hxa, fun c hxc hca ↦ ha_min c ⟨hxc, hca.le.trans hay⟩ hca⟩
      obtain ⟨m, hm⟩ := ih a hxa hay
      refine ⟨m + 1, fun p hhead hlast hcovs ↦ ?_⟩
      have hpos : 0 < p.length := by
        by_contra h0
        have : p.head = p.last := by
          change p 0 = p (Fin.last p.length)
          congr 1; exact Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])
        rw [hhead, hlast] at this; exact heq this
      let b : L := p ⟨1, Nat.succ_lt_succ hpos⟩
      have hcov_b : x ⋖ b := hhead ▸ hcovs ⟨0, hpos⟩
      have hby : b ≤ y := hlast ▸ p.monotone (Fin.le_last _)
      let ptail : LTSeries L :=
        { length := p.length - 1
          toFun := fun i ↦ p ⟨i.1 + 1, by omega⟩
          step := fun i ↦ p.step ⟨i.1 + 1, by omega⟩ }
      have hptail_last : ptail.last = y := by
        rw [← hlast]; change p ⟨p.length - 1 + 1, _⟩ = p (Fin.last p.length)
        congr 1; exact Fin.ext (by simp [Fin.last]; omega)
      have hptail_cov : ∀ i : Fin ptail.length, ptail i.castSucc ⋖ ptail i.succ := fun i ↦
        hcovs ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.2⟩
      by_cases hab : a = b
      · subst hab; have hlen := hm ptail rfl hptail_last hptail_cov
        change p.length - 1 = m at hlen; omega
      · have hinf : a ⊓ b = x := by
          rcases hcov_a.eq_or_eq (le_inf hcov_a.le hcov_b.le) inf_le_left with h | h
          · exact h
          · exact absurd (hcov_b.eq_or_eq hcov_a.le ((le_of_eq h.symm).trans inf_le_right))
              (fun h' ↦ h'.elim (fun hx ↦ hcov_a.ne hx.symm) hab)
        have ha_sup : a ⋖ a ⊔ b := covBy_sup_of_inf_covBy_right (hinf.symm ▸ hcov_b)
        have hb_sup : b ⋖ a ⊔ b := covBy_sup_of_inf_covBy_left (hinf.symm ▸ hcov_a)
        obtain ⟨q, hq_head, hq_last, hq_cov⟩ := exists_covBy_series (sup_le hay hby)
        let qa : LTSeries L := q.cons a (by rw [hq_head]; exact ha_sup.lt)
        have hqa_len : qa.length = m := hm qa rfl
          ((RelSeries.last_cons _ _ _).trans hq_last) (covBy_cons q a _ (hq_head ▸ ha_sup) hq_cov)
        let qb : LTSeries L := q.cons b (by rw [hq_head]; exact hb_sup.lt)
        obtain ⟨mb, hmb⟩ := ih b hcov_b.lt hby
        have h1 : ptail.length = mb := hmb ptail rfl hptail_last hptail_cov
        have h2 : qb.length = mb := hmb qb rfl
          ((RelSeries.last_cons _ _ _).trans hq_last) (covBy_cons q b _ (hq_head ▸ hb_sup) hq_cov)
        have hqa_eq_qb : qa.length = qb.length := rfl
        change p.length - 1 = mb at h1; omega

private noncomputable def covLen {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] {x y : L} (hxy : x ≤ y) : ℕ :=
  (exists_unique_covBy_length hxy).choose

private theorem covLen_eq_of_series {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L]
    {x y : L} (hxy : x ≤ y) (p : LTSeries L) (hhead : p.head = x) (hlast : p.last = y)
    (hcov : ∀ i : Fin p.length, p i.castSucc ⋖ p i.succ) : p.length = covLen hxy :=
  (exists_unique_covBy_length hxy).choose_spec p hhead hlast hcov

private theorem covLen_congr {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L]
    {x₁ y₁ x₂ y₂ : L} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    covLen h₁ = covLen h₂ := by subst hx; subst hy; rfl

private theorem covLen_eq_zero_of_eq {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] {x y : L} (h : x = y) :
    covLen (le_of_eq h) = 0 :=
  (covLen_eq_of_series (le_of_eq h) (RelSeries.singleton _ x) rfl h (fun i ↦ Fin.elim0 i)).symm

private theorem covLen_covBy {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] {x y : L} (hcov : x ⋖ y) :
    covLen hcov.le = 1 :=
  let s : LTSeries L := RelSeries.singleton _ y
  (covLen_eq_of_series hcov.le (s.cons x (show x < s.head from hcov.lt)) rfl
    (RelSeries.last_cons s x hcov.lt)
    (covBy_cons s x hcov.lt hcov (fun i ↦ Fin.elim0 i))).symm

private theorem covLen_pos_of_lt {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] {x y : L} (h : x < y) :
    0 < covLen h.le := by
  obtain ⟨p, hp_head, hp_last, hp_cov⟩ := exists_covBy_series h.le
  rw [← covLen_eq_of_series h.le p hp_head hp_last hp_cov]
  by_contra h0
  have : p.head = p.last := by
    change p 0 = p (Fin.last p.length)
    congr 1; exact Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])
  rw [hp_head, hp_last] at this; exact h.ne this

private theorem covLen_add {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L]
    {x y z : L} (hxy : x ≤ y) (hyz : y ≤ z) : covLen hxy + covLen hyz = covLen (hxy.trans hyz) := by
  obtain ⟨p, hp_head, hp_last, hp_cov⟩ := exists_covBy_series hxy
  obtain ⟨q, hq_head, hq_last, hq_cov⟩ := exists_covBy_series hyz
  let pq : LTSeries L := p.smash q (hp_last.trans hq_head.symm)
  have hpq_cov : ∀ i : Fin pq.length, pq i.castSucc ⋖ pq i.succ := fun i ↦ by
    by_cases hi : i.1 < p.length
    · let j : Fin p.length := ⟨i.1, hi⟩
      rw [show i.castSucc = (j.castAdd q.length).castSucc from Fin.ext rfl,
        show i.succ = (j.castAdd q.length).succ from Fin.ext rfl,
        RelSeries.smash_castAdd, RelSeries.smash_succ_castAdd]; exact hp_cov j
    · have hij : i.1 - p.length < q.length := by
        have hpq_len : pq.length = p.length + q.length := rfl; have := i.2; omega
      let j : Fin q.length := ⟨i.1 - p.length, hij⟩
      rw [show i.castSucc = (j.natAdd p.length).castSucc from
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_natAdd, j]; omega),
        show i.succ = (j.natAdd p.length).succ from
          Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd, j]; omega),
        RelSeries.smash_natAdd, RelSeries.smash_succ_natAdd]; exact hq_cov j
  rw [← covLen_eq_of_series hxy p hp_head hp_last hp_cov,
    ← covLen_eq_of_series hyz q hq_head hq_last hq_cov,
    ← covLen_eq_of_series (hxy.trans hyz) pq ((RelSeries.head_smash _).trans hp_head)
      ((RelSeries.last_smash _).trans hq_last) hpq_cov]; rfl

private theorem covLen_sup_le_covLen_inf {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] (a b : L) :
    covLen (le_sup_left : a ≤ a ⊔ b) ≤ covLen (inf_le_right : a ⊓ b ≤ b) := by
  suffices ∀ n : ℕ, ∀ a b : L, covLen (inf_le_right : a ⊓ b ≤ b) ≤ n →
      covLen (le_sup_left : a ≤ a ⊔ b) ≤ covLen (inf_le_right : a ⊓ b ≤ b) from this _ a b le_rfl
  intro n; induction n with
  | zero =>
    intro a b h0
    have hab : a ⊓ b = b := by
      by_contra hne; have := covLen_pos_of_lt (lt_of_le_of_ne inf_le_right hne); omega
    have := covLen_eq_zero_of_eq (sup_eq_left.mpr (hab ▸ inf_le_left)).symm; omega
  | succ k ih =>
    intro a b hle
    by_cases h0 : covLen (inf_le_right : a ⊓ b ≤ b) = 0
    · have hab : a ⊓ b = b := by
        by_contra hne; have := covLen_pos_of_lt (lt_of_le_of_ne inf_le_right hne); omega
      have := covLen_eq_zero_of_eq (sup_eq_left.mpr (hab ▸ inf_le_left)).symm; omega
    · obtain ⟨c, ⟨hbc, hcb⟩, hc_min⟩ := WellFounded.has_min (wellFounded_lt (α := L))
        {z : L | a ⊓ b < z ∧ z ≤ b} ⟨b, lt_of_le_of_ne inf_le_right fun heq ↦
          h0 (covLen_eq_zero_of_eq heq), le_rfl⟩
      have hcov_c : a ⊓ b ⋖ c := ⟨hbc, fun e hbe hec ↦ hc_min e ⟨hbe, hec.le.trans hcb⟩ hec⟩
      have hcov_ac : a ⋖ a ⊔ c := covBy_sup_of_inf_covBy_right
        ((le_antisymm (inf_le_inf_left a hcb) (le_inf inf_le_left hcov_c.le)).symm ▸ hcov_c)
      have hsup_eq : (a ⊔ c) ⊔ b = a ⊔ b := by rw [sup_assoc, sup_eq_right.mpr hcb]
      have hle_ac : a ⊔ c ≤ a ⊔ b := sup_le le_sup_left (hcb.trans le_sup_right)
      have h1 := covLen_add hcov_ac.le hle_ac; have h2 := covLen_add hcov_c.le hcb
      have h3 := covLen_add (le_inf le_sup_right hcb : c ≤ (a ⊔ c) ⊓ b) inf_le_right
      have hd1 := covLen_covBy hcov_ac; have hd2 := covLen_covBy hcov_c
      have hih := ih (a ⊔ c) b (by omega)
      have hcast := covLen_congr hle_ac (le_sup_left : a ⊔ c ≤ (a ⊔ c) ⊔ b) rfl hsup_eq.symm; omega

/-- In a lattice with `WellFoundedLT`, `WellFoundedGT`, `IsUpperModularLattice`, and
`IsLowerModularLattice`, every interval satisfies the Jordan–Dedekind length equality
`d(a, a ⊔ b) = d(a ⊓ b, b)`, so `L` is modular (Birkhoff, Chapter II Theorem 16). -/
theorem isModularLattice_of_isUpperModular_of_isLowerModular {L : Type*} [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsUpperModularLattice L] [IsLowerModularLattice L] :
    IsModularLattice L := by
  have hwf_lt_dual : WellFoundedLT Lᵒᵈ := wellFounded_gt (α := L)
  have hwf_gt_dual : WellFoundedGT Lᵒᵈ := wellFounded_lt (α := L)
  have hcov_dual : ∀ {x y : L} (hxy : x ≤ y), @covLen Lᵒᵈ _ hwf_lt_dual hwf_gt_dual inferInstance
      (OrderDual.toDual y) (OrderDual.toDual x) (OrderDual.toDual_le_toDual.mpr hxy) =
      covLen hxy := fun {x y} hxy ↦ by
    obtain ⟨p, hp_head, hp_last, hp_cov⟩ := exists_covBy_series hxy
    let prev : LTSeries Lᵒᵈ :=
      { length := p.length, toFun := fun i ↦ OrderDual.toDual (p i.rev)
        step := fun i ↦ by
          have hstep := p.step ⟨p.length - (i.1 + 1), by omega⟩
          rw [show (⟨p.length - (i.1 + 1), by omega⟩ : Fin p.length).castSucc = i.succ.rev from
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]; omega),
            show (⟨p.length - (i.1 + 1), by omega⟩ : Fin p.length).succ = i.castSucc.rev from
              Fin.ext (by simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega)]
            at hstep
          exact hstep }
    have hrev_cov : ∀ i : Fin prev.length, prev i.castSucc ⋖ prev i.succ := fun i ↦ by
      have hi : i.1 + 1 ≤ p.length := i.2
      have hstep := hp_cov ⟨p.length - (i.1 + 1), by omega⟩
      rw [show (⟨p.length - (i.1 + 1), by omega⟩ : Fin p.length).castSucc = i.succ.rev from
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]; omega),
        show (⟨p.length - (i.1 + 1), by omega⟩ : Fin p.length).succ = i.castSucc.rev from
          Fin.ext (by simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega)] at hstep
      exact hstep.toDual
    rw [← @covLen_eq_of_series Lᵒᵈ _ hwf_lt_dual hwf_gt_dual inferInstance _ _ _ prev
        (by change OrderDual.toDual (p (Fin.rev 0)) = _; rw [Fin.rev_zero, ← hp_last]; rfl)
        (by change OrderDual.toDual (p (Fin.rev (Fin.last p.length))) = _
            rw [Fin.rev_last, ← hp_head]; rfl) hrev_cov,
      ← covLen_eq_of_series hxy p hp_head hp_last hp_cov]
  rw [isModularLattice_iff_not_exists_pentagon]; rintro ⟨u, w, v, huw, hsup, hinf⟩
  have hu_le := covLen_sup_le_covLen_inf u v
  have hw_ge : covLen (inf_le_right : w ⊓ v ≤ v) ≤ covLen (le_sup_left : w ≤ w ⊔ v) := by
    have hdual := @covLen_sup_le_covLen_inf Lᵒᵈ _ hwf_lt_dual hwf_gt_dual inferInstance
      (OrderDual.toDual v) (OrderDual.toDual w)
    have h1 := (hcov_dual (inf_le_right : w ⊓ v ≤ v)).symm.trans
      (@covLen_congr Lᵒᵈ _ hwf_lt_dual hwf_gt_dual inferInstance _ _ _ _
        (OrderDual.toDual_le_toDual.mpr (inf_le_right : w ⊓ v ≤ v))
        (le_sup_left : OrderDual.toDual v ≤ OrderDual.toDual v ⊔ OrderDual.toDual w) rfl
        (by change OrderDual.toDual (w ⊓ v) = OrderDual.toDual (v ⊓ w); rw [inf_comm]))
    have h2 := (hcov_dual (le_sup_left : w ≤ w ⊔ v)).symm.trans
      (@covLen_congr Lᵒᵈ _ hwf_lt_dual hwf_gt_dual inferInstance _ _ _ _
        (OrderDual.toDual_le_toDual.mpr (le_sup_left : w ≤ w ⊔ v))
        (inf_le_right : OrderDual.toDual v ⊓ OrderDual.toDual w ≤ OrderDual.toDual w)
        (by change OrderDual.toDual (w ⊔ v) = OrderDual.toDual (v ⊔ w); rw [sup_comm]) rfl)
    omega
  have hadd := covLen_add huw.le (le_sup_left : w ≤ w ⊔ v)
  have h1 := covLen_congr (huw.le.trans (le_sup_left : w ≤ w ⊔ v))
    (le_sup_left : u ≤ u ⊔ v) rfl hsup.symm
  have h2 := covLen_congr (inf_le_right : u ⊓ v ≤ v) (inf_le_right : w ⊓ v ≤ v) hinf rfl
  have hpos := covLen_pos_of_lt huw; omega

/-- **Proposition (`\label{P:FiniteLength}`)**: Every complete lattice with ascending and
descending chain conditions (`WellFoundedLT` and `WellFoundedGT`) that is transposition-symmetric
is modular. -/
theorem isModularLattice_of_isTranspositionSymmetric {L : Type*} [CompleteLattice L]
    [WellFoundedLT L] [WellFoundedGT L] (hL : IsTranspositionSymmetric L) : IsModularLattice L := by
  have _ : IsUpperModularLattice L := isUpperModularLattice_of_isTranspositionSymmetric hL
  have _ : IsLowerModularLattice L := isLowerModularLattice_of_isTranspositionSymmetric hL
  exact isModularLattice_of_isUpperModular_of_isLowerModular

/-- Corollary of `\label{P:FiniteLength}`: every complete lattice of finite Krull dimension that is
transposition-symmetric is modular. -/
theorem isModularLattice_of_krullDim_ne_top_of_isTranspositionSymmetric {L : Type*}
    [CompleteLattice L] (hfin : Order.krullDim L ≠ ⊤) (hL : IsTranspositionSymmetric L) :
    IsModularLattice L := by
  obtain ⟨_, _⟩ := Order.wellFoundedLT_and_wellFoundedGT_of_krullDim_ne_top hfin
  exact isModularLattice_of_isTranspositionSymmetric hL

end FiniteLength

end Papers.arxiv_2609_06428
