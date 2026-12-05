module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Andrea Montoli,
   "Algebraic exponentiation and action representability for V-groups", arXiv:2602.09241,
   https://arxiv.org/abs/2602.09241v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Enriched.EnrichedCat
public import TauCeti.CategoryTheory.Enriched.TensorProduct

/-!
# Quantales, $V$-Categories, and $V$-Groups

This module formalizes Section 3 (and the shifting-invariance observation of Section 5) of
Clementino--Montoli (*Algebraic exponentiation and action representability for $V$-groups*,
`arXiv:2602.09241v1`), building on Mathlib's `IsQuantale`, `EnrichedCategory`, `EnrichedFunctor`,
`EnrichedCat`, and `MultiplicativeLattice.IsIntegral` / `MultiplicativeLattice.OfFrame`.

## Main declarations

- `Papers.arxiv_2602_09241.QuantaleMonoidal`: scoped symmetric monoidal category, `PUnit`
  enrichment, and complete limit instances on a commutative unital quantale `(V, *, 1)`.
- `Papers.arxiv_2602_09241.IsCartesianQuantale`,
  `Papers.arxiv_2602_09241.isCartesianQuantale_of_idempotent`: cartesian quantales and
  characterization via idempotency of `*` when `1 = ⊤` (Lemma `lem:idpt`).
- `Papers.arxiv_2602_09241.IsVGroup`, `Papers.arxiv_2602_09241.IsRightVGroup`,
  `Papers.arxiv_2602_09241.VGroupCat`: $V$-groups, right $V$-groups, the category `VGrp`,
  shifting invariance, inversion duality `(x⁻¹ ⟶[V] y⁻¹) = (y ⟶[V] x)`, and idempotent/symmetric
  $V$-groups.
- `Papers.arxiv_2602_09241.LawvereQuantale`: Lawvere quantale $P_+ = ([0, \infty], \ge, +, 0)$,
  together with nontrivial examples of $V$-groups for $V = \mathbf{2}$ (`OfFrame Bool`),
  $V = P_+$ (`LawvereQuantale`), and $V = P_{\max}$ (`OfFrame ℝ≥0∞ᵒᵈ`).

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 3 (`\label{lem:idpt}`, Examples 1–3, idempotent $V$-groups)
  and Section 5 (right $V$-groups and shifting invariance).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MonoidalCategory MultiplicativeLattice

section QuantaleMonoidalCategory

namespace QuantaleMonoidal

universe w

section QuantaleMonoidalInstances

variable (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- View a commutative unital quantale `V` as a monoidal preorder category with tensor `(*)` and
unit `1`. -/
@[instance_reducible]
scoped instance instMonoidalCategory : MonoidalCategory V where
  tensorObj u v := u * v
  whiskerLeft u _ _ f := homOfLE (mul_le_mul_right f.le u)
  whiskerRight f v := homOfLE (mul_le_mul_left f.le v)
  tensorHom f g := homOfLE (mul_le_mul' f.le g.le)
  tensorUnit := 1
  associator u v w :=
    { hom := homOfLE (le_of_eq (mul_assoc u v w))
      inv := homOfLE (le_of_eq (mul_assoc u v w).symm)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  leftUnitor u :=
    { hom := homOfLE (le_of_eq (one_mul u))
      inv := homOfLE (le_of_eq (one_mul u).symm)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  rightUnitor u :=
    { hom := homOfLE (le_of_eq (mul_one u))
      inv := homOfLE (le_of_eq (mul_one u).symm)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- View a commutative unital quantale `V` as a symmetric monoidal category. -/
@[instance_reducible]
scoped instance instSymmetricCategory : SymmetricCategory V where
  braiding u v :=
    { hom := homOfLE (le_of_eq (mul_comm u v))
      inv := homOfLE (le_of_eq (mul_comm v u))
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  braiding_naturality_left := fun {_ _} _ _ ↦ Subsingleton.elim _ _
  braiding_naturality_right := fun _ {_ _} _ ↦ Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

/-- Canonical one-object `V`-category `(1, κ)` on `PUnit`. -/
@[instance_reducible]
scoped instance instEnrichedCategoryPUnit : EnrichedCategory V PUnit where
  Hom _ _ := (1 : V)
  id _ := homOfLE le_rfl
  comp _ _ _ := homOfLE (le_of_eq (mul_one (1 : V)))
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

end QuantaleMonoidalInstances

@[scoped simp]
lemma tensorObj_eq_mul {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] (u v : V) :
    u ⊗ v = u * v := rfl

@[scoped simp]
lemma tensorUnit_eq_one {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] :
    (𝟙_ V : V) = 1 := rfl

/-- Any complete lattice has all limits of shape `J` via `sInf (Set.range F.obj)`. -/
scoped instance instHasLimitsOfShape {L : Type w} [CompleteLattice L] {J : Type*} [Category* J] :
    HasLimitsOfShape J L where
  has_limit F := ⟨⟨Preorder.limitConeOfIsGLB F (isGLB_sInf (Set.range F.obj))⟩⟩

/-- Any complete lattice has all finite limits. -/
scoped instance instHasFiniteLimits {L : Type w} [CompleteLattice L] : HasFiniteLimits L where
  out _ _ _ := inferInstance

end QuantaleMonoidal

end QuantaleMonoidalCategory

section CartesianQuantales

/-- A commutative unital quantale `V` is *cartesian* if it is integral (`1 = ⊤`) and its tensor
product coincides with binary meet `⊓`. -/
class IsCartesianQuantale (V : Type*) [CommMonoid V] [CompleteLattice V] : Prop
    extends IsIntegral V where
  /-- The tensor product equals binary meet. -/
  mul_eq_inf : ∀ u v : V, u * v = u ⊓ v

@[simp, grind =]
lemma isCartesianQuantale_iff (V : Type*) [CommMonoid V] [CompleteLattice V] :
    IsCartesianQuantale V ↔ IsIntegral V ∧ ∀ u v : V, u * v = u ⊓ v :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.mul_eq_inf⟩, fun ⟨_, h₂⟩ ↦ ⟨h₂⟩⟩

lemma IsCartesianQuantale.mul_idem {V : Type*} [CommMonoid V] [CompleteLattice V]
    [IsCartesianQuantale V] (u : V) : u * u = u := by
  rw [IsCartesianQuantale.mul_eq_inf, inf_idem]

/-- Every cartesian quantale is a frame (finite meets distribute over arbitrary joins). -/
@[expose, instance_reducible]
def IsCartesianQuantale.toFrame (V : Type*) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [IsCartesianQuantale V] : Order.Frame V :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf a s := by
        rw [← IsCartesianQuantale.mul_eq_inf, mul_sSup_distrib]
        exact iSup₂_le fun y hy ↦
          le_iSup₂_of_le y hy (le_of_eq (IsCartesianQuantale.mul_eq_inf a y)) }

/-- In an integral quantale with idempotent tensor, `u ≤ v` holds iff `u * v = u`. -/
lemma le_iff_mul_eq_left_of_idempotent {V : Type*} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsIntegral V] (hidem : ∀ u : V, u * u = u) (u v : V) :
    u ≤ v ↔ u * v = u := by
  constructor
  · intro huv
    exact le_antisymm (mul_le_left u v) (by simpa [hidem u] using mul_le_mul_left' huv u)
  · intro huv
    rw [← huv]
    exact mul_le_right u v

/-- If `V` is a commutative unital quantale with an idempotent tensor whose unit `1` equals `⊤`,
then `V` is cartesian. -/
theorem isCartesianQuantale_of_idempotent {V : Type*} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsIntegral V] (hidem : ∀ u : V, u * u = u) :
    IsCartesianQuantale V where
  mul_eq_inf u v := by
    apply le_antisymm (mul_le_inf u v)
    rw [le_iff_mul_eq_left_of_idempotent hidem (u ⊓ v) (u * v), ← mul_assoc,
      (le_iff_mul_eq_left_of_idempotent hidem (u ⊓ v) u).mp inf_le_left,
      (le_iff_mul_eq_left_of_idempotent hidem (u ⊓ v) v).mp inf_le_right]

/-- A commutative integral quantale is cartesian iff its tensor product is idempotent. -/
theorem isCartesianQuantale_iff_idempotent (V : Type*) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsIntegral V] :
    IsCartesianQuantale V ↔ ∀ u : V, u * u = u :=
  ⟨fun h u ↦ @IsCartesianQuantale.mul_idem V _ _ h u, isCartesianQuantale_of_idempotent⟩

/-- Every frame viewed as `OfFrame L` is a cartesian quantale. -/
lemma ofFrame_isCartesianQuantale (L : Type*) [Order.Frame L] :
    IsCartesianQuantale (OfFrame L) where
  mul_eq_inf := OfFrame.mul_eq_inf

/-- Every frame viewed as `OfFrame L` is a cartesian quantale. -/
instance instIsCartesianQuantaleOfFrame (L : Type*) [Order.Frame L] :
    IsCartesianQuantale (OfFrame L) :=
  ofFrame_isCartesianQuantale L

end CartesianQuantales

section VCategories

open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u v

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Reflexivity `(R)` of a `V`-category `(X, a)`: `1 ≤ a x x`. -/
lemma eHom_refl {X : Type u} [EnrichedCategory V X] (x : X) : (1 : V) ≤ (x ⟶[V] x) :=
  (eId V x).le

/-- Transitivity `(T)` of a `V`-category `(X, a)`: `a x y * a y z ≤ a x z`. -/
lemma eHom_trans {X : Type u} [EnrichedCategory V X] (x y z : X) :
    (x ⟶[V] y) * (y ⟶[V] z) ≤ (x ⟶[V] z) :=
  (eComp V x y z).le

/-- Construct a `V`-category (`EnrichedCategory V X`) from a `V`-relation satisfying reflexivity
`(R)` and transitivity `(T)`. -/
@[expose, instance_reducible]
def enrichedCategoryOfQuantaleRel {X : Type u} (a : X → X → V)
    (hrefl : ∀ x : X, (1 : V) ≤ a x x)
    (htrans : ∀ x y z : X, a x y * a y z ≤ a x z) :
    EnrichedCategory V X where
  Hom := a
  id x := homOfLE (hrefl x)
  comp x y z := homOfLE (htrans x y z)
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- `V`-functoriality condition for a map between `V`-categories. -/
lemma eFunctor_map_le {X : Type u} {Y : Type v} [EnrichedCategory V X] [EnrichedCategory V Y]
    (F : EnrichedFunctor V X Y) (x x' : X) :
    (x ⟶[V] x') ≤ (F.obj x ⟶[V] F.obj x') :=
  (F.map x x').le

/-- Construct a `V`-functor `EnrichedFunctor V X Y` from a map `f : X → Y` satisfying
`a(x, x') ≤ b(f x, f x')`. -/
@[expose]
def enrichedFunctorMk {X : Type u} {Y : Type v} [EnrichedCategory V X] [EnrichedCategory V Y]
    (f : X → Y) (hmap : ∀ x x' : X, (x ⟶[V] x') ≤ (f x ⟶[V] f x')) :
    EnrichedFunctor V X Y where
  obj := f
  map x x' := homOfLE (hmap x x')
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

/-- Formula for hom-objects in the tensor product `V`-category `(X, a) ⊗ (Y, b)`. -/
lemma tensor_eHom_eq {X : Type u} {Y : Type v} [EnrichedCategory V X] [EnrichedCategory V Y]
    (p q : X × Y) :
    let _ := TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := Y)
    (p ⟶[V] q) = (p.1 ⟶[V] q.1) * (p.2 ⟶[V] q.2) :=
  rfl

/-- Every map from `(1, κ)` into any `V`-category `(X, a)` is a `V`-functor. -/
@[expose]
def punitEnrichedFunctor {X : Type u} [EnrichedCategory V X] (f : PUnit → X) :
    EnrichedFunctor V PUnit X :=
  enrichedFunctorMk f fun x y ↦ by
    cases x
    cases y
    exact eHom_refl (V := V) (f PUnit.unit)

end VCategories

section VGroups

open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u v

/-- A $V$-group is a group `X` equipped with a $V$-category structure such that group
multiplication `X × X → X` is a $V$-functor from the tensor $V$-category `X ⊗ X` to `X`. -/
class IsVGroup (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [Group X] [EnrichedCategory V X] : Prop where
  /-- Multiplication is a `V`-functor `X ⊗ X → X`. -/
  mul_functor : ∀ x₁ x₂ y₁ y₂ : X, (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ ((x₁ * y₁) ⟶[V] (x₂ * y₂))

@[simp, grind =]
lemma isVGroup_iff (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [Group X] [EnrichedCategory V X] :
    IsVGroup V X ↔
      ∀ x₁ x₂ y₁ y₂ : X, (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ ((x₁ * y₁) ⟶[V] (x₂ * y₂)) :=
  ⟨fun h ↦ h.mul_functor, fun h ↦ ⟨h⟩⟩

/-- A *right $V$-group* is a group `X` with a $V$-category structure such that right
translation `x ↦ x * z` is a `V`-functor for every `z : X`. -/
class IsRightVGroup (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [Group X] [EnrichedCategory V X] : Prop where
  /-- Right translation is a `V`-functor for every `z : X`. -/
  right_mul_functor : ∀ z x x' : X, (x ⟶[V] x') ≤ ((x * z) ⟶[V] (x' * z))

@[simp, grind =]
lemma isRightVGroup_iff (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [Group X] [EnrichedCategory V X] :
    IsRightVGroup V X ↔ ∀ z x x' : X, (x ⟶[V] x') ≤ ((x * z) ⟶[V] (x' * z)) :=
  ⟨fun h ↦ h.right_mul_functor, fun h ↦ ⟨h⟩⟩

section VGroupProperties

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Multiplication in a `V`-group bundled as a `V`-functor `(X, a) ⊗ (X, a) → (X, a)`. -/
@[expose]
def IsVGroup.mulEnrichedFunctor {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X] :
    let _ := TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := X)
    EnrichedFunctor V (X × X) X :=
  let _ := TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := X)
  enrichedFunctorMk (fun p : X × X ↦ p.1 * p.2) fun p q ↦ IsVGroup.mul_functor p.1 q.1 p.2 q.2

/-- The unit element `1 : PUnit → X` as a `V`-functor `(1, κ) → (X, a)`. -/
@[expose]
def IsVGroup.oneEnrichedFunctor {X : Type u} [Group X] [EnrichedCategory V X] :
    EnrichedFunctor V PUnit X :=
  punitEnrichedFunctor (fun _ ↦ (1 : X))

lemma IsVGroup.left_mul_le {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (g x x' : X) : (x ⟶[V] x') ≤ ((g * x) ⟶[V] (g * x')) := by
  calc (x ⟶[V] x') = 1 * (x ⟶[V] x') := (one_mul _).symm
    _ ≤ (g ⟶[V] g) * (x ⟶[V] x') := mul_le_mul_right' (eHom_refl g) _
    _ ≤ ((g * x) ⟶[V] (g * x')) := IsVGroup.mul_functor g g x x'

lemma IsVGroup.right_mul_le {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (g x x' : X) : (x ⟶[V] x') ≤ ((x * g) ⟶[V] (x' * g)) := by
  calc (x ⟶[V] x') = (x ⟶[V] x') * 1 := (mul_one _).symm
    _ ≤ (x ⟶[V] x') * (g ⟶[V] g) := mul_le_mul_left' (eHom_refl g) _
    _ ≤ ((x * g) ⟶[V] (x' * g)) := IsVGroup.mul_functor x x' g g

/-- Every `V`-group is a right `V`-group. -/
instance IsVGroup.instIsRightVGroup {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X] :
    IsRightVGroup V X :=
  ⟨IsVGroup.right_mul_le⟩

lemma IsVGroup.toIsRightVGroup {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X] :
    IsRightVGroup V X :=
  inferInstance

/-- Right shifting invariance in any right `V`-group (and hence in any `V`-group). -/
lemma IsRightVGroup.right_mul_eq {X : Type u} [Group X] [EnrichedCategory V X]
    [IsRightVGroup V X] (z x x' : X) : ((x * z) ⟶[V] (x' * z)) = (x ⟶[V] x') :=
  le_antisymm
    (by simpa [mul_assoc] using IsRightVGroup.right_mul_functor z⁻¹ (x * z) (x' * z))
    (IsRightVGroup.right_mul_functor z x x')

/-- Left shifting invariance in any `V`-group. -/
lemma IsVGroup.left_mul_eq {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (g x x' : X) : ((g * x) ⟶[V] (g * x')) = (x ⟶[V] x') :=
  le_antisymm
    (by simpa [mul_assoc] using IsVGroup.left_mul_le g⁻¹ (g * x) (g * x'))
    (IsVGroup.left_mul_le g x x')

/-- Right shifting invariance in any `V`-group. -/
lemma IsVGroup.right_mul_eq {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (g x x' : X) : ((x * g) ⟶[V] (x' * g)) = (x ⟶[V] x') :=
  @IsRightVGroup.right_mul_eq V _ _ _ X _ _ IsVGroup.toIsRightVGroup g x x'

/-- Combined left and right shifting invariance in any `V`-group. -/
theorem IsVGroup.shifting_invariance {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (g x x' : X) :
    ((x * g) ⟶[V] (x' * g)) = (x ⟶[V] x') ∧ ((g * x) ⟶[V] (g * x')) = (x ⟶[V] x') :=
  ⟨IsVGroup.right_mul_eq g x x', IsVGroup.left_mul_eq g x x'⟩

/-- A group `X` equipped with a `V`-category structure is a `V`-group iff its hom-values are
both right- and left-shift invariant (`VGp_SLacc_submitted.tex`, Section 5, L358--360). -/
theorem isVGroup_iff_shifting_invariance {X : Type u} [Group X] [EnrichedCategory V X] :
    IsVGroup V X ↔
      (∀ g x x' : X, ((x * g) ⟶[V] (x' * g)) = (x ⟶[V] x')) ∧
      (∀ g x x' : X, ((g * x) ⟶[V] (g * x')) = (x ⟶[V] x')) := by
  refine ⟨fun _ ↦ ⟨fun g x x' ↦ IsVGroup.right_mul_eq g x x',
    fun g x x' ↦ IsVGroup.left_mul_eq g x x'⟩, ?_⟩
  rintro ⟨hright, hleft⟩
  refine ⟨fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  calc (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂)
    _ = ((x₁ * y₁) ⟶[V] (x₂ * y₁)) * ((x₂ * y₁) ⟶[V] (x₂ * y₂)) := by
        rw [hright y₁ x₁ x₂, hleft x₂ y₁ y₂]
    _ ≤ ((x₁ * y₁) ⟶[V] (x₂ * y₂)) := eHom_trans (x₁ * y₁) (x₂ * y₁) (x₂ * y₂)

/-- Concrete non-abelian right $V$-group over `OfFrame Bool` on `Equiv.Perm (Fin 3)` (via
right cosets of the non-normal subgroup generated by `swap 0 1`) that satisfies right
shifting invariance (`IsRightVGroup`) yet fails left shifting invariance and is not a
$V$-group (`VGp_SLacc_submitted.tex`, Section 5, L358--361). -/
theorem exists_rightVGroup_not_isVGroup :
    ∃ (G : Type) (_ : Group G) (instEC : EnrichedCategory (OfFrame Bool) G),
      @IsRightVGroup (OfFrame Bool) _ _ _ G _ instEC ∧
        ¬ @IsVGroup (OfFrame Bool) _ _ _ G _ instEC ∧
        ∃ g x x' : G, instEC.Hom (g * x) (g * x') ≠ instEC.Hom x x' := by
  let a : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → OfFrame Bool :=
    fun x y ↦ if (y * x⁻¹) (2 : Fin 3) = 2 then (⊤ : OfFrame Bool) else ⊥
  let instEC : EnrichedCategory (OfFrame Bool) (Equiv.Perm (Fin 3)) :=
    enrichedCategoryOfQuantaleRel a
      (fun x ↦ by
        simp only [a, mul_inv_cancel, Equiv.Perm.one_apply, ↓reduceIte, one_eq_top, le_refl])
      (fun x y z ↦ by
        simp only [a]
        by_cases hxy : (y * x⁻¹) (2 : Fin 3) = 2 <;>
          by_cases hyz : (z * y⁻¹) (2 : Fin 3) = 2
        · have hxz : (z * x⁻¹) (2 : Fin 3) = 2 := by
            calc (z * x⁻¹) (2 : Fin 3) = ((z * y⁻¹) * (y * x⁻¹)) (2 : Fin 3) := by
                  simp [mul_assoc]
              _ = (z * y⁻¹) ((y * x⁻¹) (2 : Fin 3)) := rfl
              _ = (z * y⁻¹) (2 : Fin 3) := by rw [hxy]
              _ = 2 := hyz
          simp only [hxy, hyz, hxz, ↓reduceIte, top_mul, le_refl]
        · simp only [hxy, hyz, ↓reduceIte, OfFrame.mul_eq_inf, top_inf_eq, bot_le]
        · simp only [hxy, hyz, ↓reduceIte, OfFrame.mul_eq_inf, bot_inf_eq, bot_le]
        · simp only [hxy, hyz, ↓reduceIte, OfFrame.mul_eq_inf, bot_inf_eq, bot_le])
  have hright : @IsRightVGroup (OfFrame Bool) _ _ _ (Equiv.Perm (Fin 3)) _ instEC :=
    ⟨fun z x x' ↦ by
      change a x x' ≤ a (x * z) (x' * z)
      have hmul : (x' * z) * (x * z)⁻¹ = x' * x⁻¹ := by
        simp only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      simp only [a, hmul, le_refl]⟩
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let x : Equiv.Perm (Fin 3) := 1
  let x' : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hne : instEC.Hom (g * x) (g * x') ≠ instEC.Hom x x' := by
    change a (g * x) (g * x') ≠ a x x'
    have h1 : (x' * x⁻¹) (2 : Fin 3) = 2 := by decide
    have h2 : ((g * x') * (g * x)⁻¹) (2 : Fin 3) ≠ 2 := by decide
    simp only [a, h1, h2, ↓reduceIte]
    intro heq
    have hof := congrArg OfFrame.of heq
    rw [OfFrame.of_bot, OfFrame.of_top] at hof
    exact Bool.false_ne_true hof
  refine ⟨Equiv.Perm (Fin 3), inferInstance, instEC, hright, ?_, g, x, x', hne⟩
  intro hvg
  exact hne (@IsVGroup.left_mul_eq (OfFrame Bool) _ _ _ (Equiv.Perm (Fin 3)) _ instEC hvg g x x')

/-- Inversion reversal in any `V`-group: `a(x⁻¹, y⁻¹) = a(y, x)`. -/
@[simp]
lemma IsVGroup.inv_eHom_inv {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (x y : X) : (x⁻¹ ⟶[V] y⁻¹) = (y ⟶[V] x) := by
  calc (x⁻¹ ⟶[V] y⁻¹) = ((x * x⁻¹) ⟶[V] (x * y⁻¹)) := (IsVGroup.left_mul_eq x x⁻¹ y⁻¹).symm
    _ = (1 ⟶[V] (x * y⁻¹)) := by simp
    _ = ((1 * y) ⟶[V] ((x * y⁻¹) * y)) := (IsVGroup.right_mul_eq y 1 (x * y⁻¹)).symm
    _ = (y ⟶[V] x) := by simp

/-- Conjugation preserves the `V`-category hom-value in any `V`-group. -/
@[simp]
lemma IsVGroup.conj_eq {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (g x x' : X) : ((g * x * g⁻¹) ⟶[V] (g * x' * g⁻¹)) = (x ⟶[V] x') := by
  rw [IsVGroup.right_mul_eq, IsVGroup.left_mul_eq]

end VGroupProperties

/-- A `V`-category `(X, a)` is *idempotent* if `a(x, x') * a(x, x') = a(x, x')` for all `x, x'`. -/
def IsIdempotentVCat (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [EnrichedCategory V X] : Prop :=
  ∀ x x' : X, (x ⟶[V] x') * (x ⟶[V] x') = (x ⟶[V] x')

@[simp, grind =]
lemma isIdempotentVCat_iff (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [EnrichedCategory V X] :
    IsIdempotentVCat V X ↔ ∀ x x' : X, (x ⟶[V] x') * (x ⟶[V] x') = (x ⟶[V] x') :=
  Iff.rfl

/-- Over a cartesian quantale `V`, every `V`-category structure is idempotent. -/
lemma isIdempotentVCat_of_isCartesianQuantale {V : Type w} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsCartesianQuantale V] (X : Type u) [EnrichedCategory V X] :
    IsIdempotentVCat V X :=
  fun x x' ↦ IsCartesianQuantale.mul_idem (x ⟶[V] x')

/-- Every preordered `V`-category (where every hom takes value `⊥` or `⊤`) over an integral
quantale is idempotent. -/
lemma isIdempotentVCat_of_bot_or_top {V : Type w} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsIntegral V] (X : Type u) [EnrichedCategory V X]
    (hpre : ∀ x x' : X, (x ⟶[V] x') = ⊥ ∨ (x ⟶[V] x') = ⊤) :
    IsIdempotentVCat V X := by
  intro x x'
  rcases hpre x x' with h | h <;> simp [h]

/-- A `V`-category `(X, a)` is *symmetric* if `a(x, x') = a(x', x)` for all `x, x'`. -/
def IsSymmetricVCat (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [EnrichedCategory V X] : Prop :=
  ∀ x x' : X, (x ⟶[V] x') = (x' ⟶[V] x)

@[simp, grind =]
lemma isSymmetricVCat_iff (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [EnrichedCategory V X] :
    IsSymmetricVCat V X ↔ ∀ x x' : X, (x ⟶[V] x') = (x' ⟶[V] x) :=
  Iff.rfl

/-- In a symmetric `V`-group, inversion `x ↦ x⁻¹` is a `V`-functor. -/
@[expose]
def IsSymmetricVCat.invEnrichedFunctor {V : Type w} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {X : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (hsym : IsSymmetricVCat V X) : EnrichedFunctor V X X :=
  enrichedFunctorMk (fun x : X ↦ x⁻¹) fun x y ↦ by rw [IsVGroup.inv_eHom_inv, hsym y x]

end VGroups

section VGroupCategory

open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u

variable (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- The category `VGrp` of $V$-groups and $V$-homomorphisms over a commutative unital quantale
`V`. -/
structure VGroupCat : Type (max w (u + 1)) where
  /-- Construct a bundled `VGroupCat V` from a group with compatible `V`-category structure. -/
  mk ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying group structure on `carrier`. -/
  [grp : Group carrier]
  /-- The underlying `V`-category structure on `carrier`. -/
  [eCat : EnrichedCategory V carrier]
  /-- Compatibility of the group operation with the `V`-category structure. -/
  [vGrp : IsVGroup V carrier]

namespace VGroupCat

instance : CoeSort (VGroupCat.{w, u} V) (Type u) := ⟨VGroupCat.carrier⟩

section Instances

variable {V}

instance instGroup (X : VGroupCat.{w, u} V) : Group X := X.grp

instance instEnrichedCategory (X : VGroupCat.{w, u} V) : EnrichedCategory V X := X.eCat

instance instIsVGroup (X : VGroupCat.{w, u} V) : IsVGroup V X := X.vGrp

end Instances

/-- Bundle a group `X` equipped with compatible `V`-category and `IsVGroup V X` structures as an
object of `VGroupCat V`. -/
abbrev of (X : Type u) [Group X] [EnrichedCategory V X] [IsVGroup V X] : VGroupCat.{w, u} V :=
  ⟨X⟩

@[simp]
lemma coe_of (X : Type u) [Group X] [EnrichedCategory V X] [IsVGroup V X] :
    (of V X : Type u) = X := rfl

variable {V}

/-- A morphism of $V$-groups is a group homomorphism that is simultaneously a $V$-functor. -/
@[ext]
structure Hom (X Y : VGroupCat.{w, u} V) where
  /-- The underlying group homomorphism. -/
  toMonoidHom : X →* Y
  /-- `V`-functoriality: `(x ⟶[V] x') ≤ (toMonoidHom x ⟶[V] toMonoidHom x')`. -/
  map_le' : ∀ x x' : X, (x ⟶[V] x') ≤ (toMonoidHom x ⟶[V] toMonoidHom x')

variable (V) in
/-- Category structure on `VGroupCat V`. -/
instance instCategory : Category (VGroupCat.{w, u} V) where
  Hom := Hom
  id X := ⟨MonoidHom.id X, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g.toMonoidHom.comp f.toMonoidHom, fun x x' ↦
    (f.map_le' x x').trans (g.map_le' (f.toMonoidHom x) (f.toMonoidHom x'))⟩

instance {X Y : VGroupCat.{w, u} V} : FunLike (X ⟶ Y) X Y where
  coe f := f.toMonoidHom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

instance {X Y : VGroupCat.{w, u} V} : MonoidHomClass (X ⟶ Y) X Y where
  map_mul f := f.toMonoidHom.map_mul
  map_one f := f.toMonoidHom.map_one

@[simp]
lemma id_apply (X : VGroupCat.{w, u} V) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp]
lemma comp_apply {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

@[simp]
lemma toMonoidHom_id (X : VGroupCat.{w, u} V) : (𝟙 X : X ⟶ X).toMonoidHom = MonoidHom.id X :=
  rfl

@[simp]
lemma toMonoidHom_comp {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := rfl

/-- `V`-functoriality of a morphism in `VGroupCat V`. -/
lemma map_le {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) (x x' : X) :
    (x ⟶[V] x') ≤ (f x ⟶[V] f x') :=
  f.map_le' x x'

@[ext]
lemma hom_ext {X Y : VGroupCat.{w, u} V} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- View a morphism `f : X ⟶ Y` in `VGroupCat V` as an `EnrichedFunctor V X Y`. -/
@[expose]
def Hom.toEnrichedFunctor {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) : EnrichedFunctor V X Y :=
  enrichedFunctorMk f (map_le f)

/-- Construct a morphism in `VGroupCat V` between bundled objects `of V X` and `of V Y`. -/
@[expose, simps]
def ofHom {X Y : Type u} [Group X] [EnrichedCategory V X] [IsVGroup V X]
    [Group Y] [EnrichedCategory V Y] [IsVGroup V Y] (f : X →* Y)
    (hf : ∀ x x' : X, (x ⟶[V] x') ≤ (f x ⟶[V] f x')) : of V X ⟶ of V Y :=
  ⟨f, hf⟩

/-- Construct an isomorphism in `VGroupCat V` from a group isomorphism that preserves the `V`-hom
values in both directions. -/
@[expose, simps!]
def isoMk {X Y : VGroupCat.{w, u} V} (e : X ≃* Y)
    (hle : ∀ x x' : X, (x ⟶[V] x') ≤ (e x ⟶[V] e x'))
    (hleInv : ∀ x x' : X, (e x ⟶[V] e x') ≤ (x ⟶[V] x')) : X ≅ Y where
  hom := ⟨e.toMonoidHom, hle⟩
  inv := ⟨e.symm.toMonoidHom, fun y y' ↦ by
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.apply_symm_apply] using hleInv (e.symm y) (e.symm y')⟩
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun y ↦ e.apply_symm_apply y

/-- A morphism `f : X ⟶ Y` in `VGroupCat V` is an isomorphism iff it is bijective and reflects
the `V`-category structure `(f x ⟶[V] f x') ≤ (x ⟶[V] x')`. -/
theorem isIso_iff_bijective_and_reflects {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f ∧ ∀ x x' : X, (f x ⟶[V] f x') ≤ (x ⟶[V] x') := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    have hbij : Function.Bijective f :=
      ⟨Function.HasLeftInverse.injective ⟨g, fun x ↦ congrArg (fun k : X ⟶ X ↦ k x) hfg⟩,
       Function.HasRightInverse.surjective ⟨g, fun y ↦ congrArg (fun k : Y ⟶ Y ↦ k y) hgf⟩⟩
    refine ⟨hbij, fun x x' ↦ ?_⟩
    have hx : g (f x) = x := congrArg (fun k : X ⟶ X ↦ k x) hfg
    have hx' : g (f x') = x' := congrArg (fun k : X ⟶ X ↦ k x') hfg
    simpa [hx, hx'] using map_le g (f x) (f x')
  · rintro ⟨hbij, href⟩
    let e : X ≃* Y := MulEquiv.ofBijective f.toMonoidHom hbij
    let i := isoMk e (map_le f) href
    have heq : i.hom = f := hom_ext fun x ↦ MulEquiv.ofBijective_apply f.toMonoidHom hbij x
    rw [← heq]
    infer_instance

variable (V) in
/-- Forgetful functor `VGroupCat V ⥤ GrpCat` forgetting the `V`-category enrichment. -/
@[expose, simps]
def forgetToGrpCat : VGroupCat.{w, u} V ⥤ GrpCat.{u} where
  obj X := GrpCat.of X
  map f := GrpCat.ofHom f.toMonoidHom

variable (V) in
/-- Forgetful functor `VGroupCat V ⥤ EnrichedCat V` forgetting the group structure. -/
@[expose, simps]
def forgetToVCat : VGroupCat.{w, u} V ⥤ EnrichedCat.{w, w, u} V where
  obj X := EnrichedCat.of V X
  map f := f.toEnrichedFunctor

end VGroupCat

end VGroupCategory

section Section3Examples

open scoped ENNReal Papers.arxiv_2602_09241.QuantaleMonoidal

/-! ### Example 1: `V = 2` (`OfFrame Bool`), Preordered Groups -/

/-- Equip any group with a compatible preorder `(x₁ ≤ x₂) → (y₁ ≤ y₂) → (x₁ * y₁ ≤ x₂ * y₂)` as a
`VGroupCat V` over any integral quantale `V` by sending `x ≤ y` to `⊤` and otherwise `⊥`. -/
@[expose]
noncomputable def vGroupCatOfPreorderedGroupOver (V : Type*) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsIntegral V] (X : Type*) [Group X] [Preorder X]
    (hmul : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ * y₁ ≤ x₂ * y₂) :
    VGroupCat V :=
  let instDec := Classical.propDecidable
  let instEC : EnrichedCategory V X :=
    enrichedCategoryOfQuantaleRel (fun x y ↦ if x ≤ y then (⊤ : V) else ⊥)
      (fun x ↦ by rw [one_eq_top]; simp)
      (fun x y z ↦ by
        by_cases hxy : x ≤ y <;> by_cases hyz : y ≤ z <;> simp [hxy, hyz]
        simp [hxy.trans hyz])
  have instVG : IsVGroup V X := ⟨fun x₁ x₂ y₁ y₂ ↦ by
    change (if x₁ ≤ x₂ then (⊤ : V) else ⊥) * (if y₁ ≤ y₂ then (⊤ : V) else ⊥) ≤
      if x₁ * y₁ ≤ x₂ * y₂ then (⊤ : V) else ⊥
    by_cases hx : x₁ ≤ x₂ <;> by_cases hy : y₁ ≤ y₂ <;> simp [hx, hy]
    simp [hmul x₁ x₂ y₁ y₂ hx hy]⟩
  VGroupCat.of V X

lemma isIdempotentVCat_ofPreorderedGroupOver (V : Type*) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsIntegral V] (X : Type*) [Group X] [Preorder X]
    (hmul : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ * y₁ ≤ x₂ * y₂) :
    IsIdempotentVCat V (vGroupCatOfPreorderedGroupOver V X hmul) := by
  refine isIdempotentVCat_of_bot_or_top _ fun x y ↦ ?_
  have h : ∀ a b : X, @ite V (a ≤ b) (Classical.propDecidable (a ≤ b)) ⊤ ⊥ = ⊥ ∨
      @ite V (a ≤ b) (Classical.propDecidable (a ≤ b)) ⊤ ⊥ = ⊤ := fun a b ↦ by
    split_ifs <;> simp
  exact h x y

/-- Equip any group with a compatible preorder `(x₁ ≤ x₂) → (y₁ ≤ y₂) → (x₁ * y₁ ≤ x₂ * y₂)` as a
`VGroupCat (OfFrame Bool)`. -/
@[expose]
noncomputable def vGroupCatOfPreorderedGroup (X : Type*) [Group X] [Preorder X]
    (hmul : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ * y₁ ≤ x₂ * y₂) :
    VGroupCat (OfFrame Bool) :=
  vGroupCatOfPreorderedGroupOver (OfFrame Bool) X hmul

/-- Extract the induced preorder on any `X : VGroupCat (OfFrame Bool)`. -/
@[expose, instance_reducible]
def preorderOfVGroupCatBool (X : VGroupCat (OfFrame Bool)) : Preorder X where
  le x y := (x ⟶[OfFrame Bool] y) = ⊤
  le_refl x := top_le_iff.mp (by simpa using eHom_refl (V := OfFrame Bool) x)
  le_trans x y z hxy hyz := by
    have h := eHom_trans (V := OfFrame Bool) x y z
    rw [hxy, hyz, top_mul] at h
    exact top_le_iff.mp h

/-- The induced preorder `preorderOfVGroupCatBool X` on any `X : VGroupCat (OfFrame Bool)` has
monotone group multiplication. -/
lemma preorderOfVGroupCatBool_mul_le (X : VGroupCat (OfFrame Bool)) :
    ∀ x₁ x₂ y₁ y₂ : X,
      (preorderOfVGroupCatBool X).le x₁ x₂ → (preorderOfVGroupCatBool X).le y₁ y₂ →
      (preorderOfVGroupCatBool X).le (x₁ * y₁) (x₂ * y₂) := by
  intro x₁ x₂ y₁ y₂ hx hy
  change ((x₁ * y₁) ⟶[OfFrame Bool] (x₂ * y₂)) = ⊤
  have h := IsVGroup.mul_functor (V := OfFrame Bool) x₁ x₂ y₁ y₂
  change (x₁ ⟶[OfFrame Bool] x₂) = ⊤ at hx
  change (y₁ ⟶[OfFrame Bool] y₂) = ⊤ at hy
  rw [hx, hy, top_mul] at h
  exact top_le_iff.mp h

/-- Round-trip correspondence for Example 1 (`2-Grp ≃ OrdGrp`, preorder side): passing from a
preordered group `X` to `VGroupCat (OfFrame Bool)` and back recovers the original preorder
(`VGp_SLacc_submitted.tex`, Section 3, L209). -/
theorem preorderOfVGroupCatBool_vGroupCatOfPreorderedGroup (X : Type*) [Group X] [Preorder X]
    (hmul : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ * y₁ ≤ x₂ * y₂) (x y : X) :
    (preorderOfVGroupCatBool (vGroupCatOfPreorderedGroup X hmul)).le x y ↔ x ≤ y := by
  change (@ite (OfFrame Bool) (x ≤ y) (Classical.propDecidable (x ≤ y)) ⊤ ⊥ = ⊤) ↔ x ≤ y
  by_cases h : x ≤ y
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    intro heq
    have hof := congrArg OfFrame.of heq
    rw [OfFrame.of_bot, OfFrame.of_top] at hof
    exact Bool.false_ne_true hof

/-- Round-trip correspondence for Example 1 (`2-Grp ≃ OrdGrp`, `VGroupCat (OfFrame Bool)` side):
converting any `X : VGroupCat (OfFrame Bool)` to its induced preordered group and back yields an
isomorphic `(OfFrame Bool)`-group (`VGp_SLacc_submitted.tex`, Section 3, L209). -/
@[expose]
noncomputable def vGroupCatOfPreorderedGroup_preorderOfVGroupCatBool_iso
    (X : VGroupCat (OfFrame Bool)) :
    let _ := preorderOfVGroupCatBool X
    vGroupCatOfPreorderedGroup X (preorderOfVGroupCatBool_mul_le X) ≅ X :=
  let _ := preorderOfVGroupCatBool X
  VGroupCat.isoMk
    (X := vGroupCatOfPreorderedGroup X (preorderOfVGroupCatBool_mul_le X)) (Y := X)
    (MulEquiv.refl X)
    (fun x y ↦ by
      change (@ite (OfFrame Bool) (X.eCat.Hom x y = ⊤)
        (Classical.propDecidable _) ⊤ ⊥) ≤ X.eCat.Hom x y
      split_ifs with h
      · exact le_of_eq h.symm
      · exact bot_le)
    (fun x y ↦ by
      change X.eCat.Hom x y ≤
        @ite (OfFrame Bool) (X.eCat.Hom x y = ⊤)
          (Classical.propDecidable _) ⊤ ⊥
      split_ifs with h
      · exact le_top
      · have hbot : X.eCat.Hom x y = ⊥ := by
          apply OfFrame.ext
          rw [OfFrame.of_bot]
          cases hof : (X.eCat.Hom x y).of
          · rfl
          · exfalso
            exact h (OfFrame.ext (hof.trans OfFrame.of_top.symm))
        exact le_of_eq hbot)

/-- Concrete nontrivial object in `VGroupCat (OfFrame Bool)`: the preordered group
`(Multiplicative ℤ, ≤)`. -/
@[expose]
noncomputable def vGroupCatBoolInt : VGroupCat (OfFrame Bool) :=
  vGroupCatOfPreorderedGroup (Multiplicative ℤ) fun _ _ _ _ hx hy ↦
    Int.add_le_add hx hy

/-! ### Example 2: `V = P_+` (`LawvereQuantale`), Lawvere Metric Groups -/

/-- The Lawvere quantale `P_+ = ([0, ∞], ≥)` with tensor given by addition `+` and unit `0`. -/
structure LawvereQuantale where
  /-- The underlying extended non-negative real number in `[0, ∞]`. -/
  of : ℝ≥0∞

namespace LawvereQuantale

@[ext]
lemma ext {x y : LawvereQuantale} (h : x.of = y.of) : x = y := by
  cases x
  cases y
  congr

/-- Equivalence between `LawvereQuantale` and the order dual `ℝ≥0∞ᵒᵈ`. -/
@[expose]
def equivDual : LawvereQuantale ≃ ℝ≥0∞ᵒᵈ where
  toFun x := OrderDual.toDual x.of
  invFun x := ⟨OrderDual.ofDual x⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instCompleteLattice : CompleteLattice LawvereQuantale :=
  equivDual.completeLattice

@[simp]
lemma of_le_of {x y : LawvereQuantale} : x ≤ y ↔ y.of ≤ x.of := Iff.rfl

@[simp]
lemma of_top : (⊤ : LawvereQuantale).of = 0 := rfl

@[simp]
lemma of_bot : (⊥ : LawvereQuantale).of = ∞ := rfl

lemma of_sSup (s : Set LawvereQuantale) :
    (sSup s).of = sInf (LawvereQuantale.of '' s) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro r ⟨y, hy, rfl⟩
    exact of_le_of.mp (le_sSup hy)
  · refine of_le_of.mp (sSup_le fun y hy ↦ of_le_of.mpr ?_)
    exact sInf_le ⟨y, hy, rfl⟩

noncomputable instance instCommMonoid : CommMonoid LawvereQuantale where
  mul x y := ⟨x.of + y.of⟩
  one := ⟨0⟩
  mul_assoc x y z := ext (add_assoc x.of y.of z.of)
  one_mul x := ext (zero_add x.of)
  mul_one x := ext (add_zero x.of)
  mul_comm x y := ext (add_comm x.of y.of)

@[simp]
lemma of_mul (x y : LawvereQuantale) : (x * y).of = x.of + y.of := rfl

@[simp]
lemma of_one : (1 : LawvereQuantale).of = 0 := rfl

instance instIsIntegral : IsIntegral LawvereQuantale := ⟨ext rfl⟩

noncomputable instance instIsQuantale : IsQuantale LawvereQuantale where
  mul_sSup_distrib x s := by
    apply le_antisymm
    · rw [of_le_of, of_mul, of_sSup, ENNReal.add_sInf]
      refine le_iInf₂ ?_
      rintro r ⟨y, hy, rfl⟩
      exact of_le_of.mp (le_iSup_of_le y (le_iSup_of_le hy le_rfl))
    · refine iSup₂_le fun y hy ↦ ?_
      rw [of_le_of, of_mul, of_mul]
      exact add_le_add_right (of_le_of.mp (le_sSup hy)) x.of
  sSup_mul_distrib s y := by
    rw [mul_comm]
    have h : (⨆ x ∈ s, y * x) = ⨆ x ∈ s, x * y :=
      iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x
    rw [← h]
    apply le_antisymm
    · rw [of_le_of, of_mul, of_sSup, ENNReal.add_sInf]
      refine le_iInf₂ ?_
      rintro r ⟨x, hx, rfl⟩
      exact of_le_of.mp (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
    · refine iSup₂_le fun x hx ↦ ?_
      rw [of_le_of, of_mul, of_mul]
      exact add_le_add_right (of_le_of.mp (le_sSup hx)) y.of

/-- Internal residual `hom(u, v) = v ⊖ u` in `LawvereQuantale` coincides with truncated subtraction
`v.of - u.of` on `[0, ∞]`. -/
@[simp]
lemma of_residual (v u : LawvereQuantale) :
    (MultiplicativeLattice.residual v u).of = v.of - u.of := by
  apply le_antisymm
  · have hle : (⟨v.of - u.of⟩ : LawvereQuantale) ≤ MultiplicativeLattice.residual v u := by
      rw [MultiplicativeLattice.le_residual_iff, of_le_of, of_mul]
      exact le_tsub_add
    exact of_le_of.mp hle
  · have h := MultiplicativeLattice.residual_mul_le v u
    rw [of_le_of, of_mul] at h
    exact tsub_le_iff_right.mpr h

/-- `LawvereQuantale` is not cartesian: `⟨1⟩ * ⟨1⟩ = ⟨2⟩ ≠ ⟨1⟩ = ⟨1⟩ ⊓ ⟨1⟩`. -/
theorem not_isCartesianQuantale : ¬ IsCartesianQuantale LawvereQuantale := by
  intro h
  have h1 := congrArg LawvereQuantale.of (h.mul_eq_inf ⟨(1 : ℝ≥0∞)⟩ ⟨(1 : ℝ≥0∞)⟩)
  simp only [of_mul, inf_idem] at h1
  have h2 : (1 : ℝ≥0∞) + 1 = 1 := h1
  norm_num at h2

end LawvereQuantale

/-- Concrete nontrivial Lawvere metric group in `VGroupCat LawvereQuantale` on `Multiplicative ℤ`
with metric `d(x, y) = |y - x|`. -/
@[expose]
noncomputable def lawvereVGroupCatInt : VGroupCat LawvereQuantale :=
  let d : Multiplicative ℤ → Multiplicative ℤ → LawvereQuantale := fun x y ↦
    ⟨ENNReal.ofReal |((Multiplicative.toAdd y : ℤ) : ℝ) - ((Multiplicative.toAdd x : ℤ) : ℝ)|⟩
  let instEC : EnrichedCategory LawvereQuantale (Multiplicative ℤ) :=
    enrichedCategoryOfQuantaleRel d
      (fun x ↦ by simp [d]; rfl)
      (fun x y z ↦ by
        rw [LawvereQuantale.of_le_of, LawvereQuantale.of_mul]
        change ENNReal.ofReal
            |((Multiplicative.toAdd z : ℤ) : ℝ) - ((Multiplicative.toAdd x : ℤ) : ℝ)| ≤
          ENNReal.ofReal
            |((Multiplicative.toAdd y : ℤ) : ℝ) - ((Multiplicative.toAdd x : ℤ) : ℝ)| +
          ENNReal.ofReal
            |((Multiplicative.toAdd z : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)|
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |((Multiplicative.toAdd z : ℤ) : ℝ) - ((Multiplicative.toAdd x : ℤ) : ℝ)|
          _ = |(((Multiplicative.toAdd y : ℤ) : ℝ) - ((Multiplicative.toAdd x : ℤ) : ℝ)) +
                (((Multiplicative.toAdd z : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ))| := by
              ring_nf
          _ ≤ |((Multiplicative.toAdd y : ℤ) : ℝ) - ((Multiplicative.toAdd x : ℤ) : ℝ)| +
                |((Multiplicative.toAdd z : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| :=
              abs_add_le _ _)
  have instVG : IsVGroup LawvereQuantale (Multiplicative ℤ) :=
    ⟨fun x₁ x₂ y₁ y₂ ↦ by
      rw [LawvereQuantale.of_le_of, LawvereQuantale.of_mul]
      change ENNReal.ofReal
          |((Multiplicative.toAdd (x₂ * y₂) : ℤ) : ℝ) -
            ((Multiplicative.toAdd (x₁ * y₁) : ℤ) : ℝ)| ≤
        ENNReal.ofReal
          |((Multiplicative.toAdd x₂ : ℤ) : ℝ) - ((Multiplicative.toAdd x₁ : ℤ) : ℝ)| +
        ENNReal.ofReal
          |((Multiplicative.toAdd y₂ : ℤ) : ℝ) - ((Multiplicative.toAdd y₁ : ℤ) : ℝ)|
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [toAdd_mul, Int.cast_add]
      calc |((Multiplicative.toAdd x₂ : ℤ) : ℝ) + ((Multiplicative.toAdd y₂ : ℤ) : ℝ) -
              (((Multiplicative.toAdd x₁ : ℤ) : ℝ) + ((Multiplicative.toAdd y₁ : ℤ) : ℝ))|
        _ = |(((Multiplicative.toAdd x₂ : ℤ) : ℝ) - ((Multiplicative.toAdd x₁ : ℤ) : ℝ)) +
              (((Multiplicative.toAdd y₂ : ℤ) : ℝ) - ((Multiplicative.toAdd y₁ : ℤ) : ℝ))| := by
            ring_nf
        _ ≤ |((Multiplicative.toAdd x₂ : ℤ) : ℝ) - ((Multiplicative.toAdd x₁ : ℤ) : ℝ)| +
              |((Multiplicative.toAdd y₂ : ℤ) : ℝ) - ((Multiplicative.toAdd y₁ : ℤ) : ℝ)| :=
            abs_add_le _ _⟩
  VGroupCat.of LawvereQuantale (Multiplicative ℤ)

/-- Concrete nontrivial idempotent `V`-group over the non-cartesian `LawvereQuantale`, viewing
`(Multiplicative ℤ, ≤)` as a preordered `LawvereQuantale`-group taking values in `{⊥, ⊤}`. -/
@[expose]
noncomputable def lawverePreorderedInt : VGroupCat LawvereQuantale :=
  vGroupCatOfPreorderedGroupOver LawvereQuantale (Multiplicative ℤ) fun _ _ _ _ hx hy ↦
    Int.add_le_add hx hy

lemma isIdempotentVCat_lawverePreorderedInt :
    IsIdempotentVCat LawvereQuantale lawverePreorderedInt :=
  isIdempotentVCat_ofPreorderedGroupOver LawvereQuantale (Multiplicative ℤ) fun _ _ _ _ hx hy ↦
    Int.add_le_add hx hy

/-! ### Example 3: `V = P_max` (`OfFrame ENNRealᵒᵈ`), Generalized Ultrametric Groups -/

/-- `OfFrame ℝ≥0∞ᵒᵈ` models the ultrametric quantale `P_max = ([0, ∞], ≥, max, 0)`, which is
cartesian. -/
theorem ofFrameENNRealDual_isCartesianQuantale : IsCartesianQuantale (OfFrame ℝ≥0∞ᵒᵈ) :=
  ofFrame_isCartesianQuantale ℝ≥0∞ᵒᵈ

/-- Concrete nontrivial generalized ultrametric group in `VGroupCat (OfFrame ℝ≥0∞ᵒᵈ)` on
`Multiplicative ℤ` equipped with the discrete ultrametric `d(x, y) = 0` iff `x = y`, else `1`. -/
@[expose]
noncomputable def ultrametricVGroupCatInt : VGroupCat (OfFrame ℝ≥0∞ᵒᵈ) :=
  let instDec := Classical.propDecidable
  let d : Multiplicative ℤ → Multiplicative ℤ → OfFrame ℝ≥0∞ᵒᵈ :=
    fun x y ↦ OfFrame.toOfFrame (OrderDual.toDual (if x = y then 0 else 1))
  let instEC : EnrichedCategory (OfFrame ℝ≥0∞ᵒᵈ) (Multiplicative ℤ) :=
    enrichedCategoryOfQuantaleRel d
      (fun x ↦ by
        rw [one_eq_top, ← OfFrame.of_le_of]
        change (if x = x then (0 : ℝ≥0∞) else 1) ≤ 0
        simp)
      (fun x y z ↦ by
        rw [← OfFrame.of_le_of, OfFrame.of_mul]
        change (if x = z then (0 : ℝ≥0∞) else 1) ≤
          max (if x = y then (0 : ℝ≥0∞) else 1) (if y = z then 0 else 1)
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
  have instVG : IsVGroup (OfFrame ℝ≥0∞ᵒᵈ) (Multiplicative ℤ) :=
    ⟨fun x₁ x₂ y₁ y₂ ↦ by
      rw [← OfFrame.of_le_of, OfFrame.of_mul]
      change (if x₁ * y₁ = x₂ * y₂ then (0 : ℝ≥0∞) else 1) ≤
        max (if x₁ = x₂ then (0 : ℝ≥0∞) else 1) (if y₁ = y₂ then 0 else 1)
      by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;> by_cases hxy : x₁ * y₁ = x₂ * y₂ <;>
        simp_all⟩
  VGroupCat.of (OfFrame ℝ≥0∞ᵒᵈ) (Multiplicative ℤ)

end Section3Examples

end Papers.arxiv_2602_09241
