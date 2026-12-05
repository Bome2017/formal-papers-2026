module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Jankovec and Wolfgang Poiger,
   "Pointed Modal Abelian Logic, Algebraically", arXiv:2606.31882
   (EPTCS 447, 2026, pp. 518-531, doi:10.4204/EPTCS.447.29), https://arxiv.org/abs/2606.31882.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup

/-!
# Core Definitions for Pointed Modal Abelian Logic (`arXiv:2606.31882`)

Foundational types, algebraic classes, syntax, Kripke semantics, complex algebras, and canonical
accessibility relations for Filip Jankovec and Wolfgang Poiger, *"Pointed Modal Abelian Logic,
Algebraically"* (`arXiv:2606.31882`, EPTCS 447, 2026, pp. 518–531).

## Main declarations

- `IsPointedStrongUnit`, `IsNegStrongUnit`, `IsInfinitesimal`, `radical`: strong units (allowing
  negative elements), infinitesimals, and the intersection of maximal $\ell$-ideals in pointed
  Abelian $\ell$-groups.
- `PointedLatticeAddMonoidHom`: bundled $\ell$-group homomorphisms preserving a distinguished
  point.
- `latticeIdealClosure`, `instLatticePrincipalLatticeIdeal`: finitely generated $\ell$-ideal
  closure $C(S)$ and the induced lattice on principal $\ell$-ideals.
- `IsModalAbelianLGroup`, `IsPointedModalAbelianLGroup`: modal and pointed modal Abelian
  $\ell$-groups with canonical examples (`id`, `0`, conservative $p = 0$ expansion).
- `PointedModalFormula`, `KripkeFrame`, `BoundedKripkeModel`, `KripkeValid`, `VarietyValid`,
  `InfinitaryDerivable`: syntax, real-valued bounded Kripke semantics, equational variety validity,
  and infinitary algebraic derivability.
- `ComplexAlgebra`, `complexPoint`, `complexBox`, `canonicalRel`: complex algebras of bounded
  real-valued functions and canonical Kripke accessibility.

## Source correspondence (`main.tex`)

- `\label{def:AbelianLGroup}`: `[AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]`
- `\label{def:StrongUnit}`, `\label{e:StrongUnitGeneral}`, `\label{e:StrongUnitNegative}`:
  `IsPointedStrongUnit`, `IsNegStrongUnit`
- `\label{e:generated ideal}`: `latticeIdealClosure`
- `\label{e:infinitesimalGen}`: `IsInfinitesimal`, `radical`
- `\label{subsection:RelationalSemantics}`, `\label{definition:Model}`: `PointedModalFormula`,
  `KripkeFrame`, `BoundedKripkeModel`, `BoundedKripkeModel.eval`, `BoundedKripkeModel.Satisfies`,
  `KripkeValid`
- `\label{definition:ModalAbelienellGroup}`: `IsModalAbelianLGroup`, `IsPointedModalAbelianLGroup`,
  `VarietyValid`
- `\label{definition:ComplexAlgebra}`: `ComplexAlgebra`, `complexPoint`, `complexBox`
- `\label{definition:CanonicalFrames}`: `canonicalRel`
- `\label{definition:InfinitaryDerivability}`, `\label{InfinitaryRule}`:
  `PointedModalFormula.truncVar`, `PointedModalFormula.substTrunc`, `InfinitaryDerivable`
-/

@[expose] public section

namespace Papers.arxiv_2606_31882

open Order AddSubgroup

/-! ### Strong Units, Infinitesimals, and Radical -/

/-- A distinguished element `p` of an additive $\ell$-group `A` is a *strong unit* (in the
pointed sense allowing negative units) if every `a : A` is bounded above by `z • p` for some
`z : ℤ`. -/
def IsPointedStrongUnit {A : Type*} [AddGroup A] [Lattice A] (p : A) : Prop :=
  ∀ a : A, ∃ z : ℤ, a ≤ z • p

/-- Definitional unfolding of `IsPointedStrongUnit`. -/
lemma isPointedStrongUnit_def {A : Type*} [AddGroup A] [Lattice A] (p : A) :
    IsPointedStrongUnit p = ∀ a : A, ∃ z : ℤ, a ≤ z • p := rfl

/-- Unfolding characterization of `IsPointedStrongUnit`. -/
@[simp, grind =] theorem isPointedStrongUnit_iff {A : Type*} [AddGroup A] [Lattice A] {p : A} :
    IsPointedStrongUnit p ↔ ∀ a : A, ∃ z : ℤ, a ≤ z • p := Iff.rfl

/-- Negative strong-unit condition `(SU-)`: every `a : A` satisfies `n • p ≤ a` for some `n : ℕ`. -/
def IsNegStrongUnit {A : Type*} [AddGroup A] [Lattice A] (p : A) : Prop :=
  ∀ a : A, ∃ n : ℕ, n • p ≤ a

/-- Definitional unfolding of `IsNegStrongUnit`. -/
lemma isNegStrongUnit_def {A : Type*} [AddGroup A] [Lattice A] (p : A) :
    IsNegStrongUnit p = ∀ a : A, ∃ n : ℕ, n • p ≤ a := rfl

/-- Unfolding characterization of `IsNegStrongUnit`. -/
@[simp, grind =] theorem isNegStrongUnit_iff {A : Type*} [AddGroup A] [Lattice A] {p : A} :
    IsNegStrongUnit p ↔ ∀ a : A, ∃ n : ℕ, n • p ≤ a := Iff.rfl

/-- An element `a : A` is *infinitely small* (*infinitesimal*) relative to `p : A` if
`n • |a| ≤ |p|` for all `n : ℕ`. -/
def IsInfinitesimal {A : Type*} [AddGroup A] [Lattice A] (p a : A) : Prop :=
  ∀ n : ℕ, n • |a| ≤ |p|

/-- Definitional unfolding of `IsInfinitesimal`. -/
lemma isInfinitesimal_def {A : Type*} [AddGroup A] [Lattice A] (p a : A) :
    IsInfinitesimal p a = ∀ n : ℕ, n • |a| ≤ |p| := rfl

/-- Unfolding characterization of `IsInfinitesimal`. -/
@[simp, grind =] theorem isInfinitesimal_iff {A : Type*} [AddGroup A] [Lattice A] {p a : A} :
    IsInfinitesimal p a ↔ ∀ n : ℕ, n • |a| ≤ |p| := Iff.rfl

/-- The *radical* of a lattice-ordered group `A` is the intersection of all maximal
$\ell$-ideals of `A`. -/
def radical (A : Type*) [AddGroup A] [Lattice A] : AddSubgroup A :=
  sInf {M : AddSubgroup A | IsMaximalLatticeIdeal A M}

/-- Definitional unfolding of `radical`. -/
lemma radical_def (A : Type*) [AddGroup A] [Lattice A] :
    radical A = sInf {M : AddSubgroup A | IsMaximalLatticeIdeal A M} := rfl

/-- Membership characterization of `radical A`. -/
@[simp, grind =] theorem mem_radical_iff {A : Type*} [AddGroup A] [Lattice A] {a : A} :
    a ∈ radical A ↔ ∀ M : AddSubgroup A, IsMaximalLatticeIdeal A M → a ∈ M :=
  AddSubgroup.mem_sInf

/-! ### Pointed $\ell$-Group Homomorphisms -/

/-- Bundled homomorphism of pointed additive lattice-ordered groups, preserving `0`, `+`, `⊔`,
`⊓`, and mapping the distinguished point `p` to `q`. -/
structure PointedLatticeAddMonoidHom (A B : Type*) [AddZeroClass A] [Lattice A]
    [AddZeroClass B] [Lattice B] (p : A) (q : B) extends LatticeAddMonoidHom A B where
  /-- Preservation of the distinguished point. -/
  map_point' : toFun p = q

namespace PointedLatticeAddMonoidHom

section Basic

variable {A B : Type*} [AddZeroClass A] [Lattice A] [AddZeroClass B] [Lattice B]
  {p : A} {q : B}

/-- `FunLike` instance for `PointedLatticeAddMonoidHom`. -/
instance instFunLike : FunLike (PointedLatticeAddMonoidHom A B p q) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `PointedLatticeAddMonoidHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (PointedLatticeAddMonoidHom A B p q) A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- `SupHomClass` instance for `PointedLatticeAddMonoidHom`. -/
instance instSupHomClass : SupHomClass (PointedLatticeAddMonoidHom A B p q) A B where
  map_sup f := f.map_sup'

/-- `InfHomClass` instance for `PointedLatticeAddMonoidHom`. -/
instance instInfHomClass : InfHomClass (PointedLatticeAddMonoidHom A B p q) A B where
  map_inf f := f.map_inf'

/-- `LatticeHomClass` instance for `PointedLatticeAddMonoidHom`. -/
instance instLatticeHomClass : LatticeHomClass (PointedLatticeAddMonoidHom A B p q) A B where

/-- Extensionality for `PointedLatticeAddMonoidHom`. -/
@[ext] theorem ext {f g : PointedLatticeAddMonoidHom A B p q} (h : ∀ x : A, f x = g x) :
    f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying `LatticeAddMonoidHom` of a `PointedLatticeAddMonoidHom`. -/
@[simp, grind =] lemma toLatticeAddMonoidHom_apply (f : PointedLatticeAddMonoidHom A B p q)
    (x : A) : f.toLatticeAddMonoidHom x = f x := rfl

/-- Evaluation of a `PointedLatticeAddMonoidHom` at the distinguished point `p`. -/
@[simp, grind =] theorem map_point (f : PointedLatticeAddMonoidHom A B p q) : f p = q :=
  f.map_point'

end Basic

/-- Any pointed homomorphism into `(ℝ, -1)` witnesses `p ≠ 0`. -/
theorem point_ne_zero {A : Type*} [AddZeroClass A] [Lattice A] {p : A}
    (u : PointedLatticeAddMonoidHom A ℝ p (-1)) : p ≠ 0 := by
  intro h0
  have h : (-1 : ℝ) = 0 := by
    calc (-1 : ℝ) = u p := u.map_point.symm
      _ = u 0 := congrArg u h0
      _ = 0 := map_zero u
  norm_num at h

section MorphismOps

variable {A B : Type*} [AddZeroClass A] [Lattice A] [AddZeroClass B] [Lattice B]
  {p : A} {q : B}

variable (A p) in
/-- Identity `PointedLatticeAddMonoidHom` on `(A, p)`. -/
def id : PointedLatticeAddMonoidHom A A p p :=
  ⟨LatticeAddMonoidHom.id A, rfl⟩

/-- Evaluation of `PointedLatticeAddMonoidHom.id A p`. -/
@[simp, grind =] lemma id_apply (x : A) : PointedLatticeAddMonoidHom.id A p x = x := rfl

/-- Composition of `PointedLatticeAddMonoidHom`s. -/
def comp {C : Type*} [AddZeroClass C] [Lattice C] {r : C}
    (g : PointedLatticeAddMonoidHom B C q r) (f : PointedLatticeAddMonoidHom A B p q) :
    PointedLatticeAddMonoidHom A C p r :=
  ⟨g.toLatticeAddMonoidHom.comp f.toLatticeAddMonoidHom,
    by change g (f p) = r; rw [f.map_point, g.map_point]⟩

/-- Evaluation of a composite `g.comp f` of `PointedLatticeAddMonoidHom`s. -/
@[simp, grind =] lemma comp_apply {C : Type*} [AddZeroClass C] [Lattice C] {r : C}
    (g : PointedLatticeAddMonoidHom B C q r) (f : PointedLatticeAddMonoidHom A B p q) (x : A) :
    (g.comp f) x = g (f x) := rfl

/-- Left identity law for `PointedLatticeAddMonoidHom.comp`. -/
@[simp, grind =] lemma id_comp (f : PointedLatticeAddMonoidHom A B p q) :
    (PointedLatticeAddMonoidHom.id B q).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for `PointedLatticeAddMonoidHom.comp`. -/
@[simp, grind =] lemma comp_id (f : PointedLatticeAddMonoidHom A B p q) :
    f.comp (PointedLatticeAddMonoidHom.id A p) = f := ext fun _ ↦ rfl

end MorphismOps

end PointedLatticeAddMonoidHom

/-! ### Generated $\ell$-Ideals and Principal $\ell$-Ideal Lattice -/

section GeneratedIdeal

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- The $\ell$-ideal generated by a subset `S : Set A`, explicitly realized as
`{x : A | ∃ l : List A, (∀ b ∈ l, b ∈ S) ∧ |x| ≤ (l.map abs).sum}`. -/
def latticeIdealClosure (S : Set A) : AddSubgroup A where
  carrier := {x : A | ∃ l : List A, (∀ b ∈ l, b ∈ S) ∧ |x| ≤ (l.map abs).sum}
  zero_mem' := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨lx, hlx, hbx⟩ := hx
    obtain ⟨ly, hly, hby⟩ := hy
    refine ⟨lx ++ ly, fun b hb ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hb with h | h
      · exact hlx b h
      · exact hly b h
    · rw [List.map_append, List.sum_append]
      exact (abs_add_le x y).trans (add_le_add hbx hby)
  neg_mem' {x} hx := by
    obtain ⟨l, hl, hb⟩ := hx
    exact ⟨l, hl, by simpa [abs_neg] using hb⟩

/-- Definitional unfolding of `latticeIdealClosure`. -/
lemma latticeIdealClosure_def (S : Set A) :
    latticeIdealClosure S =
      ⟨⟨⟨{x : A | ∃ l : List A, (∀ b ∈ l, b ∈ S) ∧ |x| ≤ (l.map abs).sum},
        (latticeIdealClosure S).add_mem'⟩, (latticeIdealClosure S).zero_mem'⟩,
        (latticeIdealClosure S).neg_mem'⟩ := rfl

/-- Membership characterization of `latticeIdealClosure S`. -/
@[simp, grind =] theorem mem_latticeIdealClosure_iff {S : Set A} {x : A} :
    x ∈ latticeIdealClosure S ↔
      ∃ l : List A, (∀ b ∈ l, b ∈ S) ∧ |x| ≤ (l.map abs).sum := Iff.rfl

/-- `latticeIdealClosure S` is a convex $\ell$-subgroup of `A`. -/
instance instIsConvexLatticeSubgroupLatticeIdealClosure (S : Set A) :
    IsConvexLatticeSubgroup A (latticeIdealClosure S) := by
  rw [isConvexLatticeSubgroup_iff_abs_le]
  rintro x y hxy ⟨l, hl, hb⟩
  exact ⟨l, hl, hxy.trans hb⟩

/-- `latticeIdealClosure S` is an $\ell$-ideal of `A`. -/
instance instIsLatticeIdealLatticeIdealClosure (S : Set A) :
    IsLatticeIdeal A (latticeIdealClosure S) :=
  IsConvexLatticeSubgroup.toIsLatticeIdeal (latticeIdealClosure S)

/-- Every element of `S` belongs to `latticeIdealClosure S`. -/
theorem subset_latticeIdealClosure (S : Set A) : S ⊆ (latticeIdealClosure S : Set A) :=
  fun x hx ↦ ⟨[x], fun b hb ↦ by rcases List.mem_singleton.mp hb with rfl; exact hx, by simp⟩

/-- Universal property: `latticeIdealClosure S ≤ I ↔ S ⊆ I` for any $\ell$-ideal `I`. -/
@[simp] theorem latticeIdealClosure_le_iff {S : Set A} {I : AddSubgroup A}
    [IsLatticeIdeal A I] : latticeIdealClosure S ≤ I ↔ S ⊆ (I : Set A) := by
  refine ⟨fun h x hx ↦ h (subset_latticeIdealClosure S hx), fun hS x ⟨l, hl, hb⟩ ↦ ?_⟩
  have hsum : ∀ m : List A, (∀ b ∈ m, b ∈ S) → (m.map abs).sum ∈ I := by
    intro m hm
    induction m with
    | nil => simp [I.zero_mem]
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact I.add_mem (IsConvexLatticeSubgroup.abs_mem (hS (hm b List.mem_cons_self)))
        (ih fun c hc ↦ hm c (List.mem_cons_of_mem b hc))
  exact IsConvexLatticeSubgroup.mem_of_abs_le (hb.trans (le_abs_self _)) (hsum l hl)

/-- Induced `Lattice` structure on `AddSubgroup.principalLatticeIdeal a`. -/
scoped instance instLatticePrincipalLatticeIdeal (a : A) : Lattice (principalLatticeIdeal a) where
  sup x y := ⟨x.1 ⊔ y.1, IsConvexLatticeSubgroup.sup_mem x.2 y.2⟩
  inf x y := ⟨x.1 ⊓ y.1, IsConvexLatticeSubgroup.inf_mem x.2 y.2⟩
  le_sup_left x y := le_sup_left (a := x.1) (b := y.1)
  le_sup_right x y := le_sup_right (a := x.1) (b := y.1)
  sup_le _ _ _ hx hy := sup_le hx hy
  inf_le_left x y := inf_le_left (a := x.1) (b := y.1)
  inf_le_right x y := inf_le_right (a := x.1) (b := y.1)
  le_inf _ _ _ hx hy := le_inf hx hy

/-- Coercion of `⊔` in `AddSubgroup.principalLatticeIdeal a`. -/
@[simp, grind =] lemma coe_sup_principalLatticeIdeal (a : A)
    (x y : principalLatticeIdeal a) :
    ((x ⊔ y : principalLatticeIdeal a) : A) = (x : A) ⊔ (y : A) := rfl

/-- Coercion of `⊓` in `AddSubgroup.principalLatticeIdeal a`. -/
@[simp, grind =] lemma coe_inf_principalLatticeIdeal (a : A)
    (x y : principalLatticeIdeal a) :
    ((x ⊓ y : principalLatticeIdeal a) : A) = (x : A) ⊓ (y : A) := rfl

end GeneratedIdeal

/-! ### Modal and Pointed Modal Abelian $\ell$-Groups -/

/-- A unary operator `box : A → A` makes an Abelian $\ell$-group `A` a *modal Abelian $\ell$-group*
($\mathsf{mAb}$) if it satisfies axioms `(A1)`–`(A4)`. -/
class IsModalAbelianLGroup {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (box : A → A) : Prop where
  /-- Axiom `(A1)`: `box (y - x) ≤ box y - box x`. -/
  box_sub_le (x y : A) : box (y - x) ≤ box y - box x
  /-- Axiom `(A2)`: `box (x + x) = box x + box x`. -/
  box_add_self (x : A) : box (x + x) = box x + box x
  /-- Axiom `(A3)`: `box (x ⊔ 0) = box x ⊔ 0`. -/
  box_sup_zero (x : A) : box (x ⊔ 0) = box x ⊔ 0
  /-- Axiom `(A4)`: `box (x ⊓ 0) = box x ⊓ 0`. -/
  box_inf_zero (x : A) : box (x ⊓ 0) = box x ⊓ 0

/-- Unfolding characterization of `IsModalAbelianLGroup`. -/
@[simp, grind =] theorem isModalAbelianLGroup_iff {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {box : A → A} :
    IsModalAbelianLGroup box ↔
      (∀ x y : A, box (y - x) ≤ box y - box x) ∧
      (∀ x : A, box (x + x) = box x + box x) ∧
      (∀ x : A, box (x ⊔ 0) = box x ⊔ 0) ∧
      (∀ x : A, box (x ⊓ 0) = box x ⊓ 0) :=
  ⟨fun h ↦ ⟨h.box_sub_le, h.box_add_self, h.box_sup_zero, h.box_inf_zero⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A modal Abelian $\ell$-group `(A, box)` with a distinguished point `p : A` is a *pointed modal
Abelian $\ell$-group* if it satisfies axioms `(A5)` and `(A6)`. -/
class IsPointedModalAbelianLGroup {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (box : A → A) (p : A) : Prop extends IsModalAbelianLGroup box where
  /-- Axiom `(A5)`: `|box x| ⊓ |box p - p| = 0`. -/
  abs_box_inf_abs_box_sub (x : A) : |box x| ⊓ |box p - p| = 0
  /-- Axiom `(A6)`: `box (-p) = -box p`. -/
  box_neg_point : box (-p) = -box p

/-- Unfolding characterization of `IsPointedModalAbelianLGroup`. -/
@[simp, grind =] theorem isPointedModalAbelianLGroup_iff {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {box : A → A} {p : A} :
    IsPointedModalAbelianLGroup box p ↔
      IsModalAbelianLGroup box ∧
      (∀ x : A, |box x| ⊓ |box p - p| = 0) ∧
      box (-p) = -box p :=
  ⟨fun h ↦ ⟨h.toIsModalAbelianLGroup, h.abs_box_inf_abs_box_sub, h.box_neg_point⟩,
   fun ⟨hm, h5, h6⟩ ↦ @IsPointedModalAbelianLGroup.mk _ _ _ _ _ _ hm h5 h6⟩

section ModalExamples

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- The identity map `id : A → A` defines a modal Abelian $\ell$-group on every Abelian
$\ell$-group `A`. -/
instance instIsModalAbelianLGroupId : IsModalAbelianLGroup (id : A → A) where
  box_sub_le _ _ := le_rfl
  box_add_self _ := rfl
  box_sup_zero _ := rfl
  box_inf_zero _ := rfl

/-- The identity map `id : A → A` makes any pointed Abelian $\ell$-group `(A, p)` a pointed modal
Abelian $\ell$-group. -/
instance instIsPointedModalAbelianLGroupId (p : A) :
    IsPointedModalAbelianLGroup (id : A → A) p where
  abs_box_inf_abs_box_sub x := by simp [abs_nonneg x]
  box_neg_point := rfl

/-- The constant zero map `fun _ : A ↦ 0` defines a modal Abelian $\ell$-group on every Abelian
$\ell$-group `A`. -/
instance instIsModalAbelianLGroupZero : IsModalAbelianLGroup (fun _ : A ↦ (0 : A)) where
  box_sub_le _ _ := by simp
  box_add_self _ := by simp
  box_sup_zero _ := by simp
  box_inf_zero _ := by simp

/-- The constant zero map `fun _ : A ↦ 0` makes any pointed Abelian $\ell$-group `(A, p)` a
pointed modal Abelian $\ell$-group. -/
instance instIsPointedModalAbelianLGroupZero (p : A) :
    IsPointedModalAbelianLGroup (fun _ : A ↦ (0 : A)) p where
  abs_box_inf_abs_box_sub _ := by simp
  box_neg_point := by simp

/-- Conservative expansion: every modal Abelian $\ell$-group `(A, box)` with point `p = 0` is a
pointed modal Abelian $\ell$-group. -/
instance instIsPointedModalAbelianLGroupOfZero (box : A → A) [h : IsModalAbelianLGroup box] :
    IsPointedModalAbelianLGroup box (0 : A) where
  abs_box_inf_abs_box_sub x := by
    have h0 : box 0 = 0 := by
      have h2 := h.box_add_self 0
      rw [add_zero] at h2
      exact left_eq_add.mp h2
    simp [h0, abs_nonneg]
  box_neg_point := by
    have h0 : box 0 = 0 := by
      have h2 := h.box_add_self 0
      rw [add_zero] at h2
      exact left_eq_add.mp h2
    simp [h0]

/-- Non-degenerate witness on `ℝ` with `p = -1` and `box = id`. -/
theorem isPointedModalAbelianLGroup_real_id :
    IsPointedModalAbelianLGroup (id : ℝ → ℝ) (-1 : ℝ) := inferInstance

/-- Non-degenerate witness on `ℤ × ℤ` with `p = (-1, -1)` and `box = 0`. -/
theorem isPointedModalAbelianLGroup_int_prod_zero :
    IsPointedModalAbelianLGroup (fun _ : ℤ × ℤ ↦ (0 : ℤ × ℤ)) ((-1, -1) : ℤ × ℤ) := inferInstance

end ModalExamples

/-! ### Syntax and Semantics of Pointed Modal Abelian Logic -/

/-- Formulas in the language $\mathfrak{L}_p$ of pointed modal Abelian logic over countably many
propositional variables `ℕ`. -/
inductive PointedModalFormula : Type where
  /-- Propositional variable `x_i`. -/
  | var : ℕ → PointedModalFormula
  /-- Additive identity constant `0`. -/
  | zero : PointedModalFormula
  /-- Distinguished point constant `p`. -/
  | point : PointedModalFormula
  /-- Addition `φ + ψ`. -/
  | add : PointedModalFormula → PointedModalFormula → PointedModalFormula
  /-- Additive inverse `-φ`. -/
  | neg : PointedModalFormula → PointedModalFormula
  /-- Lattice join `φ ⊔ ψ`. -/
  | sup : PointedModalFormula → PointedModalFormula → PointedModalFormula
  /-- Lattice meet `φ ⊓ ψ`. -/
  | inf : PointedModalFormula → PointedModalFormula → PointedModalFormula
  /-- Modal box `□φ`. -/
  | box : PointedModalFormula → PointedModalFormula
  deriving DecidableEq

namespace PointedModalFormula

/-- Derived subtraction `φ - ψ := φ + (-ψ)`. -/
def sub (φ ψ : PointedModalFormula) : PointedModalFormula := .add φ (.neg ψ)

/-- Definitional unfolding of `PointedModalFormula.sub`. -/
lemma sub_def (φ ψ : PointedModalFormula) : sub φ ψ = .add φ (.neg ψ) := rfl

/-- Derived absolute value `|φ| := φ ⊔ (-φ)`. -/
def abs (φ : PointedModalFormula) : PointedModalFormula := .sup φ (.neg φ)

/-- Definitional unfolding of `PointedModalFormula.abs`. -/
lemma abs_def (φ : PointedModalFormula) : abs φ = .sup φ (.neg φ) := rfl

/-- Derived natural-number scalar multiplication `n • φ`. -/
def nsmul : ℕ → PointedModalFormula → PointedModalFormula
  | 0, _ => .zero
  | n + 1, φ => .add (nsmul n φ) φ

/-- Base equation `nsmul 0 φ = .zero`. -/
@[simp, grind =] lemma nsmul_zero (φ : PointedModalFormula) : nsmul 0 φ = .zero := rfl

/-- Recursive step `nsmul (n + 1) φ = .add (nsmul n φ) φ`. -/
@[simp, grind =] lemma nsmul_succ (n : ℕ) (φ : PointedModalFormula) :
    nsmul (n + 1) φ = .add (nsmul n φ) φ := rfl

/-- Derived integer scalar multiplication `z • φ`. -/
def zsmul : ℤ → PointedModalFormula → PointedModalFormula
  | .ofNat n, φ => nsmul n φ
  | .negSucc n, φ => .neg (nsmul (n + 1) φ)

/-- Nonnegative equation for `PointedModalFormula.zsmul`. -/
@[simp, grind =] lemma zsmul_ofNat (n : ℕ) (φ : PointedModalFormula) :
    zsmul (n : ℤ) φ = nsmul n φ := rfl

/-- Negative equation for `PointedModalFormula.zsmul`. -/
@[simp, grind =] lemma zsmul_negSucc (n : ℕ) (φ : PointedModalFormula) :
    zsmul (.negSucc n) φ = .neg (nsmul (n + 1) φ) := rfl

/-- Finite set of propositional variable indices occurring in `φ`. -/
def vars : PointedModalFormula → Finset ℕ
  | .var i => {i}
  | .zero => ∅
  | .point => ∅
  | .add φ ψ => φ.vars ∪ ψ.vars
  | .neg φ => φ.vars
  | .sup φ ψ => φ.vars ∪ ψ.vars
  | .inf φ ψ => φ.vars ∪ ψ.vars
  | .box φ => φ.vars

/-- Variables occurring in `.var i`. -/
@[simp, grind =] lemma vars_var (i : ℕ) : vars (.var i) = {i} := rfl
/-- Variables occurring in `.zero`. -/
@[simp, grind =] lemma vars_zero : vars .zero = ∅ := rfl
/-- Variables occurring in `.point`. -/
@[simp, grind =] lemma vars_point : vars .point = ∅ := rfl
/-- Variables occurring in `.add φ ψ`. -/
@[simp, grind =] lemma vars_add (φ ψ : PointedModalFormula) :
    vars (.add φ ψ) = vars φ ∪ vars ψ := rfl
/-- Variables occurring in `.neg φ`. -/
@[simp, grind =] lemma vars_neg (φ : PointedModalFormula) : vars (.neg φ) = vars φ := rfl
/-- Variables occurring in `.sup φ ψ`. -/
@[simp, grind =] lemma vars_sup (φ ψ : PointedModalFormula) :
    vars (.sup φ ψ) = vars φ ∪ vars ψ := rfl
/-- Variables occurring in `.inf φ ψ`. -/
@[simp, grind =] lemma vars_inf (φ ψ : PointedModalFormula) :
    vars (.inf φ ψ) = vars φ ∪ vars ψ := rfl
/-- Variables occurring in `.box φ`. -/
@[simp, grind =] lemma vars_box (φ : PointedModalFormula) : vars (.box φ) = vars φ := rfl

/-- Simultaneous substitution of formulas for variables. -/
def subst (σ : ℕ → PointedModalFormula) : PointedModalFormula → PointedModalFormula
  | .var i => σ i
  | .zero => .zero
  | .point => .point
  | .add φ ψ => .add (subst σ φ) (subst σ ψ)
  | .neg φ => .neg (subst σ φ)
  | .sup φ ψ => .sup (subst σ φ) (subst σ ψ)
  | .inf φ ψ => .inf (subst σ φ) (subst σ ψ)
  | .box φ => .box (subst σ φ)

/-- Substitution at `.var i`. -/
@[simp, grind =] lemma subst_var (σ : ℕ → PointedModalFormula) (i : ℕ) :
    subst σ (.var i) = σ i := rfl
/-- Substitution at `.zero`. -/
@[simp, grind =] lemma subst_zero (σ : ℕ → PointedModalFormula) : subst σ .zero = .zero := rfl
/-- Substitution at `.point`. -/
@[simp, grind =] lemma subst_point (σ : ℕ → PointedModalFormula) : subst σ .point = .point := rfl
/-- Substitution at `.add φ ψ`. -/
@[simp, grind =] lemma subst_add (σ : ℕ → PointedModalFormula) (φ ψ : PointedModalFormula) :
    subst σ (.add φ ψ) = .add (subst σ φ) (subst σ ψ) := rfl
/-- Substitution at `.neg φ`. -/
@[simp, grind =] lemma subst_neg (σ : ℕ → PointedModalFormula) (φ : PointedModalFormula) :
    subst σ (.neg φ) = .neg (subst σ φ) := rfl
/-- Substitution at `.sup φ ψ`. -/
@[simp, grind =] lemma subst_sup (σ : ℕ → PointedModalFormula) (φ ψ : PointedModalFormula) :
    subst σ (.sup φ ψ) = .sup (subst σ φ) (subst σ ψ) := rfl
/-- Substitution at `.inf φ ψ`. -/
@[simp, grind =] lemma subst_inf (σ : ℕ → PointedModalFormula) (φ ψ : PointedModalFormula) :
    subst σ (.inf φ ψ) = .inf (subst σ φ) (subst σ ψ) := rfl
/-- Substitution at `.box φ`. -/
@[simp, grind =] lemma subst_box (σ : ℕ → PointedModalFormula) (φ : PointedModalFormula) :
    subst σ (.box φ) = .box (subst σ φ) := rfl

/-- Bounded truncation variable term `x_i^k := (x_i ⊔ k • p) ⊓ k • (-p)`. -/
def truncVar (i k : ℕ) : PointedModalFormula :=
  .inf (.sup (.var i) (nsmul k .point)) (nsmul k (.neg .point))

/-- Definitional unfolding of `PointedModalFormula.truncVar`. -/
lemma truncVar_def (i k : ℕ) :
    truncVar i k = .inf (.sup (.var i) (nsmul k .point)) (nsmul k (.neg .point)) := rfl

/-- Truncated substitution instance `φ^k` replacing each `x_i` by `x_i^k`. -/
def substTrunc (k : ℕ) (φ : PointedModalFormula) : PointedModalFormula :=
  subst (fun i ↦ truncVar i k) φ

/-- Definitional unfolding of `PointedModalFormula.substTrunc`. -/
lemma substTrunc_def (k : ℕ) (φ : PointedModalFormula) :
    substTrunc k φ = subst (fun i ↦ truncVar i k) φ := rfl

/-- Evaluation of a formula `φ` in a pointed modal Abelian $\ell$-group `(A, box, p)` under an
assignment `e : ℕ → A`. -/
def evalAlg {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A) (p : A) (e : ℕ → A) :
    PointedModalFormula → A
  | .var i => e i
  | .zero => 0
  | .point => p
  | .add φ ψ => evalAlg box p e φ + evalAlg box p e ψ
  | .neg φ => -(evalAlg box p e φ)
  | .sup φ ψ => evalAlg box p e φ ⊔ evalAlg box p e ψ
  | .inf φ ψ => evalAlg box p e φ ⊓ evalAlg box p e ψ
  | .box φ => box (evalAlg box p e φ)

/-- Algebraic evaluation of `.var i`. -/
@[simp, grind =] lemma evalAlg_var {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (i : ℕ) : evalAlg box p e (.var i) = e i := rfl
/-- Algebraic evaluation of `.zero`. -/
@[simp, grind =] lemma evalAlg_zero {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) : evalAlg box p e .zero = 0 := rfl
/-- Algebraic evaluation of `.point`. -/
@[simp, grind =] lemma evalAlg_point {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) : evalAlg box p e .point = p := rfl
/-- Algebraic evaluation of `.add φ ψ`. -/
@[simp, grind =] lemma evalAlg_add {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ ψ : PointedModalFormula) :
    evalAlg box p e (.add φ ψ) = evalAlg box p e φ + evalAlg box p e ψ := rfl
/-- Algebraic evaluation of `.neg φ`. -/
@[simp, grind =] lemma evalAlg_neg {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ : PointedModalFormula) :
    evalAlg box p e (.neg φ) = -(evalAlg box p e φ) := rfl
/-- Algebraic evaluation of `.sup φ ψ`. -/
@[simp, grind =] lemma evalAlg_sup {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ ψ : PointedModalFormula) :
    evalAlg box p e (.sup φ ψ) = evalAlg box p e φ ⊔ evalAlg box p e ψ := rfl
/-- Algebraic evaluation of `.inf φ ψ`. -/
@[simp, grind =] lemma evalAlg_inf {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ ψ : PointedModalFormula) :
    evalAlg box p e (.inf φ ψ) = evalAlg box p e φ ⊓ evalAlg box p e ψ := rfl
/-- Algebraic evaluation of `.box φ`. -/
@[simp, grind =] lemma evalAlg_box {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ : PointedModalFormula) :
    evalAlg box p e (.box φ) = box (evalAlg box p e φ) := rfl

/-- Algebraic evaluation of derived subtraction `sub φ ψ`. -/
@[simp, grind =] lemma evalAlg_sub {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ ψ : PointedModalFormula) :
    evalAlg box p e (sub φ ψ) = evalAlg box p e φ - evalAlg box p e ψ :=
  (sub_eq_add_neg _ _).symm

/-- Algebraic evaluation of derived absolute value `abs φ`. -/
@[simp, grind =] lemma evalAlg_abs {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (φ : PointedModalFormula) :
    evalAlg box p e (abs φ) = |evalAlg box p e φ| := rfl

/-- Algebraic evaluation of `nsmul n φ`. -/
@[simp, grind =] lemma evalAlg_nsmul {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (n : ℕ) (φ : PointedModalFormula) :
    evalAlg box p e (nsmul n φ) = n • evalAlg box p e φ := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih, succ_nsmul]

/-- Algebraic evaluation of `zsmul z φ`. -/
@[simp, grind =] lemma evalAlg_zsmul {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (z : ℤ) (φ : PointedModalFormula) :
    evalAlg box p e (zsmul z φ) = z • evalAlg box p e φ := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zsmul_ofNat, evalAlg_nsmul, natCast_zsmul]
  | negSucc n => rw [zsmul_negSucc, evalAlg_neg, evalAlg_nsmul, negSucc_zsmul]

/-- Algebraic evaluation of a substitution `subst σ φ`. -/
@[simp, grind =] lemma evalAlg_subst {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A)
    (p : A) (e : ℕ → A) (σ : ℕ → PointedModalFormula) (φ : PointedModalFormula) :
    evalAlg box p e (subst σ φ) = evalAlg box p (fun i ↦ evalAlg box p e (σ i)) φ := by
  induction φ with
  | var _ | zero | point => rfl
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih => simp [ih]
  | sup _ _ ih1 ih2 => simp [ih1, ih2]
  | inf _ _ ih1 ih2 => simp [ih1, ih2]
  | box _ ih => simp [ih]

/-- Algebraic evaluation depends only on variables occurring in `φ.vars`. -/
theorem evalAlg_eq_of_eqOn_vars {A : Type*} [AddCommGroup A] [Lattice A] (box : A → A) (p : A)
    {e₁ e₂ : ℕ → A} {φ : PointedModalFormula} (h : ∀ i ∈ φ.vars, e₁ i = e₂ i) :
    evalAlg box p e₁ φ = evalAlg box p e₂ φ := by
  induction φ with
  | var i => exact h i (by simp)
  | zero | point => rfl
  | add φ ψ ih1 ih2 =>
    simp only [evalAlg_add]
    rw [ih1 fun i hi ↦ h i (by simp [hi]), ih2 fun i hi ↦ h i (by simp [hi])]
  | neg φ ih => simp only [evalAlg_neg]; rw [ih h]
  | sup φ ψ ih1 ih2 =>
    simp only [evalAlg_sup]
    rw [ih1 fun i hi ↦ h i (by simp [hi]), ih2 fun i hi ↦ h i (by simp [hi])]
  | inf φ ψ ih1 ih2 =>
    simp only [evalAlg_inf]
    rw [ih1 fun i hi ↦ h i (by simp [hi]), ih2 fun i hi ↦ h i (by simp [hi])]
  | box φ ih => simp only [evalAlg_box]; rw [ih h]

end PointedModalFormula

section KripkeSemantics

universe u

/-- A Kripke frame consisting of a nonempty set of worlds `W` and accessibility relation `rel`. -/
@[ext] structure KripkeFrame where
  /-- Carrier type of worlds. -/
  W : Type u
  /-- Nonemptiness of the set of worlds. -/
  [nonempty : Nonempty W]
  /-- Crisp binary accessibility relation. -/
  rel : W → W → Prop

attribute [local instance] KripkeFrame.nonempty

/-- A real-valued Kripke model `⟨W, R, V⟩` whose propositional valuation is uniformly bounded in
each variable separately. -/
@[ext] structure BoundedKripkeModel extends KripkeFrame.{u} where
  /-- Atomic real-valued propositional valuation `V(u, x_i)`. -/
  val : W → ℕ → ℝ
  /-- Variable-wise boundedness of `val`. -/
  bounded : ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ u : W, val u i ∈ Set.Icc (-r) r

namespace BoundedKripkeModel

/-- Inductive real-valued evaluation of a formula `φ` at world `u` of `M`, interpreting non-modal
connectives in `ℝ_{-1}` and `□φ` as `sInf {M.eval φ v | M.rel u v}` (with `sInf ∅ = 0`). -/
noncomputable def eval (M : BoundedKripkeModel.{u}) (φ : PointedModalFormula) (u : M.W) : ℝ :=
  match φ with
  | .var i => M.val u i
  | .zero => 0
  | .point => -1
  | .add ψ χ => M.eval ψ u + M.eval χ u
  | .neg ψ => -M.eval ψ u
  | .sup ψ χ => M.eval ψ u ⊔ M.eval χ u
  | .inf ψ χ => M.eval ψ u ⊓ M.eval χ u
  | .box ψ => sInf ((fun v ↦ M.eval ψ v) '' {v : M.W | M.rel u v})

/-- Kripke evaluation of `.var i`. -/
@[simp, grind =] lemma eval_var (M : BoundedKripkeModel.{u}) (i : ℕ) (u : M.W) :
    M.eval (.var i) u = M.val u i := rfl
/-- Kripke evaluation of `.zero`. -/
@[simp, grind =] lemma eval_zero (M : BoundedKripkeModel.{u}) (u : M.W) :
    M.eval .zero u = 0 := rfl
/-- Kripke evaluation of `.point`. -/
@[simp, grind =] lemma eval_point (M : BoundedKripkeModel.{u}) (u : M.W) :
    M.eval .point u = -1 := rfl
/-- Kripke evaluation of `.add ψ χ`. -/
@[simp, grind =] lemma eval_add (M : BoundedKripkeModel.{u}) (ψ χ : PointedModalFormula)
    (u : M.W) : M.eval (.add ψ χ) u = M.eval ψ u + M.eval χ u := rfl
/-- Kripke evaluation of `.neg ψ`. -/
@[simp, grind =] lemma eval_neg (M : BoundedKripkeModel.{u}) (ψ : PointedModalFormula)
    (u : M.W) : M.eval (.neg ψ) u = -M.eval ψ u := rfl
/-- Kripke evaluation of `.sup ψ χ`. -/
@[simp, grind =] lemma eval_sup (M : BoundedKripkeModel.{u}) (ψ χ : PointedModalFormula)
    (u : M.W) : M.eval (.sup ψ χ) u = M.eval ψ u ⊔ M.eval χ u := rfl
/-- Kripke evaluation of `.inf ψ χ`. -/
@[simp, grind =] lemma eval_inf (M : BoundedKripkeModel.{u}) (ψ χ : PointedModalFormula)
    (u : M.W) : M.eval (.inf ψ χ) u = M.eval ψ u ⊓ M.eval χ u := rfl
/-- Kripke evaluation of `.box ψ`. -/
@[simp, grind =] lemma eval_box (M : BoundedKripkeModel.{u}) (ψ : PointedModalFormula)
    (u : M.W) : M.eval (.box ψ) u = sInf ((fun v ↦ M.eval ψ v) '' {v : M.W | M.rel u v}) := rfl

/-- Kripke evaluation of derived subtraction `sub ψ χ`. -/
@[simp, grind =] lemma eval_sub (M : BoundedKripkeModel.{u}) (ψ χ : PointedModalFormula)
    (u : M.W) : M.eval (ψ.sub χ) u = M.eval ψ u - M.eval χ u :=
  (sub_eq_add_neg _ _).symm

/-- Kripke evaluation of derived absolute value `abs ψ`. -/
@[simp, grind =] lemma eval_abs (M : BoundedKripkeModel.{u}) (ψ : PointedModalFormula)
    (u : M.W) : M.eval ψ.abs u = |M.eval ψ u| := rfl

/-- Kripke evaluation of `nsmul n ψ`. -/
@[simp, grind =] lemma eval_nsmul (M : BoundedKripkeModel.{u}) (n : ℕ) (ψ : PointedModalFormula)
    (u : M.W) : M.eval (ψ.nsmul n) u = n • M.eval ψ u := by
  induction n with
  | zero => simp
  | succ k ih => rw [PointedModalFormula.nsmul_succ, eval_add, ih, succ_nsmul]

/-- Every formula `φ` has a uniform bound `|M.eval φ w| ≤ r` across all worlds `w : M.W`. -/
theorem bounded_eval (M : BoundedKripkeModel.{u}) (φ : PointedModalFormula) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : M.W, M.eval φ w ∈ Set.Icc (-r) r := by
  suffices h : ∃ r : ℝ, 0 < r ∧ ∀ w : M.W, |M.eval φ w| ≤ r by
    obtain ⟨r, hr, hle⟩ := h
    exact ⟨r, hr, fun w ↦ abs_le.mp (hle w)⟩
  induction φ with
  | var j =>
    obtain ⟨r, hr, hmem⟩ := M.bounded j
    exact ⟨r, hr, fun w ↦ abs_le.mpr (hmem w)⟩
  | zero => exact ⟨1, one_pos, fun _ ↦ by norm_num⟩
  | point => exact ⟨1, one_pos, fun _ ↦ by norm_num⟩
  | add a b iha ihb =>
    obtain ⟨ra, hra, ha⟩ := iha
    obtain ⟨rb, hrb, hb⟩ := ihb
    refine ⟨ra + rb, add_pos hra hrb, fun w ↦ ?_⟩
    simpa [eval_add] using (abs_add_le _ _).trans (add_le_add (ha w) (hb w))
  | neg a iha =>
    obtain ⟨ra, hra, ha⟩ := iha
    exact ⟨ra, hra, fun w ↦ by simpa [eval_neg, abs_neg] using ha w⟩
  | sup a b iha ihb =>
    obtain ⟨ra, hra, ha⟩ := iha
    obtain ⟨rb, hrb, hb⟩ := ihb
    refine ⟨max ra rb, lt_of_lt_of_le hra (le_max_left _ _), fun w ↦ ?_⟩
    exact abs_le.mpr
      ⟨le_sup_of_le_left (neg_le.mp ((neg_le_abs (M.eval a w)).trans ((ha w).trans
          (le_max_left _ _)))),
       sup_le ((le_abs_self (M.eval a w)).trans ((ha w).trans (le_max_left _ _)))
          ((le_abs_self (M.eval b w)).trans ((hb w).trans (le_max_right _ _)))⟩
  | inf a b iha ihb =>
    obtain ⟨ra, hra, ha⟩ := iha
    obtain ⟨rb, hrb, hb⟩ := ihb
    refine ⟨max ra rb, lt_of_lt_of_le hra (le_max_left _ _), fun w ↦ ?_⟩
    exact abs_le.mpr
      ⟨le_inf (neg_le.mp ((neg_le_abs (M.eval a w)).trans ((ha w).trans (le_max_left _ _))))
          (neg_le.mp ((neg_le_abs (M.eval b w)).trans ((hb w).trans (le_max_right _ _)))),
       inf_le_of_left_le ((le_abs_self (M.eval a w)).trans ((ha w).trans (le_max_left _ _)))⟩
  | box a iha =>
    obtain ⟨ra, hra, ha⟩ := iha
    refine ⟨ra, hra, fun w ↦ ?_⟩
    change |sInf ((fun v ↦ M.eval a v) '' {v : M.W | M.rel w v})| ≤ ra
    rcases ({v : M.W | M.rel w v}).eq_empty_or_nonempty with hem | ⟨v₀, hv₀⟩
    · simp [hem, Real.sInf_empty, hra.le]
    · have hbd : BddBelow ((fun v ↦ M.eval a v) '' {v : M.W | M.rel w v}) :=
        ⟨-ra, fun y ⟨v, _, hv⟩ ↦ hv ▸ (abs_le.mp (ha v)).1⟩
      exact abs_le.mpr
        ⟨le_csInf ⟨M.eval a v₀, v₀, hv₀, rfl⟩ fun y ⟨v, _, hv⟩ ↦
            hv ▸ (abs_le.mp (ha v)).1,
          (csInf_le hbd ⟨v₀, hv₀, rfl⟩).trans (abs_le.mp (ha v₀)).2⟩

/-- Kripke evaluation of a substitution `subst σ ψ` equals evaluation in the pulled-back model. -/
theorem eval_subst (M : BoundedKripkeModel.{u}) (σ : ℕ → PointedModalFormula)
    (ψ : PointedModalFormula) (u : M.W) :
    M.eval (ψ.subst σ) u =
      ({ toKripkeFrame := M.toKripkeFrame
         val := fun w i ↦ M.eval (σ i) w
         bounded := fun i ↦ M.bounded_eval (σ i) } : BoundedKripkeModel.{u}).eval ψ u := by
  let Mσ : BoundedKripkeModel.{u} :=
    { toKripkeFrame := M.toKripkeFrame
      val := fun w i ↦ M.eval (σ i) w
      bounded := fun i ↦ M.bounded_eval (σ i) }
  suffices h : ∀ w : M.W, M.eval (ψ.subst σ) w = Mσ.eval ψ w from h u
  induction ψ with
  | var _ | zero | point => intro _; rfl
  | add _ _ ih1 ih2 => intro w; simp [ih1 w, ih2 w]
  | neg _ ih => intro w; simp [ih w]
  | sup _ _ ih1 ih2 => intro w; simp [ih1 w, ih2 w]
  | inf _ _ ih1 ih2 => intro w; simp [ih1 w, ih2 w]
  | box ψ ih =>
    intro w
    simp only [PointedModalFormula.subst_box, eval_box]
    congr 1; ext y; simp [Mσ, ih]

/-- Formula `φ` is *satisfied* at world `u` of `M` if `0 ≤ M.eval φ u`. -/
def Satisfies (M : BoundedKripkeModel.{u}) (u : M.W) (φ : PointedModalFormula) : Prop :=
  0 ≤ M.eval φ u

/-- Definitional unfolding of `BoundedKripkeModel.Satisfies`. -/
lemma satisfies_def (M : BoundedKripkeModel.{u}) (u : M.W) (φ : PointedModalFormula) :
    M.Satisfies u φ = (0 ≤ M.eval φ u) := rfl

/-- Unfolding characterization of `BoundedKripkeModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_iff (M : BoundedKripkeModel.{u}) (u : M.W)
    (φ : PointedModalFormula) : M.Satisfies u φ ↔ 0 ≤ M.eval φ u := Iff.rfl

end BoundedKripkeModel

/-- Kripke validity `⊨ φ`: `φ` is satisfied at every world of every bounded Kripke model. -/
def KripkeValid (φ : PointedModalFormula) : Prop :=
  ∀ (M : BoundedKripkeModel.{u}) (u : M.W), M.Satisfies u φ

/-- Definitional unfolding of `KripkeValid`. -/
lemma kripkeValid_def (φ : PointedModalFormula) :
    KripkeValid.{u} φ = ∀ (M : BoundedKripkeModel.{u}) (u : M.W), M.Satisfies u φ := rfl

/-- Unfolding characterization of `KripkeValid`. -/
@[simp, grind =] theorem kripkeValid_iff (φ : PointedModalFormula) :
    KripkeValid.{u} φ ↔ ∀ (M : BoundedKripkeModel.{u}) (u : M.W), M.Satisfies u φ := Iff.rfl

/-- Variety validity `mAb_p^- ⊨ φ ≥ 0`: `0 ≤ φ.evalAlg box p e` in every negatively pointed
modal Abelian $\ell$-group `(A, box, p)` and every assignment `e : ℕ → A`. -/
def VarietyValid (φ : PointedModalFormula) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (box : A → A) (p : A) [IsPointedModalAbelianLGroup box p],
    p ≤ 0 → ∀ e : ℕ → A, 0 ≤ φ.evalAlg box p e

/-- Definitional unfolding of `VarietyValid`. -/
lemma varietyValid_def (φ : PointedModalFormula) :
    VarietyValid.{u} φ =
      ∀ (A : Type u) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
        (box : A → A) (p : A) [IsPointedModalAbelianLGroup box p],
        p ≤ 0 → ∀ e : ℕ → A, 0 ≤ φ.evalAlg box p e := rfl

/-- Unfolding characterization of `VarietyValid`. -/
@[simp, grind =] theorem varietyValid_iff (φ : PointedModalFormula) :
    VarietyValid.{u} φ ↔
      ∀ (A : Type u) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
        (box : A → A) (p : A) [IsPointedModalAbelianLGroup box p],
        p ≤ 0 → ∀ e : ℕ → A, 0 ≤ φ.evalAlg box p e := Iff.rfl

/-- Infinitary algebraic derivability `⊢_∞ φ`: for all `n, k : ℕ`, the variety $\mathsf{mAb}_p^-$
validates `n • (φ^k ⊓ 0) - p ≥ 0`. -/
def InfinitaryDerivable (φ : PointedModalFormula) : Prop :=
  ∀ n k : ℕ, VarietyValid.{u} (.sub (.nsmul n (.inf (φ.substTrunc k) .zero)) .point)

/-- Definitional unfolding of `InfinitaryDerivable`. -/
lemma infinitaryDerivable_def (φ : PointedModalFormula) :
    InfinitaryDerivable.{u} φ =
      ∀ n k : ℕ, VarietyValid.{u} (.sub (.nsmul n (.inf (φ.substTrunc k) .zero)) .point) := rfl

/-- Unfolding characterization of `InfinitaryDerivable`. -/
@[simp, grind =] theorem infinitaryDerivable_iff (φ : PointedModalFormula) :
    InfinitaryDerivable.{u} φ ↔
      ∀ n k : ℕ, VarietyValid.{u} (.sub (.nsmul n (.inf (φ.substTrunc k) .zero)) .point) :=
  Iff.rfl

/-! ### Complex Algebras and Canonical Accessibility -/

/-- The complex algebra `bℝ_{-1}^W` of uniformly bounded real-valued functions on a Kripke frame
`F`. -/
abbrev ComplexAlgebra (F : KripkeFrame.{u}) : Type u :=
  AddSubgroup.boundedPi (fun _ : F.W ↦ (1 : ℝ))

/-- The distinguished negative strong unit of `ComplexAlgebra F`, given by the constant function
`-1`. -/
def complexPoint (F : KripkeFrame.{u}) : ComplexAlgebra F :=
  -(AddSubgroup.boundedPiUnit fun _ ↦ zero_le_one)

/-- Definitional unfolding of `complexPoint`. -/
lemma complexPoint_def (F : KripkeFrame.{u}) :
    complexPoint F = -(AddSubgroup.boundedPiUnit fun _ : F.W ↦ zero_le_one) := rfl

/-- Coordinatewise evaluation of `complexPoint F`. -/
@[simp, grind =] lemma coe_complexPoint (F : KripkeFrame.{u}) (u : F.W) :
    (complexPoint F : F.W → ℝ) u = -1 := rfl

/-- The modal operator `□_R` on `ComplexAlgebra F`, sending `f` to
`u ↦ sInf (f '' {v | F.rel u v})` (with `sInf ∅ = 0`). -/
noncomputable def complexBox (F : KripkeFrame.{u}) (f : ComplexAlgebra F) : ComplexAlgebra F :=
  ⟨fun u ↦ sInf ((f : F.W → ℝ) '' {v : F.W | F.rel u v}), by
    obtain ⟨n, hn⟩ := f.2
    refine ⟨n, fun u ↦ ?_⟩
    simp only [nsmul_eq_mul, mul_one] at hn ⊢
    rcases ({v : F.W | F.rel u v}).eq_empty_or_nonempty with hem | ⟨v₀, hv₀⟩
    · simp [hem, Real.sInf_empty]
    · have hbd : BddBelow ((f : F.W → ℝ) '' {v : F.W | F.rel u v}) :=
        ⟨-(n : ℝ), fun y ⟨v, _, hv⟩ ↦ hv ▸ (abs_le.mp (hn v)).1⟩
      exact abs_le.mpr
        ⟨le_csInf ⟨(f : F.W → ℝ) v₀, v₀, hv₀, rfl⟩ fun y ⟨v, _, hv⟩ ↦
            hv ▸ (abs_le.mp (hn v)).1,
          (csInf_le hbd ⟨v₀, hv₀, rfl⟩).trans (abs_le.mp (hn v₀)).2⟩⟩

/-- Coordinatewise evaluation of `complexBox F f`. -/
@[simp, grind =] lemma coe_complexBox (F : KripkeFrame.{u}) (f : ComplexAlgebra F) (u : F.W) :
    (complexBox F f : F.W → ℝ) u = sInf ((f : F.W → ℝ) '' {v : F.W | F.rel u v}) := rfl

end KripkeSemantics

/-- Canonical accessibility relation `u R_□ v` on `PointedLatticeAddMonoidHom A ℝ p (-1)`:
`∀ a : A, 0 ≤ u (box a) → 0 ≤ v a`. -/
def canonicalRel {A : Type*} [AddZeroClass A] [Lattice A] (box : A → A) (p : A)
    (u v : PointedLatticeAddMonoidHom A ℝ p (-1)) : Prop :=
  ∀ a : A, 0 ≤ u (box a) → 0 ≤ v a

/-- Definitional unfolding of `canonicalRel`. -/
lemma canonicalRel_def {A : Type*} [AddZeroClass A] [Lattice A] (box : A → A) (p : A)
    (u v : PointedLatticeAddMonoidHom A ℝ p (-1)) :
    canonicalRel box p u v = (∀ a : A, 0 ≤ u (box a) → 0 ≤ v a) := rfl

/-- Characterization of `canonicalRel`. -/
@[simp, grind =] theorem canonicalRel_iff {A : Type*} [AddZeroClass A] [Lattice A] (box : A → A)
    (p : A) (u v : PointedLatticeAddMonoidHom A ℝ p (-1)) :
    canonicalRel box p u v ↔ ∀ a : A, 0 ≤ u (box a) → 0 ≤ v a := Iff.rfl

end Papers.arxiv_2606_31882
