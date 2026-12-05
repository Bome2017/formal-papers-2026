module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark V. Lawson, "Some étale groupoids as
   groupoids of fractions", arXiv:2609.34813, https://arxiv.org/abs/2609.34813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Set.Basic
public import TauCeti.CategoryTheory.Category.QuiverTotal

/-!
# Right Partial Monoid Actions and the Category $C(X, M)$

This module formalizes the algebraic constructions on right partial actions of a monoid $M$ on a
set $X$ and their associated categories $C(X, M)$ from Section 2 of Mark V. Lawson's preprint
*"Some étale groupoids as groupoids of fractions"* (`arXiv:2609.34813`):

1. **Partial right operations and triple carriers**: `PartialOp X M` models a partial map
   $X * M \to X$ with everywhere-defined identity $(x, 1) \mapsto x$, slice domains `domSet`,
   slice images `imSet`, induced maps `inducedMap`, triple carrier `PartialTriple P` ($C(X, M)$
   as a subtype of $X \times M \times X$), and the categorical object/hom wrapper
   `PartialActionCat P`.
2. **Partial actions and category characterization**: `PartialOp.IsPartialAction` formalizes weak
   partial associativity $\exists (x \cdot a) \cdot b \implies \exists x \cdot (ab) \land
   (x \cdot a) \cdot b = x \cdot (ab)$, and proves that $C(X, M)$ is a category under
   $(x, a, y)(y, b, z) = (x, ab, z)$ if and only if $P$ is a partial action
   (`isPartialAction_iff_triple_mulClosed`, `isPartialAction_iff_exists_category_comp`,
   `PartialActionCat.instCategory`).
3. **Cancellativity**: `IsCancellativeCategory` formalizes cancellative categories (every morphism
   is both `Mono` and `Epi`) and proves that $C(X, M)$ is cancellative whenever $M$ is
   cancellative (`instIsCancellativeCategoryPartialActionCat`).
4. **Strongly partial actions, directedness, and left reversibility**:
   `PartialOp.IsStronglyPartialAction` strengthens the implication to an equivalence
   $\exists (x \cdot a) \cdot b \iff \exists x \cdot (ab)$, `IsLeftReversibleCategory` formalizes
   $a C \cap b C \neq \emptyset$ for morphisms with common domain,
   `isLeftReversibleCategory_iff` translates left reversibility of $C(X, M)$ into monoid-level
   witnesses, `PartialOp.IsDirectedPartialAction` implies left reversibility of $C(X, M)$
   (`isLeftReversibleCategory_of_isDirected`), and global actions of left reversible monoids yield
   left reversible categories (`isLeftReversibleCategory_of_isGlobalAction`,
   `PartialOp.ofRightMulAction`).
5. **Non-degenerate witnesses**: concrete instantiations on the global shift action of
   `Multiplicative ℕ` on `ℕ → Bool`, the non-global directed strongly partial subtraction action of
   `Multiplicative ℕ` on `ℕ`, and a non-strong partial action separating `IsPartialAction` from
   `IsStronglyPartialAction`.

## Main declarations

- `PartialOp`, `PartialOp.domSet`, `PartialOp.imSet`, `PartialOp.inducedMap`: partial right
  monoid operations, slice domains, slice images, and induced functions $f_m$.
- `PartialTriple`, `PartialActionCat`, `PartialActionCat.Hom`: triple and categorical
  presentations of $C(X, M)$.
- `PartialOp.IsPartialAction`, `PartialActionCat.instCategory`,
  `isPartialAction_iff_triple_mulClosed`, `isPartialAction_iff_exists_category_comp`:
  partial actions and their categorical characterization.
- `IsCancellativeCategory`, `instIsCancellativeCategoryPartialActionCat`: cancellative categories
  and cancellativity of $C(X, M)$.
- `PartialOp.IsStronglyPartialAction`, `IsLeftReversibleCategory`, `IsLeftReversibleMonoid`,
  `isLeftReversibleCategory_iff`, `PartialOp.IsDirectedPartialAction`,
  `isLeftReversibleCategory_of_isDirected`, `PartialOp.IsGlobalAction`,
  `isLeftReversibleCategory_of_isGlobalAction`, `PartialOp.ofRightMulAction`:
  strongly partial, directed, and global actions and left reversibility of $C(X, M)$.

## Source correspondence

- `PMA.tex` (`arXiv:2609.34813`, lines 100–257):
  - Section 1 (`PMA.tex` lines 114–115): `IsCancellativeCategory`.
  - Section 2 (`PMA.tex` lines 133–178): `PartialOp`, `PartialTriple`, `PartialActionCat`,
    `PartialOp.IsPartialAction`, `PartialOp.domSet`, `PartialOp.imSet`, `PartialOp.inducedMap`.
  - Lemma `lem:one` (`PMA.tex` lines 155–157): `isPartialAction_iff_triple_mulClosed`,
    `isPartialAction_iff_exists_category_comp`, `PartialActionCat.instCategory`.
  - Lemma `lem:two` (`PMA.tex` lines 187–189): `instIsCancellativeCategoryPartialActionCat`,
    `isCancellativeCategory_of_isCancelMul`.
  - Strongly partial actions and left reversibility (`PMA.tex` lines 197–207):
    `PartialOp.IsStronglyPartialAction`, `IsLeftReversibleCategory`, `IsLeftReversibleMonoid`.
  - Lemma `lem:ten` (`PMA.tex` lines 210–213): `isLeftReversibleCategory_iff` (note the proof
    prose at lines 231–232 accidentally writes "right reversible" for the defined left
    reversibility; the statement and actual proof establish left reversibility, and in fact only
    `IsPartialAction` is needed for the equivalence itself).
  - Directed actions and Proposition `prop:three` (`PMA.tex` lines 244–252):
    `PartialOp.IsDirectedPartialAction`, `instIsLeftReversibleCategoryOfIsDirected`,
    `isLeftReversibleCategory_of_isDirected`.
  - Remark `rem:trump` (`PMA.tex` lines 255–257): `PartialOp.IsGlobalAction`,
    `isLeftReversibleCategory_of_isGlobalAction`, `isLeftReversibleCategory_of_isGlobalAction'`,
    `PartialOp.ofRightMulAction`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2609_34813

universe u v

/-! ### 1. Partial Right Operations, Slice Domains, Images, and $C(X, M)$ -/

/-- A right partial operation of a monoid `M` on a set `X`, modelling a subset
`X * M ⊆ X × M` and a function `f : X * M → X` such that `(x, 1) ∈ X * M` and `x · 1 = x`
for all `x : X`. -/
structure PartialOp (X : Type v) (M : Type u) [Monoid M] where
  /-- Predicate recording whether `x · m` is defined, i.e. `(x, m) ∈ X * M`. -/
  dom : X → M → Prop
  /-- Action map `(x, m) ↦ x · m` on the domain of definition. -/
  act : ∀ (x : X) (m : M), dom x m → X
  /-- The identity `1 : M` is everywhere defined. -/
  dom_one : ∀ x : X, dom x 1
  /-- The identity `1 : M` acts as the identity on `X`. -/
  act_one : ∀ x : X, act x 1 (dom_one x) = x

namespace PartialOp

section Basic

variable {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)

/-- Proof irrelevance for `PartialOp.act`. -/
@[simp]
theorem act_congr_proof {x : X} {m : M} (h₁ h₂ : P.dom x m) :
    P.act x m h₁ = P.act x m h₂ :=
  rfl

/-- Congruence for `PartialOp.act` along equalities of the point and monoid element. -/
theorem act_congr {P : PartialOp X M} {x x' : X} {m m' : M} (hx : x = x') (hm : m = m')
    (h : P.dom x m) (h' : P.dom x' m') : P.act x m h = P.act x' m' h' := by
  subst hx hm
  rfl

/-- Acting by `1 : M` fixes every `x : X`, independently of the domain proof. -/
@[simp, grind =]
theorem act_one_eq (x : X) (h : P.dom x 1 := P.dom_one x) : P.act x 1 h = x :=
  P.act_one x

/-- The slice domain `{x : X | P.dom x m}` of elements on which `m : M` is defined. -/
def domSet (m : M) : Set X := {x : X | P.dom x m}

/-- Definitional unfolding of `PartialOp.domSet`. -/
theorem domSet_def (m : M) : P.domSet m = {x : X | P.dom x m} :=
  rfl

@[simp, grind =]
theorem mem_domSet {m : M} {x : X} : x ∈ P.domSet m ↔ P.dom x m :=
  Iff.rfl

@[simp, grind =]
theorem domSet_one : P.domSet 1 = Set.univ :=
  Set.eq_univ_iff_forall.mpr P.dom_one

/-- The slice image `{y : X | ∃ x (h : P.dom x m), P.act x m h = y}` of `m : M`. -/
def imSet (m : M) : Set X := {y : X | ∃ (x : X) (h : P.dom x m), P.act x m h = y}

/-- Definitional unfolding of `PartialOp.imSet`. -/
theorem imSet_def (m : M) :
    P.imSet m = {y : X | ∃ (x : X) (h : P.dom x m), P.act x m h = y} :=
  rfl

@[simp, grind =]
theorem mem_imSet {m : M} {y : X} :
    y ∈ P.imSet m ↔ ∃ (x : X) (h : P.dom x m), P.act x m h = y :=
  Iff.rfl

/-- Any defined image `x · m` lies in `imSet m`. -/
theorem act_mem_imSet {x : X} {m : M} (h : P.dom x m) : P.act x m h ∈ P.imSet m :=
  ⟨x, h, rfl⟩

@[simp, grind =]
theorem imSet_one : P.imSet 1 = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun y ↦ ⟨y, P.dom_one y, P.act_one y⟩

/-- The induced map `f_m : dom(m) → im(m)` sending `x` to `x · m`. -/
def inducedMap (m : M) : P.domSet m → P.imSet m :=
  fun x ↦ ⟨P.act x.1 m x.2, x.1, x.2, rfl⟩

/-- Definitional unfolding of `PartialOp.inducedMap`. -/
theorem inducedMap_def (m : M) (x : P.domSet m) :
    P.inducedMap m x = ⟨P.act x.1 m x.2, x.1, x.2, rfl⟩ :=
  rfl

@[simp, grind =]
theorem coe_inducedMap_apply (m : M) (x : P.domSet m) :
    (P.inducedMap m x : X) = P.act x.1 m x.2 :=
  rfl

/-- The induced map `f_m : dom(m) → im(m)` is surjective. -/
theorem inducedMap_surjective (m : M) : Function.Surjective (P.inducedMap m) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

@[grind =]
theorem coe_inducedMap_one (x : P.domSet 1) : (P.inducedMap 1 x : X) = x.1 :=
  P.act_one x.1

end Basic

end PartialOp

section Carriers

variable {X : Type v} {M : Type u} [Monoid M]

/-- The set `C(X, M)` realized as the subtype of triples `(x, m, y) ∈ X × M × X`
such that `∃ x · m` and `x · m = y`. -/
def PartialTriple (P : PartialOp X M) : Type (max u v) :=
  {t : X × M × X // ∃ h : P.dom t.1 t.2.1, P.act t.1 t.2.1 h = t.2.2}

namespace PartialTriple

variable {P : PartialOp X M}

/-- Definitional unfolding of `PartialTriple`. -/
theorem partialTriple_def (P : PartialOp X M) :
    PartialTriple P =
      {t : X × M × X // ∃ h : P.dom t.1 t.2.1, P.act t.1 t.2.1 h = t.2.2} :=
  rfl

/-- Construct a triple `(x, m, y) ∈ C(X, M)` from a proof `P.dom x m` and `P.act x m h = y`. -/
def mk (x : X) (m : M) (y : X) (h : P.dom x m) (hy : P.act x m h = y) : PartialTriple P :=
  ⟨(x, m, y), h, hy⟩

/-- Construct the triple `(x, m, x · m) ∈ C(X, M)` from `h : P.dom x m`. -/
def mk' (x : X) (m : M) (h : P.dom x m) : PartialTriple P :=
  ⟨(x, m, P.act x m h), h, rfl⟩

/-- Source coordinate `x` of a triple `(x, m, y) ∈ C(X, M)`. -/
def domObj (t : PartialTriple P) : X := t.1.1

/-- Monoid coordinate `m` of a triple `(x, m, y) ∈ C(X, M)`. -/
def m (t : PartialTriple P) : M := t.1.2.1

/-- Target coordinate `y` of a triple `(x, m, y) ∈ C(X, M)`. -/
def codObj (t : PartialTriple P) : X := t.1.2.2

/-- Witness that `t.m` is defined at `t.domObj` and evaluates to `t.codObj`. -/
theorem act_eq (t : PartialTriple P) :
    ∃ h : P.dom t.domObj t.m, P.act t.domObj t.m h = t.codObj :=
  t.2

@[simp, grind =]
theorem mk_domObj (x : X) (m : M) (y : X) (h : P.dom x m) (hy : P.act x m h = y) :
    (mk x m y h hy).domObj = x :=
  rfl

@[simp, grind =]
theorem mk_m (x : X) (m : M) (y : X) (h : P.dom x m) (hy : P.act x m h = y) :
    (mk x m y h hy).m = m :=
  rfl

@[simp, grind =]
theorem mk_codObj (x : X) (m : M) (y : X) (h : P.dom x m) (hy : P.act x m h = y) :
    (mk x m y h hy).codObj = y :=
  rfl

@[simp, grind =]
theorem mk'_domObj (x : X) (m : M) (h : P.dom x m) : (mk' x m h).domObj = x :=
  rfl

@[simp, grind =]
theorem mk'_m (x : X) (m : M) (h : P.dom x m) : (mk' x m h).m = m :=
  rfl

@[simp, grind =]
theorem mk'_codObj (x : X) (m : M) (h : P.dom x m) : (mk' x m h).codObj = P.act x m h :=
  rfl

/-- Extensionality for triples in `C(X, M)`. -/
@[ext]
theorem ext {s t : PartialTriple P} (h₁ : s.domObj = t.domObj) (h₂ : s.m = t.m)
    (h₃ : s.codObj = t.codObj) : s = t :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- The identity triple `(x, 1, x) ∈ C(X, M)`. -/
def id (P : PartialOp X M) (x : X) : PartialTriple P :=
  ⟨(x, 1, x), P.dom_one x, P.act_one x⟩

@[simp, grind =]
theorem id_domObj (x : X) : (id P x).domObj = x :=
  rfl

@[simp, grind =]
theorem id_m (x : X) : (id P x).m = 1 :=
  rfl

@[simp, grind =]
theorem id_codObj (x : X) : (id P x).codObj = x :=
  rfl

/-- The domain identity `d(x, m, y) = (x, 1, x)` of a triple in `C(X, M)`. -/
def domId (t : PartialTriple P) : PartialTriple P :=
  id P t.domObj

/-- The range identity `r(x, m, y) = (y, 1, y)` of a triple in `C(X, M)`. -/
def codId (t : PartialTriple P) : PartialTriple P :=
  id P t.codObj

@[simp, grind =]
theorem domId_domObj (t : PartialTriple P) : t.domId.domObj = t.domObj :=
  rfl

@[simp, grind =]
theorem domId_m (t : PartialTriple P) : t.domId.m = 1 :=
  rfl

@[simp, grind =]
theorem domId_codObj (t : PartialTriple P) : t.domId.codObj = t.domObj :=
  rfl

@[simp, grind =]
theorem codId_domObj (t : PartialTriple P) : t.codId.domObj = t.codObj :=
  rfl

@[simp, grind =]
theorem codId_m (t : PartialTriple P) : t.codId.m = 1 :=
  rfl

@[simp, grind =]
theorem codId_codObj (t : PartialTriple P) : t.codId.codObj = t.codObj :=
  rfl

/-- Closure of `C(X, M)` under the multiplication `(x, a, y)(y, b, z) = (x, ab, z)`. -/
def mulClosed (P : PartialOp X M) : Prop :=
  ∀ s t : PartialTriple P, s.codObj = t.domObj →
    ∃ h : P.dom s.domObj (s.m * t.m), P.act s.domObj (s.m * t.m) h = t.codObj

theorem mulClosed_def (P : PartialOp X M) :
    mulClosed P =
      (∀ s t : PartialTriple P, s.codObj = t.domObj →
        ∃ h : P.dom s.domObj (s.m * t.m), P.act s.domObj (s.m * t.m) h = t.codObj) :=
  rfl

end PartialTriple

/-- The object type of the category `C(X, M)` associated to `P : PartialOp X M`. -/
@[ext]
structure PartialActionCat (P : PartialOp X M) : Type v where
  /-- Wrap a point of `X` as an object of `C(X, M)`. -/
  ofX ::
  /-- Underlying point of `X`. -/
  toX : X

namespace PartialActionCat

variable (P : PartialOp X M)

/-- Canonical equivalence between the object type of `C(X, M)` and `X`. -/
def equivX : PartialActionCat P ≃ X where
  toFun := toX
  invFun := ofX
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivX_apply (x : PartialActionCat P) : equivX P x = x.toX :=
  rfl

@[simp, grind =]
theorem equivX_symm_apply (x : X) : (equivX P).symm x = ofX x :=
  rfl

/-- Morphisms from `x` to `y` in `C(X, M)` are monoid elements `m : M` defined at `x`
that carry `x` to `y`. -/
@[ext]
structure Hom {P : PartialOp X M} (x y : PartialActionCat P) : Type u where
  /-- The monoid element labelling the morphism `(x, m, y)`. -/
  m : M
  /-- Witness that `x · m` is defined and equals `y`. -/
  act_eq : ∃ h : P.dom x.toX m, P.act x.toX m h = y.toX

/-- Quiver structure on `PartialActionCat P`, available prior to partial associativity. -/
instance instQuiver : Quiver (PartialActionCat P) where
  Hom x y := Hom x y

/-- Construct a morphism in `C(X, M)` from `m : M`, `h : P.dom x.toX m`, and
`P.act x.toX m h = y.toX`. -/
def homMk {P : PartialOp X M} {x y : PartialActionCat P} (m : M) (h : P.dom x.toX m)
    (hy : P.act x.toX m h = y.toX) : x ⟶ y :=
  ⟨m, h, hy⟩

/-- Construct the morphism `(x, m, x · m)` in `C(X, M)` from `h : P.dom x.toX m`. -/
def homOf {P : PartialOp X M} (x : PartialActionCat P) (m : M) (h : P.dom x.toX m) :
    x ⟶ ofX (P.act x.toX m h) :=
  ⟨m, h, rfl⟩

/-- The identity morphism `(x, 1, x)` in `C(X, M)`. -/
def idHom {P : PartialOp X M} (x : PartialActionCat P) : x ⟶ x :=
  ⟨1, P.dom_one x.toX, P.act_one x.toX⟩

@[simp, grind =]
theorem homMk_m {P : PartialOp X M} {x y : PartialActionCat P} (m : M) (h : P.dom x.toX m)
    (hy : P.act x.toX m h = y.toX) : (homMk m h hy).m = m :=
  rfl

@[simp, grind =]
theorem homOf_m {P : PartialOp X M} (x : PartialActionCat P) (m : M) (h : P.dom x.toX m) :
    (homOf x m h).m = m :=
  rfl

@[simp, grind =]
theorem idHom_m {P : PartialOp X M} (x : PartialActionCat P) : (idHom x).m = 1 :=
  rfl

/-- Extensionality for morphisms in `C(X, M)`. -/
theorem hom_ext {P : PartialOp X M} {x y : PartialActionCat P} {f g : x ⟶ y}
    (h : f.m = g.m) : f = g :=
  Hom.ext h

/-- Canonical bijection between total arrows `Quiver.Total (PartialActionCat P)` and
triples `PartialTriple P`. -/
def totalEquivTriple : Quiver.Total (PartialActionCat P) ≃ PartialTriple P where
  toFun a := ⟨(a.left.toX, a.hom.m, a.right.toX), a.hom.act_eq⟩
  invFun t := ⟨ofX t.domObj, ofX t.codObj, ⟨t.m, t.act_eq⟩⟩
  left_inv a := by cases a; rfl
  right_inv t := by ext <;> rfl

@[simp, grind =]
theorem totalEquivTriple_apply_domObj (a : Quiver.Total (PartialActionCat P)) :
    (totalEquivTriple P a).domObj = a.left.toX :=
  rfl

@[simp, grind =]
theorem totalEquivTriple_apply_m (a : Quiver.Total (PartialActionCat P)) :
    (totalEquivTriple P a).m = a.hom.m :=
  rfl

@[simp, grind =]
theorem totalEquivTriple_apply_codObj (a : Quiver.Total (PartialActionCat P)) :
    (totalEquivTriple P a).codObj = a.right.toX :=
  rfl

@[simp, grind =]
theorem totalEquivTriple_symm_apply_left (t : PartialTriple P) :
    ((totalEquivTriple P).symm t).left = ofX t.domObj :=
  rfl

@[simp, grind =]
theorem totalEquivTriple_symm_apply_right (t : PartialTriple P) :
    ((totalEquivTriple P).symm t).right = ofX t.codObj :=
  rfl

@[simp, grind =]
theorem totalEquivTriple_symm_apply_hom_m (t : PartialTriple P) :
    ((totalEquivTriple P).symm t).hom.m = t.m :=
  rfl

/-- Construct a total arrow in `Quiver.Total (PartialActionCat P)` from `x : X`, `m : M`, and
`h : P.dom x m`. -/
def totalMk (x : X) (m : M) (h : P.dom x m) : Quiver.Total (PartialActionCat P) :=
  ⟨ofX x, ofX (P.act x m h), homOf (ofX x) m h⟩

@[simp, grind =]
theorem totalMk_left (x : X) (m : M) (h : P.dom x m) :
    (totalMk P x m h).left = ofX x :=
  rfl

@[simp, grind =]
theorem totalMk_right (x : X) (m : M) (h : P.dom x m) :
    (totalMk P x m h).right = ofX (P.act x m h) :=
  rfl

@[simp, grind =]
theorem totalMk_hom_m (x : X) (m : M) (h : P.dom x m) :
    (totalMk P x m h).hom.m = m :=
  rfl

/-- Two total arrows in `PartialActionCat P` with equal sources and equal monoid labels are
equal. -/
theorem total_ext_of_left_m {P : PartialOp X M} {a b : Quiver.Total (PartialActionCat P)}
    (hl : a.left = b.left) (hm : a.hom.m = b.hom.m) : a = b := by
  obtain ⟨x₁, y₁, ⟨m₁, h₁, hy₁⟩⟩ := a
  obtain ⟨x₂, y₂, ⟨m₂, h₂, hy₂⟩⟩ := b
  dsimp only at hl hm
  subst hl hm
  have hy : y₁ = y₂ := PartialActionCat.ext (hy₁.symm.trans hy₂)
  subst hy
  rfl

end PartialActionCat

end Carriers

/-! ### 2. Partial Actions and the Category $C(X, M)$ -/

namespace PartialOp

variable {X : Type v} {M : Type u} [Monoid M]

/-- A right partial operation `P` is a *partial action* of `M` on `X` if whenever
`(x · a) · b` is defined, `x · (ab)` is defined and equals `(x · a) · b`. -/
class IsPartialAction (P : PartialOp X M) : Prop where
  /-- If `(x · a) · b` is defined, then `x · (a * b)` is defined. -/
  dom_mul : ∀ {x : X} {a b : M} (ha : P.dom x a), P.dom (P.act x a ha) b → P.dom x (a * b)
  /-- If `(x · a) · b` is defined, then `x · (a * b) = (x · a) · b`. -/
  act_mul : ∀ {x : X} {a b : M} (ha : P.dom x a) (hb : P.dom (P.act x a ha) b),
    P.act x (a * b) (dom_mul ha hb) = P.act (P.act x a ha) b hb

/-- Equivalence between `P.IsPartialAction` and the direct existential formulation. -/
theorem isPartialAction_iff (P : PartialOp X M) :
    P.IsPartialAction ↔
      ∀ (x : X) (a b : M) (ha : P.dom x a) (hb : P.dom (P.act x a ha) b),
        ∃ hab : P.dom x (a * b), P.act x (a * b) hab = P.act (P.act x a ha) b hb := by
  constructor
  · intro _ x a b ha hb
    exact ⟨IsPartialAction.dom_mul ha hb, IsPartialAction.act_mul ha hb⟩
  · intro h
    refine ⟨fun {x a b} ha hb ↦ (h x a b ha hb).1, fun {x a b} ha hb ↦ (h x a b ha hb).2⟩

end PartialOp

section CategoryStructure

variable {X : Type v} {M : Type u} [Monoid M] {P : PartialOp X M}

/-- When `M` acts partially on `X`, `C(X, M)` forms a category under
`(x, a, y)(y, b, z) = (x, ab, z)` with identities `(x, 1, x)`. -/
instance PartialActionCat.instCategory [P.IsPartialAction] : Category (PartialActionCat P) where
  id x := PartialActionCat.idHom x
  comp {x y z} f g := by
    refine ⟨f.m * g.m, ?_⟩
    obtain ⟨hf, hfy⟩ := f.act_eq
    obtain ⟨hg, hgz⟩ := g.act_eq
    have hg' : P.dom (P.act x.toX f.m hf) g.m := hfy ▸ hg
    refine ⟨PartialOp.IsPartialAction.dom_mul hf hg', ?_⟩
    rw [PartialOp.IsPartialAction.act_mul hf hg']
    have hcongr := PartialOp.act_congr hfy rfl hg' hg
    exact hcongr.trans hgz
  id_comp f := PartialActionCat.hom_ext (one_mul f.m)
  comp_id f := PartialActionCat.hom_ext (mul_one f.m)
  assoc f g h := PartialActionCat.hom_ext (mul_assoc f.m g.m h.m)

namespace PartialActionCat

@[simp, grind =]
theorem id_m [P.IsPartialAction] (x : PartialActionCat P) : (𝟙 x : x ⟶ x).m = 1 :=
  rfl

@[simp, grind =]
theorem comp_m [P.IsPartialAction] {x y z : PartialActionCat P} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).m = f.m * g.m :=
  rfl

@[simp, grind =]
theorem eqToHom_m [P.IsPartialAction] {x y : PartialActionCat P} (h : x = y) :
    (eqToHom h).m = 1 := by
  subst h
  rfl

@[simp, grind =]
theorem total_comp_m [P.IsPartialAction] (a b : Quiver.Total (PartialActionCat P))
    (h : a.right = b.left) :
    (a.comp b h).hom.m = a.hom.m * b.hom.m := by
  rw [Quiver.Total.comp_def]
  simp

end PartialActionCat

namespace PartialTriple

/-- Multiplication `(x, a, y)(y, b, z) = (x, ab, z)` on triples in `C(X, M)` for a partial
action. -/
def mul [P.IsPartialAction] (s t : PartialTriple P) (h : s.codObj = t.domObj) :
    PartialTriple P := by
  refine ⟨(s.domObj, s.m * t.m, t.codObj), ?_⟩
  obtain ⟨hs, hsy⟩ := s.act_eq
  obtain ⟨ht, htz⟩ := t.act_eq
  have ht' : P.dom (P.act s.domObj s.m hs) t.m := (hsy.trans h) ▸ ht
  refine ⟨PartialOp.IsPartialAction.dom_mul hs ht', ?_⟩
  rw [PartialOp.IsPartialAction.act_mul hs ht']
  exact (PartialOp.act_congr (hsy.trans h) rfl ht' ht).trans htz

@[simp, grind =]
theorem mul_domObj [P.IsPartialAction] (s t : PartialTriple P) (h : s.codObj = t.domObj) :
    (s.mul t h).domObj = s.domObj :=
  rfl

@[simp, grind =]
theorem mul_m [P.IsPartialAction] (s t : PartialTriple P) (h : s.codObj = t.domObj) :
    (s.mul t h).m = s.m * t.m :=
  rfl

@[simp, grind =]
theorem mul_codObj [P.IsPartialAction] (s t : PartialTriple P) (h : s.codObj = t.domObj) :
    (s.mul t h).codObj = t.codObj :=
  rfl

@[simp]
theorem domId_mul [P.IsPartialAction] (t : PartialTriple P) :
    t.domId.mul t rfl = t := by
  ext
  · rfl
  · change 1 * t.m = t.m
    exact one_mul t.m
  · rfl

@[simp]
theorem mul_codId [P.IsPartialAction] (t : PartialTriple P) :
    t.mul t.codId rfl = t := by
  ext
  · rfl
  · change t.m * 1 = t.m
    exact mul_one t.m
  · rfl

theorem id_mul [P.IsPartialAction] (x : X) (t : PartialTriple P) (h : x = t.domObj) :
    (id P x).mul t h = t := by
  ext
  · exact h
  · change 1 * t.m = t.m
    exact one_mul t.m
  · rfl

@[simp]
theorem mul_id [P.IsPartialAction] (t : PartialTriple P) (x : X) (h : t.codObj = x) :
    t.mul (id P x) h = t := by
  ext
  · rfl
  · change t.m * 1 = t.m
    exact mul_one t.m
  · exact h.symm

theorem mul_assoc [P.IsPartialAction] (r s t : PartialTriple P) (hrs : r.codObj = s.domObj)
    (hst : s.codObj = t.domObj) :
    (r.mul s hrs).mul t hst = r.mul (s.mul t hst) hrs := by
  ext
  · rfl
  · change (r.m * s.m) * t.m = r.m * (s.m * t.m)
    exact _root_.mul_assoc r.m s.m t.m
  · rfl

@[simp]
theorem totalEquivTriple_comp [P.IsPartialAction] (a b : Quiver.Total (PartialActionCat P))
    (h : a.right = b.left) :
    PartialActionCat.totalEquivTriple P (a.comp b h) =
      (PartialActionCat.totalEquivTriple P a).mul (PartialActionCat.totalEquivTriple P b)
        (congrArg PartialActionCat.toX h) := by
  ext
  · rw [PartialActionCat.totalEquivTriple_apply_domObj, Quiver.Total.comp_left]
    rfl
  · rw [PartialActionCat.totalEquivTriple_apply_m, PartialActionCat.total_comp_m]
    rfl
  · rw [PartialActionCat.totalEquivTriple_apply_codObj, Quiver.Total.comp_right]
    rfl

end PartialTriple

/-- **Characterization of partial actions (triple closure).** The triple set `C(X, M)` is closed
under Lawson's partial multiplication `(x, a, y)(y, b, z) = (x, ab, z)` if and only if `P` is a
partial action. -/
theorem isPartialAction_iff_triple_mulClosed (P : PartialOp X M) :
    P.IsPartialAction ↔ PartialTriple.mulClosed P := by
  constructor
  · intro hP s t hst
    exact (PartialTriple.mul s t hst).act_eq
  · intro hclosed
    refine (PartialOp.isPartialAction_iff P).mpr fun x a b ha hb ↦ ?_
    exact hclosed (PartialTriple.mk' x a ha) (PartialTriple.mk' (P.act x a ha) b hb) rfl

/-- **Characterization of partial actions (categorical composition).** `C(X, M)` admits a
category composition extending `PartialActionCat.idHom` with `(comp f g).m = f.m * g.m` if and
only if `P` is a partial action. -/
theorem isPartialAction_iff_exists_category_comp (P : PartialOp X M) :
    P.IsPartialAction ↔
      ∃ comp : ∀ {x y z : PartialActionCat P}, (x ⟶ y) → (y ⟶ z) → (x ⟶ z),
        (∀ {x y z : PartialActionCat P} (f : x ⟶ y) (g : y ⟶ z),
          (comp f g).m = f.m * g.m) ∧
        (∀ {x y : PartialActionCat P} (f : x ⟶ y),
          comp (PartialActionCat.idHom x) f = f) ∧
        (∀ {x y : PartialActionCat P} (f : x ⟶ y),
          comp f (PartialActionCat.idHom y) = f) ∧
        (∀ {w x y z : PartialActionCat P} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z),
          comp (comp f g) h = comp f (comp g h)) := by
  constructor
  · intro _
    exact ⟨fun f g ↦ f ≫ g, fun f g ↦ rfl, Category.id_comp, Category.comp_id, Category.assoc⟩
  · rintro ⟨comp, hcomp, -, -, -⟩
    refine (PartialOp.isPartialAction_iff P).mpr fun x a b ha hb ↦ ?_
    let f : PartialActionCat.ofX x ⟶ PartialActionCat.ofX (P.act x a ha) :=
      PartialActionCat.homOf (PartialActionCat.ofX x) a ha
    let g : PartialActionCat.ofX (P.act x a ha) ⟶
        PartialActionCat.ofX (P.act (P.act x a ha) b hb) :=
      PartialActionCat.homOf (PartialActionCat.ofX (P.act x a ha)) b hb
    obtain ⟨hab, hact⟩ := (comp f g).act_eq
    have hm : (comp f g).m = a * b := hcomp f g
    refine ⟨hm ▸ hab, ?_⟩
    exact (PartialOp.act_congr rfl hm.symm (hm ▸ hab) hab).trans hact

end CategoryStructure

/-! ### 3. Cancellative Categories and Cancellativity of $C(X, M)$ -/

/-- A category `C` is *cancellative* if whenever `a ≫ b = a ≫ c` then `b = c`, and whenever
`b ≫ a = c ≫ a` then `b = c`. -/
class IsCancellativeCategory (C : Type u) [Category.{v} C] : Prop where
  /-- Left cancellation: `a ≫ b = a ≫ c → b = c`. -/
  left_cancel : ∀ {x y z : C} (a : x ⟶ y) {b c : y ⟶ z}, a ≫ b = a ≫ c → b = c
  /-- Right cancellation: `b ≫ a = c ≫ a → b = c`. -/
  right_cancel : ∀ {x y z : C} {b c : x ⟶ y} (a : y ⟶ z), b ≫ a = c ≫ a → b = c

section Cancellative

variable {C : Type u} [Category.{v} C]

/-- In a cancellative category, every morphism is a monomorphism. -/
theorem IsCancellativeCategory.mono [IsCancellativeCategory C] {x y : C} (a : x ⟶ y) :
    Mono a where
  right_cancellation _ _ h := IsCancellativeCategory.right_cancel a h

/-- In a cancellative category, every morphism is an epimorphism. -/
theorem IsCancellativeCategory.epi [IsCancellativeCategory C] {x y : C} (a : x ⟶ y) :
    Epi a where
  left_cancellation _ _ h := IsCancellativeCategory.left_cancel a h

/-- A category is cancellative if and only if every morphism is both a monomorphism and an
epimorphism. -/
theorem isCancellativeCategory_iff_forall_mono_epi :
    IsCancellativeCategory C ↔ ∀ {x y : C} (a : x ⟶ y), Mono a ∧ Epi a := by
  constructor
  · intro _ x y a
    exact ⟨IsCancellativeCategory.mono a, IsCancellativeCategory.epi a⟩
  · intro h
    exact
      { left_cancel := fun {_ _ _} a {_ _} hba ↦ (h a).2.left_cancellation _ _ hba
        right_cancel := fun a hba ↦ (h a).1.right_cancellation _ _ hba }

/-- Left cancellation in terms of `Quiver.Total.comp`. -/
theorem IsCancellativeCategory.total_left_cancel [IsCancellativeCategory C]
    {a b c : Quiver.Total C} (hb : a.right = b.left) (hc : a.right = c.left)
    (h : a.comp b hb = a.comp c hc) : b = c := by
  obtain ⟨x, y, fa⟩ := a
  obtain ⟨y₁, z₁, fb⟩ := b
  obtain ⟨y₂, z₂, fc⟩ := c
  dsimp only at hb hc
  subst hb hc
  have hz : z₁ = z₂ := by simpa using congrArg Quiver.Total.right h
  subst hz
  simp only [Quiver.Total.mk_comp_mk, Quiver.Total.mk.injEq, heq_eq_eq, true_and] at h
  exact congrArg (Quiver.Total.mk _ _) (IsCancellativeCategory.left_cancel fa h)

/-- Right cancellation in terms of `Quiver.Total.comp`. -/
theorem IsCancellativeCategory.total_right_cancel [IsCancellativeCategory C]
    {a b c : Quiver.Total C} (hb : b.right = a.left) (hc : c.right = a.left)
    (h : b.comp a hb = c.comp a hc) : b = c := by
  obtain ⟨y, z, fa⟩ := a
  obtain ⟨x₁, y₁, fb⟩ := b
  obtain ⟨x₂, y₂, fc⟩ := c
  dsimp only at hb hc
  subst hb hc
  have hx : x₁ = x₂ := by simpa using congrArg Quiver.Total.left h
  subst hx
  simp only [Quiver.Total.mk_comp_mk, Quiver.Total.mk.injEq, heq_eq_eq, true_and] at h
  exact congrArg (Quiver.Total.mk _ _) (IsCancellativeCategory.right_cancel fa h)

end Cancellative

section CancellativePartialAction

variable {X : Type v} {M : Type u} [Monoid M] {P : PartialOp X M}

/-- If `M` is cancellative and acts partially on `X`, then `C(X, M)` is a cancellative category. -/
instance instIsCancellativeCategoryPartialActionCat [P.IsPartialAction]
    [IsLeftCancelMul M] [IsRightCancelMul M] :
    IsCancellativeCategory (PartialActionCat P) where
  left_cancel := fun {_ _ _} _ {_ _} h ↦
    PartialActionCat.hom_ext (mul_left_cancel (congrArg PartialActionCat.Hom.m h))
  right_cancel _ h :=
    PartialActionCat.hom_ext (mul_right_cancel (congrArg PartialActionCat.Hom.m h))

/-- Explicit theorem form of cancellativity of `C(X, M)` for a cancellative monoid `M`. -/
theorem isCancellativeCategory_of_isCancelMul [P.IsPartialAction] [IsCancelMul M] :
    IsCancellativeCategory (PartialActionCat P) :=
  inferInstance

end CancellativePartialAction

/-! ### 4. Strongly Partial Actions, Left Reversibility, Directedness, and Global Actions -/

/-- A category `C` is *left reversible* if for all morphisms `a : x ⟶ y` and `b : x ⟶ z` with
the same domain `x`, the right sets `a C` and `b C` intersect (`∃ c d, a ≫ c = b ≫ d`). -/
class IsLeftReversibleCategory (C : Type u) [Category.{v} C] : Prop where
  /-- Any two arrows out of the same object admit a common right multiple. -/
  exists_common_right_multiple : ∀ {x y z : C} (a : x ⟶ y) (b : x ⟶ z),
    ∃ (w : C) (c : y ⟶ w) (d : z ⟶ w), a ≫ c = b ≫ d

/-- Total-arrow form of left reversibility: two arrows `a, b : Quiver.Total C` with
`a.left = b.left` extend to arrows `c, d : Quiver.Total C` with `a.comp c hc = b.comp d hd`. -/
theorem IsLeftReversibleCategory.exists_total_common_right_multiple {C : Type u} [Category.{v} C]
    [IsLeftReversibleCategory C] {a b : Quiver.Total C} (hab : a.left = b.left) :
    ∃ (c d : Quiver.Total C) (hc : a.right = c.left) (hd : b.right = d.left),
      a.comp c hc = b.comp d hd := by
  obtain ⟨x, y, fa⟩ := a
  obtain ⟨x', z, fb⟩ := b
  dsimp only at hab
  subst hab
  obtain ⟨w, fc, fd, hcd⟩ := IsLeftReversibleCategory.exists_common_right_multiple fa fb
  exact ⟨⟨y, w, fc⟩, ⟨z, w, fd⟩, rfl, rfl, by simp [hcd]⟩

/-- A monoid `M` is *left reversible* if `m M ∩ n M ≠ ∅` for all `m, n : M`. -/
class IsLeftReversibleMonoid (M : Type u) [Monoid M] : Prop where
  /-- Any two elements admit a common right multiple `m * a = n * b`. -/
  exists_mul_eq : ∀ m n : M, ∃ a b : M, m * a = n * b

instance instIsLeftReversibleMonoidOfCommMonoid {M : Type u} [CommMonoid M] :
    IsLeftReversibleMonoid M where
  exists_mul_eq m n := ⟨n, m, mul_comm m n⟩

instance instIsLeftReversibleMonoidOfGroup {G : Type u} [Group G] :
    IsLeftReversibleMonoid G where
  exists_mul_eq m n := ⟨m⁻¹ * n, 1, by simp⟩

namespace PartialOp

variable {X : Type v} {M : Type u} [Monoid M]

/-- A partial action `P` is *strongly partial* if `∃ (x · a) · b` holds if and only if
`∃ x · (ab)`, in which case `x · (ab) = (x · a) · b`. -/
class IsStronglyPartialAction (P : PartialOp X M) : Prop extends P.IsPartialAction where
  /-- If `x · (a * b)` is defined, then `x · a` and `(x · a) · b` are defined. -/
  dom_of_dom_mul : ∀ (x : X) (a b : M),
    P.dom x (a * b) → ∃ ha : P.dom x a, P.dom (P.act x a ha) b

section StronglyPartial

variable (P : PartialOp X M) [P.IsStronglyPartialAction]

/-- In a strongly partial action, `x · (a * b)` defined implies `x · a` defined. -/
theorem dom_left_of_dom_mul {x : X} {a b : M} (hab : P.dom x (a * b)) : P.dom x a :=
  (IsStronglyPartialAction.dom_of_dom_mul x a b hab).1

/-- In a strongly partial action, `x · (a * b)` defined implies `(x · a) · b` defined. -/
theorem dom_right_of_dom_mul {x : X} {a b : M} (hab : P.dom x (a * b)) :
    P.dom (P.act x a (P.dom_left_of_dom_mul hab)) b :=
  (IsStronglyPartialAction.dom_of_dom_mul x a b hab).2

/-- In a strongly partial action, `x · (a * b)` is defined iff `(x · a) · b` is defined. -/
theorem dom_mul_iff (x : X) (a b : M) :
    P.dom x (a * b) ↔ ∃ ha : P.dom x a, P.dom (P.act x a ha) b :=
  ⟨IsStronglyPartialAction.dom_of_dom_mul x a b,
    fun ⟨ha, hb⟩ ↦ IsPartialAction.dom_mul ha hb⟩

/-- Slice-domain form of `dom_mul_iff`: `x ∈ dom(a * b)` iff `x ∈ dom(a)` and
`x · a ∈ dom(b)`. -/
theorem mem_domSet_mul_iff (x : X) (a b : M) :
    x ∈ P.domSet (a * b) ↔ ∃ ha : x ∈ P.domSet a, P.act x a ha ∈ P.domSet b :=
  P.dom_mul_iff x a b

/-- Evaluation rule `x · (a * b) = (x · a) · b` starting from `P.dom x (a * b)`. -/
theorem act_mul_of_dom_mul {x : X} {a b : M} (hab : P.dom x (a * b)) :
    P.act x (a * b) hab =
      P.act (P.act x a (P.dom_left_of_dom_mul hab)) b (P.dom_right_of_dom_mul hab) :=
  IsPartialAction.act_mul (P.dom_left_of_dom_mul hab) (P.dom_right_of_dom_mul hab)

end StronglyPartial

/-- Characterization of strongly partial actions matching the two-way definition. -/
theorem isStronglyPartialAction_iff (P : PartialOp X M) :
    P.IsStronglyPartialAction ↔
      (∀ (x : X) (a b : M), (∃ ha : P.dom x a, P.dom (P.act x a ha) b) ↔ P.dom x (a * b)) ∧
        ∀ (x : X) (a b : M) (ha : P.dom x a) (hb : P.dom (P.act x a ha) b)
          (hab : P.dom x (a * b)), P.act (P.act x a ha) b hb = P.act x (a * b) hab := by
  constructor
  · intro _
    refine ⟨fun x a b ↦ (P.dom_mul_iff x a b).symm, fun x a b ha hb hab ↦ ?_⟩
    exact (IsPartialAction.act_mul ha hb).symm
  · rintro ⟨hdom, hact⟩
    have : P.IsPartialAction :=
      { dom_mul := fun {x a b} ha hb ↦ (hdom x a b).mp ⟨ha, hb⟩
        act_mul := fun {x a b} ha hb ↦
          (hact x a b ha hb ((hdom x a b).mp ⟨ha, hb⟩)).symm }
    exact { dom_of_dom_mul := fun x a b hab ↦ (hdom x a b).mpr hab }

end PartialOp

section LeftReversibleCriteria

variable {X : Type v} {M : Type u} [Monoid M]

/-- **Characterization of left reversibility of `C(X, M)`.** For a partial action (in particular
for any strongly partial action), `C(X, M)` is left reversible iff whenever
`x ∈ dom(m) ∩ dom(n)` there exist `a, b ∈ M` with `m * a = n * b`, `x · m ∈ dom(a)`, and
`x · n ∈ dom(b)`. -/
theorem isLeftReversibleCategory_iff (P : PartialOp X M) [P.IsPartialAction] :
    IsLeftReversibleCategory (PartialActionCat P) ↔
      ∀ (x : X) (m n : M) (hx : x ∈ P.domSet m ∩ P.domSet n),
        ∃ a b : M, m * a = n * b ∧ P.act x m hx.1 ∈ P.domSet a ∧ P.act x n hx.2 ∈ P.domSet b := by
  constructor
  · intro hrev x m n hx
    let f : PartialActionCat.ofX x ⟶ PartialActionCat.ofX (P.act x m hx.1) :=
      PartialActionCat.homOf (PartialActionCat.ofX x) m hx.1
    let g : PartialActionCat.ofX x ⟶ PartialActionCat.ofX (P.act x n hx.2) :=
      PartialActionCat.homOf (PartialActionCat.ofX x) n hx.2
    obtain ⟨w, c, d, hcd⟩ := hrev.exists_common_right_multiple f g
    obtain ⟨hc, _⟩ := c.act_eq
    obtain ⟨hd, _⟩ := d.act_eq
    exact ⟨c.m, d.m, congrArg PartialActionCat.Hom.m hcd, hc, hd⟩
  · intro hcond
    refine ⟨fun {x y z} f g ↦ ?_⟩
    obtain ⟨hm, hym⟩ := f.act_eq
    obtain ⟨hn, hzn⟩ := g.act_eq
    obtain ⟨a, b, hab, ha, hb⟩ := hcond x.toX f.m g.m ⟨hm, hn⟩
    let w : PartialActionCat P :=
      PartialActionCat.ofX (P.act x.toX (f.m * a) (PartialOp.IsPartialAction.dom_mul hm ha))
    have ha' : P.dom y.toX a := hym ▸ ha
    have hb' : P.dom z.toX b := hzn ▸ hb
    have hya : P.act y.toX a ha' = w.toX := by
      calc P.act y.toX a ha'
          = P.act (P.act x.toX f.m hm) a ha := PartialOp.act_congr hym.symm rfl ha' ha
        _ = P.act x.toX (f.m * a) (PartialOp.IsPartialAction.dom_mul hm ha) :=
            (PartialOp.IsPartialAction.act_mul hm ha).symm
    have hzb : P.act z.toX b hb' = w.toX := by
      calc P.act z.toX b hb'
          = P.act (P.act x.toX g.m hn) b hb := PartialOp.act_congr hzn.symm rfl hb' hb
        _ = P.act x.toX (g.m * b) (PartialOp.IsPartialAction.dom_mul hn hb) :=
            (PartialOp.IsPartialAction.act_mul hn hb).symm
        _ = w.toX := PartialOp.act_congr rfl hab.symm _ _
    refine ⟨w, PartialActionCat.homMk a ha' hya, PartialActionCat.homMk b hb' hzb, ?_⟩
    exact PartialActionCat.hom_ext hab

end LeftReversibleCriteria

namespace PartialOp

variable {X : Type v} {M : Type u} [Monoid M]

/-- A strongly partial action is *directed* if whenever `dom(m) ∩ dom(n) ≠ ∅`, there exist
`a, b ∈ M` with `m * a = n * b` and `dom(m) ∩ dom(n) = dom(m * a)`. -/
class IsDirectedPartialAction (P : PartialOp X M) [P.IsStronglyPartialAction] : Prop where
  /-- Whenever `dom(m) ∩ dom(n)` is nonempty, it equals `dom(r)` for a common right multiple
  `r = m * a = n * b`. -/
  exists_directed : ∀ m n : M, (P.domSet m ∩ P.domSet n).Nonempty →
    ∃ a b : M, m * a = n * b ∧ P.domSet m ∩ P.domSet n = P.domSet (m * a)

/-- Explicit `r`-parameterized form of the directedness condition. -/
theorem IsDirectedPartialAction.exists_directed_triple (P : PartialOp X M)
    [P.IsStronglyPartialAction] [P.IsDirectedPartialAction] (m n : M)
    (hne : (P.domSet m ∩ P.domSet n).Nonempty) :
    ∃ r a b : M, m * a = r ∧ n * b = r ∧ P.domSet m ∩ P.domSet n = P.domSet r := by
  obtain ⟨a, b, hab, hdom⟩ := IsDirectedPartialAction.exists_directed m n hne
  exact ⟨m * a, a, b, rfl, hab.symm, hdom⟩

/-- If a strongly partial action is directed, then `C(X, M)` is left reversible. -/
theorem isLeftReversibleCategory_of_isDirected (P : PartialOp X M)
    [P.IsStronglyPartialAction] [P.IsDirectedPartialAction] :
    IsLeftReversibleCategory (PartialActionCat P) := by
  refine (isLeftReversibleCategory_iff P).mpr fun x m n hx ↦ ?_
  obtain ⟨a, b, hab, hdom⟩ := IsDirectedPartialAction.exists_directed m n ⟨x, hx⟩
  have hma : P.dom x (m * a) := by
    rw [← P.mem_domSet, ← hdom]
    exact hx
  have hnb : P.dom x (n * b) := hab ▸ hma
  have ha : P.act x m hx.1 ∈ P.domSet a := P.dom_right_of_dom_mul hma
  have hb : P.act x n hx.2 ∈ P.domSet b := P.dom_right_of_dom_mul hnb
  exact ⟨a, b, hab, ha, hb⟩

/-- Typeclass instance registering that directed strongly partial actions yield left reversible
categories. -/
instance instIsLeftReversibleCategoryOfIsDirected (P : PartialOp X M)
    [P.IsStronglyPartialAction] [P.IsDirectedPartialAction] :
    IsLeftReversibleCategory (PartialActionCat P) :=
  isLeftReversibleCategory_of_isDirected P

/-- A partial operation `P` is *globally defined* if `P.dom x m` holds for all `x : X` and
`m : M`. -/
def IsGlobalAction (P : PartialOp X M) : Prop :=
  ∀ (x : X) (m : M), P.dom x m

theorem isGlobalAction_def (P : PartialOp X M) :
    P.IsGlobalAction = ∀ (x : X) (m : M), P.dom x m :=
  rfl

theorem isGlobalAction_iff (P : PartialOp X M) :
    P.IsGlobalAction ↔ ∀ (x : X) (m : M), P.dom x m :=
  Iff.rfl

/-- Equivalence between globality and having every slice domain equal to `Set.univ`. -/
theorem isGlobalAction_iff_domSet_eq_univ (P : PartialOp X M) :
    P.IsGlobalAction ↔ ∀ m : M, P.domSet m = Set.univ := by
  simp only [isGlobalAction_iff, Set.eq_univ_iff_forall, mem_domSet]
  exact forall_comm

/-- Every global partial action is automatically strongly partial. -/
theorem IsGlobalAction.isStronglyPartialAction {P : PartialOp X M} [P.IsPartialAction]
    (hg : P.IsGlobalAction) : P.IsStronglyPartialAction where
  dom_of_dom_mul x a b _ := ⟨hg x a, hg _ b⟩

/-- If a partial action is globally defined and `M` is left reversible, then `C(X, M)` is left
reversible. -/
theorem isLeftReversibleCategory_of_isGlobalAction (P : PartialOp X M) [P.IsPartialAction]
    (hg : P.IsGlobalAction) (hM : ∀ m n : M, ∃ a b : M, m * a = n * b) :
    IsLeftReversibleCategory (PartialActionCat P) := by
  refine (isLeftReversibleCategory_iff P).mpr fun x m n _ ↦ ?_
  obtain ⟨a, b, hab⟩ := hM m n
  exact ⟨a, b, hab, hg _ a, hg _ b⟩

/-- Typeclass form of `isLeftReversibleCategory_of_isGlobalAction`. -/
theorem isLeftReversibleCategory_of_isGlobalAction' (P : PartialOp X M) [P.IsPartialAction]
    (hg : P.IsGlobalAction) [IsLeftReversibleMonoid M] :
    IsLeftReversibleCategory (PartialActionCat P) :=
  isLeftReversibleCategory_of_isGlobalAction P hg IsLeftReversibleMonoid.exists_mul_eq

end PartialOp

namespace PartialOp

/-- Every global right monoid action `[MulAction Mᵐᵒᵖ X]` defines a `PartialOp X M` via
`x · m := MulOpposite.op m • x`. -/
def ofRightMulAction (X : Type v) (M : Type u) [Monoid M] [MulAction Mᵐᵒᵖ X] :
    PartialOp X M where
  dom _ _ := True
  act x m _ := MulOpposite.op m • x
  dom_one _ := trivial
  act_one x := by simp

@[simp]
theorem ofRightMulAction_dom (X : Type v) (M : Type u) [Monoid M] [MulAction Mᵐᵒᵖ X]
    (x : X) (m : M) : (ofRightMulAction X M).dom x m :=
  trivial

@[simp, grind =]
theorem ofRightMulAction_act (X : Type v) (M : Type u) [Monoid M] [MulAction Mᵐᵒᵖ X]
    (x : X) (m : M) (h : (ofRightMulAction X M).dom x m) :
    (ofRightMulAction X M).act x m h = MulOpposite.op m • x :=
  rfl

/-- `PartialOp.ofRightMulAction X M` is globally defined. -/
theorem isGlobalAction_ofRightMulAction (X : Type v) (M : Type u) [Monoid M]
    [MulAction Mᵐᵒᵖ X] : (ofRightMulAction X M).IsGlobalAction :=
  fun _ _ ↦ trivial

/-- `PartialOp.ofRightMulAction X M` is a strongly partial action. -/
instance instIsStronglyPartialActionOfRightMulAction (X : Type v) (M : Type u) [Monoid M]
    [MulAction Mᵐᵒᵖ X] : (ofRightMulAction X M).IsStronglyPartialAction where
  dom_mul _ _ := trivial
  act_mul {x a b} _ _ := by
    change MulOpposite.op (a * b) • x = MulOpposite.op b • MulOpposite.op a • x
    rw [MulOpposite.op_mul, mul_smul]
  dom_of_dom_mul _ _ _ _ := ⟨trivial, trivial⟩

/-- If `M` is left reversible, the category `C(X, M)` of any global right action
`[MulAction Mᵐᵒᵖ X]` is left reversible. -/
instance instIsLeftReversibleCategoryOfRightMulAction (X : Type v) (M : Type u) [Monoid M]
    [MulAction Mᵐᵒᵖ X] [IsLeftReversibleMonoid M] :
    IsLeftReversibleCategory (PartialActionCat (ofRightMulAction X M)) :=
  isLeftReversibleCategory_of_isGlobalAction' (ofRightMulAction X M)
    (isGlobalAction_ofRightMulAction X M)

/-- If `M` is cancellative, the category `C(X, M)` of any global right action
`[MulAction Mᵐᵒᵖ X]` is cancellative. -/
instance instIsCancellativeCategoryOfRightMulAction (X : Type v) (M : Type u) [Monoid M]
    [MulAction Mᵐᵒᵖ X] [IsLeftCancelMul M] [IsRightCancelMul M] :
    IsCancellativeCategory (PartialActionCat (ofRightMulAction X M)) :=
  inferInstance

end PartialOp

/-! ### 5. Non-degenerate Witnesses and Sharpness Examples -/

section Witnesses

/-- Global right shift action of `Multiplicative ℕ` on infinite binary sequences `ℕ → Bool`,
given by `(x · n)(k) = x(n + k)`. -/
def shiftPartialOp : PartialOp (ℕ → Bool) (Multiplicative ℕ) where
  dom _ _ := True
  act x n _ k := x (Multiplicative.toAdd n + k)
  dom_one _ := trivial
  act_one x := by
    ext k
    simp

instance instIsStronglyPartialActionShift : shiftPartialOp.IsStronglyPartialAction where
  dom_mul _ _ := trivial
  act_mul {x a b} _ _ := by
    ext k
    simp [shiftPartialOp, add_assoc]
  dom_of_dom_mul _ _ _ _ := ⟨trivial, trivial⟩

theorem shiftPartialOp_isGlobal : shiftPartialOp.IsGlobalAction :=
  fun _ _ ↦ trivial

instance instIsDirectedPartialActionShift : shiftPartialOp.IsDirectedPartialAction where
  exists_directed m n _ :=
    ⟨n, m, mul_comm m n, by
      ext x
      simp [shiftPartialOp]⟩

/-- The shift category `C(ℕ → Bool, Multiplicative ℕ)` is both cancellative and left
reversible. -/
theorem shiftPartialOp_cancellative_and_leftReversible :
    IsCancellativeCategory (PartialActionCat shiftPartialOp) ∧
      IsLeftReversibleCategory (PartialActionCat shiftPartialOp) :=
  ⟨inferInstance, inferInstance⟩

/-- Non-global strongly partial action of `Multiplicative ℕ` on `ℕ` given by truncated
subtraction: `x · n = x - n` defined iff `n ≤ x`. -/
def subPartialOp : PartialOp ℕ (Multiplicative ℕ) where
  dom x n := Multiplicative.toAdd n ≤ x
  act x n _ := x - Multiplicative.toAdd n
  dom_one x := Nat.zero_le x
  act_one x := Nat.sub_zero x

@[simp, grind =]
theorem subPartialOp_dom_iff (x : ℕ) (n : Multiplicative ℕ) :
    subPartialOp.dom x n ↔ Multiplicative.toAdd n ≤ x :=
  Iff.rfl

@[simp, grind =]
theorem subPartialOp_act (x : ℕ) (n : Multiplicative ℕ) (h : subPartialOp.dom x n) :
    subPartialOp.act x n h = x - Multiplicative.toAdd n :=
  rfl

/-- `subPartialOp` is a genuine non-global partial action. -/
theorem not_isGlobalAction_subPartialOp : ¬ subPartialOp.IsGlobalAction := by
  intro hg
  have h := hg 0 (Multiplicative.ofAdd 1)
  simp at h

instance instIsStronglyPartialActionSub : subPartialOp.IsStronglyPartialAction where
  dom_mul {x a b} ha hb := by
    simp only [subPartialOp_dom_iff, subPartialOp_act, toAdd_mul] at ha hb ⊢
    omega
  act_mul {x a b} ha hb := by
    simp only [subPartialOp_act, toAdd_mul]
    rw [Nat.sub_sub]
  dom_of_dom_mul x a b hab := by
    simp only [subPartialOp_dom_iff, toAdd_mul] at hab
    refine ⟨by simp; omega, ?_⟩
    simp only [subPartialOp_dom_iff, subPartialOp_act]
    omega

instance instIsDirectedPartialActionSub : subPartialOp.IsDirectedPartialAction where
  exists_directed m n _ := by
    let r := max (Multiplicative.toAdd m) (Multiplicative.toAdd n)
    refine ⟨Multiplicative.ofAdd (r - Multiplicative.toAdd m),
      Multiplicative.ofAdd (r - Multiplicative.toAdd n), ?_, ?_⟩
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd]
      omega
    · ext x
      simp only [PartialOp.mem_domSet, Set.mem_inter_iff, subPartialOp_dom_iff,
        toAdd_mul, toAdd_ofAdd]
      omega

/-- The non-global category `C(ℕ, Multiplicative ℕ)` is both cancellative and left
reversible. -/
theorem subPartialOp_cancellative_and_leftReversible :
    IsCancellativeCategory (PartialActionCat subPartialOp) ∧
      IsLeftReversibleCategory (PartialActionCat subPartialOp) :=
  ⟨inferInstance, inferInstance⟩

/-- A partial action of `Multiplicative ℕ` on `Bool` defined at `0` and `≥ 2`, separating
`IsPartialAction` from `IsStronglyPartialAction`. -/
def nonStrongPartialOp : PartialOp Bool (Multiplicative ℕ) where
  dom _ n := Multiplicative.toAdd n = 0 ∨ 2 ≤ Multiplicative.toAdd n
  act x _ _ := x
  dom_one _ := Or.inl rfl
  act_one _ := rfl

instance instIsPartialActionNonStrong : nonStrongPartialOp.IsPartialAction where
  dom_mul {x a b} ha hb := by
    simp only [nonStrongPartialOp, toAdd_mul] at ha hb ⊢
    omega
  act_mul _ _ := rfl

/-- `nonStrongPartialOp` is a partial action that fails to be strongly partial (`1 + 1 = 2` is
defined while `1` is not). -/
theorem not_isStronglyPartialAction_nonStrong :
    ¬ nonStrongPartialOp.IsStronglyPartialAction := by
  intro h
  have h2 : nonStrongPartialOp.dom false
      (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
    simp [nonStrongPartialOp]
  obtain ⟨h1, -⟩ := PartialOp.IsStronglyPartialAction.dom_of_dom_mul false
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) h2
  simp [nonStrongPartialOp] at h1

end Witnesses

end Papers.arxiv_2609_34813
