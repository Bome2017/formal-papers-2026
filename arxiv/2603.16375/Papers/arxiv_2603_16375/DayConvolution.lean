/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_16375.BoolPromonoidal
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Relation

/-!
# Day Convolution and Duoidal Copresheaves over Partial Commutative Monoids

Formalization of Proposition 15 and the companion duoidal copresheaf structure
(`arxivmain.tex` L1540–1555) of Matthew Earnshaw, Chad Nester, and Mario Román,
*Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375v1`), under
standard Lean axioms.

## Main declarations

* `ConvCopresheaf`, `ConvRaw`, `ConvStep`, `ConvRel`, `convSetoid`, `convTensor`, `convUnit`,
  `instMonoidalCategoryConvCopresheaf`: the Day convolution monoidal structure
  `([E, Set], *, J)` on copresheaves over `(E, ≤)`, together with the bilinear universal
  property `ConvCopresheaf.bilinearEquivHom`.
* `pointwiseProd`, `pointwiseUnit`, `duoidalInterchange`: the pointwise cartesian structure
  `(×, K)` on copresheaves and its duoidal interchange and coherence morphisms with `(*, J)`.

## Source correspondence

* `ConvCopresheaf`, `convTensor`, `convUnit`, `instMonoidalCategoryConvCopresheaf`:
  Section 6, Proposition 15 (`arxivmain.tex` L1540–1553).
* `pointwiseProd`, `pointwiseUnit`, `duoidalInterchange`: Section 6 duoidal structure on
  `([E, Set], *, J, ×, K)` (`arxivmain.tex` L1554–1555).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory MonoidalCategory Opposite

universe v u

/-! ### Copresheaves over `ExtensionOrder E` and Day convolution `([E, Set], *, J)` -/

/-- Dedicated wrapper for copresheaves `ExtensionOrder E ⥤ Type (max u v)` carrying the Day
convolution monoidal structure `(*, J)` without conflicting with Mathlib's pointwise cartesian
monoidal instance on functor categories. -/
@[ext]
structure ConvCopresheaf.{v', u'} (E : PartialCommMonoid.{u'}) : Type ((max u' v') + 1)
    extends ExtensionOrder E ⥤ Type (max u' v')

namespace ConvCopresheaf

variable {E : PartialCommMonoid.{u}}

/-- Morphisms in `ConvCopresheaf E` are natural transformations of underlying copresheaves. -/
structure Hom (F G : ConvCopresheaf.{v, u} E) : Type (max u v) where
  /-- The underlying natural transformation. -/
  hom : F.toFunctor ⟶ G.toFunctor

/-- Component function of a morphism of copresheaves at grade `c`. -/
abbrev Hom.app {F G : ConvCopresheaf.{v, u} E} (α : Hom F G) (c : ExtensionOrder E) :
    F.obj c → G.obj c :=
  α.hom.app c

/-- Naturality of a morphism `α` with respect to `h : c ≤ c'` in `ExtensionOrder E`. -/
theorem Hom.naturality_le {F G : ConvCopresheaf.{v, u} E} (α : Hom F G)
    {c c' : ExtensionOrder E} (h : c ≤ c') (x : F.obj c) :
    G.map (homOfLE h) (α.app c x) = α.app c' (F.map (homOfLE h) x) :=
  (congr($((α.hom.naturality (homOfLE h))) x)).symm

instance instCategoryConvCopresheaf : Category.{max u v} (ConvCopresheaf.{v, u} E) where
  Hom := Hom
  id F := ⟨𝟙 F.toFunctor⟩
  comp α β := ⟨α.hom ≫ β.hom⟩
  id_comp _ := by cases ‹_›; simp
  comp_id _ := by cases ‹_›; simp
  assoc _ _ _ := by rfl

@[ext]
theorem hom_ext {F G : ConvCopresheaf.{v, u} E} {α β : F ⟶ G}
    (h : ∀ (c : ExtensionOrder E) (x : F.obj c), α.app c x = β.app c x) : α = β := by
  cases α; cases β; congr 1; ext c x; exact h c x

@[simp]
theorem id_hom (F : ConvCopresheaf.{v, u} E) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp]
theorem comp_hom {F G H : ConvCopresheaf.{v, u} E} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

@[simp]
theorem id_app (F : ConvCopresheaf.{v, u} E) (c : ExtensionOrder E) (x : F.obj c) :
    Hom.app (𝟙 F) c x = x := rfl

@[simp]
theorem comp_app {F G H : ConvCopresheaf.{v, u} E} (α : F ⟶ G) (β : G ⟶ H)
    (c : ExtensionOrder E) (x : F.obj c) :
    (α ≫ β).app c x = β.app c (α.app c x) := rfl

/-- Construct a copresheaf from grade fibers and monotone regrading maps. -/
@[expose, implicit_reducible]
def ofMap (obj : ExtensionOrder E → Type (max u v))
    (regrade : ∀ {a b : ExtensionOrder E}, a ≤ b → obj a → obj b)
    (regrade_id : ∀ (a : ExtensionOrder E) (x : obj a), regrade (le_refl a) x = x)
    (regrade_comp : ∀ {a b c : ExtensionOrder E} (hab : a ≤ b) (hbc : b ≤ c) (x : obj a),
      regrade hbc (regrade hab x) = regrade (hab.trans hbc) x) :
    ConvCopresheaf.{v, u} E where
  obj := obj
  map f := TypeCat.ofHom (regrade (leOfHom f))
  map_id a := by ext x; exact regrade_id a x
  map_comp f g := by ext x; exact (regrade_comp (leOfHom f) (leOfHom g) x).symm

@[simp]
theorem ofMap_obj (obj : ExtensionOrder E → Type (max u v))
    (regrade : ∀ {a b : ExtensionOrder E}, a ≤ b → obj a → obj b)
    (regrade_id regrade_comp) (a : ExtensionOrder E) :
    (ofMap obj regrade regrade_id regrade_comp).obj a = obj a := rfl

theorem ofMap_map_apply (obj : ExtensionOrder E → Type (max u v))
    (regrade : ∀ {a b : ExtensionOrder E}, a ≤ b → obj a → obj b)
    (regrade_id regrade_comp) {a b : ExtensionOrder E} (f : a ⟶ b) (x : obj a) :
    (ofMap obj regrade regrade_id regrade_comp).map f x = regrade (leOfHom f) x := rfl

/-- Construct a morphism in `ConvCopresheaf E` from component functions and naturality in `≤`. -/
@[expose]
def homMk {F G : ConvCopresheaf.{v, u} E}
    (app : ∀ c : ExtensionOrder E, F.obj c → G.obj c)
    (hnat : ∀ {c c' : ExtensionOrder E} (h : c ≤ c') (x : F.obj c),
      G.map (homOfLE h) (app c x) = app c' (F.map (homOfLE h) x)) :
    F ⟶ G where
  hom :=
    { app := fun c ↦ TypeCat.ofHom (app c)
      naturality := fun {_ _} f ↦ by ext x; exact (hnat (leOfHom f) x).symm }

@[simp]
theorem homMk_app {F G : ConvCopresheaf.{v, u} E}
    (app : ∀ c : ExtensionOrder E, F.obj c → G.obj c) (hnat)
    (c : ExtensionOrder E) (x : F.obj c) :
    (homMk app hnat).app c x = app c x := rfl

end ConvCopresheaf

/-! ### Construction of Day convolution `(F * G)` and unit `J` -/

/-- Raw unquotiented coproduct summands `(a, b, h : a ⊕ b ≤ c, x ∈ F(a), y ∈ G(b))` for the Day
convolution `(F * G)(c)` at grade `c`. -/
structure ConvRaw.{v', u'} {E : PartialCommMonoid.{u'}}
    (F G : ConvCopresheaf.{v', u'} E) (c : ExtensionOrder E) : Type (max u' v') where
  /-- First factor grade `a`. -/
  a : ExtensionOrder E
  /-- Second factor grade `b`. -/
  b : ExtensionOrder E
  /-- Witness that `a ⊕ b ≤ c`. -/
  habc : pcmAddExtLE E a.val b.val c.val
  /-- Element of `F(a)`. -/
  fst : F.obj a
  /-- Element of `G(b)`. -/
  snd : G.obj b

/-- Elementary generating step `(a, b, x, y) ~ (a', b', F(a ≤ a')(x), G(b ≤ b')(y))` for Day
convolution over `ExtensionOrder E`, whenever `a ≤ a'`, `b ≤ b'`, and `a' ⊕ b' ≤ c`. -/
inductive ConvStep.{v', u'} {E : PartialCommMonoid.{u'}}
    (F G : ConvCopresheaf.{v', u'} E) (c : ExtensionOrder E) :
    ConvRaw F G c → ConvRaw F G c → Prop
  | step {a a' b b' : ExtensionOrder E}
      (ha : a ≤ a') (hb : b ≤ b')
      (habc : pcmAddExtLE E a.val b.val c.val)
      (ha'b'c : pcmAddExtLE E a'.val b'.val c.val)
      (x : F.obj a) (y : G.obj b) :
      ConvStep F G c ⟨a, b, habc, x, y⟩
        ⟨a', b', ha'b'c, F.map (homOfLE ha) x, G.map (homOfLE hb) y⟩

/-- The equivalence relation on `ConvRaw F G c` generated by `ConvStep F G c`. -/
@[expose]
def ConvRel.{v', u'} {E : PartialCommMonoid.{u'}}
    (F G : ConvCopresheaf.{v', u'} E) (c : ExtensionOrder E) :
    ConvRaw F G c → ConvRaw F G c → Prop :=
  Relation.EqvGen (ConvStep F G c)

/-- The setoid on `ConvRaw F G c` whose quotient is `(F * G)(c)`. -/
@[expose]
def convSetoid.{v', u'} {E : PartialCommMonoid.{u'}}
    (F G : ConvCopresheaf.{v', u'} E) (c : ExtensionOrder E) :
    Setoid (ConvRaw F G c) :=
  Relation.EqvGen.setoid (ConvStep F G c)

/-- Equivalence class `[⟨a, b, habc, x, y⟩]` in the Day convolution fiber `(F * G)(c)`. -/
@[expose]
def convMk.{v', u'} {E : PartialCommMonoid.{u'}}
    {F G : ConvCopresheaf.{v', u'} E} {c : ExtensionOrder E}
    (a b : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (y : G.obj b) : Quotient (convSetoid F G c) :=
  Quotient.mk (convSetoid F G c) ⟨a, b, habc, x, y⟩

/-- Regrading invariance of Day convolution classes `[⟨a, b, x, y⟩]`. -/
theorem convMk_eq_of_le {E : PartialCommMonoid.{u}}
    {F G : ConvCopresheaf.{v, u} E} {c : ExtensionOrder E}
    {a a' b b' : ExtensionOrder E} (ha : a ≤ a') (hb : b ≤ b')
    (habc : pcmAddExtLE E a.val b.val c.val)
    (ha'b'c : pcmAddExtLE E a'.val b'.val c.val)
    (x : F.obj a) (y : G.obj b) :
    convMk a b habc x y =
      convMk a' b' ha'b'c (F.map (homOfLE ha) x) (G.map (homOfLE hb) y) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (ConvStep.step ha hb habc ha'b'c x y))

/-- Descend a `ConvStep`-invariant family of functions out of a single Day convolution fiber. -/
@[expose]
def convDescAt {E : PartialCommMonoid.{u}}
    {F G : ConvCopresheaf.{v, u} E} {c : ExtensionOrder E} {α : Sort*}
    (φ : ∀ (a b : ExtensionOrder E), pcmAddExtLE E a.val b.val c.val → F.obj a → G.obj b → α)
    (hφ : ∀ {a a' b b' : ExtensionOrder E} (ha : a ≤ a') (hb : b ≤ b')
      (habc : pcmAddExtLE E a.val b.val c.val) (ha'b'c : pcmAddExtLE E a'.val b'.val c.val)
      (x : F.obj a) (y : G.obj b),
      φ a b habc x y = φ a' b' ha'b'c (F.map (homOfLE ha) x) (G.map (homOfLE hb) y)) :
    Quotient (convSetoid F G c) → α :=
  Quotient.lift (fun t ↦ φ t.a t.b t.habc t.fst t.snd) (by
    intro _ _ hrel
    induction hrel with
    | rel _ _ hstep =>
      cases hstep with | step ha hb habc ha'b'c x y => exact hφ ha hb habc ha'b'c x y
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp]
theorem convDescAt_convMk {E : PartialCommMonoid.{u}}
    {F G : ConvCopresheaf.{v, u} E} {c : ExtensionOrder E} {α : Sort*}
    (φ : ∀ (a b : ExtensionOrder E), pcmAddExtLE E a.val b.val c.val → F.obj a → G.obj b → α)
    (hφ) (a b : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (y : G.obj b) :
    convDescAt φ hφ (convMk a b habc x y) = φ a b habc x y := rfl

/-- Two functions out of a Day convolution fiber agree iff they agree on all `convMk` classes. -/
theorem convQuot_ext {E : PartialCommMonoid.{u}}
    {F G : ConvCopresheaf.{v, u} E} {c : ExtensionOrder E}
    {α : Sort*} {g₁ g₂ : Quotient (convSetoid F G c) → α}
    (h : ∀ (a b : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
      (x : F.obj a) (y : G.obj b),
      g₁ (convMk a b habc x y) = g₂ (convMk a b habc x y)) :
    g₁ = g₂ := by
  funext q
  exact Quotient.inductionOn q fun ⟨a, b, habc, x, y⟩ ↦ h a b habc x y

/-- Induction principle for `Quotient (convSetoid F G c)` in terms of `convMk` generators. -/
theorem convQuot_ind {E : PartialCommMonoid.{u}}
    {F G : ConvCopresheaf.{v, u} E} {c : ExtensionOrder E}
    {motive : Quotient (convSetoid F G c) → Prop}
    (h : ∀ (a b : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
      (x : F.obj a) (y : G.obj b), motive (convMk a b habc x y))
    (q : Quotient (convSetoid F G c)) : motive q :=
  Quotient.inductionOn q fun ⟨a, b, habc, x, y⟩ ↦ h a b habc x y

/-- The Day convolution product `F * G` of two copresheaves on `ExtensionOrder E`. -/
@[expose, implicit_reducible]
def convTensor.{v', u'} {E : PartialCommMonoid.{u'}}
    (F G : ConvCopresheaf.{v', u'} E) : ConvCopresheaf.{v', u'} E :=
  ConvCopresheaf.ofMap
    (fun c ↦ Quotient (convSetoid F G c))
    (fun hcc' ↦ convDescAt
      (fun a b habc x y ↦ convMk a b (habc.trans_extLE hcc') x y)
      (fun ha hb habc ha'b'c x y ↦
        convMk_eq_of_le ha hb (habc.trans_extLE hcc') (ha'b'c.trans_extLE hcc') x y))
    (fun _ q ↦ Quotient.inductionOn q fun _ ↦ rfl)
    (fun _ _ q ↦ Quotient.inductionOn q fun _ ↦ rfl)

@[simp]
theorem convTensor_obj {E : PartialCommMonoid.{u}}
    (F G : ConvCopresheaf.{v, u} E) (c : ExtensionOrder E) :
    (convTensor F G).obj c = Quotient (convSetoid F G c) := rfl

theorem convTensor_map_convMk {E : PartialCommMonoid.{u}}
    (F G : ConvCopresheaf.{v, u} E) {c c' : ExtensionOrder E} (f : c ⟶ c')
    (a b : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (y : G.obj b) :
    (convTensor F G).map f (convMk a b habc x y) =
      convMk a b (habc.trans_extLE (leOfHom f)) x y := rfl

/-- Functorial action of Day convolution on morphisms `α : F₁ ⟶ F₂` and `β : G₁ ⟶ G₂`. -/
@[expose]
def convTensorHom {E : PartialCommMonoid.{u}}
    {F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) :
    convTensor F₁ G₁ ⟶ convTensor F₂ G₂ :=
  ConvCopresheaf.homMk
    (fun c ↦ convDescAt
      (fun a b habc x y ↦ convMk a b habc (α.app a x) (β.app b y))
      (fun {a a' b b'} ha hb habc ha'b'c x y ↦ by
        have h := convMk_eq_of_le (F := F₂) (G := G₂) ha hb habc ha'b'c (α.app a x) (β.app b y)
        rwa [α.naturality_le ha x, β.naturality_le hb y] at h))
    (fun _ q ↦ Quotient.inductionOn q fun _ ↦ rfl)

@[simp]
theorem convTensorHom_app_convMk {E : PartialCommMonoid.{u}}
    {F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂)
    (c a b : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F₁.obj a) (y : G₁.obj b) :
    (convTensorHom α β).app c (convMk a b habc x y) =
      convMk a b habc (α.app a x) (β.app b y) := rfl

/-- The Day convolution unit `J : ConvCopresheaf E`, constant at `PUnit`. -/
@[expose, implicit_reducible]
def convUnit.{v', u'} (E : PartialCommMonoid.{u'}) : ConvCopresheaf.{v', u'} E :=
  ConvCopresheaf.ofMap
    (fun _ ↦ PUnit.{(max u' v') + 1})
    (fun _ _ ↦ PUnit.unit)
    (fun _ ⟨⟩ ↦ rfl)
    (fun _ _ ⟨⟩ ↦ rfl)

@[simp]
theorem convUnit_obj (E : PartialCommMonoid.{u}) (c : ExtensionOrder E) :
    (convUnit.{v, u} E).obj c = PUnit.{(max u v) + 1} := rfl

theorem convUnit_map_apply (E : PartialCommMonoid.{u}) {c c' : ExtensionOrder E}
    (f : c ⟶ c') (u : (convUnit.{v, u} E).obj c) :
    (convUnit.{v, u} E).map f u = PUnit.unit := rfl

/-! ### Bilinear universal property of Day convolution -/

namespace ConvCopresheaf

variable {E : PartialCommMonoid.{u}}

/-- A graded bilinear map `(F, G) → H` indexed by `a ⊕ b ≤ c`, capturing the elementary
compatibility and naturality laws equivalent to a morphism `convTensor F G ⟶ H`. -/
@[ext]
structure BilinearMap (F G H : ConvCopresheaf.{v, u} E) : Type (max u v) where
  /-- The underlying family of functions `F(a) → G(b) → H(c)` for `a ⊕ b ≤ c`. -/
  app (a b c : ExtensionOrder E) :
    pcmAddExtLE E a.val b.val c.val → F.obj a → G.obj b → H.obj c
  /-- Compatibility with `ConvStep` regrading in `a` and `b`. -/
  compat : ∀ {a a' b b' c : ExtensionOrder E} (ha : a ≤ a') (hb : b ≤ b')
    (habc : pcmAddExtLE E a.val b.val c.val)
    (ha'b'c : pcmAddExtLE E a'.val b'.val c.val)
    (x : F.obj a) (y : G.obj b),
    app a' b' c ha'b'c (F.map (homOfLE ha) x) (G.map (homOfLE hb) y) =
      app a b c habc x y
  /-- Naturality with respect to regrading `c ≤ d` in the target. -/
  naturality : ∀ {a b c d : ExtensionOrder E}
    (habc : pcmAddExtLE E a.val b.val c.val) (hcd : c ≤ d)
    (x : F.obj a) (y : G.obj b),
    H.map (homOfLE hcd) (app a b c habc x y) =
      app a b d (habc.trans_extLE hcd) x y

/-- Universal descent of a `BilinearMap F G H` to a morphism `convTensor F G ⟶ H`. -/
@[expose]
def homOfBilinear {F G H : ConvCopresheaf.{v, u} E} (B : BilinearMap F G H) :
    convTensor F G ⟶ H :=
  homMk
    (fun c ↦ convDescAt (fun a b habc x y ↦ B.app a b c habc x y)
      (fun ha hb habc ha'b'c x y ↦ (B.compat ha hb habc ha'b'c x y).symm))
    (fun hcd q ↦ Quotient.inductionOn q fun t ↦ B.naturality t.habc hcd t.fst t.snd)

@[simp]
theorem homOfBilinear_app_convMk {F G H : ConvCopresheaf.{v, u} E} (B : BilinearMap F G H)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (y : G.obj b) :
    (homOfBilinear B).app c (convMk a b habc x y) = B.app a b c habc x y := rfl

/-- Extract a `BilinearMap F G H` from a morphism `convTensor F G ⟶ H`. -/
@[expose]
def bilinearOfHom {F G H : ConvCopresheaf.{v, u} E} (φ : convTensor F G ⟶ H) :
    BilinearMap F G H where
  app a b c habc x y := φ.app c (convMk a b habc x y)
  compat ha hb habc ha'b'c x y := by rw [← convMk_eq_of_le ha hb habc ha'b'c x y]
  naturality habc hcd x y := φ.naturality_le hcd (convMk _ _ habc x y)

@[simp]
theorem bilinearOfHom_app {F G H : ConvCopresheaf.{v, u} E} (φ : convTensor F G ⟶ H)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (y : G.obj b) :
    (bilinearOfHom φ).app a b c habc x y = φ.app c (convMk a b habc x y) := rfl

/-- Extensionality for morphisms out of `convTensor F G`. -/
theorem tensor_hom_ext {F G H : ConvCopresheaf.{v, u} E} {φ₁ φ₂ : convTensor F G ⟶ H}
    (h : ∀ (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
      (x : F.obj a) (y : G.obj b),
      φ₁.app c (convMk a b habc x y) = φ₂.app c (convMk a b habc x y)) :
    φ₁ = φ₂ := by
  ext c q
  exact Quotient.inductionOn q fun ⟨a, b, habc, x, y⟩ ↦ h a b c habc x y

/-- Extensionality for morphisms out of `(F * G) * H` on nested `convMk` generators. -/
theorem tensor_hom_ext₂ {F G H K : ConvCopresheaf.{v, u} E}
    {φ₁ φ₂ : convTensor (convTensor F G) H ⟶ K}
    (h : ∀ (a b x c d : ExtensionOrder E)
      (habx : pcmAddExtLE E a.val b.val x.val) (hxcd : pcmAddExtLE E x.val c.val d.val)
      (fx : F.obj a) (gy : G.obj b) (hz : H.obj c),
      φ₁.app d (convMk x c hxcd (convMk a b habx fx gy) hz) =
        φ₂.app d (convMk x c hxcd (convMk a b habx fx gy) hz)) :
    φ₁ = φ₂ := by
  apply tensor_hom_ext
  intro x c d hxcd qfg hz
  exact Quotient.inductionOn qfg fun ⟨a, b, habx, fx, gy⟩ ↦ h a b x c d habx hxcd fx gy hz

/-- The canonical bijection between `BilinearMap F G H` and `convTensor F G ⟶ H`. -/
def bilinearEquivHom (F G H : ConvCopresheaf.{v, u} E) :
    BilinearMap F G H ≃ (convTensor F G ⟶ H) where
  toFun := homOfBilinear
  invFun := bilinearOfHom
  left_inv _ := by ext; rfl
  right_inv _ := tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl

/-- Universal bijection between `convUnit E ⟶ H` and monotone global sections of `H`. -/
def unitHomEquiv (H : ConvCopresheaf.{v, u} E) :
    (convUnit.{v, u} E ⟶ H) ≃
      { s : ∀ c : ExtensionOrder E, H.obj c //
        ∀ {c c' : ExtensionOrder E} (h : c ≤ c'), H.map (homOfLE h) (s c) = s c' } where
  toFun η := ⟨fun c ↦ η.app c PUnit.unit, fun h ↦ η.naturality_le h PUnit.unit⟩
  invFun s := homMk (fun c _ ↦ s.1 c) (fun h _ ↦ s.2 h)
  left_inv η := by ext c ⟨⟩; rfl
  right_inv _ := by ext; rfl

end ConvCopresheaf

/-! ### Associator, unitors, and `MonoidalCategory` structure on `ConvCopresheaf E` -/

section MonoidalStructure

variable {E : PartialCommMonoid.{u}}

private theorem orth_add_mono_right {E : PartialCommMonoid.{u}} {b c c' : E}
    (hc : E.extLE c c') (hbc : E.Orth b c) (hbc' : E.Orth b c') :
    E.extLE (E.add hbc) (E.add hbc') := by
  rcases E.le_cong hc (E.orth_comm hbc') with ⟨hcb, hle⟩
  have h1 : E.add hcb = E.add hbc := (E.add_comm_eq hbc).symm
  rwa [h1, E.add_comm_eq (E.orth_comm hbc')] at hle

/-- Forward associator morphism `(F * G) * H ⟶ F * (G * H)` for Day convolution. -/
@[expose] def convAssocHom (F G H : ConvCopresheaf.{v, u} E) :
    convTensor (convTensor F G) H ⟶ convTensor F (convTensor G H) :=
  ConvCopresheaf.homOfBilinear
    { app := fun x c d hxcd qfg hz ↦
        convDescAt
          (fun a b habx fx gy ↦
            let hbc := (habx.assoc_right hxcd).1
            convMk (F := F) (G := convTensor G H) a ⟨E.add hbc⟩ (habx.assoc_right hxcd).2 fx
              (convMk (F := G) (G := H) b c (pcmAddExtLE.self hbc) gy hz))
          (fun {a a' b b'} ha hb habx ha'b'x fx gy ↦ by
            dsimp only
            let hbc := (habx.assoc_right hxcd).1
            let hb'c := (ha'b'x.assoc_right hxcd).1
            have hle : (⟨E.add hbc⟩ : ExtensionOrder E) ≤ ⟨E.add hb'c⟩ := (E.le_cong hb hb'c).2
            have hinner : (convTensor G H).map (homOfLE hle)
                (convMk b c (pcmAddExtLE.self hbc) gy hz) =
                convMk b' c (pcmAddExtLE.self hb'c) (G.map (homOfLE hb) gy) hz := by
              have hc0 := convMk_eq_of_le (F := G) (G := H) (c := ⟨E.add hb'c⟩)
                hb (le_refl c) ((pcmAddExtLE.self hbc).trans_extLE hle)
                (pcmAddExtLE.self hb'c) gy hz
              change convMk b c _ gy hz = _ at hc0
              change convMk b c _ gy hz = _
              rw [hc0]
              congr 1; rw [show homOfLE (le_refl c) = 𝟙 c from rfl, H.map_id]; simp
            have houter := convMk_eq_of_le (F := F) (G := convTensor G H) ha hle
              (habx.assoc_right hxcd).2 (ha'b'x.assoc_right hxcd).2 fx
              (convMk b c (pcmAddExtLE.self hbc) gy hz)
            exact houter.trans
              (congrArg (fun q ↦ convMk a' ⟨E.add hb'c⟩ (ha'b'x.assoc_right hxcd).2
                (F.map (homOfLE ha) fx) q) hinner))
          qfg
      compat := fun {x x' c c' d} hx hc hxcd hx'c'd qfg hz ↦ by
        refine Quotient.inductionOn qfg fun ⟨a, b, habx, fx, gy⟩ ↦ ?_
        dsimp only [convTensor_map_convMk, convDescAt_convMk]
        let hbc := (habx.assoc_right hxcd).1
        let hbc' := ((habx.trans_extLE hx).assoc_right hx'c'd).1
        have hle : (⟨E.add hbc⟩ : ExtensionOrder E) ≤ ⟨E.add hbc'⟩ :=
          orth_add_mono_right hc hbc hbc'
        have hinner : (convTensor G H).map (homOfLE hle)
            (convMk b c (pcmAddExtLE.self hbc) gy hz) =
            convMk b c' (pcmAddExtLE.self hbc') gy (H.map (homOfLE hc) hz) := by
          have hc0 := convMk_eq_of_le (F := G) (G := H) (c := ⟨E.add hbc'⟩)
            (le_refl b) hc ((pcmAddExtLE.self hbc).trans_extLE hle)
            (pcmAddExtLE.self hbc') gy hz
          change convMk b c _ gy hz = _ at hc0
          change convMk b c _ gy hz = _
          rw [hc0]
          congr 1; rw [show homOfLE (le_refl b) = 𝟙 b from rfl, G.map_id]; simp
        have hf0 := convMk_eq_of_le (F := F) (G := convTensor G H)
          (le_refl a) hle (habx.assoc_right hxcd).2
          ((habx.trans_extLE hx).assoc_right hx'c'd).2 fx
          (convMk b c (pcmAddExtLE.self hbc) gy hz)
        rw [show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id] at hf0
        have hf0' : convMk (F := F) (G := convTensor G H) a ⟨E.add hbc⟩
            (habx.assoc_right hxcd).2 fx (convMk b c (pcmAddExtLE.self hbc) gy hz) =
            convMk (F := F) (G := convTensor G H) a ⟨E.add hbc'⟩
              ((habx.trans_extLE hx).assoc_right hx'c'd).2 fx
              ((convTensor G H).map (homOfLE hle)
                (convMk b c (pcmAddExtLE.self hbc) gy hz)) := by
          simpa using hf0
        have hlhs : convMk (F := F) (G := convTensor G H) a ⟨E.add hbc⟩
            (habx.assoc_right hxcd).2 fx (convMk b c (pcmAddExtLE.self hbc) gy hz) =
            convMk (F := F) (G := convTensor G H) a ⟨E.add hbc'⟩
              ((habx.trans_extLE hx).assoc_right hx'c'd).2 fx
              (convMk b c' (pcmAddExtLE.self hbc') gy (H.map (homOfLE hc) hz)) :=
          hf0'.trans (congrArg (fun q ↦ convMk (F := F) (G := convTensor G H)
            a ⟨E.add hbc'⟩ ((habx.trans_extLE hx).assoc_right hx'c'd).2 fx q) hinner)
        exact hlhs.symm
      naturality := fun _ _ qfg _ ↦ Quotient.inductionOn qfg fun _ ↦ rfl }

/-- Evaluate `convAssocHom` on nested `convMk` generators using any compatible intermediate
grade `y` with `b ⊕ c ≤ y` and `a ⊕ y ≤ d`. -/
theorem convAssocHom_app_convMk_of_witness (F G H : ConvCopresheaf.{v, u} E)
    {a b c x y d : ExtensionOrder E}
    (habx : pcmAddExtLE E a.val b.val x.val)
    (hxcd : pcmAddExtLE E x.val c.val d.val)
    (hbcy : pcmAddExtLE E b.val c.val y.val)
    (hayd : pcmAddExtLE E a.val y.val d.val)
    (fx : F.obj a) (gy : G.obj b) (hz : H.obj c) :
    (convAssocHom F G H).app d (convMk x c hxcd (convMk a b habx fx gy) hz) =
      convMk a y hayd fx (convMk b c hbcy gy hz) := by
  let hbc : E.Orth b.val c.val := (habx.assoc_right hxcd).1
  have hle_y : (⟨E.add hbc⟩ : ExtensionOrder E) ≤ y := hbcy.2
  have hinner : (convTensor G H).map (homOfLE hle_y)
      (convMk b c (pcmAddExtLE.self hbc) gy hz) = convMk b c hbcy gy hz := rfl
  have hf0 := convMk_eq_of_le (F := F) (G := convTensor G H)
    (le_refl a) hle_y (habx.assoc_right hxcd).2 hayd fx
    (convMk b c (pcmAddExtLE.self hbc) gy hz)
  change convMk a ⟨E.add hbc⟩ _ fx _ = _ at hf0
  dsimp only [convAssocHom, ConvCopresheaf.homOfBilinear_app_convMk, convDescAt_convMk]
  rw [hf0, hinner]
  congr 1; rw [show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id]; simp

/-- Inverse associator morphism `F * (G * H) ⟶ (F * G) * H` for Day convolution. -/
@[expose] def convAssocInv (F G H : ConvCopresheaf.{v, u} E) :
    convTensor F (convTensor G H) ⟶ convTensor (convTensor F G) H :=
  ConvCopresheaf.homOfBilinear
    { app := fun a y d hayd fx qgh ↦
        convDescAt
          (fun b c hbcy gy hz ↦
            let hab := (hbcy.assoc_left hayd).1
            convMk (F := convTensor F G) (G := H) ⟨E.add hab⟩ c (hbcy.assoc_left hayd).2
              (convMk (F := F) (G := G) a b (pcmAddExtLE.self hab) fx gy) hz)
          (fun {b b' c c'} hb hc hbcy hb'c'y gy hz ↦ by
            dsimp only
            let hab := (hbcy.assoc_left hayd).1
            let hab' := (hb'c'y.assoc_left hayd).1
            have hle : (⟨E.add hab⟩ : ExtensionOrder E) ≤ ⟨E.add hab'⟩ :=
              orth_add_mono_right hb hab hab'
            have hinner : (convTensor F G).map (homOfLE hle)
                (convMk a b (pcmAddExtLE.self hab) fx gy) =
                convMk a b' (pcmAddExtLE.self hab') fx (G.map (homOfLE hb) gy) := by
              have hc0 := convMk_eq_of_le (F := F) (G := G) (c := ⟨E.add hab'⟩)
                (le_refl a) hb ((pcmAddExtLE.self hab).trans_extLE hle)
                (pcmAddExtLE.self hab') fx gy
              change convMk a b _ fx gy = _ at hc0
              change convMk a b _ fx gy = _
              rw [hc0]
              congr 1; rw [show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id]; simp
            have houter := convMk_eq_of_le (F := convTensor F G) (G := H) hle hc
              (hbcy.assoc_left hayd).2 (hb'c'y.assoc_left hayd).2
              (convMk a b (pcmAddExtLE.self hab) fx gy) hz
            exact houter.trans
              (congrArg (fun q ↦ convMk ⟨E.add hab'⟩ c' (hb'c'y.assoc_left hayd).2 q
                (H.map (homOfLE hc) hz)) hinner))
          qgh
      compat := fun {a a' y y' d} ha hy hayd ha'y'd fx qgh ↦ by
        refine Quotient.inductionOn qgh fun ⟨b, c, hbcy, gy, hz⟩ ↦ ?_
        dsimp only [convTensor_map_convMk, convDescAt_convMk]
        let hab := (hbcy.assoc_left hayd).1
        let ha'b := ((hbcy.trans_extLE hy).assoc_left ha'y'd).1
        have hle : (⟨E.add hab⟩ : ExtensionOrder E) ≤ ⟨E.add ha'b⟩ := (E.le_cong ha ha'b).2
        have hinner : (convTensor F G).map (homOfLE hle)
            (convMk a b (pcmAddExtLE.self hab) fx gy) =
            convMk a' b (pcmAddExtLE.self ha'b) (F.map (homOfLE ha) fx) gy := by
          have hc0 := convMk_eq_of_le (F := F) (G := G) (c := ⟨E.add ha'b⟩)
            ha (le_refl b) ((pcmAddExtLE.self hab).trans_extLE hle)
            (pcmAddExtLE.self ha'b) fx gy
          change convMk a b _ fx gy = _ at hc0
          change convMk a b _ fx gy = _
          rw [hc0]
          congr 1; rw [show homOfLE (le_refl b) = 𝟙 b from rfl, G.map_id]; simp
        have hf0 := convMk_eq_of_le (F := convTensor F G) (G := H)
          hle (le_refl c) (hbcy.assoc_left hayd).2
          ((hbcy.trans_extLE hy).assoc_left ha'y'd).2
          (convMk a b (pcmAddExtLE.self hab) fx gy) hz
        rw [show homOfLE (le_refl c) = 𝟙 c from rfl, H.map_id] at hf0
        have hf0' : convMk (F := convTensor F G) (G := H) ⟨E.add hab⟩ c
            (hbcy.assoc_left hayd).2 (convMk a b (pcmAddExtLE.self hab) fx gy) hz =
            convMk (F := convTensor F G) (G := H) ⟨E.add ha'b⟩ c
              ((hbcy.trans_extLE hy).assoc_left ha'y'd).2
              ((convTensor F G).map (homOfLE hle)
                (convMk a b (pcmAddExtLE.self hab) fx gy)) hz := by
          simpa using hf0
        have hlhs : convMk (F := convTensor F G) (G := H) ⟨E.add hab⟩ c
            (hbcy.assoc_left hayd).2 (convMk a b (pcmAddExtLE.self hab) fx gy) hz =
            convMk (F := convTensor F G) (G := H) ⟨E.add ha'b⟩ c
              ((hbcy.trans_extLE hy).assoc_left ha'y'd).2
              (convMk a' b (pcmAddExtLE.self ha'b) (F.map (homOfLE ha) fx) gy) hz :=
          hf0'.trans (congrArg (fun q ↦ convMk (F := convTensor F G)
            (G := H) ⟨E.add ha'b⟩ c ((hbcy.trans_extLE hy).assoc_left ha'y'd).2 q hz) hinner)
        exact hlhs.symm
      naturality := fun _ _ _ qgh ↦ Quotient.inductionOn qgh fun _ ↦ rfl }

/-- Evaluate `convAssocInv` on nested `convMk` generators using any compatible intermediate
grade `x` with `a ⊕ b ≤ x` and `x ⊕ c ≤ d`. -/
theorem convAssocInv_app_convMk_of_witness (F G H : ConvCopresheaf.{v, u} E)
    {a b c x y d : ExtensionOrder E}
    (habx : pcmAddExtLE E a.val b.val x.val)
    (hxcd : pcmAddExtLE E x.val c.val d.val)
    (hbcy : pcmAddExtLE E b.val c.val y.val)
    (hayd : pcmAddExtLE E a.val y.val d.val)
    (fx : F.obj a) (gy : G.obj b) (hz : H.obj c) :
    (convAssocInv F G H).app d (convMk a y hayd fx (convMk b c hbcy gy hz)) =
      convMk x c hxcd (convMk a b habx fx gy) hz := by
  let hab : E.Orth a.val b.val := (hbcy.assoc_left hayd).1
  have hle_x : (⟨E.add hab⟩ : ExtensionOrder E) ≤ x := habx.2
  have hinner : (convTensor F G).map (homOfLE hle_x)
      (convMk a b (pcmAddExtLE.self hab) fx gy) = convMk a b habx fx gy := rfl
  have hf0 := convMk_eq_of_le (F := convTensor F G) (G := H)
    hle_x (le_refl c) (hbcy.assoc_left hayd).2 hxcd
    (convMk a b (pcmAddExtLE.self hab) fx gy) hz
  change convMk ⟨E.add hab⟩ c _ _ hz = _ at hf0
  dsimp only [convAssocInv, ConvCopresheaf.homOfBilinear_app_convMk, convDescAt_convMk]
  rw [hf0, hinner]
  congr 1; rw [show homOfLE (le_refl c) = 𝟙 c from rfl, H.map_id]; simp

/-- The Day convolution associator isomorphism `(F * G) * H ≅ F * (G * H)`. -/
@[expose]
def convAssociator (F G H : ConvCopresheaf.{v, u} E) :
    convTensor (convTensor F G) H ≅ convTensor F (convTensor G H) where
  hom := convAssocHom F G H
  inv := convAssocInv F G H
  hom_inv_id := by
    apply ConvCopresheaf.tensor_hom_ext₂
    intro a b x c d habx hxcd fx gy hz
    let hbc := (habx.assoc_right hxcd).1
    have hayd := (habx.assoc_right hxcd).2
    simp only [ConvCopresheaf.comp_app, ConvCopresheaf.id_app]
    rw [convAssocHom_app_convMk_of_witness F G H habx hxcd (pcmAddExtLE.self hbc) hayd,
      convAssocInv_app_convMk_of_witness F G H habx hxcd (pcmAddExtLE.self hbc) hayd]
  inv_hom_id := by
    apply ConvCopresheaf.tensor_hom_ext
    intro a y d hayd fx qgh
    refine Quotient.inductionOn qgh fun ⟨b, c, hbcy, gy, hz⟩ ↦ ?_
    let hab := (hbcy.assoc_left hayd).1
    have hxcd := (hbcy.assoc_left hayd).2
    simp only [ConvCopresheaf.comp_app, ConvCopresheaf.id_app]
    have hq : (⟦{ a := b, b := c, habc := hbcy, fst := gy, snd := hz }⟧ :
        (convTensor G H).obj y) = convMk b c hbcy gy hz := rfl
    rw [hq,
      convAssocInv_app_convMk_of_witness F G H (pcmAddExtLE.self hab) hxcd hbcy hayd,
      convAssocHom_app_convMk_of_witness F G H (pcmAddExtLE.self hab) hxcd hbcy hayd]

/-- Forward left unitor `J * F ⟶ F` sending `[⟨a, b, habc, *, y⟩]` to `F(b ≤ c)(y)`. -/
@[expose]
def convLeftUnitorHom (F : ConvCopresheaf.{v, u} E) :
    convTensor (convUnit.{v, u} E) F ⟶ F :=
  ConvCopresheaf.homOfBilinear
    { app := fun _ b _ habc _ y ↦ F.map (homOfLE habc.extLE_right) y
      compat := fun _ hb habc ha'b'c _ y ↦ by
        rw [← CategoryTheory.types_comp_apply, ← F.map_comp]; rfl
      naturality := fun _ _ _ _ ↦ by
        rw [← CategoryTheory.types_comp_apply, ← F.map_comp]; rfl }

@[simp]
theorem convLeftUnitorHom_app_convMk (F : ConvCopresheaf.{v, u} E)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (u : (convUnit.{v, u} E).obj a) (y : F.obj b) :
    (convLeftUnitorHom F).app c (convMk a b habc u y) =
      F.map (homOfLE habc.extLE_right) y := rfl

/-- Inverse left unitor `F ⟶ J * F` sending `y ∈ F(c)` to `[⟨⊥, c, _, *, y⟩]`. -/
@[expose]
def convLeftUnitorInv (F : ConvCopresheaf.{v, u} E) :
    F ⟶ convTensor (convUnit.{v, u} E) F :=
  ConvCopresheaf.homMk
    (fun c y ↦ convMk (F := convUnit.{v, u} E) (G := F) ⊥ c
      ((pcmAddExtLE_zero_left E c.val c.val).mpr (E.extLE_refl c.val)) PUnit.unit y)
    (fun hcc' y ↦
      convMk_eq_of_le (F := convUnit.{v, u} E) (G := F) (le_refl ⊥) hcc' _ _ PUnit.unit y)

@[simp]
theorem convLeftUnitorInv_app (F : ConvCopresheaf.{v, u} E)
    (c : ExtensionOrder E) (y : F.obj c) :
    (convLeftUnitorInv F).app c y =
      convMk (F := convUnit.{v, u} E) (G := F) ⊥ c
        ((pcmAddExtLE_zero_left E c.val c.val).mpr (E.extLE_refl c.val)) PUnit.unit y := rfl

/-- The Day convolution left unitor isomorphism `J * F ≅ F`. -/
@[expose]
def convLeftUnitor (F : ConvCopresheaf.{v, u} E) :
    convTensor (convUnit.{v, u} E) F ≅ F where
  hom := convLeftUnitorHom F
  inv := convLeftUnitorInv F
  hom_inv_id := by
    apply ConvCopresheaf.tensor_hom_ext
    intro a b c habc ⟨⟩ y
    simp only [ConvCopresheaf.comp_app, convLeftUnitorHom_app_convMk,
      convLeftUnitorInv_app, ConvCopresheaf.id_app]
    have h₀bc : pcmAddExtLE E (⊥ : ExtensionOrder E).val b.val c.val :=
      (pcmAddExtLE_zero_left E b.val c.val).mpr habc.extLE_right
    have h₁ := convMk_eq_of_le (F := convUnit.{v, u} E) (G := F) (c := c)
      (le_refl ⊥) habc.extLE_right h₀bc
      ((pcmAddExtLE_zero_left E c.val c.val).mpr (E.extLE_refl c.val)) PUnit.unit y
    have h₂ := convMk_eq_of_le (F := convUnit.{v, u} E) (G := F) (c := c)
      (bot_le : (⊥ : ExtensionOrder E) ≤ a) (le_refl b) h₀bc habc PUnit.unit y
    have hunit : (convUnit.{v, u} E).map (homOfLE (bot_le : (⊥ : ExtensionOrder E) ≤ a))
        PUnit.unit = PUnit.unit := rfl
    have hid : F.map (homOfLE (le_refl b)) y = y := by
      rw [show homOfLE (le_refl b) = 𝟙 b from rfl, F.map_id]; simp
    rw [hunit, hid] at h₂
    exact h₁.symm.trans h₂
  inv_hom_id := by
    ext c y
    simp only [ConvCopresheaf.comp_app, convLeftUnitorInv_app,
      convLeftUnitorHom_app_convMk, ConvCopresheaf.id_app]
    rw [show homOfLE _ = 𝟙 c from rfl, F.map_id, CategoryTheory.types_id_apply]

/-- Forward right unitor `F * J ⟶ F` sending `[⟨a, b, habc, x, *⟩]` to `F(a ≤ c)(x)`. -/
@[expose]
def convRightUnitorHom (F : ConvCopresheaf.{v, u} E) :
    convTensor F (convUnit.{v, u} E) ⟶ F :=
  ConvCopresheaf.homOfBilinear
    { app := fun a _ _ habc x _ ↦ F.map (homOfLE habc.extLE_left) x
      compat := fun ha _ habc ha'b'c x _ ↦ by
        rw [← CategoryTheory.types_comp_apply, ← F.map_comp]; rfl
      naturality := fun _ _ _ _ ↦ by
        rw [← CategoryTheory.types_comp_apply, ← F.map_comp]; rfl }

@[simp]
theorem convRightUnitorHom_app_convMk (F : ConvCopresheaf.{v, u} E)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (u : (convUnit.{v, u} E).obj b) :
    (convRightUnitorHom F).app c (convMk a b habc x u) =
      F.map (homOfLE habc.extLE_left) x := rfl

/-- Inverse right unitor `F ⟶ F * J` sending `x ∈ F(c)` to `[⟨c, ⊥, _, x, *⟩]`. -/
@[expose]
def convRightUnitorInv (F : ConvCopresheaf.{v, u} E) :
    F ⟶ convTensor F (convUnit.{v, u} E) :=
  ConvCopresheaf.homMk
    (fun c x ↦ convMk (F := F) (G := convUnit.{v, u} E) c ⊥
      ((pcmAddExtLE_zero_right E c.val c.val).mpr (E.extLE_refl c.val)) x PUnit.unit)
    (fun hcc' x ↦
      convMk_eq_of_le (F := F) (G := convUnit.{v, u} E) hcc' (le_refl ⊥) _ _ x PUnit.unit)

@[simp]
theorem convRightUnitorInv_app (F : ConvCopresheaf.{v, u} E)
    (c : ExtensionOrder E) (x : F.obj c) :
    (convRightUnitorInv F).app c x =
      convMk (F := F) (G := convUnit.{v, u} E) c ⊥
        ((pcmAddExtLE_zero_right E c.val c.val).mpr (E.extLE_refl c.val)) x PUnit.unit := rfl

/-- The Day convolution right unitor isomorphism `F * J ≅ F`. -/
@[expose]
def convRightUnitor (F : ConvCopresheaf.{v, u} E) :
    convTensor F (convUnit.{v, u} E) ≅ F where
  hom := convRightUnitorHom F
  inv := convRightUnitorInv F
  hom_inv_id := by
    apply ConvCopresheaf.tensor_hom_ext
    intro a b c habc x ⟨⟩
    simp only [ConvCopresheaf.comp_app, convRightUnitorHom_app_convMk,
      convRightUnitorInv_app, ConvCopresheaf.id_app]
    have ha₀c : pcmAddExtLE E a.val (⊥ : ExtensionOrder E).val c.val :=
      (pcmAddExtLE_zero_right E a.val c.val).mpr habc.extLE_left
    have h₁ := convMk_eq_of_le (F := F) (G := convUnit.{v, u} E) (c := c)
      habc.extLE_left (le_refl ⊥) ha₀c
      ((pcmAddExtLE_zero_right E c.val c.val).mpr (E.extLE_refl c.val)) x PUnit.unit
    have h₂ := convMk_eq_of_le (F := F) (G := convUnit.{v, u} E) (c := c)
      (le_refl a) (bot_le : (⊥ : ExtensionOrder E) ≤ b) ha₀c habc x PUnit.unit
    have hunit : (convUnit.{v, u} E).map (homOfLE (bot_le : (⊥ : ExtensionOrder E) ≤ b))
        PUnit.unit = PUnit.unit := rfl
    have hid : F.map (homOfLE (le_refl a)) x = x := by
      rw [show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id]; simp
    rw [hunit, hid] at h₂
    exact h₁.symm.trans h₂
  inv_hom_id := by
    ext c x
    simp only [ConvCopresheaf.comp_app, convRightUnitorInv_app,
      convRightUnitorHom_app_convMk, ConvCopresheaf.id_app]
    rw [show homOfLE _ = 𝟙 c from rfl, F.map_id, CategoryTheory.types_id_apply]

@[implicit_reducible]
instance instMonoidalCategoryStructConvCopresheaf :
    MonoidalCategoryStruct (ConvCopresheaf.{v, u} E) where
  tensorObj := convTensor
  whiskerLeft F _ _ g := convTensorHom (𝟙 F) g
  whiskerRight f G := convTensorHom f (𝟙 G)
  tensorHom := convTensorHom
  tensorUnit := convUnit.{v, u} E
  associator := convAssociator
  leftUnitor := convLeftUnitor
  rightUnitor := convRightUnitor

@[simp]
theorem convCopresheaf_tensorObj (F G : ConvCopresheaf.{v, u} E) :
    (F ⊗ G) = convTensor F G := rfl

@[simp]
theorem convCopresheaf_tensorUnit :
    (𝟙_ (ConvCopresheaf.{v, u} E)) = convUnit.{v, u} E := rfl

@[simp]
theorem convCopresheaf_tensorHom {F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E}
    (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) :
    (α ⊗ₘ β) = convTensorHom α β := rfl

@[simp]
theorem convCopresheaf_whiskerLeft (F : ConvCopresheaf.{v, u} E)
    {G₁ G₂ : ConvCopresheaf.{v, u} E} (β : G₁ ⟶ G₂) :
    (F ◁ β) = convTensorHom (𝟙 F) β := rfl

@[simp]
theorem convCopresheaf_whiskerRight {F₁ F₂ : ConvCopresheaf.{v, u} E}
    (α : F₁ ⟶ F₂) (G : ConvCopresheaf.{v, u} E) :
    (α ▷ G) = convTensorHom α (𝟙 G) := rfl

@[simp]
theorem convCopresheaf_associator_hom (F G H : ConvCopresheaf.{v, u} E) :
    (α_ F G H).hom = convAssocHom F G H := rfl

@[simp]
theorem convCopresheaf_associator_inv (F G H : ConvCopresheaf.{v, u} E) :
    (α_ F G H).inv = convAssocInv F G H := rfl

@[simp]
theorem convCopresheaf_leftUnitor_hom (F : ConvCopresheaf.{v, u} E) :
    (λ_ F).hom = convLeftUnitorHom F := rfl

@[simp]
theorem convCopresheaf_leftUnitor_inv (F : ConvCopresheaf.{v, u} E) :
    (λ_ F).inv = convLeftUnitorInv F := rfl

@[simp]
theorem convCopresheaf_rightUnitor_hom (F : ConvCopresheaf.{v, u} E) :
    (ρ_ F).hom = convRightUnitorHom F := rfl

@[simp]
theorem convCopresheaf_rightUnitor_inv (F : ConvCopresheaf.{v, u} E) :
    (ρ_ F).inv = convRightUnitorInv F := rfl

/-- The Day convolution monoidal category structure `([E, Set], *, J)` on `ConvCopresheaf E`. -/
instance instMonoidalCategoryConvCopresheaf :
    MonoidalCategory (ConvCopresheaf.{v, u} E) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl)
    (id_tensorHom := fun {_ _ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _ _} _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦
      ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      dsimp only [convCopresheaf_tensorObj, convCopresheaf_tensorHom,
        convCopresheaf_associator_hom]
      apply ConvCopresheaf.tensor_hom_ext₂
      intro a b x c d habx hxcd fx gy hz
      let hbc := (habx.assoc_right hxcd).1
      have hayd := (habx.assoc_right hxcd).2
      simp only [ConvCopresheaf.comp_app, convTensorHom_app_convMk]
      rw [convAssocHom_app_convMk_of_witness Y₁ Y₂ Y₃ habx hxcd (pcmAddExtLE.self hbc) hayd,
        convAssocHom_app_convMk_of_witness X₁ X₂ X₃ habx hxcd (pcmAddExtLE.self hbc) hayd]
      rfl)
    (leftUnitor_naturality := fun {X Y} f ↦ by
      dsimp only [convCopresheaf_tensorObj, convCopresheaf_tensorUnit,
        convCopresheaf_tensorHom, convCopresheaf_whiskerLeft, convCopresheaf_leftUnitor_hom]
      apply ConvCopresheaf.tensor_hom_ext
      intro a b c habc u x
      simp only [ConvCopresheaf.comp_app, convTensorHom_app_convMk,
        ConvCopresheaf.id_app, convLeftUnitorHom_app_convMk]
      exact f.naturality_le habc.extLE_right x)
    (rightUnitor_naturality := fun {X Y} f ↦ by
      dsimp only [convCopresheaf_tensorObj, convCopresheaf_tensorUnit,
        convCopresheaf_tensorHom, convCopresheaf_whiskerRight, convCopresheaf_rightUnitor_hom]
      apply ConvCopresheaf.tensor_hom_ext
      intro a b c habc x u
      simp only [ConvCopresheaf.comp_app, convTensorHom_app_convMk,
        ConvCopresheaf.id_app, convRightUnitorHom_app_convMk]
      exact f.naturality_le habc.extLE_left x)
    (pentagon := fun W X Y Z ↦ by
      dsimp only [convCopresheaf_tensorObj, convCopresheaf_tensorHom,
        convCopresheaf_whiskerLeft, convCopresheaf_whiskerRight,
        convCopresheaf_associator_hom]
      apply ConvCopresheaf.tensor_hom_ext₂
      intro u c v d e huc_v hvd_e qwx hy kz
      refine Quotient.inductionOn qwx fun ⟨a, b, hab_u, fw, gx⟩ ↦ ?_
      let hbc : E.Orth b.val c.val := (hab_u.assoc_right huc_v).1
      have ha_bc_v : pcmAddExtLE E a.val (E.add hbc) v.val := (hab_u.assoc_right huc_v).2
      let hbc_d : E.Orth (E.add hbc) d.val := (ha_bc_v.assoc_right hvd_e).1
      have ha_bcd_e : pcmAddExtLE E a.val (E.add hbc_d) e.val := (ha_bc_v.assoc_right hvd_e).2
      let hcd : E.Orth c.val d.val := E.orth_assoc_right hbc hbc_d
      have hb_cd : E.Orth b.val (E.add hcd) := by
        have hbind : (E.add? b.val c.val).bind (fun z ↦ E.add? z d.val) =
            some (E.add hbc_d) := by
          rw [E.add?_eq_some_add hbc]; exact E.add?_eq_some_add hbc_d
        rw [E.add?_assoc, E.add?_eq_some_add hcd] at hbind
        exact (E.orth_iff _ _).mpr ⟨E.add hbc_d, hbind⟩
      have heq_bcd : E.add hbc_d = E.add hb_cd := E.add_assoc_eq hbc hbc_d hcd hb_cd
      obtain ⟨y₁, hy₁⟩ : { y : ExtensionOrder E // y.val = E.add hbc } := ⟨⟨E.add hbc⟩, rfl⟩
      obtain ⟨y₂, hy₂⟩ : { y : ExtensionOrder E // y.val = E.add hcd } := ⟨⟨E.add hcd⟩, rfl⟩
      obtain ⟨y₃, hy₃⟩ : { y : ExtensionOrder E // y.val = E.add hb_cd } := ⟨⟨E.add hb_cd⟩, rfl⟩
      have ha_bc_v' : pcmAddExtLE E a.val y₁.val v.val := hy₁ ▸ ha_bc_v
      have ha_b_cd_e : pcmAddExtLE E a.val y₃.val e.val := hy₃ ▸ heq_bcd ▸ ha_bcd_e
      have hbc_self : pcmAddExtLE E b.val c.val y₁.val := hy₁ ▸ pcmAddExtLE.self hbc
      have hbc_cd_bcd : pcmAddExtLE E y₁.val d.val y₃.val :=
        hy₁ ▸ hy₃ ▸ heq_bcd ▸ pcmAddExtLE.self hbc_d
      have hcd_self : pcmAddExtLE E c.val d.val y₂.val := hy₂ ▸ pcmAddExtLE.self hcd
      have hb_cd_self : pcmAddExtLE E b.val y₂.val y₃.val := hy₂ ▸ hy₃ ▸ pcmAddExtLE.self hb_cd
      have hu_cd_e : pcmAddExtLE E u.val y₂.val e.val := hy₂ ▸ (huc_v.assoc_right hvd_e).2
      have hq : (⟦{ a := a, b := b, habc := hab_u, fst := fw, snd := gx }⟧ :
          (convTensor W X).obj u) = convMk a b hab_u fw gx := rfl
      simp only [ConvCopresheaf.comp_app, convTensorHom_app_convMk, ConvCopresheaf.id_app]
      rw [hq,
        convAssocHom_app_convMk_of_witness W X Y hab_u huc_v hbc_self ha_bc_v',
        convAssocHom_app_convMk_of_witness W (convTensor X Y) Z ha_bc_v' hvd_e
          hbc_cd_bcd ha_b_cd_e,
        convTensorHom_app_convMk, ConvCopresheaf.id_app,
        convAssocHom_app_convMk_of_witness X Y Z hbc_self hbc_cd_bcd hcd_self hb_cd_self,
        convAssocHom_app_convMk_of_witness (convTensor W X) Y Z huc_v hvd_e hcd_self hu_cd_e,
        convAssocHom_app_convMk_of_witness W X (convTensor Y Z) hab_u hu_cd_e
          hb_cd_self ha_b_cd_e])
    (triangle := fun X Y ↦ by
      dsimp only [convCopresheaf_tensorObj, convCopresheaf_tensorUnit,
        convCopresheaf_tensorHom, convCopresheaf_whiskerLeft, convCopresheaf_whiskerRight,
        convCopresheaf_associator_hom, convCopresheaf_leftUnitor_hom,
        convCopresheaf_rightUnitor_hom]
      apply ConvCopresheaf.tensor_hom_ext₂
      intro a b x c d habx hxcd fx ⟨⟩ hy
      let hbc : E.Orth b.val c.val := (habx.assoc_right hxcd).1
      have hayd : pcmAddExtLE E a.val (E.add hbc) d.val := (habx.assoc_right hxcd).2
      have hacd : pcmAddExtLE E a.val c.val d.val := hxcd.mono_left habx.extLE_left
      simp only [ConvCopresheaf.comp_app]
      rw [convAssocHom_app_convMk_of_witness X (convUnit E) Y habx hxcd
        (pcmAddExtLE.self hbc) hayd]
      simp only [convTensorHom_app_convMk, ConvCopresheaf.id_app,
        convRightUnitorHom_app_convMk]
      have hL := convMk_eq_of_le (F := X) (G := Y) (c := d)
        (le_refl a) (pcmAddExtLE.self hbc).extLE_right hacd hayd fx hy
      have hR := convMk_eq_of_le (F := X) (G := Y) (c := d)
        habx.extLE_left (le_refl c) hacd hxcd fx hy
      have hL' : convMk a (⟨E.add hbc⟩ : ExtensionOrder E) hayd fx
          (Y.map (homOfLE (pcmAddExtLE.self hbc).extLE_right) hy) = convMk a c hacd fx hy := by
        rw [hL]
        congr 1; rw [show homOfLE (le_refl a) = 𝟙 a from rfl, X.map_id]; simp
      have hR' : convMk x c hxcd (X.map (homOfLE habx.extLE_left) fx) hy =
          convMk a c hacd fx hy := by
        rw [hR]
        congr 1; rw [show homOfLE (le_refl c) = 𝟙 c from rfl, Y.map_id]; simp
      exact hL'.trans hR'.symm)

end MonoidalStructure

/-! ### Pointwise cartesian structure `(×, K)` and duoidal interchange -/

section DuoidalStructure

variable {E : PartialCommMonoid.{u}}

/-- Pointwise cartesian product `(F × G)(e) := F(e) × G(e)` on `ConvCopresheaf E`. -/
@[expose, implicit_reducible]
def pointwiseProd.{v', u'} {E : PartialCommMonoid.{u'}}
    (F G : ConvCopresheaf.{v', u'} E) : ConvCopresheaf.{v', u'} E :=
  ConvCopresheaf.ofMap
    (fun e ↦ F.obj e × G.obj e)
    (fun h p ↦ (F.map (homOfLE h) p.1, G.map (homOfLE h) p.2))
    (fun e ⟨x, y⟩ ↦ by change (F.map (𝟙 e) x, G.map (𝟙 e) y) = (x, y); simp)
    (fun hab hbc ⟨x, y⟩ ↦ by
      change (F.map (homOfLE hbc) (F.map (homOfLE hab) x),
          G.map (homOfLE hbc) (G.map (homOfLE hab) y)) =
        (F.map (homOfLE (hab.trans hbc)) x, G.map (homOfLE (hab.trans hbc)) y)
      rw [← CategoryTheory.types_comp_apply, ← CategoryTheory.types_comp_apply,
        ← F.map_comp, ← G.map_comp]; rfl)

@[simp]
theorem pointwiseProd_obj (F G : ConvCopresheaf.{v, u} E) (e : ExtensionOrder E) :
    (pointwiseProd F G).obj e = (F.obj e × G.obj e) := rfl

theorem pointwiseProd_map_apply (F G : ConvCopresheaf.{v, u} E)
    {e e' : ExtensionOrder E} (f : e ⟶ e') (p : F.obj e × G.obj e) :
    (pointwiseProd F G).map f p = (F.map f p.1, G.map f p.2) := rfl

/-- Functorial action of `pointwiseProd` on morphisms. -/
@[expose]
def pointwiseProdHom {F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E}
    (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) :
    pointwiseProd F₁ G₁ ⟶ pointwiseProd F₂ G₂ :=
  ConvCopresheaf.homMk
    (fun e p ↦ (α.app e p.1, β.app e p.2))
    (fun h p ↦ Prod.ext (α.naturality_le h p.1) (β.naturality_le h p.2))

@[simp]
theorem pointwiseProdHom_app {F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E}
    (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) (e : ExtensionOrder E) (p : F₁.obj e × G₁.obj e) :
    (pointwiseProdHom α β).app e p = (α.app e p.1, β.app e p.2) := rfl

/-- First projection `F × G ⟶ F` of the pointwise cartesian product. -/
def pointwiseFst (F G : ConvCopresheaf.{v, u} E) : pointwiseProd F G ⟶ F :=
  ConvCopresheaf.homMk (fun _ p ↦ p.1) (fun _ _ ↦ rfl)

/-- Second projection `F × G ⟶ G` of the pointwise cartesian product. -/
def pointwiseSnd (F G : ConvCopresheaf.{v, u} E) : pointwiseProd F G ⟶ G :=
  ConvCopresheaf.homMk (fun _ p ↦ p.2) (fun _ _ ↦ rfl)

/-- Universal pairing `H ⟶ F × G` into the pointwise cartesian product. -/
@[expose]
def pointwiseLift {H F G : ConvCopresheaf.{v, u} E} (α : H ⟶ F) (β : H ⟶ G) :
    H ⟶ pointwiseProd F G :=
  ConvCopresheaf.homMk
    (fun e z ↦ (α.app e z, β.app e z))
    (fun h z ↦ Prod.ext (α.naturality_le h z) (β.naturality_le h z))

@[simp]
theorem pointwiseLift_app {H F G : ConvCopresheaf.{v, u} E} (α : H ⟶ F) (β : H ⟶ G)
    (e : ExtensionOrder E) (z : H.obj e) :
    (pointwiseLift α β).app e z = (α.app e z, β.app e z) := rfl

/-- Pointwise cartesian unit `K(e) := {*}` on `ConvCopresheaf E`, constant at `PUnit`. -/
@[expose, implicit_reducible]
def pointwiseUnit.{v', u'} (E : PartialCommMonoid.{u'}) : ConvCopresheaf.{v', u'} E :=
  convUnit.{v', u'} E

@[simp]
theorem pointwiseUnit_obj (E : PartialCommMonoid.{u}) (e : ExtensionOrder E) :
    (pointwiseUnit.{v, u} E).obj e = PUnit.{(max u v) + 1} := rfl

/-- Unique terminal morphism `F ⟶ K` into `pointwiseUnit E`. -/
def pointwiseTerminal (F : ConvCopresheaf.{v, u} E) : F ⟶ pointwiseUnit.{v, u} E :=
  ConvCopresheaf.homMk (fun _ _ ↦ PUnit.unit) (fun _ _ ↦ rfl)

/-- Associator isomorphism `(F × G) × H ≅ F × (G × H)` for the pointwise cartesian product. -/
def pointwiseAssociator (F G H : ConvCopresheaf.{v, u} E) :
    pointwiseProd (pointwiseProd F G) H ≅ pointwiseProd F (pointwiseProd G H) where
  hom := ConvCopresheaf.homMk (fun _ p ↦ (p.1.1, (p.1.2, p.2))) (fun _ _ ↦ rfl)
  inv := ConvCopresheaf.homMk (fun _ p ↦ ((p.1, p.2.1), p.2.2)) (fun _ _ ↦ rfl)
  hom_inv_id := by ext _ ⟨⟨_, _⟩, _⟩; rfl
  inv_hom_id := by ext _ ⟨_, ⟨_, _⟩⟩; rfl

/-- Left unitor isomorphism `K × F ≅ F` for the pointwise cartesian product. -/
def pointwiseLeftUnitor (F : ConvCopresheaf.{v, u} E) :
    pointwiseProd (pointwiseUnit.{v, u} E) F ≅ F where
  hom := ConvCopresheaf.homMk (fun _ p ↦ p.2) (fun _ _ ↦ rfl)
  inv := ConvCopresheaf.homMk (fun _ x ↦ (PUnit.unit, x)) (fun _ _ ↦ rfl)
  hom_inv_id := by ext _ ⟨⟨⟩, _⟩; rfl
  inv_hom_id := by ext _ _; rfl

/-- Right unitor isomorphism `F × K ≅ F` for the pointwise cartesian product. -/
def pointwiseRightUnitor (F : ConvCopresheaf.{v, u} E) :
    pointwiseProd F (pointwiseUnit.{v, u} E) ≅ F where
  hom := ConvCopresheaf.homMk (fun _ p ↦ p.1) (fun _ _ ↦ rfl)
  inv := ConvCopresheaf.homMk (fun _ x ↦ (x, PUnit.unit)) (fun _ _ ↦ rfl)
  hom_inv_id := by ext _ ⟨_, ⟨⟩⟩; rfl
  inv_hom_id := by ext _ _; rfl

/-- The duoidal interchange morphism `(F₁ × F₂) * (G₁ × G₂) ⟶ (F₁ * G₁) × (F₂ * G₂)`
linking Day convolution `(*, J)` with the pointwise cartesian structure `(×, K)`. -/
@[expose]
noncomputable def duoidalInterchange (F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E) :
    (pointwiseProd F₁ F₂) ⊗ (pointwiseProd G₁ G₂) ⟶
      pointwiseProd (F₁ ⊗ G₁) (F₂ ⊗ G₂) :=
  ConvCopresheaf.homOfBilinear
    { app := fun a b _ habc x y ↦
        (convMk a b habc x.1 y.1, convMk a b habc x.2 y.2)
      compat := fun ha hb habc ha'b'c x y ↦
        Prod.ext
          (convMk_eq_of_le ha hb habc ha'b'c x.1 y.1).symm
          (convMk_eq_of_le ha hb habc ha'b'c x.2 y.2).symm
      naturality := fun _ _ _ _ ↦ rfl }

theorem duoidalInterchange_app_convMk (F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F₁.obj a × F₂.obj a) (y : G₁.obj b × G₂.obj b) :
    (duoidalInterchange F₁ F₂ G₁ G₂).app c (convMk a b habc x y) =
      (convMk a b habc x.1 y.1, convMk a b habc x.2 y.2) := rfl

/-- Naturality of `duoidalInterchange` in all four arguments. -/
theorem duoidalInterchange_naturality
    {F₁ F₁' F₂ F₂' G₁ G₁' G₂ G₂' : ConvCopresheaf.{v, u} E}
    (α₁ : F₁ ⟶ F₁') (α₂ : F₂ ⟶ F₂') (β₁ : G₁ ⟶ G₁') (β₂ : G₂ ⟶ G₂') :
    ((pointwiseProdHom α₁ α₂) ⊗ₘ (pointwiseProdHom β₁ β₂)) ≫
        duoidalInterchange F₁' F₂' G₁' G₂' =
      duoidalInterchange F₁ F₂ G₁ G₂ ≫
        pointwiseProdHom (α₁ ⊗ₘ β₁) (α₂ ⊗ₘ β₂) :=
  ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl

private def tensorMk {F G : ConvCopresheaf.{v, u} E} (a b : ExtensionOrder E)
    {c : ExtensionOrder E} (habc : pcmAddExtLE E a.val b.val c.val)
    (fx : F.obj a) (gy : G.obj b) : (F ⊗ G).obj c :=
  convMk a b habc fx gy

private theorem conv_whiskerRight_app_tensorMk {F F' G : ConvCopresheaf.{v, u} E}
    (α : F ⟶ F') (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (fx : F.obj a) (gy : G.obj b) :
    (α ▷ G).app c (tensorMk a b habc fx gy) = tensorMk a b habc (α.app a fx) gy := rfl

private theorem conv_whiskerLeft_app_tensorMk {F G G' : ConvCopresheaf.{v, u} E}
    (β : G ⟶ G') (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (fx : F.obj a) (gy : G.obj b) :
    (F ◁ β).app c (tensorMk a b habc fx gy) = tensorMk a b habc fx (β.app b gy) := rfl

private theorem duoidalInterchange_app_tensorMk (F₁ F₂ G₁ G₂ : ConvCopresheaf.{v, u} E)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : (pointwiseProd F₁ F₂).obj a) (y : (pointwiseProd G₁ G₂).obj b) :
    (duoidalInterchange F₁ F₂ G₁ G₂).app c (tensorMk a b habc x y) =
      (tensorMk a b habc x.1 y.1, tensorMk a b habc x.2 y.2) := rfl

private theorem conv_assoc_hom_app_tensorMk_of_witness (F G H : ConvCopresheaf.{v, u} E)
    {a b c x y d : ExtensionOrder E}
    (habx : pcmAddExtLE E a.val b.val x.val) (hxcd : pcmAddExtLE E x.val c.val d.val)
    (hbcy : pcmAddExtLE E b.val c.val y.val) (hayd : pcmAddExtLE E a.val y.val d.val)
    (fx : F.obj a) (gy : G.obj b) (hz : H.obj c) :
    (α_ F G H).hom.app d (tensorMk x c hxcd (tensorMk a b habx fx gy) hz) =
      tensorMk a y hayd fx (tensorMk b c hbcy gy hz) :=
  convAssocHom_app_convMk_of_witness F G H habx hxcd hbcy hayd fx gy hz

private theorem conv_monoidal_tensor_hom_ext₂ {F G H K : ConvCopresheaf.{v, u} E}
    {α β : (F ⊗ G) ⊗ H ⟶ K}
    (h : ∀ (a b x c d : ExtensionOrder E) (habx : pcmAddExtLE E a.val b.val x.val)
      (hxcd : pcmAddExtLE E x.val c.val d.val) (fx : F.obj a) (gy : G.obj b) (hz : H.obj c),
      α.app d (tensorMk x c hxcd (tensorMk a b habx fx gy) hz) =
        β.app d (tensorMk x c hxcd (tensorMk a b habx fx gy) hz)) :
    α = β :=
  ConvCopresheaf.tensor_hom_ext₂ h

/-- Associativity of `duoidalInterchange` with respect to the Day convolution associator. -/
theorem duoidalInterchange_conv_assoc
    (F₁ F₂ G₁ G₂ H₁ H₂ : ConvCopresheaf.{v, u} E) :
    (duoidalInterchange F₁ F₂ G₁ G₂ ▷ pointwiseProd H₁ H₂) ≫
        duoidalInterchange (F₁ ⊗ G₁) (F₂ ⊗ G₂) H₁ H₂ ≫
        pointwiseProdHom (α_ F₁ G₁ H₁).hom (α_ F₂ G₂ H₂).hom =
      (α_ (pointwiseProd F₁ F₂) (pointwiseProd G₁ G₂) (pointwiseProd H₁ H₂)).hom ≫
        (pointwiseProd F₁ F₂ ◁ duoidalInterchange G₁ G₂ H₁ H₂) ≫
        duoidalInterchange F₁ F₂ (G₁ ⊗ H₁) (G₂ ⊗ H₂) := by
  apply conv_monoidal_tensor_hom_ext₂
  intro a b x c d habx hxcd fx gy hz
  let hbc := (habx.assoc_right hxcd).1
  obtain ⟨y, hy⟩ : { y : ExtensionOrder E // y.val = E.add hbc } := ⟨⟨E.add hbc⟩, rfl⟩
  have hbcy : pcmAddExtLE E b.val c.val y.val := hy ▸ pcmAddExtLE.self hbc
  have hayd : pcmAddExtLE E a.val y.val d.val := hy ▸ (habx.assoc_right hxcd).2
  simp only [ConvCopresheaf.comp_app, pointwiseProdHom_app]
  rw [conv_whiskerRight_app_tensorMk, duoidalInterchange_app_tensorMk,
    duoidalInterchange_app_tensorMk,
    conv_assoc_hom_app_tensorMk_of_witness F₁ G₁ H₁ habx hxcd hbcy hayd,
    conv_assoc_hom_app_tensorMk_of_witness F₂ G₂ H₂ habx hxcd hbcy hayd,
    conv_assoc_hom_app_tensorMk_of_witness (pointwiseProd F₁ F₂) (pointwiseProd G₁ G₂)
      (pointwiseProd H₁ H₂) habx hxcd hbcy hayd,
    conv_whiskerLeft_app_tensorMk, duoidalInterchange_app_tensorMk,
    duoidalInterchange_app_tensorMk]

/-- Associativity of `duoidalInterchange` with respect to `pointwiseAssociator`. -/
theorem duoidalInterchange_pointwise_assoc
    (F₁ F₂ F₃ G₁ G₂ G₃ : ConvCopresheaf.{v, u} E) :
    ((pointwiseAssociator F₁ F₂ F₃).hom ⊗ₘ (pointwiseAssociator G₁ G₂ G₃).hom) ≫
        duoidalInterchange F₁ (pointwiseProd F₂ F₃) G₁ (pointwiseProd G₂ G₃) ≫
        pointwiseProdHom (𝟙 (F₁ ⊗ G₁)) (duoidalInterchange F₂ F₃ G₂ G₃) =
      duoidalInterchange (pointwiseProd F₁ F₂) F₃ (pointwiseProd G₁ G₂) G₃ ≫
        pointwiseProdHom (duoidalInterchange F₁ F₂ G₁ G₂) (𝟙 (F₃ ⊗ G₃)) ≫
        (pointwiseAssociator (F₁ ⊗ G₁) (F₂ ⊗ G₂) (F₃ ⊗ G₃)).hom :=
  ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl

/-- Duoidal multiplication `J × J ⟶ J` of the convolution unit under `pointwiseProd`. -/
def duoidalUnitMul :
    pointwiseProd (convUnit.{v, u} E) (convUnit.{v, u} E) ⟶ convUnit.{v, u} E :=
  (pointwiseLeftUnitor (convUnit.{v, u} E)).hom

/-- Duoidal comultiplication `K ⟶ K * K` of the pointwise unit under `convTensor`. -/
noncomputable def duoidalPointwiseUnitComul :
    pointwiseUnit.{v, u} E ⟶ (pointwiseUnit.{v, u} E) ⊗ (pointwiseUnit.{v, u} E) :=
  (λ_ (pointwiseUnit.{v, u} E)).inv

/-- Left unitality of `duoidalInterchange` with `duoidalUnitMul` and `(λ_ _)`. -/
theorem duoidalInterchange_conv_left_unital (F₁ F₂ : ConvCopresheaf.{v, u} E) :
    (duoidalUnitMul ▷ pointwiseProd F₁ F₂) ≫ (λ_ (pointwiseProd F₁ F₂)).hom =
      duoidalInterchange (convUnit.{v, u} E) (convUnit.{v, u} E) F₁ F₂ ≫
        pointwiseProdHom (λ_ F₁).hom (λ_ F₂).hom :=
  ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl

/-- Right unitality of `duoidalInterchange` with `duoidalUnitMul` and `(ρ_ _)`. -/
theorem duoidalInterchange_conv_right_unital (F₁ F₂ : ConvCopresheaf.{v, u} E) :
    (pointwiseProd F₁ F₂ ◁ duoidalUnitMul) ≫ (ρ_ (pointwiseProd F₁ F₂)).hom =
      duoidalInterchange F₁ F₂ (convUnit.{v, u} E) (convUnit.{v, u} E) ≫
        pointwiseProdHom (ρ_ F₁).hom (ρ_ F₂).hom :=
  ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl

end DuoidalStructure


end Papers.arxiv_2603_16375

end
