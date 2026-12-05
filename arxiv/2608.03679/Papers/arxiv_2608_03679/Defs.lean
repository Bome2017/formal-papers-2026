module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.InvolutionLattice

/-!
# Algebraic Definitions for Modal and $\mathbf{S4}$ De Morgan Algebras (`arXiv:2608.03679v1`)

This module defines morphisms and modal expansions of De Morgan algebras from Joseph McDonald
and Filip Jankovec, *The pairwise Stone space of an S4 De Morgan algebra* (`arXiv:2608.03679v1`),
inside `namespace Papers.«arxiv-2608.03679»` on top of `InvolutionLattice.DeMorganAlgebra`.

## Main declarations

- `Papers.«arxiv-2608.03679».DeMorganHomClass`, `DeMorganHom`, `DeMorganEquiv`: homomorphisms and
  isomorphisms of De Morgan algebras.
- `Papers.«arxiv-2608.03679».ModalDeMorganAlgebra`, `ModalDeMorganAlgebra.delta`: modal De Morgan
  algebras with normal additive possibility operator $\nabla$ and dual necessity operator
  $\Delta a := -\nabla(-a)$.
- `Papers.«arxiv-2608.03679».S4DeMorganAlgebra`: $\mathbf{S4}$ De Morgan algebras.
- `Papers.«arxiv-2608.03679».S4DeMorganHomClass`, `S4DeMorganHom`, `S4DeMorganEquiv`:
  homomorphisms and isomorphisms of $\mathbf{S4}$ De Morgan algebras.

## Source correspondence

Formalizes Definitions 2.2, 2.4, and 4.4 and Remark 2.3 of `main.tex`
(`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open InvolutionLattice

/-! ### De Morgan algebra homomorphisms and isomorphisms -/

section DeMorganMorphisms

/-- `DeMorganHomClass F A B` asserts that `F` is a type of bounded lattice homomorphisms from `A`
to `B` preserving the De Morgan involution `InvolutionLattice.inv`. -/
class DeMorganHomClass (F A B : Type*) [DeMorganAlgebra A] [DeMorganAlgebra B]
    [FunLike F A B] : Prop extends BoundedLatticeHomClass F A B where
  /-- A De Morgan algebra homomorphism commutes with De Morgan involution: $f(-a) = -f(a)$. -/
  map_inv (f : F) (a : A) : f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a)

attribute [local simp, local grind =] DeMorganHomClass.map_inv

/-- Bundled De Morgan algebra homomorphisms from `A` to `B`, extending `BoundedLatticeHom A B`
with preservation of `InvolutionLattice.inv`. -/
structure DeMorganHom (A B : Type*) [DeMorganAlgebra A] [DeMorganAlgebra B]
    extends BoundedLatticeHom A B where
  /-- A De Morgan algebra homomorphism preserves `InvolutionLattice.inv`. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)

namespace DeMorganHom

variable {A B C D : Type*}
  [DeMorganAlgebra A] [DeMorganAlgebra B] [DeMorganAlgebra C] [DeMorganAlgebra D]

/-- `FunLike` instance for bundled De Morgan algebra homomorphisms. -/
instance instFunLike : FunLike (DeMorganHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `DeMorganHomClass` instance for bundled De Morgan algebra homomorphisms. -/
instance instDeMorganHomClass : DeMorganHomClass (DeMorganHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_inv f := f.map_inv'

/-- The underlying function `f.toFun` of a De Morgan homomorphism agrees with `⇑f`. -/
@[simp, grind =]
lemma toFun_eq_coe (f : DeMorganHom A B) : f.toFun = f := rfl

/-- Coercing `f.toBoundedLatticeHom` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toBoundedLatticeHom (f : DeMorganHom A B) : ⇑f.toBoundedLatticeHom = f := rfl

/-- Coercion of `DeMorganHom.mk f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_mk (f : BoundedLatticeHom A B) (hf) : ⇑(DeMorganHom.mk f hf) = f := rfl

/-- Two De Morgan algebra homomorphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {f g : DeMorganHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- A bundled De Morgan algebra homomorphism commutes with `InvolutionLattice.inv`. -/
@[grind =]
protected lemma map_inv (f : DeMorganHom A B) (a : A) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) :=
  DeMorganHomClass.map_inv f a

variable (A) in
/-- Identity De Morgan algebra homomorphism on `A`. -/
@[expose] protected def id : DeMorganHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl

/-- Endomorphisms `DeMorganHom A A` are inhabited by `DeMorganHom.id A`. -/
instance instInhabited : Inhabited (DeMorganHom A A) := ⟨DeMorganHom.id A⟩

/-- Coercion of `DeMorganHom.id A` is the identity function. -/
@[simp, grind =]
lemma coe_id : ⇑(DeMorganHom.id A) = _root_.id := rfl

/-- Evaluation of `DeMorganHom.id A` returns its argument unchanged. -/
@[simp, grind =]
lemma id_apply (a : A) : DeMorganHom.id A a = a := rfl

/-- Composition of bundled De Morgan algebra homomorphisms. -/
@[expose] def comp (g : DeMorganHom B C) (f : DeMorganHom A B) : DeMorganHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by simp

/-- Coercion of composed De Morgan homomorphisms is function composition. -/
@[simp, grind =]
lemma coe_comp (g : DeMorganHom B C) (f : DeMorganHom A B) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed De Morgan homomorphisms. -/
@[simp, grind =]
lemma comp_apply (g : DeMorganHom B C) (f : DeMorganHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Associativity of composition of De Morgan homomorphisms. -/
@[simp, grind =]
lemma comp_assoc (h : DeMorganHom C D) (g : DeMorganHom B C) (f : DeMorganHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for De Morgan homomorphism composition. -/
@[simp, grind =]
lemma comp_id (f : DeMorganHom A B) : f.comp (DeMorganHom.id A) = f := rfl

/-- Left identity law for De Morgan homomorphism composition. -/
@[simp, grind =]
lemma id_comp (f : DeMorganHom A B) : (DeMorganHom.id B).comp f = f := rfl

end DeMorganHom

/-- Bundled De Morgan algebra isomorphisms from `A` to `B`, extending order isomorphisms `A ≃o B`
with preservation of `InvolutionLattice.inv`. -/
structure DeMorganEquiv (A B : Type*) [DeMorganAlgebra A] [DeMorganAlgebra B] extends A ≃o B where
  /-- A De Morgan algebra isomorphism preserves `InvolutionLattice.inv`. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)

namespace DeMorganEquiv

variable {A B C : Type*} [DeMorganAlgebra A] [DeMorganAlgebra B] [DeMorganAlgebra C]

/-- Forgetting `map_inv'` from `DeMorganEquiv A B` to `A ≃o B` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : DeMorganEquiv A B → (A ≃o B))
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr

/-- `FunLike` instance for bundled De Morgan algebra isomorphisms. -/
instance instFunLike : FunLike (DeMorganEquiv A B) A B where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

/-- `EquivLike` instance for bundled De Morgan algebra isomorphisms. -/
instance instEquivLike : EquivLike (DeMorganEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for bundled De Morgan algebra isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (DeMorganEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- `DeMorganHomClass` instance for bundled De Morgan algebra isomorphisms. -/
instance instDeMorganHomClass : DeMorganHomClass (DeMorganEquiv A B) A B where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_inv e := e.map_inv'

/-- Coercing the underlying order isomorphism `e.toRelIso` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toRelIso (e : DeMorganEquiv A B) : ⇑e.toRelIso = e := rfl

/-- Coercion of `DeMorganEquiv.mk e he` equals `⇑e`. -/
@[simp, grind =]
lemma coe_mk (e : A ≃o B) (he) : ⇑(DeMorganEquiv.mk e he) = e := rfl

/-- Two De Morgan algebra isomorphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : DeMorganEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A bundled De Morgan algebra isomorphism commutes with `InvolutionLattice.inv`. -/
@[grind =]
protected lemma map_inv (e : DeMorganEquiv A B) (a : A) :
    e (InvolutionLattice.inv a) = InvolutionLattice.inv (e a) :=
  DeMorganHomClass.map_inv e a

/-- Reinterpret a De Morgan algebra isomorphism as a bundled `DeMorganHom`. -/
@[expose] def toDeMorganHom (e : DeMorganEquiv A B) : DeMorganHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := DeMorganHomClass.map_inv e

/-- Coercion of `e.toDeMorganHom` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toDeMorganHom (e : DeMorganEquiv A B) : ⇑e.toDeMorganHom = e := rfl

/-- Pointwise evaluation of `e.toDeMorganHom` agrees with `e`. -/
@[simp, grind =]
lemma toDeMorganHom_apply (e : DeMorganEquiv A B) (a : A) : e.toDeMorganHom a = e a := rfl

variable (A) in
/-- Reflexive (identity) De Morgan algebra isomorphism on `A`. -/
@[expose] protected def refl : DeMorganEquiv A A where
  toRelIso := OrderIso.refl A
  map_inv' _ := rfl

/-- Automorphisms `DeMorganEquiv A A` are inhabited by `DeMorganEquiv.refl A`. -/
instance instInhabited : Inhabited (DeMorganEquiv A A) := ⟨DeMorganEquiv.refl A⟩

/-- Coercion of `DeMorganEquiv.refl A` is the identity function. -/
@[simp, grind =]
lemma coe_refl : ⇑(DeMorganEquiv.refl A) = _root_.id := rfl

/-- Evaluation of `DeMorganEquiv.refl A` returns its argument unchanged. -/
@[simp, grind =]
lemma refl_apply (a : A) : DeMorganEquiv.refl A a = a := rfl

/-- Inverse of a De Morgan algebra isomorphism. -/
@[expose] protected def symm (e : DeMorganEquiv A B) : DeMorganEquiv B A where
  toRelIso := e.toRelIso.symm
  map_inv' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (InvolutionLattice.inv b)) =
      e.toFun (InvolutionLattice.inv (e.invFun b))
    rw [e.map_inv', e.right_inv, e.right_inv]

/-- Coercion of `e.toRelIso.symm` agrees with `⇑e.symm`. -/
@[simp, grind =]
lemma coe_toRelIso_symm (e : DeMorganEquiv A B) : ⇑e.toRelIso.symm = e.symm := rfl

/-- Left inverse law `e.symm (e a) = a` for a De Morgan isomorphism. -/
@[simp, grind =]
lemma symm_apply_apply (e : DeMorganEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law `e (e.symm b) = b` for a De Morgan isomorphism. -/
@[simp, grind =]
lemma apply_symm_apply (e : DeMorganEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Involution law `e.symm.symm = e` for De Morgan isomorphism inversion. -/
@[simp, grind =]
lemma symm_symm (e : DeMorganEquiv A B) : e.symm.symm = e := rfl

/-- The inverse of `DeMorganEquiv.refl A` is itself. -/
@[simp, grind =]
lemma symm_refl : (DeMorganEquiv.refl A).symm = DeMorganEquiv.refl A := rfl

/-- Transitive composition of De Morgan algebra isomorphisms. -/
@[expose] protected def trans (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) :
    DeMorganEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_inv' a := by
    change e₂ (e₁ (InvolutionLattice.inv a)) = InvolutionLattice.inv (e₂ (e₁ a))
    rw [DeMorganHomClass.map_inv, DeMorganHomClass.map_inv]

/-- Coercion of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
@[simp, grind =]
lemma coe_trans (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Left identity law for `DeMorganEquiv.trans`. -/
@[simp, grind =]
lemma refl_trans (e : DeMorganEquiv A B) : (DeMorganEquiv.refl A).trans e = e := rfl

/-- Right identity law for `DeMorganEquiv.trans`. -/
@[simp, grind =]
lemma trans_refl (e : DeMorganEquiv A B) : e.trans (DeMorganEquiv.refl B) = e := rfl

/-- Inverse evaluation of a composed De Morgan isomorphism. -/
@[simp, grind =]
lemma symm_trans_apply (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Any bijective De Morgan algebra homomorphism upgrades to a `DeMorganEquiv`. -/
@[expose] noncomputable def ofBijective (f : DeMorganHom A B) (hf : Function.Bijective f) :
    DeMorganEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_inv' := f.map_inv

/-- Coercion of `DeMorganEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_ofBijective (f : DeMorganHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Pointwise evaluation of `DeMorganEquiv.ofBijective f hf` equals `f`. -/
lemma ofBijective_apply (f : DeMorganHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end DeMorganEquiv

end DeMorganMorphisms

/-! ### Modal and $\mathbf{S4}$ De Morgan algebras -/

section ModalAndS4DeMorganAlgebras

/-- A **modal De Morgan algebra** is a De Morgan algebra $A$ equipped with a normal additive
possibility-type operator $\nabla : A \to A$ satisfying $\nabla(a \vee b) = \nabla a \vee \nabla b$
and $\nabla 0 = 0$. -/
class ModalDeMorganAlgebra (A : Type*) extends DeMorganAlgebra A where
  /-- The normal additive modal operator $\nabla : A \to A$. -/
  nabla : A → A
  /-- Additivity of $\nabla$ over binary joins: $\nabla(a \vee b) = \nabla a \vee \nabla b$. -/
  nabla_sup : ∀ a b : A, nabla (a ⊔ b) = nabla a ⊔ nabla b
  /-- Normality of $\nabla$ at the bottom element: $\nabla 0 = 0$. -/
  nabla_bot : nabla (⊥ : A) = ⊥

attribute [simp, grind =] ModalDeMorganAlgebra.nabla_sup ModalDeMorganAlgebra.nabla_bot

namespace ModalDeMorganAlgebra

variable {A : Type*} [ModalDeMorganAlgebra A]

/-- Dual necessity-type operator $\Delta a := -\nabla(-a)$ on a modal De Morgan algebra. -/
@[expose] def delta (a : A) : A :=
  InvolutionLattice.inv (nabla (InvolutionLattice.inv a))

/-- Definitional unfolding of `ModalDeMorganAlgebra.delta`. -/
lemma delta_def (a : A) :
    delta a = InvolutionLattice.inv (nabla (InvolutionLattice.inv a)) :=
  rfl

end ModalDeMorganAlgebra

/-- An **$\mathbf{S4}$ De Morgan algebra** is a modal De Morgan algebra $\langle A; \nabla \rangle$
whose modal operator $\nabla$ is increasing ($a \le \nabla a$) and idempotent
($\nabla(\nabla a) = \nabla a$). -/
class S4DeMorganAlgebra (A : Type*) extends ModalDeMorganAlgebra A where
  /-- Extensivity (increasingness) of $\nabla$: $a \le \nabla a$. -/
  le_nabla : ∀ a : A, a ≤ nabla a
  /-- Idempotence of $\nabla$: $\nabla(\nabla a) = \nabla a$. -/
  nabla_nabla : ∀ a : A, nabla (nabla a) = nabla a

attribute [simp, grind =] S4DeMorganAlgebra.nabla_nabla

end ModalAndS4DeMorganAlgebras

/-! ### $\mathbf{S4}$ De Morgan homomorphisms and isomorphisms -/

section S4DeMorganMorphisms

/-- `S4DeMorganHomClass F A B` asserts that `F` is a type of De Morgan algebra homomorphisms from
`A` to `B` preserving the modal closure operator `ModalDeMorganAlgebra.nabla`. -/
class S4DeMorganHomClass (F A B : Type*) [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]
    [FunLike F A B] : Prop extends DeMorganHomClass F A B where
  /-- An $\mathbf{S4}$ De Morgan homomorphism commutes with $\nabla$:
  $f(\nabla a) = \nabla f(a)$. -/
  map_nabla (f : F) (a : A) :
    f (ModalDeMorganAlgebra.nabla a) = ModalDeMorganAlgebra.nabla (f a)

attribute [local simp, local grind =] S4DeMorganHomClass.map_nabla

/-- Every `S4DeMorganHomClass` morphism automatically commutes with the dual interior operator
`ModalDeMorganAlgebra.delta`: $f(\Delta a) = \Delta f(a)$. -/
@[simp, grind =]
theorem S4DeMorganHomClass.map_delta {F A B : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]
    [FunLike F A B] [S4DeMorganHomClass F A B] (f : F) (a : A) :
    f (ModalDeMorganAlgebra.delta a) = ModalDeMorganAlgebra.delta (f a) := by
  rw [ModalDeMorganAlgebra.delta_def, ModalDeMorganAlgebra.delta_def,
    DeMorganHomClass.map_inv, S4DeMorganHomClass.map_nabla, DeMorganHomClass.map_inv]

/-- Bundled homomorphisms of $\mathbf{S4}$ De Morgan algebras, extending `DeMorganHom A B` with
preservation of `ModalDeMorganAlgebra.nabla`. -/
structure S4DeMorganHom (A B : Type*) [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]
    extends DeMorganHom A B where
  /-- An $\mathbf{S4}$ De Morgan homomorphism preserves `ModalDeMorganAlgebra.nabla`. -/
  map_nabla' : ∀ a : A, toFun (ModalDeMorganAlgebra.nabla a) = ModalDeMorganAlgebra.nabla (toFun a)

namespace S4DeMorganHom

variable {A B C D : Type*}
  [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] [S4DeMorganAlgebra C] [S4DeMorganAlgebra D]

/-- `FunLike` instance for bundled $\mathbf{S4}$ De Morgan homomorphisms. -/
instance instFunLike : FunLike (S4DeMorganHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `S4DeMorganHomClass` instance for bundled $\mathbf{S4}$ De Morgan homomorphisms. -/
instance instS4DeMorganHomClass : S4DeMorganHomClass (S4DeMorganHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_inv f := f.map_inv'
  map_nabla f := f.map_nabla'

/-- The underlying function `f.toFun` of an $\mathbf{S4}$ De Morgan homomorphism agrees with
`⇑f`. -/
@[simp, grind =]
lemma toFun_eq_coe (f : S4DeMorganHom A B) : f.toFun = f := rfl

/-- Coercing `f.toDeMorganHom` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toDeMorganHom (f : S4DeMorganHom A B) : ⇑f.toDeMorganHom = f := rfl

/-- Coercing `f.toBoundedLatticeHom` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toBoundedLatticeHom (f : S4DeMorganHom A B) : ⇑f.toBoundedLatticeHom = f := rfl

/-- Coercion of `S4DeMorganHom.mk f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_mk (f : DeMorganHom A B) (hf) : ⇑(S4DeMorganHom.mk f hf) = f := rfl

/-- Two $\mathbf{S4}$ De Morgan homomorphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {f g : S4DeMorganHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- A bundled $\mathbf{S4}$ De Morgan homomorphism commutes with `InvolutionLattice.inv`. -/
@[grind =]
protected lemma map_inv (f : S4DeMorganHom A B) (a : A) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) :=
  DeMorganHomClass.map_inv f a

/-- A bundled $\mathbf{S4}$ De Morgan homomorphism commutes with `ModalDeMorganAlgebra.nabla`. -/
@[grind =]
protected lemma map_nabla (f : S4DeMorganHom A B) (a : A) :
    f (ModalDeMorganAlgebra.nabla a) = ModalDeMorganAlgebra.nabla (f a) :=
  S4DeMorganHomClass.map_nabla f a

/-- A bundled $\mathbf{S4}$ De Morgan homomorphism commutes with `ModalDeMorganAlgebra.delta`. -/
@[grind =]
protected lemma map_delta (f : S4DeMorganHom A B) (a : A) :
    f (ModalDeMorganAlgebra.delta a) = ModalDeMorganAlgebra.delta (f a) :=
  S4DeMorganHomClass.map_delta f a

variable (A) in
/-- Identity $\mathbf{S4}$ De Morgan homomorphism on `A`. -/
@[expose] protected def id : S4DeMorganHom A A where
  toDeMorganHom := DeMorganHom.id A
  map_nabla' _ := rfl

/-- Endomorphisms `S4DeMorganHom A A` are inhabited by `S4DeMorganHom.id A`. -/
instance instInhabited : Inhabited (S4DeMorganHom A A) := ⟨S4DeMorganHom.id A⟩

/-- Coercion of `S4DeMorganHom.id A` is the identity function. -/
@[simp, grind =]
lemma coe_id : ⇑(S4DeMorganHom.id A) = _root_.id := rfl

/-- Evaluation of `S4DeMorganHom.id A` returns its argument unchanged. -/
@[simp, grind =]
lemma id_apply (a : A) : S4DeMorganHom.id A a = a := rfl

/-- Composition of bundled $\mathbf{S4}$ De Morgan homomorphisms. -/
@[expose] def comp (g : S4DeMorganHom B C) (f : S4DeMorganHom A B) : S4DeMorganHom A C where
  toDeMorganHom := g.toDeMorganHom.comp f.toDeMorganHom
  map_nabla' a := by simp

/-- Coercion of composed $\mathbf{S4}$ De Morgan homomorphisms is function composition. -/
@[simp, grind =]
lemma coe_comp (g : S4DeMorganHom B C) (f : S4DeMorganHom A B) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed $\mathbf{S4}$ De Morgan homomorphisms. -/
@[simp, grind =]
lemma comp_apply (g : S4DeMorganHom B C) (f : S4DeMorganHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Associativity of composition of $\mathbf{S4}$ De Morgan homomorphisms. -/
@[simp, grind =]
lemma comp_assoc (h : S4DeMorganHom C D) (g : S4DeMorganHom B C) (f : S4DeMorganHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for $\mathbf{S4}$ De Morgan homomorphism composition. -/
@[simp, grind =]
lemma comp_id (f : S4DeMorganHom A B) : f.comp (S4DeMorganHom.id A) = f := rfl

/-- Left identity law for $\mathbf{S4}$ De Morgan homomorphism composition. -/
@[simp, grind =]
lemma id_comp (f : S4DeMorganHom A B) : (S4DeMorganHom.id B).comp f = f := rfl

end S4DeMorganHom

/-- Bundled $\mathbf{S4}$ De Morgan algebra isomorphisms from `A` to `B`, extending
`DeMorganEquiv A B` with preservation of `ModalDeMorganAlgebra.nabla`. -/
structure S4DeMorganEquiv (A B : Type*) [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]
    extends DeMorganEquiv A B where
  /-- An $\mathbf{S4}$ De Morgan algebra isomorphism preserves `ModalDeMorganAlgebra.nabla`. -/
  map_nabla' : ∀ a : A, toFun (ModalDeMorganAlgebra.nabla a) = ModalDeMorganAlgebra.nabla (toFun a)

namespace S4DeMorganEquiv

variable {A B C : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] [S4DeMorganAlgebra C]

/-- Forgetting `map_nabla'` from `S4DeMorganEquiv A B` to `DeMorganEquiv A B` is injective. -/
lemma toDeMorganEquiv_injective :
    Function.Injective (toDeMorganEquiv : S4DeMorganEquiv A B → DeMorganEquiv A B)
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr

/-- `FunLike` instance for bundled $\mathbf{S4}$ De Morgan algebra isomorphisms. -/
instance instFunLike : FunLike (S4DeMorganEquiv A B) A B where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toDeMorganEquiv_injective

/-- `EquivLike` instance for bundled $\mathbf{S4}$ De Morgan algebra isomorphisms. -/
instance instEquivLike : EquivLike (S4DeMorganEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for bundled $\mathbf{S4}$ De Morgan algebra isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (S4DeMorganEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- `S4DeMorganHomClass` instance for bundled $\mathbf{S4}$ De Morgan algebra isomorphisms. -/
instance instS4DeMorganHomClass : S4DeMorganHomClass (S4DeMorganEquiv A B) A B where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_inv e := e.map_inv'
  map_nabla e := e.map_nabla'

/-- Coercing `e.toDeMorganEquiv` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toDeMorganEquiv (e : S4DeMorganEquiv A B) : ⇑e.toDeMorganEquiv = e := rfl

/-- Coercing `e.toRelIso` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toRelIso (e : S4DeMorganEquiv A B) : ⇑e.toRelIso = e := rfl

/-- Coercion of `S4DeMorganEquiv.mk e he` equals `⇑e`. -/
@[simp, grind =]
lemma coe_mk (e : DeMorganEquiv A B) (he) : ⇑(S4DeMorganEquiv.mk e he) = e := rfl

/-- Two $\mathbf{S4}$ De Morgan algebra isomorphisms are equal if and only if they agree
pointwise. -/
@[ext]
theorem ext {e₁ e₂ : S4DeMorganEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A bundled $\mathbf{S4}$ De Morgan isomorphism commutes with `InvolutionLattice.inv`. -/
@[grind =]
protected lemma map_inv (e : S4DeMorganEquiv A B) (a : A) :
    e (InvolutionLattice.inv a) = InvolutionLattice.inv (e a) :=
  DeMorganHomClass.map_inv e a

/-- A bundled $\mathbf{S4}$ De Morgan isomorphism commutes with `ModalDeMorganAlgebra.nabla`. -/
@[grind =]
protected lemma map_nabla (e : S4DeMorganEquiv A B) (a : A) :
    e (ModalDeMorganAlgebra.nabla a) = ModalDeMorganAlgebra.nabla (e a) :=
  S4DeMorganHomClass.map_nabla e a

/-- A bundled $\mathbf{S4}$ De Morgan isomorphism commutes with `ModalDeMorganAlgebra.delta`. -/
@[grind =]
protected lemma map_delta (e : S4DeMorganEquiv A B) (a : A) :
    e (ModalDeMorganAlgebra.delta a) = ModalDeMorganAlgebra.delta (e a) :=
  S4DeMorganHomClass.map_delta e a

/-- Reinterpret an $\mathbf{S4}$ De Morgan isomorphism as a bundled `S4DeMorganHom`. -/
@[expose] def toS4DeMorganHom (e : S4DeMorganEquiv A B) : S4DeMorganHom A B where
  toDeMorganHom := e.toDeMorganEquiv.toDeMorganHom
  map_nabla' := e.map_nabla'

/-- Coercion of `e.toS4DeMorganHom` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toS4DeMorganHom (e : S4DeMorganEquiv A B) : ⇑e.toS4DeMorganHom = e := rfl

/-- Pointwise evaluation of `e.toS4DeMorganHom` agrees with `e`. -/
@[simp, grind =]
lemma toS4DeMorganHom_apply (e : S4DeMorganEquiv A B) (a : A) : e.toS4DeMorganHom a = e a := rfl

variable (A) in
/-- Reflexive (identity) $\mathbf{S4}$ De Morgan algebra isomorphism on `A`. -/
@[expose] protected def refl : S4DeMorganEquiv A A where
  toDeMorganEquiv := DeMorganEquiv.refl A
  map_nabla' _ := rfl

/-- Automorphisms `S4DeMorganEquiv A A` are inhabited by `S4DeMorganEquiv.refl A`. -/
instance instInhabited : Inhabited (S4DeMorganEquiv A A) := ⟨S4DeMorganEquiv.refl A⟩

/-- Coercion of `S4DeMorganEquiv.refl A` is the identity function. -/
@[simp, grind =]
lemma coe_refl : ⇑(S4DeMorganEquiv.refl A) = _root_.id := rfl

/-- Evaluation of `S4DeMorganEquiv.refl A` returns its argument unchanged. -/
@[simp, grind =]
lemma refl_apply (a : A) : S4DeMorganEquiv.refl A a = a := rfl

/-- Inverse of an $\mathbf{S4}$ De Morgan algebra isomorphism. -/
@[expose] protected def symm (e : S4DeMorganEquiv A B) : S4DeMorganEquiv B A where
  toDeMorganEquiv := e.toDeMorganEquiv.symm
  map_nabla' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (ModalDeMorganAlgebra.nabla b)) =
      e.toFun (ModalDeMorganAlgebra.nabla (e.invFun b))
    rw [e.map_nabla', e.right_inv, e.right_inv]

/-- Coercion of `e.toDeMorganEquiv.symm` agrees with `⇑e.symm`. -/
@[simp, grind =]
lemma coe_toDeMorganEquiv_symm (e : S4DeMorganEquiv A B) :
    ⇑e.toDeMorganEquiv.symm = e.symm := rfl

/-- Left inverse law `e.symm (e a) = a` for an $\mathbf{S4}$ De Morgan isomorphism. -/
@[simp, grind =]
lemma symm_apply_apply (e : S4DeMorganEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law `e (e.symm b) = b` for an $\mathbf{S4}$ De Morgan isomorphism. -/
@[simp, grind =]
lemma apply_symm_apply (e : S4DeMorganEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Involution law `e.symm.symm = e` for $\mathbf{S4}$ De Morgan isomorphism inversion. -/
@[simp, grind =]
lemma symm_symm (e : S4DeMorganEquiv A B) : e.symm.symm = e := rfl

/-- The inverse of `S4DeMorganEquiv.refl A` is itself. -/
@[simp, grind =]
lemma symm_refl : (S4DeMorganEquiv.refl A).symm = S4DeMorganEquiv.refl A := rfl

/-- Transitive composition of $\mathbf{S4}$ De Morgan algebra isomorphisms. -/
@[expose] protected def trans (e₁ : S4DeMorganEquiv A B) (e₂ : S4DeMorganEquiv B C) :
    S4DeMorganEquiv A C where
  toDeMorganEquiv := e₁.toDeMorganEquiv.trans e₂.toDeMorganEquiv
  map_nabla' a := by
    change e₂ (e₁ (ModalDeMorganAlgebra.nabla a)) = ModalDeMorganAlgebra.nabla (e₂ (e₁ a))
    rw [S4DeMorganHomClass.map_nabla, S4DeMorganHomClass.map_nabla]

/-- Coercion of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
@[simp, grind =]
lemma coe_trans (e₁ : S4DeMorganEquiv A B) (e₂ : S4DeMorganEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : S4DeMorganEquiv A B) (e₂ : S4DeMorganEquiv B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Left identity law for `S4DeMorganEquiv.trans`. -/
@[simp, grind =]
lemma refl_trans (e : S4DeMorganEquiv A B) : (S4DeMorganEquiv.refl A).trans e = e := rfl

/-- Right identity law for `S4DeMorganEquiv.trans`. -/
@[simp, grind =]
lemma trans_refl (e : S4DeMorganEquiv A B) : e.trans (S4DeMorganEquiv.refl B) = e := rfl

/-- Inverse evaluation of a composed $\mathbf{S4}$ De Morgan isomorphism. -/
@[simp, grind =]
lemma symm_trans_apply (e₁ : S4DeMorganEquiv A B) (e₂ : S4DeMorganEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Any bijective $\mathbf{S4}$ De Morgan homomorphism upgrades to an `S4DeMorganEquiv`. -/
@[expose] noncomputable def ofBijective (f : S4DeMorganHom A B) (hf : Function.Bijective f) :
    S4DeMorganEquiv A B where
  toDeMorganEquiv := DeMorganEquiv.ofBijective f.toDeMorganHom hf
  map_nabla' := f.map_nabla

/-- Coercion of `S4DeMorganEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_ofBijective (f : S4DeMorganHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Pointwise evaluation of `S4DeMorganEquiv.ofBijective f hf` equals `f`. -/
lemma ofBijective_apply (f : S4DeMorganHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end S4DeMorganEquiv

end S4DeMorganMorphisms

end Papers.arxiv_2608_03679
