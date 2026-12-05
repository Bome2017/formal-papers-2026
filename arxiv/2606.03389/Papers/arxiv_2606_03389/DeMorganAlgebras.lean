module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Spectral duality for some
   modal and residuated groupoid expansions of De Morgan algebras", arXiv:2606.03389 (v1),
   https://arxiv.org/abs/2606.03389v1.
   Original paper copyright (c) 2026 Joseph McDonald, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.PrimeIdeal

import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# De Morgan Lattices, Quasivarieties, and S4 De Morgan Algebras

Formalizes Section 2 of Joseph McDonald, *Spectral duality for some modal and residuated groupoid
expansions of De Morgan algebras* (`arXiv:2606.03389v1`): De Morgan lattices (reusing
`InvolutionLattice` and `InvolutionLattice.DeMorganAlgebra`), Boolean, Kleene, non-idempotent, and
Kleene-regular De Morgan lattices, the canonical finite models $B_2$, $\mathrm{KL}_3$,
$\mathrm{DM}_4$, and $\mathrm{RegKL}_4$ as well as the unit interval $[0, 1]$, the cited
characterizations of Belnap–Spencer (1966) and Pynko (1999), the variety of De Morgan algebras,
and the variety of S4 De Morgan algebras (`S4DeMorganAlgebra`) with their homomorphisms and
isomorphisms.

## Main declarations

- `DeMorganLattice`, `DeMorganLattice.ofInvInf`, `DeMorganLattice.inv_antitone_iff_deMorgan_laws`:
  distributive involution lattices and their equational characterization via De Morgan's laws.
- `DeMorganLattice.IsBoolean`, `DeMorganLattice.IsKleene`, `DeMorganLattice.IsNonIdempotent`,
  `DeMorganLattice.IsKleeneRegular`, `DeMorganLattice.IsBoolean.isKleeneRegular`,
  `DeMorganLattice.IsKleeneRegular.isKleene`, `DeMorganLattice.IsKleeneRegular.isNonIdempotent`,
  `DeMorganLattice.isKleene_or_isNonIdempotent_iff`: the four distinguishing quasivariety conditions
  of Section 2, their inclusion hierarchy, and the quasi-equational characterization of
  $\mathrm{KL} \cup \mathrm{NiDM}$.
- `DeMorganLattice.Hom`, `DeMorganLattice.Embedding`: De Morgan lattice homomorphisms and
  embeddings.
- `DeMorganLattice.exists_hom_bool_iff_isNonIdempotent`: Belnap–Spencer characterization of
  non-idempotent De Morgan lattices via homomorphisms to $B_2$.
- `DeMorganLattice.exists_embedding_deMorganDiamond_of_not_isKleene_not_isNonIdempotent`: Pynko's
  characterization of De Morgan lattices that are neither Kleene nor non-idempotent via embeddings
  of $\mathrm{DM}_4$.
- `DeMorganLattice.RegKleeneFour`, `DeMorganLattice.unitIntervalDeMorganAlgebra`,
  `DeMorganLattice.instProdDeMorganLattice`, `DeMorganLattice.instProdDeMorganAlgebra`: the
  four-element regular Kleene chain $\mathrm{RegKL}_4$, the De Morgan algebra $[0, 1]$ with
  $x \mapsto 1 - x$, and direct products ($\mathrm{KL}_3 \times B_2$, $\mathrm{DM}_4 \times B_2$).
- `DeMorganHom`, `DeMorganEquiv`: bundled De Morgan algebra homomorphisms and isomorphisms.
- `S4DeMorganAlgebra`, `S4DeMorganHom`, `S4DeMorganEquiv`: S4 De Morgan algebras (De Morgan
  algebras with an additive normal closure operator $\nabla$) and their homomorphisms/isomorphisms.
- `DeMorganLattice.NonDistribM4`, `DeMorganLattice.NonDistribM4.nonIdempotent_law`,
  `DeMorganLattice.NonDistribM4.not_exists_hom_bool`: nondistributive counterexample showing
  distributivity is essential for Proposition 2.4.

## Source correspondence

From `main.tex` (Section 2, `arXiv:2606.03389v1`):

- Definition 2.1 & Remark 2.2 (lines 75–85): `DeMorganLattice`, `DeMorganLattice.ofInvInf`,
  `DeMorganLattice.inv_antitone_iff_deMorgan_laws`.
- Figure 1 (`\label{hasse diagrams of de morgan algebras}`) & unit interval example (lines 86–108):
  `DeMorganDiamond`, `KleeneThreeChain`, `DeMorganLattice.RegKleeneFour`,
  `DeMorganLattice.unitIntervalDeMorganAlgebra`.
- Definition 2.3 (lines 112–120): `DeMorganLattice.IsBoolean`, `DeMorganLattice.IsKleene`,
  `DeMorganLattice.IsNonIdempotent`, `DeMorganLattice.IsKleeneRegular`.
- Proposition 2.4 (lines 122–124, citing Belnap–Spencer 1966):
  `DeMorganLattice.exists_hom_bool_iff_isNonIdempotent`.
- Proposition 2.5 (lines 125–127, citing Pynko 1999):
  `DeMorganLattice.exists_embedding_deMorganDiamond_of_not_isKleene_not_isNonIdempotent`.
- Figure 2 (`\label{figure 1}`, lines 128–152): `DeMorganLattice.IsBoolean.isKleeneRegular`,
  `DeMorganLattice.IsKleeneRegular.isKleene`, `DeMorganLattice.IsKleeneRegular.isNonIdempotent`,
  `DeMorganLattice.isKleene_or_isNonIdempotent_iff`, `DeMorganLattice.instProdDeMorganLattice`,
  `DeMorganLattice.instProdDeMorganAlgebra`,
  `DeMorganLattice.not_isKleeneRegular_kleeneThreeChain_prod_bool`,
  `DeMorganLattice.not_isKleene_deMorganDiamond_prod_bool`.
- Definition 2.6 (lines 163–169): `InvolutionLattice.DeMorganAlgebra`, `DeMorganHom`,
  `DeMorganEquiv`.
- Definition 2.7 (lines 173–181) & Definition 3.17 (lines 416–426): `S4DeMorganAlgebra`,
  `S4DeMorganHom`, `S4DeMorganEquiv`.
-/

@[expose] public section

open InvolutionLattice

namespace Papers.arxiv_2606_03389

/-! ### De Morgan lattices and quasivariety predicates -/

/-- A De Morgan lattice is a distributive lattice equipped with an order-reversing involution
`InvolutionLattice.inv`. -/
class DeMorganLattice (L : Type*) extends InvolutionLattice L, DistribLattice L

namespace DeMorganLattice

/-- Every `InvolutionLattice.DeMorganAlgebra` is a `DeMorganLattice`. -/
instance (priority := 100) ofDeMorganAlgebra {L : Type*} [DeMorganAlgebra L] :
    DeMorganLattice L where

/-- Construct a `DeMorganLattice` from a distributive lattice and an involutive map satisfying
the De Morgan meet law `f (a ⊓ b) = f a ⊔ f b`. -/
@[instance_reducible]
def ofInvInf {L : Type*} [DistribLattice L] (f : L → L) (hf : ∀ a : L, f (f a) = a)
    (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) : DeMorganLattice L where
  inv := f
  inv_antitone := (InvolutionLattice.inv_antitone_iff_inv_inf f hf).mpr hinf
  inv_inv := hf

/-- Definitional unfolding of `DeMorganLattice.ofInvInf`. -/
lemma ofInvInf_def {L : Type*} [DistribLattice L] (f : L → L) (hf : ∀ a : L, f (f a) = a)
    (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) :
    ofInvInf f hf hinf =
      { inv := f, inv_antitone := (InvolutionLattice.inv_antitone_iff_inv_inf f hf).mpr hinf,
        inv_inv := hf } := rfl

/-- Evaluation of the involution constructed by `DeMorganLattice.ofInvInf`. -/
@[simp]
lemma inv_ofInvInf {L : Type*} [DistribLattice L] (f : L → L) (hf : ∀ a : L, f (f a) = a)
    (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) (a : L) :
    @inv L (ofInvInf f hf hinf).toInvolutionLattice a = f a := rfl

/-- In a distributive lattice, an involutive map `f` is order-reversing iff it satisfies both De
Morgan laws `f (a ⊓ b) = f a ⊔ f b` and `f (a ⊔ b) = f a ⊓ f b`. -/
theorem inv_antitone_iff_deMorgan_laws {L : Type*} [DistribLattice L] (f : L → L)
    (hf : ∀ a : L, f (f a) = a) :
    (∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) ↔
      (∀ a b : L, f (a ⊓ b) = f a ⊔ f b) ∧ (∀ a b : L, f (a ⊔ b) = f a ⊓ f b) := by
  refine ⟨fun hanti ↦ ?_, fun h ↦ (InvolutionLattice.inv_antitone_iff_inv_inf f hf).mpr h.1⟩
  let _ : InvolutionLattice L := { inv := f, inv_antitone := hanti, inv_inv := hf }
  exact ⟨InvolutionLattice.inv_inf, InvolutionLattice.inv_sup⟩

section Predicates

variable (L : Type*) [DeMorganLattice L]

/-- A De Morgan lattice is Boolean if `a ⊓ inv a ≤ b` for all `a b : L`. -/
def IsBoolean : Prop := ∀ a b : L, a ⊓ inv a ≤ b

/-- Unfolding characterization of `DeMorganLattice.IsBoolean`. -/
@[simp, grind =]
lemma isBoolean_iff : IsBoolean L ↔ ∀ a b : L, a ⊓ inv a ≤ b := Iff.rfl

/-- A De Morgan lattice is Kleene if `a ⊓ inv a ≤ b ⊔ inv b` for all `a b : L`. -/
def IsKleene : Prop := ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b

/-- Unfolding characterization of `DeMorganLattice.IsKleene`. -/
@[simp, grind =]
lemma isKleene_iff : IsKleene L ↔ ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b := Iff.rfl

/-- `DeMorganLattice.IsKleene` coincides with `InvolutionLattice.IsKleeneRegular`. -/
lemma isKleene_iff_isKleeneRegular : IsKleene L ↔ InvolutionLattice.IsKleeneRegular L := Iff.rfl

/-- A De Morgan lattice is non-idempotent if `a = inv a → a = b` for all `a b : L` (so on any
nontrivial De Morgan lattice, `inv` has no fixed points). -/
def IsNonIdempotent : Prop := ∀ a b : L, a = inv a → a = b

/-- Unfolding characterization of `DeMorganLattice.IsNonIdempotent`. -/
@[simp, grind =]
lemma isNonIdempotent_iff : IsNonIdempotent L ↔ ∀ a b : L, a = inv a → a = b := Iff.rfl

/-- On a nontrivial De Morgan lattice, `IsNonIdempotent` is equivalent to `inv` having no fixed
points. -/
theorem isNonIdempotent_iff_forall_ne_inv [Nontrivial L] :
    IsNonIdempotent L ↔ ∀ a : L, a ≠ inv a := by
  refine ⟨fun h a ha ↦ ?_, fun h a _ ha ↦ absurd ha (h a)⟩
  obtain ⟨b, hb⟩ := exists_ne a
  exact hb (h a b ha).symm

/-- A De Morgan lattice is Kleene-regular (regular Kleene) if `a ≤ inv a` and
`inv a ⊓ b ≤ a ⊔ inv b` imply `b ≤ inv b` for all `a b : L`. -/
def IsKleeneRegular : Prop :=
  ∀ a b : L, a ≤ inv a → inv a ⊓ b ≤ a ⊔ inv b → b ≤ inv b

/-- Unfolding characterization of `DeMorganLattice.IsKleeneRegular`. -/
@[simp, grind =]
lemma isKleeneRegular_iff :
    IsKleeneRegular L ↔ ∀ a b : L, a ≤ inv a → inv a ⊓ b ≤ a ⊔ inv b → b ≤ inv b := Iff.rfl

end Predicates

/-- Every Boolean De Morgan lattice is Kleene-regular ($\mathrm{BA} \subseteq \mathrm{RegKL}$). -/
theorem IsBoolean.isKleeneRegular {L : Type*} [DeMorganLattice L] (h : IsBoolean L) :
    IsKleeneRegular L := by
  intro a b ha hab
  have hbot : ∀ y : L, a ≤ y := fun y ↦ by rw [← inf_eq_left.mpr ha]; exact h a y
  have htop : ∀ y : L, y ≤ inv a := fun y ↦
    InvolutionLattice.le_inv_iff_inv_le.mpr (hbot (inv y))
  have h1 : inv a ⊓ b = b := inf_eq_right.mpr (htop b)
  have h2 : a ⊔ inv b = inv b := sup_eq_right.mpr (hbot (inv b))
  rwa [h1, h2] at hab

/-- Every Kleene-regular De Morgan lattice is Kleene ($\mathrm{RegKL} \subseteq \mathrm{KL}$). -/
theorem IsKleeneRegular.isKleene {L : Type*} [DeMorganLattice L] (h : IsKleeneRegular L) :
    IsKleene L := by
  intro x y
  let a := x ⊓ inv x
  let d := y ⊓ inv y
  have ha : a ≤ inv a := by
    simp only [a, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv]
    exact inf_le_left.trans le_sup_right
  have hd : d ≤ inv d := by
    simp only [d, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv]
    exact inf_le_left.trans le_sup_right
  have hcond : inv d ⊓ (a ⊔ d) ≤ d ⊔ inv (a ⊔ d) := by
    rw [inf_sup_left, InvolutionLattice.inv_sup]
    refine sup_le ?_ (inf_le_right.trans le_sup_left)
    exact (inf_le_inf_left (inv d) ha).trans ((inf_comm (inv d) (inv a)).trans_le le_sup_right)
  have hle : a ⊔ d ≤ inv (a ⊔ d) := h d (a ⊔ d) hd hcond
  rw [InvolutionLattice.inv_sup] at hle
  have hinvd : inv d = y ⊔ inv y := by
    simp only [d, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv, sup_comm]
  exact le_sup_left.trans (hle.trans (inf_le_right.trans_eq hinvd))

/-- Every Kleene-regular De Morgan lattice is non-idempotent
($\mathrm{RegKL} \subseteq \mathrm{NiDM}$). -/
theorem IsKleeneRegular.isNonIdempotent {L : Type*} [DeMorganLattice L] (h : IsKleeneRegular L) :
    IsNonIdempotent L := by
  intro a b ha
  have hall : ∀ y : L, y ≤ inv y := fun y ↦
    h a y ha.le ((inf_le_left.trans_eq ha.symm).trans le_sup_left)
  have hle_a : ∀ z : L, z ≤ a := fun z ↦ by
    have hz : a ⊔ z ≤ inv (a ⊔ z) := hall (a ⊔ z)
    rw [InvolutionLattice.inv_sup, ← ha] at hz
    exact le_sup_right.trans (hz.trans inf_le_left)
  refine le_antisymm ?_ (hle_a b)
  have hb := inv_antitone (hle_a (inv b))
  rwa [← ha, InvolutionLattice.inv_inv] at hb

/-- Quasi-equational characterization of $\mathrm{KL} \cup \mathrm{NiDM}$: a De Morgan lattice `L`
is either Kleene or non-idempotent if and only if $a = -a \implies b \wedge -b \le c \vee -c$ holds
for all $a, b, c \in L$. -/
theorem isKleene_or_isNonIdempotent_iff (L : Type*) [DeMorganLattice L] :
    IsKleene L ∨ IsNonIdempotent L ↔ ∀ a b c : L, a = inv a → b ⊓ inv b ≤ c ⊔ inv c := by
  constructor
  · rintro (hK | hNI) a b c ha
    · exact hK b c
    · have h1 : b ⊓ inv b = a := (hNI a (b ⊓ inv b) ha).symm
      have h2 : a = c ⊔ inv c := hNI a (c ⊔ inv c) ha
      exact (h1.trans h2).le
  · intro h
    by_cases hNI : IsNonIdempotent L
    · exact Or.inr hNI
    · refine Or.inl fun b c ↦ ?_
      rw [isNonIdempotent_iff] at hNI
      push Not at hNI
      obtain ⟨a, _, ha, _⟩ := hNI
      exact h a b c ha

/-! ### Homomorphisms and embeddings of De Morgan lattices -/

/-- A homomorphism of De Morgan lattices preserves binary meets, binary joins, and the involution.
-/
structure Hom (L₁ L₂ : Type*) [DeMorganLattice L₁] [DeMorganLattice L₂] extends
    LatticeHom L₁ L₂ where
  /-- Preservation of the De Morgan involution. -/
  map_inv' (a : L₁) : toFun (inv a) = inv (toFun a)

namespace Hom

variable {L₁ L₂ L₃ : Type*} [DeMorganLattice L₁] [DeMorganLattice L₂] [DeMorganLattice L₃]

/-- `FunLike` instance for `DeMorganLattice.Hom`. -/
instance instFunLike : FunLike (Hom L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g
    congr

/-- `LatticeHomClass` instance for `DeMorganLattice.Hom`. -/
instance instLatticeHomClass : LatticeHomClass (Hom L₁ L₂) L₁ L₂ where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'

/-- Extensionality for De Morgan lattice homomorphisms. -/
@[ext]
theorem ext {f g : Hom L₁ L₂} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Preservation of the De Morgan involution by a `DeMorganLattice.Hom`. -/
@[simp, grind =]
theorem map_inv (f : Hom L₁ L₂) (a : L₁) : f (inv a) = inv (f a) := f.map_inv' a

/-- The identity homomorphism on a De Morgan lattice. -/
protected def id (L : Type*) [DeMorganLattice L] : Hom L L where
  toLatticeHom := LatticeHom.id L
  map_inv' _ := rfl

/-- Evaluation of `DeMorganLattice.Hom.id`. -/
@[simp, grind =]
lemma id_apply (a : L₁) : Hom.id L₁ a = a := rfl

/-- Composition of De Morgan lattice homomorphisms. -/
def comp (g : Hom L₂ L₃) (f : Hom L₁ L₂) : Hom L₁ L₃ where
  toLatticeHom := g.toLatticeHom.comp f.toLatticeHom
  map_inv' a := by change g (f (inv a)) = inv (g (f a)); rw [f.map_inv, g.map_inv]

/-- Evaluation of `DeMorganLattice.Hom.comp`. -/
@[simp, grind =]
lemma comp_apply (g : Hom L₂ L₃) (f : Hom L₁ L₂) (a : L₁) : g.comp f a = g (f a) := rfl

end Hom

/-- An injective homomorphism (embedding) of De Morgan lattices. -/
structure Embedding (L₁ L₂ : Type*) [DeMorganLattice L₁] [DeMorganLattice L₂] extends
    Hom L₁ L₂ where
  /-- Injectivity of the underlying map. -/
  injective' : Function.Injective toFun

namespace Embedding

variable {L₁ L₂ : Type*} [DeMorganLattice L₁] [DeMorganLattice L₂]

/-- `FunLike` instance for `DeMorganLattice.Embedding`. -/
instance instFunLike : FunLike (Embedding L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- Injectivity of a `DeMorganLattice.Embedding`. -/
theorem injective (f : Embedding L₁ L₂) : Function.Injective f := f.injective'

/-- Preservation of the involution by a `DeMorganLattice.Embedding`. -/
@[simp, grind =]
theorem map_inv (f : Embedding L₁ L₂) (a : L₁) : f (inv a) = inv (f a) := f.toHom.map_inv a

end Embedding

/-! ### Canonical finite models and the unit interval -/

/-- The four-element regular Kleene chain $\mathrm{RegKL}_4 = \{0 < a < b < 1\}$ with
$0' = 1$, $a' = b$, $b' = a$, and $1' = 0$. -/
inductive RegKleeneFour : Type
  /-- Bottom element $0$. -/
  | bot : RegKleeneFour
  /-- Lower middle element $a$ with $a' = b$. -/
  | low : RegKleeneFour
  /-- Upper middle element $b$ with $b' = a$. -/
  | high : RegKleeneFour
  /-- Top element $1$. -/
  | top : RegKleeneFour
  deriving DecidableEq

namespace RegKleeneFour

/-- Numerical encoding of `RegKleeneFour` into `ℕ`. -/
def toNat : RegKleeneFour → ℕ
  | .bot => 0
  | .low => 1
  | .high => 2
  | .top => 3

/-- `RegKleeneFour.toNat` is injective. -/
lemma toNat_injective : Function.Injective toNat := by
  intro x y; cases x <;> cases y <;> decide

/-- Order-reversing involution on `RegKleeneFour`. -/
def inv : RegKleeneFour → RegKleeneFour
  | .bot => .top
  | .low => .high
  | .high => .low
  | .top => .bot

/-- Linear order on `RegKleeneFour` (`bot < low < high < top`). -/
instance instLinearOrder : LinearOrder RegKleeneFour :=
  LinearOrder.lift' toNat toNat_injective

/-- Bounded order on `RegKleeneFour`. -/
instance instBoundedOrder : BoundedOrder RegKleeneFour where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- `RegKleeneFour` is nontrivial. -/
instance instNontrivial : Nontrivial RegKleeneFour := ⟨⟨.bot, .top, by decide⟩⟩

/-- `RegKleeneFour` is a `DeMorganAlgebra`. -/
instance instDeMorganAlgebra : DeMorganAlgebra RegKleeneFour where
  inv := inv
  inv_antitone := by intro x y; cases x <;> cases y <;> decide
  inv_inv := by intro x; cases x <;> rfl

/-- `RegKleeneFour` is Kleene-regular. -/
theorem isKleeneRegular : DeMorganLattice.IsKleeneRegular RegKleeneFour := by
  intro a b; cases a <;> cases b <;> decide

/-- `RegKleeneFour` is non-idempotent. -/
theorem isNonIdempotent : DeMorganLattice.IsNonIdempotent RegKleeneFour := by
  intro a b; cases a <;> cases b <;> decide

/-- `RegKleeneFour` is not Boolean. -/
theorem not_isBoolean : ¬ DeMorganLattice.IsBoolean RegKleeneFour := by
  intro h
  have := h .low .bot
  revert this; decide

end RegKleeneFour

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ equipped with $\min, \max$, and the
order-reversing involution $\eta(x) = 1 - x$ is a `DeMorganAlgebra`. -/
@[instance_reducible]
noncomputable def unitIntervalDeMorganAlgebra : DeMorganAlgebra (Set.Icc (0 : ℝ) 1) where
  inv x := ⟨1 - x.1, sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩
  inv_antitone := fun _ _ h ↦ Subtype.mk_le_mk.mpr (sub_le_sub_left (Subtype.coe_le_coe.mpr h) 1)
  inv_inv := fun x ↦ Subtype.ext (sub_sub_cancel (1 : ℝ) x.1)

/-- Evaluation of the involution on `unitIntervalDeMorganAlgebra`. -/
@[simp]
lemma unitIntervalDeMorganAlgebra_inv (x : Set.Icc (0 : ℝ) 1) :
    (@inv (Set.Icc (0 : ℝ) 1) unitIntervalDeMorganAlgebra.toInvolutionLattice x : ℝ) = 1 - x.1 :=
  rfl

/-- Componentwise `InvolutionLattice` structure on a binary product `A × B`. -/
instance instProdInvolutionLattice {A B : Type*} [InvolutionLattice A] [InvolutionLattice B] :
    InvolutionLattice (A × B) where
  inv p := (inv p.1, inv p.2)
  inv_antitone _ _ h := ⟨inv_antitone h.1, inv_antitone h.2⟩
  inv_inv p := Prod.ext (inv_inv p.1) (inv_inv p.2)

/-- Componentwise evaluation of `InvolutionLattice.inv` on `A × B`. -/
@[simp, grind =]
lemma inv_prod_mk {A B : Type*} [InvolutionLattice A] [InvolutionLattice B] (a : A) (b : B) :
    inv (a, b) = (inv a, inv b) := rfl

/-- Componentwise `DeMorganLattice` structure on `A × B`. -/
instance instProdDeMorganLattice {A B : Type*} [DeMorganLattice A] [DeMorganLattice B] :
    DeMorganLattice (A × B) where

/-- Componentwise `BoundedInvolutionLattice` structure on `A × B`. -/
instance instProdBoundedInvolutionLattice {A B : Type*} [BoundedInvolutionLattice A]
    [BoundedInvolutionLattice B] : BoundedInvolutionLattice (A × B) where

/-- Componentwise `DeMorganAlgebra` structure on `A × B`. -/
instance instProdDeMorganAlgebra {A B : Type*} [DeMorganAlgebra A] [DeMorganAlgebra B] :
    DeMorganAlgebra (A × B) where

/-- `KleeneThreeChain × Bool` ($\mathrm{KL}_3 \times B_2$) is both Kleene and non-idempotent
($\mathrm{NiKL}$), but not Kleene-regular. -/
theorem not_isKleeneRegular_kleeneThreeChain_prod_bool :
    IsKleene (KleeneThreeChain × Bool) ∧ IsNonIdempotent (KleeneThreeChain × Bool) ∧
      ¬ IsKleeneRegular (KleeneThreeChain × Bool) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  · intro h
    have hbad := h (.mid, false) (.top, false) (by decide) (by decide)
    revert hbad; decide

/-- `DeMorganDiamond × Bool` ($\mathrm{DM}_4 \times B_2$) is non-idempotent ($\mathrm{NiDM}$),
but not Kleene. -/
theorem not_isKleene_deMorganDiamond_prod_bool :
    IsNonIdempotent (DeMorganDiamond × Bool) ∧ ¬ IsKleene (DeMorganDiamond × Bool) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · intro h
    have hbad := h (⟨true, false⟩, true) (⟨false, true⟩, false)
    revert hbad; decide

/-! ### Characterizations of Belnap–Spencer (1966) and Pynko (1999) -/

private lemma inf_finset_sup'_left {L ι : Type*} [DistribLattice L] (a : L) {s : Finset ι}
    (hs : s.Nonempty) (f : ι → L) :
    a ⊓ s.sup' hs f = s.sup' hs (fun i ↦ a ⊓ f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.sup'_cons hs, Finset.sup'_cons hs, inf_sup_left, ih]

/-- Helper for Belnap–Spencer: given a nonempty finite set of elements `x ≤ inv x` whose infimum of
involutions lies below their supremum, there exists a fixed point `w = inv w`. -/
private lemma exists_inv_fixed_of_sup_ge_inf_inv {L : Type*} [DeMorganLattice L] :
    ∀ (n : ℕ) (f : Fin (n + 1) → L),
      (∀ i, f i ≤ inv (f i)) →
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ inv (f i)) ≤
        Finset.univ.sup' Finset.univ_nonempty f →
      ∃ w : L, w = inv w
  | 0, f, hle, h => by
    refine ⟨f 0, le_antisymm (hle 0) ?_⟩
    simpa using h
  | n + 1, f, hle, h => by
    let x := f 0
    let y := f 1
    have hx : x ≤ inv x := hle 0
    have hy : y ≤ inv y := hle 1
    let z := x ⊔ (inv x ⊓ y)
    have hiz : inv z = x ⊔ (inv x ⊓ inv y) := by
      simp only [z, InvolutionLattice.inv_sup, InvolutionLattice.inv_inf,
        InvolutionLattice.inv_inv, inf_sup_left, inf_eq_right.mpr hx]
    have hz : z ≤ inv z := by
      rw [hiz]; exact sup_le_sup_left (inf_le_inf_left (inv x) hy) x
    let g : Fin (n + 1) → L := Fin.cases z (fun j ↦ f j.succ.succ)
    have hg_le : ∀ i, g i ≤ inv (g i) := by
      intro i
      refine Fin.cases hz (fun j ↦ hle j.succ.succ) i
    apply exists_inv_fixed_of_sup_ge_inf_inv n g hg_le
    let I := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ inv (g i))
    let S := Finset.univ.sup' Finset.univ_nonempty g
    change I ≤ S
    have hI_le_iz : I ≤ inv z := Finset.inf'_le (f := fun i ↦ inv (g i)) (Finset.mem_univ 0)
    have hI_le_rest : ∀ j : Fin n, I ≤ inv (f j.succ.succ) := fun j ↦
      Finset.inf'_le (f := fun i ↦ inv (g i)) (Finset.mem_univ j.succ)
    have hz_le_S : z ≤ S := Finset.le_sup' (f := g) (Finset.mem_univ 0)
    have hrest_le_S : ∀ j : Fin n, f j.succ.succ ≤ S := fun j ↦
      Finset.le_sup' (f := g) (Finset.mem_univ j.succ)
    have hI_eq : I = I ⊓ inv z := (inf_eq_left.mpr hI_le_iz).symm
    rw [hI_eq, hiz, inf_sup_left]
    refine sup_le ?_ ?_
    · exact inf_le_right.trans (le_sup_left.trans hz_le_S)
    · have hLHS_le_all : ∀ k : Fin (n + 2), I ⊓ (inv x ⊓ inv y) ≤ inv (f k) := by
        intro k
        refine Fin.cases ?_ (fun k₁ ↦ Fin.cases ?_ (fun j ↦ ?_) k₁) k
        · exact inf_le_right.trans inf_le_left
        · exact inf_le_right.trans inf_le_right
        · exact inf_le_left.trans (hI_le_rest j)
      have hLHS_le_sup : I ⊓ (inv x ⊓ inv y) ≤ Finset.univ.sup' Finset.univ_nonempty f :=
        (Finset.le_inf' Finset.univ_nonempty _ (fun k _ ↦ hLHS_le_all k)).trans h
      have hLHS_le_ix : I ⊓ (inv x ⊓ inv y) ≤ inv x := inf_le_right.trans inf_le_left
      have hcomb : I ⊓ (inv x ⊓ inv y) ≤ inv x ⊓ Finset.univ.sup' Finset.univ_nonempty f :=
        le_inf hLHS_le_ix hLHS_le_sup
      refine hcomb.trans ?_
      rw [inf_finset_sup'_left]
      refine Finset.sup'_le Finset.univ_nonempty _ (fun k _ ↦ ?_)
      refine Fin.cases ?_ (fun k₁ ↦ Fin.cases ?_ (fun j ↦ ?_) k₁) k
      · exact inf_le_right.trans (le_sup_left.trans hz_le_S)
      · exact le_sup_right.trans hz_le_S
      · exact inf_le_right.trans (hrest_le_S j)

/-- Belnap–Spencer characterization: a nontrivial De Morgan lattice `L` is non-idempotent if and
only if there exists a De Morgan lattice homomorphism from `L` to the two-element Boolean algebra
`Bool` ($B_2$). -/
theorem exists_hom_bool_iff_isNonIdempotent {L : Type*} [DeMorganLattice L] [Nontrivial L] :
    IsNonIdempotent L ↔ Nonempty (Hom L Bool) := by
  classical
  constructor
  · intro hni
    have hne : ∀ a : L, a ≠ inv a := (isNonIdempotent_iff_forall_ne_inv L).mp hni
    let Fset : Set L := {z | ∃ (s : Finset L) (hs : s.Nonempty),
      s.inf' hs (fun a ↦ a ⊔ inv a) ≤ z}
    let Iset : Set L := {z | ∃ (s : Finset L) (hs : s.Nonempty),
      z ≤ s.sup' hs (fun a ↦ a ⊓ inv a)}
    have hF : Order.IsPFilter Fset := by
      refine Order.IsPFilter.of_def ?_ ?_ ?_
      · obtain ⟨a⟩ := ‹Nontrivial L›.to_nonempty
        exact ⟨a ⊔ inv a, {a}, Finset.singleton_nonempty a, by simp⟩
      · rintro x ⟨sx, hsx, hx⟩ y ⟨sy, hsy, hy⟩
        refine ⟨x ⊓ y, ⟨sx ∪ sy, hsx.mono Finset.subset_union_left, ?_⟩,
          inf_le_left, inf_le_right⟩
        exact le_inf
          ((Finset.inf'_mono (fun a ↦ a ⊔ inv a) Finset.subset_union_left hsx).trans hx)
          ((Finset.inf'_mono (fun a ↦ a ⊔ inv a) Finset.subset_union_right hsy).trans hy)
      · rintro x y hxy ⟨s, hs, hx⟩
        exact ⟨s, hs, hx.trans hxy⟩
    have hI : Order.IsIdeal Iset := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x y hxy ⟨s, hs, hx⟩
        exact ⟨s, hs, hxy.trans hx⟩
      · obtain ⟨a⟩ := ‹Nontrivial L›.to_nonempty
        exact ⟨a ⊓ inv a, {a}, Finset.singleton_nonempty a, by simp⟩
      · rintro x ⟨sx, hsx, hx⟩ y ⟨sy, hsy, hy⟩
        refine ⟨x ⊔ y, ⟨sx ∪ sy, hsx.mono Finset.subset_union_left, ?_⟩,
          le_sup_left, le_sup_right⟩
        exact sup_le
          (hx.trans (Finset.sup'_mono (fun a ↦ a ⊓ inv a) Finset.subset_union_left hsx))
          (hy.trans (Finset.sup'_mono (fun a ↦ a ⊓ inv a) Finset.subset_union_right hsy))
    have hdisj : Disjoint (hF.toPFilter : Set L) (hI.toIdeal : Set L) := by
      rw [Set.disjoint_left]
      rintro z ⟨sf, hsf, hfz⟩ ⟨si, hsi, hzi⟩
      let s := sf ∪ si
      have hs : s.Nonempty := hsf.mono Finset.subset_union_left
      have hle : s.inf' hs (fun a ↦ a ⊔ inv a) ≤ s.sup' hs (fun a ↦ a ⊓ inv a) :=
        (Finset.inf'_mono (fun a ↦ a ⊔ inv a) Finset.subset_union_left hsf).trans
          (hfz.trans (hzi.trans
            (Finset.sup'_mono (fun a ↦ a ⊓ inv a) Finset.subset_union_right hsi)))
      have hcard : 0 < s.card := Finset.card_pos.mpr hs
      let n := s.card - 1
      have hn : s.card = n + 1 := (Nat.sub_add_cancel hcard).symm
      let e : Fin (n + 1) ≃ s := (s.equivFin.trans (finCongr hn)).symm
      let f : Fin (n + 1) → L := fun i ↦ (e i).1 ⊓ inv (e i).1
      have hf_le : ∀ i, f i ≤ inv (f i) := fun i ↦ by
        simp only [f, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv]
        exact inf_le_left.trans le_sup_right
      have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ inv (f i)) =
          s.inf' hs (fun a ↦ a ⊔ inv a) := by
        apply le_antisymm
        · refine Finset.le_inf' hs _ fun a ha ↦ ?_
          have hmem := Finset.inf'_le (f := fun i ↦ inv (f i)) (Finset.mem_univ (e.symm ⟨a, ha⟩))
          simpa only [f, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv,
            Equiv.apply_symm_apply, sup_comm] using hmem
        · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
          have hmem := Finset.inf'_le (f := fun a ↦ a ⊔ inv a) (e i).2
          simpa only [f, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv, sup_comm] using hmem
      have hsup_eq : Finset.univ.sup' Finset.univ_nonempty f =
          s.sup' hs (fun a ↦ a ⊓ inv a) := by
        apply le_antisymm
        · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
            Finset.le_sup' (f := fun a ↦ a ⊓ inv a) (e i).2
        · refine Finset.sup'_le hs _ fun a ha ↦ ?_
          have hmem := Finset.le_sup' (f := f) (Finset.mem_univ (e.symm ⟨a, ha⟩))
          simpa only [f, Equiv.apply_symm_apply] using hmem
      obtain ⟨w, hw⟩ :=
        exists_inv_fixed_of_sup_ge_inf_inv n f hf_le (by rw [hinf_eq, hsup_eq]; exact hle)
      exact hne w hw
    obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    have hP_sup : ∀ {a b : L}, a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := fun {a b} ↦
      ⟨fun hab ↦ by
        by_contra! hnot
        exact (hP.compl_ideal.toIdeal.sup_mem hnot.1 hnot.2) hab,
      fun h ↦ h.elim (P.mem_of_le le_sup_left) (P.mem_of_le le_sup_right)⟩
    have hP_inv : ∀ a : L, inv a ∈ P ↔ a ∉ P := fun a ↦ by
      constructor
      · intro hia ha
        have hmem : a ⊓ inv a ∈ P := P.inf_mem ha hia
        have hmemI : a ⊓ inv a ∈ hI.toIdeal := ⟨{a}, Finset.singleton_nonempty a, by simp⟩
        exact Set.disjoint_left.mp hPI hmem hmemI
      · intro ha
        have hmemF : a ⊔ inv a ∈ hF.toPFilter := ⟨{a}, Finset.singleton_nonempty a, by simp⟩
        exact (hP_sup.mp (hFP hmemF)).resolve_left ha
    refine ⟨⟨⟨⟨fun a ↦ decide (a ∈ P), fun a b ↦ ?_⟩, fun a b ↦ ?_⟩, fun a ↦ ?_⟩⟩
    · by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [hP_sup, ha, hb]
    · by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [Order.PFilter.inf_mem_iff, ha, hb]
    · by_cases ha : a ∈ P <;> simp [hP_inv, ha]
  · rintro ⟨h⟩
    refine (isNonIdempotent_iff_forall_ne_inv L).mpr fun a ha ↦ ?_
    have h1 := congrArg h ha
    rw [h.map_inv] at h1
    cases hval : h a <;> simp [hval] at h1

/-- Pynko's characterization: if a De Morgan lattice `L` is neither Kleene nor non-idempotent,
then there exists a De Morgan lattice embedding of the four-element De Morgan diamond
`DeMorganDiamond` ($\mathrm{DM}_4$) into `L`. -/
theorem exists_embedding_deMorganDiamond_of_not_isKleene_not_isNonIdempotent {L : Type*}
    [DeMorganLattice L] (hK : ¬ IsKleene L) (hNI : ¬ IsNonIdempotent L) :
    Nonempty (Embedding DeMorganDiamond L) := by
  simp only [isKleene_iff, isNonIdempotent_iff, not_forall] at hK hNI
  obtain ⟨a, b, hnotle⟩ := hK
  obtain ⟨e, _, he, _⟩ := hNI
  let x : L := (a ⊓ inv a) ⊔ (e ⊓ (a ⊔ inv a))
  let y : L := (b ⊓ inv b) ⊔ (e ⊓ (b ⊔ inv b))
  have hx : inv x = x := by
    have hinf : (a ⊔ inv a) ⊓ (a ⊓ inv a) = a ⊓ inv a :=
      inf_eq_right.mpr (inf_le_left.trans le_sup_left)
    calc
      inv x = (inv a ⊔ a) ⊓ (inv e ⊔ (inv a ⊓ a)) := by
        simp only [x, InvolutionLattice.inv_sup, InvolutionLattice.inv_inf,
          InvolutionLattice.inv_inv]
      _ = (a ⊔ inv a) ⊓ (e ⊔ (a ⊓ inv a)) := by rw [← he, sup_comm (inv a) a, inf_comm (inv a) a]
      _ = ((a ⊔ inv a) ⊓ e) ⊔ ((a ⊔ inv a) ⊓ (a ⊓ inv a)) := inf_sup_left _ _ _
      _ = x := by rw [hinf, inf_comm (a ⊔ inv a) e, sup_comm]
  have hy : inv y = y := by
    have hinf : (b ⊔ inv b) ⊓ (b ⊓ inv b) = b ⊓ inv b :=
      inf_eq_right.mpr (inf_le_left.trans le_sup_left)
    calc
      inv y = (inv b ⊔ b) ⊓ (inv e ⊔ (inv b ⊓ b)) := by
        simp only [y, InvolutionLattice.inv_sup, InvolutionLattice.inv_inf,
          InvolutionLattice.inv_inv]
      _ = (b ⊔ inv b) ⊓ (e ⊔ (b ⊓ inv b)) := by rw [← he, sup_comm (inv b) b, inf_comm (inv b) b]
      _ = ((b ⊔ inv b) ⊓ e) ⊔ ((b ⊔ inv b) ⊓ (b ⊓ inv b)) := inf_sup_left _ _ _
      _ = y := by rw [hinf, inf_comm (b ⊔ inv b) e, sup_comm]
  have hxy : ¬ x ≤ y := fun hle ↦ hnotle <|
    le_sup_left.trans <| hle.trans <| sup_le (inf_le_left.trans le_sup_left) inf_le_right
  have hyx : ¬ y ≤ x := fun hle ↦ hxy <| by
    have := inv_antitone hle
    rwa [hx, hy] at this
  let fn : DeMorganDiamond → L
    | ⟨false, false⟩ => x ⊓ y
    | ⟨true, false⟩ => x
    | ⟨false, true⟩ => y
    | ⟨true, true⟩ => x ⊔ y
  have hsup_dm : ∀ u₁ v₁ u₂ v₂ : Bool,
      DeMorganDiamond.mk u₁ v₁ ⊔ DeMorganDiamond.mk u₂ v₂ = ⟨u₁ || u₂, v₁ || v₂⟩ :=
    fun _ _ _ _ ↦ rfl
  have hinf_dm : ∀ u₁ v₁ u₂ v₂ : Bool,
      DeMorganDiamond.mk u₁ v₁ ⊓ DeMorganDiamond.mk u₂ v₂ = ⟨u₁ && u₂, v₁ && v₂⟩ :=
    fun _ _ _ _ ↦ rfl
  have hinv_dm : ∀ u v : Bool,
      InvolutionLattice.inv (DeMorganDiamond.mk u v) = ⟨!v, !u⟩ := fun _ _ ↦ rfl
  refine ⟨⟨⟨⟨⟨fn, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂ <;>
      simp [hsup_dm, fn, sup_comm, inf_le_left, inf_le_right, le_sup_left, le_sup_right]
  · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂ <;>
      simp [hinf_dm, fn, inf_comm, inf_le_left, inf_le_right, le_sup_left, le_sup_right]
  · rintro ⟨p, q⟩
    cases p <;> cases q <;>
      simp [hinv_dm, fn, hx, hy, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup]
  · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂
    all_goals try rfl
    all_goals dsimp only [fn] at h
    · exact False.elim (hyx (inf_eq_right.mp h))
    · exact False.elim (hxy (inf_eq_left.mp h))
    · exact False.elim (hxy (le_sup_left.trans (h.symm.trans_le inf_le_right)))
    · exact False.elim (hyx (inf_eq_right.mp h.symm))
    · exact False.elim (hyx h.le)
    · exact False.elim (hxy (sup_eq_right.mp h.symm))
    · exact False.elim (hxy (inf_eq_left.mp h.symm))
    · exact False.elim (hxy h.le)
    · exact False.elim (hyx (sup_eq_left.mp h.symm))
    · exact False.elim (hxy (le_sup_left.trans (h.trans_le inf_le_right)))
    · exact False.elim (hxy (sup_eq_right.mp h))
    · exact False.elim (hyx (sup_eq_left.mp h))

/-! ### Counterexample to dropping distributivity in Definition 2.1 -/

/-- The nondistributive six-element lattice $M_4 = \{0, a_1, a_2, b_1, b_2, 1\}$ with
$0' = 1$, $1' = 0$, $a_1' = b_1$, $b_1' = a_1$, $a_2' = b_2$, $b_2' = a_2$: a nondistributive
bounded involution lattice with no fixed points of `inv` that admits no involution-preserving
lattice homomorphism to `Bool`. -/
inductive NonDistribM4 : Type
  /-- Bottom element $0$. -/
  | bot : NonDistribM4
  /-- First atom $a_1$ with $a_1' = b_1$. -/
  | a1 : NonDistribM4
  /-- Second atom $a_2$ with $a_2' = b_2$. -/
  | a2 : NonDistribM4
  /-- Third atom $b_1$ with $b_1' = a_1$. -/
  | b1 : NonDistribM4
  /-- Fourth atom $b_2$ with $b_2' = a_2$. -/
  | b2 : NonDistribM4
  /-- Top element $1$. -/
  | top : NonDistribM4
  deriving DecidableEq

namespace NonDistribM4

/-- Order relation on `NonDistribM4`: $0 < a_1, a_2, b_1, b_2 < 1$ with all four middle elements
pairwise incomparable. -/
def le : NonDistribM4 → NonDistribM4 → Prop
  | .bot, _ => True
  | _, .top => True
  | x, y => x = y

/-- Decidability of `NonDistribM4.le`. -/
instance instDecidableLe (x y : NonDistribM4) : Decidable (le x y) := by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Join operation on `NonDistribM4`. -/
def sup : NonDistribM4 → NonDistribM4 → NonDistribM4
  | .bot, y => y
  | x, .bot => x
  | x, y => if x = y then x else .top

/-- Meet operation on `NonDistribM4`. -/
def inf : NonDistribM4 → NonDistribM4 → NonDistribM4
  | .top, y => y
  | x, .top => x
  | x, y => if x = y then x else .bot

/-- Fixed-point-free order-reversing involution on `NonDistribM4`. -/
def inv : NonDistribM4 → NonDistribM4
  | .bot => .top
  | .a1 => .b1
  | .a2 => .b2
  | .b1 => .a1
  | .b2 => .a2
  | .top => .bot

/-- `Lattice` instance on `NonDistribM4`. -/
instance instLattice : Lattice NonDistribM4 where
  le := le
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `NonDistribM4`. -/
instance instDecidableLE (x y : NonDistribM4) : Decidable (x ≤ y) := instDecidableLe x y

/-- `BoundedOrder` instance on `NonDistribM4`. -/
instance instBoundedOrder : BoundedOrder NonDistribM4 where
  bot := .bot
  top := .top
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- `InvolutionLattice` instance on `NonDistribM4`. -/
instance instInvolutionLattice : InvolutionLattice NonDistribM4 where
  inv := inv
  inv_antitone x y := by cases x <;> cases y <;> decide
  inv_inv x := by cases x <;> rfl

/-- `NonDistribM4` is nontrivial. -/
instance instNontrivial : Nontrivial NonDistribM4 := ⟨⟨.bot, .top, by decide⟩⟩

/-- `NonDistribM4` has no fixed point of `inv`. -/
theorem forall_ne_inv (a : NonDistribM4) : a ≠ InvolutionLattice.inv a := by
  cases a <;> decide

/-- `NonDistribM4` satisfies the non-idempotent quasi-equation $a = -a \implies a = b$. -/
theorem nonIdempotent_law (a b : NonDistribM4) (ha : a = InvolutionLattice.inv a) : a = b :=
  absurd ha (forall_ne_inv a)

/-- `NonDistribM4` fails distributivity: `a1 ⊓ (a2 ⊔ b1) ≠ (a1 ⊓ a2) ⊔ (a1 ⊓ b1)`. -/
theorem not_distributive :
    (NonDistribM4.a1 ⊓ (NonDistribM4.a2 ⊔ NonDistribM4.b1)) ≠
      ((NonDistribM4.a1 ⊓ NonDistribM4.a2) ⊔ (NonDistribM4.a1 ⊓ NonDistribM4.b1)) := by
  decide

/-- `NonDistribM4` is a nontrivial bounded involution lattice satisfying $a = -a \implies a = b$,
yet admits no lattice homomorphism to `Bool` preserving the involution. -/
theorem not_exists_hom_bool :
    ¬ ∃ h : LatticeHom NonDistribM4 Bool,
        ∀ a : NonDistribM4, h (InvolutionLattice.inv a) = !(h a) := by
  rintro ⟨h, hinv⟩
  have hbot : h .bot = false := by
    have h1 : h (NonDistribM4.a1 ⊓ NonDistribM4.b1) = h .a1 ⊓ h .b1 :=
      map_inf h NonDistribM4.a1 NonDistribM4.b1
    have h2 : NonDistribM4.a1 ⊓ NonDistribM4.b1 = .bot := rfl
    rw [h2, show NonDistribM4.b1 = InvolutionLattice.inv .a1 from rfl, hinv] at h1
    cases hval : h .a1
    · rw [hval] at h1; exact h1
    · rw [hval] at h1; exact h1
  have hpair : ∀ x y : NonDistribM4, x ⊓ y = .bot → h x = true → h y = true → False := by
    intro x y hxy hx hy
    have hinf : h (x ⊓ y) = h x ⊓ h y := map_inf h x y
    rw [hxy, hbot, hx, hy] at hinf
    exact Bool.false_ne_true hinf
  have hb1_eq : InvolutionLattice.inv NonDistribM4.a1 = .b1 := rfl
  have hb2_eq : InvolutionLattice.inv NonDistribM4.a2 = .b2 := rfl
  cases ha1 : h .a1 <;> cases ha2 : h .a2
  · have hb1 : h .b1 = true := by simpa [hb1_eq, ha1] using hinv .a1
    have hb2 : h .b2 = true := by simpa [hb2_eq, ha2] using hinv .a2
    exact hpair .b1 .b2 rfl hb1 hb2
  · have hb1 : h .b1 = true := by simpa [hb1_eq, ha1] using hinv .a1
    exact hpair .b1 .a2 rfl hb1 ha2
  · have hb2 : h .b2 = true := by simpa [hb2_eq, ha2] using hinv .a2
    exact hpair .a1 .b2 rfl ha1 hb2
  · exact hpair .a1 .a2 rfl ha1 ha2

end NonDistribM4

end DeMorganLattice

/-! ### De Morgan algebra homomorphisms and isomorphisms -/

/-- A homomorphism of De Morgan algebras preserves `⊓`, `⊔`, `⊥`, `⊤`, and `InvolutionLattice.inv`.
-/
structure DeMorganHom (A B : Type*) [DeMorganAlgebra A] [DeMorganAlgebra B] extends
    BoundedLatticeHom A B where
  /-- Preservation of the De Morgan involution. -/
  map_inv' (a : A) : toFun (inv a) = inv (toFun a)

namespace DeMorganHom

variable {A B C : Type*} [DeMorganAlgebra A] [DeMorganAlgebra B] [DeMorganAlgebra C]

/-- `FunLike` instance for `DeMorganHom`. -/
instance instFunLike : FunLike (DeMorganHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `BoundedLatticeHomClass` instance for `DeMorganHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (DeMorganHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Extensionality for De Morgan algebra homomorphisms. -/
@[ext]
theorem ext {f g : DeMorganHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Preservation of `InvolutionLattice.inv` by a `DeMorganHom`. -/
@[simp, grind =]
theorem map_inv (f : DeMorganHom A B) (a : A) : f (inv a) = inv (f a) := f.map_inv' a

variable (A) in
/-- The identity `DeMorganHom` on a De Morgan algebra. -/
protected def id : DeMorganHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl

/-- Evaluation of `DeMorganHom.id`. -/
@[simp, grind =]
lemma id_apply (a : A) : DeMorganHom.id A a = a := rfl

/-- Composition of `DeMorganHom`s. -/
def comp (g : DeMorganHom B C) (f : DeMorganHom A B) : DeMorganHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by change g (f (inv a)) = inv (g (f a)); rw [f.map_inv, g.map_inv]

/-- Evaluation of `DeMorganHom.comp`. -/
@[simp, grind =]
lemma comp_apply (g : DeMorganHom B C) (f : DeMorganHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Left identity law for `DeMorganHom.comp`. -/
@[simp]
lemma id_comp (f : DeMorganHom A B) : (DeMorganHom.id B).comp f = f := rfl

/-- Right identity law for `DeMorganHom.comp`. -/
@[simp]
lemma comp_id (f : DeMorganHom A B) : f.comp (DeMorganHom.id A) = f := rfl

/-- Associativity of `DeMorganHom.comp`. -/
@[simp]
lemma comp_assoc {D : Type*} [DeMorganAlgebra D] (h : DeMorganHom C D) (g : DeMorganHom B C)
    (f : DeMorganHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end DeMorganHom

/-- An isomorphism of De Morgan algebras (an order isomorphism preserving `InvolutionLattice.inv`).
-/
structure DeMorganEquiv (A B : Type*) [DeMorganAlgebra A] [DeMorganAlgebra B] extends A ≃o B where
  /-- Preservation of the De Morgan involution. -/
  map_inv' (a : A) : toFun (inv a) = inv (toFun a)

namespace DeMorganEquiv

variable {A B C : Type*} [DeMorganAlgebra A] [DeMorganAlgebra B] [DeMorganAlgebra C]

/-- `EquivLike` instance for `DeMorganEquiv`. -/
instance instEquivLike : EquivLike (DeMorganEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₁
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₂
    congr

/-- `OrderIsoClass` instance for `DeMorganEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (DeMorganEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Preservation of `InvolutionLattice.inv` by a `DeMorganEquiv`. -/
@[simp, grind =]
theorem map_inv (e : DeMorganEquiv A B) (a : A) : e (inv a) = inv (e a) := e.map_inv' a

/-- View a `DeMorganEquiv` as a `DeMorganHom`. -/
def toDeMorganHom (e : DeMorganEquiv A B) : DeMorganHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := e.map_inv

/-- Evaluation of `DeMorganEquiv.toDeMorganHom`. -/
@[simp, grind =]
lemma toDeMorganHom_apply (e : DeMorganEquiv A B) (a : A) : e.toDeMorganHom a = e a := rfl

/-- Inverse of a `DeMorganEquiv`. -/
protected def symm (e : DeMorganEquiv A B) : DeMorganEquiv B A where
  toRelIso := e.toRelIso.symm
  map_inv' b := e.toRelIso.injective <| by
    change e.toRelIso (e.toRelIso.symm (inv b)) = e.toRelIso (inv (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply, show e.toRelIso (inv (e.toRelIso.symm b)) =
      inv (e.toRelIso (e.toRelIso.symm b)) from e.map_inv _, e.toRelIso.apply_symm_apply]

/-- Left inverse law for `DeMorganEquiv`. -/
@[simp, grind =]
lemma symm_apply_apply (e : DeMorganEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law for `DeMorganEquiv`. -/
@[simp, grind =]
lemma apply_symm_apply (e : DeMorganEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Upgrade a bijective `DeMorganHom` to a `DeMorganEquiv`. -/
noncomputable def ofBijective (f : DeMorganHom A B) (hf : Function.Bijective f) :
    DeMorganEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_inv' := f.map_inv

/-- Evaluation of `DeMorganEquiv.ofBijective`. -/
@[simp, grind =]
lemma ofBijective_apply (f : DeMorganHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end DeMorganEquiv

/-! ### S4 De Morgan algebras -/

/-- An *S4 De Morgan algebra* is a De Morgan algebra `A` equipped with an additive normal closure
operator `nabla : A → A` satisfying:
1. `nabla (a ⊔ b) = nabla a ⊔ nabla b`,
2. `nabla ⊥ = ⊥`,
3. `a ≤ nabla a`,
4. `nabla (nabla a) ≤ nabla a`. -/
class S4DeMorganAlgebra (A : Type*) extends DeMorganAlgebra A where
  /-- The closure (possibility) operator $\nabla : A \to A$. -/
  nabla : A → A
  /-- Additivity: $\nabla(a \vee b) = \nabla a \vee \nabla b$. -/
  nabla_sup (a b : A) : nabla (a ⊔ b) = nabla a ⊔ nabla b
  /-- Normality: $\nabla 0 = 0$. -/
  nabla_bot : nabla ⊥ = ⊥
  /-- Extensivity: $a \le \nabla a$. -/
  le_nabla (a : A) : a ≤ nabla a
  /-- Idempotence inequality: $\nabla(\nabla a) \le \nabla a$. -/
  nabla_nabla_le (a : A) : nabla (nabla a) ≤ nabla a

namespace S4DeMorganAlgebra

variable {A : Type*} [S4DeMorganAlgebra A]

attribute [local simp, local grind =] nabla_sup nabla_bot

/-- `S4DeMorganAlgebra.nabla` is idempotent: `nabla (nabla a) = nabla a`. -/
@[simp, grind =]
theorem nabla_nabla (a : A) : nabla (nabla a) = nabla a :=
  le_antisymm (nabla_nabla_le a) (le_nabla (nabla a))

/-- `S4DeMorganAlgebra.nabla` fixes `⊤`. -/
@[simp, grind =]
theorem nabla_top : nabla (⊤ : A) = ⊤ :=
  eq_top_iff.mpr (le_nabla ⊤)

/-- `S4DeMorganAlgebra.nabla` is monotone. -/
theorem nabla_mono : Monotone (nabla : A → A) := by
  intro a b hab
  have h : nabla b = nabla a ⊔ nabla b := by rw [← nabla_sup, sup_eq_right.mpr hab]
  exact le_sup_left.trans_eq h.symm

/-- Congruence monotonicity lemma for `S4DeMorganAlgebra.nabla`. -/
@[gcongr]
lemma nabla_le_nabla {a b : A} (h : a ≤ b) : nabla a ≤ nabla b := nabla_mono h

/-- Equip any `DeMorganAlgebra` with the identity closure operator $\nabla = \mathrm{id}$. -/
@[instance_reducible]
def ofId (A : Type*) [DeMorganAlgebra A] : S4DeMorganAlgebra A where
  nabla := id
  nabla_sup _ _ := rfl
  nabla_bot := rfl
  le_nabla _ := le_rfl
  nabla_nabla_le _ := le_rfl

/-- Evaluation of `nabla` on `S4DeMorganAlgebra.ofId`. -/
@[simp]
lemma nabla_ofId {A : Type*} [DeMorganAlgebra A] (a : A) :
    @nabla A (ofId A) a = a := rfl

end S4DeMorganAlgebra

/-- A homomorphism of S4 De Morgan algebras preserves `⊓`, `⊔`, `⊥`, `⊤`,
`InvolutionLattice.inv`, and `S4DeMorganAlgebra.nabla`. -/
structure S4DeMorganHom (A B : Type*) [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] extends
    DeMorganHom A B where
  /-- Preservation of the closure operator $\nabla$. -/
  map_nabla' (a : A) : toFun (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (toFun a)

namespace S4DeMorganHom

variable {A B C : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] [S4DeMorganAlgebra C]

/-- `FunLike` instance for `S4DeMorganHom`. -/
instance instFunLike : FunLike (S4DeMorganHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `BoundedLatticeHomClass` instance for `S4DeMorganHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (S4DeMorganHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Extensionality for S4 De Morgan algebra homomorphisms. -/
@[ext]
theorem ext {f g : S4DeMorganHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Preservation of `InvolutionLattice.inv` by an `S4DeMorganHom`. -/
@[simp, grind =]
theorem map_inv (f : S4DeMorganHom A B) (a : A) : f (inv a) = inv (f a) := f.toDeMorganHom.map_inv a

/-- Preservation of `S4DeMorganAlgebra.nabla` by an `S4DeMorganHom`. -/
@[simp, grind =]
theorem map_nabla (f : S4DeMorganHom A B) (a : A) :
    f (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (f a) := f.map_nabla' a

variable (A) in
/-- The identity `S4DeMorganHom`. -/
protected def id : S4DeMorganHom A A where
  toDeMorganHom := DeMorganHom.id A
  map_nabla' _ := rfl

/-- Evaluation of `S4DeMorganHom.id`. -/
@[simp, grind =]
lemma id_apply (a : A) : S4DeMorganHom.id A a = a := rfl

/-- Composition of `S4DeMorganHom`s. -/
def comp (g : S4DeMorganHom B C) (f : S4DeMorganHom A B) : S4DeMorganHom A C where
  toDeMorganHom := g.toDeMorganHom.comp f.toDeMorganHom
  map_nabla' a := by
    change g (f (S4DeMorganAlgebra.nabla a)) = S4DeMorganAlgebra.nabla (g (f a))
    rw [f.map_nabla, g.map_nabla]

/-- Evaluation of `S4DeMorganHom.comp`. -/
@[simp, grind =]
lemma comp_apply (g : S4DeMorganHom B C) (f : S4DeMorganHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Left identity law for `S4DeMorganHom.comp`. -/
@[simp]
lemma id_comp (f : S4DeMorganHom A B) : (S4DeMorganHom.id B).comp f = f := rfl

/-- Right identity law for `S4DeMorganHom.comp`. -/
@[simp]
lemma comp_id (f : S4DeMorganHom A B) : f.comp (S4DeMorganHom.id A) = f := rfl

/-- Associativity of `S4DeMorganHom.comp`. -/
@[simp]
lemma comp_assoc {D : Type*} [S4DeMorganAlgebra D] (h : S4DeMorganHom C D) (g : S4DeMorganHom B C)
    (f : S4DeMorganHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end S4DeMorganHom

/-- An isomorphism of S4 De Morgan algebras. -/
structure S4DeMorganEquiv (A B : Type*) [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] extends
    DeMorganEquiv A B where
  /-- Preservation of the closure operator $\nabla$. -/
  map_nabla' (a : A) : toFun (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (toFun a)

namespace S4DeMorganEquiv

variable {A B : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]

/-- `EquivLike` instance for `S4DeMorganEquiv`. -/
instance instEquivLike : EquivLike (S4DeMorganEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨e₁, _⟩ := e₁
    obtain ⟨e₂, _⟩ := e₂
    have : e₁ = e₂ := DFunLike.coe_injective h₁
    subst this; rfl

/-- `OrderIsoClass` instance for `S4DeMorganEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (S4DeMorganEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Preservation of `InvolutionLattice.inv` by an `S4DeMorganEquiv`. -/
@[simp, grind =]
theorem map_inv (e : S4DeMorganEquiv A B) (a : A) : e (inv a) = inv (e a) :=
  e.toDeMorganEquiv.map_inv a

/-- Preservation of `S4DeMorganAlgebra.nabla` by an `S4DeMorganEquiv`. -/
@[simp, grind =]
theorem map_nabla (e : S4DeMorganEquiv A B) (a : A) :
    e (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (e a) := e.map_nabla' a

/-- View an `S4DeMorganEquiv` as an `S4DeMorganHom`. -/
def toS4DeMorganHom (e : S4DeMorganEquiv A B) : S4DeMorganHom A B where
  toDeMorganHom := e.toDeMorganEquiv.toDeMorganHom
  map_nabla' := e.map_nabla

/-- Evaluation of `S4DeMorganEquiv.toS4DeMorganHom`. -/
@[simp, grind =]
lemma toS4DeMorganHom_apply (e : S4DeMorganEquiv A B) (a : A) : e.toS4DeMorganHom a = e a := rfl

/-- Inverse of an `S4DeMorganEquiv`. -/
protected def symm (e : S4DeMorganEquiv A B) : S4DeMorganEquiv B A where
  toDeMorganEquiv := DeMorganEquiv.symm e.toDeMorganEquiv
  map_nabla' b := e.toRelIso.injective <| by
    change e.toRelIso (e.toRelIso.symm (S4DeMorganAlgebra.nabla b)) =
      e.toRelIso (S4DeMorganAlgebra.nabla (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply,
      show e.toRelIso (S4DeMorganAlgebra.nabla (e.toRelIso.symm b)) =
        S4DeMorganAlgebra.nabla (e.toRelIso (e.toRelIso.symm b)) from e.map_nabla _,
      e.toRelIso.apply_symm_apply]

/-- Left inverse law for `S4DeMorganEquiv`. -/
@[simp, grind =]
lemma symm_apply_apply (e : S4DeMorganEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toDeMorganEquiv.symm_apply_apply a

/-- Right inverse law for `S4DeMorganEquiv`. -/
@[simp, grind =]
lemma apply_symm_apply (e : S4DeMorganEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toDeMorganEquiv.apply_symm_apply b

/-- Upgrade a bijective `S4DeMorganHom` to an `S4DeMorganEquiv`. -/
noncomputable def ofBijective (f : S4DeMorganHom A B) (hf : Function.Bijective f) :
    S4DeMorganEquiv A B where
  toDeMorganEquiv := DeMorganEquiv.ofBijective f.toDeMorganHom hf
  map_nabla' := f.map_nabla

/-- Evaluation of `S4DeMorganEquiv.ofBijective`. -/
@[simp, grind =]
lemma ofBijective_apply (f : S4DeMorganHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end S4DeMorganEquiv

end Papers.arxiv_2606_03389
