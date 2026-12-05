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

public import Papers.arxiv_2608_03679.Defs
public import Mathlib.Order.Closure
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.UnitInterval

/-!
# Modal and $\mathbf{S4}$ De Morgan Algebra Results and Models (`arXiv:2608.03679v1`)

This module formalizes Section 2 of Joseph McDonald and Filip Jankovec,
*The pairwise Stone space of an S4 De Morgan algebra* (`arXiv:2608.03679v1`), strictly inside
`namespace Papers.«arxiv-2608.03679»`:

- Equivalence between order-reversing involutions and the equational De Morgan laws on bounded
  distributive lattices (`DeMorganAlgebra.antitone_iff_deMorgan_laws`,
  `DeMorganAlgebra.ofDeMorganLaws`).
- Four-element separating algebras $\mathrm{B}_2 \times \mathrm{B}_2$ (`Bool × Bool`) and
  $\mathrm{DM}_4$ (`DeMorganDiamond`, Figure 1): underlying bijection contrasted with `0` vs `2`
  involution fixed points, proving they are not isomorphic as De Morgan algebras.
- Modal and $\mathbf{S4}$ identities for $\nabla$ and $\Delta$, `ClosureOperator A` and
  `ClosureOperator Aᵒᵈ` representations, and the discrete expansion `toTrivialS4DeMorganAlgebra`.
- The closed real unit interval `[0, 1]` (`unitInterval`) as a concrete non-Boolean, non-discrete
  $\mathbf{S4}$ De Morgan algebra (`UnitInterval.instS4DeMorganAlgebra`, scoped to
  `Papers.«arxiv-2608.03679».UnitInterval` to avoid global typeclass pollution).

## Main declarations

- `Papers.«arxiv-2608.03679».DeMorganAlgebra.antitone_iff_deMorgan_laws`,
  `DeMorganAlgebra.ofDeMorganLaws`: equational characterization of De Morgan algebras.
- `Papers.«arxiv-2608.03679».isEmpty_deMorganEquiv_boolProdBool_deMorganDiamond`,
  `not_nonempty_deMorganEquiv_boolProdBool_deMorganDiamond`: separation of $\mathrm{B}_2 \times
  \mathrm{B}_2$ and $\mathrm{DM}_4$.
- `Papers.«arxiv-2608.03679».S4DeMorganAlgebra.closureOperator`,
  `S4DeMorganAlgebra.interiorOperator`, `DeMorganAlgebra.toTrivialS4DeMorganAlgebra`: closure and
  interior operators and discrete $\mathbf{S4}$ expansion.
- `Papers.«arxiv-2608.03679».UnitInterval.instS4DeMorganAlgebra`, `UnitInterval.half`,
  `UnitInterval.half_inf_inv_half_ne_bot`, `UnitInterval.nabla_half_ne_half`: the $[0, 1]$ model.

## Source correspondence

Formalizes Section 2 (`\label{sec:preliminaries}`, Figure 1 `\label{fig:DM4}`, Remarks 2.3 and
2.6, and Example 2.5) of `main.tex` (`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open InvolutionLattice

/-! ### Equational De Morgan laws -/

section DeMorganLaws

namespace DeMorganAlgebra

/-- On a distributive lattice $A$, an involutive unary operation $f : A \to A$ is
order-reversing (`Antitone f`) if and only if it satisfies both De Morgan identities
$f(a \wedge b) = f(a) \vee f(b)$ and $f(a \vee b) = f(a) \wedge f(b)$. -/
theorem antitone_iff_deMorgan_laws {A : Type*} [DistribLattice A]
    (f : A → A) (hf : ∀ a : A, f (f a) = a) :
    Antitone f ↔
      (∀ a b : A, f (a ⊓ b) = f a ⊔ f b) ∧ (∀ a b : A, f (a ⊔ b) = f a ⊓ f b) := by
  constructor
  · intro hanti
    let inst : InvolutionLattice A := { inv := f, inv_antitone := hanti, inv_inv := hf }
    exact ⟨@InvolutionLattice.inv_inf A inst, @InvolutionLattice.inv_sup A inst⟩
  · rintro ⟨hinf, _⟩
    exact (InvolutionLattice.inv_antitone_iff_inv_inf f hf).mpr hinf

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- Construct a `DeMorganAlgebra` from a bounded distributive lattice equipped with an involutive
unary operation satisfying both De Morgan identities $f(a \wedge b) = f(a) \vee f(b)$ and
$f(a \vee b) = f(a) \wedge f(b)$. -/
@[expose, instance_reducible]
def ofDeMorganLaws (f : A → A) (hf : ∀ a : A, f (f a) = a)
    (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊔ f b)
    (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊓ f b) : InvolutionLattice.DeMorganAlgebra A where
  inv := f
  inv_antitone := (antitone_iff_deMorgan_laws f hf).mpr ⟨hinf, hsup⟩
  inv_inv := hf

/-- Definitional unfolding of `DeMorganAlgebra.ofDeMorganLaws`. -/
lemma ofDeMorganLaws_def (f : A → A) (hf : ∀ a : A, f (f a) = a)
    (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊔ f b)
    (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊓ f b) :
    ofDeMorganLaws f hf hinf hsup =
      { inv := f
        inv_antitone := (antitone_iff_deMorgan_laws f hf).mpr ⟨hinf, hsup⟩
        inv_inv := hf } :=
  rfl

/-- Evaluation of `InvolutionLattice.inv` on `DeMorganAlgebra.ofDeMorganLaws`. -/
@[simp]
lemma inv_ofDeMorganLaws (f : A → A) (hf : ∀ a : A, f (f a) = a)
    (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊔ f b)
    (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊓ f b) (a : A) :
    @InvolutionLattice.inv A (ofDeMorganLaws f hf hinf hsup).toInvolutionLattice a = f a :=
  rfl

end DeMorganAlgebra

namespace DeMorganEquiv

variable {A B : Type*} [InvolutionLattice.DeMorganAlgebra A] [InvolutionLattice.DeMorganAlgebra B]

/-- Every De Morgan algebra isomorphism induces a bijection between the fixed points of
`InvolutionLattice.inv`. -/
@[expose] def invFixedPointsEquiv (e : DeMorganEquiv A B) :
    {a : A // InvolutionLattice.inv a = a} ≃ {b : B // InvolutionLattice.inv b = b} where
  toFun x := ⟨e x.1, by rw [← e.map_inv, x.2]⟩
  invFun y := ⟨e.symm y.1, by rw [← e.symm.map_inv, y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Forward evaluation of `DeMorganEquiv.invFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_invFixedPointsEquiv_apply (e : DeMorganEquiv A B)
    (x : {a : A // InvolutionLattice.inv a = a}) :
    (e.invFixedPointsEquiv x : B) = e x.1 := rfl

/-- Inverse evaluation of `DeMorganEquiv.invFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_invFixedPointsEquiv_symm_apply (e : DeMorganEquiv A B)
    (y : {b : B // InvolutionLattice.inv b = b}) :
    (e.invFixedPointsEquiv.symm y : A) = e.symm y.1 := rfl

end DeMorganEquiv

end DeMorganLaws

/-! ### Separating $\mathrm{B}_2 \times \mathrm{B}_2$ and $\mathrm{DM}_4$ -/

section BoolProdBoolVsDeMorganDiamond

namespace DM4

/-- Explicit bijection between the four-element De Morgan diamond $\mathrm{DM}_4$
(`DeMorganDiamond`) and the direct product $\mathrm{B}_2 \times \mathrm{B}_2$ (`Bool × Bool`). -/
@[expose] def equivBoolProdBool : DeMorganDiamond ≃ Bool × Bool where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `DM4.equivBoolProdBool`. -/
lemma equivBoolProdBool_def :
    equivBoolProdBool =
      { toFun := fun x ↦ (x.fst, x.snd)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Forward evaluation of `DM4.equivBoolProdBool`. -/
@[simp, grind =]
lemma equivBoolProdBool_apply (x : DeMorganDiamond) :
    equivBoolProdBool x = (x.fst, x.snd) := rfl

/-- Inverse evaluation of `DM4.equivBoolProdBool`. -/
@[simp, grind =]
lemma equivBoolProdBool_symm_apply (p : Bool × Bool) :
    equivBoolProdBool.symm p = ⟨p.1, p.2⟩ := rfl

/-- Left incomparable involution-fixed atom $a = (\mathrm{true}, \mathrm{false})$ of
`DeMorganDiamond` ($\mathrm{DM}_4$). -/
@[expose] def left : DeMorganDiamond := ⟨true, false⟩

/-- Right incomparable involution-fixed atom $b = (\mathrm{false}, \mathrm{true})$ of
`DeMorganDiamond` ($\mathrm{DM}_4$). -/
@[expose] def right : DeMorganDiamond := ⟨false, true⟩

/-- Definitional unfolding of `DM4.left`. -/
lemma left_def : left = ⟨true, false⟩ := rfl

/-- Definitional unfolding of `DM4.right`. -/
lemma right_def : right = ⟨false, true⟩ := rfl

/-- De Morgan involution fixes `DM4.left` ($-a = a$). -/
@[simp, grind =]
lemma inv_left : InvolutionLattice.inv left = left := rfl

/-- De Morgan involution fixes `DM4.right` ($-b = b$). -/
@[simp, grind =]
lemma inv_right : InvolutionLattice.inv right = right := rfl

/-- The two involution-fixed atoms `DM4.left` and `DM4.right` are distinct. -/
lemma left_ne_right : left ≠ right := by decide

/-- An element of `DeMorganDiamond` is fixed by `InvolutionLattice.inv` if and only if it equals
`DM4.left` or `DM4.right`. -/
@[simp]
theorem inv_eq_self_iff (x : DeMorganDiamond) :
    InvolutionLattice.inv x = x ↔ x = left ∨ x = right := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> decide

/-- The fixed-point set of `InvolutionLattice.inv` on `DeMorganDiamond` ($\mathrm{DM}_4$) is
`{DM4.left, DM4.right}`. -/
theorem setOf_inv_eq_self :
    {x : DeMorganDiamond | InvolutionLattice.inv x = x} = {left, right} := by
  ext x
  exact inv_eq_self_iff x

/-- Explicit equivalence between the two fixed points of `InvolutionLattice.inv` on
`DeMorganDiamond` and `Bool`. -/
@[expose] def invFixedPointsEquivBool :
    {x : DeMorganDiamond // InvolutionLattice.inv x = x} ≃ Bool where
  toFun x := x.1.fst
  invFun b := if b then ⟨left, inv_left⟩ else ⟨right, inv_right⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, hx⟩
    cases a <;> cases b
    · exact False.elim (by revert hx; decide)
    · rfl
    · rfl
    · exact False.elim (by revert hx; decide)
  right_inv b := by cases b <;> rfl

/-- Forward evaluation of `DM4.invFixedPointsEquivBool`. -/
@[simp, grind =]
lemma invFixedPointsEquivBool_apply
    (x : {x : DeMorganDiamond // InvolutionLattice.inv x = x}) :
    invFixedPointsEquivBool x = x.1.fst := rfl

/-- `DeMorganDiamond` ($\mathrm{DM}_4$) has exactly two fixed points under De Morgan involution. -/
theorem card_inv_fixedPoints :
    Nat.card {x : DeMorganDiamond // InvolutionLattice.inv x = x} = 2 := by
  rw [Nat.card_congr invFixedPointsEquivBool]
  simp

end DM4

/-- The underlying sets of `DeMorganDiamond` ($\mathrm{DM}_4$) and `Bool × Bool`
($\mathrm{B}_2 \times \mathrm{B}_2$) are in bijection. -/
theorem nonempty_equiv_deMorganDiamond_boolProdBool :
    Nonempty (DeMorganDiamond ≃ Bool × Bool) :=
  ⟨DM4.equivBoolProdBool⟩

/-- The direct product Boolean algebra $\mathrm{B}_2 \times \mathrm{B}_2$ (`Bool × Bool`, with its
canonical Boolean `DeMorganAlgebra` structure) has no fixed points under involution. -/
theorem boolProdBool_inv_ne_self (x : Bool × Bool) : InvolutionLattice.inv x ≠ x := by
  rcases x with ⟨a, b⟩
  intro h
  have h1 : (!a, !b) = (a, b) := h
  cases a <;> simp at h1

/-- The fixed-point set of `InvolutionLattice.inv` on `Bool × Bool` is empty. -/
theorem boolProdBool_setOf_inv_eq_self :
    {x : Bool × Bool | InvolutionLattice.inv x = x} = ∅ := by
  ext x
  exact ⟨fun hx ↦ boolProdBool_inv_ne_self x hx, False.elim⟩

/-- The `Fintype` cardinality of involution fixed points in `Bool × Bool` is `0`. -/
private lemma boolProdBool_fintypeCard_inv_fixedPoints :
    Fintype.card {x : Bool × Bool // InvolutionLattice.inv x = x} = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ ↦ boolProdBool_inv_ne_self x hx⟩

/-- The `Nat.card` cardinality of involution fixed points in `Bool × Bool` is `0`. -/
private lemma boolProdBool_card_inv_fixedPoints :
    Nat.card {x : Bool × Bool // InvolutionLattice.inv x = x} = 0 := by
  rw [Nat.card_eq_fintype_card, boolProdBool_fintypeCard_inv_fixedPoints]

/-- No De Morgan algebra isomorphism exists from $\mathrm{B}_2 \times \mathrm{B}_2$ (`Bool × Bool`)
to $\mathrm{DM}_4$ (`DeMorganDiamond`), because `Bool × Bool` has `0` involution fixed points
whereas `DeMorganDiamond` has `2`. -/
theorem isEmpty_deMorganEquiv_boolProdBool_deMorganDiamond :
    IsEmpty (DeMorganEquiv (Bool × Bool) DeMorganDiamond) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard :
      Nat.card {x : Bool × Bool // InvolutionLattice.inv x = x} =
        Nat.card {y : DeMorganDiamond // InvolutionLattice.inv y = y} :=
    Nat.card_congr e.invFixedPointsEquiv
  rw [boolProdBool_card_inv_fixedPoints, DM4.card_inv_fixedPoints] at hcard
  omega

/-- The four-element Boolean product `Bool × Bool` and the De Morgan diamond `DeMorganDiamond` are
not isomorphic as De Morgan algebras. -/
theorem not_nonempty_deMorganEquiv_boolProdBool_deMorganDiamond :
    ¬ Nonempty (DeMorganEquiv (Bool × Bool) DeMorganDiamond) :=
  not_nonempty_iff.mpr isEmpty_deMorganEquiv_boolProdBool_deMorganDiamond

end BoolProdBoolVsDeMorganDiamond

/-! ### Modal and $\mathbf{S4}$ operator properties, closure/interior bundles, and discrete model -/

section ModalAndS4Properties

namespace ModalDeMorganAlgebra

variable {A : Type*} [ModalDeMorganAlgebra A]

/-- The additive operator $\nabla : A \to A$ on any modal De Morgan algebra is monotone. -/
theorem nabla_mono : Monotone (@nabla A _) := by
  intro a b hab
  have h : nabla a ⊔ nabla b = nabla b := by
    rw [← nabla_sup, sup_eq_right.mpr hab]
  exact sup_eq_right.mp h

/-- Congruence monotonicity lemma for `ModalDeMorganAlgebra.nabla`. -/
@[gcongr]
lemma nabla_le_nabla {a b : A} (h : a ≤ b) : nabla a ≤ nabla b :=
  nabla_mono h

variable (A) in
/-- Bundled `SupBotHom` representation of `ModalDeMorganAlgebra.nabla`. -/
@[expose] def nablaSupBotHom : SupBotHom A A where
  toFun := nabla
  map_sup' := nabla_sup
  map_bot' := nabla_bot

/-- Evaluation of `ModalDeMorganAlgebra.nablaSupBotHom`. -/
@[simp, grind =]
lemma nablaSupBotHom_apply (a : A) : nablaSupBotHom A a = nabla a := rfl

/-- The normal additive operator $\nabla$ commutes with arbitrary finite `Finset` suprema. -/
theorem nabla_finset_sup {ι : Type*} (s : Finset ι) (f : ι → A) :
    nabla (s.sup f) = s.sup (fun i ↦ nabla (f i)) :=
  Finset.cons_induction_on s nabla_bot fun _ _ _ ih ↦ by
    rw [Finset.sup_cons, Finset.sup_cons, nabla_sup, ih]

/-- De Morgan involution pushes past $\Delta$ as $-\Delta a = \nabla(-a)$. -/
@[simp, grind =]
theorem inv_delta (a : A) :
    InvolutionLattice.inv (delta a) = nabla (InvolutionLattice.inv a) := by
  rw [delta_def, InvolutionLattice.inv_inv]

/-- De Morgan involution pushes past $\nabla$ as $-\nabla a = \Delta(-a)$. -/
@[simp, grind =]
theorem inv_nabla (a : A) :
    InvolutionLattice.inv (nabla a) = delta (InvolutionLattice.inv a) := by
  rw [delta_def, InvolutionLattice.inv_inv]

/-- Recovery of $\nabla$ from the dual operator $\Delta$ via $\nabla a = -\Delta(-a)$. -/
theorem nabla_eq_inv_delta_inv (a : A) :
    nabla a = InvolutionLattice.inv (delta (InvolutionLattice.inv a)) := by
  rw [inv_delta, InvolutionLattice.inv_inv]

/-- Multiplicativity of the dual operator $\Delta$ over binary meets:
$\Delta(a \wedge b) = \Delta a \wedge \Delta b$. -/
@[simp, grind =]
theorem delta_inf (a b : A) : delta (a ⊓ b) = delta a ⊓ delta b := by
  rw [delta_def, InvolutionLattice.inv_inf, nabla_sup, InvolutionLattice.inv_sup,
    delta_def, delta_def]

/-- Co-normality of the dual operator $\Delta$ at the top element: $\Delta 1 = 1$. -/
@[simp, grind =]
theorem delta_top : delta (⊤ : A) = ⊤ := by
  rw [delta_def, InvolutionLattice.inv_top, nabla_bot, InvolutionLattice.inv_bot]

/-- Monotonicity of the dual operator $\Delta : A \to A$ on any modal De Morgan algebra. -/
theorem delta_mono : Monotone (@delta A _) := by
  intro a b hab
  rw [delta_def, delta_def, InvolutionLattice.inv_le_inv_iff]
  exact nabla_mono (InvolutionLattice.inv_antitone hab)

/-- Congruence monotonicity lemma for `ModalDeMorganAlgebra.delta`. -/
@[gcongr]
lemma delta_le_delta {a b : A} (h : a ≤ b) : delta a ≤ delta b :=
  delta_mono h

variable (A) in
/-- Bundled `InfTopHom` representation of `ModalDeMorganAlgebra.delta`. -/
@[expose] def deltaInfTopHom : InfTopHom A A where
  toFun := delta
  map_inf' := delta_inf
  map_top' := delta_top

/-- Evaluation of `ModalDeMorganAlgebra.deltaInfTopHom`. -/
@[simp, grind =]
lemma deltaInfTopHom_apply (a : A) : deltaInfTopHom A a = delta a := rfl

/-- The co-normal multiplicative operator $\Delta$ commutes with arbitrary finite `Finset`
infima. -/
theorem delta_finset_inf {ι : Type*} (s : Finset ι) (f : ι → A) :
    delta (s.inf f) = s.inf (fun i ↦ delta (f i)) :=
  Finset.cons_induction_on s delta_top fun _ _ _ ih ↦ by
    rw [Finset.inf_cons, Finset.inf_cons, delta_inf, ih]

end ModalDeMorganAlgebra

namespace S4DeMorganAlgebra

variable {A : Type*} [S4DeMorganAlgebra A]

/-- In an $\mathbf{S4}$ De Morgan algebra, $\nabla 1 = 1$. -/
@[simp, grind =]
theorem nabla_top : ModalDeMorganAlgebra.nabla (⊤ : A) = ⊤ :=
  top_unique (le_nabla ⊤)

/-- In an $\mathbf{S4}$ De Morgan algebra, $\nabla a = 0$ if and only if $a = 0$. -/
@[simp, grind =]
theorem nabla_eq_bot_iff {a : A} : ModalDeMorganAlgebra.nabla a = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp ((le_nabla a).trans h.le), by
    rintro rfl
    exact ModalDeMorganAlgebra.nabla_bot⟩

variable (A) in
/-- The modal operator $\nabla$ of an $\mathbf{S4}$ De Morgan algebra bundled as a Kuratowski-type
order `ClosureOperator A`. -/
@[expose] def closureOperator : ClosureOperator A where
  toFun := ModalDeMorganAlgebra.nabla
  monotone' := ModalDeMorganAlgebra.nabla_mono
  le_closure' := le_nabla
  idempotent' := nabla_nabla

variable (A) in
/-- Definitional unfolding of the underlying function of `S4DeMorganAlgebra.closureOperator`. -/
lemma closureOperator_def :
    ⇑(closureOperator A) = ModalDeMorganAlgebra.nabla := rfl

/-- Pointwise evaluation of `S4DeMorganAlgebra.closureOperator` is `ModalDeMorganAlgebra.nabla`. -/
@[simp, grind =]
lemma closureOperator_apply (a : A) :
    closureOperator A a = ModalDeMorganAlgebra.nabla a := rfl

/-- In an $\mathbf{S4}$ De Morgan algebra, the dual necessity operator $\Delta$ is decreasing
(intensive): $\Delta a \le a$. -/
theorem delta_le (a : A) : ModalDeMorganAlgebra.delta a ≤ a := by
  rw [ModalDeMorganAlgebra.delta_def, InvolutionLattice.inv_le_iff_le_inv]
  exact le_nabla (InvolutionLattice.inv a)

/-- In an $\mathbf{S4}$ De Morgan algebra, the dual necessity operator $\Delta$ is idempotent:
$\Delta(\Delta a) = \Delta a$. -/
@[simp, grind =]
theorem delta_delta (a : A) :
    ModalDeMorganAlgebra.delta (ModalDeMorganAlgebra.delta a) = ModalDeMorganAlgebra.delta a := by
  rw [ModalDeMorganAlgebra.delta_def, ModalDeMorganAlgebra.inv_delta, nabla_nabla,
    ← ModalDeMorganAlgebra.delta_def]

/-- In an $\mathbf{S4}$ De Morgan algebra, $\Delta 0 = 0$. -/
@[simp, grind =]
theorem delta_bot : ModalDeMorganAlgebra.delta (⊥ : A) = ⊥ :=
  le_bot_iff.mp (delta_le ⊥)

/-- In an $\mathbf{S4}$ De Morgan algebra, $\Delta a = 1$ if and only if $a = 1$. -/
@[simp, grind =]
theorem delta_eq_top_iff {a : A} : ModalDeMorganAlgebra.delta a = ⊤ ↔ a = ⊤ :=
  ⟨fun h ↦ top_unique (h ▸ delta_le a), by
    rintro rfl
    exact ModalDeMorganAlgebra.delta_top⟩

variable (A) in
/-- The dual operator $\Delta$ of an $\mathbf{S4}$ De Morgan algebra is an interior operator on $A$,
bundled canonically as a `ClosureOperator Aᵒᵈ` on the order dual $A^{\mathrm{op}}$. -/
@[expose] def interiorOperator : ClosureOperator Aᵒᵈ where
  toFun x := OrderDual.toDual (ModalDeMorganAlgebra.delta (OrderDual.ofDual x))
  monotone' _ _ hxy := ModalDeMorganAlgebra.delta_mono hxy
  le_closure' x := delta_le (OrderDual.ofDual x)
  idempotent' x := congrArg OrderDual.toDual (delta_delta (OrderDual.ofDual x))

/-- Pointwise evaluation of `S4DeMorganAlgebra.interiorOperator` on $A^{\mathrm{op}}$. -/
@[simp, grind =]
lemma interiorOperator_apply (x : Aᵒᵈ) :
    interiorOperator A x = OrderDual.toDual (ModalDeMorganAlgebra.delta (OrderDual.ofDual x)) :=
  rfl

/-- Unwrapping `OrderDual.ofDual` after `S4DeMorganAlgebra.interiorOperator` evaluates
`ModalDeMorganAlgebra.delta`. -/
lemma ofDual_interiorOperator_toDual (a : A) :
    OrderDual.ofDual (interiorOperator A (OrderDual.toDual a)) =
      ModalDeMorganAlgebra.delta a :=
  rfl

variable (A) in
/-- The interior operator $\Delta$ on $A^{\mathrm{op}}$ is the conjugate of the closure operator
$\nabla$ on $A$ along the self-duality isomorphism `InvolutionLattice.selfDualOrderIso A`. -/
theorem interiorOperator_eq_conjBy :
    interiorOperator A =
      (closureOperator A).conjBy (InvolutionLattice.selfDualOrderIso A) := by
  ext x
  rfl

end S4DeMorganAlgebra

namespace DeMorganAlgebra

/-- Discrete (trivial) $\mathbf{S4}$ De Morgan algebra expansion of any De Morgan algebra $A$ by
the identity closure operator $\nabla = \mathrm{id}_A$. -/
@[expose, instance_reducible]
def toTrivialS4DeMorganAlgebra (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    S4DeMorganAlgebra A where
  nabla := id
  nabla_sup _ _ := rfl
  nabla_bot := rfl
  le_nabla _ := le_rfl
  nabla_nabla _ := rfl

/-- Evaluation of `nabla` on `DeMorganAlgebra.toTrivialS4DeMorganAlgebra`. -/
@[simp, grind =]
lemma nabla_toTrivialS4DeMorganAlgebra {A : Type*} [InvolutionLattice.DeMorganAlgebra A] (a : A) :
    @ModalDeMorganAlgebra.nabla A
      (toTrivialS4DeMorganAlgebra A).toModalDeMorganAlgebra a = a :=
  rfl

/-- Evaluation of `delta` on `DeMorganAlgebra.toTrivialS4DeMorganAlgebra`. -/
@[simp, grind =]
lemma delta_toTrivialS4DeMorganAlgebra {A : Type*} [InvolutionLattice.DeMorganAlgebra A] (a : A) :
    @ModalDeMorganAlgebra.delta A
      (toTrivialS4DeMorganAlgebra A).toModalDeMorganAlgebra a = a :=
  InvolutionLattice.inv_inv a

end DeMorganAlgebra

end ModalAndS4Properties

/-! ### Closed real unit interval $[0, 1]$ as a non-Boolean $\mathbf{S4}$ De Morgan algebra -/

section UnitIntervalModel

/-- Two-valued Kuratowski closure operator $c : [0, 1] \to [0, 1]$ on Mathlib's closed real unit
interval `unitInterval`, sending $0$ to $0$ and every nonzero $a \in [0, 1]$ to $1$. -/
@[expose] noncomputable def unitIntervalNabla (a : unitInterval) : unitInterval :=
  if a = 0 then 0 else 1

/-- Definitional unfolding of `unitIntervalNabla`. -/
lemma unitIntervalNabla_def (a : unitInterval) :
    unitIntervalNabla a = if a = 0 then 0 else 1 :=
  rfl

/-- Evaluation of `unitIntervalNabla` at `0`. -/
@[simp, grind =]
lemma unitIntervalNabla_zero : unitIntervalNabla 0 = 0 := by
  simp [unitIntervalNabla_def]

/-- Evaluation of `unitIntervalNabla` at any nonzero element `a : unitInterval`. -/
@[simp, grind =]
lemma unitIntervalNabla_of_ne_zero {a : unitInterval} (ha : a ≠ 0) :
    unitIntervalNabla a = 1 := by
  simp [unitIntervalNabla_def, ha]

/-- Evaluation of `unitIntervalNabla` at `1`. -/
@[grind =]
lemma unitIntervalNabla_one : unitIntervalNabla 1 = 1 :=
  unitIntervalNabla_of_ne_zero one_ne_zero

/-- `unitIntervalNabla a = 0` if and only if `a = 0`. -/
lemma unitIntervalNabla_eq_zero_iff {a : unitInterval} :
    unitIntervalNabla a = 0 ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [ha]

/-- `unitIntervalNabla a = 1` if and only if `a ≠ 0`. -/
lemma unitIntervalNabla_eq_one_iff {a : unitInterval} :
    unitIntervalNabla a = 1 ↔ a ≠ 0 := by
  by_cases ha : a = 0 <;> simp [ha]

namespace UnitInterval

/-- Scoped $\mathbf{S4}$ De Morgan algebra structure on Mathlib's closed real unit interval
`unitInterval` (`Set.Icc (0 : ℝ) 1`), with involution $\eta(a) = 1 - a$ (`unitInterval.symm`)
and closure operator `unitIntervalNabla`. -/
noncomputable scoped instance instS4DeMorganAlgebra : S4DeMorganAlgebra unitInterval where
  __ := (inferInstance : DistribLattice unitInterval)
  __ := (inferInstance : BoundedOrder unitInterval)
  inv := unitInterval.symm
  inv_antitone _ _ h := unitInterval.symm_le_symm.mpr h
  inv_inv := unitInterval.symm_symm
  nabla := unitIntervalNabla
  nabla_sup a b := by
    by_cases ha : a = 0
    · subst ha
      change unitIntervalNabla (⊥ ⊔ b) = unitIntervalNabla ⊥ ⊔ unitIntervalNabla b
      rw [bot_sup_eq]
      change unitIntervalNabla b = unitIntervalNabla 0 ⊔ unitIntervalNabla b
      rw [unitIntervalNabla_zero]
      exact (bot_sup_eq (unitIntervalNabla b)).symm
    · have hab : a ⊔ b ≠ 0 := by
        intro h0
        have ha_le : a ≤ (0 : unitInterval) := le_sup_left.trans h0.le
        exact ha (le_antisymm ha_le unitInterval.nonneg')
      rw [unitIntervalNabla_of_ne_zero hab, unitIntervalNabla_of_ne_zero ha]
      exact (top_sup_eq (unitIntervalNabla b)).symm
  nabla_bot := unitIntervalNabla_zero
  le_nabla a := by
    by_cases ha : a = 0
    · subst ha; simp
    · rw [unitIntervalNabla_of_ne_zero ha]
      exact unitInterval.le_one'
  nabla_nabla a := by
    by_cases ha : a = 0 <;> simp [ha]

/-- On `unitInterval`, the De Morgan involution `InvolutionLattice.inv` is central symmetry
`unitInterval.symm` ($a \mapsto 1 - a$). -/
@[simp, grind =]
lemma inv_eq_symm (a : unitInterval) : InvolutionLattice.inv a = unitInterval.symm a :=
  rfl

/-- On `unitInterval`, the $\mathbf{S4}$ closure operator `ModalDeMorganAlgebra.nabla` is
`unitIntervalNabla`. -/
@[simp, grind =]
lemma nabla_eq_unitIntervalNabla (a : unitInterval) :
    ModalDeMorganAlgebra.nabla a = unitIntervalNabla a :=
  rfl

/-- On `unitInterval`, the dual interior operator `ModalDeMorganAlgebra.delta` sends `1` to `1`. -/
@[simp, grind =]
lemma delta_one : ModalDeMorganAlgebra.delta (1 : unitInterval) = 1 :=
  ModalDeMorganAlgebra.delta_top

/-- On `unitInterval`, the dual interior operator `ModalDeMorganAlgebra.delta` sends every element
`a ≠ 1` to `0`. -/
lemma delta_of_ne_one {a : unitInterval} (ha : a ≠ 1) :
    ModalDeMorganAlgebra.delta a = 0 := by
  have hsymm : unitInterval.symm a ≠ 0 := by
    rwa [ne_eq, unitInterval.symm_eq_zero]
  rw [ModalDeMorganAlgebra.delta_def, inv_eq_symm, inv_eq_symm, nabla_eq_unitIntervalNabla,
    unitIntervalNabla_of_ne_zero hsymm, unitInterval.symm_one]

/-- The midpoint $1/2 \in [0, 1]$ of `unitInterval`. -/
@[expose] noncomputable def half : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `UnitInterval.half`. -/
lemma half_def : half = ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Real coercion of `UnitInterval.half` is `1 / 2`. -/
@[simp, grind =]
lemma coe_half : (half : ℝ) = 1 / 2 := rfl

/-- The midpoint `UnitInterval.half` is nonzero. -/
lemma half_ne_zero : half ≠ 0 := by
  rw [← unitInterval.coe_ne_zero, coe_half]
  norm_num

/-- The midpoint `UnitInterval.half` is distinct from `1`. -/
lemma half_ne_one : half ≠ 1 := by
  rw [← unitInterval.coe_ne_one, coe_half]
  norm_num

/-- Symmetry evaluation at the midpoint: `unitInterval.symm half = half`. -/
@[simp, grind =]
lemma symm_half : unitInterval.symm half = half := by
  ext
  simp [half_def]
  norm_num

/-- The midpoint $1/2$ is a fixed point of the De Morgan involution $\eta(a) = 1 - a$ on
`unitInterval`. -/
@[grind =]
theorem inv_half : InvolutionLattice.inv half = half := by
  simp

/-- Non-Boolean witness on `unitInterval`: $1/2 \wedge \eta(1/2) = 1/2 \ne 0$. -/
theorem half_inf_inv_half_ne_bot : half ⊓ InvolutionLattice.inv half ≠ ⊥ := by
  rw [inv_half, inf_idem]
  exact half_ne_zero

/-- The De Morgan involution of `UnitInterval.half` is not a bounded lattice complement of
`UnitInterval.half`. -/
theorem not_isCompl_half_inv : ¬ IsCompl half (InvolutionLattice.inv half) := by
  rw [InvolutionLattice.isCompl_inv_iff_inf_eq_bot]
  exact half_inf_inv_half_ne_bot

/-- Closure evaluation at the midpoint: $\nabla(1/2) = 1$ in `unitInterval`. -/
@[grind =]
theorem nabla_half : ModalDeMorganAlgebra.nabla half = 1 :=
  unitIntervalNabla_of_ne_zero half_ne_zero

/-- Non-discreteness witness for the closure operator on `unitInterval`:
$\nabla(1/2) = 1 \ne 1/2$. -/
theorem nabla_half_ne_half : ModalDeMorganAlgebra.nabla half ≠ half := by
  rw [nabla_half]
  exact half_ne_one.symm

/-- Interior evaluation at the midpoint: $\Delta(1/2) = 0$ in `unitInterval`. -/
@[simp, grind =]
theorem delta_half : ModalDeMorganAlgebra.delta half = 0 :=
  delta_of_ne_one half_ne_one

/-- Non-discreteness witness for the interior operator on `unitInterval`:
$\Delta(1/2) = 0 \ne 1/2$. -/
theorem delta_half_ne_half : ModalDeMorganAlgebra.delta half ≠ half := by
  rw [delta_half]
  exact half_ne_zero.symm

private example :
    (inferInstance : BoundedOrder unitInterval) = instS4DeMorganAlgebra.toBoundedOrder := rfl

private example :
    (inferInstance : DistribLattice unitInterval) = instS4DeMorganAlgebra.toDistribLattice := rfl

end UnitInterval

end UnitIntervalModel

end Papers.arxiv_2608_03679
