module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Papers.arxiv_2603_09429.MinmaxOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embeddings and Adjunctions for Convex and Concave Optimization Categories

This module formalizes the embeddings of $\mathsf{Conv}$, $\mathsf{Conc}^{\mathrm{op}}$, and
their extended-real counterparts $\overline{\mathsf{Conv}}$,
$\overline{\mathsf{Conc}}^{\mathrm{op}}$
into $\mathsf{Minmax}$ and $\overline{\mathsf{Minmax}}$, together with the primal/dual
adjunctions, from Section 4 (Definition `efr-001R`, Remark `efr-002Q`, Proposition `efr-001S`) of
Eigil Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`).

## Source correspondence

* Definition `efr-001J` (`convex.tex`, line 120): `EMinmaxProblem.flipDual`, `eminmaxDualFunctor`,
  `eminmaxDualEquiv`.
* Definition `efr-001R` & Proposition `efr-001S` (`convex.tex`, lines 140–160): `ConvObj`,
  `ConcObj`, `EConvObj`, `EConcObj`, `concEquivConv`, `econcEquivEConv`,
  `convToMinmax_essImage_iff`, `concOpToMinmax_essImage_iff`, `econvToEMinmax_essImage_iff`,
  `econcOpToEMinmax_essImage_iff`, `econvMinmaxHomEquiv`, `minmaxDualEconcOpHomEquiv`,
  `MinmaxObj.realPrimal`, `conv_minmax_homEquiv_of_bddAbove`, `MinmaxObj.realDual`,
  `concOp_minmax_homEquiv_of_bddBelow`, `econcOpToEMinmax_minmaxDual_iso_flipDual`,
  `econcOpToEMinmax_minmaxDual_natIso`, `eminmaxPrimal`, `eminmaxDual`, `econvEMinmaxAdj`,
  `eminmaxDualEconcOpAdj`, `econcOpToEMinmax_eminmaxDual_natIso`.
* Lemma `efr-002A`, Proposition `efr-0023` & Remark `efr-002Q`
  (`convex.tex`, lines 84–90, 124, 132–135): `isEConvexFn_iInf_fiber_ereal`,
  `EMinmaxProblem.pushForwards`, `EMinmaxProblem.pushForwardsHom`,
  `EMinmaxProblem.isCoCartesian_forwards`, `EMinmaxProblem.pushForwardsUncond`,
  `EMinmaxProblem.pushForwardsUncondHom`, `EMinmaxProblem.isCoCartesian_pushForwardsUncond`,
  `EMinmaxProblem.pullBackwards`, `EMinmaxProblem.pullBackwardsHom`,
  `EMinmaxProblem.isCartesian_backwards`, `EMinmaxProblem.pullBackwardsUncond`,
  `EMinmaxProblem.pullBackwardsUncondHom`, `EMinmaxProblem.isCartesian_pullBackwardsUncond`.
-/

@[expose] public section

open CategoryTheory Convexity

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

section ConvConcAdjunctions

/-- The category $\mathsf{Conv}$ of convex spaces equipped with a real-valued convex function
(Definition `efr-001R` (1)). -/
structure ConvObj where
  /-- Underlying convex space. -/
  carrier : Type*
  /-- Convex space structure. -/
  instConvex : ConvexSpace ℝ carrier
  /-- Convex objective function. -/
  fn : carrier → ℝ
  /-- Convexity of `fn`. -/
  convex_fn : IsConvexFn fn

/-- Scoped `ConvexSpace ℝ` instance on the carrier of a `ConvObj`. -/
scoped instance (X : ConvObj) : ConvexSpace ℝ X.carrier := X.instConvex

instance : Category ConvObj where
  Hom X Y := {φ : ConvexSpace.AffineMap ℝ X.carrier Y.carrier // ∀ x, Y.fn (φ x) ≤ X.fn x}
  id X := ⟨ConvexSpace.AffineMap.id X.carrier, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x ↦ (g.2 (f.1 x)).trans (f.2 x)⟩

/-- The category $\mathsf{Conc}$ of convex spaces equipped with a real-valued concave function
(Definition `efr-001R` (2)). -/
structure ConcObj where
  /-- Underlying convex space. -/
  carrier : Type*
  /-- Convex space structure. -/
  instConvex : ConvexSpace ℝ carrier
  /-- Concave objective function. -/
  fn : carrier → ℝ
  /-- Concavity of `fn`. -/
  concave_fn : IsConcaveFn fn

/-- Scoped `ConvexSpace ℝ` instance on the carrier of a `ConcObj`. -/
scoped instance (X : ConcObj) : ConvexSpace ℝ X.carrier := X.instConvex

instance : Category ConcObj where
  Hom X Y := {φ : ConvexSpace.AffineMap ℝ X.carrier Y.carrier // ∀ x, X.fn x ≤ Y.fn (φ x)}
  id X := ⟨ConvexSpace.AffineMap.id X.carrier, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x ↦ (f.2 x).trans (g.2 (f.1 x))⟩

/-- Negation functor $\mathsf{Conc} \to \mathsf{Conv}$ sending $(X, f) \mapsto (X, -f)$
(Proposition `efr-001S` (3)). -/
def concToConv : ConcObj ⥤ ConvObj where
  obj X := ⟨X.carrier, X.instConvex, fun x ↦ -X.fn x, X.concave_fn.neg⟩
  map f := ⟨f.1, fun x ↦ neg_le_neg (f.2 x)⟩

/-- Negation functor $\mathsf{Conv} \to \mathsf{Conc}$ sending $(X, f) \mapsto (X, -f)$
(Proposition `efr-001S` (3)). -/
def convToConc : ConvObj ⥤ ConcObj where
  obj X := ⟨X.carrier, X.instConvex, fun x ↦ -X.fn x, X.convex_fn.neg⟩
  map f := ⟨f.1, fun x ↦ neg_le_neg (f.2 x)⟩

/-- The isomorphism of categories $\mathsf{Conc} \simeq \mathsf{Conv}$ via negation
(Proposition `efr-001S` (3)). -/
def concEquivConv : ConcObj ≌ ConvObj where
  functor := concToConv
  inverse := convToConc
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).ge⟩
        inv := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).le⟩
        hom_inv_id := Subtype.ext (by ext x; rfl)
        inv_hom_id := Subtype.ext (by ext x; rfl) })
    (fun _ ↦ Subtype.ext (by ext x; rfl))
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).ge⟩
        inv := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).le⟩
        hom_inv_id := Subtype.ext (by ext x; rfl)
        inv_hom_id := Subtype.ext (by ext x; rfl) })
    (fun _ ↦ Subtype.ext (by ext x; rfl))
  functor_unitIso_comp _ := Subtype.ext (by ext x; rfl)

/-- Fully faithful inclusion $\mathsf{Conv} \hookrightarrow \mathsf{Minmax}$ sending
$(X, f) \mapsto (X, *, f)$ (Proposition `efr-001S` (4)). -/
def convToMinmax.{u, v} : ConvObj.{u} ⥤ MinmaxObj.{u, v} where
  obj X :=
    { primal := X.carrier
      dual := PUnit.{v + 1}
      instPrimal := X.instConvex
      instDual := instConvexSpacePUnit
      problem :=
        { payoff := fun p ↦ X.fn p.1
          convex_left := fun _ ↦ X.convex_fn
          concave_right := fun x ↦ IsConcaveFn.const (X.fn x) } }
  map f :=
    { fwd := f.1
      bwd := ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}
      payoff_le := fun x _ ↦ f.2 x }

instance : convToMinmax.Full where
  map_surjective {X Y} φ :=
    ⟨⟨φ.fwd, fun x ↦ φ.payoff_le x PUnit.unit⟩,
      MinmaxHom.ext (by ext x; rfl) (by ext _; rfl)⟩

instance : convToMinmax.Faithful where
  map_injective h := Subtype.ext (congrArg MinmaxHom.fwd h)

/-- Essential image characterization for $\mathsf{Conv} \hookrightarrow \mathsf{Minmax}$:
$M \in \mathsf{essIm}(\iota)$ iff `M.dual` is a singleton (Proposition `efr-001S` (4)). -/
theorem convToMinmax_essImage_iff.{u, v} (M : MinmaxObj.{u, v}) :
    convToMinmax.{u, v}.essImage M ↔ Nonempty (Unique M.dual) := by
  constructor
  · rintro ⟨_, ⟨e⟩⟩
    refine ⟨⟨⟨e.inv.bwd PUnit.unit⟩, fun y ↦ ?_⟩⟩
    have h := DFunLike.congr_fun (congrArg MinmaxHom.bwd e.inv_hom_id) y
    change e.inv.bwd (e.hom.bwd y) = y at h
    rw [Subsingleton.elim (α := PUnit.{v + 1}) (e.hom.bwd y) PUnit.unit] at h
    exact h.symm
  · rintro ⟨huniq⟩
    let _ := huniq
    refine ⟨⟨M.primal, M.instPrimal, fun x ↦ M.problem.payoff (x, default),
        M.problem.convex_left default⟩, ⟨{
      hom := ⟨ConvexSpace.AffineMap.id M.primal,
        ConvexSpace.AffineMap.const (PUnit.unit : PUnit.{v + 1}),
        fun x y ↦ by dsimp [convToMinmax]; rw [huniq.uniq y]; rfl⟩
      inv := ⟨ConvexSpace.AffineMap.id M.primal, ConvexSpace.AffineMap.const default,
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := MinmaxHom.ext (by ext x; rfl) (by ext _; rfl)
      inv_hom_id := MinmaxHom.ext (by ext x; rfl) (by ext y; exact (huniq.uniq y).symm) }⟩⟩

/-- Fully faithful inclusion $\mathsf{Conc}^{\mathrm{op}} \hookrightarrow \mathsf{Minmax}$
sending $(Y, f) \mapsto (*, Y, f)$ (Proposition `efr-001S` (5)). -/
def concOpToMinmax.{u, v} : ConcObj.{v}ᵒᵖ ⥤ MinmaxObj.{u, v} where
  obj Y :=
    { primal := PUnit.{u + 1}
      dual := Y.unop.carrier
      instPrimal := instConvexSpacePUnit
      instDual := Y.unop.instConvex
      problem :=
        { payoff := fun p ↦ Y.unop.fn p.2
          convex_left := fun y ↦ IsConvexFn.const (Y.unop.fn y)
          concave_right := fun _ ↦ Y.unop.concave_fn } }
  map f :=
    { fwd := ConvexSpace.AffineMap.id (R := ℝ) PUnit.{u + 1}
      bwd := f.unop.1
      payoff_le := fun _ y' ↦ f.unop.2 y' }

instance : concOpToMinmax.Full where
  map_surjective {X Y} φ :=
    ⟨Opposite.op ⟨φ.bwd, fun y' ↦ φ.payoff_le PUnit.unit y'⟩,
      MinmaxHom.ext (by ext _; rfl) (by ext y; rfl)⟩

instance : concOpToMinmax.Faithful where
  map_injective h := Quiver.Hom.unop_inj (Subtype.ext (congrArg MinmaxHom.bwd h))

/-- Essential image characterization for $\mathsf{Conc}^{\mathrm{op}} \hookrightarrow
\mathsf{Minmax}$: $M \in \mathsf{essIm}(\iota)$ iff `M.primal` is a singleton
(Proposition `efr-001S` (5)). -/
theorem concOpToMinmax_essImage_iff.{u, v} (M : MinmaxObj.{u, v}) :
    concOpToMinmax.{u, v}.essImage M ↔ Nonempty (Unique M.primal) := by
  constructor
  · rintro ⟨_, ⟨e⟩⟩
    refine ⟨⟨⟨e.hom.fwd PUnit.unit⟩, fun x ↦ ?_⟩⟩
    have h := DFunLike.congr_fun (congrArg MinmaxHom.fwd e.inv_hom_id) x
    change e.hom.fwd (e.inv.fwd x) = x at h
    rw [Subsingleton.elim (α := PUnit.{u + 1}) (e.inv.fwd x) PUnit.unit] at h
    exact h.symm
  · rintro ⟨huniq⟩
    let _ := huniq
    refine ⟨Opposite.op ⟨M.dual, M.instDual, fun y ↦ M.problem.payoff (default, y),
        M.problem.concave_right default⟩, ⟨{
      hom := ⟨ConvexSpace.AffineMap.const default, ConvexSpace.AffineMap.id M.dual,
        fun _ _ ↦ le_rfl⟩
      inv := ⟨ConvexSpace.AffineMap.const (PUnit.unit : PUnit.{u + 1}),
        ConvexSpace.AffineMap.id M.dual,
        fun x y ↦ by dsimp [concOpToMinmax]; rw [huniq.uniq x]; rfl⟩
      hom_inv_id := MinmaxHom.ext (by ext _; rfl) (by ext y; rfl)
      inv_hom_id := MinmaxHom.ext (by ext x; exact (huniq.uniq x).symm)
        (by ext y; rfl) }⟩⟩

/-- Extended-real minmax problem $(X, Y, L : X \times Y \to \overline{\mathbb{R}})$
(Section 3 `efr-002Q` & Proposition `efr-001S`). -/
@[ext]
structure EMinmaxProblem (X Y : Type*) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] where
  /-- Payoff function $L : X \times Y \to \overline{\mathbb{R}}$. -/
  payoff : X × Y → EReal
  /-- Pointwise convexity in $X$. -/
  convex_left : ∀ y : Y, IsEConvexFn (fun x ↦ payoff (x, y))
  /-- Pointwise concavity in $Y$. -/
  concave_right : ∀ x : X, IsEConcaveFn (fun y ↦ payoff (x, y))

/-- Morphism of extended-real minmax problems. -/
@[ext]
structure EMinmaxHom {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : EMinmaxProblem X Y) (L' : EMinmaxProblem X' Y') where
  /-- Forward affine map. -/
  fwd : ConvexSpace.AffineMap ℝ X X'
  /-- Backward affine map. -/
  bwd : ConvexSpace.AffineMap ℝ Y' Y
  /-- Saddle inequality. -/
  payoff_le : ∀ (x : X) (y' : Y'), L'.payoff (fwd x, y') ≤ L.payoff (x, bwd y')

/-- Bundled extended-real minmax problem object. -/
structure EMinmaxObj where
  /-- Primal convex space. -/
  primal : Type*
  /-- Dual convex space. -/
  dual : Type*
  /-- Convex structure on `primal`. -/
  instPrimal : ConvexSpace ℝ primal
  /-- Convex structure on `dual`. -/
  instDual : ConvexSpace ℝ dual
  /-- Underlying extended-real minmax problem. -/
  problem : EMinmaxProblem primal dual

/-- Scoped `ConvexSpace ℝ` instance on the primal space of an `EMinmaxObj`. -/
scoped instance (M : EMinmaxObj) : ConvexSpace ℝ M.primal := M.instPrimal

/-- Scoped `ConvexSpace ℝ` instance on the dual space of an `EMinmaxObj`. -/
scoped instance (M : EMinmaxObj) : ConvexSpace ℝ M.dual := M.instDual

instance : Category EMinmaxObj where
  Hom M N := EMinmaxHom M.problem N.problem
  id M :=
    { fwd := ConvexSpace.AffineMap.id M.primal
      bwd := ConvexSpace.AffineMap.id M.dual
      payoff_le := fun _ _ ↦ le_rfl }
  comp f g :=
    { fwd := g.fwd.comp f.fwd
      bwd := f.bwd.comp g.bwd
      payoff_le := fun x y'' ↦ (g.payoff_le (f.fwd x) y'').trans (f.payoff_le x (g.bwd y'')) }

/-- Dual extended-real minmax problem $L^*(y, x) = -L(x, y)$ (Definition `efr-001J`). -/
noncomputable def EMinmaxProblem.flipDual {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : EMinmaxProblem X Y) : EMinmaxProblem Y X where
  payoff p := -L.payoff (p.2, p.1)
  convex_left x := (L.concave_right x).neg
  concave_right y := (L.convex_left y).neg

@[simp]
lemma EMinmaxProblem.flipDual_payoff {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : EMinmaxProblem X Y) (p : Y × X) : L.flipDual.payoff p = -L.payoff (p.2, p.1) := rfl

@[simp]
lemma EMinmaxProblem.flipDual_flipDual {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : EMinmaxProblem X Y) : L.flipDual.flipDual = L := by ext ⟨x, y⟩; simp

/-- Dual morphism in $\mathsf{EMinmax}$ (Definition `efr-001J`). -/
noncomputable def EMinmaxHom.flipDual {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y'] {L : EMinmaxProblem X Y} {L' : EMinmaxProblem X' Y'}
    (φ : EMinmaxHom L L') : EMinmaxHom L'.flipDual L.flipDual where
  fwd := φ.bwd
  bwd := φ.fwd
  payoff_le y' x := EReal.neg_le_neg_iff.mpr (φ.payoff_le x y')

/-- Dual object in $\mathsf{EMinmax}$ (Definition `efr-001J`). -/
noncomputable def EMinmaxObj.flipDual.{u, v} (M : EMinmaxObj.{u, v}) : EMinmaxObj.{v, u} where
  primal := M.dual
  dual := M.primal
  instPrimal := M.instDual
  instDual := M.instPrimal
  problem := M.problem.flipDual

/-- Self-inverse contravariant duality functor $(-)^* : \mathsf{EMinmax}^{\mathrm{op}} \to
\mathsf{EMinmax}$ (Definition `efr-001J`). -/
noncomputable def eminmaxDualFunctor.{u, v} : EMinmaxObj.{u, v}ᵒᵖ ⥤ EMinmaxObj.{v, u} where
  obj M := M.unop.flipDual
  map f := f.unop.flipDual

/-- Self-duality equivalence $\mathsf{EMinmax}^{\mathrm{op}} \simeq \mathsf{EMinmax}$
(Definition `efr-001J`). -/
noncomputable def eminmaxDualEquiv.{u, v} : EMinmaxObj.{u, v}ᵒᵖ ≌ EMinmaxObj.{v, u} where
  functor := eminmaxDualFunctor
  inverse := eminmaxDualFunctor.rightOp
  unitIso := NatIso.ofComponents
    (fun M ↦
      { hom := Opposite.op
          { fwd := ConvexSpace.AffineMap.id M.unop.primal
            bwd := ConvexSpace.AffineMap.id M.unop.dual
            payoff_le := fun x y ↦ le_of_eq <|
              (congr_arg (fun P ↦ P.payoff (x, y)) M.unop.problem.flipDual_flipDual).symm }
        inv := Opposite.op
          { fwd := ConvexSpace.AffineMap.id M.unop.primal
            bwd := ConvexSpace.AffineMap.id M.unop.dual
            payoff_le := fun x y ↦ le_of_eq <|
              (congr_arg (fun P ↦ P.payoff (x, y)) M.unop.problem.flipDual_flipDual) }
        hom_inv_id := Quiver.Hom.unop_inj (EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl))
        inv_hom_id := Quiver.Hom.unop_inj (EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl)) })
    (fun _ ↦ Quiver.Hom.unop_inj (EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl)))
  counitIso := NatIso.ofComponents
    (fun M ↦
      { hom :=
          { fwd := ConvexSpace.AffineMap.id M.primal
            bwd := ConvexSpace.AffineMap.id M.dual
            payoff_le := fun x y ↦ le_of_eq <|
              (congr_arg (fun P ↦ P.payoff (x, y)) M.problem.flipDual_flipDual).symm }
        inv :=
          { fwd := ConvexSpace.AffineMap.id M.primal
            bwd := ConvexSpace.AffineMap.id M.dual
            payoff_le := fun x y ↦ le_of_eq <|
              (congr_arg (fun P ↦ P.payoff (x, y)) M.problem.flipDual_flipDual) }
        hom_inv_id := EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl)
        inv_hom_id := EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl) })
    (fun _ ↦ EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl))
  functor_unitIso_comp _ := EMinmaxHom.ext (by ext x; rfl) (by ext y; rfl)

/-- Category of convex spaces with extended-real convex functions (Remark `efr-002Q`). -/
structure EConvObj where
  /-- Underlying convex space. -/
  carrier : Type*
  /-- Convex structure. -/
  instConvex : ConvexSpace ℝ carrier
  /-- Extended-real convex function. -/
  fn : carrier → EReal
  /-- Convexity of `fn`. -/
  convex_fn : IsEConvexFn fn

/-- Scoped `ConvexSpace ℝ` instance on the carrier of an `EConvObj`. -/
scoped instance (X : EConvObj) : ConvexSpace ℝ X.carrier := X.instConvex

instance : Category EConvObj where
  Hom X Y := {φ : ConvexSpace.AffineMap ℝ X.carrier Y.carrier // ∀ x, Y.fn (φ x) ≤ X.fn x}
  id X := ⟨ConvexSpace.AffineMap.id X.carrier, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x ↦ (g.2 (f.1 x)).trans (f.2 x)⟩

/-- Category of convex spaces with extended-real concave functions (Remark `efr-002Q`). -/
structure EConcObj where
  /-- Underlying convex space. -/
  carrier : Type*
  /-- Convex structure. -/
  instConvex : ConvexSpace ℝ carrier
  /-- Extended-real concave function. -/
  fn : carrier → EReal
  /-- Concavity of `fn`. -/
  concave_fn : IsEConcaveFn fn

/-- Scoped `ConvexSpace ℝ` instance on the carrier of an `EConcObj`. -/
scoped instance (X : EConcObj) : ConvexSpace ℝ X.carrier := X.instConvex

instance : Category EConcObj where
  Hom X Y := {φ : ConvexSpace.AffineMap ℝ X.carrier Y.carrier // ∀ x, X.fn x ≤ Y.fn (φ x)}
  id X := ⟨ConvexSpace.AffineMap.id X.carrier, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x ↦ (f.2 x).trans (g.2 (f.1 x))⟩

/-- Negation functor $\overline{\mathsf{Conc}} \to \overline{\mathsf{Conv}}$ sending
$(X, f) \mapsto (X, -f)$ (Proposition `efr-001S` (3)). -/
noncomputable def econcToEConv : EConcObj ⥤ EConvObj where
  obj X := ⟨X.carrier, X.instConvex, fun x ↦ -X.fn x, X.concave_fn.neg⟩
  map f := ⟨f.1, fun x ↦ EReal.neg_le_neg_iff.mpr (f.2 x)⟩

/-- Negation functor $\overline{\mathsf{Conv}} \to \overline{\mathsf{Conc}}$ sending
$(X, f) \mapsto (X, -f)$ (Proposition `efr-001S` (3)). -/
noncomputable def econvToEConc : EConvObj ⥤ EConcObj where
  obj X := ⟨X.carrier, X.instConvex, fun x ↦ -X.fn x, X.convex_fn.neg⟩
  map f := ⟨f.1, fun x ↦ EReal.neg_le_neg_iff.mpr (f.2 x)⟩

/-- The isomorphism of categories $\overline{\mathsf{Conc}} \simeq \overline{\mathsf{Conv}}$
via negation (Proposition `efr-001S` (3)). -/
noncomputable def econcEquivEConv : EConcObj ≌ EConvObj where
  functor := econcToEConv
  inverse := econvToEConc
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).ge⟩
        inv := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).le⟩
        hom_inv_id := Subtype.ext (by ext x; rfl)
        inv_hom_id := Subtype.ext (by ext x; rfl) })
    (fun _ ↦ Subtype.ext (by ext x; rfl))
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).ge⟩
        inv := ⟨ConvexSpace.AffineMap.id X.carrier, fun x ↦ (neg_neg (X.fn x)).le⟩
        hom_inv_id := Subtype.ext (by ext x; rfl)
        inv_hom_id := Subtype.ext (by ext x; rfl) })
    (fun _ ↦ Subtype.ext (by ext x; rfl))
  functor_unitIso_comp _ := Subtype.ext (by ext x; rfl)

lemma isEConvexFn_const {Z : Type*} [ConvexSpace ℝ Z] (c : EReal) :
    IsEConvexFn (fun _ : Z ↦ c) := by
  intro _ _ θ h0 h1 _ _
  rcases eq_or_ne c ⊥ with rfl | hnbot
  · exact bot_le
  rcases eq_or_ne c ⊤ with rfl | hntop
  · by_cases hθ0 : θ = 0
    · subst hθ0; simp
    rw [EReal.coe_mul_top_of_pos (lt_of_le_of_ne h0 (Ne.symm hθ0))]
    by_cases hθ1 : θ = 1
    · subst hθ1; simp
    rw [EReal.coe_mul_top_of_pos (sub_pos.mpr (lt_of_le_of_ne h1 hθ1))]; simp
  lift c to ℝ using ⟨hntop, hnbot⟩
  dsimp only; norm_cast; linarith

/-- Inclusion $\mathsf{EConv} \hookrightarrow \mathsf{EMinmax}$ sending
$(X, f) \mapsto (X, *, f)$. -/
@[simps]
def econvToEMinmax.{u, v} : EConvObj.{u} ⥤ EMinmaxObj.{u, v} where
  obj X :=
    { primal := X.carrier
      dual := PUnit.{v + 1}
      instPrimal := X.instConvex
      instDual := instConvexSpacePUnit
      problem :=
        { payoff := fun p ↦ X.fn p.1
          convex_left := fun _ ↦ X.convex_fn
          concave_right := fun x ↦ isEConvexFn_const (-X.fn x) } }
  map f :=
    { fwd := f.1
      bwd := ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}
      payoff_le := fun x _ ↦ f.2 x }

instance : econvToEMinmax.Full where
  map_surjective {X Y} φ :=
    ⟨⟨φ.fwd, fun x ↦ φ.payoff_le x PUnit.unit⟩,
      EMinmaxHom.ext (by ext x; rfl) (by ext _; rfl)⟩

instance : econvToEMinmax.Faithful where
  map_injective h := Subtype.ext (congrArg EMinmaxHom.fwd h)

/-- Essential image characterization for $\overline{\mathsf{Conv}} \hookrightarrow
\overline{\mathsf{EMinmax}}$: $M \in \mathsf{essIm}(\iota)$ iff `M.dual` is a singleton
(Proposition `efr-001S` (4)). -/
theorem econvToEMinmax_essImage_iff.{u, v} (M : EMinmaxObj.{u, v}) :
    econvToEMinmax.{u, v}.essImage M ↔ Nonempty (Unique M.dual) := by
  constructor
  · rintro ⟨_, ⟨e⟩⟩
    refine ⟨⟨⟨e.inv.bwd PUnit.unit⟩, fun y ↦ ?_⟩⟩
    have h := DFunLike.congr_fun (congrArg EMinmaxHom.bwd e.inv_hom_id) y
    change e.inv.bwd (e.hom.bwd y) = y at h
    rw [Subsingleton.elim (α := PUnit.{v + 1}) (e.hom.bwd y) PUnit.unit] at h
    exact h.symm
  · rintro ⟨huniq⟩
    let _ := huniq
    refine ⟨⟨M.primal, M.instPrimal, fun x ↦ M.problem.payoff (x, default),
        M.problem.convex_left default⟩, ⟨{
      hom := ⟨ConvexSpace.AffineMap.id M.primal,
        ConvexSpace.AffineMap.const (PUnit.unit : PUnit.{v + 1}),
        fun x y ↦ by
          change M.problem.payoff (x, y) ≤ M.problem.payoff (x, default)
          rw [huniq.uniq y]⟩
      inv := ⟨ConvexSpace.AffineMap.id M.primal, ConvexSpace.AffineMap.const default,
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := EMinmaxHom.ext (by ext x; rfl) (by ext _; rfl)
      inv_hom_id := EMinmaxHom.ext (by ext x; rfl) (by ext y; exact (huniq.uniq y).symm) }⟩⟩

/-- Inclusion $\mathsf{EConc}^{\mathrm{op}} \hookrightarrow \mathsf{EMinmax}$ sending
$(Y, f) \mapsto (*, Y, f)$. -/
@[simps]
def econcOpToEMinmax.{u, v} : EConcObj.{v}ᵒᵖ ⥤ EMinmaxObj.{u, v} where
  obj Y :=
    { primal := PUnit.{u + 1}
      dual := Y.unop.carrier
      instPrimal := instConvexSpacePUnit
      instDual := Y.unop.instConvex
      problem :=
        { payoff := fun p ↦ Y.unop.fn p.2
          convex_left := fun y ↦ isEConvexFn_const (Y.unop.fn y)
          concave_right := fun _ ↦ Y.unop.concave_fn } }
  map f :=
    { fwd := ConvexSpace.AffineMap.id (R := ℝ) PUnit.{u + 1}
      bwd := f.unop.1
      payoff_le := fun _ y' ↦ f.unop.2 y' }

instance : econcOpToEMinmax.Full where
  map_surjective {X Y} φ :=
    ⟨Opposite.op ⟨φ.bwd, fun y' ↦ φ.payoff_le PUnit.unit y'⟩,
      EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl)⟩

instance : econcOpToEMinmax.Faithful where
  map_injective h := Quiver.Hom.unop_inj (Subtype.ext (congrArg EMinmaxHom.bwd h))

/-- Essential image characterization for $\overline{\mathsf{Conc}}^{\mathrm{op}} \hookrightarrow
\overline{\mathsf{EMinmax}}$: $M \in \mathsf{essIm}(\iota)$ iff `M.primal` is a singleton
(Proposition `efr-001S` (5)). -/
theorem econcOpToEMinmax_essImage_iff.{u, v} (M : EMinmaxObj.{u, v}) :
    econcOpToEMinmax.{u, v}.essImage M ↔ Nonempty (Unique M.primal) := by
  constructor
  · rintro ⟨_, ⟨e⟩⟩
    refine ⟨⟨⟨e.hom.fwd PUnit.unit⟩, fun x ↦ ?_⟩⟩
    have h := DFunLike.congr_fun (congrArg EMinmaxHom.fwd e.inv_hom_id) x
    change e.hom.fwd (e.inv.fwd x) = x at h
    rw [Subsingleton.elim (α := PUnit.{u + 1}) (e.inv.fwd x) PUnit.unit] at h
    exact h.symm
  · rintro ⟨huniq⟩
    let _ := huniq
    refine ⟨Opposite.op ⟨M.dual, M.instDual, fun y ↦ M.problem.payoff (default, y),
        M.problem.concave_right default⟩, ⟨{
      hom := ⟨ConvexSpace.AffineMap.const default, ConvexSpace.AffineMap.id M.dual,
        fun _ _ ↦ le_rfl⟩
      inv := ⟨ConvexSpace.AffineMap.const (PUnit.unit : PUnit.{u + 1}),
        ConvexSpace.AffineMap.id M.dual,
        fun x y ↦ by
          change M.problem.payoff (default, y) ≤ M.problem.payoff (x, y)
          rw [huniq.uniq x]⟩
      hom_inv_id := EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl)
      inv_hom_id := EMinmaxHom.ext (by ext x; exact (huniq.uniq x).symm)
        (by ext y; rfl) }⟩⟩

/-- Primal supremum functor $(-)^+ : \mathsf{Minmax} \to \mathsf{EConv}$
(Proposition `efr-001S` (1)). -/
@[simps]
noncomputable def minmaxPrimal.{u, v} : MinmaxObj.{u, v} ⥤ EConvObj.{u} where
  obj M :=
    { carrier := M.primal
      instConvex := M.instPrimal
      fn := M.problem.primalVal
      convex_fn := M.problem.isEConvexFn_primalVal }
  map {M N} f :=
    ⟨f.fwd, fun x ↦ iSup_le fun y' ↦
      (EReal.coe_le_coe_iff.mpr (f.payoff_le x y')).trans
        (le_iSup (fun y : M.dual ↦ (M.problem.payoff (x, y) : EReal)) (f.bwd y'))⟩

/-- Dual infimum functor $(-)^- : \mathsf{Minmax} \to \mathsf{EConc}^{\mathrm{op}}$
(Proposition `efr-001S` (2)). -/
@[simps]
noncomputable def minmaxDual.{u, v} : MinmaxObj.{u, v} ⥤ EConcObj.{v}ᵒᵖ where
  obj M := Opposite.op
    { carrier := M.dual
      instConvex := M.instDual
      fn := M.problem.dualVal
      concave_fn := M.problem.isEConcaveFn_dualVal }
  map {M N} f := Opposite.op
    ⟨f.bwd, fun y' ↦ le_iInf fun x ↦
      (iInf_le (fun x' : N.primal ↦ (N.problem.payoff (x', y') : EReal)) (f.fwd x)).trans
        (EReal.coe_le_coe_iff.mpr (f.payoff_le x y'))⟩

/-- Real-to-extended inclusion $\mathsf{Minmax} \hookrightarrow \mathsf{EMinmax}$. -/
@[simps]
def minmaxToEMinmax.{u, v} : MinmaxObj.{u, v} ⥤ EMinmaxObj.{u, v} where
  obj M :=
    { primal := M.primal
      dual := M.dual
      instPrimal := M.instPrimal
      instDual := M.instDual
      problem :=
        { payoff := fun p ↦ (M.problem.payoff p : EReal)
          convex_left := fun y ↦ (M.problem.convex_left y).toEConvexFn
          concave_right := fun x ↦ (M.problem.concave_right x).toEConcaveFn } }
  map f := ⟨f.fwd, f.bwd, fun x y' ↦ EReal.coe_le_coe_iff.mpr (f.payoff_le x y')⟩

/-- Under the embeddings into $\mathsf{EMinmax}$, $(-)^- \cong (((-)^*)^+)^*$
(Proposition `efr-001S` (8)). -/
noncomputable def econcOpToEMinmax_minmaxDual_iso_flipDual.{u, v, w} (M : MinmaxObj.{u, v}) :
    econcOpToEMinmax.{w, v}.obj (minmaxDual.{u, v}.obj M) ≅
      (econvToEMinmax.{v, w}.obj (minmaxPrimal.{v, u}.obj M.flipDual)).flipDual where
  hom := ⟨ConvexSpace.AffineMap.id PUnit.{w + 1}, ConvexSpace.AffineMap.id M.dual,
    fun _ y ↦ le_of_eq (M.problem.dualVal_eq_neg_flipDual_primalVal y).symm⟩
  inv := ⟨ConvexSpace.AffineMap.id PUnit.{w + 1}, ConvexSpace.AffineMap.id M.dual,
    fun _ y ↦ le_of_eq (M.problem.dualVal_eq_neg_flipDual_primalVal y)⟩
  hom_inv_id := EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl)
  inv_hom_id := EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl)

/-- Natural isomorphism upgrading `econcOpToEMinmax_minmaxDual_iso_flipDual` to functors
$(-)^- \cong (((-)^*)^+)^*$ into $\overline{\mathsf{EMinmax}}$ (Proposition `efr-001S` (8)). -/
noncomputable def econcOpToEMinmax_minmaxDual_natIso.{u, v, w} :
    minmaxDual.{u, v} ⋙ econcOpToEMinmax.{w, v} ≅
      minmaxDualFunctor.{u, v}.rightOp ⋙ minmaxPrimal.{v, u}.op ⋙
        econvToEMinmax.{v, w}.op ⋙ eminmaxDualFunctor.{v, w} :=
  NatIso.ofComponents econcOpToEMinmax_minmaxDual_iso_flipDual.{u, v, w}
    (fun _ ↦ EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl))

/-- Adjunction between $\mathsf{EConv} \hookrightarrow \mathsf{EMinmax}$ and $(-)^+$ on
real-valued minmax problems: $\mathrm{Hom}_{\mathsf{EMinmax}}(\iota(X, f), M) \simeq
\mathrm{Hom}_{\mathsf{EConv}}((X, f), M^+)$ (Proposition `efr-001S` (7)). -/
noncomputable def econvMinmaxHomEquiv.{u, v} (X : EConvObj.{u}) (M : MinmaxObj.{u, v}) :
    (econvToEMinmax.{u, v}.obj X ⟶ minmaxToEMinmax.obj M) ≃ (X ⟶ minmaxPrimal.obj M) where
  toFun φ := ⟨φ.fwd, fun x ↦ iSup_le fun y' ↦ φ.payoff_le x y'⟩
  invFun ψ :=
    { fwd := ψ.1
      bwd := ConvexSpace.AffineMap.const (R := ℝ) (X := M.dual) (PUnit.unit : PUnit.{v + 1})
      payoff_le := fun x y' ↦
        (le_iSup (fun y : M.dual ↦ (M.problem.payoff (ψ.1 x, y) : EReal)) y').trans (ψ.2 x) }
  left_inv _ := EMinmaxHom.ext (by ext x; rfl) (by ext _; rfl)
  right_inv _ := Subtype.ext (by ext x; rfl)

/-- Adjunction between $(-)^-$ and $\mathsf{EConc}^{\mathrm{op}} \hookrightarrow \mathsf{EMinmax}$
on real-valued minmax problems: $\mathrm{Hom}_{\mathsf{EConc}^{\mathrm{op}}}(M^-, Y) \simeq
\mathrm{Hom}_{\mathsf{EMinmax}}(M, \iota(Y))$ (Proposition `efr-001S` (7)). -/
noncomputable def minmaxDualEconcOpHomEquiv.{u, v} (M : MinmaxObj.{u, v}) (Y : EConcObj.{v}ᵒᵖ) :
    (minmaxDual.obj M ⟶ Y) ≃ (minmaxToEMinmax.obj M ⟶ econcOpToEMinmax.{u, v}.obj Y) where
  toFun ψ :=
    { fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := M.primal) (PUnit.unit : PUnit.{u + 1})
      bwd := ψ.unop.1
      payoff_le := fun x y' ↦
        (ψ.unop.2 y').trans
          (iInf_le (fun x' : M.primal ↦ (M.problem.payoff (x', ψ.unop.1 y') : EReal)) x) }
  invFun φ := Opposite.op ⟨φ.bwd, fun y' ↦ le_iInf fun x ↦ φ.payoff_le x y'⟩
  left_inv _ := Quiver.Hom.unop_inj (Subtype.ext (by ext y'; rfl))
  right_inv _ := EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl)

/-- Real-valued primal `ConvObj` associated to a pointwise bounded-above minmax problem on a
nonempty dual space. -/
noncomputable def MinmaxObj.realPrimal.{u, v} (M : MinmaxObj.{u, v}) [Nonempty M.dual]
    (hbdd : ∀ x : M.primal, BddAbove (Set.range fun y : M.dual ↦ M.problem.payoff (x, y))) :
    ConvObj.{u} where
  carrier := M.primal
  instConvex := M.instPrimal
  fn x := ⨆ y : M.dual, M.problem.payoff (x, y)
  convex_fn x₁ x₂ θ h0 h1 := by
    have hE := M.problem.isEConvexFn_primalVal x₁ x₂ θ h0 h1
      (fun h ↦ EReal.coe_ne_bot _
        ((M.problem.primalVal_eq_coe_of_bddAbove (hbdd x₁)).symm.trans h.1))
      (fun h ↦ EReal.coe_ne_top _
        ((M.problem.primalVal_eq_coe_of_bddAbove (hbdd x₁)).symm.trans h.1))
    rw [M.problem.primalVal_eq_coe_of_bddAbove (hbdd _),
      M.problem.primalVal_eq_coe_of_bddAbove (hbdd x₁),
      M.problem.primalVal_eq_coe_of_bddAbove (hbdd x₂)] at hE
    exact EReal.coe_le_coe_iff.mp (by simpa using hE)

/-- Real-valued adjunction isomorphism $\mathrm{Hom}_{\mathsf{Minmax}}(\iota(X, f), M) \simeq
\mathrm{Hom}_{\mathsf{Conv}}((X, f), M^+)$ when $M$ has nonempty dual space and finite primal
suprema (Proposition `efr-001S` (7)). -/
noncomputable def conv_minmax_homEquiv_of_bddAbove.{u, v} (X : ConvObj.{u}) (M : MinmaxObj.{u, v})
    [Nonempty M.dual]
    (hbdd : ∀ x : M.primal, BddAbove (Set.range fun y : M.dual ↦ M.problem.payoff (x, y))) :
    (convToMinmax.{u, v}.obj X ⟶ M) ≃ (X ⟶ M.realPrimal hbdd) where
  toFun φ := ⟨φ.fwd, fun x ↦ ciSup_le fun y ↦ φ.payoff_le x y⟩
  invFun ψ :=
    { fwd := ψ.1
      bwd := ConvexSpace.AffineMap.const (R := ℝ) (X := M.dual) (PUnit.unit : PUnit.{v + 1})
      payoff_le := fun x y ↦ (le_ciSup (hbdd (ψ.1 x)) y).trans (ψ.2 x) }
  left_inv _ := MinmaxHom.ext (by ext x; rfl) (by ext _; rfl)
  right_inv _ := Subtype.ext (by ext x; rfl)

/-- Real-valued dual `ConcObj` associated to a pointwise bounded-below minmax problem on a
nonempty primal space. -/
noncomputable def MinmaxObj.realDual.{u, v} (M : MinmaxObj.{u, v}) [Nonempty M.primal]
    (hbdd : ∀ y : M.dual, BddBelow (Set.range fun x : M.primal ↦ M.problem.payoff (x, y))) :
    ConcObj.{v} where
  carrier := M.dual
  instConvex := M.instDual
  fn y := ⨅ x : M.primal, M.problem.payoff (x, y)
  concave_fn := by
    rw [isConcaveFn_iff]
    intro y₁ y₂ θ h0 h1
    have hE := M.problem.isEConcaveFn_dualVal y₁ y₂ θ h0 h1
      (fun h ↦ EReal.coe_ne_bot _ <| by
        have h1' : -M.problem.dualVal y₁ = ⊥ := h.1
        rwa [M.problem.dualVal_eq_coe_of_bddBelow (hbdd y₁), ← EReal.coe_neg] at h1')
      (fun h ↦ EReal.coe_ne_top _ <| by
        have h1' : -M.problem.dualVal y₁ = ⊤ := h.1
        rwa [M.problem.dualVal_eq_coe_of_bddBelow (hbdd y₁), ← EReal.coe_neg] at h1')
    change -M.problem.dualVal _ ≤
        (θ : EReal) * (-M.problem.dualVal y₁) +
          ((1 - θ : ℝ) : EReal) * (-M.problem.dualVal y₂) at hE
    rw [M.problem.dualVal_eq_coe_of_bddBelow (hbdd _),
      M.problem.dualVal_eq_coe_of_bddBelow (hbdd y₁),
      M.problem.dualVal_eq_coe_of_bddBelow (hbdd y₂)] at hE
    simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add] at hE
    have hE' := EReal.coe_le_coe_iff.mp hE
    linarith

/-- Real-valued adjunction isomorphism $\mathrm{Hom}_{\mathsf{Conc}^{\mathrm{op}}}(M^-, Y) \simeq
\mathrm{Hom}_{\mathsf{Minmax}}(M, \iota(Y))$ when $M$ has nonempty primal space and finite dual
infima (Proposition `efr-001S` (7)). -/
noncomputable def concOp_minmax_homEquiv_of_bddBelow.{u, v} (M : MinmaxObj.{u, v})
    (Y : ConcObj.{v}ᵒᵖ) [Nonempty M.primal]
    (hbdd : ∀ y : M.dual, BddBelow (Set.range fun x : M.primal ↦ M.problem.payoff (x, y))) :
    (Opposite.op (M.realDual hbdd) ⟶ Y) ≃ (M ⟶ concOpToMinmax.{u, v}.obj Y) where
  toFun ψ :=
    { fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := M.primal) (PUnit.unit : PUnit.{u + 1})
      bwd := ψ.unop.1
      payoff_le := fun x y' ↦ (ψ.unop.2 y').trans (ciInf_le (hbdd (ψ.unop.1 y')) x) }
  invFun φ := Opposite.op ⟨φ.bwd, fun y' ↦ le_ciInf fun x ↦ φ.payoff_le x y'⟩
  left_inv _ := Quiver.Hom.unop_inj (Subtype.ext (by ext y'; rfl))
  right_inv _ := MinmaxHom.ext (by ext _; rfl) (by ext y; rfl)

private lemma ereal_coe_mul_le_mul_local {c : ℝ} (hc : 0 ≤ c) {a b : EReal} (hab : a ≤ b) :
    (c : EReal) * a ≤ (c : EReal) * b := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  rcases eq_or_ne a ⊥ with rfl | hna
  · rw [EReal.coe_mul_bot_of_pos hcpos]; exact bot_le
  rcases eq_or_ne b ⊤ with rfl | hnb
  · rw [EReal.coe_mul_top_of_pos hcpos]; exact le_top
  have hna' : a ≠ ⊤ := fun h ↦ hnb (top_le_iff.mp (h ▸ hab))
  have hnb' : b ≠ ⊥ := fun h ↦ hna (le_bot_iff.mp (h ▸ hab))
  lift a to ℝ using ⟨hna', hna⟩
  lift b to ℝ using ⟨hnb, hnb'⟩
  exact_mod_cast mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hc

private lemma ereal_coe_mul_ne_bot_local {c : ℝ} (hc : 0 ≤ c) {a : EReal} (ha : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊥ := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  intro hbot
  rcases (EReal.mul_eq_bot _ _).mp hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd h1 (EReal.coe_ne_bot _)
  · exact absurd h2 ha
  · exact absurd h1 (EReal.coe_ne_top _)
  · exact (EReal.coe_pos.mpr hcpos).asymm h1

lemma isEConvexFn_iSup_uncond {ι : Sort*} {Z : Type*} [ConvexSpace ℝ Z]
    {f : ι → Z → EReal} (hf : ∀ i, IsEConvexFn (f i)) :
    IsEConvexFn (fun z ↦ ⨆ i, f i z) := by
  intro z₁ z₂ θ h0 h1 hne1 hne2
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hz : convexCombPair (0 : ℝ) (1 - 0) h0 (sub_nonneg.mpr h1) (add_sub_cancel 0 1) z₁ z₂ =
        z₂ := by
      have hduple : StdSimplex.duple z₁ z₂ h0 (sub_nonneg.mpr h1) (add_sub_cancel 0 1) =
          StdSimplex.single z₂ := by
        ext x; simp
      rw [convexCombPair, hduple, sConvexComb_single]
    rw [hz]
    simp
  by_cases hθ1 : θ = 1
  · subst hθ1
    have hz : convexCombPair (1 : ℝ) (1 - 1) h0 (sub_nonneg.mpr h1) (add_sub_cancel 1 1) z₁ z₂ =
        z₁ := by
      have hduple : StdSimplex.duple z₁ z₂ h0 (sub_nonneg.mpr h1) (add_sub_cancel 1 1) =
          StdSimplex.single z₁ := by
        ext x; simp
      rw [convexCombPair, hduple, sConvexComb_single]
    rw [hz]
    simp
  have hθpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
  have h1θpos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
  refine iSup_le fun i ↦ ?_
  by_cases h12 : f i z₁ = ⊥ ∧ f i z₂ = ⊤
  · have hsup2 : (⨆ j, f j z₂) = ⊤ := top_le_iff.mp (h12.2 ▸ le_iSup (fun j ↦ f j z₂) i)
    have hnb1 : (⨆ j, f j z₁) ≠ ⊥ := fun hbot ↦ hne1 ⟨hbot, hsup2⟩
    have hm1 : (θ : EReal) * (⨆ j, f j z₁) ≠ ⊥ := ereal_coe_mul_ne_bot_local h0 hnb1
    have hm2 : ((1 - θ : ℝ) : EReal) * (⨆ j, f j z₂) = ⊤ := by
      rw [hsup2]; exact EReal.coe_mul_top_of_pos h1θpos
    rw [hm2, EReal.add_top_of_ne_bot hm1]
    exact le_top
  by_cases h21 : f i z₁ = ⊤ ∧ f i z₂ = ⊥
  · have hsup1 : (⨆ j, f j z₁) = ⊤ := top_le_iff.mp (h21.1 ▸ le_iSup (fun j ↦ f j z₁) i)
    have hnb2 : (⨆ j, f j z₂) ≠ ⊥ := fun hbot ↦ hne2 ⟨hsup1, hbot⟩
    have hm2 : ((1 - θ : ℝ) : EReal) * (⨆ j, f j z₂) ≠ ⊥ :=
      ereal_coe_mul_ne_bot_local (sub_nonneg.mpr h1) hnb2
    have hm1 : (θ : EReal) * (⨆ j, f j z₁) = ⊤ := by
      rw [hsup1]; exact EReal.coe_mul_top_of_pos hθpos
    rw [hm1, EReal.top_add_of_ne_bot hm2]
    exact le_top
  refine (hf i z₁ z₂ θ h0 h1 h12 h21).trans (add_le_add ?_ ?_)
  · exact ereal_coe_mul_le_mul_local h0 (le_iSup (fun j ↦ f j z₁) i)
  · exact ereal_coe_mul_le_mul_local (sub_nonneg.mpr h1) (le_iSup (fun j ↦ f j z₂) i)

lemma isEConcaveFn_iInf_uncond {ι : Sort*} {Z : Type*} [ConvexSpace ℝ Z]
    {f : ι → Z → EReal} (hf : ∀ i, IsEConcaveFn (f i)) :
    IsEConcaveFn (fun z ↦ ⨅ i, f i z) := by
  have heq : (-(fun z ↦ ⨆ i, (-f i) z)) = (fun z ↦ ⨅ i, f i z) := by
    ext z
    dsimp only [Pi.neg_apply]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun i ↦ EReal.neg_le_neg_iff.mp ?_
      rw [neg_neg]
      exact le_iSup (fun j ↦ -f j z) i
    · refine EReal.neg_le_neg_iff.mp ?_
      rw [neg_neg]
      exact iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le (fun j ↦ f j z) i)
  rw [← heq]
  exact (isEConvexFn_iSup_uncond fun i ↦ (hf i).neg).neg

lemma ereal_neg_iInf_neg {ι : Sort*} (f : ι → EReal) :
    -(⨅ i, -f i) = ⨆ i, f i := by
  refine le_antisymm ?_ ?_
  · refine EReal.neg_le_neg_iff.mp ?_
    rw [neg_neg]
    exact le_iInf fun i ↦ EReal.neg_le_neg_iff.mpr (le_iSup f i)
  · refine iSup_le fun i ↦ EReal.neg_le_neg_iff.mp ?_
    rw [neg_neg]
    exact iInf_le (fun j ↦ -f j) i

/-- Primal supremum functor $(-)^+ : \overline{\mathsf{Minmax}} \to \overline{\mathsf{Conv}}$
sending $(X, Y, L) \mapsto (X, x \mapsto \sup_y L(x, y))$ (Proposition `efr-001S` (1) /
Remark `efr-002Q`). -/
@[simps]
noncomputable def eminmaxPrimal.{u, v} : EMinmaxObj.{u, v} ⥤ EConvObj.{u} where
  obj M :=
    { carrier := M.primal
      instConvex := M.instPrimal
      fn := fun x ↦ ⨆ y : M.dual, M.problem.payoff (x, y)
      convex_fn := isEConvexFn_iSup_uncond (fun y ↦ M.problem.convex_left y) }
  map {M N} f :=
    ⟨f.fwd, fun x ↦ iSup_le fun y' ↦
      (f.payoff_le x y').trans
        (le_iSup (fun y : M.dual ↦ M.problem.payoff (x, y)) (f.bwd y'))⟩

/-- Dual infimum functor $(-)^- : \overline{\mathsf{Minmax}} \to
\overline{\mathsf{Conc}}^{\mathrm{op}}$ sending $(X, Y, L) \mapsto (Y, y \mapsto \inf_x L(x, y))$
(Proposition `efr-001S` (2) / Remark `efr-002Q`). -/
@[simps]
noncomputable def eminmaxDual.{u, v} : EMinmaxObj.{u, v} ⥤ EConcObj.{v}ᵒᵖ where
  obj M := Opposite.op
    { carrier := M.dual
      instConvex := M.instDual
      fn := fun y ↦ ⨅ x : M.primal, M.problem.payoff (x, y)
      concave_fn := isEConcaveFn_iInf_uncond (fun x ↦ M.problem.concave_right x) }
  map {M N} f := Opposite.op
    ⟨f.bwd, fun y' ↦ le_iInf fun x ↦
      (iInf_le (fun x' : N.primal ↦ N.problem.payoff (x', y')) (f.fwd x)).trans
        (f.payoff_le x y')⟩

/-- Categorical adjunction $\overline{\mathsf{Conv}} \hookrightarrow \overline{\mathsf{Minmax}}
\dashv (-)^+$ (Proposition `efr-001S` (7) / Remark `efr-002Q`). -/
noncomputable def econvEMinmaxAdj.{u, v} :
    econvToEMinmax.{u, v} ⊣ eminmaxPrimal.{u, v} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X M ↦
        { toFun := fun φ ↦ ⟨φ.fwd, fun x ↦ iSup_le fun y' ↦ φ.payoff_le x y'⟩
          invFun := fun ψ ↦
            { fwd := ψ.1
              bwd := ConvexSpace.AffineMap.const (R := ℝ) (X := M.dual)
                (PUnit.unit : PUnit.{v + 1})
              payoff_le := fun x y' ↦
                (le_iSup (fun y : M.dual ↦ M.problem.payoff (ψ.1 x, y)) y').trans (ψ.2 x) }
          left_inv := fun _ ↦ EMinmaxHom.ext (by ext x; rfl) (by ext _; rfl)
          right_inv := fun _ ↦ Subtype.ext (by ext x; rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦
        EMinmaxHom.ext (by ext x; rfl) (by ext _; rfl)
      homEquiv_naturality_right := fun _ _ ↦ Subtype.ext (by ext x; rfl) }

/-- Categorical adjunction $(-)^- \dashv \overline{\mathsf{Conc}}^{\mathrm{op}} \hookrightarrow
\overline{\mathsf{Minmax}}$ (Proposition `efr-001S` (7) / Remark `efr-002Q`). -/
noncomputable def eminmaxDualEconcOpAdj.{u, v} :
    eminmaxDual.{u, v} ⊣ econcOpToEMinmax.{u, v} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M Y ↦
        { toFun := fun ψ ↦
            { fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := M.primal)
                (PUnit.unit : PUnit.{u + 1})
              bwd := ψ.unop.1
              payoff_le := fun x y' ↦
                (ψ.unop.2 y').trans
                  (iInf_le (fun x' : M.primal ↦ M.problem.payoff (x', ψ.unop.1 y')) x) }
          invFun := fun φ ↦ Opposite.op ⟨φ.bwd, fun y' ↦ le_iInf fun x ↦ φ.payoff_le x y'⟩
          left_inv := fun _ ↦ Quiver.Hom.unop_inj (Subtype.ext (by ext y'; rfl))
          right_inv := fun _ ↦ EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦
        Quiver.Hom.unop_inj (Subtype.ext (by ext y; rfl))
      homEquiv_naturality_right := fun _ _ ↦ EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl) }

/-- Natural isomorphism $(-)^- \cong (((-)^*)^+)^*$ into $\overline{\mathsf{EMinmax}}$
(Proposition `efr-001S` (8) / Remark `efr-002Q`). -/
noncomputable def econcOpToEMinmax_eminmaxDual_natIso.{u, v, w} :
    eminmaxDual.{u, v} ⋙ econcOpToEMinmax.{w, v} ≅
      eminmaxDualFunctor.{u, v}.rightOp ⋙ eminmaxPrimal.{v, u}.op ⋙
        econvToEMinmax.{v, w}.op ⋙ eminmaxDualFunctor.{v, w} :=
  NatIso.ofComponents
    (fun M ↦
      { hom :=
          { fwd := ConvexSpace.AffineMap.id PUnit.{w + 1}
            bwd := ConvexSpace.AffineMap.id M.dual
            payoff_le := fun _ y ↦ le_of_eq <| by
              change -(⨆ x : M.primal, -M.problem.payoff (x, y)) =
                ⨅ x : M.primal, M.problem.payoff (x, y)
              have h := ereal_neg_iInf_neg (fun x : M.primal ↦ -M.problem.payoff (x, y))
              simp only [neg_neg] at h
              rw [← h, neg_neg] }
        inv :=
          { fwd := ConvexSpace.AffineMap.id PUnit.{w + 1}
            bwd := ConvexSpace.AffineMap.id M.dual
            payoff_le := fun _ y ↦ le_of_eq <| by
              change ⨅ x : M.primal, M.problem.payoff (x, y) =
                -(⨆ x : M.primal, -M.problem.payoff (x, y))
              have h := ereal_neg_iInf_neg (fun x : M.primal ↦ -M.problem.payoff (x, y))
              simp only [neg_neg] at h
              rw [← h, neg_neg] }
        hom_inv_id := EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl)
        inv_hom_id := EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl) })
    (fun _ ↦ EMinmaxHom.ext (by ext _; rfl) (by ext y; rfl))

end ConvConcAdjunctions

section EMinmaxBifibration

/-- Extended-real pushforward (coCartesian forwards lift) along an affine map $\phi : X \to Y$,
defined unconditionally by $y, a \mapsto \inf_{\phi(x) = y} L(x, a)$ when $L$ avoids $\bot$
(Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
noncomputable def EMinmaxProblem.pushForwards {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L : EMinmaxProblem X A)
    (hnbot : ∀ x a, L.payoff (x, a) ≠ ⊥) : EMinmaxProblem Y A where
  payoff p := ⨅ x : {x : X // φ x = p.1}, L.payoff (x.1, p.2)
  convex_left a := by
    obtain ⟨hdom, hconv⟩ := (isEConvexFn_iff_isConvexFn_subtype (fun x ↦ L.payoff (x, a))
      (fun x ↦ hnbot x a)).mp (L.convex_left a)
    let D : Set X := {x : X | L.payoff (x, a) ≠ ⊤}
    let _ : ConvexSpace ℝ D := ConvexSpace.subtype D hdom
    let Gr : Set (Y × X) := {p : Y × X | p.1 = φ p.2 ∧ L.payoff (p.2, a) ≠ ⊤}
    have hGr : IsConvexSet ℝ Gr :=
      IsConvexSet.of_convexCombPair_mem fun s t hs ht hst p hp q hq ↦ by
        refine ⟨?_, ?_⟩
        · change (convexCombPair s t hs ht hst p q).1 =
            φ (convexCombPair s t hs ht hst p q).2
          rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair,
            φ.isAffineMap.map_convexCombPair, hp.1, hq.1]
        · have hmem := hdom.convexCombPair_mem hp.2 hq.2 hs ht hst
          simpa [Prod.snd_convexCombPair] using hmem
    let _ : ConvexSpace ℝ Gr := ConvexSpace.subtype Gr hGr
    let proj : Gr → D := fun p ↦ ⟨p.1.2, p.2.2⟩
    have hproj : IsAffineMap ℝ proj := by
      refine ⟨fun w ↦ Subtype.ext ?_⟩
      have hvD := (isAffineMap_subtypeVal D hdom).map_sConvexComb (w.map proj)
      have hvG := (isAffineMap_subtypeVal Gr hGr).map_sConvexComb w
      have hsnd := Prod.isAffineMap_snd.map_sConvexComb (w.map Subtype.val)
      change (Subtype.val w.sConvexComb).2 = Subtype.val (w.map proj).sConvexComb
      rw [hvD, hvG, hsnd, ← StdSimplex.map_comp, ← StdSimplex.map_comp]
      rfl
    have hfib := isEConvexFn_iInf_fiber hGr (hconv.comp_affine hproj)
    have heq : (fun y : Y ↦ ⨅ x : {x : X // φ x = y}, L.payoff (x.1, a)) =
        fun y : Y ↦ ⨅ p : {x : X // (y, x) ∈ Gr},
          ((L.payoff (p.1, a)).toReal : EReal) := by
      ext y
      refine le_antisymm ?_ ?_
      · refine le_iInf fun ⟨x, hx⟩ ↦ ?_
        refine (iInf_le (fun q : {x' : X // φ x' = y} ↦ L.payoff (q.1, a))
          ⟨x, hx.1.symm⟩).trans (le_of_eq ?_)
        exact (EReal.coe_toReal hx.2 (hnbot x a)).symm
      · refine le_iInf fun ⟨x, hx⟩ ↦ ?_
        by_cases htop : L.payoff (x, a) = ⊤
        · rw [htop]; exact le_top
        · refine (iInf_le (fun q : {x' : X // (y, x') ∈ Gr} ↦
            ((L.payoff (q.1, a)).toReal : EReal)) ⟨x, ⟨hx.symm, htop⟩⟩).trans (le_of_eq ?_)
          exact EReal.coe_toReal htop (hnbot x a)
    rw [heq]
    exact hfib
  concave_right y := isEConcaveFn_iInf_uncond fun (x : {x : X // φ x = y}) ↦ L.concave_right x.1

@[simp]
lemma EMinmaxProblem.pushForwards_payoff {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L : EMinmaxProblem X A)
    (hnbot : ∀ x a, L.payoff (x, a) ≠ ⊥) (p : Y × A) :
    (L.pushForwards φ hnbot).payoff p = ⨅ x : {x : X // φ x = p.1}, L.payoff (x.1, p.2) := rfl

/-- Canonical coCartesian forwards lift morphism $(\phi, \mathrm{id}_A) : L \to \phi_! L$ for
`EMinmaxProblem` (Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
@[simps]
noncomputable def EMinmaxProblem.pushForwardsHom {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : EMinmaxProblem X A) (hnbot : ∀ x a, L.payoff (x, a) ≠ ⊥) :
    EMinmaxHom L (L.pushForwards φ hnbot) where
  fwd := φ
  bwd := ConvexSpace.AffineMap.id A
  payoff_le x a := by
    rw [EMinmaxProblem.pushForwards_payoff]
    exact iInf_le (fun x' : {x' : X // φ x' = φ x} ↦ L.payoff (x'.1, a)) ⟨x, rfl⟩

/-- Unconditional coCartesian universal property of `EMinmaxProblem.pushForwardsHom`
(Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCoCartesian_forwards {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : EMinmaxProblem X A) (hnbot : ∀ x a, L.payoff (x, a) ≠ ⊥) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : EMinmaxProblem Z B} (ψ : EMinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ Y Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp φ = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : EMinmaxHom (L.pushForwards φ hnbot) K, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z B _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun y b ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  rw [EMinmaxProblem.pushForwards_payoff]
  refine le_iInf fun ⟨x, hx⟩ ↦ ?_
  have h1 := DFunLike.congr_fun hfwd x
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  have hx' : φ x = y := hx
  change K.payoff (h y, b) ≤ L.payoff (x, g b)
  rw [← hx', h1, hbwd]
  exact ψ.payoff_le x b

/-- Extended-real pullback (Cartesian backwards lift) along an affine map $\phi : A \to B$,
defined unconditionally by $x, b \mapsto \sup_{\phi(a) = b} L(x, a)$ when $L$ avoids $\top$
(Proposition `efr-0023` (3) / Remark `efr-002Q`). -/
noncomputable def EMinmaxProblem.pullBackwards {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B) (L : EMinmaxProblem X A)
    (hntop : ∀ x a, L.payoff (x, a) ≠ ⊤) : EMinmaxProblem X B where
  payoff p := ⨆ a : {a : A // φ a = p.2}, L.payoff (p.1, a.1)
  convex_left b := by
    have hnbot : ∀ a x, L.flipDual.payoff (a, x) ≠ ⊥ := fun a x ↦ by
      rw [EMinmaxProblem.flipDual_payoff]
      simp [EReal.neg_eq_bot_iff, hntop x a]
    let P := (L.flipDual.pushForwards φ hnbot).flipDual
    have hfn : (fun x ↦ ⨆ a : {a : A // φ a = b}, L.payoff (x, a.1)) =
        fun x ↦ P.payoff (x, b) := by
      ext x
      dsimp only [P]
      rw [EMinmaxProblem.flipDual_payoff, EMinmaxProblem.pushForwards_payoff]
      simp only [EMinmaxProblem.flipDual_payoff]
      exact (ereal_neg_iInf_neg (fun a : {a : A // φ a = b} ↦ L.payoff (x, a.1))).symm
    rw [hfn]
    exact P.convex_left b
  concave_right x := by
    have hnbot : ∀ a x', L.flipDual.payoff (a, x') ≠ ⊥ := fun a x' ↦ by
      rw [EMinmaxProblem.flipDual_payoff]
      simp [EReal.neg_eq_bot_iff, hntop x' a]
    let P := (L.flipDual.pushForwards φ hnbot).flipDual
    have hfn : (fun b ↦ ⨆ a : {a : A // φ a = b}, L.payoff (x, a.1)) =
        fun b ↦ P.payoff (x, b) := by
      ext b
      dsimp only [P]
      rw [EMinmaxProblem.flipDual_payoff, EMinmaxProblem.pushForwards_payoff]
      simp only [EMinmaxProblem.flipDual_payoff]
      exact (ereal_neg_iInf_neg (fun a : {a : A // φ a = b} ↦ L.payoff (x, a.1))).symm
    rw [hfn]
    exact P.concave_right x

@[simp]
lemma EMinmaxProblem.pullBackwards_payoff {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B) (L : EMinmaxProblem X A)
    (hntop : ∀ x a, L.payoff (x, a) ≠ ⊤) (p : X × B) :
    (L.pullBackwards φ hntop).payoff p = ⨆ a : {a : A // φ a = p.2}, L.payoff (p.1, a.1) := rfl

/-- Canonical Cartesian backwards lift morphism $(\mathrm{id}_X, \phi) : \phi^* L \to L$ for
`EMinmaxProblem` (Proposition `efr-0023` (3) / Remark `efr-002Q`). -/
@[simps]
noncomputable def EMinmaxProblem.pullBackwardsHom {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B)
    (L : EMinmaxProblem X A) (hntop : ∀ x a, L.payoff (x, a) ≠ ⊤) :
    EMinmaxHom (L.pullBackwards φ hntop) L where
  fwd := ConvexSpace.AffineMap.id X
  bwd := φ
  payoff_le x a := by
    rw [EMinmaxProblem.pullBackwards_payoff]
    exact le_iSup (fun a' : {a' : A // φ a' = φ a} ↦ L.payoff (x, a'.1)) ⟨a, rfl⟩

/-- Unconditional Cartesian universal property of `EMinmaxProblem.pullBackwardsHom`
(Proposition `efr-0023` (3) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCartesian_backwards {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B)
    (L : EMinmaxProblem X A) (hntop : ∀ x a, L.payoff (x, a) ≠ ⊤) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : EMinmaxProblem Z C} (ψ : EMinmaxHom K L)
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ B C),
      h = ψ.fwd → g.comp φ = ψ.bwd →
      ∃! ψ' : EMinmaxHom K (L.pullBackwards φ hntop), ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z C _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun z b ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  rw [EMinmaxProblem.pullBackwards_payoff]
  refine iSup_le fun ⟨a, ha⟩ ↦ ?_
  have h1 := DFunLike.congr_fun hbwd a
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  have ha' : φ a = b := ha
  change L.payoff (h z, a) ≤ K.payoff (z, g b)
  rw [hfwd, ← ha', h1]
  exact ψ.payoff_le z a

private lemma ereal_coe_mul_add_coe_mul_local (θ a b : ℝ) :
    (θ : EReal) * (a : EReal) + ((1 - θ : ℝ) : EReal) * (b : EReal) =
      ((θ * a + (1 - θ) * b : ℝ) : EReal) := by
  norm_cast

private lemma ereal_le_mul_add_mul_of_forall_lt_local {a b c : EReal} {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) (hna : a ≠ ⊤) (hnb : b ≠ ⊤)
    (h : ∀ (ra rb : ℝ), a < (ra : EReal) → b < (rb : EReal) →
      c ≤ ((θ * ra + (1 - θ) * rb : ℝ) : EReal)) :
    c ≤ (θ : EReal) * a + ((1 - θ : ℝ) : EReal) * b := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr h1
  by_cases hba : a = ⊥
  · have hmul : (θ : EReal) * a = ⊥ := by rw [hba]; exact EReal.coe_mul_bot_of_pos h0
    rw [hmul, EReal.bot_add]
    refine EReal.le_of_forall_lt_iff_le.mp fun r _ ↦ ?_
    by_cases hbb : b = ⊥
    · have h2' := h ((r - 1) / (2 * θ)) ((r - 1) / (2 * (1 - θ)))
        (by rw [hba]; exact EReal.bot_lt_coe _) (by rw [hbb]; exact EReal.bot_lt_coe _)
      have hcalc1 : θ * ((r - 1) / (2 * θ)) = (r - 1) / 2 := by
        calc
          θ * ((r - 1) / (2 * θ)) = (θ * (r - 1)) / (θ * 2) := by ring
          _ = (r - 1) / 2 := mul_div_mul_left _ _ h0.ne'
      have hcalc2 : (1 - θ) * ((r - 1) / (2 * (1 - θ))) = (r - 1) / 2 := by
        calc
          (1 - θ) * ((r - 1) / (2 * (1 - θ))) = ((1 - θ) * (r - 1)) / ((1 - θ) * 2) := by ring
          _ = (r - 1) / 2 := mul_div_mul_left _ _ h1θ.ne'
      have hcalc : θ * ((r - 1) / (2 * θ)) + (1 - θ) * ((r - 1) / (2 * (1 - θ))) ≤ r := by
        rw [hcalc1, hcalc2]; linarith
      exact h2'.trans (by exact_mod_cast hcalc)
    · lift b to ℝ using ⟨hnb, hbb⟩
      have h'' := h ((r - (1 - θ) * (b + 1)) / θ) (b + 1)
        (by rw [hba]; exact EReal.bot_lt_coe _) (by exact_mod_cast lt_add_one b)
      have hcalc'' : θ * ((r - (1 - θ) * (b + 1)) / θ) + (1 - θ) * (b + 1) ≤ r := by
        have : θ * ((r - (1 - θ) * (b + 1)) / θ) = r - (1 - θ) * (b + 1) :=
          mul_div_cancel₀ _ h0.ne'
        linarith
      exact h''.trans (by exact_mod_cast hcalc'')
  · lift a to ℝ using ⟨hna, hba⟩
    by_cases hbb : b = ⊥
    · have hmul : ((1 - θ : ℝ) : EReal) * b = ⊥ := by
        rw [hbb]; exact EReal.coe_mul_bot_of_pos h1θ
      rw [hmul, EReal.add_bot]
      refine EReal.le_of_forall_lt_iff_le.mp fun r _ ↦ ?_
      have h'' := h (a + 1) ((r - θ * (a + 1)) / (1 - θ))
        (by exact_mod_cast lt_add_one a) (by rw [hbb]; exact EReal.bot_lt_coe _)
      have hcalc'' : θ * (a + 1) + (1 - θ) * ((r - θ * (a + 1)) / (1 - θ)) ≤ r := by
        have : (1 - θ) * ((r - θ * (a + 1)) / (1 - θ)) = r - θ * (a + 1) :=
          mul_div_cancel₀ _ h1θ.ne'
        linarith
      exact h''.trans (by exact_mod_cast hcalc'')
    · lift b to ℝ using ⟨hnb, hbb⟩
      rw [ereal_coe_mul_add_coe_mul_local]
      refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
      have hr' : θ * a + (1 - θ) * b < r := by exact_mod_cast hr
      let ε := (r - (θ * a + (1 - θ) * b)) / 2
      have hε : 0 < ε := half_pos (by linarith)
      have h' := h (a + ε) (b + ε) (by exact_mod_cast lt_add_of_pos_right a hε)
        (by exact_mod_cast lt_add_of_pos_right b hε)
      have hcalc : θ * (a + ε) + (1 - θ) * (b + ε) ≤ r := by
        dsimp [ε]; linarith
      exact h'.trans (by exact_mod_cast hcalc)

/-- Infimum of an arbitrary extended-real convex function over fibers of a convex subset
`A ⊆ X × Y` is extended-real convex (Lemma `efr-002A` / Remark `efr-002Q`). -/
theorem isEConvexFn_iInf_fiber_ereal {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {A : Set (X × Y)} (hA : IsConvexSet ℝ A)
    {f : A → EReal} (hf : @IsEConvexFn A (ConvexSpace.subtype A hA) f) :
    IsEConvexFn (fun x ↦ ⨅ (p : {y : Y // (x, y) ∈ A}), f ⟨(x, p.1), p.2⟩) := by
  intro x x' θ h0 h1 hne1 hne2
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hduple : StdSimplex.duple x x' (le_refl (0 : ℝ)) zero_le_one (zero_add 1) =
        StdSimplex.single x' := by
      ext y; simp
    have hx0 : convexCombPair (0 : ℝ) 1 (le_refl 0) zero_le_one (zero_add 1) x x' = x' := by
      rw [convexCombPair, hduple, sConvexComb_single]
    simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add]
    refine le_iInf fun p ↦ iInf_le_of_le ⟨p.1, by simp [sub_zero, hx0, p.2]⟩ ?_
    simp [hx0]
  by_cases hθ1 : θ = 1
  · subst hθ1
    have hduple : StdSimplex.duple x x' zero_le_one (le_refl (0 : ℝ)) (add_zero 1) =
        StdSimplex.single x := by
      ext y; simp
    have hx1 : convexCombPair (1 : ℝ) 0 zero_le_one (le_refl 0) (add_zero 1) x x' = x := by
      rw [convexCombPair, hduple, sConvexComb_single]
    simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero]
    refine le_iInf fun p ↦ iInf_le_of_le ⟨p.1, by simp [sub_self, hx1, p.2]⟩ ?_
    simp [hx1]
  have hθ_pos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
  have hθ_lt1 : θ < 1 := lt_of_le_of_ne h1 hθ1
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  let gx := ⨅ (p : {y : Y // (x, y) ∈ A}), f ⟨(x, p.1), p.2⟩
  let gx' := ⨅ (p : {y : Y // (x', y) ∈ A}), f ⟨(x', p.1), p.2⟩
  change _ ≤ (θ : EReal) * gx + ((1 - θ : ℝ) : EReal) * gx'
  by_cases htop : gx = ⊤ ∨ gx' = ⊤
  · rcases htop with htx | htx'
    · have hnb : gx' ≠ ⊥ := fun hbx' ↦ hne2 ⟨htx, hbx'⟩
      have hmul2 : ((1 - θ : ℝ) : EReal) * gx' ≠ ⊥ :=
        ereal_coe_mul_ne_bot_local (sub_nonneg.mpr h1) hnb
      have hmul1 : (θ : EReal) * gx = ⊤ := by rw [htx]; exact EReal.coe_mul_top_of_pos hθ_pos
      rw [hmul1, EReal.top_add_of_ne_bot hmul2]
      exact le_top
    · have hnb : gx ≠ ⊥ := fun hbx ↦ hne1 ⟨hbx, htx'⟩
      have hmul1 : (θ : EReal) * gx ≠ ⊥ := ereal_coe_mul_ne_bot_local h0 hnb
      have hmul2 : ((1 - θ : ℝ) : EReal) * gx' = ⊤ := by
        rw [htx']; exact EReal.coe_mul_top_of_pos h1θ_pos
      rw [hmul2, EReal.add_top_of_ne_bot hmul1]
      exact le_top
  · push Not at htop
    refine ereal_le_mul_add_mul_of_forall_lt_local hθ_pos hθ_lt1 htop.1 htop.2
      fun ra rb hra hrb ↦ ?_
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp hra
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp hrb
    have hptop : f ⟨(x, p.1), p.2⟩ ≠ ⊤ := ne_of_lt (hp.trans (EReal.coe_lt_top ra))
    have hqtop : f ⟨(x', q.1), q.2⟩ ≠ ⊤ := ne_of_lt (hq.trans (EReal.coe_lt_top rb))
    have hmem : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x',
        convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p.1 q.1) ∈ A := by
      have hpair := hA.convexCombPair_mem p.2 q.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
      have heq : convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          (x, p.1) (x', q.1) =
          (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x',
            convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p.1 q.1) := by
        ext <;> simp
      rwa [heq] at hpair
    let r : {y : Y // (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
        (add_sub_cancel θ 1) x x', y) ∈ A} := ⟨_, hmem⟩
    refine (iInf_le _ r).trans ?_
    let instA : ConvexSpace ℝ A := ConvexSpace.subtype A hA
    have hcomb_eq : (⟨(convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) x x', r.1), r.2⟩ : A) =
        @convexCombPair ℝ A _ _ _ instA θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          (⟨(x, p.1), p.2⟩ : A) (⟨(x', q.1), q.2⟩ : A) := by
      apply Subtype.ext
      apply Prod.ext <;> simp [r]
    rw [hcomb_eq]
    have hconv := hf ⟨(x, p.1), p.2⟩ ⟨(x', q.1), q.2⟩ θ h0 h1
      (fun h ↦ hqtop h.2) (fun h ↦ hptop h.1)
    refine hconv.trans ?_
    rw [← ereal_coe_mul_add_coe_mul_local]
    exact add_le_add
      (ereal_coe_mul_le_mul_local h0 hp.le)
      (ereal_coe_mul_le_mul_local (sub_nonneg.mpr h1) hq.le)

/-- Extended-real pushforward (coCartesian forwards lift) along an affine map $\phi : X \to Y$,
defined unconditionally by $y, a \mapsto \inf_{\phi(x) = y} L(x, a)$ without boundedness
assumptions (Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
noncomputable def EMinmaxProblem.pushForwardsUncond {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : EMinmaxProblem X A) : EMinmaxProblem Y A where
  payoff p := ⨅ x : {x : X // φ x = p.1}, L.payoff (x.1, p.2)
  convex_left a := by
    let Gr : Set (Y × X) := {p : Y × X | p.1 = φ p.2}
    have hGr : IsConvexSet ℝ Gr :=
      IsConvexSet.of_convexCombPair_mem fun s t hs ht hst p hp q hq ↦ by
        change (convexCombPair s t hs ht hst p q).1 = φ (convexCombPair s t hs ht hst p q).2
        rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair,
          φ.isAffineMap.map_convexCombPair, hp, hq]
    let _ : ConvexSpace ℝ Gr := ConvexSpace.subtype Gr hGr
    let proj : Gr → X := fun p ↦ p.1.2
    have hproj : IsAffineMap ℝ proj :=
      Prod.isAffineMap_snd.comp (isAffineMap_subtypeVal Gr hGr)
    have hfib := isEConvexFn_iInf_fiber_ereal hGr ((L.convex_left a).comp_affine hproj)
    have heq : (fun y : Y ↦ ⨅ x : {x : X // φ x = y}, L.payoff (x.1, a)) =
        fun y : Y ↦ ⨅ p : {x : X // (y, x) ∈ Gr}, L.payoff (p.1, a) := by
      ext y
      exact le_antisymm
        (le_iInf fun p ↦ iInf_le (fun q : {x : X // φ x = y} ↦ L.payoff (q.1, a))
          ⟨p.1, p.2.symm⟩)
        (le_iInf fun q ↦ iInf_le (fun p : {x : X // (y, x) ∈ Gr} ↦ L.payoff (p.1, a))
          ⟨q.1, q.2.symm⟩)
    rw [heq]
    exact hfib
  concave_right y := isEConcaveFn_iInf_uncond fun (x : {x : X // φ x = y}) ↦ L.concave_right x.1

@[simp]
lemma EMinmaxProblem.pushForwardsUncond_payoff {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L : EMinmaxProblem X A) (p : Y × A) :
    (L.pushForwardsUncond φ).payoff p = ⨅ x : {x : X // φ x = p.1}, L.payoff (x.1, p.2) := rfl

/-- Canonical coCartesian forwards lift morphism $(\phi, \mathrm{id}_A) : L \to \phi_! L$ for
unconditional `EMinmaxProblem` pushforwards (Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
@[simps]
noncomputable def EMinmaxProblem.pushForwardsUncondHom {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : EMinmaxProblem X A) :
    EMinmaxHom L (L.pushForwardsUncond φ) where
  fwd := φ
  bwd := ConvexSpace.AffineMap.id A
  payoff_le x a := by
    rw [EMinmaxProblem.pushForwardsUncond_payoff]
    exact iInf_le (fun x' : {x' : X // φ x' = φ x} ↦ L.payoff (x'.1, a)) ⟨x, rfl⟩

/-- CoCartesian universal property of `EMinmaxProblem.pushForwardsUncondHom` without
boundedness assumptions (Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCoCartesian_pushForwardsUncond {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : EMinmaxProblem X A) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : EMinmaxProblem Z B} (ψ : EMinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ Y Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp φ = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : EMinmaxHom (L.pushForwardsUncond φ) K, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z B _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun y b ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  rw [EMinmaxProblem.pushForwardsUncond_payoff]
  refine le_iInf fun ⟨x, hx⟩ ↦ ?_
  have h1 := DFunLike.congr_fun hfwd x
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  have hx' : φ x = y := hx
  change K.payoff (h y, b) ≤ L.payoff (x, g b)
  rw [← hx', h1, hbwd]
  exact ψ.payoff_le x b

/-- Extended-real pullback (Cartesian backwards lift) along an affine map $\phi : A \to B$,
defined unconditionally by $x, b \mapsto \sup_{\phi(a) = b} L(x, a)$ without boundedness
assumptions (Proposition `efr-0023` (3) / Remark `efr-002Q`). -/
noncomputable def EMinmaxProblem.pullBackwardsUncond {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B)
    (L : EMinmaxProblem X A) : EMinmaxProblem X B where
  payoff p := ⨆ a : {a : A // φ a = p.2}, L.payoff (p.1, a.1)
  convex_left b := by
    let P := (L.flipDual.pushForwardsUncond φ).flipDual
    have hfn : (fun x ↦ ⨆ a : {a : A // φ a = b}, L.payoff (x, a.1)) =
        fun x ↦ P.payoff (x, b) := by
      ext x
      dsimp only [P]
      rw [EMinmaxProblem.flipDual_payoff, EMinmaxProblem.pushForwardsUncond_payoff]
      simp only [EMinmaxProblem.flipDual_payoff]
      exact (ereal_neg_iInf_neg (fun a : {a : A // φ a = b} ↦ L.payoff (x, a.1))).symm
    rw [hfn]
    exact P.convex_left b
  concave_right x := by
    let P := (L.flipDual.pushForwardsUncond φ).flipDual
    have hfn : (fun b ↦ ⨆ a : {a : A // φ a = b}, L.payoff (x, a.1)) =
        fun b ↦ P.payoff (x, b) := by
      ext b
      dsimp only [P]
      rw [EMinmaxProblem.flipDual_payoff, EMinmaxProblem.pushForwardsUncond_payoff]
      simp only [EMinmaxProblem.flipDual_payoff]
      exact (ereal_neg_iInf_neg (fun a : {a : A // φ a = b} ↦ L.payoff (x, a.1))).symm
    rw [hfn]
    exact P.concave_right x

@[simp]
lemma EMinmaxProblem.pullBackwardsUncond_payoff {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B) (L : EMinmaxProblem X A) (p : X × B) :
    (L.pullBackwardsUncond φ).payoff p = ⨆ a : {a : A // φ a = p.2}, L.payoff (p.1, a.1) := rfl

/-- Canonical Cartesian backwards lift morphism $(\mathrm{id}_X, \phi) : \phi^* L \to L$ for
unconditional `EMinmaxProblem` pullbacks (Proposition `efr-0023` (3) / Remark `efr-002Q`). -/
@[simps]
noncomputable def EMinmaxProblem.pullBackwardsUncondHom {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B)
    (L : EMinmaxProblem X A) :
    EMinmaxHom (L.pullBackwardsUncond φ) L where
  fwd := ConvexSpace.AffineMap.id X
  bwd := φ
  payoff_le x a := by
    rw [EMinmaxProblem.pullBackwardsUncond_payoff]
    exact le_iSup (fun a' : {a' : A // φ a' = φ a} ↦ L.payoff (x, a'.1)) ⟨a, rfl⟩

/-- Cartesian universal property of `EMinmaxProblem.pullBackwardsUncondHom` without
boundedness assumptions (Proposition `efr-0023` (3) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCartesian_pullBackwardsUncond {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ A B)
    (L : EMinmaxProblem X A) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : EMinmaxProblem Z C} (ψ : EMinmaxHom K L)
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ B C),
      h = ψ.fwd → g.comp φ = ψ.bwd →
      ∃! ψ' : EMinmaxHom K (L.pullBackwardsUncond φ), ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z C _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun z b ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  rw [EMinmaxProblem.pullBackwardsUncond_payoff]
  refine iSup_le fun ⟨a, ha⟩ ↦ ?_
  have h1 := DFunLike.congr_fun hbwd a
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  have ha' : φ a = b := ha
  change L.payoff (h z, a) ≤ K.payoff (z, g b)
  rw [hfwd, ← ha', h1]
  exact ψ.payoff_le z a

end EMinmaxBifibration

end Papers.arxiv_2603_09429
