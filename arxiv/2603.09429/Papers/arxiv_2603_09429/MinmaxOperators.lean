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

public import Mathlib.CategoryTheory.Products.Basic
public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import Papers.arxiv_2603_09429.MinmaxCategory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal-Value Operators, Duality, and Factorization on Minmax Problems

This module formalizes the optimal-value operators, dual functor, and orthogonal factorization
system from Section 4 (Definitions `efr-001D`, `efr-001J`, `efr-0027` and Proposition `efr-001S`
(3)) of Eigil Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`).

## Source correspondence

* Definition `efr-001D` (`convex.tex`, line 117): `MinmaxProblem.primalVal`,
  `MinmaxProblem.dualVal`.
* Definition `efr-001J` (`convex.tex`, line 120): `MinmaxProblem.flipDual`, `minmaxDualFunctor`,
  `minmaxDualEquiv`.
* Definition `efr-0027` (`convex.tex`, line 120): `ConvexSpaceObj.isIso_iff_bijective`,
  `BaseHomIsForwards`, `BaseHomIsBackwards`, `baseHomIsForwards_iff_isIso`,
  `baseHomIsBackwards_iff_isIso`, `MinmaxHom.IsForwards`, `MinmaxHom.IsBackwards`.
-/

@[expose] public section

open CategoryTheory Convexity

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

universe u v

section PrimalDual

variable {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]

/-- The *primal optimization problem* $L^+(x) = \sup_{y \in Y} L(x, y)$ associated to a minmax
problem $L : X \times Y \to \mathbb{R}$, valued in $\overline{\mathbb{R}}$
(Definition `efr-001D`). -/
noncomputable def MinmaxProblem.primalVal (L : MinmaxProblem X Y) (x : X) : EReal :=
  ⨆ y : Y, (L.payoff (x, y) : EReal)

/-- The *dual optimization problem* $L^-(y) = \inf_{x \in X} L(x, y)$ associated to a minmax
problem $L : X \times Y \to \mathbb{R}$, valued in $\overline{\mathbb{R}}$
(Definition `efr-001D`). -/
noncomputable def MinmaxProblem.dualVal (L : MinmaxProblem X Y) (y : Y) : EReal :=
  ⨅ x : X, (L.payoff (x, y) : EReal)

/-- Definitional equation for `MinmaxProblem.primalVal`. -/
lemma MinmaxProblem.primalVal_def (L : MinmaxProblem X Y) (x : X) :
    L.primalVal x = ⨆ y : Y, (L.payoff (x, y) : EReal) := rfl

/-- Definitional equation for `MinmaxProblem.dualVal`. -/
lemma MinmaxProblem.dualVal_def (L : MinmaxProblem X Y) (y : Y) :
    L.dualVal y = ⨅ x : X, (L.payoff (x, y) : EReal) := rfl

/-- The primal objective $L^+ : X \to \overline{\mathbb{R}}$ is convex (Proposition `efr-001S`). -/
theorem MinmaxProblem.isEConvexFn_primalVal (L : MinmaxProblem X Y) :
    IsEConvexFn L.primalVal :=
  isEConvexFn_iSup (fun y ↦ (L.convex_left y).toEConvexFn) fun _ _ ↦ EReal.coe_ne_bot _

/-- The dual objective $L^- : Y \to \overline{\mathbb{R}}$ is concave (Section 2 &
Proposition `efr-001S`). -/
theorem MinmaxProblem.isEConcaveFn_dualVal (L : MinmaxProblem X Y) :
    IsEConcaveFn L.dualVal :=
  isEConcaveFn_iInf (fun x ↦ (L.concave_right x).toEConcaveFn) fun _ _ ↦ EReal.coe_ne_top _

/-- When $Y$ is nonempty and $L(x, -)$ is bounded above, $L^+(x)$ is a finite real equal to
$\sup_{y \in Y} L(x, y)$. -/
lemma MinmaxProblem.primalVal_eq_coe_of_bddAbove [Nonempty Y] (L : MinmaxProblem X Y)
    {x : X} (hbdd : BddAbove (Set.range fun y : Y ↦ L.payoff (x, y))) :
    L.primalVal x = ((⨆ y : Y, L.payoff (x, y) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun y ↦ by exact_mod_cast le_ciSup hbdd y) ?_
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨M, hM⟩ := hbdd
  have hbot : L.primalVal x ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun y ↦ (L.payoff (x, y) : EReal)) y₀))
  have hntop : L.primalVal x ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iSup_le fun y ↦ by exact_mod_cast hM ⟨y, rfl⟩) (EReal.coe_lt_top _))
  lift L.primalVal x to ℝ using ⟨hntop, hbot⟩ with r hr
  norm_cast
  exact ciSup_le fun y ↦ EReal.coe_le_coe_iff.mp
    (hr ▸ le_iSup (fun z : Y ↦ (L.payoff (x, z) : EReal)) y)

/-- When $X$ is nonempty and $L(-, y)$ is bounded below, $L^-(y)$ is a finite real equal to
$\inf_{x \in X} L(x, y)$. -/
lemma MinmaxProblem.dualVal_eq_coe_of_bddBelow [Nonempty X] (L : MinmaxProblem X Y)
    {y : Y} (hbdd : BddBelow (Set.range fun x : X ↦ L.payoff (x, y))) :
    L.dualVal y = ((⨅ x : X, L.payoff (x, y) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun x ↦ by exact_mod_cast ciInf_le hbdd x)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨m, hm⟩ := hbdd
  have hbot : L.dualVal y ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iInf fun x ↦ by exact_mod_cast hm ⟨x, rfl⟩))
  have hntop : L.dualVal y ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iInf_le (fun x ↦ (L.payoff (x, y) : EReal)) x₀) (EReal.coe_lt_top _))
  lift L.dualVal y to ℝ using ⟨hntop, hbot⟩ with r hr
  norm_cast
  exact le_ciInf fun x ↦ EReal.coe_le_coe_iff.mp
    (hr ▸ iInf_le (fun z : X ↦ (L.payoff (z, y) : EReal)) x)

end PrimalDual

section FlipDual

/-- The *dual minmax problem* $L^* = (Y, X, (y, x) \mapsto -L(x, y))$ (Definition `efr-001J`). -/
def MinmaxProblem.flipDual {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) : MinmaxProblem Y X where
  payoff p := -L.payoff (p.2, p.1)
  convex_left x := (L.concave_right x).neg
  concave_right y := (L.convex_left y).neg

@[simp]
lemma MinmaxProblem.flipDual_payoff {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) (p : Y × X) :
    L.flipDual.payoff p = -L.payoff (p.2, p.1) := rfl

/-- Duality action on morphisms $\phi = (\phi^+, \phi^-) \mapsto \phi^* = (\phi^-, \phi^+)$
(Definition `efr-001J`). -/
def MinmaxHom.flipDual {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'}
    (φ : MinmaxHom L L') : MinmaxHom L'.flipDual L.flipDual where
  fwd := φ.bwd
  bwd := φ.fwd
  payoff_le y' x := neg_le_neg (φ.payoff_le x y')

@[simp]
lemma MinmaxHom.flipDual_fwd {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'}
    (φ : MinmaxHom L L') : φ.flipDual.fwd = φ.bwd := rfl

@[simp]
lemma MinmaxHom.flipDual_bwd {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'}
    (φ : MinmaxHom L L') : φ.flipDual.bwd = φ.fwd := rfl

/-- Double dual of a minmax problem equals itself: $(L^*)^* = L$. -/
@[simp]
lemma MinmaxProblem.flipDual_flipDual {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) : L.flipDual.flipDual = L := by
  ext ⟨x, y⟩
  simp

/-- Dual object in $\mathsf{Minmax}$ (Definition `efr-001J`). -/
def MinmaxObj.flipDual (M : MinmaxObj.{u, v}) : MinmaxObj.{v, u} where
  primal := M.dual
  dual := M.primal
  instPrimal := M.instDual
  instDual := M.instPrimal
  problem := M.problem.flipDual

/-- The self-inverse contravariant duality functor $(-)^* : \mathsf{Minmax}^{\mathrm{op}} \to
\mathsf{Minmax}$ (Definition `efr-001J`). -/
def minmaxDualFunctor : MinmaxObj.{u, v}ᵒᵖ ⥤ MinmaxObj.{v, u} where
  obj M := M.unop.flipDual
  map f := f.unop.flipDual

/-- Self-duality equivalence $\mathsf{Minmax}^{\mathrm{op}} \simeq \mathsf{Minmax}$
(Definition `efr-001J`). -/
def minmaxDualEquiv : MinmaxObj.{u, v}ᵒᵖ ≌ MinmaxObj.{v, u} where
  functor := minmaxDualFunctor
  inverse := minmaxDualFunctor.rightOp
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
              congr_arg (fun P ↦ P.payoff (x, y)) M.unop.problem.flipDual_flipDual }
        hom_inv_id := Quiver.Hom.unop_inj (MinmaxHom.ext (by ext x; rfl) (by ext y; rfl))
        inv_hom_id := Quiver.Hom.unop_inj (MinmaxHom.ext (by ext x; rfl) (by ext y; rfl)) })
    (fun _ ↦ Quiver.Hom.unop_inj (MinmaxHom.ext (by ext x; rfl) (by ext y; rfl)))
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
              congr_arg (fun P ↦ P.payoff (x, y)) M.problem.flipDual_flipDual }
        hom_inv_id := MinmaxHom.ext (by ext x; rfl) (by ext y; rfl)
        inv_hom_id := MinmaxHom.ext (by ext x; rfl) (by ext y; rfl) })
    (fun _ ↦ MinmaxHom.ext (by ext x; rfl) (by ext y; rfl))
  functor_unitIso_comp _ := MinmaxHom.ext (by ext x; rfl) (by ext y; rfl)

/-- $(L^*)^+ = -L^-$ (Proposition `efr-001S` (3)). -/
theorem MinmaxProblem.flipDual_primalVal {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) (y : Y) :
    L.flipDual.primalVal y = -L.dualVal y := by
  dsimp [primalVal, dualVal, flipDual]
  refine le_antisymm
    (iSup_le fun x ↦ EReal.neg_le_neg_iff.mpr (iInf_le (fun x' ↦ (L.payoff (x', y) : EReal)) x))
    (EReal.neg_le_neg_iff.mp <| by
      rw [neg_neg]
      exact le_iInf fun x ↦ EReal.neg_le_neg_iff.mp <| by
        rw [neg_neg]; exact le_iSup (fun x' ↦ -(L.payoff (x', y) : EReal)) x)

/-- $L^- = -(L^*)^+$ (Proposition `efr-001S` (3)). -/
theorem MinmaxProblem.dualVal_eq_neg_flipDual_primalVal {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) (y : Y) :
    L.dualVal y = -L.flipDual.primalVal y := by
  rw [L.flipDual_primalVal, neg_neg]

end FlipDual

section BaseFactorization

/-- View a morphism in `ConvexSpaceObj` as an underlying affine map. -/
def ConvexSpaceObj.toAffineMap {A B : ConvexSpaceObj} (f : A ⟶ B) :
    ConvexSpace.AffineMap ℝ A.carrier B.carrier := f

@[simp]
lemma ConvexSpaceObj.toAffineMap_id (A : ConvexSpaceObj) :
    ConvexSpaceObj.toAffineMap (𝟙 A) = ConvexSpace.AffineMap.id A.carrier := rfl

@[simp]
lemma ConvexSpaceObj.toAffineMap_comp {A B C : ConvexSpaceObj} (f : A ⟶ B) (g : B ⟶ C) :
    ConvexSpaceObj.toAffineMap (f ≫ g) =
      (ConvexSpaceObj.toAffineMap g).comp (ConvexSpaceObj.toAffineMap f) := rfl

lemma ConvexSpaceObj.hom_ext {A B : ConvexSpaceObj} {f g : A ⟶ B}
    (h : ∀ x : A.carrier, ConvexSpaceObj.toAffineMap f x = ConvexSpaceObj.toAffineMap g x) :
    f = g :=
  ConvexSpace.AffineMap.ext (funext h)

private noncomputable def affineMapOfBijectiveSymm {A B : Type*} [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (f : ConvexSpace.AffineMap ℝ A B) (hf : Function.Bijective f) :
    ConvexSpace.AffineMap ℝ B A where
  toFun := (Equiv.ofBijective f hf).symm
  isAffineMap_toFun := ⟨fun w ↦ by
    let e := Equiv.ofBijective f hf
    refine hf.injective ?_
    have hmap : (w.map e.symm).map f = w := by
      ext b
      rw [StdSimplex.weights_map, StdSimplex.weights_map, ← Finsupp.mapDomain_comp]
      have hcomp : f ∘ e.symm = id := funext fun y ↦ e.apply_symm_apply y
      rw [hcomp, Finsupp.mapDomain_id]
    rw [Equiv.ofBijective_apply_symm_apply (⇑f) hf, f.isAffineMap.map_sConvexComb, hmap]⟩

/-- A morphism in $\mathsf{Set}^\Delta$ is an isomorphism if and only if its underlying affine map
is bijective (Definition `efr-0027`). -/
theorem ConvexSpaceObj.isIso_iff_bijective {A B : ConvexSpaceObj} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective (ConvexSpaceObj.toAffineMap f) := by
  constructor
  · intro _
    let g := inv f
    have hL : Function.LeftInverse (ConvexSpaceObj.toAffineMap g) (ConvexSpaceObj.toAffineMap f) :=
      fun a ↦ DFunLike.congr_arg (ConvexSpaceObj.toAffineMap (f ≫ g)) (rfl : a = a) |>.trans <|
        by simp [g]
    have hR : Function.RightInverse (ConvexSpaceObj.toAffineMap g) (ConvexSpaceObj.toAffineMap f) :=
      fun b ↦ DFunLike.congr_arg (ConvexSpaceObj.toAffineMap (g ≫ f)) (rfl : b = b) |>.trans <|
        by simp [g]
    exact ⟨hL.injective, hR.surjective⟩
  · intro hf
    let g : B ⟶ A := affineMapOfBijectiveSymm (ConvexSpaceObj.toAffineMap f) hf
    exact ⟨⟨g, ConvexSpaceObj.hom_ext fun a ↦ (Equiv.ofBijective _ hf).symm_apply_apply a,
      ConvexSpaceObj.hom_ext fun b ↦ (Equiv.ofBijective _ hf).apply_symm_apply b⟩⟩

/-- A morphism in $\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ is *forwards*
if its second component is bijective (an isomorphism of convex spaces) (Definition `efr-0027`). -/
def BaseHomIsForwards {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} (f : P ⟶ Q) : Prop :=
  Function.Bijective (ConvexSpaceObj.toAffineMap f.2.unop)

/-- A morphism in $\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ is *backwards*
if its first component is bijective (an isomorphism of convex spaces) (Definition `efr-0027`). -/
def BaseHomIsBackwards {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} (f : P ⟶ Q) : Prop :=
  Function.Bijective (ConvexSpaceObj.toAffineMap f.1)

/-- A base morphism is forwards if and only if its second component is an isomorphism
(Definition `efr-0027`). -/
theorem baseHomIsForwards_iff_isIso {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} (f : P ⟶ Q) :
    BaseHomIsForwards f ↔ IsIso f.2 := by
  rw [BaseHomIsForwards, ← ConvexSpaceObj.isIso_iff_bijective, ← isIso_op_iff, Quiver.Hom.op_unop]

/-- A base morphism is backwards if and only if its first component is an isomorphism
(Definition `efr-0027`). -/
theorem baseHomIsBackwards_iff_isIso {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} (f : P ⟶ Q) :
    BaseHomIsBackwards f ↔ IsIso f.1 :=
  (ConvexSpaceObj.isIso_iff_bijective f.1).symm

/-- Every morphism in $\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ factors into
a forwards morphism followed by a backwards morphism (Definition `efr-0027`). -/
lemma baseHom_factor_forwards_backwards {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} (f : P ⟶ Q) :
    ∃ (M : ConvexSpaceObj × ConvexSpaceObjᵒᵖ) (i : P ⟶ M) (p : M ⟶ Q),
      BaseHomIsForwards i ∧ BaseHomIsBackwards p ∧ i ≫ p = f :=
  ⟨(Q.1, P.2), (f.1, 𝟙 P.2), (𝟙 Q.1, f.2), Function.bijective_id, Function.bijective_id,
    by ext <;> simp⟩

/-- Every morphism in $\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ also factors
into a backwards morphism followed by a forwards morphism (Definition `efr-0027`). -/
lemma baseHom_factor_backwards_forwards {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} (f : P ⟶ Q) :
    ∃ (M : ConvexSpaceObj × ConvexSpaceObjᵒᵖ) (p : P ⟶ M) (i : M ⟶ Q),
      BaseHomIsBackwards p ∧ BaseHomIsForwards i ∧ p ≫ i = f :=
  ⟨(P.1, Q.2), (𝟙 P.1, f.2), (f.1, 𝟙 Q.2), Function.bijective_id, Function.bijective_id,
    by ext <;> simp⟩

private lemma baseHom_ext {P Q : ConvexSpaceObj × ConvexSpaceObjᵒᵖ} {f g : P ⟶ Q}
    (h1 : ∀ x : P.1.carrier, ConvexSpaceObj.toAffineMap f.1 x = ConvexSpaceObj.toAffineMap g.1 x)
    (h2 : ∀ y : Q.2.unop.carrier,
      ConvexSpaceObj.toAffineMap f.2.unop y = ConvexSpaceObj.toAffineMap g.2.unop y) :
    f = g :=
  Prod.ext (ConvexSpaceObj.hom_ext h1) (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext h2))

/-- `(F, B)` forms an orthogonal factorization system on
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$: every commutative square with a
forwards left map and a backwards right map admits a unique diagonal lift
(Definition `efr-0027`). -/
theorem baseHom_orthogonal_FB {P Q R S : ConvexSpaceObj × ConvexSpaceObjᵒᵖ}
    (i : P ⟶ Q) (p : R ⟶ S) (u : P ⟶ R) (v : Q ⟶ S)
    (hi : BaseHomIsForwards i) (hp : BaseHomIsBackwards p) (hsq : i ≫ v = u ≫ p) :
    ∃! d : Q ⟶ R, i ≫ d = u ∧ d ≫ p = v := by
  let ep := Equiv.ofBijective (ConvexSpaceObj.toAffineMap p.1) hp
  let ei := Equiv.ofBijective (ConvexSpaceObj.toAffineMap i.2.unop) hi
  let pInv : S.1 ⟶ R.1 := affineMapOfBijectiveSymm (ConvexSpaceObj.toAffineMap p.1) hp
  let iInv : P.2.unop ⟶ Q.2.unop :=
    affineMapOfBijectiveSymm (ConvexSpaceObj.toAffineMap i.2.unop) hi
  have hsq1 : ∀ x, ConvexSpaceObj.toAffineMap v.1 (ConvexSpaceObj.toAffineMap i.1 x) =
      ConvexSpaceObj.toAffineMap p.1 (ConvexSpaceObj.toAffineMap u.1 x) := fun x ↦
    DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.1) hsq) x
  have hsq2 : ∀ s, ConvexSpaceObj.toAffineMap i.2.unop (ConvexSpaceObj.toAffineMap v.2.unop s) =
      ConvexSpaceObj.toAffineMap u.2.unop (ConvexSpaceObj.toAffineMap p.2.unop s) := fun s ↦
    DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.2.unop) hsq) s
  let d : Q ⟶ R := (v.1 ≫ pInv, Opposite.op (u.2.unop ≫ iInv))
  refine ⟨d, ⟨baseHom_ext (fun x ↦ ep.symm_apply_eq.mpr (hsq1 x))
      (fun x ↦ ei.apply_symm_apply (ConvexSpaceObj.toAffineMap u.2.unop x)),
    baseHom_ext (fun x ↦ ep.apply_symm_apply (ConvexSpaceObj.toAffineMap v.1 x))
      (fun x ↦ ei.symm_apply_eq.mpr (hsq2 x).symm)⟩, fun d' ⟨hd1, hd2⟩ ↦ baseHom_ext
    (fun x ↦ (ep.symm_apply_eq.mpr
      (DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.1) hd2) x).symm).symm)
    (fun x ↦ (ei.symm_apply_eq.mpr
      (DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.2.unop) hd1)
        x).symm).symm)⟩

/-- `(B, F)` also forms an orthogonal factorization system on
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$: every commutative square with a
backwards left map and a forwards right map admits a unique diagonal lift
(Definition `efr-0027`). -/
theorem baseHom_orthogonal_BF {P Q R S : ConvexSpaceObj × ConvexSpaceObjᵒᵖ}
    (p : P ⟶ Q) (i : R ⟶ S) (u : P ⟶ R) (v : Q ⟶ S)
    (hp : BaseHomIsBackwards p) (hi : BaseHomIsForwards i) (hsq : p ≫ v = u ≫ i) :
    ∃! d : Q ⟶ R, p ≫ d = u ∧ d ≫ i = v := by
  let ep := Equiv.ofBijective (ConvexSpaceObj.toAffineMap p.1) hp
  let ei := Equiv.ofBijective (ConvexSpaceObj.toAffineMap i.2.unop) hi
  let pInv : Q.1 ⟶ P.1 := affineMapOfBijectiveSymm (ConvexSpaceObj.toAffineMap p.1) hp
  let iInv : R.2.unop ⟶ S.2.unop :=
    affineMapOfBijectiveSymm (ConvexSpaceObj.toAffineMap i.2.unop) hi
  have hsq1 : ∀ x, ConvexSpaceObj.toAffineMap v.1 (ConvexSpaceObj.toAffineMap p.1 x) =
      ConvexSpaceObj.toAffineMap i.1 (ConvexSpaceObj.toAffineMap u.1 x) := fun x ↦
    DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.1) hsq) x
  have hsq2 : ∀ s, ConvexSpaceObj.toAffineMap p.2.unop (ConvexSpaceObj.toAffineMap v.2.unop s) =
      ConvexSpaceObj.toAffineMap u.2.unop (ConvexSpaceObj.toAffineMap i.2.unop s) := fun s ↦
    DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.2.unop) hsq) s
  let d : Q ⟶ R := (pInv ≫ u.1, Opposite.op (iInv ≫ v.2.unop))
  refine ⟨d, ⟨baseHom_ext
      (fun x ↦ congr_arg (ConvexSpaceObj.toAffineMap u.1) (ep.symm_apply_apply x))
      (fun x ↦ by
        have h := hsq2 (ConvexSpaceObj.toAffineMap iInv x)
        rwa [show ConvexSpaceObj.toAffineMap i.2.unop (ConvexSpaceObj.toAffineMap iInv x) = x from
          ei.apply_symm_apply x] at h),
    baseHom_ext (fun q ↦ by
        have h := hsq1 (ConvexSpaceObj.toAffineMap pInv q)
        rw [show ConvexSpaceObj.toAffineMap p.1 (ConvexSpaceObj.toAffineMap pInv q) = q from
          ep.apply_symm_apply q] at h
        exact h.symm)
      (fun q ↦ congr_arg (ConvexSpaceObj.toAffineMap v.2.unop) (ei.symm_apply_apply q))⟩,
    fun d' ⟨hd1, hd2⟩ ↦ baseHom_ext
      (fun q ↦ by
        have h := DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.1) hd1)
          (ConvexSpaceObj.toAffineMap pInv q)
        have hep : ConvexSpaceObj.toAffineMap p.1 (ConvexSpaceObj.toAffineMap pInv q) = q :=
          ep.apply_symm_apply q
        change ConvexSpaceObj.toAffineMap d'.1
          (ConvexSpaceObj.toAffineMap p.1 (ConvexSpaceObj.toAffineMap pInv q)) = _ at h
        rwa [hep] at h)
      (fun q ↦ by
        have h := DFunLike.congr_fun (congr_arg (fun f ↦ ConvexSpaceObj.toAffineMap f.2.unop) hd2)
          (ConvexSpaceObj.toAffineMap iInv q)
        have hei : ConvexSpaceObj.toAffineMap i.2.unop (ConvexSpaceObj.toAffineMap iInv q) = q :=
          ei.apply_symm_apply q
        change ConvexSpaceObj.toAffineMap d'.2.unop
          (ConvexSpaceObj.toAffineMap i.2.unop (ConvexSpaceObj.toAffineMap iInv q)) = _ at h
        rwa [hei] at h)⟩

/-- A morphism in $\mathsf{Minmax}$ is *forwards* if $\phi^-$ is bijective
(Definition `efr-0027`). -/
def MinmaxHom.IsForwards {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'}
    (φ : MinmaxHom L L') : Prop :=
  Function.Bijective φ.bwd

/-- A morphism in $\mathsf{Minmax}$ is *backwards* if $\phi^+$ is bijective
(Definition `efr-0027`). -/
def MinmaxHom.IsBackwards {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'}
    (φ : MinmaxHom L L') : Prop :=
  Function.Bijective φ.fwd

/-- `MorphismProperty` of forwards morphisms in
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ (Definition `efr-0027`). -/
def baseForwardsProperty :
    MorphismProperty (ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ) :=
  fun _ _ f ↦ BaseHomIsForwards f

/-- `MorphismProperty` of backwards morphisms in
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ (Definition `efr-0027`). -/
def baseBackwardsProperty :
    MorphismProperty (ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ) :=
  fun _ _ f ↦ BaseHomIsBackwards f

private lemma isomorphisms_le_baseForwardsProperty :
    MorphismProperty.isomorphisms (ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ) ≤
      baseForwardsProperty.{u} := by
  intro _ _ f (hf : IsIso f)
  have h2 : IsIso f.2 :=
    ⟨⟨(inv f).2, congr_arg Prod.snd (IsIso.hom_inv_id f), congr_arg Prod.snd (IsIso.inv_hom_id f)⟩⟩
  exact (baseHomIsForwards_iff_isIso f).mpr h2

private lemma isomorphisms_le_baseBackwardsProperty :
    MorphismProperty.isomorphisms (ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ) ≤
      baseBackwardsProperty.{u} := by
  intro _ _ f (hf : IsIso f)
  have h1 : IsIso f.1 :=
    ⟨⟨(inv f).1, congr_arg Prod.fst (IsIso.hom_inv_id f), congr_arg Prod.fst (IsIso.inv_hom_id f)⟩⟩
  exact (baseHomIsBackwards_iff_isIso f).mpr h1

private lemma baseForwardsProperty_isStableUnderComposition :
    baseForwardsProperty.{u}.IsStableUnderComposition where
  comp_mem f g hf hg := by
    change Function.Bijective (ConvexSpaceObj.toAffineMap (f ≫ g).2.unop)
    change Function.Bijective (ConvexSpaceObj.toAffineMap f.2.unop) at hf
    change Function.Bijective (ConvexSpaceObj.toAffineMap g.2.unop) at hg
    have hcomp :
        (ConvexSpaceObj.toAffineMap (f ≫ g).2.unop : _ → _) =
          (ConvexSpaceObj.toAffineMap f.2.unop) ∘ (ConvexSpaceObj.toAffineMap g.2.unop) := rfl
    rw [hcomp]
    exact hf.comp hg

private lemma baseBackwardsProperty_isStableUnderComposition :
    baseBackwardsProperty.{u}.IsStableUnderComposition where
  comp_mem f g hf hg := by
    change Function.Bijective (ConvexSpaceObj.toAffineMap (f ≫ g).1)
    change Function.Bijective (ConvexSpaceObj.toAffineMap f.1) at hf
    change Function.Bijective (ConvexSpaceObj.toAffineMap g.1) at hg
    have hcomp :
        (ConvexSpaceObj.toAffineMap (f ≫ g).1 : _ → _) =
          (ConvexSpaceObj.toAffineMap g.1) ∘ (ConvexSpaceObj.toAffineMap f.1) := rfl
    rw [hcomp]
    exact hg.comp hf

private lemma hasFactorization_baseForwards_baseBackwards :
    baseForwardsProperty.{u}.HasFactorization baseBackwardsProperty.{u} where
  nonempty_mapFactorizationData f := by
    obtain ⟨M, i, p, hi, hp, hfac⟩ := baseHom_factor_forwards_backwards f
    exact ⟨⟨M, i, p, hfac, hi, hp⟩⟩

private lemma hasFactorization_baseBackwards_baseForwards :
    baseBackwardsProperty.{u}.HasFactorization baseForwardsProperty.{u} where
  nonempty_mapFactorizationData f := by
    obtain ⟨M, p, i, hp, hi, hfac⟩ := baseHom_factor_backwards_forwards f
    exact ⟨⟨M, p, i, hfac, hp, hi⟩⟩

/-- `(F, B)` is an orthogonal factorization system on
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ in the canonical
`MorphismProperty.IsOrthogonalFactorization` sense (Definition `efr-0027`). -/
theorem isOrthogonalFactorization_baseForwards_baseBackwards :
    baseForwardsProperty.{u}.IsOrthogonalFactorization baseBackwardsProperty.{u} := by
  let _ := baseForwardsProperty_isStableUnderComposition.{u}
  let _ := baseBackwardsProperty_isStableUnderComposition.{u}
  let _ := hasFactorization_baseForwards_baseBackwards.{u}
  refine MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le
    baseForwardsProperty.{u} baseBackwardsProperty.{u}
    isomorphisms_le_baseForwardsProperty isomorphisms_le_baseBackwardsProperty
    fun {A B X Y} i p hi hp ↦
      { sq_hasLift := fun {f g} sq ↦ by
          obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := baseHom_orthogonal_FB i p f g hi hp sq.w.symm
          exact ⟨⟨d, hd1, hd2⟩⟩
        subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ by
          obtain ⟨d, _, huniq⟩ := baseHom_orthogonal_FB i p f g hi hp sq.w.symm
          have h1 : l₁.l = d := huniq l₁.l ⟨l₁.fac_left, l₁.fac_right⟩
          have h2 : l₂.l = d := huniq l₂.l ⟨l₂.fac_left, l₂.fac_right⟩
          cases l₁; cases l₂; simp only [CommSq.LiftStruct.mk.injEq]; exact h1.trans h2.symm⟩ }

/-- `(B, F)` is also an orthogonal factorization system on
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ in the canonical
`MorphismProperty.IsOrthogonalFactorization` sense (Definition `efr-0027`). -/
theorem isOrthogonalFactorization_baseBackwards_baseForwards :
    baseBackwardsProperty.{u}.IsOrthogonalFactorization baseForwardsProperty.{u} := by
  let _ := baseForwardsProperty_isStableUnderComposition.{u}
  let _ := baseBackwardsProperty_isStableUnderComposition.{u}
  let _ := hasFactorization_baseBackwards_baseForwards.{u}
  refine MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le
    baseBackwardsProperty.{u} baseForwardsProperty.{u}
    isomorphisms_le_baseBackwardsProperty isomorphisms_le_baseForwardsProperty
    fun {A B X Y} p i hp hi ↦
      { sq_hasLift := fun {f g} sq ↦ by
          obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := baseHom_orthogonal_BF p i f g hp hi sq.w.symm
          exact ⟨⟨d, hd1, hd2⟩⟩
        subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ by
          obtain ⟨d, _, huniq⟩ := baseHom_orthogonal_BF p i f g hp hi sq.w.symm
          have h1 : l₁.l = d := huniq l₁.l ⟨l₁.fac_left, l₁.fac_right⟩
          have h2 : l₂.l = d := huniq l₂.l ⟨l₂.fac_left, l₂.fac_right⟩
          cases l₁; cases l₂; simp only [CommSq.LiftStruct.mk.injEq]; exact h1.trans h2.symm⟩ }

end BaseFactorization

end Papers.arxiv_2603_09429
