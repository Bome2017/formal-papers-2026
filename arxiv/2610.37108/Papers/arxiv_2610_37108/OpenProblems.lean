module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Finite
   $\mathbf{BM}$-algebras and fixed-point combinators", arXiv:2610.37108,
   https://arxiv.org/abs/2610.37108v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Logic.Relation

/-!
# Permutative Effects, Fixed-Point Combinators, and Partially Ordered BWI-Algebras

This module formalizes the mathematical content of the open-problems section of Takuma Imamura,
*Finite $\mathbf{BM}$--algebras and fixed-point combinators*:

1. **The $\mathbf{BWI}$-fragment and Curry's fixed-point combinator**: applicative terms, weak
   reduction and convertibility, Curry's combinator
   $Y_{\mathbf{BWI}} = \mathbf{B} (\mathbf{W} \mathbf{I}) (\mathbf{B} \mathbf{W} \mathbf{B})$, its
   weak fixed-point equation $Y_{\mathbf{BWI}} x =_w x (Y_{\mathbf{BWI}} x)$, and refutation of
   directional reduction $Y_{\mathbf{BWI}} x \to_w^* x (Y_{\mathbf{BWI}} x)$.
2. **Partially ordered $\mathbf{BWI}$-algebras and Turing-type fixed-point combinators**: ordered
   $\mathbf{B}$-, $\mathbf{W}$-, $\mathbf{I}$-, and $\Theta$-elements, monotone soundness of weak
   reduction, the nontrivial non-discrete syntactic poset `BWIPoset`, and equivalence between the
   syntactic and partially ordered algebraic Turing fixed-point problems.
3. **Labelled binary RHS trees and permutative effects**: `Fin n`-labelled binary right-hand side
   trees of rules $\mathbf{X} x_1 \cdots x_n \to_w t$, McCune--Wos's permutative effect, its
   equivalence with failure of pairwise non-decreasing leaf order, and decidable classification of
   $\mathbf{B}$, $\mathbf{M}$, $\mathbf{I}$, $\mathbf{W}$, $\mathbf{C}$, and $\mathbf{S}$.
4. **Turing's fixed-point combinator in $\mathbf{BSWI}$**: syntax and weak reduction of the
   $\mathbf{BSWI}$-fragment, Turing's combinator $\Theta = \theta \theta$ with
   $\theta = \mathbf{B} (\mathbf{S} \mathbf{I}) (\mathbf{W} \mathbf{I})$, and directional weak
   reduction $\Theta u \to_w^* u (\Theta u)$.

## Main declarations

- `CombinatoryLogic.BWITerm`, `CombinatoryLogic.BWITerm.WeakStep`,
  `CombinatoryLogic.BWITerm.WeakRed`, `CombinatoryLogic.BWITerm.WeakEq`,
  `CombinatoryLogic.curryBWIFPC`, `CombinatoryLogic.curryBWIFPC_weakEq`,
  `CombinatoryLogic.not_curryBWIFPC_weakRed`: $\mathbf{BWI}$ syntax, weak reduction, and Curry's
  fixed-point combinator $Y_{\mathbf{BWI}}$.
- `CombinatoryLogic.IsOrdBElement`, `CombinatoryLogic.IsOrdWElement`,
  `CombinatoryLogic.IsOrdIElement`, `CombinatoryLogic.IsOrdThetaElement`,
  `CombinatoryLogic.HasOrdThetaElement`, `CombinatoryLogic.PartiallyOrderedBWIAlgebra`,
  `CombinatoryLogic.BWIPoset`: partially ordered $\mathbf{BWI}$-algebras and the syntactic
  mutual-reducibility poset.
- `CombinatoryLogic.BWITerm.IsTuringFPC`, `CombinatoryLogic.not_isTuringFPC_curryBWIFPC`,
  `CombinatoryLogic.isOrdThetaElement_ordInterp_bwiposet_iff_isTuringFPC`,
  `CombinatoryLogic.TuringBWIProblem`, `CombinatoryLogic.AlgebraicTuringBWIProblem`,
  `CombinatoryLogic.turingBWIProblem_iff_algebraicTuringBWIProblem`: Turing-type fixed-point
  combinators in $\mathbf{BWI}$ and ordered algebraic equivalence.
- `CombinatoryLogic.CombinatorRHS`, `CombinatoryLogic.CombinatorRHS.leafOrder`,
  `CombinatoryLogic.HasPermutativeEffect`, `CombinatoryLogic.hasPermutativeEffect_iff_not_pairwise`,
  `CombinatoryLogic.bRHSTree`, `CombinatoryLogic.mRHSTree`, `CombinatoryLogic.iRHSTree`,
  `CombinatoryLogic.wRHSTree`, `CombinatoryLogic.cRHSTree`, `CombinatoryLogic.sRHSTree`:
  labelled binary RHS trees and decidable permutative-effect classification.
- `CombinatoryLogic.BSWITerm`, `CombinatoryLogic.BSWITerm.WeakStep`,
  `CombinatoryLogic.BSWITerm.WeakRed`, `CombinatoryLogic.turingHalf`, `CombinatoryLogic.turingFPC`,
  `CombinatoryLogic.turingFPC_mul_weakRed`, `CombinatoryLogic.turingFPC_var_weakRed`: Turing's
  fixed-point combinator $\Theta = \theta \theta$ in $\mathbf{BSWI}$.

## Source correspondence

Corresponds to `main.tex`:

- `\label{sec:open-problems}`: `CombinatoryLogic.BWITerm`, `CombinatoryLogic.BWITerm.WeakStep`,
  `CombinatoryLogic.BWITerm.WeakRed`, `CombinatoryLogic.BWITerm.WeakEq`,
  `CombinatoryLogic.curryBWIFPC`, `CombinatoryLogic.not_weakStep_curryBWIFPC`,
  `CombinatoryLogic.curryBWIFPC_mul_weakRed_selfApp`, `CombinatoryLogic.bwb_selfApp_weakRed`,
  `CombinatoryLogic.curryBWIFPC_weakEq`, `CombinatoryLogic.not_curryBWIFPC_weakRed`,
  `CombinatoryLogic.IsOrdBElement`, `CombinatoryLogic.IsOrdWElement`,
  `CombinatoryLogic.IsOrdIElement`, `CombinatoryLogic.IsOrdThetaElement`,
  `CombinatoryLogic.HasOrdThetaElement`, `CombinatoryLogic.PartiallyOrderedBWIAlgebra`,
  `CombinatoryLogic.BWITerm.ordEval`, `CombinatoryLogic.BWITerm.ordInterp`,
  `CombinatoryLogic.BWITerm.ordEval_le_of_weakRed`, `CombinatoryLogic.BWIPoset`,
  `CombinatoryLogic.AlgebraicTuringBWIProblem`, `CombinatoryLogic.CombinatorRHS`,
  `CombinatoryLogic.CombinatorRHS.leafOrder`, `CombinatoryLogic.HasPermutativeEffect`,
  `CombinatoryLogic.hasPermutativeEffect_iff_not_pairwise`, `CombinatoryLogic.bRHSTree`,
  `CombinatoryLogic.iRHSTree`, `CombinatoryLogic.cRHSTree`, `CombinatoryLogic.sRHSTree`,
  `CombinatoryLogic.not_hasPermutativeEffect_bRHSTree`,
  `CombinatoryLogic.not_hasPermutativeEffect_iRHSTree`,
  `CombinatoryLogic.hasPermutativeEffect_cRHSTree`,
  `CombinatoryLogic.hasPermutativeEffect_sRHSTree`, `CombinatoryLogic.BSWITerm`,
  `CombinatoryLogic.BSWITerm.WeakStep`, `CombinatoryLogic.BSWITerm.WeakRed`,
  `CombinatoryLogic.turingHalf`, `CombinatoryLogic.turingFPC`,
  `CombinatoryLogic.turingFPC_mul_weakRed`, `CombinatoryLogic.turingFPC_var_weakRed`.
- `\label{fig:trees-of-M-and-W}`: `CombinatoryLogic.CombinatorRHS`, `CombinatoryLogic.mRHSTree`,
  `CombinatoryLogic.wRHSTree`, `CombinatoryLogic.not_hasPermutativeEffect_mRHSTree`,
  `CombinatoryLogic.not_hasPermutativeEffect_wRHSTree`.
- `\label{prob:Turing-type-fpc-in-BWI}`: `CombinatoryLogic.BWITerm.IsTuringFPC`,
  `CombinatoryLogic.BWITerm.isTuringFPC_iff_of_var`, `CombinatoryLogic.not_isTuringFPC_curryBWIFPC`,
  `CombinatoryLogic.isOrdThetaElement_ordInterp_of_isTuringFPC`,
  `CombinatoryLogic.hasOrdThetaElement_of_isTuringFPC`,
  `CombinatoryLogic.isOrdThetaElement_ordInterp_bwiposet_iff_isTuringFPC`,
  `CombinatoryLogic.TuringBWIProblem`,
  `CombinatoryLogic.turingBWIProblem_iff_algebraicTuringBWIProblem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

/-! ### Syntax and weak reduction of the $\mathbf{BWI}$-fragment -/

/-- Applicative terms of the $\mathbf{BWI}$-fragment of combinatory logic over a variable type `V`,
generated freely by variables and the combinator constants $\mathbf{B}$, $\mathbf{W}$, and
$\mathbf{I}$ under binary application. -/
inductive BWITerm (V : Type*) : Type _
  /-- Variable leaf labeled by `x : V`. -/
  | var (x : V) : BWITerm V
  /-- The composition combinator constant $\mathbf{B}$. -/
  | bConst : BWITerm V
  /-- The duplication combinator constant $\mathbf{W}$. -/
  | wConst : BWITerm V
  /-- The identity combinator constant $\mathbf{I}$. -/
  | iConst : BWITerm V
  /-- Binary left-associative term application. -/
  | app (u v : BWITerm V) : BWITerm V
  deriving DecidableEq

namespace BWITerm

section Syntax

variable {V W U : Type*}

/-- Left-associative binary application `u * v` on `BWITerm V`. -/
instance instMul : Mul (BWITerm V) := ⟨BWITerm.app⟩

/-- Default inhabitant `bConst` of `BWITerm V`. -/
instance instInhabited : Inhabited (BWITerm V) := ⟨bConst⟩

attribute [nolint simpNF] BWITerm.app.injEq BWITerm.app.sizeOf_spec

@[simp, grind =]
theorem app_eq_mul (u v : BWITerm V) : u.app v = u * v := rfl

@[simp, grind =]
theorem mul_inj {u₁ v₁ u₂ v₂ : BWITerm V} :
    u₁ * v₁ = u₂ * v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  of_eq (app.injEq u₁ v₁ u₂ v₂)

@[simp]
theorem sizeOf_mul (u v : BWITerm V) :
    sizeOf (u * v) = 1 + sizeOf u + sizeOf v :=
  app.sizeOf_spec u v

/-- Functorial renaming of variable leaves in a $\mathbf{BWI}$-term along `f : V → W`. -/
def mapVars (f : V → W) : BWITerm V → BWITerm W
  | var x => var (f x)
  | bConst => bConst
  | wConst => wConst
  | iConst => iConst
  | app u v => mapVars f u * mapVars f v

@[simp, grind =]
theorem mapVars_var (f : V → W) (x : V) : (var x).mapVars f = var (f x) := rfl

@[simp, grind =]
theorem mapVars_bConst (f : V → W) : (bConst : BWITerm V).mapVars f = bConst := rfl

@[simp, grind =]
theorem mapVars_wConst (f : V → W) : (wConst : BWITerm V).mapVars f = wConst := rfl

@[simp, grind =]
theorem mapVars_iConst (f : V → W) : (iConst : BWITerm V).mapVars f = iConst := rfl

@[simp, grind =]
theorem mapVars_mul (f : V → W) (u v : BWITerm V) :
    (u * v).mapVars f = u.mapVars f * v.mapVars f := rfl

/-- Identity variable renaming acts trivially on every $\mathbf{BWI}$-term. -/
@[simp, grind =]
theorem mapVars_id (t : BWITerm V) : t.mapVars id = t := by
  induction t <;> simp [*]

/-- Composition law for `BWITerm.mapVars`. -/
theorem mapVars_mapVars (g : W → U) (f : V → W) (t : BWITerm V) :
    (t.mapVars f).mapVars g = t.mapVars (g ∘ f) := by
  induction t <;> simp [*]

/-- Canonical embedding of a closed $\mathbf{BWI}$-term (`BWITerm Empty`) into `BWITerm V`. -/
def castEmpty (t : BWITerm Empty) : BWITerm V :=
  t.mapVars Empty.elim

/-- Definitional expansion of `BWITerm.castEmpty`. -/
lemma castEmpty_def (t : BWITerm Empty) :
    (t.castEmpty : BWITerm V) = t.mapVars Empty.elim := rfl

@[simp, grind =]
theorem castEmpty_bConst : (bConst : BWITerm Empty).castEmpty = (bConst : BWITerm V) := rfl

@[simp, grind =]
theorem castEmpty_wConst : (wConst : BWITerm Empty).castEmpty = (wConst : BWITerm V) := rfl

@[simp, grind =]
theorem castEmpty_iConst : (iConst : BWITerm Empty).castEmpty = (iConst : BWITerm V) := rfl

@[simp, grind =]
theorem castEmpty_mul (u v : BWITerm Empty) :
    ((u * v).castEmpty : BWITerm V) = u.castEmpty * v.castEmpty := rfl

/-- Variable renaming fixes any embedded closed $\mathbf{BWI}$-term. -/
@[simp, grind =]
theorem mapVars_castEmpty (f : V → W) (t : BWITerm Empty) :
    (t.castEmpty).mapVars f = t.castEmpty := by
  rw [castEmpty_def, mapVars_mapVars, castEmpty_def]
  congr 1
  funext e
  exact e.elim

/-- Embedding a closed $\mathbf{BWI}$-term into `BWITerm Empty` is the identity. -/
theorem castEmpty_self (t : BWITerm Empty) : (t.castEmpty : BWITerm Empty) = t := by
  induction t with
  | var e => exact e.elim
  | bConst | wConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Simultaneous substitution of $\mathbf{BWI}$-terms for variables along `σ : V → BWITerm W`. -/
def bindVars (σ : V → BWITerm W) : BWITerm V → BWITerm W
  | var x => σ x
  | bConst => bConst
  | wConst => wConst
  | iConst => iConst
  | app u v => bindVars σ u * bindVars σ v

@[simp, grind =]
theorem bindVars_var (σ : V → BWITerm W) (x : V) : (var x).bindVars σ = σ x := rfl

@[simp, grind =]
theorem bindVars_bConst (σ : V → BWITerm W) : (bConst : BWITerm V).bindVars σ = bConst := rfl

@[simp, grind =]
theorem bindVars_wConst (σ : V → BWITerm W) : (wConst : BWITerm V).bindVars σ = wConst := rfl

@[simp, grind =]
theorem bindVars_iConst (σ : V → BWITerm W) : (iConst : BWITerm V).bindVars σ = iConst := rfl

@[simp, grind =]
theorem bindVars_mul (σ : V → BWITerm W) (u v : BWITerm V) :
    (u * v).bindVars σ = u.bindVars σ * v.bindVars σ := rfl

/-- Simultaneous substitution fixes any embedded closed $\mathbf{BWI}$-term. -/
@[simp, grind =]
theorem bindVars_castEmpty (σ : V → BWITerm W) (t : BWITerm Empty) :
    (t.castEmpty).bindVars σ = t.castEmpty := by
  induction t with
  | var e => exact e.elim
  | bConst | wConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

end Syntax

section Reduction

variable {V W : Type*}

/-- One-step weak reduction $u \to_w v$ on $\mathbf{BWI}$-terms, generated by the combinator
contraction rules $\mathbf{B} x y z \to_w x (y z)$, $\mathbf{W} x y \to_w x y y$, and
$\mathbf{I} x \to_w x$ closed under left and right application contexts. -/
inductive WeakStep : BWITerm V → BWITerm V → Prop
  /-- Contraction $\mathbf{B} x y z \to_w x (y z)$. -/
  | stepB (x y z : BWITerm V) : WeakStep (bConst * x * y * z) (x * (y * z))
  /-- Contraction $\mathbf{W} x y \to_w x y y$. -/
  | stepW (x y : BWITerm V) : WeakStep (wConst * x * y) (x * y * y)
  /-- Contraction $\mathbf{I} x \to_w x$. -/
  | stepI (x : BWITerm V) : WeakStep (iConst * x) x
  /-- Left application congruence: $u \to_w u'$ implies $u v \to_w u' v$. -/
  | appLeft {u u' : BWITerm V} (v : BWITerm V) : WeakStep u u' → WeakStep (u * v) (u' * v)
  /-- Right application congruence: $v \to_w v'$ implies $u v \to_w u v'$. -/
  | appRight (u : BWITerm V) {v v' : BWITerm V} : WeakStep v v' → WeakStep (u * v) (u * v')

/-- Multi-step weak reduction $u \to_w^* v$ on $\mathbf{BWI}$-terms, defined as the reflexive
transitive closure of `BWITerm.WeakStep`. -/
def WeakRed : BWITerm V → BWITerm V → Prop :=
  Relation.ReflTransGen WeakStep

/-- Definitional expansion of `BWITerm.WeakRed`. -/
lemma weakRed_def : (WeakRed : BWITerm V → BWITerm V → Prop) = Relation.ReflTransGen WeakStep :=
  rfl

/-- Weak convertibility $u =_w v$ on $\mathbf{BWI}$-terms, defined as the equivalence closure of
`BWITerm.WeakStep`. -/
def WeakEq : BWITerm V → BWITerm V → Prop :=
  Relation.EqvGen WeakStep

/-- Definitional expansion of `BWITerm.WeakEq`. -/
lemma weakEq_def : (WeakEq : BWITerm V → BWITerm V → Prop) = Relation.EqvGen WeakStep := rfl

@[simp]
theorem not_weakStep_var (x : V) (s : BWITerm V) : ¬ WeakStep (var x) s := by
  intro h
  cases h

@[simp]
theorem not_weakStep_bConst (s : BWITerm V) : ¬ WeakStep bConst s := by
  intro h
  cases h

@[simp]
theorem not_weakStep_wConst (s : BWITerm V) : ¬ WeakStep wConst s := by
  intro h
  cases h

@[simp]
theorem not_weakStep_iConst (s : BWITerm V) : ¬ WeakStep iConst s := by
  intro h
  cases h

@[simp]
theorem weakRed_var_iff (x : V) (s : BWITerm V) : WeakRed (var x) s ↔ s = var x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact False.elim (not_weakStep_var x _ hstep)

@[simp]
theorem weakRed_bConst_iff (s : BWITerm V) : WeakRed (bConst : BWITerm V) s ↔ s = bConst := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact False.elim (not_weakStep_bConst _ hstep)

@[simp]
theorem weakRed_wConst_iff (s : BWITerm V) : WeakRed (wConst : BWITerm V) s ↔ s = wConst := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact False.elim (not_weakStep_wConst _ hstep)

@[simp]
theorem weakRed_iConst_iff (s : BWITerm V) : WeakRed (iConst : BWITerm V) s ↔ s = iConst := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact False.elim (not_weakStep_iConst _ hstep)

/-- A single weak reduction step embeds into multi-step weak reduction. -/
theorem WeakStep.to_weakRed {u v : BWITerm V} (h : WeakStep u v) : WeakRed u v :=
  Relation.ReflTransGen.single h

/-- A single weak reduction step embeds into weak equivalence. -/
theorem WeakStep.to_weakEq {u v : BWITerm V} (h : WeakStep u v) : WeakEq u v :=
  Relation.EqvGen.rel u v h

/-- One-step weak reduction is preserved by variable renaming. -/
theorem WeakStep.mapVars (f : V → W) {u v : BWITerm V} (h : WeakStep u v) :
    WeakStep (u.mapVars f) (v.mapVars f) := by
  induction h with
  | stepB x y z => exact WeakStep.stepB _ _ _
  | stepW x y => exact WeakStep.stepW _ _
  | stepI x => exact WeakStep.stepI _
  | appLeft v _ ih => exact WeakStep.appLeft _ ih
  | appRight u _ ih => exact WeakStep.appRight _ ih

/-- One-step weak reduction is preserved by simultaneous term substitution. -/
theorem WeakStep.bindVars (σ : V → BWITerm W) {u v : BWITerm V} (h : WeakStep u v) :
    WeakStep (u.bindVars σ) (v.bindVars σ) := by
  induction h with
  | stepB x y z => exact WeakStep.stepB _ _ _
  | stepW x y => exact WeakStep.stepW _ _
  | stepI x => exact WeakStep.stepI _
  | appLeft v _ ih => exact WeakStep.appLeft _ ih
  | appRight u _ ih => exact WeakStep.appRight _ ih

/-- Reflexivity of multi-step weak reduction. -/
@[refl]
theorem WeakRed.refl (u : BWITerm V) : WeakRed u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of multi-step weak reduction. -/
theorem WeakRed.trans {u v w : BWITerm V} (huv : WeakRed u v) (hvw : WeakRed v w) :
    WeakRed u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Prepending a single weak reduction step on the left of `BWITerm.WeakRed`. -/
theorem WeakRed.head {u v w : BWITerm V} (huv : WeakStep u v) (hvw : WeakRed v w) :
    WeakRed u w :=
  Relation.ReflTransGen.head huv hvw

/-- Appending a single weak reduction step on the right of `BWITerm.WeakRed`. -/
theorem WeakRed.tail {u v w : BWITerm V} (huv : WeakRed u v) (hvw : WeakStep v w) :
    WeakRed u w :=
  Relation.ReflTransGen.tail huv hvw

/-- Left congruence of multi-step weak reduction under binary application. -/
theorem WeakRed.mul_left {u u' : BWITerm V} (v : BWITerm V) (h : WeakRed u u') :
    WeakRed (u * v) (u' * v) := by
  induction h with
  | refl => exact WeakRed.refl _
  | tail _ hstep ih => exact ih.tail (WeakStep.appLeft v hstep)

/-- Right congruence of multi-step weak reduction under binary application. -/
theorem WeakRed.mul_right (u : BWITerm V) {v v' : BWITerm V} (h : WeakRed v v') :
    WeakRed (u * v) (u * v') := by
  induction h with
  | refl => exact WeakRed.refl _
  | tail _ hstep ih => exact ih.tail (WeakStep.appRight u hstep)

/-- Joint congruence of multi-step weak reduction under binary application. -/
theorem WeakRed.mul {u u' v v' : BWITerm V} (hu : WeakRed u u') (hv : WeakRed v v') :
    WeakRed (u * v) (u' * v') :=
  (hu.mul_left v).trans (hv.mul_right u')

/-- Multi-step weak reduction is preserved by variable renaming. -/
theorem WeakRed.mapVars (f : V → W) {u v : BWITerm V} (h : WeakRed u v) :
    WeakRed (u.mapVars f) (v.mapVars f) := by
  induction h with
  | refl => exact WeakRed.refl _
  | tail _ hstep ih => exact ih.tail (hstep.mapVars f)

/-- Multi-step weak reduction is preserved by simultaneous term substitution. -/
theorem WeakRed.bindVars (σ : V → BWITerm W) {u v : BWITerm V} (h : WeakRed u v) :
    WeakRed (u.bindVars σ) (v.bindVars σ) := by
  induction h with
  | refl => exact WeakRed.refl _
  | tail _ hstep ih => exact ih.tail (hstep.bindVars σ)

/-- Multi-step weak reduction implies weak convertibility. -/
theorem WeakRed.to_weakEq {u v : BWITerm V} (h : WeakRed u v) : WeakEq u v := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih hstep.to_weakEq

/-- Reflexivity of weak convertibility. -/
@[refl]
theorem WeakEq.refl (u : BWITerm V) : WeakEq u u :=
  Relation.EqvGen.refl u

/-- Symmetry of weak convertibility. -/
@[symm]
theorem WeakEq.symm {u v : BWITerm V} (h : WeakEq u v) : WeakEq v u :=
  Relation.EqvGen.symm u v h

/-- Transitivity of weak convertibility. -/
theorem WeakEq.trans {u v w : BWITerm V} (huv : WeakEq u v) (hvw : WeakEq v w) : WeakEq u w :=
  Relation.EqvGen.trans u v w huv hvw

/-- Left congruence of weak convertibility under binary application. -/
theorem WeakEq.mul_left {u u' : BWITerm V} (v : BWITerm V) (h : WeakEq u u') :
    WeakEq (u * v) (u' * v) := by
  induction h with
  | rel a b hab => exact (WeakStep.appLeft v hab).to_weakEq
  | refl a => exact WeakEq.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Right congruence of weak convertibility under binary application. -/
theorem WeakEq.mul_right (u : BWITerm V) {v v' : BWITerm V} (h : WeakEq v v') :
    WeakEq (u * v) (u * v') := by
  induction h with
  | rel a b hab => exact (WeakStep.appRight u hab).to_weakEq
  | refl a => exact WeakEq.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Joint congruence of weak convertibility under binary application. -/
theorem WeakEq.mul {u u' v v' : BWITerm V} (hu : WeakEq u u') (hv : WeakEq v v') :
    WeakEq (u * v) (u' * v') :=
  (hu.mul_left v).trans (hv.mul_right u')

/-- Weak convertibility is preserved by variable renaming. -/
theorem WeakEq.mapVars (f : V → W) {u v : BWITerm V} (h : WeakEq u v) :
    WeakEq (u.mapVars f) (v.mapVars f) := by
  induction h with
  | rel a b hab => exact (hab.mapVars f).to_weakEq
  | refl a => exact WeakEq.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Weak convertibility is preserved by simultaneous term substitution. -/
theorem WeakEq.bindVars (σ : V → BWITerm W) {u v : BWITerm V} (h : WeakEq u v) :
    WeakEq (u.bindVars σ) (v.bindVars σ) := by
  induction h with
  | rel a b hab => exact (hab.bindVars σ).to_weakEq
  | refl a => exact WeakEq.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end Reduction

end BWITerm

/-! ### Curry's fixed-point combinator $Y_{\mathbf{BWI}}$ in the $\mathbf{BWI}$-fragment -/

section CurryBWIFPC

/-- Curry's fixed-point combinator
$Y_{\mathbf{BWI}} = \mathbf{B} (\mathbf{W} \mathbf{I}) (\mathbf{B} \mathbf{W} \mathbf{B})$
in the $\mathbf{BWI}$-fragment. -/
def curryBWIFPC {V : Type*} : BWITerm V :=
  BWITerm.bConst * (BWITerm.wConst * BWITerm.iConst) *
    (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst)

/-- Definitional expansion of `CombinatoryLogic.curryBWIFPC`. -/
lemma curryBWIFPC_def {V : Type*} :
    (curryBWIFPC : BWITerm V) =
      BWITerm.bConst * (BWITerm.wConst * BWITerm.iConst) *
        (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst) := rfl

@[simp, grind =]
theorem mapVars_curryBWIFPC {V W : Type*} (f : V → W) :
    (curryBWIFPC : BWITerm V).mapVars f = curryBWIFPC := rfl

@[simp, grind =]
theorem castEmpty_curryBWIFPC {V : Type*} :
    (curryBWIFPC : BWITerm Empty).castEmpty = (curryBWIFPC : BWITerm V) := rfl

@[simp, grind =]
theorem bindVars_curryBWIFPC {V W : Type*} (σ : V → BWITerm W) :
    (curryBWIFPC : BWITerm V).bindVars σ = curryBWIFPC := rfl

/-- Three-step weak reduction
$Y_{\mathbf{BWI}} u \to_w (\mathbf{W} \mathbf{I}) (\mathbf{B} \mathbf{W} \mathbf{B} u)
  \to_w \mathbf{I} (\mathbf{B} \mathbf{W} \mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u)
  \to_w (\mathbf{B} \mathbf{W} \mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u)$
for any $\mathbf{BWI}$-term `u`. -/
theorem curryBWIFPC_mul_weakRed_selfApp {V : Type*} (u : BWITerm V) :
    BWITerm.WeakRed (curryBWIFPC * u)
      ((BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u) *
        (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u)) := by
  let d := BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u
  refine BWITerm.WeakRed.head
    (BWITerm.WeakStep.stepB (BWITerm.wConst * BWITerm.iConst)
      (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst) u) ?_
  refine BWITerm.WeakRed.head (BWITerm.WeakStep.stepW BWITerm.iConst d) ?_
  exact (BWITerm.WeakStep.appLeft d (BWITerm.WeakStep.stepI d)).to_weakRed

/-- Three-step weak reduction
$(\mathbf{B} \mathbf{W} \mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u)
  \to_w \mathbf{W} (\mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u)
  \to_w (\mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u)
  \to_w u ((\mathbf{B} \mathbf{W} \mathbf{B} u) (\mathbf{B} \mathbf{W} \mathbf{B} u))$
for any $\mathbf{BWI}$-term `u`. -/
theorem bwb_selfApp_weakRed {V : Type*} (u : BWITerm V) :
    BWITerm.WeakRed
      ((BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u) *
        (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u))
      (u * ((BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u) *
        (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u))) := by
  let d := BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * u
  refine BWITerm.WeakRed.head
    (BWITerm.WeakStep.appLeft d (BWITerm.WeakStep.stepB BWITerm.wConst BWITerm.bConst u)) ?_
  refine BWITerm.WeakRed.head (BWITerm.WeakStep.stepW (BWITerm.bConst * u) d) ?_
  exact (BWITerm.WeakStep.stepB u d d).to_weakRed

/-- For every $\mathbf{BWI}$-term `u`, $Y_{\mathbf{BWI}} u =_w u (Y_{\mathbf{BWI}} u)$. -/
theorem curryBWIFPC_mul_weakEq {V : Type*} (u : BWITerm V) :
    BWITerm.WeakEq (curryBWIFPC * u) (u * (curryBWIFPC * u)) := by
  have h1 := (curryBWIFPC_mul_weakRed_selfApp u).to_weakEq
  have h2 := (bwb_selfApp_weakRed u).to_weakEq
  exact (h1.trans h2).trans (BWITerm.WeakEq.mul_right u h1.symm)

/-- Curry's combinator $Y_{\mathbf{BWI}}$ is a fixed-point combinator in the
$\mathbf{BWI}$-fragment: for every variable `x : V`,
$Y_{\mathbf{BWI}} x =_w x (Y_{\mathbf{BWI}} x)$. -/
theorem curryBWIFPC_weakEq {V : Type*} (x : V) :
    BWITerm.WeakEq (curryBWIFPC * BWITerm.var x)
      (BWITerm.var x * (curryBWIFPC * BWITerm.var x)) :=
  curryBWIFPC_mul_weakEq (BWITerm.var x)

/-- Number of occurrences of the combinator constant $\mathbf{I}$ in a $\mathbf{BWI}$-term. -/
private def countI {V : Type*} : BWITerm V → ℕ
  | .var _ => 0
  | .bConst => 0
  | .wConst => 0
  | .iConst => 1
  | .app u v => countI u + countI v

/-- Leftmost leaf atom of a $\mathbf{BWI}$-term. -/
private def headAtom {V : Type*} : BWITerm V → BWITerm V
  | .var x => .var x
  | .bConst => .bConst
  | .wConst => .wConst
  | .iConst => .iConst
  | .app u _ => headAtom u

private lemma countI_mul {V : Type*} (u v : BWITerm V) :
    countI (u * v) = countI u + countI v := rfl

private lemma headAtom_mul {V : Type*} (u v : BWITerm V) :
    headAtom (u * v) = headAtom u := rfl

private lemma countI_eq_zero_of_weakStep {V : Type*} {u v : BWITerm V}
    (h : BWITerm.WeakStep u v) (hu : countI u = 0) : countI v = 0 := by
  induction h with
  | stepB x y z =>
    simp only [countI] at hu ⊢
    omega
  | stepW x y =>
    simp only [countI] at hu ⊢
    omega
  | stepI x =>
    simp only [countI] at hu
    omega
  | @appLeft u₁ u₂ w _ ih =>
    simp only [countI_mul] at hu ⊢
    have hu1 : countI u₁ = 0 := by omega
    have hw : countI w = 0 := by omega
    rw [ih hu1, hw]
  | @appRight w v₁ v₂ _ ih =>
    simp only [countI_mul] at hu ⊢
    have hw : countI w = 0 := by omega
    have hv1 : countI v₁ = 0 := by omega
    rw [hw, ih hv1]

private lemma not_weakStep_wConst_mul_iConst {V : Type*} (s : BWITerm V) :
    ¬ BWITerm.WeakStep (BWITerm.wConst * BWITerm.iConst) s := by
  intro h
  cases h with
  | appLeft _ h1 => exact BWITerm.not_weakStep_wConst _ h1
  | appRight _ h2 => exact BWITerm.not_weakStep_iConst _ h2

private lemma not_weakStep_bwb {V : Type*} (s : BWITerm V) :
    ¬ BWITerm.WeakStep (BWITerm.bConst * BWITerm.wConst * BWITerm.bConst) s := by
  intro h
  cases h with
  | appLeft _ h1 =>
    cases h1 with
    | appLeft _ h11 => exact BWITerm.not_weakStep_bConst _ h11
    | appRight _ h12 => exact BWITerm.not_weakStep_wConst _ h12
  | appRight _ h2 => exact BWITerm.not_weakStep_bConst _ h2

/-- Curry's combinator $Y_{\mathbf{BWI}}$ is in weak normal form: it admits no outgoing one-step
weak reductions. -/
theorem not_weakStep_curryBWIFPC {V : Type*} (s : BWITerm V) :
    ¬ BWITerm.WeakStep curryBWIFPC s := by
  rw [curryBWIFPC_def]
  intro h
  cases h with
  | appLeft _ h1 =>
    cases h1 with
    | appLeft _ h11 => exact BWITerm.not_weakStep_bConst _ h11
    | appRight _ h12 => exact not_weakStep_wConst_mul_iConst _ h12
  | appRight _ h2 => exact not_weakStep_bwb _ h2

/-- Forward-closed invariant of weak reducts reachable from $Y_{\mathbf{BWI}} x$. -/
private def curryRedInv {V : Type*} (x : V) (t : BWITerm V) : Prop :=
  t = curryBWIFPC * BWITerm.var x ∨
    (∃ u : BWITerm V, countI u = 0 ∧ t = (BWITerm.wConst * BWITerm.iConst) * u) ∨
    (∃ u v : BWITerm V, countI u = 0 ∧ countI v = 0 ∧ t = BWITerm.iConst * u * v) ∨
    countI t = 0

private lemma curryRedInv_step {V : Type*} (x : V) {t t' : BWITerm V}
    (ht : curryRedInv x t) (hstep : BWITerm.WeakStep t t') : curryRedInv x t' := by
  rcases ht with rfl | ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, rfl⟩ | ht0
  · rw [curryBWIFPC_def] at hstep
    cases hstep with
    | stepB _ _ _ =>
      exact Or.inr <| Or.inl ⟨BWITerm.bConst * BWITerm.wConst * BWITerm.bConst * BWITerm.var x,
        rfl, rfl⟩
    | appLeft _ h1 => exact False.elim (not_weakStep_curryBWIFPC _ h1)
    | appRight _ h2 => exact False.elim (BWITerm.not_weakStep_var x _ h2)
  · cases hstep with
    | stepW _ _ =>
      exact Or.inr <| Or.inr <| Or.inl ⟨u, u, hu, hu, rfl⟩
    | appLeft _ h1 => exact False.elim (not_weakStep_wConst_mul_iConst _ h1)
    | appRight _ h2 =>
      exact Or.inr <| Or.inl ⟨_, countI_eq_zero_of_weakStep h2 hu, rfl⟩
  · cases hstep with
    | appLeft _ h1 =>
      cases h1 with
      | stepI _ =>
        refine Or.inr <| Or.inr <| Or.inr ?_
        simp [countI_mul, hu, hv]
      | appLeft _ h11 => exact False.elim (BWITerm.not_weakStep_iConst _ h11)
      | appRight _ h12 =>
        exact Or.inr <| Or.inr <| Or.inl ⟨_, v, countI_eq_zero_of_weakStep h12 hu, hv, rfl⟩
    | appRight _ h2 =>
      exact Or.inr <| Or.inr <| Or.inl ⟨u, _, hu, countI_eq_zero_of_weakStep h2 hv, rfl⟩
  · exact Or.inr <| Or.inr <| Or.inr (countI_eq_zero_of_weakStep hstep ht0)

/-- Curry's fixed-point combinator $Y_{\mathbf{BWI}}$ does not satisfy the directional Turing-type
reduction property $Y_{\mathbf{BWI}} x \to_w^* x (Y_{\mathbf{BWI}} x)$. -/
theorem not_curryBWIFPC_weakRed {V : Type*} (x : V) :
    ¬ BWITerm.WeakRed (curryBWIFPC * BWITerm.var x)
      (BWITerm.var x * (curryBWIFPC * BWITerm.var x)) := by
  intro hred
  have hinv : ∀ {s t : BWITerm V}, BWITerm.WeakRed s t → curryRedInv x s → curryRedInv x t := by
    intro s t hst hs
    induction hst with
    | refl => exact hs
    | tail _ hstep ih => exact curryRedInv_step x ih hstep
  have htarget := hinv hred (Or.inl rfl)
  rcases htarget with h1 | ⟨u, _, h2⟩ | ⟨u, v, _, _, h3⟩ | h4
  · have hhead := congrArg headAtom h1
    simp [curryBWIFPC_def, headAtom_mul, headAtom] at hhead
  · have hhead := congrArg headAtom h2
    simp [headAtom] at hhead
  · have hhead := congrArg headAtom h3
    simp [headAtom] at hhead
  · simp [curryBWIFPC_def, countI_mul, countI] at h4

end CurryBWIFPC

/-! ### Ordered combinator elements and partially ordered $\mathbf{BWI}$-algebras -/

section OrderedElements

variable {A : Type*} [Mul A] [LE A]

/-- An element `b : A` of an ordered magma is a $\mathbf{B}$-element if
$b x y z \le x (y z)$ for all $x, y, z \in A$. -/
def IsOrdBElement (b : A) : Prop :=
  ∀ x y z : A, b * x * y * z ≤ x * (y * z)

/-- Definitional expansion of `CombinatoryLogic.IsOrdBElement`. -/
lemma isOrdBElement_def (b : A) :
    IsOrdBElement b = ∀ x y z : A, b * x * y * z ≤ x * (y * z) := rfl

@[simp, grind =]
theorem isOrdBElement_iff {b : A} :
    IsOrdBElement b ↔ ∀ x y z : A, b * x * y * z ≤ x * (y * z) := Iff.rfl

/-- An element `w : A` of an ordered magma is a $\mathbf{W}$-element if
$w x y \le x y y$ for all $x, y \in A$. -/
def IsOrdWElement (w : A) : Prop :=
  ∀ x y : A, w * x * y ≤ x * y * y

/-- Definitional expansion of `CombinatoryLogic.IsOrdWElement`. -/
lemma isOrdWElement_def (w : A) :
    IsOrdWElement w = ∀ x y : A, w * x * y ≤ x * y * y := rfl

@[simp, grind =]
theorem isOrdWElement_iff {w : A} :
    IsOrdWElement w ↔ ∀ x y : A, w * x * y ≤ x * y * y := Iff.rfl

/-- An element `i : A` of an ordered magma is an $\mathbf{I}$-element if
$i x \le x$ for all $x \in A$. -/
def IsOrdIElement (i : A) : Prop :=
  ∀ x : A, i * x ≤ x

/-- Definitional expansion of `CombinatoryLogic.IsOrdIElement`. -/
lemma isOrdIElement_def (i : A) :
    IsOrdIElement i = ∀ x : A, i * x ≤ x := rfl

@[simp, grind =]
theorem isOrdIElement_iff {i : A} :
    IsOrdIElement i ↔ ∀ x : A, i * x ≤ x := Iff.rfl

/-- An element `θ : A` of an ordered magma is a $\Theta$-element if
$\theta x \le x (\theta x)$ for all $x \in A$. -/
def IsOrdThetaElement (θ : A) : Prop :=
  ∀ x : A, θ * x ≤ x * (θ * x)

/-- Definitional expansion of `CombinatoryLogic.IsOrdThetaElement`. -/
lemma isOrdThetaElement_def (θ : A) :
    IsOrdThetaElement θ = ∀ x : A, θ * x ≤ x * (θ * x) := rfl

@[simp, grind =]
theorem isOrdThetaElement_iff {θ : A} :
    IsOrdThetaElement θ ↔ ∀ x : A, θ * x ≤ x * (θ * x) := Iff.rfl

end OrderedElements

/-- Existence of a $\Theta$-element in an ordered magma `A`. -/
def HasOrdThetaElement (A : Type*) [Mul A] [LE A] : Prop :=
  ∃ θ : A, IsOrdThetaElement θ

/-- Definitional expansion of `CombinatoryLogic.HasOrdThetaElement`. -/
lemma hasOrdThetaElement_def (A : Type*) [Mul A] [LE A] :
    HasOrdThetaElement A = ∃ θ : A, IsOrdThetaElement θ := rfl

@[simp, grind =]
theorem hasOrdThetaElement_iff (A : Type*) [Mul A] [LE A] :
    HasOrdThetaElement A ↔ ∃ θ : A, IsOrdThetaElement θ := Iff.rfl

/-- A partially ordered $\mathbf{BWI}$-algebra on a carrier type `A` equips `A` with binary
application (`Mul A`), a partial order (`PartialOrder A`) making binary application monotone in both
arguments, and distinguished $\mathbf{B}$-, $\mathbf{W}$-, and $\mathbf{I}$-elements satisfying
$B x y z \le x (y z)$, $W x y \le x y y$, and $I x \le x$. -/
class PartiallyOrderedBWIAlgebra (A : Type*) extends Mul A, PartialOrder A where
  /-- Monotonicity of binary application in both arguments. -/
  mul_mono : ∀ ⦃a₁ a₂ b₁ b₂ : A⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → a₁ * b₁ ≤ a₂ * b₂
  /-- The distinguished ordered $\mathbf{B}$-element of `A`. -/
  ordBComb : A
  /-- The distinguished ordered $\mathbf{W}$-element of `A`. -/
  ordWComb : A
  /-- The distinguished ordered $\mathbf{I}$-element of `A`. -/
  ordIComb : A
  /-- Ordered $\mathbf{B}$-element inequality $B x y z \le x (y z)$. -/
  ordBComb_mul_le : ∀ x y z : A, ordBComb * x * y * z ≤ x * (y * z)
  /-- Ordered $\mathbf{W}$-element inequality $W x y \le x y y$. -/
  ordWComb_mul_le : ∀ x y : A, ordWComb * x * y ≤ x * y * y
  /-- Ordered $\mathbf{I}$-element inequality $I x \le x$. -/
  ordIComb_mul_le : ∀ x : A, ordIComb * x ≤ x

namespace PartiallyOrderedBWIAlgebra

variable {A : Type*} [PartiallyOrderedBWIAlgebra A]

/-- Every partially ordered $\mathbf{BWI}$-algebra is nonempty, witnessed by `ordBComb`. -/
instance instNonempty : Nonempty A :=
  ⟨ordBComb⟩

/-- Left multiplication in a partially ordered $\mathbf{BWI}$-algebra is monotone. -/
instance instMulLeftMono : MulLeftMono A :=
  ⟨fun _ _ _ h ↦ mul_mono le_rfl h⟩

/-- Right multiplication in a partially ordered $\mathbf{BWI}$-algebra is monotone. -/
instance instMulRightMono : MulRightMono A :=
  ⟨fun _ _ _ h ↦ mul_mono h le_rfl⟩

/-- The distinguished combinator `ordBComb` satisfies `IsOrdBElement`. -/
theorem isOrdBElement_ordBComb : IsOrdBElement (ordBComb : A) :=
  ordBComb_mul_le

/-- The distinguished combinator `ordWComb` satisfies `IsOrdWElement`. -/
theorem isOrdWElement_ordWComb : IsOrdWElement (ordWComb : A) :=
  ordWComb_mul_le

/-- The distinguished combinator `ordIComb` satisfies `IsOrdIElement`. -/
theorem isOrdIElement_ordIComb : IsOrdIElement (ordIComb : A) :=
  ordIComb_mul_le

end PartiallyOrderedBWIAlgebra

namespace BWITerm

section OrderedEvaluation

variable {V W A : Type*} [PartiallyOrderedBWIAlgebra A]

/-- Evaluation of a $\mathbf{BWI}$-term in a partially ordered $\mathbf{BWI}$-algebra `A` under a
variable assignment `val : V → A`. -/
def ordEval (val : V → A) : BWITerm V → A
  | var x => val x
  | bConst => PartiallyOrderedBWIAlgebra.ordBComb
  | wConst => PartiallyOrderedBWIAlgebra.ordWComb
  | iConst => PartiallyOrderedBWIAlgebra.ordIComb
  | app u v => ordEval val u * ordEval val v

@[simp, grind =]
theorem ordEval_var (val : V → A) (x : V) : (var x).ordEval val = val x := rfl

@[simp, grind =]
theorem ordEval_bConst (val : V → A) :
    (bConst : BWITerm V).ordEval val = PartiallyOrderedBWIAlgebra.ordBComb := rfl

@[simp, grind =]
theorem ordEval_wConst (val : V → A) :
    (wConst : BWITerm V).ordEval val = PartiallyOrderedBWIAlgebra.ordWComb := rfl

@[simp, grind =]
theorem ordEval_iConst (val : V → A) :
    (iConst : BWITerm V).ordEval val = PartiallyOrderedBWIAlgebra.ordIComb := rfl

@[simp, grind =]
theorem ordEval_mul (val : V → A) (u v : BWITerm V) :
    (u * v).ordEval val = u.ordEval val * v.ordEval val := rfl

/-- Compatibility of `BWITerm.ordEval` with functorial variable renaming. -/
theorem ordEval_mapVars (val : W → A) (f : V → W) (t : BWITerm V) :
    (t.mapVars f).ordEval val = t.ordEval (val ∘ f) := by
  induction t <;> simp [*]

/-- Compatibility of `BWITerm.ordEval` with simultaneous term substitution. -/
theorem ordEval_bindVars (val : W → A) (σ : V → BWITerm W) (t : BWITerm V) :
    (t.bindVars σ).ordEval val = t.ordEval (fun x ↦ (σ x).ordEval val) := by
  induction t <;> simp [*]

end OrderedEvaluation

/-- Interpretation $t^{\mathcal{A}}$ of a closed $\mathbf{BWI}$-term (`BWITerm Empty`) in a
partially ordered $\mathbf{BWI}$-algebra `A`. -/
def ordInterp (A : Type*) [PartiallyOrderedBWIAlgebra A] (t : BWITerm Empty) : A :=
  t.ordEval Empty.elim

/-- Definitional expansion of `BWITerm.ordInterp`. -/
lemma ordInterp_def (A : Type*) [PartiallyOrderedBWIAlgebra A] (t : BWITerm Empty) :
    t.ordInterp A = t.ordEval Empty.elim := rfl

section OrderedInterpretation

variable {V A : Type*} [PartiallyOrderedBWIAlgebra A]

@[simp, grind =]
theorem ordInterp_bConst :
    (bConst : BWITerm Empty).ordInterp A = PartiallyOrderedBWIAlgebra.ordBComb := rfl

@[simp, grind =]
theorem ordInterp_wConst :
    (wConst : BWITerm Empty).ordInterp A = PartiallyOrderedBWIAlgebra.ordWComb := rfl

@[simp, grind =]
theorem ordInterp_iConst :
    (iConst : BWITerm Empty).ordInterp A = PartiallyOrderedBWIAlgebra.ordIComb := rfl

@[simp, grind =]
theorem ordInterp_mul (u v : BWITerm Empty) :
    (u * v).ordInterp A = u.ordInterp A * v.ordInterp A := rfl

/-- Evaluating an embedded closed $\mathbf{BWI}$-term under any assignment agrees with
`BWITerm.ordInterp`. -/
theorem ordEval_castEmpty (val : V → A) (t : BWITerm Empty) :
    (t.castEmpty).ordEval val = t.ordInterp A := by
  rw [castEmpty_def, ordEval_mapVars, ordInterp_def]
  congr 1
  funext e
  exact e.elim

/-- Soundness of one-step weak reduction in any partially ordered $\mathbf{BWI}$-algebra:
$u \to_w v$ implies `u.ordEval val ≤ v.ordEval val`. -/
theorem ordEval_le_of_weakStep (val : V → A) {u v : BWITerm V} (h : WeakStep u v) :
    u.ordEval val ≤ v.ordEval val := by
  induction h with
  | stepB x y z =>
    exact PartiallyOrderedBWIAlgebra.ordBComb_mul_le
      (x.ordEval val) (y.ordEval val) (z.ordEval val)
  | stepW x y =>
    exact PartiallyOrderedBWIAlgebra.ordWComb_mul_le (x.ordEval val) (y.ordEval val)
  | stepI x =>
    exact PartiallyOrderedBWIAlgebra.ordIComb_mul_le (x.ordEval val)
  | appLeft w _ ih =>
    exact PartiallyOrderedBWIAlgebra.mul_mono ih le_rfl
  | appRight w _ ih =>
    exact PartiallyOrderedBWIAlgebra.mul_mono le_rfl ih

/-- Monotone soundness of multi-step weak reduction in any partially ordered $\mathbf{BWI}$-algebra:
$u \to_w^* v$ implies `u.ordEval val ≤ v.ordEval val`. -/
theorem ordEval_le_of_weakRed (val : V → A) {u v : BWITerm V} (h : WeakRed u v) :
    u.ordEval val ≤ v.ordEval val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (ordEval_le_of_weakStep val hstep)

end OrderedInterpretation

/-! ### Syntactic mutual-reducibility quotient poset `BWIPoset` -/

/-- Mutual multi-step weak reducibility ($u \to_w^* v$ and $v \to_w^* u$) on `BWITerm V`. -/
def MutWeakRed {V : Type*} (u v : BWITerm V) : Prop :=
  WeakRed u v ∧ WeakRed v u

/-- Definitional expansion of `BWITerm.MutWeakRed`. -/
lemma mutWeakRed_def {V : Type*} (u v : BWITerm V) :
    MutWeakRed u v = (WeakRed u v ∧ WeakRed v u) := rfl

@[simp, grind =]
theorem mutWeakRed_iff {V : Type*} {u v : BWITerm V} :
    MutWeakRed u v ↔ WeakRed u v ∧ WeakRed v u := Iff.rfl

/-- Equivalence setoid on `BWITerm V` induced by mutual multi-step weak reducibility. -/
def mutRedSetoid (V : Type*) : Setoid (BWITerm V) where
  r := MutWeakRed
  iseqv := {
    refl u := ⟨WeakRed.refl u, WeakRed.refl u⟩
    symm h := ⟨h.2, h.1⟩
    trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  }

end BWITerm

/-- The syntactic mutual-reducibility poset of $\mathbf{BWI}$-terms over `V`, formed as the quotient
of `BWITerm V` by mutual weak reducibility $u \to_w^* v \wedge v \to_w^* u$ and ordered by
$[u] \le [v] \iff u \to_w^* v$. -/
def BWIPoset (V : Type*) : Type _ :=
  Quotient (BWITerm.mutRedSetoid V)

namespace BWIPoset

variable {V : Type*}

/-- Quotient class `[t]` of a $\mathbf{BWI}$-term `t : BWITerm V` modulo mutual weak
reducibility. -/
def mk (t : BWITerm V) : BWIPoset V :=
  Quotient.mk (BWITerm.mutRedSetoid V) t

/-- Definitional expansion of `BWIPoset.mk`. -/
lemma mk_def (t : BWITerm V) : mk t = Quotient.mk (BWITerm.mutRedSetoid V) t := rfl

/-- Surjectivity of `BWIPoset.mk`: every element of `BWIPoset V` is represented by a
$\mathbf{BWI}$-term. -/
theorem exists_rep (q : BWIPoset V) : ∃ t : BWITerm V, mk t = q :=
  Quotient.exists_rep q

@[simp, grind =]
theorem mk_eq_mk_iff {u v : BWITerm V} :
    mk u = mk v ↔ BWITerm.WeakRed u v ∧ BWITerm.WeakRed v u :=
  ⟨Quotient.exact, fun h ↦ @Quotient.sound _ (BWITerm.mutRedSetoid V) u v h⟩

/-- Binary application on `BWIPoset V` induced by term application. -/
instance instMul : Mul (BWIPoset V) where
  mul := Quotient.lift₂ (fun u v ↦ mk (u * v)) fun _ _ _ _ hu hv ↦
    Quotient.sound ⟨hu.1.mul hv.1, hu.2.mul hv.2⟩

@[simp, grind =]
theorem mk_mul_mk (u v : BWITerm V) : mk u * mk v = mk (u * v) := rfl

/-- Partial order on `BWIPoset V` induced by multi-step weak reduction
$[u] \le [v] \iff u \to_w^* v$. -/
instance instPartialOrder : PartialOrder (BWIPoset V) where
  le := Quotient.lift₂ BWITerm.WeakRed fun _ _ _ _ hu hv ↦
    propext ⟨fun h ↦ hu.2.trans (h.trans hv.1), fun h ↦ hu.1.trans (h.trans hv.2)⟩
  le_refl := Quotient.ind fun u ↦ BWITerm.WeakRed.refl u
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ huv hvw ↦ huv.trans hvw
  le_antisymm := Quotient.ind₂ fun _ _ huv hvu ↦ Quotient.sound ⟨huv, hvu⟩

@[simp, grind =]
theorem mk_le_mk_iff {u v : BWITerm V} : mk u ≤ mk v ↔ BWITerm.WeakRed u v := Iff.rfl

/-- Canonical partially ordered $\mathbf{BWI}$-algebra structure on the syntactic quotient poset
`BWIPoset V`. -/
instance instPartiallyOrderedBWIAlgebra : PartiallyOrderedBWIAlgebra (BWIPoset V) where
  mul_mono := Quotient.ind₂ fun _ _ ↦ Quotient.ind₂ fun _ _ hu hv ↦ hu.mul hv
  ordBComb := mk BWITerm.bConst
  ordWComb := mk BWITerm.wConst
  ordIComb := mk BWITerm.iConst
  ordBComb_mul_le := Quotient.ind₂ fun x y ↦ Quotient.ind fun z ↦
    (BWITerm.WeakStep.stepB x y z).to_weakRed
  ordWComb_mul_le := Quotient.ind₂ fun x y ↦ (BWITerm.WeakStep.stepW x y).to_weakRed
  ordIComb_mul_le := Quotient.ind fun x ↦ (BWITerm.WeakStep.stepI x).to_weakRed

@[simp]
theorem ordBComb_eq :
    (PartiallyOrderedBWIAlgebra.ordBComb : BWIPoset V) = mk BWITerm.bConst := rfl

@[simp]
theorem ordWComb_eq :
    (PartiallyOrderedBWIAlgebra.ordWComb : BWIPoset V) = mk BWITerm.wConst := rfl

@[simp]
theorem ordIComb_eq :
    (PartiallyOrderedBWIAlgebra.ordIComb : BWIPoset V) = mk BWITerm.iConst := rfl

/-- Evaluating any `t : BWITerm V` in `BWIPoset V` under `x ↦ mk (var x)` recovers `mk t`. -/
@[simp, grind =]
theorem ordEval_mk_var (t : BWITerm V) :
    t.ordEval (fun x ↦ mk (BWITerm.var x)) = mk t := by
  induction t <;> simp [*]

/-- The closed interpretation `t.ordInterp (BWIPoset V)` equals `mk t.castEmpty`. -/
@[simp]
theorem ordInterp_eq_mk_castEmpty (t : BWITerm Empty) :
    t.ordInterp (BWIPoset V) = mk t.castEmpty := by
  rw [← BWITerm.ordEval_castEmpty (fun x : V ↦ mk (BWITerm.var x)) t, ordEval_mk_var]

/-- The distinguished combinators `ordBComb` and `ordIComb` are distinct in `BWIPoset V`. -/
theorem ordBComb_ne_ordIComb :
    (PartiallyOrderedBWIAlgebra.ordBComb : BWIPoset V) ≠ PartiallyOrderedBWIAlgebra.ordIComb := by
  simp

/-- The syntactic poset `BWIPoset V` is nontrivial for every variable type `V`. -/
instance instNontrivial : Nontrivial (BWIPoset V) :=
  ⟨PartiallyOrderedBWIAlgebra.ordBComb, PartiallyOrderedBWIAlgebra.ordIComb, ordBComb_ne_ordIComb⟩

/-- Strict order witness $[\mathbf{I} \mathbf{B}] < [\mathbf{B}]$ showing that the partial order on
`BWIPoset V` is non-discrete. -/
theorem mk_iConst_mul_bConst_lt_mk_bConst :
    mk (BWITerm.iConst * BWITerm.bConst : BWITerm V) < mk BWITerm.bConst := by
  rw [lt_iff_le_not_ge, mk_le_mk_iff, mk_le_mk_iff, BWITerm.weakRed_bConst_iff]
  exact ⟨(BWITerm.WeakStep.stepI BWITerm.bConst).to_weakRed, by simp⟩

end BWIPoset

/-! ### Turing-type fixed-point combinators and ordered $\mathbf{BWI}$-algebras -/

namespace BWITerm

/-- A closed $\mathbf{BWI}$-term `Θ : BWITerm Empty` is a Turing-type fixed-point combinator if
$\Theta x \to_w^* x (\Theta x)$ for a fresh variable symbol `x`. -/
def IsTuringFPC (Θ : BWITerm Empty) : Prop :=
  WeakRed (Θ.castEmpty * var ()) (var () * (Θ.castEmpty * var ()))

/-- Definitional expansion of `BWITerm.IsTuringFPC`. -/
lemma isTuringFPC_def (Θ : BWITerm Empty) :
    Θ.IsTuringFPC = WeakRed (Θ.castEmpty * var ()) (var () * (Θ.castEmpty * var ())) := rfl

@[simp, grind =]
theorem isTuringFPC_iff {Θ : BWITerm Empty} :
    Θ.IsTuringFPC ↔ WeakRed (Θ.castEmpty * var ()) (var () * (Θ.castEmpty * var ())) := Iff.rfl

/-- Independence of the fresh variable symbol in `BWITerm.IsTuringFPC`: for any variable `x : V` in
any variable type `V`, `Θ.IsTuringFPC` holds if and only if
$\Theta x \to_w^* x (\Theta x)$ holds in `BWITerm V`. -/
theorem isTuringFPC_iff_of_var {V : Type*} (Θ : BWITerm Empty) (x : V) :
    Θ.IsTuringFPC ↔ WeakRed (Θ.castEmpty * var x) (var x * (Θ.castEmpty * var x)) := by
  constructor
  · intro h
    simpa using h.mapVars (fun _ : Unit ↦ x)
  · intro h
    simpa using h.mapVars (fun _ : V ↦ ())

/-- Every closed Turing-type fixed-point combinator `Θ` satisfies $\Theta u \to_w^* u (\Theta u)$
for every term `u : BWITerm V`. -/
theorem IsTuringFPC.weakRed_mul {V : Type*} {Θ : BWITerm Empty} (hΘ : Θ.IsTuringFPC)
    (u : BWITerm V) : WeakRed (Θ.castEmpty * u) (u * (Θ.castEmpty * u)) := by
  simpa using hΘ.bindVars (fun _ : Unit ↦ u)

/-- Every closed Turing-type fixed-point combinator is in particular a weak-equivalence fixed-point
combinator. -/
theorem IsTuringFPC.weakEq_mul {V : Type*} {Θ : BWITerm Empty} (hΘ : Θ.IsTuringFPC)
    (u : BWITerm V) : WeakEq (Θ.castEmpty * u) (u * (Θ.castEmpty * u)) :=
  (hΘ.weakRed_mul u).to_weakEq

end BWITerm

/-- Curry's fixed-point combinator $Y_{\mathbf{BWI}}$ is not a Turing-type fixed-point combinator in
the $\mathbf{BWI}$-fragment. -/
theorem not_isTuringFPC_curryBWIFPC : ¬ (curryBWIFPC : BWITerm Empty).IsTuringFPC := by
  simpa [BWITerm.isTuringFPC_iff] using not_curryBWIFPC_weakRed ()

/-- If a closed $\mathbf{BWI}$-term `Θ` is a Turing-type fixed-point combinator, then its
interpretation `Θ.ordInterp A` is a $\Theta$-element in every partially ordered
$\mathbf{BWI}$-algebra `A`. -/
theorem isOrdThetaElement_ordInterp_of_isTuringFPC {A : Type*} [PartiallyOrderedBWIAlgebra A]
    {Θ : BWITerm Empty} (hΘ : Θ.IsTuringFPC) : IsOrdThetaElement (Θ.ordInterp A) := by
  intro a
  have h := BWITerm.ordEval_le_of_weakRed (fun _ : Unit ↦ a) hΘ
  simpa [BWITerm.ordEval_castEmpty] using h

/-- Existence of a closed Turing-type fixed-point combinator implies that every partially ordered
$\mathbf{BWI}$-algebra has a $\Theta$-element. -/
theorem hasOrdThetaElement_of_isTuringFPC (A : Type*) [PartiallyOrderedBWIAlgebra A]
    {Θ : BWITerm Empty} (hΘ : Θ.IsTuringFPC) : HasOrdThetaElement A :=
  ⟨Θ.ordInterp A, isOrdThetaElement_ordInterp_of_isTuringFPC hΘ⟩

/-- A closed $\mathbf{BWI}$-term `Θ` is a Turing-type fixed-point combinator if and only if its
interpretation in the syntactic poset `BWIPoset Unit` is a $\Theta$-element. -/
theorem isOrdThetaElement_ordInterp_bwiposet_iff_isTuringFPC (Θ : BWITerm Empty) :
    IsOrdThetaElement (Θ.ordInterp (BWIPoset Unit)) ↔ Θ.IsTuringFPC := by
  refine ⟨fun h ↦ ?_, isOrdThetaElement_ordInterp_of_isTuringFPC⟩
  have hvar := h (BWIPoset.mk (BWITerm.var ()))
  simpa [BWITerm.isTuringFPC_iff] using hvar

/-- In `BWIPoset Unit`, the interpretation of Curry's combinator $Y_{\mathbf{BWI}}$ is not a
$\Theta$-element. -/
theorem not_isOrdThetaElement_ordInterp_curryBWIFPC :
    ¬ IsOrdThetaElement ((curryBWIFPC : BWITerm Empty).ordInterp (BWIPoset Unit)) := by
  rw [isOrdThetaElement_ordInterp_bwiposet_iff_isTuringFPC]
  exact not_isTuringFPC_curryBWIFPC

section OpenProblemEquivalence

/-- Open syntactic problem asking whether the $\mathbf{BWI}$-fragment admits a closed Turing-type
fixed-point combinator $\Theta$ satisfying $\Theta x \to_w^* x (\Theta x)$. -/
def TuringBWIProblem : Prop :=
  ∃ Θ : BWITerm Empty, Θ.IsTuringFPC

/-- Definitional expansion of `CombinatoryLogic.TuringBWIProblem`. -/
lemma turingBWIProblem_def : TuringBWIProblem = ∃ Θ : BWITerm Empty, Θ.IsTuringFPC := rfl

@[simp, grind =]
theorem turingBWIProblem_iff : TuringBWIProblem ↔ ∃ Θ : BWITerm Empty, Θ.IsTuringFPC := Iff.rfl

/-- Open algebraic problem asking whether every partially ordered $\mathbf{BWI}$-algebra (in a given
universe `u`) possesses a $\Theta$-element. -/
def AlgebraicTuringBWIProblem.{u} : Prop :=
  ∀ (A : Type u) [PartiallyOrderedBWIAlgebra A], HasOrdThetaElement A

/-- Definitional expansion of `CombinatoryLogic.AlgebraicTuringBWIProblem`. -/
lemma algebraicTuringBWIProblem_def.{u} :
    AlgebraicTuringBWIProblem.{u} =
      ∀ (A : Type u) [PartiallyOrderedBWIAlgebra A], HasOrdThetaElement A := rfl

@[simp, grind =]
theorem algebraicTuringBWIProblem_iff.{u} :
    AlgebraicTuringBWIProblem.{u} ↔
      ∀ (A : Type u) [PartiallyOrderedBWIAlgebra A], HasOrdThetaElement A := Iff.rfl

/-- Strict upper bound on `ℕ`-indices of variables occurring in a `BWITerm (ULift ℕ)`. -/
private def maxVarBound.{u} : BWITerm (ULift.{u} ℕ) → ℕ
  | .var x => x.down + 1
  | .bConst => 0
  | .wConst => 0
  | .iConst => 0
  | .app s t => maxVarBound s + maxVarBound t

/-- Erasure of all variable leaves of a term to `bConst`, producing a closed `BWITerm Empty`. -/
private def closeAll {V : Type*} : BWITerm V → BWITerm Empty
  | .var _ => .bConst
  | .bConst => .bConst
  | .wConst => .wConst
  | .iConst => .iConst
  | .app s t => closeAll s * closeAll t

private lemma bindVars_eq_castEmpty_closeAll.{u} (t : BWITerm (ULift.{u} ℕ)) (m : ℕ)
    (hm : maxVarBound t ≤ m) :
    t.bindVars (fun y : ULift.{u} ℕ ↦ if y.down = m then BWITerm.var () else BWITerm.bConst) =
      (closeAll t).castEmpty := by
  induction t with
  | var x =>
    simp only [maxVarBound] at hm
    have hne : x.down ≠ m := by omega
    simp [closeAll, hne]
  | bConst | wConst | iConst => rfl
  | app s r ihs ihr =>
    simp only [maxVarBound] at hm
    have hs : maxVarBound s ≤ m := by omega
    have hr : maxVarBound r ≤ m := by omega
    simp [closeAll, ihs hs, ihr hr]

/-- Existence of a $\Theta$-element in the countably-infinitely-generated syntactic poset
`BWIPoset (ULift ℕ)` is equivalent to existence of a closed Turing-type fixed-point combinator. -/
theorem exists_isTuringFPC_iff_hasOrdThetaElement_bwiposet.{u} :
    (∃ Θ : BWITerm Empty, Θ.IsTuringFPC) ↔ HasOrdThetaElement (BWIPoset (ULift.{u} ℕ)) := by
  refine ⟨fun ⟨Θ, hΘ⟩ ↦ hasOrdThetaElement_of_isTuringFPC _ hΘ, fun ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := BWIPoset.exists_rep q
  let m := maxVarBound t
  have hred : BWITerm.WeakRed (t * BWITerm.var (ULift.up m))
      (BWITerm.var (ULift.up m) * (t * BWITerm.var (ULift.up m))) :=
    hq (BWIPoset.mk (BWITerm.var (ULift.up m)))
  let σ : ULift.{u} ℕ → BWITerm Unit :=
    fun y ↦ if y.down = m then BWITerm.var () else BWITerm.bConst
  have hsub := hred.bindVars σ
  have ht : t.bindVars σ = (closeAll t).castEmpty :=
    bindVars_eq_castEmpty_closeAll t m (Nat.le_refl m)
  have hm : (BWITerm.var (ULift.up m)).bindVars σ = BWITerm.var () := by
    simp [σ]
  refine ⟨closeAll t, ?_⟩
  rw [BWITerm.isTuringFPC_iff]
  simpa [ht, hm] using hsub

/-- Equivalence between the syntactic open problem (`CombinatoryLogic.TuringBWIProblem`) and its
partially ordered algebraic formulation (`CombinatoryLogic.AlgebraicTuringBWIProblem`). -/
theorem turingBWIProblem_iff_algebraicTuringBWIProblem.{u} :
    TuringBWIProblem ↔ AlgebraicTuringBWIProblem.{u} := by
  rw [turingBWIProblem_iff, algebraicTuringBWIProblem_iff]
  exact ⟨fun ⟨Θ, hΘ⟩ A _ ↦ hasOrdThetaElement_of_isTuringFPC A hΘ,
    fun h ↦ exists_isTuringFPC_iff_hasOrdThetaElement_bwiposet.mpr
      (h (BWIPoset (ULift.{u} ℕ)))⟩

end OpenProblemEquivalence

/-! ### Labelled binary RHS trees and permutative effects -/

/-- Labelled binary tree representing the constant-free right-hand side $t$ of an $n$-ary
combinator reduction rule $\mathbf{X} x_1 \cdots x_n \to_w t$, with leaves in `Fin n`. -/
inductive CombinatorRHS (n : ℕ) : Type
  /-- Variable leaf corresponding to the `(i + 1)`-th formal parameter $x_{i+1}$. -/
  | leaf (i : Fin n) : CombinatorRHS n
  /-- Binary left-associative application node. -/
  | app (u v : CombinatorRHS n) : CombinatorRHS n
  deriving DecidableEq

namespace CombinatorRHS

variable {n : ℕ}

/-- Left-associative binary application `u * v` on `CombinatorRHS n`. -/
instance instMul : Mul (CombinatorRHS n) := ⟨app⟩

/-- Default inhabitant `leaf 0` of `CombinatorRHS (n + 1)`. -/
instance instInhabited : Inhabited (CombinatorRHS (n + 1)) := ⟨leaf 0⟩

attribute [nolint simpNF] CombinatorRHS.app.injEq CombinatorRHS.app.sizeOf_spec

@[simp, grind =] theorem app_eq_mul (u v : CombinatorRHS n) : u.app v = u * v := rfl

@[simp, grind =]
theorem mul_inj {u₁ v₁ u₂ v₂ : CombinatorRHS n} : u₁ * v₁ = u₂ * v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  of_eq (app.injEq u₁ v₁ u₂ v₂)

/-- Left-to-right sequence of leaf indices occurring in a combinator right-hand side tree. -/
def leafOrder : CombinatorRHS n → List (Fin n)
  | leaf i => [i]
  | app u v => leafOrder u ++ leafOrder v

@[simp, grind =] theorem leafOrder_leaf (i : Fin n) : (leaf i).leafOrder = [i] := rfl
@[simp, grind =]
theorem leafOrder_mul (u v : CombinatorRHS n) :
    (u * v).leafOrder = u.leafOrder ++ v.leafOrder := rfl

end CombinatorRHS

/-- A combinator right-hand side `t : CombinatorRHS n` has a permutative effect if for some `i < j`
in `Fin n`, an occurrence of `j` precedes an occurrence of `i` in `t.leafOrder`. -/
def HasPermutativeEffect {n : ℕ} (t : CombinatorRHS n) : Prop :=
  ∃ l₁ l₂ l₃ : List (Fin n), ∃ i j : Fin n, i < j ∧ t.leafOrder = l₁ ++ j :: l₂ ++ i :: l₃

lemma hasPermutativeEffect_def {n : ℕ} (t : CombinatorRHS n) :
    HasPermutativeEffect t =
      ∃ l₁ l₂ l₃ : List (Fin n), ∃ i j : Fin n, i < j ∧ t.leafOrder = l₁ ++ j :: l₂ ++ i :: l₃ :=
  rfl

@[simp, grind =]
theorem hasPermutativeEffect_iff {n : ℕ} {t : CombinatorRHS n} :
    HasPermutativeEffect t ↔
      ∃ l₁ l₂ l₃ : List (Fin n), ∃ i j : Fin n, i < j ∧ t.leafOrder = l₁ ++ j :: l₂ ++ i :: l₃ :=
  Iff.rfl

private lemma not_pairwise_of_inversion {n : ℕ} :
    ∀ (l₁ l₂ l₃ : List (Fin n)) {i j : Fin n},
      i < j → ¬ (l₁ ++ j :: l₂ ++ i :: l₃).Pairwise (· ≤ ·)
  | [], l₂, l₃, _, _, hij, .cons hall _ =>
    Nat.not_le_of_gt hij (hall _ (List.mem_append_right l₂ List.mem_cons_self))
  | _ :: xs, l₂, l₃, _, _, hij, .cons _ htail =>
    not_pairwise_of_inversion xs l₂ l₃ hij htail

private lemma exists_lt_split_of_not_forall_le {n : ℕ} (x : Fin n) :
    ∀ {xs : List (Fin n)}, ¬ (∀ a ∈ xs, x ≤ a) →
      ∃ l₂ l₃ : List (Fin n), ∃ i : Fin n, i < x ∧ xs = l₂ ++ i :: l₃
  | [], h => False.elim (h fun _ hm ↦ nomatch hm)
  | a :: xs, h =>
    if hxa : x ≤ a then
      let ⟨l₂, l₃, i, hi, hxs⟩ := exists_lt_split_of_not_forall_le x fun hall ↦
        h fun | _, .head _ => hxa | b, .tail _ hb => hall b hb
      ⟨a :: l₂, l₃, i, hi, congrArg (a :: ·) hxs⟩
    else ⟨[], xs, a, Nat.lt_of_not_le hxa, rfl⟩

private lemma exists_inversion_of_not_pairwise {n : ℕ} :
    ∀ {l : List (Fin n)}, ¬ l.Pairwise (· ≤ ·) →
      ∃ l₁ l₂ l₃ : List (Fin n), ∃ i j : Fin n, i < j ∧ l = l₁ ++ j :: l₂ ++ i :: l₃
  | [], h => False.elim (h .nil)
  | x :: xs, h => by
    by_cases hxs : xs.Pairwise (· ≤ ·)
    · obtain ⟨l₂, l₃, i, hi, hsplit⟩ :=
        exists_lt_split_of_not_forall_le x fun hall ↦ h (.cons hall hxs)
      exact ⟨[], l₂, l₃, i, x, hi, congrArg (x :: ·) hsplit⟩
    · obtain ⟨l₁, l₂, l₃, i, j, hij, hsplit⟩ := exists_inversion_of_not_pairwise hxs
      exact ⟨x :: l₁, l₂, l₃, i, j, hij, congrArg (x :: ·) hsplit⟩

/-- A combinator right-hand side `t` has a permutative effect if and only if `t.leafOrder` is not
pairwise non-decreasing. -/
theorem hasPermutativeEffect_iff_not_pairwise {n : ℕ} {t : CombinatorRHS n} :
    HasPermutativeEffect t ↔ ¬ t.leafOrder.Pairwise (· ≤ ·) :=
  ⟨fun ⟨l₁, l₂, l₃, _, _, hij, h⟩ hp ↦ not_pairwise_of_inversion l₁ l₂ l₃ hij (h ▸ hp),
    exists_inversion_of_not_pairwise⟩

/-- Decidability of `CombinatoryLogic.HasPermutativeEffect` via pairwise non-decreasing leaf
order. -/
instance instDecidablePredHasPermutativeEffect {n : ℕ} :
    DecidablePred (HasPermutativeEffect (n := n)) :=
  fun t ↦ decidable_of_iff (¬ t.leafOrder.Pairwise (· ≤ ·))
    hasPermutativeEffect_iff_not_pairwise.symm

/-- Right-hand side binary tree $x_1 (x_2 x_3)$ of $\mathbf{B} x_1 x_2 x_3 \to_w x_1 (x_2 x_3)$. -/
def bRHSTree : CombinatorRHS 3 := .leaf 0 * (.leaf 1 * .leaf 2)
lemma bRHSTree_def : bRHSTree = .leaf 0 * (.leaf 1 * .leaf 2) := rfl
/-- Right-hand side binary tree $x_1 x_1$ of $\mathbf{M} x_1 \to_w x_1 x_1$. -/
def mRHSTree : CombinatorRHS 1 := .leaf 0 * .leaf 0
lemma mRHSTree_def : mRHSTree = .leaf 0 * .leaf 0 := rfl
/-- Right-hand side binary tree $x_1$ of $\mathbf{I} x_1 \to_w x_1$. -/
def iRHSTree : CombinatorRHS 1 := .leaf 0
lemma iRHSTree_def : iRHSTree = .leaf 0 := rfl
/-- Right-hand side binary tree $x_1 x_2 x_2$ of $\mathbf{W} x_1 x_2 \to_w x_1 x_2 x_2$. -/
def wRHSTree : CombinatorRHS 2 := .leaf 0 * .leaf 1 * .leaf 1
lemma wRHSTree_def : wRHSTree = .leaf 0 * .leaf 1 * .leaf 1 := rfl
/-- Right-hand side binary tree $x_1 x_3 x_2$ of $\mathbf{C} x_1 x_2 x_3 \to_w x_1 x_3 x_2$. -/
def cRHSTree : CombinatorRHS 3 := .leaf 0 * .leaf 2 * .leaf 1
lemma cRHSTree_def : cRHSTree = .leaf 0 * .leaf 2 * .leaf 1 := rfl
/-- Right-hand side tree $x_1 x_3 (x_2 x_3)$ of $\mathbf{S} x_1 x_2 x_3 \to_w x_1 x_3 (x_2 x_3)$. -/
def sRHSTree : CombinatorRHS 3 := .leaf 0 * .leaf 2 * (.leaf 1 * .leaf 2)
lemma sRHSTree_def : sRHSTree = .leaf 0 * .leaf 2 * (.leaf 1 * .leaf 2) := rfl

/-- The reduction rule of $\mathbf{B}$ has no permutative effect. -/
theorem not_hasPermutativeEffect_bRHSTree : ¬ HasPermutativeEffect bRHSTree := by decide
/-- The reduction rule of $\mathbf{M}$ has no permutative effect. -/
theorem not_hasPermutativeEffect_mRHSTree : ¬ HasPermutativeEffect mRHSTree := by decide
/-- The reduction rule of $\mathbf{I}$ has no permutative effect. -/
theorem not_hasPermutativeEffect_iRHSTree : ¬ HasPermutativeEffect iRHSTree := by decide
/-- The reduction rule of $\mathbf{W}$ has no permutative effect. -/
theorem not_hasPermutativeEffect_wRHSTree : ¬ HasPermutativeEffect wRHSTree := by decide
/-- The reduction rule of $\mathbf{C}$ has a permutative effect. -/
theorem hasPermutativeEffect_cRHSTree : HasPermutativeEffect cRHSTree := by decide
/-- The reduction rule of $\mathbf{S}$ has a permutative effect. -/
theorem hasPermutativeEffect_sRHSTree : HasPermutativeEffect sRHSTree := by decide

/-! ### Turing's fixed-point combinator in the $\mathbf{BSWI}$-fragment -/

/-- Applicative terms of the $\mathbf{BSWI}$-fragment over `V`, generated freely by variables and
combinator constants $\mathbf{B}$, $\mathbf{S}$, $\mathbf{W}$, $\mathbf{I}$ under application. -/
inductive BSWITerm (V : Type*) : Type _
  /-- Variable leaf labeled by `x : V`. -/
  | var (x : V) : BSWITerm V
  /-- The composition combinator constant $\mathbf{B}$. -/
  | bConst : BSWITerm V
  /-- The fusion combinator constant $\mathbf{S}$. -/
  | sConst : BSWITerm V
  /-- The duplication combinator constant $\mathbf{W}$. -/
  | wConst : BSWITerm V
  /-- The identity combinator constant $\mathbf{I}$. -/
  | iConst : BSWITerm V
  /-- Binary left-associative term application. -/
  | app (u v : BSWITerm V) : BSWITerm V
  deriving DecidableEq

namespace BSWITerm

variable {V : Type*}

/-- Left-associative binary application `u * v` on `BSWITerm V`. -/
instance instMul : Mul (BSWITerm V) := ⟨app⟩

/-- Default inhabitant `bConst` of `BSWITerm V`. -/
instance instInhabited : Inhabited (BSWITerm V) := ⟨bConst⟩

attribute [nolint simpNF] BSWITerm.app.injEq BSWITerm.app.sizeOf_spec

@[simp, grind =] theorem app_eq_mul (u v : BSWITerm V) : u.app v = u * v := rfl
@[simp, grind =]
theorem mul_inj {u₁ v₁ u₂ v₂ : BSWITerm V} : u₁ * v₁ = u₂ * v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  of_eq (app.injEq u₁ v₁ u₂ v₂)

/-- One-step weak reduction $u \to_w v$ on $\mathbf{BSWI}$-terms, generated by
$\mathbf{B} x y z \to_w x (y z)$, $\mathbf{S} x y z \to_w x z (y z)$,
$\mathbf{W} x y \to_w x y y$, and $\mathbf{I} x \to_w x$ closed under application contexts. -/
inductive WeakStep : BSWITerm V → BSWITerm V → Prop
  /-- Contraction $\mathbf{B} x y z \to_w x (y z)$. -/
  | stepB (x y z : BSWITerm V) : WeakStep (bConst * x * y * z) (x * (y * z))
  /-- Contraction $\mathbf{S} x y z \to_w x z (y z)$. -/
  | stepS (x y z : BSWITerm V) : WeakStep (sConst * x * y * z) (x * z * (y * z))
  /-- Contraction $\mathbf{W} x y \to_w x y y$. -/
  | stepW (x y : BSWITerm V) : WeakStep (wConst * x * y) (x * y * y)
  /-- Contraction $\mathbf{I} x \to_w x$. -/
  | stepI (x : BSWITerm V) : WeakStep (iConst * x) x
  /-- Left application congruence: $u \to_w u'$ implies $u v \to_w u' v$. -/
  | appLeft {u u' : BSWITerm V} (v : BSWITerm V) : WeakStep u u' → WeakStep (u * v) (u' * v)
  /-- Right application congruence: $v \to_w v'$ implies $u v \to_w u v'$. -/
  | appRight (u : BSWITerm V) {v v' : BSWITerm V} : WeakStep v v' → WeakStep (u * v) (u * v')

/-- Multi-step weak reduction $u \to_w^* v$ on $\mathbf{BSWI}$-terms, defined as the reflexive
transitive closure of `BSWITerm.WeakStep`. -/
def WeakRed : BSWITerm V → BSWITerm V → Prop := Relation.ReflTransGen WeakStep
lemma weakRed_def : (WeakRed : BSWITerm V → BSWITerm V → Prop) = Relation.ReflTransGen WeakStep :=
  rfl

end BSWITerm

/-- Half-combinator $\theta = \mathbf{B} (\mathbf{S} \mathbf{I}) (\mathbf{W} \mathbf{I})$ of
Turing's fixed-point combinator in the $\mathbf{BSWI}$-fragment. -/
def turingHalf {V : Type*} : BSWITerm V := .bConst * (.sConst * .iConst) * (.wConst * .iConst)
lemma turingHalf_def {V : Type*} :
    (turingHalf : BSWITerm V) = .bConst * (.sConst * .iConst) * (.wConst * .iConst) := rfl

/-- Turing's fixed-point combinator
$\Theta = \theta \theta = \mathbf{B} (\mathbf{S} \mathbf{I}) (\mathbf{W} \mathbf{I})
(\mathbf{B} (\mathbf{S} \mathbf{I}) (\mathbf{W} \mathbf{I}))$ in the $\mathbf{BSWI}$-fragment. -/
def turingFPC {V : Type*} : BSWITerm V := turingHalf * turingHalf
lemma turingFPC_def {V : Type*} : (turingFPC : BSWITerm V) = turingHalf * turingHalf := rfl

/-- Turing's fixed-point combinator $\Theta = \theta \theta$ satisfies directional multi-step weak
reduction $\Theta u \to_w^* u (\Theta u)$ for every $\mathbf{BSWI}$-term `u`. -/
theorem turingFPC_mul_weakRed {V : Type*} (u : BSWITerm V) :
    BSWITerm.WeakRed (turingFPC * u) (u * (turingFPC * u)) := by
  refine .head (.appLeft u (.stepB (.sConst * .iConst) (.wConst * .iConst) turingHalf)) ?_
  refine .head (.stepS .iConst (.wConst * .iConst * turingHalf) u) ?_
  refine .head (.appLeft _ (.stepI u)) ?_
  refine .head (.appRight u (.appLeft u (.stepW .iConst turingHalf))) ?_
  exact .single (.appRight u (.appLeft u (.appLeft turingHalf (.stepI turingHalf))))

/-- Turing's fixed-point combinator $\Theta = \theta \theta$ reduces $\Theta x \to_w^* x (\Theta x)$
for every variable `x : V` in the $\mathbf{BSWI}$-fragment. -/
theorem turingFPC_var_weakRed {V : Type*} (x : V) :
    BSWITerm.WeakRed (turingFPC * .var x) (.var x * (turingFPC * .var x)) :=
  turingFPC_mul_weakRed (.var x)

end CombinatoryLogic
