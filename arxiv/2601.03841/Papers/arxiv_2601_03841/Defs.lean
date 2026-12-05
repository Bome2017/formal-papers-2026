module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.FixedPoint.ApproximationFixpoint.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.WithBot

/-!
# Core Types and Definitions for DatalogMTL$^\neg$ (`arXiv:2601.03841`)

Shared syntactic and semantic carrier definitions for Samuele Pollaci,
*Fixpoint Semantics for DatalogMTL with Negation* (EPTCS 439, 2026, pp. 263–277;
`arXiv:2601.03841`, Sections 2.2 and 3), strictly scoped inside
`namespace Papers.arxiv_2601_03841`.
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

/-- The two canonical timelines of DatalogMTL$^\neg$: integers $\langle \mathbb{Z}, + \rangle$
and rationals $\langle \mathbb{Q}, + \rangle$. -/
inductive Timeline : Type
  /-- The integer timeline $\langle \mathbb{Z}, + \rangle$. -/
  | int : Timeline
  /-- The rational timeline $\langle \mathbb{Q}, + \rangle$. -/
  | rat : Timeline
  deriving DecidableEq, Repr

/-- Underlying carrier type of a `Timeline` ($\mathbb{Z}$ or $\mathbb{Q}$). -/
@[expose] def Timeline.Carrier : Timeline → Type
  | .int => ℤ
  | .rat => ℚ

/-- A **metric interval** over a linearly ordered timeline $T$ is a nonempty convex (`OrdConnected`)
subset $\delta \subseteq T$ whose greatest lower bound belongs to $T \cup \{-\infty\}$ (`WithBot T`)
and whose least upper bound belongs to $T \cup \{+\infty\}$ (`WithTop T`). -/
structure MetricInterval (T : Type*) [LinearOrder T] where
  /-- Underlying subset of the timeline $T$. -/
  carrier : Set T
  /-- Nonemptiness of the interval. -/
  nonempty' : carrier.Nonempty
  /-- Convexity ($t_1 < t < t_2$ with $t_1, t_2 \in \delta$ implies $t \in \delta$). -/
  ordConnected' : carrier.OrdConnected
  /-- Existence of a greatest lower bound in $T \cup \{-\infty\}$. -/
  exists_isGLB_withBot' : ∃ a : WithBot T, IsGLB (WithBot.some '' carrier) a
  /-- Existence of a least upper bound in $T \cup \{+\infty\}$. -/
  exists_isLUB_withTop' : ∃ b : WithTop T, IsLUB (WithTop.some '' carrier) b

namespace MetricInterval

variable {T : Type*} [LinearOrder T]

/-- Set-like membership coercion `t ∈ δ` for `MetricInterval`. -/
instance instSetLike : SetLike (MetricInterval T) T where
  coe := MetricInterval.carrier
  coe_injective a b h := by cases a; cases b; congr

/-- Extensionality for `MetricInterval`. -/
@[ext]
theorem ext {δ₁ δ₂ : MetricInterval T} (h : ∀ t : T, t ∈ δ₁ ↔ t ∈ δ₂) : δ₁ = δ₂ :=
  SetLike.ext h

/-- Membership characterization for `MetricInterval`. -/
@[simp, grind =]
lemma mem_carrier_iff (δ : MetricInterval T) (t : T) : t ∈ δ.carrier ↔ t ∈ δ := Iff.rfl

/-- Every `MetricInterval` is nonempty. -/
lemma nonempty (δ : MetricInterval T) : (δ : Set T).Nonempty := δ.nonempty'

/-- Every `MetricInterval` is order-connected (convex). -/
lemma ordConnected (δ : MetricInterval T) : (δ : Set T).OrdConnected := δ.ordConnected'

/-- Convexity of a `MetricInterval`: if $t_1, t_2 \in \delta$ and $t_1 < t < t_2$, then
$t \in \delta$. -/
lemma mem_of_lt_of_lt {δ : MetricInterval T} {t₁ t₂ t : T} (h₁ : t₁ ∈ δ) (h₂ : t₂ ∈ δ)
    (hlt₁ : t₁ < t) (hlt₂ : t < t₂) : t ∈ δ :=
  δ.ordConnected.out h₁ h₂ ⟨hlt₁.le, hlt₂.le⟩

/-- An interval $\delta$ is **non-negative** if $t \ge 0$ for all $t \in \delta$. -/
def IsNonneg [Zero T] (δ : MetricInterval T) : Prop :=
  ∀ t : T, t ∈ δ → 0 ≤ t

/-- Unfolding characterization of `MetricInterval.IsNonneg`. -/
@[simp, grind =]
lemma isNonneg_iff [Zero T] (δ : MetricInterval T) :
    δ.IsNonneg ↔ ∀ t : T, t ∈ δ → 0 ≤ t := Iff.rfl

end MetricInterval

/-- A **non-negative metric interval** over a timeline $T$. -/
abbrev NonnegMetricInterval (T : Type*) [LinearOrder T] [Zero T] :=
  { δ : MetricInterval T // δ.IsNonneg }

/-- A **relational atom** $P(\mathbf{s})$ consisting of a predicate symbol $P$ of arity $n$ and
an $n$-tuple of terms over $\tau$. -/
@[ext]
structure RelAtom (Pred : ℕ → Type*) (τ : Type*) where
  /-- Arity of the predicate symbol. -/
  arity : ℕ
  /-- Predicate symbol of arity `arity`. -/
  pred : Pred arity
  /-- Argument tuple of length `arity`. -/
  args : Fin arity → τ

/-- Substitute/map terms inside a `RelAtom`. -/
@[expose] def RelAtom.map {Pred : ℕ → Type*} {τ₁ τ₂ : Type*} (f : τ₁ → τ₂)
    (a : RelAtom Pred τ₁) : RelAtom Pred τ₂ :=
  ⟨a.arity, a.pred, f ∘ a.args⟩

/-- Variables occurring in a `RelAtom` over `Const ⊕ Var`. -/
@[expose] def RelAtom.vars {Pred : ℕ → Type*} {Const Var : Type*} [DecidableEq Var]
    (a : RelAtom Pred (Const ⊕ Var)) : Finset Var :=
  Finset.univ.biUnion fun i ↦
    match a.args i with
    | .inl _ => ∅
    | .inr v => {v}

/-- A **metric atom** of DatalogMTL$^\neg$ over predicates `Pred`, timeline `T`, and terms `τ`. -/
inductive MetricAtom (Pred : ℕ → Type*) (T : Type*) [LinearOrder T] [Zero T] (τ : Type*) : Type _
  | top : MetricAtom Pred T τ
  | bot : MetricAtom Pred T τ
  | rel : RelAtom Pred τ → MetricAtom Pred T τ
  | diamondMinus : NonnegMetricInterval T → MetricAtom Pred T τ → MetricAtom Pred T τ
  | diamondPlus : NonnegMetricInterval T → MetricAtom Pred T τ → MetricAtom Pred T τ
  | boxMinus : NonnegMetricInterval T → MetricAtom Pred T τ → MetricAtom Pred T τ
  | boxPlus : NonnegMetricInterval T → MetricAtom Pred T τ → MetricAtom Pred T τ
  | sinceOp : NonnegMetricInterval T → MetricAtom Pred T τ → MetricAtom Pred T τ →
      MetricAtom Pred T τ
  | untilOp : NonnegMetricInterval T → MetricAtom Pred T τ → MetricAtom Pred T τ →
      MetricAtom Pred T τ

/-- Map a term function across a `MetricAtom`. -/
@[expose] def MetricAtom.map {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T]
    {τ₁ τ₂ : Type*} (f : τ₁ → τ₂) : MetricAtom Pred T τ₁ → MetricAtom Pred T τ₂
  | .top => .top
  | .bot => .bot
  | .rel a => .rel (a.map f)
  | .diamondMinus δ m => .diamondMinus δ (m.map f)
  | .diamondPlus δ m => .diamondPlus δ (m.map f)
  | .boxMinus δ m => .boxMinus δ (m.map f)
  | .boxPlus δ m => .boxPlus δ (m.map f)
  | .sinceOp δ m₁ m₂ => .sinceOp δ (m₁.map f) (m₂.map f)
  | .untilOp δ m₁ m₂ => .untilOp δ (m₁.map f) (m₂.map f)

/-- All variables occurring in a `MetricAtom` over `Const ⊕ Var`. -/
@[expose] def MetricAtom.vars {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] : MetricAtom Pred T (Const ⊕ Var) → Finset Var
  | .top => ∅
  | .bot => ∅
  | .rel a => a.vars
  | .diamondMinus _ m => m.vars
  | .diamondPlus _ m => m.vars
  | .boxMinus _ m => m.vars
  | .boxPlus _ m => m.vars
  | .sinceOp _ m₁ m₂ => m₁.vars ∪ m₂.vars
  | .untilOp _ m₁ m₂ => m₁.vars ∪ m₂.vars

/-- Variables occurring in a `MetricAtom` outside a left operand of $\mathcal{S}$ or
$\mathcal{U}$. -/
@[expose] def MetricAtom.safeVars {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T]
    [Zero T] [DecidableEq Var] : MetricAtom Pred T (Const ⊕ Var) → Finset Var
  | .top => ∅
  | .bot => ∅
  | .rel a => a.vars
  | .diamondMinus _ m => m.safeVars
  | .diamondPlus _ m => m.safeVars
  | .boxMinus _ m => m.safeVars
  | .boxPlus _ m => m.safeVars
  | .sinceOp _ _ m₂ => m₂.safeVars
  | .untilOp _ _ m₂ => m₂.safeVars

/-- A **head atom** of DatalogMTL$^\neg$:
$$M ::= \top \mid P(\mathbf{s}) \mid \boxminus_\delta M \mid \boxplus_\delta M.$$ -/
inductive HeadAtom (Pred : ℕ → Type*) (T : Type*) [LinearOrder T] [Zero T] (τ : Type*) : Type _
  | top : HeadAtom Pred T τ
  | rel : RelAtom Pred τ → HeadAtom Pred T τ
  | boxMinus : NonnegMetricInterval T → HeadAtom Pred T τ → HeadAtom Pred T τ
  | boxPlus : NonnegMetricInterval T → HeadAtom Pred T τ → HeadAtom Pred T τ

/-- Inclusion of `HeadAtom` into `MetricAtom`. -/
@[expose] def HeadAtom.toMetricAtom {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T]
    {τ : Type*} : HeadAtom Pred T τ → MetricAtom Pred T τ
  | .top => .top
  | .rel a => .rel a
  | .boxMinus δ m => .boxMinus δ m.toMetricAtom
  | .boxPlus δ m => .boxPlus δ m.toMetricAtom

/-- Map a term function across a `HeadAtom`. -/
@[expose] def HeadAtom.map {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T]
    {τ₁ τ₂ : Type*} (f : τ₁ → τ₂) : HeadAtom Pred T τ₁ → HeadAtom Pred T τ₂
  | .top => .top
  | .rel a => .rel (a.map f)
  | .boxMinus δ m => .boxMinus δ (m.map f)
  | .boxPlus δ m => .boxPlus δ (m.map f)

/-- Variables occurring in a `HeadAtom` over `Const ⊕ Var`. -/
@[expose] def HeadAtom.vars {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] : HeadAtom Pred T (Const ⊕ Var) → Finset Var
  | .top => ∅
  | .rel a => a.vars
  | .boxMinus _ m => m.vars
  | .boxPlus _ m => m.vars

/-- A **DatalogMTL$^\neg$ rule**
$M \leftarrow M_1 \wedge \dots \wedge M_k \wedge \mathsf{not}\; M_{k+1} \wedge \dots \wedge
\mathsf{not}\; M_m$. -/
@[ext]
structure Rule (Pred : ℕ → Type*) (T : Type*) [LinearOrder T] [Zero T] (τ : Type*) where
  /-- Head atom of the rule. -/
  head : HeadAtom Pred T τ
  /-- Positive body atoms of the rule. -/
  posBody : List (MetricAtom Pred T τ)
  /-- Negated body atoms of the rule. -/
  negBody : List (MetricAtom Pred T τ)

/-- Substitute/map terms across a `Rule`. -/
@[expose] def Rule.map {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T] {τ₁ τ₂ : Type*}
    (f : τ₁ → τ₂) (r : Rule Pred T τ₁) : Rule Pred T τ₂ where
  head := r.head.map f
  posBody := r.posBody.map (MetricAtom.map f)
  negBody := r.negBody.map (MetricAtom.map f)

/-- All variables occurring in a `Rule`. -/
@[expose] def Rule.vars {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (r : Rule Pred T (Const ⊕ Var)) : Finset Var :=
  r.head.vars ∪ (r.posBody.foldr (fun m acc ↦ m.vars ∪ acc) ∅) ∪
    (r.negBody.foldr (fun m acc ↦ m.vars ∪ acc) ∅)

/-- A rule is **safe** if every variable occurring in its head occurs in some positive body atom
in a position other than a left operand of $\mathcal{S}$ or $\mathcal{U}$. -/
def Rule.IsSafe {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (r : Rule Pred T (Const ⊕ Var)) : Prop :=
  ∀ v ∈ r.head.vars, ∃ m ∈ r.posBody, v ∈ m.safeVars

/-- Unfolding characterization of `Rule.IsSafe`. -/
@[simp, grind =]
lemma Rule.isSafe_iff {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (r : Rule Pred T (Const ⊕ Var)) :
    r.IsSafe ↔ ∀ v ∈ r.head.vars, ∃ m ∈ r.posBody, v ∈ m.safeVars := Iff.rfl

/-- Grounding relation: $g$ is obtained from $r$ by replacing every variable in $r$ with a
constant. -/
def Rule.IsGroundingOf {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (g : Rule Pred T Const) (r : Rule Pred T (Const ⊕ Var)) : Prop :=
  ∃ σ : Var → Option Const,
    (∀ v ∈ r.vars, (σ v).isSome) ∧ r.map (Sum.elim some σ) = g.map some

/-- Unfolding characterization of `Rule.IsGroundingOf`. -/
lemma Rule.isGroundingOf_iff {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (g : Rule Pred T Const) (r : Rule Pred T (Const ⊕ Var)) :
    g.IsGroundingOf r ↔
      ∃ σ : Var → Option Const,
        (∀ v ∈ r.vars, (σ v).isSome) ∧ r.map (Sum.elim some σ) = g.map some :=
  Iff.rfl

/-- A **metric fact** $M@\delta$. -/
@[ext]
structure MetricFact (Pred : ℕ → Type*) (T : Type*) [LinearOrder T] [Zero T] (Const : Type*) where
  /-- Ground metric atom of the fact. -/
  atom : MetricAtom Pred T Const
  /-- Validity interval of the fact. -/
  interval : MetricInterval T

/-- A **relational fact** $P(\mathbf{c})@\delta$. -/
@[ext]
structure RelationalFact (Pred : ℕ → Type*) (T Const : Type*) [LinearOrder T] where
  /-- Ground relational atom of the fact. -/
  atom : RelAtom Pred Const
  /-- Validity interval of the fact. -/
  interval : MetricInterval T

/-- Coercion of a `RelationalFact` to a `MetricFact`. -/
@[expose] def RelationalFact.toMetricFact {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T]
    [Zero T] (f : RelationalFact Pred T Const) : MetricFact Pred T Const where
  atom := .rel f.atom
  interval := f.interval

/-- A **dataset** $\mathcal{D}$ is a finite set of relational facts. -/
abbrev Dataset (Pred : ℕ → Type*) (T Const : Type*) [LinearOrder T] :=
  Finset (RelationalFact Pred T Const)

/-- A **DatalogMTL$^\neg$ program** $\Pi$ is a finite set of safe rules. -/
@[ext]
structure Program (Pred : ℕ → Type*) (T : Type*) [LinearOrder T] [Zero T]
    (Const Var : Type*) [DecidableEq Var] where
  /-- Finite set of rules in the program. -/
  rules : Finset (Rule Pred T (Const ⊕ Var))
  safe : ∀ r ∈ rules, r.IsSafe

/-- The set $\mathsf{ground}(\Pi)$ of all ground rules obtainable from rules in $\Pi$. -/
def Program.ground {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (P : Program Pred T Const Var) : Set (Rule Pred T Const) :=
  { g : Rule Pred T Const | ∃ r ∈ P.rules, g.IsGroundingOf r }

/-- Membership characterization for `Program.ground`. -/
@[simp, grind =]
lemma Program.mem_ground_iff {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [Zero T]
    [DecidableEq Var] (P : Program Pred T Const Var) (g : Rule Pred T Const) :
    g ∈ P.ground ↔ ∃ r ∈ P.rules, g.IsGroundingOf r := Iff.rfl

/-- A **two-valued interpretation** assigns a set of ground relational atoms to every $t \in T$. -/
abbrev Interpretation (Pred : ℕ → Type*) (T Const : Type*) : Type _ :=
  T → Set (RelAtom Pred Const)

/-- A two-valued interpretation $I$ is a **model of a dataset** $\mathcal{D}$ if
$P(\mathbf{s}) \in I(t)$ whenever $P(\mathbf{s})@\delta \in \mathcal{D}$ and $t \in \delta$. -/
def IsDatasetModel {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T]
    (I : Interpretation Pred T Const) (D : Dataset Pred T Const) : Prop :=
  ∀ f ∈ D, ∀ t : T, t ∈ f.interval → f.atom ∈ I t

/-- Unfolding characterization of `IsDatasetModel`. -/
@[simp, grind =]
lemma isDatasetModel_iff {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T]
    (I : Interpretation Pred T Const) (D : Dataset Pred T Const) :
    IsDatasetModel I D ↔ ∀ f ∈ D, ∀ t : T, t ∈ f.interval → f.atom ∈ I t :=
  Iff.rfl

/-- Three-valued truth value $\mathit{false} \equalhat (\mathit{false}, \mathit{false})$. -/
@[expose] def threeValFalse : Order.ConsistentPair Bool :=
  Order.ConsistentPair.exact false

/-- Three-valued truth value $\mathit{undef} \equalhat (\mathit{false}, \mathit{true})$. -/
@[expose] def threeValUndef : Order.ConsistentPair Bool :=
  ⊥

/-- Three-valued truth value $\mathit{true} \equalhat (\mathit{true}, \mathit{true})$. -/
@[expose] def threeValTrue : Order.ConsistentPair Bool :=
  Order.ConsistentPair.exact true

/-- Three-valued Kleene negation $(a, b)^{-1} = (\neg b, \neg a)$. -/
@[expose] def threeValNeg (v : Order.ConsistentPair Bool) : Order.ConsistentPair Bool :=
  Order.ConsistentPair.mk' (!v.snd) (!v.fst) (by
    have h := v.le_coord
    cases hx : v.fst <;> cases hy : v.snd <;> simp_all)

/-- Truth-order infimum $\bigsqcap_{\le_\tau} S$ of a set of three-valued truth values. -/
@[expose] noncomputable def threeValInf (S : Set (Order.ConsistentPair Bool)) :
    Order.ConsistentPair Bool :=
  Order.ConsistentPair.mk'
    (sInf (Order.ConsistentPair.fst '' S))
    (sInf (Order.ConsistentPair.snd '' S))
    (by
      refine le_sInf ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (sInf_le (Set.mem_image_of_mem _ hp)).trans p.le_coord)

/-- Classical Boolean evaluation of a proposition `P`. -/
@[expose] noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

/-- Unfolding characterization of `propBool`. -/
@[simp] lemma propBool_eq_true (P : Prop) : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

/-- A body literal is either a positive ground metric atom $M$ or a negated metric atom
$\mathsf{not}\; M$. -/
inductive BodyLit (Pred : ℕ → Type*) (T : Type*) [LinearOrder T] [Zero T] (Const : Type*) :
    Type _
  | pos : MetricAtom Pred T Const → BodyLit Pred T Const
  | neg : MetricAtom Pred T Const → BodyLit Pred T Const

/-- List of body literals `M₁, ..., M_k, not M_{k+1}, ..., not M_m` of a rule. -/
@[expose] def Rule.bodyLits {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [Zero T]
    (r : Rule Pred T Const) : List (BodyLit Pred T Const) :=
  r.posBody.map BodyLit.pos ++ r.negBody.map BodyLit.neg

end Papers.arxiv_2601_03841
