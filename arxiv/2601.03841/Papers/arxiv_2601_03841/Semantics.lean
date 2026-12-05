module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.FixedPoint.ApproximationFixpoint.Stable
public import Papers.arxiv_2601_03841.Syntax
public import Papers.arxiv_2601_03841.TwoValSemantics

/-!
# Three-Valued Semantics and Immediate Consequence Operators (`arXiv:2601.03841`)

Formalizes the three-valued semantics, head-atom expansion, and two-valued / three-valued
immediate consequence operators from Section 3 of Samuele Pollaci,
*Fixpoint Semantics for DatalogMTL with Negation* (EPTCS 439, 2026, pp. 263–277;
`arXiv:2601.03841`), strictly scoped inside `namespace Papers.arxiv_2601_03841`.

## Main declarations

- `MetricAtom.evalThreeVal`, `BodyLit.evalThreeVal`, `evalThreeValBody`,
  `evalThreeValBody_fst_eq_true_iff`, `evalThreeValBody_snd_eq_true_iff`,
  `evalThreeValBody_rule_eq_true_iff`, `evalThreeValBody_rule_ne_false_iff`,
  `evalThreeValBody_eq_pair_of_pos`, `evalThreeValBody_exact`: three-valued evaluation and
  coincidence characterizations on positive bodies and exact pairs.
- `propPred0`, `pAtom`, `qAtom`, `pAtom_ne_qAtom`: shared nullary signature for counterexamples.
- `IsThreeValProgramModel`, `IsThreeValModel`: three-valued models of programs and datasets.
- `HeadAtom.expansion`, `HeadAtom.rawExpansion`, `headAtom_propertyF_twoVal`,
  `headAtom_propertyF_threeVal`: head-atom expansion $F(M, t)$ and evaluation characterizations.
- `twoValImmed`, `threeValImmed₁`, `threeValImmed₂`, `threeValImmed`,
  `isTwoValModel_iff_prefixpt`, `isThreeValModel_iff_trLE_prefixpt`: immediate consequence
  operators and pre-fixpoint characterizations of two-valued and three-valued models.

## Source correspondence

- `main.tex` (`arXiv:2601.03841`, Section 3):
  - `\label{def:threevaluedsemantics}`,
    `\label{def:threevalmodel}`
  - `\label{prop:propertyF}`,
    Proposition (line 393), `\label{prop:threevaliffprefixpt}`
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

section ThreeValuedSemantics

variable {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [AddCommGroup T]

private lemma bool_eq_iff_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma mem_bodyLits_pos_iff (r : Rule Pred T Const) (m : MetricAtom Pred T Const) :
    BodyLit.pos m ∈ r.bodyLits ↔ m ∈ r.posBody := by
  change BodyLit.pos m ∈ r.posBody.map BodyLit.pos ++ r.negBody.map BodyLit.neg ↔ m ∈ r.posBody
  simp

private lemma mem_bodyLits_neg_iff (r : Rule Pred T Const) (m : MetricAtom Pred T Const) :
    BodyLit.neg m ∈ r.bodyLits ↔ m ∈ r.negBody := by
  change BodyLit.neg m ∈ r.posBody.map BodyLit.pos ++ r.negBody.map BodyLit.neg ↔ m ∈ r.negBody
  simp

/-- Three-valued evaluation $\llbracket M \rrbracket(\mathcal{I}, t) =
(\llbracket M \rrbracket(I_1, t), \llbracket M \rrbracket(I_2, t))$ of a ground metric atom
$M$ at time $t$. -/
@[expose] noncomputable def MetricAtom.evalThreeVal (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    Order.ConsistentPair Bool :=
  Order.ConsistentPair.mk' (m.evalTwoVal I.fst t) (m.evalTwoVal I.snd t)
    (m.evalTwoVal_mono I.le_coord t)

/-- First coordinate of `MetricAtom.evalThreeVal`. -/
@[simp, grind =] lemma MetricAtom.fst_evalThreeVal (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    (m.evalThreeVal I t).fst = m.evalTwoVal I.fst t := rfl

/-- Second coordinate of `MetricAtom.evalThreeVal`. -/
@[simp, grind =] lemma MetricAtom.snd_evalThreeVal (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    (m.evalThreeVal I t).snd = m.evalTwoVal I.snd t := rfl

/-- Three-valued evaluation of a body literal at time $t$:
$\llbracket \mathsf{not}\; M \rrbracket(\mathcal{I}, t) =
\llbracket M \rrbracket(\mathcal{I}, t)^{-1}$. -/
@[expose] noncomputable def BodyLit.evalThreeVal (e : BodyLit Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    Order.ConsistentPair Bool :=
  match e with
  | .pos m => m.evalThreeVal I t
  | .neg m => threeValNeg (m.evalThreeVal I t)

/-- First coordinate of `BodyLit.evalThreeVal` on a positive literal. -/
@[simp] lemma BodyLit.fst_evalThreeVal_pos (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    ((BodyLit.pos m).evalThreeVal I t).fst = m.evalTwoVal I.fst t := rfl

/-- Second coordinate of `BodyLit.evalThreeVal` on a positive literal. -/
@[simp] lemma BodyLit.snd_evalThreeVal_pos (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    ((BodyLit.pos m).evalThreeVal I t).snd = m.evalTwoVal I.snd t := rfl

/-- First coordinate of `BodyLit.evalThreeVal` on a negated literal:
first coordinate equals $\neg \llbracket M \rrbracket(I_2, t)$. -/
@[simp] lemma BodyLit.fst_evalThreeVal_neg (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    ((BodyLit.neg m).evalThreeVal I t).fst = !(m.evalTwoVal I.snd t) := rfl

/-- Second coordinate of `BodyLit.evalThreeVal` on a negated literal:
second coordinate equals $\neg \llbracket M \rrbracket(I_1, t)$. -/
@[simp] lemma BodyLit.snd_evalThreeVal_neg (m : MetricAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    ((BodyLit.neg m).evalThreeVal I t).snd = !(m.evalTwoVal I.fst t) := rfl

/-- Three-valued evaluation $\llbracket E_1 \wedge \dots \wedge E_m \rrbracket(\mathcal{I}, t) =
\bigsqcap_{\le_\tau} \{ \llbracket E_i \rrbracket(\mathcal{I}, t) \}$ of a conjunctive body. -/
noncomputable def evalThreeValBody (B : List (BodyLit Pred T Const))
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    Order.ConsistentPair Bool :=
  threeValInf { v : Order.ConsistentPair Bool | ∃ e ∈ B, v = e.evalThreeVal I t }

/-- First coordinate characterization for `evalThreeValBody`: it is `true` iff every positive
literal evaluates to `true` in `I.fst` and every negated literal evaluates to `false` in `I.snd`. -/
lemma evalThreeValBody_fst_eq_true_iff (B : List (BodyLit Pred T Const))
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    (evalThreeValBody B I t).fst = true ↔
      (∀ m, BodyLit.pos m ∈ B → m.evalTwoVal I.fst t = true) ∧
      (∀ m, BodyLit.neg m ∈ B → m.evalTwoVal I.snd t = false) := by
  rw [evalThreeValBody, threeValInf_fst_eq_true]
  constructor
  · intro h
    exact ⟨fun m hm ↦ h _ ⟨.pos m, hm, rfl⟩, fun m hm ↦ by simpa using h _ ⟨.neg m, hm, rfl⟩⟩
  · rintro ⟨hpos, hneg⟩ _ ⟨e, he, rfl⟩
    cases e with
    | pos m => exact hpos m he
    | neg m => simp [hneg m he]

/-- Second coordinate characterization for `evalThreeValBody`: it is `true` iff every positive
literal evaluates to `true` in `I.snd` and every negated literal evaluates to `false` in `I.fst`. -/
lemma evalThreeValBody_snd_eq_true_iff (B : List (BodyLit Pred T Const))
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    (evalThreeValBody B I t).snd = true ↔
      (∀ m, BodyLit.pos m ∈ B → m.evalTwoVal I.snd t = true) ∧
      (∀ m, BodyLit.neg m ∈ B → m.evalTwoVal I.fst t = false) := by
  rw [evalThreeValBody, threeValInf_snd_eq_true]
  constructor
  · intro h
    exact ⟨fun m hm ↦ h _ ⟨.pos m, hm, rfl⟩, fun m hm ↦ by simpa using h _ ⟨.neg m, hm, rfl⟩⟩
  · rintro ⟨hpos, hneg⟩ _ ⟨e, he, rfl⟩
    cases e with
    | pos m => exact hpos m he
    | neg m => simp [hneg m he]

/-- Rule-level characterization of $\llbracket B \rrbracket(\mathcal{I}, t) = \mathit{true}$. -/
lemma evalThreeValBody_rule_eq_true_iff (r : Rule Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    evalThreeValBody r.bodyLits I t = threeValTrue ↔
      (∀ m ∈ r.posBody, m.evalTwoVal I.fst t = true) ∧
      (∀ m ∈ r.negBody, m.evalTwoVal I.snd t = false) := by
  have h1 : ∀ v : Order.ConsistentPair Bool, v = threeValTrue ↔ v.fst = true := fun v ↦
    ⟨fun hv ↦ by rw [hv]; rfl, fun hv ↦ by
      have hle := v.le_coord; rw [hv] at hle
      exact Order.ConsistentPair.ext hv (top_le_iff.mp hle)⟩
  rw [h1, evalThreeValBody_fst_eq_true_iff]
  simp [mem_bodyLits_pos_iff, mem_bodyLits_neg_iff]

/-- Rule-level characterization of $\llbracket B \rrbracket(\mathcal{I}, t) \neq \mathit{false}$. -/
lemma evalThreeValBody_rule_ne_false_iff (r : Rule Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    evalThreeValBody r.bodyLits I t ≠ threeValFalse ↔
      (∀ m ∈ r.posBody, m.evalTwoVal I.snd t = true) ∧
      (∀ m ∈ r.negBody, m.evalTwoVal I.fst t = false) := by
  have h2 : ∀ v : Order.ConsistentPair Bool, v ≠ threeValFalse ↔ v.snd = true := fun v ↦ by
    constructor
    · intro hv
      by_contra h
      have hfalse : v.snd = false := Bool.eq_false_iff.mpr h
      have hle := v.le_coord
      rw [hfalse] at hle
      exact hv (Order.ConsistentPair.ext (le_bot_iff.mp hle) hfalse)
    · intro hv h; rw [h, snd_threeValFalse] at hv; cases hv
  rw [h2, evalThreeValBody_snd_eq_true_iff]
  simp [mem_bodyLits_pos_iff, mem_bodyLits_neg_iff]

/-- Positive-body coincidence: for purely positive bodies (no negated literals), three-valued body
evaluation coincides with the pair of two-valued body evaluations at `(I.fst, I.snd)`. -/
theorem evalThreeValBody_eq_pair_of_pos (B : List (BodyLit Pred T Const))
    (hpos : ∀ e ∈ B, ∃ m, e = .pos m)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    evalThreeValBody B I t =
      Order.ConsistentPair.mk' (evalTwoValBody B I.fst t) (evalTwoValBody B I.snd t)
        (by
          rw [Bool.le_iff_imp, evalTwoValBody_eq_true_iff, evalTwoValBody_eq_true_iff]
          intro h e he
          rcases hpos e he with ⟨m, rfl⟩
          exact Bool.le_iff_imp.mp (m.evalTwoVal_mono I.le_coord t) (h (.pos m) he)) := by
  apply Order.ConsistentPair.ext <;> apply bool_eq_iff_true_iff
  · rw [evalThreeValBody_fst_eq_true_iff, Order.ConsistentPair.fst_mk', evalTwoValBody_eq_true_iff]
    refine ⟨fun ⟨hp, _⟩ e he ↦ by rcases hpos e he with ⟨m, rfl⟩; exact hp m he,
      fun h ↦ ⟨fun m hm ↦ h (.pos m) hm, fun m hm ↦ ?_⟩⟩
    rcases hpos (.neg m) hm with ⟨_, habs⟩; cases habs
  · rw [evalThreeValBody_snd_eq_true_iff, Order.ConsistentPair.snd_mk', evalTwoValBody_eq_true_iff]
    refine ⟨fun ⟨hp, _⟩ e he ↦ by rcases hpos e he with ⟨m, rfl⟩; exact hp m he,
      fun h ↦ ⟨fun m hm ↦ h (.pos m) hm, fun m hm ↦ ?_⟩⟩
    rcases hpos (.neg m) hm with ⟨_, habs⟩; cases habs

/-- Exact-pair coincidence: on any exact interpretation `Order.ConsistentPair.exact I`,
three-valued body evaluation agrees with `Order.ConsistentPair.exact (evalTwoValBody B I t)`. -/
theorem evalThreeValBody_exact (B : List (BodyLit Pred T Const))
    (I : Interpretation Pred T Const) (t : T) :
    evalThreeValBody B (Order.ConsistentPair.exact I) t =
      Order.ConsistentPair.exact (evalTwoValBody B I t) := by
  have hcoord :
      ((∀ m, BodyLit.pos m ∈ B → m.evalTwoVal I t = true) ∧
        (∀ m, BodyLit.neg m ∈ B → m.evalTwoVal I t = false)) ↔
      (∀ e ∈ B, e.evalTwoVal I t = true) :=
    ⟨fun ⟨hp, hn⟩ e he ↦ by cases e with | pos m => exact hp m he | neg m => simp [hn m he],
      fun h ↦ ⟨fun m hm ↦ h (.pos m) hm, fun m hm ↦ by simpa using h (.neg m) hm⟩⟩
  apply Order.ConsistentPair.ext <;> apply bool_eq_iff_true_iff
  · rw [evalThreeValBody_fst_eq_true_iff]
    simp only [Order.ConsistentPair.fst_exact, Order.ConsistentPair.snd_exact,
      evalTwoValBody_eq_true_iff]
    exact hcoord
  · rw [evalThreeValBody_snd_eq_true_iff]
    simp only [Order.ConsistentPair.fst_exact, Order.ConsistentPair.snd_exact,
      evalTwoValBody_eq_true_iff]
    exact hcoord

end ThreeValuedSemantics

section CounterexampleSignature

/-- Two-predicate nullary signature `{P, Q}` used for concrete counterexamples. -/
@[expose] def propPred0 (n : ℕ) : Type := if n = 0 then Fin 2 else Empty

/-- Ground nullary relational atom $P$. -/
@[expose] def pAtom : RelAtom propPred0 Empty := ⟨0, (0 : Fin 2), Fin.elim0⟩

/-- Ground nullary relational atom $Q$. -/
@[expose] def qAtom : RelAtom propPred0 Empty := ⟨0, (1 : Fin 2), Fin.elim0⟩

/-- Distinctness of the nullary atoms `pAtom` and `qAtom`. -/
lemma pAtom_ne_qAtom : pAtom ≠ qAtom := fun h ↦ by
  have hpred := eq_of_heq (RelAtom.ext_iff.mp h).2.1
  cases hpred

end CounterexampleSignature

section ThreeValuedModels

variable {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [AddCommGroup T]

/-- A three-valued interpretation $\mathcal{I} \in \mathbb{I}^c$ is a **three-valued model of a
program** $\Pi$ iff $\llbracket B \rrbracket(\mathcal{I}, t) \le_\tau
\llbracket M \rrbracket(\mathcal{I}, t)$ for every $M \leftarrow B \in \mathsf{ground}(\Pi)$
and $t \in T$. -/
def IsThreeValProgramModel {Var : Type*} [DecidableEq Var]
    (I : Order.ConsistentPair (Interpretation Pred T Const))
    (P : Program Pred T Const Var) : Prop :=
  ∀ g ∈ P.ground, ∀ t : T,
    Order.ConsistentPair.trLE (evalThreeValBody g.bodyLits I t)
      (g.head.toMetricAtom.evalThreeVal I t)

/-- Unfolding characterization of `IsThreeValProgramModel`. -/
@[simp, grind =] lemma isThreeValProgramModel_iff {Var : Type*} [DecidableEq Var]
    (I : Order.ConsistentPair (Interpretation Pred T Const))
    (P : Program Pred T Const Var) :
    IsThreeValProgramModel I P ↔
      ∀ g ∈ P.ground, ∀ t : T,
        Order.ConsistentPair.trLE (evalThreeValBody g.bodyLits I t)
          (g.head.toMetricAtom.evalThreeVal I t) := Iff.rfl

/-- A three-valued interpretation $\mathcal{I} \in \mathbb{I}^c$ is a **three-valued model of
$\mathcal{D}$ and $\Pi$** iff it is a three-valued model of $\Pi$ and $I_1$ is a model of
$\mathcal{D}$. -/
def IsThreeValModel {Var : Type*} [DecidableEq Var]
    (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) : Prop :=
  IsThreeValProgramModel I P ∧ IsDatasetModel I.fst D

/-- Unfolding characterization of `IsThreeValModel`. -/
@[simp, grind =] lemma isThreeValModel_iff {Var : Type*} [DecidableEq Var]
    (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsThreeValModel I D P ↔ IsThreeValProgramModel I P ∧ IsDatasetModel I.fst D := Iff.rfl

end ThreeValuedModels

section HeadExpansionAndImmediateConsequence

variable {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [AddCommGroup T]

/-- Expansion $F(M, t)$ of a ground head atom $M$ at time $t$ into its set of relational-atom /
time-point obligations $(P(\mathbf{s}), t')$ (with $\top$ producing no relational obligations). -/
@[expose] def HeadAtom.expansion :
    HeadAtom Pred T Const → T → Set (RelAtom Pred Const × T)
  | .top, _ => ∅
  | .rel a, t => {(a, t)}
  | .boxMinus δ m, t => ⋃ t' ∈ { s : T | t - s ∈ (δ : MetricInterval T) }, m.expansion t'
  | .boxPlus δ m, t => ⋃ t' ∈ { s : T | s - t ∈ (δ : MetricInterval T) }, m.expansion t'

/-- Expansion of `HeadAtom.top`. -/
@[simp, grind =] lemma HeadAtom.expansion_top (t : T) :
    (HeadAtom.top : HeadAtom Pred T Const).expansion t = ∅ := rfl

/-- Expansion of `HeadAtom.rel`. -/
@[simp, grind =] lemma HeadAtom.expansion_rel (a : RelAtom Pred Const) (t : T) :
    (HeadAtom.rel a : HeadAtom Pred T Const).expansion t = {(a, t)} := rfl

/-- Expansion of `HeadAtom.boxMinus`. -/
@[simp, grind =] lemma HeadAtom.expansion_boxMinus (δ : NonnegMetricInterval T)
    (m : HeadAtom Pred T Const) (t : T) :
    (HeadAtom.boxMinus δ m).expansion t =
      ⋃ t' ∈ { s : T | t - s ∈ (δ : MetricInterval T) }, m.expansion t' := rfl

/-- Expansion of `HeadAtom.boxPlus`. -/
@[simp, grind =] lemma HeadAtom.expansion_boxPlus (δ : NonnegMetricInterval T)
    (m : HeadAtom Pred T Const) (t : T) :
    (HeadAtom.boxPlus δ m).expansion t =
      ⋃ t' ∈ { s : T | s - t ∈ (δ : MetricInterval T) }, m.expansion t' := rfl

/-- Raw head expansion retaining $(\top, t)$ pairs verbatim as written in the source text. -/
@[expose] def HeadAtom.rawExpansion :
    HeadAtom Pred T Const → T → Set (HeadAtom Pred T Const × T)
  | .top, t => {(.top, t)}
  | .rel a, t => {(.rel a, t)}
  | .boxMinus δ m, t => ⋃ t' ∈ { s : T | t - s ∈ (δ : MetricInterval T) }, m.rawExpansion t'
  | .boxPlus δ m, t => ⋃ t' ∈ { s : T | s - t ∈ (δ : MetricInterval T) }, m.rawExpansion t'

/-- Relational pairs in `HeadAtom.rawExpansion` coincide exactly with `HeadAtom.expansion`. -/
lemma HeadAtom.mem_rawExpansion_rel_iff (m : HeadAtom Pred T Const) (t : T)
    (a : RelAtom Pred Const) (t' : T) :
    (HeadAtom.rel a, t') ∈ m.rawExpansion t ↔ (a, t') ∈ m.expansion t := by
  induction m generalizing t with
  | top | rel _ => simp [rawExpansion, expansion]
  | boxMinus δ m ih | boxPlus δ m ih =>
    simp only [rawExpansion, expansion, Set.mem_iUnion, exists_prop]
    exact ⟨by rintro ⟨s, hs, hm⟩; exact ⟨s, hs, (ih s).mp hm⟩,
      by rintro ⟨s, hs, hm⟩; exact ⟨s, hs, (ih s).mpr hm⟩⟩

/-- Every element of `HeadAtom.rawExpansion` is either $(\top, t')$ or a relational pair from
`HeadAtom.expansion`. -/
lemma HeadAtom.rawExpansion_eq_top_or_rel {m : HeadAtom Pred T Const} {t t' : T}
    {h : HeadAtom Pred T Const} (hh : (h, t') ∈ m.rawExpansion t) :
    h = .top ∨ ∃ a : RelAtom Pred Const, h = .rel a ∧ (a, t') ∈ m.expansion t := by
  induction m generalizing t with
  | top =>
    simp only [rawExpansion, Set.mem_singleton_iff, Prod.mk.injEq] at hh
    exact Or.inl hh.1
  | rel b =>
    simp only [rawExpansion, Set.mem_singleton_iff, Prod.mk.injEq] at hh
    exact Or.inr ⟨b, hh.1, by simp [expansion, hh.2]⟩
  | boxMinus δ m ih | boxPlus δ m ih =>
    simp only [rawExpansion, Set.mem_iUnion, exists_prop] at hh
    rcases hh with ⟨s, hs, hm⟩
    rcases ih hm with rfl | ⟨a, rfl, ha⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, rfl, Set.mem_iUnion₂.mpr ⟨s, hs, ha⟩⟩

/-- Two-valued characterization of a ground head atom $M$ via $F(M, t)$:
$\llbracket M \rrbracket(I, t) = \mathit{true}$ iff $\llbracket P(\mathbf{s}) \rrbracket(I, t') =
\mathit{true}$ for all $(P(\mathbf{s}), t') \in F(M, t)$. -/
theorem headAtom_propertyF_twoVal (m : HeadAtom Pred T Const)
    (I : Interpretation Pred T Const) (t : T) :
    m.toMetricAtom.evalTwoVal I t = true ↔
      ∀ p ∈ m.expansion t,
        (MetricAtom.rel p.1 : MetricAtom Pred T Const).evalTwoVal I p.2 = true := by
  induction m generalizing t with
  | top =>
    change (MetricAtom.top : MetricAtom Pred T Const).evalTwoVal I t = true ↔ _
    simp [HeadAtom.expansion]
  | rel a =>
    change (MetricAtom.rel a : MetricAtom Pred T Const).evalTwoVal I t = true ↔ _
    simp [HeadAtom.expansion]
  | boxMinus δ m ih =>
    change (MetricAtom.boxMinus δ m.toMetricAtom).evalTwoVal I t = true ↔ _
    simp only [HeadAtom.expansion, MetricAtom.evalTwoVal_boxMinus_eq_true,
      Set.mem_iUnion, exists_prop, forall_exists_index, and_imp]
    exact ⟨fun h p s hs hp ↦ (ih s).mp (h s hs) p hp,
      fun h s hs ↦ (ih s).mpr fun p hp ↦ h p s hs hp⟩
  | boxPlus δ m ih =>
    change (MetricAtom.boxPlus δ m.toMetricAtom).evalTwoVal I t = true ↔ _
    simp only [HeadAtom.expansion, MetricAtom.evalTwoVal_boxPlus_eq_true,
      Set.mem_iUnion, exists_prop, forall_exists_index, and_imp]
    exact ⟨fun h p s hs hp ↦ (ih s).mp (h s hs) p hp,
      fun h s hs ↦ (ih s).mpr fun p hp ↦ h p s hs hp⟩

/-- Three-valued characterization of a ground head atom $M$ via $F(M, t)$:
$\llbracket M \rrbracket(\mathcal{I}, t) = \bigsqcap_{\le_\tau}
\{ \llbracket P(\mathbf{s}) \rrbracket(\mathcal{I}, t') \mid (P(\mathbf{s}), t') \in F(M, t) \}$. -/
theorem headAtom_propertyF_threeVal (m : HeadAtom Pred T Const)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) (t : T) :
    m.toMetricAtom.evalThreeVal I t =
      threeValInf { v : Order.ConsistentPair Bool | ∃ p ∈ m.expansion t,
        v = (MetricAtom.rel p.1 : MetricAtom Pred T Const).evalThreeVal I p.2 } := by
  apply Order.ConsistentPair.ext <;> apply bool_eq_iff_true_iff
  · rw [MetricAtom.fst_evalThreeVal, threeValInf_fst_eq_true, headAtom_propertyF_twoVal]
    exact ⟨by rintro h _ ⟨p, hp, rfl⟩; exact h p hp, fun h p hp ↦ h _ ⟨p, hp, rfl⟩⟩
  · rw [MetricAtom.snd_evalThreeVal, threeValInf_snd_eq_true, headAtom_propertyF_twoVal]
    exact ⟨by rintro h _ ⟨p, hp, rfl⟩; exact h p hp, fun h p hp ↦ h _ ⟨p, hp, rfl⟩⟩

/-- Two-valued **immediate consequence operator** $T_{\mathcal{D}, \Pi} : \mathbb{I} \to \mathbb{I}$
for dataset $\mathcal{D}$ and program $\Pi$. -/
def twoValImmed {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I : Interpretation Pred T Const) :
    Interpretation Pred T Const :=
  fun t ↦
    { a : RelAtom Pred Const | ∃ f ∈ D, f.atom = a ∧ t ∈ f.interval } ∪
    { a : RelAtom Pred Const | ∃ g ∈ P.ground, ∃ t' : T,
      evalTwoValBody g.bodyLits I t' = true ∧ (a, t) ∈ g.head.expansion t' }

/-- Membership characterization for `twoValImmed`. -/
@[simp] lemma mem_twoValImmed_iff {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I : Interpretation Pred T Const) (t : T)
    (a : RelAtom Pred Const) :
    a ∈ twoValImmed D P I t ↔
      (∃ f ∈ D, f.atom = a ∧ t ∈ f.interval) ∨
      (∃ g ∈ P.ground, ∃ t' : T,
        evalTwoValBody g.bodyLits I t' = true ∧ (a, t) ∈ g.head.expansion t') := by rfl

/-- First (lower / certain) component $\Psi_{\mathcal{D}, \Pi}^1$ of the three-valued immediate
consequence operator. -/
def threeValImmed₁ {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I₁ I₂ : Interpretation Pred T Const) :
    Interpretation Pred T Const :=
  fun t ↦
    { a : RelAtom Pred Const | ∃ f ∈ D, f.atom = a ∧ t ∈ f.interval } ∪
    { a : RelAtom Pred Const | ∃ g ∈ P.ground, ∃ t' : T,
      (∀ m ∈ g.posBody, m.evalTwoVal I₁ t' = true) ∧
      (∀ m ∈ g.negBody, m.evalTwoVal I₂ t' = false) ∧
      (a, t) ∈ g.head.expansion t' }

/-- Second (upper / possible) component $\Psi_{\mathcal{D}, \Pi}^2$ of the three-valued immediate
consequence operator. -/
def threeValImmed₂ {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I₁ I₂ : Interpretation Pred T Const) :
    Interpretation Pred T Const :=
  fun t ↦
    { a : RelAtom Pred Const | ∃ f ∈ D, f.atom = a ∧ t ∈ f.interval } ∪
    { a : RelAtom Pred Const | ∃ g ∈ P.ground, ∃ t' : T,
      (∀ m ∈ g.posBody, m.evalTwoVal I₂ t' = true) ∧
      (∀ m ∈ g.negBody, m.evalTwoVal I₁ t' = false) ∧
      (a, t) ∈ g.head.expansion t' }

/-- Pointwise membership characterization for `threeValImmed₁` on arbitrary pairs `(I₁, I₂)`. -/
lemma mem_threeValImmed₁_apply {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I₁ I₂ : Interpretation Pred T Const)
    (t : T) (a : RelAtom Pred Const) :
    a ∈ threeValImmed₁ D P I₁ I₂ t ↔
      (∃ f ∈ D, f.atom = a ∧ t ∈ f.interval) ∨
      (∃ g ∈ P.ground, ∃ t' : T,
        (∀ m ∈ g.posBody, m.evalTwoVal I₁ t' = true) ∧
        (∀ m ∈ g.negBody, m.evalTwoVal I₂ t' = false) ∧
        (a, t) ∈ g.head.expansion t') := by
  rfl

/-- Characterization of `threeValImmed₁` on a consistent pair via
$\llbracket B \rrbracket(\mathcal{I}, t') = \mathit{true}$. -/
lemma mem_threeValImmed₁_iff {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I : Order.ConsistentPair (Interpretation Pred T Const))
    (t : T) (a : RelAtom Pred Const) :
    a ∈ threeValImmed₁ D P I.fst I.snd t ↔
      (∃ f ∈ D, f.atom = a ∧ t ∈ f.interval) ∨
      (∃ g ∈ P.ground, ∃ t' : T,
        evalThreeValBody g.bodyLits I t' = threeValTrue ∧ (a, t) ∈ g.head.expansion t') := by
  simp only [threeValImmed₁, Set.mem_union, Set.mem_ofPred, evalThreeValBody_rule_eq_true_iff,
    and_assoc]

/-- Characterization of `threeValImmed₂` on a consistent pair via
$\llbracket B \rrbracket(\mathcal{I}, t') \neq \mathit{false}$. -/
lemma mem_threeValImmed₂_iff {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I : Order.ConsistentPair (Interpretation Pred T Const))
    (t : T) (a : RelAtom Pred Const) :
    a ∈ threeValImmed₂ D P I.fst I.snd t ↔
      (∃ f ∈ D, f.atom = a ∧ t ∈ f.interval) ∨
      (∃ g ∈ P.ground, ∃ t' : T,
        evalThreeValBody g.bodyLits I t' ≠ threeValFalse ∧ (a, t) ∈ g.head.expansion t') := by
  simp only [threeValImmed₂, Set.mem_union, Set.mem_ofPred, evalThreeValBody_rule_ne_false_iff,
    and_assoc]

/-- Consistency inclusion
$\Psi_{\mathcal{D}, \Pi}^1(I_1, I_2) \le \Psi_{\mathcal{D}, \Pi}^2(I_1, I_2)$
whenever $I_1 \le I_2$. -/
lemma threeValImmed₁_le_threeValImmed₂ {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) {I₁ I₂ : Interpretation Pred T Const} (hI : I₁ ≤ I₂) :
    threeValImmed₁ D P I₁ I₂ ≤ threeValImmed₂ D P I₁ I₂ := by
  intro t a ha
  rcases ha with hD | ⟨g, hg, t', hpos, hneg, hexp⟩
  · exact Or.inl hD
  · refine Or.inr ⟨g, hg, t', fun m hm ↦ ?_, fun m hm ↦ ?_, hexp⟩
    · exact top_le_iff.mp ((hpos m hm).symm.trans_le (m.evalTwoVal_mono hI t'))
    · exact le_bot_iff.mp ((m.evalTwoVal_mono hI t').trans (hneg m hm).le)

/-- Three-valued **immediate consequence operator**
$\Psi_{\mathcal{D}, \Pi} : \mathbb{I}^c \to \mathbb{I}^c$ for dataset $\mathcal{D}$ and
program $\Pi$. -/
@[expose] def threeValImmed {Var : Type*} [DecidableEq Var] (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) (I : Order.ConsistentPair (Interpretation Pred T Const)) :
    Order.ConsistentPair (Interpretation Pred T Const) :=
  Order.ConsistentPair.mk'
    (threeValImmed₁ D P I.fst I.snd)
    (threeValImmed₂ D P I.fst I.snd)
    (threeValImmed₁_le_threeValImmed₂ D P I.le_coord)

/-- First coordinate of `threeValImmed`. -/
@[simp, grind =] lemma fst_threeValImmed {Var : Type*} [DecidableEq Var]
    (D : Dataset Pred T Const) (P : Program Pred T Const Var)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) :
    (threeValImmed D P I).fst = threeValImmed₁ D P I.fst I.snd := rfl

/-- Second coordinate of `threeValImmed`. -/
@[simp, grind =] lemma snd_threeValImmed {Var : Type*} [DecidableEq Var]
    (D : Dataset Pred T Const) (P : Program Pred T Const Var)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) :
    (threeValImmed D P I).snd = threeValImmed₂ D P I.fst I.snd := rfl

/-- A two-valued interpretation $I$ is a two-valued model of $\mathcal{D}$ and $\Pi$ iff $I$ is
a pre-fixpoint of $T_{\mathcal{D}, \Pi}$. -/
theorem isTwoValModel_iff_prefixpt {Var : Type*} [DecidableEq Var]
    (I : Interpretation Pred T Const) (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    IsTwoValModel I D P ↔ twoValImmed D P I ≤ I := by
  rw [isTwoValModel_iff, isTwoValProgramModel_iff, isDatasetModel_iff]
  constructor
  · rintro ⟨hP, hD⟩ t a ha
    rw [mem_twoValImmed_iff] at ha
    rcases ha with ⟨f, hfD, rfl, htf⟩ | ⟨g, hgP, t', hB, hexp⟩
    · exact hD f hfD t htf
    · have hle := hP g hgP t'
      rw [hB] at hle
      simpa using (headAtom_propertyF_twoVal g.head I t').mp (top_le_iff.mp hle) (a, t) hexp
  · intro hpre
    refine ⟨fun g hgP t ↦ ?_, fun f hfD t htf ↦ ?_⟩
    · rw [Bool.le_iff_imp]
      intro hB
      rw [headAtom_propertyF_twoVal]
      intro p hp
      exact (MetricAtom.evalTwoVal_rel_eq_true p.1 I p.2).mpr
        (hpre p.2 ((mem_twoValImmed_iff D P I p.2 p.1).mpr (Or.inr ⟨g, hgP, t, hB, hp⟩)))
    · exact hpre t ((mem_twoValImmed_iff D P I t f.atom).mpr (Or.inl ⟨f, hfD, rfl, htf⟩))

/-- Truth-order pre-fixpoint characterization of three-valued models: a consistent pair
$\mathcal{I} \in \mathbb{I}^c$ is a three-valued model of $\mathcal{D}$ and $\Pi$ iff
$\Psi_{\mathcal{D}, \Pi}(\mathcal{I}) \le_\tau \mathcal{I}$ (`Order.ConsistentPair.trLE`). -/
theorem isThreeValModel_iff_trLE_prefixpt {Var : Type*} [DecidableEq Var]
    (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsThreeValModel I D P ↔ Order.ConsistentPair.trLE (threeValImmed D P I) I := by
  rw [isThreeValModel_iff, isThreeValProgramModel_iff, isDatasetModel_iff,
    Order.ConsistentPair.trLE_iff, fst_threeValImmed, snd_threeValImmed]
  constructor
  · rintro ⟨hP, hD⟩
    refine ⟨fun t a ha ↦ ?_, fun t a ha ↦ ?_⟩
    · rw [mem_threeValImmed₁_iff] at ha
      rcases ha with ⟨f, hfD, rfl, htf⟩ | ⟨g, hgP, t', hB, hexp⟩
      · exact hD f hfD t htf
      · have hle := hP g hgP t'
        rw [Order.ConsistentPair.trLE_iff, hB, fst_threeValTrue] at hle
        simpa using (headAtom_propertyF_twoVal g.head I.fst t').mp (top_le_iff.mp hle.1) (a, t) hexp
    · rw [mem_threeValImmed₂_iff] at ha
      rcases ha with ⟨f, hfD, rfl, htf⟩ | ⟨g, hgP, t', hB, hexp⟩
      · exact I.le_coord t (hD f hfD t htf)
      · have hle := (Order.ConsistentPair.trLE_iff.mp (hP g hgP t')).2
        have hBs : (evalThreeValBody g.bodyLits I t').snd = true := by
          rcases eq_threeVal_cases (evalThreeValBody g.bodyLits I t') with h | h | h
          · exact absurd h hB
          · rw [h]; rfl
          · rw [h]; rfl
        rw [hBs, MetricAtom.snd_evalThreeVal] at hle
        simpa using (headAtom_propertyF_twoVal g.head I.snd t').mp (top_le_iff.mp hle) (a, t) hexp
  · rintro ⟨hpre1, hpre2⟩
    refine ⟨fun g hgP t ↦ ?_, fun f hfD t htf ↦ ?_⟩
    · rw [Order.ConsistentPair.trLE_iff, MetricAtom.fst_evalThreeVal, MetricAtom.snd_evalThreeVal]
      refine ⟨?_, ?_⟩
      · rw [Bool.le_iff_imp]
        intro hB1
        have hB : evalThreeValBody g.bodyLits I t = threeValTrue := Order.ConsistentPair.ext hB1
          (top_le_iff.mp (hB1.symm.trans_le (evalThreeValBody g.bodyLits I t).le_coord))
        rw [headAtom_propertyF_twoVal]
        intro p hp
        exact (MetricAtom.evalTwoVal_rel_eq_true p.1 I.fst p.2).mpr
          (hpre1 p.2 ((mem_threeValImmed₁_iff D P I p.2 p.1).mpr (Or.inr ⟨g, hgP, t, hB, hp⟩)))
      · rw [Bool.le_iff_imp]
        intro hB2
        have hB : evalThreeValBody g.bodyLits I t ≠ threeValFalse := fun h ↦ by
          rw [h, snd_threeValFalse] at hB2; cases hB2
        rw [headAtom_propertyF_twoVal]
        intro p hp
        exact (MetricAtom.evalTwoVal_rel_eq_true p.1 I.snd p.2).mpr
          (hpre2 p.2 ((mem_threeValImmed₂_iff D P I p.2 p.1).mpr (Or.inr ⟨g, hgP, t, hB, hp⟩)))
    · exact hpre1 t ((mem_threeValImmed₁_iff D P I t f.atom).mpr (Or.inl ⟨f, hfD, rfl, htf⟩))

end HeadExpansionAndImmediateConsequence

end Papers.arxiv_2601_03841
