module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "Subsumption-Free
   Private-Pivot Learning in Resolvable Network-Based SAT Solving", arXiv:2609.34880,
   https://arxiv.org/abs/2609.34880, DOI: https://doi.org/10.4204/EPTCS.452.3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Logic.Propositional.Basic

/-!
# Resolvable Networks: Directed-Graph Structure, Propositional Semantics, and Subsumption

This module formalizes the foundational definitions of resolvable networks (RNs) from Section 3
of Gábor Kusper, *Subsumption-Free Private-Pivot Learning in Resolvable Network-Based SAT Solving*
(`arXiv:2609.34880`):

- Vertices (`RNVertex`), reaches (`Reach`: mixed, white, black, and empty), and resolvable
  networks (`ResolvableNetwork`) together with their directed-graph structure (`toDigraph`,
  `toInducedDigraph`, looplessness, source in-degree zero, sink out-degree zero, and injectivity
  of the reach-to-arc map).
- Variable universe `varUniverse` ($U = \bigcup \mathrm{SN}$), white tails `whiteTails`, black heads
  `blackHeads`, and mixed pairs `mixedPairs`.
- Propositional clause semantics (`Reach.eval`, `Reach.toPropFormula`, `ResolvableNetwork.eval`,
  `ResolvableNetwork.toPropFormula`, `ResolvableNetwork.IsSatisfiable`,
  `ResolvableNetwork.whiteFormula`) bridged to `PropositionalLogic`.
- Clause subsumption (`Reach.Subsumes`, `Reach.SubsumesClause`) and its soundness.

## Main declarations

- `Papers.arxiv_2609_34880.RNVertex`, `Papers.arxiv_2609_34880.Reach`,
  `Papers.arxiv_2609_34880.ResolvableNetwork`
- `Papers.arxiv_2609_34880.ResolvableNetwork.toDigraph`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.toInducedDigraph`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.toDigraph_isLoopless`
- `Papers.arxiv_2609_34880.ResolvableNetwork.varUniverse`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.whiteTails`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.blackHeads`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.mixedPairs`
- `Papers.arxiv_2609_34880.Reach.eval`, `Papers.arxiv_2609_34880.Reach.toPropFormula`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.eval`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.toPropFormula`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.whiteFormula`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.IsSatisfiable`
- `Papers.arxiv_2609_34880.Reach.Subsumes`,
  `Papers.arxiv_2609_34880.Reach.SubsumesClause`

## Source correspondence

- `rn_subsumption_free_draft_v4.0.tex`, Section 3: resolvable network $\mathcal{N} =
  (\mathit{SN} \cup
  \{\mathrm{Source}, \mathrm{Sink}\}, \mathcal{R})$, universe $U = \bigcup \mathit{SN}$, the four
  reach forms, associated CNF clauses, and clause subsumption.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34880

/-! ### 1. Vertices and Reaches -/

/-- A vertex of a resolvable network over variable type `V`: either an ordinary subnetwork
(a non-empty finite set of variables), `source`, or `sink`. -/
inductive RNVertex (V : Type*) where
  /-- An ordinary subnetwork vertex `S`. -/
  | subnetwork : Finset V → RNVertex V
  /-- The distinguished `Source` vertex (absent negative-literal side). -/
  | source : RNVertex V
  /-- The distinguished `Sink` vertex (absent positive-literal side). -/
  | sink : RNVertex V
  deriving DecidableEq

/-- A reach in a resolvable network over variable type `V`: mixed `(A, B)`, white `(Source, B)`,
black `(A, Sink)`, or empty `(Source, Sink)`. -/
inductive Reach (V : Type*) where
  /-- A mixed reach `(A, B)` representing `⋁_{a ∈ A} ¬a ∨ ⋁_{b ∈ B} b`. -/
  | mixed : Finset V → Finset V → Reach V
  /-- A white reach `(Source, B)` representing the all-positive clause `⋁_{b ∈ B} b`. -/
  | white : Finset V → Reach V
  /-- A black reach `(A, Sink)` representing the all-negative clause `⋁_{a ∈ A} ¬a`. -/
  | black : Finset V → Reach V
  /-- The empty reach `(Source, Sink)` representing `⊥`. -/
  | empty : Reach V
  deriving DecidableEq

namespace Reach

variable {V : Type*}

/-- The head vertex of a reach in the resolvable-network digraph. -/
def headVertex : Reach V → RNVertex V
  | .mixed A _ => .subnetwork A
  | .white _ => .source
  | .black A => .subnetwork A
  | .empty => .source

lemma headVertex_def (r : Reach V) :
    r.headVertex = match r with
      | .mixed A _ => .subnetwork A
      | .white _ => .source
      | .black A => .subnetwork A
      | .empty => .source := by
  cases r <;> rfl

@[simp, grind =]
lemma headVertex_mixed (A B : Finset V) : (Reach.mixed A B).headVertex = .subnetwork A := rfl

@[simp, grind =]
lemma headVertex_white (B : Finset V) : (Reach.white B).headVertex = .source := rfl

@[simp, grind =]
lemma headVertex_black (A : Finset V) : (Reach.black A).headVertex = .subnetwork A := rfl

@[simp, grind =]
lemma headVertex_empty : (Reach.empty : Reach V).headVertex = .source := rfl

/-- The tail vertex of a reach in the resolvable-network digraph. -/
def tailVertex : Reach V → RNVertex V
  | .mixed _ B => .subnetwork B
  | .white B => .subnetwork B
  | .black _ => .sink
  | .empty => .sink

lemma tailVertex_def (r : Reach V) :
    r.tailVertex = match r with
      | .mixed _ B => .subnetwork B
      | .white B => .subnetwork B
      | .black _ => .sink
      | .empty => .sink := by
  cases r <;> rfl

@[simp, grind =]
lemma tailVertex_mixed (A B : Finset V) : (Reach.mixed A B).tailVertex = .subnetwork B := rfl

@[simp, grind =]
lemma tailVertex_white (B : Finset V) : (Reach.white B).tailVertex = .subnetwork B := rfl

@[simp, grind =]
lemma tailVertex_black (A : Finset V) : (Reach.black A).tailVertex = .sink := rfl

@[simp, grind =]
lemma tailVertex_empty : (Reach.empty : Reach V).tailVertex = .sink := rfl

/-- Distinct reaches induce distinct `(headVertex, tailVertex)` directed-arc endpoints. -/
theorem headVertex_tailVertex_injective :
    Function.Injective (fun r : Reach V ↦ (r.headVertex, r.tailVertex)) := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;>
    simp only [headVertex, tailVertex, Prod.mk.injEq, RNVertex.subnetwork.injEq,
      reduceCtorEq, and_false, false_and] at h
  · exact congrArg₂ Reach.mixed h.1 h.2
  · exact congrArg Reach.white h.2
  · exact congrArg Reach.black h.1
  · rfl

/-- The set of variables occurring negatively in a reach (its head, if non-Source). -/
def negLits : Reach V → Finset V
  | .mixed A _ => A
  | .white _ => ∅
  | .black A => A
  | .empty => ∅

lemma negLits_def (r : Reach V) :
    r.negLits = match r with
      | .mixed A _ => A
      | .white _ => ∅
      | .black A => A
      | .empty => ∅ := by
  cases r <;> rfl

@[simp, grind =]
lemma negLits_mixed (A B : Finset V) : (Reach.mixed A B).negLits = A := rfl

@[simp, grind =]
lemma negLits_white (B : Finset V) : (Reach.white B).negLits = ∅ := rfl

@[simp, grind =]
lemma negLits_black (A : Finset V) : (Reach.black A).negLits = A := rfl

@[simp, grind =]
lemma negLits_empty : (Reach.empty : Reach V).negLits = ∅ := rfl

/-- The set of variables occurring positively in a reach (its tail, if non-Sink). -/
def posLits : Reach V → Finset V
  | .mixed _ B => B
  | .white B => B
  | .black _ => ∅
  | .empty => ∅

lemma posLits_def (r : Reach V) :
    r.posLits = match r with
      | .mixed _ B => B
      | .white B => B
      | .black _ => ∅
      | .empty => ∅ := by
  cases r <;> rfl

@[simp, grind =]
lemma posLits_mixed (A B : Finset V) : (Reach.mixed A B).posLits = B := rfl

@[simp, grind =]
lemma posLits_white (B : Finset V) : (Reach.white B).posLits = B := rfl

@[simp, grind =]
lemma posLits_black (A : Finset V) : (Reach.black A).posLits = ∅ := rfl

@[simp, grind =]
lemma posLits_empty : (Reach.empty : Reach V).posLits = ∅ := rfl

/-- `r.SupportedIn SN` expresses that every ordinary subnetwork used by `r` belongs to `SN` and
that the head and tail of a mixed reach are disjoint. -/
def SupportedIn (r : Reach V) (SN : Finset (Finset V)) : Prop :=
  match r with
  | .mixed A B => A ∈ SN ∧ B ∈ SN ∧ Disjoint A B
  | .white B => B ∈ SN
  | .black A => A ∈ SN
  | .empty => True

lemma supportedIn_def (r : Reach V) (SN : Finset (Finset V)) :
    r.SupportedIn SN = match r with
      | .mixed A B => A ∈ SN ∧ B ∈ SN ∧ Disjoint A B
      | .white B => B ∈ SN
      | .black A => A ∈ SN
      | .empty => True := rfl

@[simp, grind =]
lemma supportedIn_mixed (A B : Finset V) (SN : Finset (Finset V)) :
    (Reach.mixed A B).SupportedIn SN ↔ A ∈ SN ∧ B ∈ SN ∧ Disjoint A B := Iff.rfl

@[simp, grind =]
lemma supportedIn_white (B : Finset V) (SN : Finset (Finset V)) :
    (Reach.white B).SupportedIn SN ↔ B ∈ SN := Iff.rfl

@[simp, grind =]
lemma supportedIn_black (A : Finset V) (SN : Finset (Finset V)) :
    (Reach.black A).SupportedIn SN ↔ A ∈ SN := Iff.rfl

@[simp, grind =]
lemma supportedIn_empty (SN : Finset (Finset V)) :
    (Reach.empty : Reach V).SupportedIn SN ↔ True := Iff.rfl

/-- If `r.SupportedIn SN` and `SN ⊆ SN'`, then `r.SupportedIn SN'`. -/
theorem SupportedIn.mono {r : Reach V} {SN SN' : Finset (Finset V)}
    (hr : r.SupportedIn SN) (hsub : SN ⊆ SN') : r.SupportedIn SN' := by
  cases r with
  | mixed A B => exact ⟨hsub hr.1, hsub hr.2.1, hr.2.2⟩
  | white B => exact hsub hr
  | black A => exact hsub hr
  | empty => trivial

/-- Predicate testing whether a reach is white. -/
def isWhite : Reach V → Bool
  | .white _ => true
  | _ => false

@[simp, grind =] lemma isWhite_mixed (A B : Finset V) : (Reach.mixed A B).isWhite = false := rfl
@[simp, grind =] lemma isWhite_white (B : Finset V) : (Reach.white B).isWhite = true := rfl
@[simp, grind =] lemma isWhite_black (A : Finset V) : (Reach.black A).isWhite = false := rfl
@[simp, grind =] lemma isWhite_empty : (Reach.empty : Reach V).isWhite = false := rfl

/-- Predicate testing whether a reach is black. -/
def isBlack : Reach V → Bool
  | .black _ => true
  | _ => false

@[simp, grind =] lemma isBlack_mixed (A B : Finset V) : (Reach.mixed A B).isBlack = false := rfl
@[simp, grind =] lemma isBlack_white (B : Finset V) : (Reach.white B).isBlack = false := rfl
@[simp, grind =] lemma isBlack_black (A : Finset V) : (Reach.black A).isBlack = true := rfl
@[simp, grind =] lemma isBlack_empty : (Reach.empty : Reach V).isBlack = false := rfl

/-- Predicate testing whether a reach is mixed. -/
def isMixed : Reach V → Bool
  | .mixed _ _ => true
  | _ => false

@[simp, grind =] lemma isMixed_mixed (A B : Finset V) : (Reach.mixed A B).isMixed = true := rfl
@[simp, grind =] lemma isMixed_white (B : Finset V) : (Reach.white B).isMixed = false := rfl
@[simp, grind =] lemma isMixed_black (A : Finset V) : (Reach.black A).isMixed = false := rfl
@[simp, grind =] lemma isMixed_empty : (Reach.empty : Reach V).isMixed = false := rfl

/-! ### 2. Clause Semantics and Subsumption -/

/-- Boolean evaluation of a reach `r` under variable assignment `α : V → Bool`:
`(A, B)` evaluates to `true` iff some `a ∈ A` is `false` or some `b ∈ B` is `true`,
`(Source, B)` iff some `b ∈ B` is `true`, `(A, Sink)` iff some `a ∈ A` is `false`,
and `(Source, Sink)` evaluates to `false`. -/
noncomputable def eval (α : V → Bool) (r : Reach V) : Bool :=
  decide ((∃ a ∈ r.negLits, α a = false) ∨ (∃ b ∈ r.posLits, α b = true))

lemma eval_def (α : V → Bool) (r : Reach V) :
    r.eval α = decide ((∃ a ∈ r.negLits, α a = false) ∨ (∃ b ∈ r.posLits, α b = true)) := rfl

@[simp, grind =]
theorem eval_eq_true_iff (α : V → Bool) (r : Reach V) :
    r.eval α = true ↔ (∃ a ∈ r.negLits, α a = false) ∨ (∃ b ∈ r.posLits, α b = true) :=
  decide_eq_true_iff

@[simp, grind =]
theorem eval_eq_false_iff (α : V → Bool) (r : Reach V) :
    r.eval α = false ↔ (∀ a ∈ r.negLits, α a = true) ∧ (∀ b ∈ r.posLits, α b = false) := by
  rw [eval_def, decide_eq_false_iff_not]
  push Not
  simp only [Bool.not_eq_false, Bool.not_eq_true]

/-- Evaluation characterization for a mixed reach `(A, B)`:
`(∀ a ∈ A, α a = true) → ∃ b ∈ B, α b = true`. -/
theorem eval_mixed_eq_true_iff (α : V → Bool) (A B : Finset V) :
    (Reach.mixed A B).eval α = true ↔ (∀ a ∈ A, α a = true) → ∃ b ∈ B, α b = true := by
  rw [eval_eq_true_iff, negLits_mixed, posLits_mixed]
  constructor
  · rintro (⟨a, ha, hα⟩ | ⟨b, hb, hα⟩) hA
    · exact absurd (hA a ha) (by simp [hα])
    · exact ⟨b, hb, hα⟩
  · intro h
    by_cases hA : ∀ a ∈ A, α a = true
    · exact Or.inr (h hA)
    · push Not at hA
      obtain ⟨a, ha, hα⟩ := hA
      exact Or.inl ⟨a, ha, Bool.eq_false_iff.mpr hα⟩

/-- Evaluation characterization for a white reach `(Source, B)`: `∃ b ∈ B, α b = true`. -/
theorem eval_white_eq_true_iff (α : V → Bool) (B : Finset V) :
    (Reach.white B).eval α = true ↔ ∃ b ∈ B, α b = true := by
  simp [eval_eq_true_iff]

/-- Evaluation characterization for a black reach `(A, Sink)`: `∃ a ∈ A, α a = false`. -/
theorem eval_black_eq_true_iff (α : V → Bool) (A : Finset V) :
    (Reach.black A).eval α = true ↔ ∃ a ∈ A, α a = false := by
  simp [eval_eq_true_iff]

@[simp]
theorem eval_empty (α : V → Bool) : (Reach.empty : Reach V).eval α = false := by
  simp [eval_def]

/-- Translates a reach `r` to its associated clause in `PropositionalLogic.PropFormula V`. -/
noncomputable def toPropFormula (r : Reach V) : PropositionalLogic.PropFormula V :=
  match r with
  | .mixed A B =>
      PropositionalLogic.disjList
        ((A.toList.map fun a ↦ .neg (.var a)) ++ (B.toList.map .var))
  | .white B => PropositionalLogic.disjList (B.toList.map .var)
  | .black A => PropositionalLogic.disjList (A.toList.map fun a ↦ .neg (.var a))
  | .empty => .bot

lemma toPropFormula_def (r : Reach V) :
    r.toPropFormula = match r with
      | .mixed A B =>
          PropositionalLogic.disjList
            ((A.toList.map fun a ↦ .neg (.var a)) ++ (B.toList.map .var))
      | .white B => PropositionalLogic.disjList (B.toList.map .var)
      | .black A => PropositionalLogic.disjList (A.toList.map fun a ↦ .neg (.var a))
      | .empty => .bot := rfl

/-- Evaluating the propositional formula `r.toPropFormula` matches `r.eval α`. -/
@[simp]
theorem propEval_toPropFormula (α : V → Bool) (r : Reach V) :
    PropositionalLogic.eval α r.toPropFormula = r.eval α := by
  apply Bool.eq_iff_iff.mpr
  cases r with
  | mixed A B =>
    simp only [toPropFormula, PropositionalLogic.eval_disjList_eq_true_iff, List.mem_append,
      List.mem_map, Finset.mem_toList, eval_eq_true_iff, negLits_mixed, posLits_mixed]
    constructor
    · rintro ⟨ψ, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hψ⟩
      · exact Or.inl ⟨a, ha, by simpa using hψ⟩
      · exact Or.inr ⟨b, hb, by simpa using hψ⟩
    · rintro (⟨a, ha, hα⟩ | ⟨b, hb, hα⟩)
      · exact ⟨.neg (.var a), Or.inl ⟨a, ha, rfl⟩, by simp [hα]⟩
      · exact ⟨.var b, Or.inr ⟨b, hb, rfl⟩, by simp [hα]⟩
  | white B =>
    simp only [toPropFormula, PropositionalLogic.eval_disjList_eq_true_iff, List.mem_map,
      Finset.mem_toList, eval_white_eq_true_iff]
    constructor
    · rintro ⟨ψ, ⟨b, hb, rfl⟩, hψ⟩
      exact ⟨b, hb, by simpa using hψ⟩
    · rintro ⟨b, hb, hα⟩
      exact ⟨.var b, ⟨b, hb, rfl⟩, by simpa using hα⟩
  | black A =>
    simp only [toPropFormula, PropositionalLogic.eval_disjList_eq_true_iff, List.mem_map,
      Finset.mem_toList, eval_black_eq_true_iff]
    constructor
    · rintro ⟨ψ, ⟨a, ha, rfl⟩, hψ⟩
      exact ⟨a, ha, by simpa using hψ⟩
    · rintro ⟨a, ha, hα⟩
      exact ⟨.neg (.var a), ⟨a, ha, rfl⟩, by simp [hα]⟩
  | empty =>
    simp [toPropFormula]

/-- Clause subsumption between reaches: `r₁` subsumes `r₂` iff every negative literal of `r₁` is a
negative literal of `r₂` and every positive literal of `r₁` is a positive literal of `r₂`. -/
def Subsumes (r₁ r₂ : Reach V) : Prop :=
  r₁.negLits ⊆ r₂.negLits ∧ r₁.posLits ⊆ r₂.posLits

lemma subsumes_def (r₁ r₂ : Reach V) :
    r₁.Subsumes r₂ = (r₁.negLits ⊆ r₂.negLits ∧ r₁.posLits ⊆ r₂.posLits) := rfl

@[simp, grind =]
theorem subsumes_iff {r₁ r₂ : Reach V} :
    r₁.Subsumes r₂ ↔ r₁.negLits ⊆ r₂.negLits ∧ r₁.posLits ⊆ r₂.posLits := Iff.rfl

/-- Subsumption between two white reaches holds iff their tails satisfy `B₁ ⊆ B₂`. -/
theorem white_subsumes_white_iff {B₁ B₂ : Finset V} :
    (Reach.white B₁).Subsumes (Reach.white B₂) ↔ B₁ ⊆ B₂ := by
  simp

/-- Subsumption between two black reaches holds iff their heads satisfy `A₁ ⊆ A₂`. -/
theorem black_subsumes_black_iff {A₁ A₂ : Finset V} :
    (Reach.black A₁).Subsumes (Reach.black A₂) ↔ A₁ ⊆ A₂ := by
  simp

/-- The empty reach `(Source, Sink)` subsumes every reach. -/
theorem empty_subsumes (r : Reach V) : (Reach.empty : Reach V).Subsumes r := by
  simp

/-- If `r₁` subsumes `r₂`, then `r₁` semantically entails `r₂`. -/
theorem Subsumes.eval_eq_true {r₁ r₂ : Reach V} (h : r₁.Subsumes r₂) {α : V → Bool}
    (h₁ : r₁.eval α = true) : r₂.eval α = true := by
  rw [eval_eq_true_iff] at h₁ ⊢
  rcases h₁ with ⟨a, ha, hα⟩ | ⟨b, hb, hα⟩
  · exact Or.inl ⟨a, h.1 ha, hα⟩
  · exact Or.inr ⟨b, h.2 hb, hα⟩

/-- Clause subsumption against an arbitrary clause `(neg, pos)` (in particular, a valuation clause
`(C, U \ C)`). -/
def SubsumesClause (r : Reach V) (neg pos : Finset V) : Prop :=
  r.negLits ⊆ neg ∧ r.posLits ⊆ pos

lemma subsumesClause_def (r : Reach V) (neg pos : Finset V) :
    r.SubsumesClause neg pos = (r.negLits ⊆ neg ∧ r.posLits ⊆ pos) := rfl

@[simp, grind =]
theorem subsumesClause_iff {r : Reach V} {neg pos : Finset V} :
    r.SubsumesClause neg pos ↔ r.negLits ⊆ neg ∧ r.posLits ⊆ pos := Iff.rfl

end Reach

/-! ### 3. Resolvable Networks and Directed Graph Structure -/

/-- A resolvable network over variable type `V`, consisting of a finite family `subnetworks` (`SN`)
of non-empty finite subsets of `V` and a finite set `reaches` (`R`) of valid reaches. -/
@[ext]
structure ResolvableNetwork (V : Type*) where
  /-- The family `SN` of ordinary subnetworks (non-empty subsets of `V`). -/
  subnetworks : Finset (Finset V)
  /-- The set `R` of reaches (mixed, white, black, or empty). -/
  reaches : Finset (Reach V)
  /-- Every ordinary subnetwork is non-empty. -/
  nonempty_of_mem_subnetworks : ∀ S ∈ subnetworks, S.Nonempty
  /-- Every reach uses subnetworks in `SN` and has disjoint head/tail when mixed. -/
  valid_of_mem_reaches : ∀ r ∈ reaches, r.SupportedIn subnetworks

namespace ResolvableNetwork

section Basic

variable {V : Type*}

/-- The universe `U = ⋃ SN` of variables occurring in the ordinary subnetworks of `N`. -/
def varUniverse [DecidableEq V] (N : ResolvableNetwork V) : Finset V :=
  N.subnetworks.sup id

lemma varUniverse_def [DecidableEq V] (N : ResolvableNetwork V) :
    N.varUniverse = N.subnetworks.sup id := rfl

@[simp, grind =]
theorem mem_varUniverse_iff [DecidableEq V] {N : ResolvableNetwork V} {v : V} :
    v ∈ N.varUniverse ↔ ∃ S ∈ N.subnetworks, v ∈ S := by
  simp [varUniverse_def]

/-- Every subnetwork `S ∈ N.subnetworks` is contained in the variable universe `N.varUniverse`. -/
theorem subset_varUniverse_of_mem_subnetworks [DecidableEq V] {N : ResolvableNetwork V}
    {S : Finset V} (hS : S ∈ N.subnetworks) : S ⊆ N.varUniverse :=
  Finset.le_sup (f := id) hS

/-- The empty resolvable network with no subnetworks and no reaches. -/
def empty : ResolvableNetwork V where
  subnetworks := ∅
  reaches := ∅
  nonempty_of_mem_subnetworks := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  valid_of_mem_reaches := fun _ h ↦ False.elim (Finset.notMem_empty _ h)

@[simp] lemma empty_subnetworks : (empty : ResolvableNetwork V).subnetworks = ∅ := rfl
@[simp] lemma empty_reaches : (empty : ResolvableNetwork V).reaches = ∅ := rfl

/-- The vertex set `SN ∪ {Source, Sink}` of a resolvable network. -/
def vertexFinset [DecidableEq V] (N : ResolvableNetwork V) : Finset (RNVertex V) :=
  insert .source (insert .sink (N.subnetworks.image RNVertex.subnetwork))

lemma vertexFinset_def [DecidableEq V] (N : ResolvableNetwork V) :
    N.vertexFinset = insert .source (insert .sink (N.subnetworks.image RNVertex.subnetwork)) :=
  rfl

@[simp, grind =]
theorem mem_vertexFinset_iff [DecidableEq V] {N : ResolvableNetwork V} {v : RNVertex V} :
    v ∈ N.vertexFinset ↔ v = .source ∨ v = .sink ∨ ∃ S ∈ N.subnetworks, v = .subnetwork S := by
  simp [vertexFinset_def, eq_comm]

/-- The directed graph `Digraph (RNVertex V)` whose arcs are the `(headVertex, tailVertex)` pairs
of reaches in `N`. -/
def toDigraph (N : ResolvableNetwork V) : Digraph (RNVertex V) where
  Adj u v := ∃ r ∈ N.reaches, r.headVertex = u ∧ r.tailVertex = v

lemma toDigraph_def (N : ResolvableNetwork V) :
    N.toDigraph = ⟨fun u v ↦ ∃ r ∈ N.reaches, r.headVertex = u ∧ r.tailVertex = v⟩ := rfl

@[simp, grind =]
theorem toDigraph_adj_iff {N : ResolvableNetwork V} {u v : RNVertex V} :
    N.toDigraph.Adj u v ↔ ∃ r ∈ N.reaches, r.headVertex = u ∧ r.tailVertex = v := Iff.rfl

/-- The induced directed graph of `N` on its vertex set `SN ∪ {Source, Sink}`. -/
def toInducedDigraph [DecidableEq V] (N : ResolvableNetwork V) :
    Digraph (N.vertexFinset : Set (RNVertex V)) :=
  N.toDigraph.induce (N.vertexFinset : Set (RNVertex V))

lemma toInducedDigraph_def [DecidableEq V] (N : ResolvableNetwork V) :
    N.toInducedDigraph = N.toDigraph.induce (N.vertexFinset : Set (RNVertex V)) := rfl

@[simp, grind =]
theorem toInducedDigraph_adj_iff [DecidableEq V] {N : ResolvableNetwork V}
    {u v : (N.vertexFinset : Set (RNVertex V))} :
    N.toInducedDigraph.Adj u v ↔ N.toDigraph.Adj u.1 v.1 :=
  Digraph.induce_adj

/-- Every arc endpoint of `N.toDigraph` lies in `N.vertexFinset`. -/
theorem headVertex_mem_vertexFinset [DecidableEq V] {N : ResolvableNetwork V} {r : Reach V}
    (hr : r ∈ N.reaches) : r.headVertex ∈ N.vertexFinset := by
  have hv := N.valid_of_mem_reaches r hr
  cases r with
  | mixed A _ => exact mem_vertexFinset_iff.mpr (Or.inr (Or.inr ⟨A, hv.1, rfl⟩))
  | white _ => exact mem_vertexFinset_iff.mpr (Or.inl rfl)
  | black A => exact mem_vertexFinset_iff.mpr (Or.inr (Or.inr ⟨A, hv, rfl⟩))
  | empty => exact mem_vertexFinset_iff.mpr (Or.inl rfl)

/-- Every arc tail endpoint of `N.toDigraph` lies in `N.vertexFinset`. -/
theorem tailVertex_mem_vertexFinset [DecidableEq V] {N : ResolvableNetwork V} {r : Reach V}
    (hr : r ∈ N.reaches) : r.tailVertex ∈ N.vertexFinset := by
  have hv := N.valid_of_mem_reaches r hr
  cases r with
  | mixed _ B => exact mem_vertexFinset_iff.mpr (Or.inr (Or.inr ⟨B, hv.2.1, rfl⟩))
  | white B => exact mem_vertexFinset_iff.mpr (Or.inr (Or.inr ⟨B, hv, rfl⟩))
  | black _ => exact mem_vertexFinset_iff.mpr (Or.inr (Or.inl rfl))
  | empty => exact mem_vertexFinset_iff.mpr (Or.inr (Or.inl rfl))

/-- A resolvable network has no self-loops: `N.toDigraph` is loopless. -/
theorem toDigraph_isLoopless (N : ResolvableNetwork V) : N.toDigraph.IsLoopless := by
  intro u hu
  obtain ⟨r, hr, hhead, htail⟩ := hu
  have hvalid := N.valid_of_mem_reaches r hr
  cases r with
  | mixed A B =>
    have hAB : A = B := RNVertex.subnetwork.inj (hhead.trans htail.symm)
    have hne := N.nonempty_of_mem_subnetworks A hvalid.1
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hvalid.2.2 hx (hAB ▸ hx)
  | white B => exact absurd (hhead.trans htail.symm) (by simp)
  | black A => exact absurd (hhead.trans htail.symm) (by simp)
  | empty => exact absurd (hhead.trans htail.symm) (by simp)

/-- `Source` has no incoming arcs in `N.toDigraph`. -/
theorem inNeighborSet_source_eq_empty (N : ResolvableNetwork V) :
    N.toDigraph.inNeighborSet .source = ∅ := by
  ext u
  simp only [Digraph.mem_inNeighborSet_iff, toDigraph_adj_iff, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro r _ _ htail
  cases r <;> simp at htail

/-- `Sink` has no outgoing arcs in `N.toDigraph`. -/
theorem outNeighborSet_sink_eq_empty (N : ResolvableNetwork V) :
    N.toDigraph.outNeighborSet .sink = ∅ := by
  ext v
  simp only [Digraph.mem_outNeighborSet_iff, toDigraph_adj_iff, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro r _ hhead
  cases r <;> simp at hhead

/-! ### 4. White Tails, Black Heads, Mixed Pairs, and Adjoining White Reaches -/

/-- The family `W` of white tails `B` such that `(Source, B) ∈ N.reaches`. -/
def whiteTails (N : ResolvableNetwork V) : Finset (Finset V) :=
  N.reaches.filterMap
    (fun r ↦ match r with | .white B => some B | _ => none)
    (fun r₁ r₂ b h₁ h₂ ↦ by
      cases r₁ <;> cases r₂ <;> simp_all)

lemma whiteTails_def (N : ResolvableNetwork V) :
    N.whiteTails = N.reaches.filterMap
      (fun r ↦ match r with | .white B => some B | _ => none)
      (fun r₁ r₂ b h₁ h₂ ↦ by cases r₁ <;> cases r₂ <;> simp_all) := rfl

@[simp, grind =]
theorem mem_whiteTails_iff {N : ResolvableNetwork V} {B : Finset V} :
    B ∈ N.whiteTails ↔ Reach.white B ∈ N.reaches := by
  rw [whiteTails_def, Finset.mem_filterMap]
  refine ⟨?_, fun h ↦ ⟨Reach.white B, h, rfl⟩⟩
  rintro ⟨r, hr, hmatch⟩
  cases r <;> simp_all

/-- Every white tail of `N` belongs to `N.subnetworks`. -/
theorem whiteTails_subset_subnetworks (N : ResolvableNetwork V) :
    N.whiteTails ⊆ N.subnetworks := by
  intro B hB
  exact N.valid_of_mem_reaches (.white B) (mem_whiteTails_iff.mp hB)

/-- Every white tail of `N` is non-empty. -/
theorem nonempty_of_mem_whiteTails {N : ResolvableNetwork V} {B : Finset V}
    (hB : B ∈ N.whiteTails) : B.Nonempty :=
  N.nonempty_of_mem_subnetworks B (N.whiteTails_subset_subnetworks hB)

/-- Every white tail of `N` is contained in `N.varUniverse`. -/
theorem subset_varUniverse_of_mem_whiteTails [DecidableEq V] {N : ResolvableNetwork V}
    {B : Finset V} (hB : B ∈ N.whiteTails) : B ⊆ N.varUniverse :=
  subset_varUniverse_of_mem_subnetworks (N.whiteTails_subset_subnetworks hB)

/-- The family of black heads `A` such that `(A, Sink) ∈ N.reaches`. -/
def blackHeads (N : ResolvableNetwork V) : Finset (Finset V) :=
  N.reaches.filterMap
    (fun r ↦ match r with | .black A => some A | _ => none)
    (fun r₁ r₂ a h₁ h₂ ↦ by cases r₁ <;> cases r₂ <;> simp_all)

lemma blackHeads_def (N : ResolvableNetwork V) :
    N.blackHeads = N.reaches.filterMap
      (fun r ↦ match r with | .black A => some A | _ => none)
      (fun r₁ r₂ a h₁ h₂ ↦ by cases r₁ <;> cases r₂ <;> simp_all) := rfl

@[simp, grind =]
theorem mem_blackHeads_iff {N : ResolvableNetwork V} {A : Finset V} :
    A ∈ N.blackHeads ↔ Reach.black A ∈ N.reaches := by
  rw [blackHeads_def, Finset.mem_filterMap]
  refine ⟨?_, fun h ↦ ⟨Reach.black A, h, rfl⟩⟩
  rintro ⟨r, hr, hmatch⟩
  cases r <;> simp_all

/-- The family of mixed reach pairs `(A, B)` such that `(A, B) ∈ N.reaches`. -/
def mixedPairs (N : ResolvableNetwork V) : Finset (Finset V × Finset V) :=
  N.reaches.filterMap
    (fun r ↦ match r with | .mixed A B => some (A, B) | _ => none)
    (fun r₁ r₂ p h₁ h₂ ↦ by
      cases r₁ <;> cases r₂ <;> cases h₁ <;> cases h₂; rfl)

lemma mixedPairs_def (N : ResolvableNetwork V) :
    N.mixedPairs = N.reaches.filterMap
      (fun r ↦ match r with | .mixed A B => some (A, B) | _ => none)
      (fun r₁ r₂ p h₁ h₂ ↦ by
        cases r₁ <;> cases r₂ <;> cases h₁ <;> cases h₂; rfl) := rfl

@[simp, grind =]
theorem mem_mixedPairs_iff {N : ResolvableNetwork V} {A B : Finset V} :
    (A, B) ∈ N.mixedPairs ↔ Reach.mixed A B ∈ N.reaches := by
  rw [mixedPairs_def, Finset.mem_filterMap]
  refine ⟨?_, fun h ↦ ⟨Reach.mixed A B, h, rfl⟩⟩
  rintro ⟨r, hr, hmatch⟩
  cases r <;> simp_all

/-- Adjoins a batch `Δ` of non-empty white tails as white reaches to `N`, adding `Δ` to both
`N.subnetworks` and `N.reaches.image ...`. -/
def addWhiteTails [DecidableEq V] (N : ResolvableNetwork V) (Δ : Finset (Finset V))
    (hΔ_ne : ∀ B ∈ Δ, B.Nonempty) : ResolvableNetwork V where
  subnetworks := N.subnetworks ∪ Δ
  reaches := N.reaches ∪ Δ.image Reach.white
  nonempty_of_mem_subnetworks := fun S hS ↦ by
    rcases Finset.mem_union.mp hS with hSN | hΔ
    · exact N.nonempty_of_mem_subnetworks S hSN
    · exact hΔ_ne S hΔ
  valid_of_mem_reaches := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hrN | hrΔ
    · exact (N.valid_of_mem_reaches r hrN).mono Finset.subset_union_left
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hrΔ
      exact Finset.mem_union_right _ hB

@[simp]
theorem addWhiteTails_subnetworks [DecidableEq V] (N : ResolvableNetwork V) (Δ : Finset (Finset V))
    (hΔ_ne : ∀ B ∈ Δ, B.Nonempty) :
    (N.addWhiteTails Δ hΔ_ne).subnetworks = N.subnetworks ∪ Δ := rfl

@[simp]
theorem addWhiteTails_reaches [DecidableEq V] (N : ResolvableNetwork V) (Δ : Finset (Finset V))
    (hΔ_ne : ∀ B ∈ Δ, B.Nonempty) :
    (N.addWhiteTails Δ hΔ_ne).reaches = N.reaches ∪ Δ.image Reach.white := rfl

@[simp]
theorem addWhiteTails_whiteTails [DecidableEq V] (N : ResolvableNetwork V) (Δ : Finset (Finset V))
    (hΔ_ne : ∀ B ∈ Δ, B.Nonempty) :
    (N.addWhiteTails Δ hΔ_ne).whiteTails = N.whiteTails ∪ Δ := by
  ext B
  simp [mem_whiteTails_iff, Finset.mem_union]

/-- Adjoining white tails already contained in `N.varUniverse` preserves the variable
universe `N.varUniverse`. -/
theorem addWhiteTails_varUniverse_eq [DecidableEq V] (N : ResolvableNetwork V)
    (Δ : Finset (Finset V)) (hΔ_ne : ∀ B ∈ Δ, B.Nonempty)
    (hΔ_sub : ∀ B ∈ Δ, B ⊆ N.varUniverse) :
    (N.addWhiteTails Δ hΔ_ne).varUniverse = N.varUniverse := by
  apply Finset.Subset.antisymm
  · rw [varUniverse_def, addWhiteTails_subnetworks, Finset.sup_union]
    exact sup_le Finset.Subset.rfl (Finset.sup_le fun B hB ↦ hΔ_sub B hB)
  · exact Finset.sup_mono Finset.subset_union_left

/-! ### 5. Network Evaluation, CNF Formula, and Satisfiability -/

/-- Evaluates all reaches of `N` under Boolean assignment `α : V → Bool`. -/
noncomputable def eval (N : ResolvableNetwork V) (α : V → Bool) : Bool :=
  decide (∀ r ∈ N.reaches, r.eval α = true)

lemma eval_def (N : ResolvableNetwork V) (α : V → Bool) :
    N.eval α = decide (∀ r ∈ N.reaches, r.eval α = true) := rfl

@[simp, grind =]
theorem eval_eq_true_iff {N : ResolvableNetwork V} {α : V → Bool} :
    N.eval α = true ↔ ∀ r ∈ N.reaches, r.eval α = true :=
  decide_eq_true_iff

@[simp, grind =]
theorem eval_eq_false_iff {N : ResolvableNetwork V} {α : V → Bool} :
    N.eval α = false ↔ ∃ r ∈ N.reaches, r.eval α = false := by
  simp [eval_def]

@[simp]
theorem eval_empty (α : V → Bool) : (empty : ResolvableNetwork V).eval α = true := by
  simp [eval_def]

/-- The associated CNF propositional formula of a resolvable network `N`. -/
noncomputable def toPropFormula (N : ResolvableNetwork V) : PropositionalLogic.PropFormula V :=
  PropositionalLogic.conjList (N.reaches.toList.map Reach.toPropFormula)

lemma toPropFormula_def (N : ResolvableNetwork V) :
    N.toPropFormula = PropositionalLogic.conjList (N.reaches.toList.map Reach.toPropFormula) := rfl

/-- Evaluating `N.toPropFormula` matches `N.eval α`. -/
@[simp]
theorem propEval_toPropFormula (N : ResolvableNetwork V) (α : V → Bool) :
    PropositionalLogic.eval α N.toPropFormula = N.eval α := by
  apply Bool.eq_iff_iff.mpr
  simp [toPropFormula_def, eval_eq_true_iff]

/-- The old white abstraction `F_{W} = ⋀_{B ∈ W} (⋁_{b ∈ B} b)` of `N`. -/
noncomputable def whiteFormula (N : ResolvableNetwork V) : PropositionalLogic.PropFormula V :=
  PropositionalLogic.conjList (N.whiteTails.toList.map fun B ↦ (Reach.white B).toPropFormula)

lemma whiteFormula_def (N : ResolvableNetwork V) :
    N.whiteFormula =
      PropositionalLogic.conjList
        (N.whiteTails.toList.map fun B ↦ (Reach.white B).toPropFormula) := rfl

@[simp]
theorem propEval_whiteFormula_eq_true_iff (N : ResolvableNetwork V) (α : V → Bool) :
    PropositionalLogic.eval α N.whiteFormula = true ↔
      ∀ B ∈ N.whiteTails, ∃ b ∈ B, α b = true := by
  simp [whiteFormula_def]

/-- Satisfiability of a resolvable network `N`. -/
def IsSatisfiable (N : ResolvableNetwork V) : Prop :=
  ∃ α : V → Bool, N.eval α = true

lemma isSatisfiable_def (N : ResolvableNetwork V) :
    N.IsSatisfiable = ∃ α : V → Bool, N.eval α = true := rfl

@[simp, grind =]
theorem isSatisfiable_iff {N : ResolvableNetwork V} :
    N.IsSatisfiable ↔ ∃ α : V → Bool, N.eval α = true := Iff.rfl

/-- `N` is satisfiable if and only if its associated CNF formula `N.toPropFormula` is
satisfiable in `PropositionalLogic`. -/
theorem isSatisfiable_iff_propFormula (N : ResolvableNetwork V) :
    N.IsSatisfiable ↔ PropositionalLogic.IsSatisfiable N.toPropFormula := by
  simp [PropositionalLogic.isSatisfiable_iff]

/-- If `N` contains the empty reach `(Source, Sink)`, then `N` is unsatisfiable. -/
theorem not_isSatisfiable_of_empty_mem {N : ResolvableNetwork V} (hem : Reach.empty ∈ N.reaches) :
    ¬ N.IsSatisfiable := by
  rintro ⟨α, hα⟩
  have he := (eval_eq_true_iff.mp hα) .empty hem
  simp at he

/-- If `N` has no white reaches and does not contain the empty reach, then the all-false
assignment satisfies `N`. -/
theorem isSatisfiable_of_whiteTails_eq_empty {N : ResolvableNetwork V}
    (hw : N.whiteTails = ∅) (hem : Reach.empty ∉ N.reaches) : N.IsSatisfiable := by
  refine ⟨fun _ ↦ false, eval_eq_true_iff.mpr fun r hr ↦ ?_⟩
  have hvalid := N.valid_of_mem_reaches r hr
  cases r with
  | mixed A B =>
    obtain ⟨a, ha⟩ := N.nonempty_of_mem_subnetworks A hvalid.1
    rw [Reach.eval_eq_true_iff]
    exact Or.inl ⟨a, ha, rfl⟩
  | white B =>
    have hBw : B ∈ N.whiteTails := mem_whiteTails_iff.mpr hr
    rw [hw] at hBw
    exact False.elim (Finset.notMem_empty _ hBw)
  | black A =>
    obtain ⟨a, ha⟩ := N.nonempty_of_mem_subnetworks A hvalid
    rw [Reach.eval_eq_true_iff]
    exact Or.inl ⟨a, ha, rfl⟩
  | empty => exact False.elim (hem hr)

/-- A reach `r` is a logical consequence of `N` iff `N.toPropFormula` entails `r.toPropFormula`. -/
theorem entails_reach_iff (N : ResolvableNetwork V) (r : Reach V) :
    PropositionalLogic.Entails N.toPropFormula r.toPropFormula ↔
      ∀ α : V → Bool, N.eval α = true → r.eval α = true := by
  rw [PropositionalLogic.entails_iff_eval]
  simp

/-- Adjoining reaches that are logical consequences of `N` preserves satisfiability. -/
theorem addWhiteTails_isSatisfiable_iff [DecidableEq V] {N : ResolvableNetwork V}
    {Δ : Finset (Finset V)} (hΔ_ne : ∀ B ∈ Δ, B.Nonempty)
    (hΔ_sound : ∀ B ∈ Δ, ∀ α : V → Bool, N.eval α = true → (Reach.white B).eval α = true) :
    (N.addWhiteTails Δ hΔ_ne).IsSatisfiable ↔ N.IsSatisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, eval_eq_true_iff.mpr fun r hr ↦ ?_⟩
    exact (eval_eq_true_iff.mp hα) r (Finset.mem_union_left _ hr)
  · rintro ⟨α, hα⟩
    refine ⟨α, eval_eq_true_iff.mpr fun r hr ↦ ?_⟩
    rcases Finset.mem_union.mp hr with hrN | hrΔ
    · exact (eval_eq_true_iff.mp hα) r hrN
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hrΔ
      exact hΔ_sound B hB α hα

end Basic

end ResolvableNetwork

end Papers.arxiv_2609_34880
