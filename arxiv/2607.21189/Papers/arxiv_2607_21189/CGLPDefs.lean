module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.Syntax
public import Papers.arxiv_2607_21189.TransitionSystem


import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Basic

/-!
# Concurrent GLP (cGLP) Operational Semantics Definitions

This module defines goal identity (`def:goal-identity`), the cGLP transition system
(`def:cglp-ts`), and cGLP proper runs (`def:cglp-proper-run`, `main.tex:285-323`) of Ehud Shapiro,
*GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`).

## Main definitions

- `IdAtom`, `IdGoal`, `Resolvent`: unit goals with persistent spawn-time identifiers and
  asynchronous resolvents.
- `CGLPAction`, `CGLPReduceData`, `CGLPCommData`, `CGLPStep`, `cGLPTransitionSystem`: cGLP
  Reduce and Communicate transitions and transition equivalence `~`.
- `CGLPRun`, `CGLPRun.IsProper`, `CGLPRun.IsLiteralProper`, `CGLPRun.IsSuccessful`: proper cGLP
  runs and outcomes.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Goal Identity and Asynchronous Resolvents (Definitions 2.10 & 2.11) -/

/-- A unit goal carrying a persistent unique identifier assigned at spawn time
(Definition 2.10, `def:goal-identity`). -/
@[ext]
structure IdAtom (L : Language.{u, v}) (V : Type w) (Id : Type z) : Type (max u v w z) where
  /-- Persistent unique goal identifier. -/
  id : Id
  /-- Underlying GLP unit goal. -/
  atom : Atom L (GLPVar V)

/-- A goal multiset with persistent identifiers. -/
abbrev IdGoal (L : Language.{u, v}) (V : Type w) (Id : Type z) := List (IdAtom L V Id)

/-- Forget goal identifiers to obtain the plain goal `Goal L (GLPVar V)`. -/
@[expose] def idGoalToGoal {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) : Goal L (GLPVar V) :=
  g.map IdAtom.atom

@[simp] theorem idGoalToGoal_nil {L : Language.{u, v}} {V : Type w} {Id : Type z} :
    idGoalToGoal (L := L) (V := V) (Id := Id) [] = [] := rfl

@[simp] theorem idGoalToGoal_cons {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (a : IdAtom L V Id) (g : IdGoal L V Id) :
    idGoalToGoal (a :: g) = a.atom :: idGoalToGoal g := rfl

theorem idGoalToGoal_append {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g₁ g₂ : IdGoal L V Id) :
    idGoalToGoal (g₁ ++ g₂) = idGoalToGoal g₁ ++ idGoalToGoal g₂ := List.map_append

theorem mem_idGoalToGoal_iff {L : Language.{u, v}} {V : Type w} {Id : Type z}
    {g : IdGoal L V Id} {a : Atom L (GLPVar V)} :
    a ∈ idGoalToGoal g ↔ ∃ ga ∈ g, ga.atom = a := List.mem_map

theorem idGoalToGoal_eq_map {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) :
    idGoalToGoal g = g.map IdAtom.atom := rfl

theorem idGoalToGoal_getElem? {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (i : ℕ) :
    (idGoalToGoal g)[i]? = g[i]?.map IdAtom.atom :=
  List.getElem?_map

theorem idGoalToGoal_eq_nil_iff {L : Language.{u, v}} {V : Type w} {Id : Type z}
    {g : IdGoal L V Id} :
    idGoalToGoal g = [] ↔ g = [] :=
  List.map_eq_nil_iff

/-- List of identifiers of goals in `g`. -/
@[expose] def idGoalIds {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) : List Id :=
  g.map IdAtom.id

@[simp] theorem idGoalIds_nil {L : Language.{u, v}} {V : Type w} {Id : Type z} :
    idGoalIds (L := L) (V := V) (Id := Id) [] = [] := rfl

@[simp] theorem idGoalIds_cons {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (a : IdAtom L V Id) (g : IdGoal L V Id) :
    idGoalIds (a :: g) = a.id :: idGoalIds g := rfl

theorem idGoalIds_append {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g₁ g₂ : IdGoal L V Id) :
    idGoalIds (g₁ ++ g₂) = idGoalIds g₁ ++ idGoalIds g₂ := List.map_append

theorem mem_idGoalIds_iff {L : Language.{u, v}} {V : Type w} {Id : Type z}
    {g : IdGoal L V Id} {i : Id} :
    i ∈ idGoalIds g ↔ ∃ ga ∈ g, ga.id = i := List.mem_map

/-- Variable occurrences in an identified goal, preserving multiplicity. -/
@[expose] def idGoalVars {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) : List (GLPVar V) :=
  goalVars (idGoalToGoal g)

@[simp] theorem idGoalVars_nil {L : Language.{u, v}} {V : Type w} {Id : Type z} :
    idGoalVars (L := L) (V := V) (Id := Id) [] = [] := rfl

@[simp] theorem idGoalVars_cons {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (a : IdAtom L V Id) (g : IdGoal L V Id) :
    idGoalVars (a :: g) = a.atom.vars ++ idGoalVars g := rfl

theorem idGoalVars_append {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g₁ g₂ : IdGoal L V Id) :
    idGoalVars (g₁ ++ g₂) = idGoalVars g₁ ++ idGoalVars g₂ := by
  simp [idGoalVars, idGoalToGoal_append, goalVars_append]

theorem mem_idGoalVars_iff {L : Language.{u, v}} {V : Type w} {Id : Type z}
    {g : IdGoal L V Id} {v : GLPVar V} :
    v ∈ idGoalVars g ↔ ∃ ga ∈ g, v ∈ ga.atom.vars := by
  simp [idGoalVars, mem_goalVars_iff, mem_idGoalToGoal_iff]

theorem idGoalVars_eq_goalVars {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) :
    idGoalVars g = goalVars (idGoalToGoal g) := rfl

/-- Apply a substitution to an identified goal while preserving all goal identifiers
(Definition 2.10). -/
@[expose] def substIdGoal {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) : IdGoal L V Id :=
  g.map (fun a => ⟨a.id, a.atom.subst σ⟩)

@[simp] theorem substIdGoal_nil {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (σ : GLPVar V → L.Term (GLPVar V)) :
    substIdGoal (L := L) (V := V) (Id := Id) [] σ = [] := rfl

@[simp] theorem substIdGoal_cons {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (a : IdAtom L V Id) (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) :
    substIdGoal (a :: g) σ = ⟨a.id, a.atom.subst σ⟩ :: substIdGoal g σ := rfl

theorem substIdGoal_append {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g₁ g₂ : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) :
    substIdGoal (g₁ ++ g₂) σ = substIdGoal g₁ σ ++ substIdGoal g₂ σ := List.map_append

theorem mem_substIdGoal_iff {L : Language.{u, v}} {V : Type w} {Id : Type z}
    {g : IdGoal L V Id} {σ : GLPVar V → L.Term (GLPVar V)} {b : IdAtom L V Id} :
    b ∈ substIdGoal g σ ↔ ∃ a ∈ g, (⟨a.id, a.atom.subst σ⟩ : IdAtom L V Id) = b := List.mem_map

theorem substIdGoal_eq_map {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) :
    substIdGoal g σ = g.map (fun a => ⟨a.id, a.atom.subst σ⟩) := rfl

theorem substIdGoal_getElem? {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) (i : ℕ) :
    (substIdGoal g σ)[i]? = g[i]?.map (fun a => ⟨a.id, a.atom.subst σ⟩) :=
  List.getElem?_map

theorem idGoalToGoal_subst {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) :
    idGoalToGoal (substIdGoal g σ) = substGoal (idGoalToGoal g) σ := by
  induction g with
  | nil => rfl
  | cons a rest ih => simp [ih]

theorem idGoalVars_subst {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) :
    idGoalVars (substIdGoal g σ) = (idGoalVars g).flatMap (fun x => termVars (σ x)) := by
  rw [idGoalVars_eq_goalVars, idGoalToGoal_subst, goalVars_subst, ← idGoalVars_eq_goalVars]

theorem idGoalIds_subst {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (g : IdGoal L V Id) (σ : GLPVar V → L.Term (GLPVar V)) :
    idGoalIds (substIdGoal g σ) = idGoalIds g := by
  simp [idGoalIds, substIdGoal, List.map_map, Function.comp_def]

/-- Remove the element at index `idx` from a list (splitting `l = pre ++ a :: post` into
`pre ++ post`). -/
@[expose] def listRemoveAt {α : Type*} : List α → ℕ → List α
  | [], _ => []
  | _ :: tl, 0 => tl
  | hd :: tl, n + 1 => hd :: listRemoveAt tl n

@[simp] theorem listRemoveAt_nil {α : Type*} (n : ℕ) :
    listRemoveAt ([] : List α) n = [] := rfl

@[simp] theorem listRemoveAt_zero {α : Type*} (hd : α) (tl : List α) :
    listRemoveAt (hd :: tl) 0 = tl := rfl

@[simp] theorem listRemoveAt_succ {α : Type*} (hd : α) (tl : List α) (n : ℕ) :
    listRemoveAt (hd :: tl) (n + 1) = hd :: listRemoveAt tl n := rfl

theorem listRemoveAt_perm {α : Type*} {l : List α} {idx : ℕ} {a : α}
    (h : l[idx]? = some a) :
    (a :: listRemoveAt l idx).Perm l := by
  induction l generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.Perm.refl _
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      exact List.Perm.trans (List.Perm.swap hd a _) (List.Perm.cons hd (ih h))

/-- An asynchronous resolvent `(G, σ)` over a GLP program `P` (Definition 2.11, `def:cglp-ts`).
Note: we deliberately do NOT bake `GoalSatisfiesSO` into `Resolvent` so that SO preservation
(Proposition 2.14) is a genuine, non-tautological theorem about the transition relation. -/
structure Resolvent (L : Language.{u, v}) (V : Type w) (Id : Type z) : Type (max u v w z) where
  /-- Current multiset of identified unit goals `G`. -/
  goals : IdGoal L V Id
  /-- Accumulated readers substitution `σ`. -/
  subst : ReaderSubst L V

/-- Action tag identifying a cGLP transition up to the cGLP transition equivalence `~`
(Definition 2.11(4), `def:cglp-ts`): either reducing goal `gid` with clause index `cIdx`,
or communicating the counterpart of writer `x`'s assignment to goal `gid`. -/
inductive CGLPAction (V : Type w) (Id : Type z) : Type (max w z)
  | reduce (gid : Id) (clauseIdx : ℕ)
  | communicate (gid : Id) (var : V)
  deriving DecidableEq

/-- A single cGLP Reduce step `(G, σ) → (G', σ')` (Definition 2.11(3a), `def:cglp-ts`),
recording the chosen goal, first applicable clause, renaming, writer MGU, and fresh IDs. -/
structure CGLPReduceData {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
    (P : GLPProgram L V) (r r' : Resolvent L V Id) : Type (max u v w z) where
  /-- Index of the reduced unit goal `A` in `r.goals`. -/
  goalIdx : ℕ
  /-- The reduced identified unit goal `A`. -/
  goal : IdAtom L V Id
  /-- `goal` sits at `goalIdx` in `r.goals`. -/
  goal_mem : r.goals[goalIdx]? = some goal
  /-- Index of the selected clause `C` in `P.clauses`. -/
  clauseIdx : ℕ
  /-- The selected clause `C`. -/
  clause : Clause L (GLPVar V)
  /-- `clause` sits at `clauseIdx` in `P.clauses`. -/
  clause_mem : P.clauses[clauseIdx]? = some clause
  /-- First-clause priority: no earlier clause in `P` can reduce `goal.atom`. -/
  first_clause : ∀ j < clauseIdx, ∀ c', P.clauses[j]? = some c' → ¬ CanReduceWith goal.atom c'
  /-- GLP renaming `ρ` renaming `clause` apart from `goal.atom`. -/
  rename : GLPRenaming V
  /-- `clause ρ` is apart from `goal.atom`. -/
  apart_goal : VarsApart (clause.relabel rename.apply).vars goal.atom.vars
  /-- Writer MGU `σ̂` of `goal.atom` and `H = (clause ρ).head`. -/
  mgu : WriterSubst L V
  /-- Proof that `mgu` is a writer MGU of `goal.atom` and `(clause ρ).head`. -/
  is_mgu : IsWriterMGU goal.atom (clause.relabel rename.apply).head mgu
  /-- Fresh identifiers assigned to the spawned body goals `B = (clause ρ).body`. -/
  bodyIds : List Id
  /-- Number of fresh identifiers matches the body length. -/
  bodyIds_len : bodyIds.length = (clause.relabel rename.apply).body.length
  /-- Spawned identifiers are distinct. -/
  bodyIds_nodup : bodyIds.Nodup
  /-- Spawned identifiers are disjoint from existing goal identifiers. -/
  bodyIds_fresh : bodyIds.Disjoint (idGoalIds r.goals)
  /-- Resulting goals `G' = (G \ {A} ∪ B) σ̂`. -/
  goals_eq : r'.goals =
    substIdGoal
      (listRemoveAt r.goals goalIdx ++
        (bodyIds.zipWith IdAtom.mk (clause.relabel rename.apply).body))
      mgu.toFun
  /-- Resulting readers substitution `σ' = σ ∘ σ̂?`. -/
  subst_eq : r'.subst = r.subst.comp (ReaderSubst.ofWriterSubst mgu)

/-- A single cGLP Communicate step `(G, σ) → (G', σ')` (Definition 2.11(3b), `def:cglp-ts`). -/
structure CGLPCommData {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
    (r r' : Resolvent L V Id) : Type (max u v w z) where
  /-- Index of the unit goal containing `X?`. -/
  goalIdx : ℕ
  /-- The unit goal containing `X?`. -/
  goal : IdAtom L V Id
  /-- `goal` sits at `goalIdx` in `r.goals`. -/
  goal_mem : r.goals[goalIdx]? = some goal
  /-- The writer/reader base variable `X`. -/
  var : V
  /-- The assigned term `T` with `{X? := T} ∈ σ`. -/
  term : L.Term (GLPVar V)
  /-- `{X? := T} ∈ r.subst`. -/
  mem_subst : r.subst.map var = some term
  /-- `X?` occurs in `goal.atom`. -/
  mem_goal : GLPVar.reader var ∈ goal.atom.vars
  /-- `G' = G{X? := T}` (preserving goal identities). -/
  goals_eq : r'.goals =
    substIdGoal r.goals (ReaderSubst.single var term (r.subst.not_writer var term mem_subst)).toFun
  /-- `σ' = σ`. -/
  subst_eq : r'.subst = r.subst
  /-- Non-stuttering (`G' ≠ G`). -/
  goals_ne : r'.goals ≠ r.goals

/-- A witnessed cGLP step (either Reduce or Communicate). -/
inductive CGLPStepData {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
    (P : GLPProgram L V) (r r' : Resolvent L V Id) : Type (max u v w z)
  | reduce (d : CGLPReduceData P r r')
  | comm (d : CGLPCommData r r')

/-- Extract the action tag (`CGLPAction`) of a witnessed cGLP step (Definition 2.11(4)). -/
@[expose] def CGLPStepData.action {L : Language.{u, v}} {V : Type w} {Id : Type z}
    [DecidableEq V] {P : GLPProgram L V} {r r' : Resolvent L V Id} :
    CGLPStepData P r r' → CGLPAction V Id
  | .reduce d => .reduce d.goal.id d.clauseIdx
  | .comm d => .communicate d.goal.id d.var

/-- The cGLP transition relation on pairs of resolvents. -/
def CGLPStep {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
    (P : GLPProgram L V) (r r' : Resolvent L V Id) : Prop :=
  Nonempty (CGLPStepData P r r') ∧ r ≠ r'

/-- Configuration of the cGLP transition system carrying the resolvent and the last action
tag (or `none` at `c₀`), so that transition equivalence `~` (Definition 2.11(4)) is
unambiguously an equivalence relation on all transitions without baking SO into states. -/
structure CGLPConfig (L : Language.{u, v}) (V : Type w) (Id : Type z) : Type (max u v w z) where
  /-- Current asynchronous resolvent `(G, σ)`. -/
  res : Resolvent L V Id
  /-- Action tag of the transition that produced this configuration (`none` initially). -/
  lastAction : Option (CGLPAction V Id)

/-- The cGLP transition system over program `P` and initial goal `g₀`
(Definition 2.11, `def:cglp-ts`). -/
def cGLPTransitionSystem {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
    (P : GLPProgram L V) (g₀ : IdGoal L V Id) :
    TransitionSystem (CGLPConfig L V Id) where
  init := ⟨⟨g₀, ReaderSubst.empty⟩, none⟩
  step := fun c c' =>
    ∃ (s : CGLPStepData P c.res c'.res), c.res ≠ c'.res ∧ c'.lastAction = some s.action
  ne_of_step := fun ⟨_, hne, _⟩ hEq => hne (congrArg CGLPConfig.res hEq)
  equiv := fun t₁ t₂ => t₁.dst.lastAction = t₂.dst.lastAction
  isEquivalence := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  mandatory := fun _ => True
  mandatory_respects := fun _ => Iff.rfl

/-! ### Finite Witnessed cGLP Runs and Proper Runs (Definition 2.12, `def:cglp-proper-run`) -/

/-- A finite cGLP run `(G₀, σ₀) → ⋯ → (Gₙ, σₙ)` represented inductively as a chain of
witnessed cGLP steps starting from `(g₀, ∅)`. -/
inductive CGLPRun {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
    (P : GLPProgram L V) (g₀ : IdGoal L V Id) :
    Resolvent L V Id → Type (max u v w z)
  | nil : CGLPRun P g₀ ⟨g₀, ReaderSubst.empty⟩
  | snoc {r r' : Resolvent L V Id} :
      CGLPRun P g₀ r → CGLPStepData P r r' → CGLPRun P g₀ r'

namespace CGLPRun

variable {L : Language.{u, v}} {V : Type w} {Id : Type z} [DecidableEq V]
variable {P : GLPProgram L V} {g₀ : IdGoal L V Id}

/-- Number of steps `n` in a finite cGLP run. -/
@[expose] def length : {r : Resolvent L V Id} → CGLPRun P g₀ r → ℕ
  | _, nil => 0
  | _, snoc prev _ => prev.length + 1

@[simp] theorem length_nil : (nil (P := P) (g₀ := g₀)).length = 0 := rfl

@[simp] theorem length_snoc {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (st : CGLPStepData P r r') : (snoc prev st).length = prev.length + 1 := rfl

/-- The `i`-th resolvent `(Gᵢ, σᵢ)` along a finite cGLP run (`0 ≤ i ≤ n`). -/
@[expose] def resolventAt : {r : Resolvent L V Id} → (run : CGLPRun P g₀ r) →
    (i : ℕ) → i ≤ run.length → Resolvent L V Id
  | _, nil, _, _ => ⟨g₀, ReaderSubst.empty⟩
  | r', snoc prev _, i, _ =>
    if h : i ≤ prev.length then prev.resolventAt i h else r'

@[simp] theorem resolventAt_nil (i : ℕ) (hi : i ≤ (nil (P := P) (g₀ := g₀)).length) :
    (nil (P := P) (g₀ := g₀)).resolventAt i hi = ⟨g₀, ReaderSubst.empty⟩ := rfl

theorem resolventAt_snoc_of_le {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (st : CGLPStepData P r r') {i : ℕ} (hi : i ≤ prev.length)
    (hi' : i ≤ (snoc prev st).length) :
    (snoc prev st).resolventAt i hi' = prev.resolventAt i hi := by
  simp [resolventAt, hi]

theorem resolventAt_snoc_of_gt {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (st : CGLPStepData P r r') {i : ℕ} (hi : ¬ i ≤ prev.length)
    (hi' : i ≤ (snoc prev st).length) :
    (snoc prev st).resolventAt i hi' = r' := by
  simp [resolventAt, hi]

theorem resolventAt_length {r : Resolvent L V Id} (run : CGLPRun P g₀ r) :
    run.resolventAt run.length (Nat.le_refl _) = r := by
  cases run with
  | nil => rfl
  | snoc prev _ => simp [resolventAt, length]

theorem resolventAt_zero {r : Resolvent L V Id} (run : CGLPRun P g₀ r) :
    run.resolventAt 0 (Nat.zero_le _) = ⟨g₀, ReaderSubst.empty⟩ := by
  induction run with
  | nil => rfl
  | snoc prev _ ih =>
    simp only [resolventAt, Nat.zero_le, ↓reduceDIte]
    exact ih

theorem resolventAt_last {r : Resolvent L V Id} (run : CGLPRun P g₀ r) :
    run.resolventAt run.length (le_refl _) = r := by
  cases run with
  | nil => rfl
  | snoc prev _ =>
    simp [resolventAt, length]

/-- All GLP variables ever introduced in `g₀` or any renamed clause of the run. -/
@[expose] def usedVars : {r : Resolvent L V Id} → CGLPRun P g₀ r → List (GLPVar V)
  | _, nil => idGoalVars g₀
  | _, snoc prev (.reduce d) => prev.usedVars ++ (d.clause.relabel d.rename.apply).vars
  | _, snoc prev (.comm _) => prev.usedVars

@[simp] theorem usedVars_nil : (nil (P := P) (g₀ := g₀)).usedVars = idGoalVars g₀ := rfl

@[simp] theorem usedVars_snoc_reduce {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (d : CGLPReduceData P r r') :
    (snoc prev (.reduce d)).usedVars =
      prev.usedVars ++ (d.clause.relabel d.rename.apply).vars := rfl

@[simp] theorem usedVars_snoc_comm {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (d : CGLPCommData r r') :
    (snoc prev (.comm d)).usedVars = prev.usedVars := rfl

/-- All goal identifiers ever used in `g₀` or spawned during the run. -/
@[expose] def usedIds : {r : Resolvent L V Id} → CGLPRun P g₀ r → List Id
  | _, nil => idGoalIds g₀
  | _, snoc prev (.reduce d) => prev.usedIds ++ d.bodyIds
  | _, snoc prev (.comm _) => prev.usedIds

@[simp] theorem usedIds_nil : (nil (P := P) (g₀ := g₀)).usedIds = idGoalIds g₀ := rfl

@[simp] theorem usedIds_snoc_reduce {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (d : CGLPReduceData P r r') :
    (snoc prev (.reduce d)).usedIds = prev.usedIds ++ d.bodyIds := rfl

@[simp] theorem usedIds_snoc_comm {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (d : CGLPCommData r r') :
    (snoc prev (.comm d)).usedIds = prev.usedIds := rfl

/-- Standardized-apart proper cGLP run: every Reduce step renames its clause apart from all
variables previously introduced anywhere in the computation (`prev.usedVars`, covering both
goals and substitutions) and assigns goal IDs fresh across the entire run. -/
def IsProper : {r : Resolvent L V Id} → CGLPRun P g₀ r → Prop
  | _, nil => (idGoalIds g₀).Nodup
  | _, snoc prev (.reduce d) =>
    prev.IsProper ∧
    VarsApart (d.clause.relabel d.rename.apply).vars prev.usedVars ∧
    d.bodyIds.Disjoint prev.usedIds
  | _, snoc prev (.comm _) => prev.IsProper

theorem isProper_nil_iff :
    (CGLPRun.nil (P := P) (g₀ := g₀)).IsProper ↔ (idGoalIds g₀).Nodup := Iff.rfl

theorem isProper_snoc_comm_iff {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (d : CGLPCommData r r') :
    (CGLPRun.snoc prev (.comm d)).IsProper ↔ prev.IsProper := Iff.rfl

theorem isProper_snoc_reduce_iff {r r' : Resolvent L V Id} (prev : CGLPRun P g₀ r)
    (d : CGLPReduceData P r r') :
    (CGLPRun.snoc prev (.reduce d)).IsProper ↔
      prev.IsProper ∧
      VarsApart (d.clause.relabel d.rename.apply).vars prev.usedVars ∧
      d.bodyIds.Disjoint prev.usedIds := Iff.rfl

/-- Verbatim Definition 2.12 (`def:cglp-proper-run`) goal-only condition: for any
`1 ≤ i < n`, every variable occurring in `G_{i+1}` and not in `G_i` does not occur in any
earlier `G_j` (`j < i`). -/
@[expose] def IsLiteralProper {r : Resolvent L V Id} (run : CGLPRun P g₀ r) : Prop :=
  ∀ (i : ℕ) (hi1 : i + 1 ≤ run.length) (v : GLPVar V),
    v ∈ idGoalVars (run.resolventAt (i + 1) hi1).goals →
    v ∉ idGoalVars (run.resolventAt i (Nat.le_of_succ_le hi1)).goals →
    ∀ (j : ℕ) (hj : j < i),
      v ∉ idGoalVars (run.resolventAt j (Nat.le_of_lt (Nat.lt_of_lt_of_le hj
        (Nat.le_of_succ_le hi1)))).goals

/-- A cGLP run is successful if its final goal `Gₙ` is empty (Definition 2.12). -/
@[expose] def IsSuccessful {r : Resolvent L V Id} (_run : CGLPRun P g₀ r) : Prop :=
  r.goals = []

end CGLPRun


end Papers.arxiv_2607_21189
