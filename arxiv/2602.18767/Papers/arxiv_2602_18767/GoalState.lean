module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leni Aniva, Iori Oikawa, David Dill, Clark
   Barrett, "Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4", arXiv:2602.18767v1,
   https://arxiv.org/abs/2602.18767v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18767.Expr
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup

/-!
# Metavariables, Goal States, Coupling, Cross-Section, and Rainbow Guidance

This module formalizes Sections 3.1, 4.2, 5.1, and 5.2 of `arXiv:2602.18767`
(`main.tex`, lines 278–355, 817–832, 1010–1025, 1216–1225):

- Local hypotheses (`Hyp`), goals (`Goal`), and proof goal states (`GoalState`) with
  metavariable assignment stores and well-formedness (`GoalState.WellFormed`).
- Immediate predecessor (`ImmediatePred`, `≺`), transitive successor (`Successor`, `≺⁺`),
  coupled metavariable graph (`coupledGraph : SimpleGraph ℕ`), and cross-section
  (`crossSection`, `maxCrossSection`), with proofs of the paper's coupled vs. uncoupled examples
  (`main.tex:336–339`).
- Rainbow guidance scoring (`rainbowScore`, `rainbowBetter`) proving strict monotonicity along
  `≺` and existence of maximal successor goals on every nonempty acyclic goal state
  (`main.tex:825–832, 1216–1220`).
- Search-view equivalence (`SearchViewEquiv`) via maximal instantiation and the delayed-assignment
  example (`main.tex:1010–1025`).
-/

public section

namespace Papers.arxiv_2602_18767

/-- A local hypothesis `x : ty` in a goal's context (`main.tex:283–288`). -/
@[ext] structure Hyp : Type where
  /-- Unique free-variable identifier of the hypothesis. -/
  fvarId : ℕ
  /-- Type expression of the hypothesis. -/
  ty : NExpr
  deriving DecidableEq, Repr

/-- An unassigned goal `?id[ctx] : target` (`main.tex:286–293`). -/
@[ext] structure Goal : Type where
  /-- Metavariable identifier of the goal. -/
  id : ℕ
  /-- Local context `Γ_?g` of hypotheses. -/
  ctx : List Hyp
  /-- Target type expression `T_?g`. -/
  target : NExpr
  deriving DecidableEq, Repr

/-- Metavariables occurring in a goal's local context. -/
@[expose] def Goal.ctxMVars (g : Goal) : Finset ℕ :=
  g.ctx.foldr (fun h acc => h.ty.mvars ∪ acc) ∅

/-- All metavariables occurring in a goal's target or local context (`main.tex:819–820`). -/
@[expose] def Goal.mentionedMVars (g : Goal) : Finset ℕ :=
  g.target.mvars ∪ g.ctxMVars

/-- Free variable identifiers bound in a goal's local context. -/
@[expose] def Goal.ctxFVars (g : Goal) : Finset ℕ :=
  (g.ctx.map Hyp.fvarId).toFinset

/-- A proof goal state consisting of active (unassigned) goals, a metavariable assignment store,
and fresh metavariable / free-variable counters (`main.tex:288–297`). -/
@[ext] structure GoalState : Type where
  /-- Ordered list of currently active goals. -/
  goals : List Goal
  /-- Partial assignment store mapping assigned metavariable IDs to expressions. -/
  assignments : ℕ → Option NExpr
  /-- Next fresh metavariable identifier. -/
  nextMVar : ℕ
  /-- Next fresh free-variable identifier. -/
  nextFVar : ℕ

/-- Finite set of active goal identifiers in `s`. -/
@[expose] def GoalState.goalIds (s : GoalState) : Finset ℕ :=
  (s.goals.map Goal.id).toFinset

/-- Look up an active goal by metavariable identifier. -/
@[expose] def GoalState.findGoal (s : GoalState) (gid : ℕ) : Option Goal :=
  s.goals.find? (fun g => g.id == gid)

/-- Well-formedness invariant for a `GoalState`:
1. Active goal IDs are pairwise distinct.
2. Every active goal ID is `< nextMVar` and unassigned in `assignments`.
3. Every assigned metavariable ID is `< nextMVar`.
4. Every hypothesis free variable in every active goal is `< nextFVar`. -/
structure GoalState.WellFormed (s : GoalState) : Prop where
  /-- Active goal IDs have no duplicates. -/
  nodup_ids : (s.goals.map Goal.id).Nodup
  /-- Active goal IDs are below `nextMVar`. -/
  goal_id_lt : ∀ g ∈ s.goals, g.id < s.nextMVar
  /-- Active goals have no assignment (`main.tex:288`). -/
  active_unassigned : ∀ g ∈ s.goals, s.assignments g.id = none
  /-- Assigned metavariable IDs are below `nextMVar`. -/
  assigned_lt : ∀ m e, s.assignments m = some e → m < s.nextMVar
  /-- Context free variables are below `nextFVar`. -/
  ctx_fvar_lt : ∀ g ∈ s.goals, ∀ h ∈ g.ctx, h.fvarId < s.nextFVar

/-- Membership in `s.goalIds` holds iff some active goal in `s.goals` has that ID. -/
theorem GoalState.mem_goalIds_iff (s : GoalState) (gid : ℕ) :
    gid ∈ s.goalIds ↔ ∃ g ∈ s.goals, g.id = gid := by
  simp [GoalState.goalIds]

/-! ### Immediate Predecessor, Successors, Coupling Graph, and Cross-Section -/

/-- Immediate predecessor relation `?h ≺ ?g` (`main.tex:817–820`): both `h` and `g` are distinct
active goals of `s` and `h` occurs in `g`'s target or context. -/
@[expose] def GoalState.ImmediatePred (s : GoalState) (h g : ℕ) : Prop :=
  h ≠ g ∧ h ∈ s.goalIds ∧ ∃ goal ∈ s.goals, goal.id = g ∧ h ∈ goal.mentionedMVars

/-- If `s.ImmediatePred h g`, then both `h` and `g` are active goal IDs in `s`. -/
theorem GoalState.ImmediatePred.mem_goalIds {s : GoalState} {h g : ℕ}
    (hp : s.ImmediatePred h g) : h ∈ s.goalIds ∧ g ∈ s.goalIds := by
  refine ⟨hp.2.1, ?_⟩
  rcases hp.2.2 with ⟨goal, hmem, hid, _⟩
  exact (s.mem_goalIds_iff g).mpr ⟨goal, hmem, hid⟩

/-- Transitive successor relation `?h ≺⁺ ?g` (`main.tex:823–824`). -/
@[expose] def GoalState.Successor (s : GoalState) (h g : ℕ) : Prop :=
  Relation.TransGen s.ImmediatePred h g

/-- If `s.Successor h g`, then both `h` and `g` are active goal IDs in `s`. -/
theorem GoalState.Successor.mem_goalIds {s : GoalState} {h g : ℕ}
    (hs : s.Successor h g) : h ∈ s.goalIds ∧ g ∈ s.goalIds := by
  induction hs with
  | single hp => exact hp.mem_goalIds
  | tail _ hp ih => exact ⟨ih.1, hp.mem_goalIds.2⟩

/-- A goal state is acyclic if its predecessor/successor DAG contains no directed cycle. -/
@[expose] def GoalState.IsAcyclic (s : GoalState) : Prop :=
  ∀ g, ¬ s.Successor g g

/-- Symmetric coupling graph on goal identifiers (`main.tex:322–329`): two distinct active goals
are adjacent iff one mentions the other in its target or context. -/
@[expose] def GoalState.coupledGraph (s : GoalState) : SimpleGraph ℕ where
  Adj u v := s.ImmediatePred u v ∨ s.ImmediatePred v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact h.1 rfl⟩

/-- The coupled component of goal `g` in `s`: all active goals connected to `g` in the
coupling graph (`main.tex:331–339`). -/
noncomputable def GoalState.coupledComponent (s : GoalState) (g : ℕ) : Finset ℕ := by
  classical
  exact s.goalIds.filter (fun u => Relation.ReflTransGen s.coupledGraph.Adj g u)

/-- Cross-section of goal `g` in `s` (`main.tex:331–339`): number of active goals coupled to `g`
and its coupled component. -/
noncomputable def GoalState.crossSection (s : GoalState) (g : ℕ) : ℕ :=
  (s.coupledComponent g).card

/-- Maximum cross-section across all active goals of `s` (`main.tex:332–334`). -/
noncomputable def GoalState.maxCrossSection (s : GoalState) : ℕ :=
  s.goalIds.sup s.crossSection

/-- Membership characterization for `coupledComponent`. -/
theorem GoalState.mem_coupledComponent_iff (s : GoalState) (g u : ℕ) :
    u ∈ s.coupledComponent g ↔ u ∈ s.goalIds ∧ Relation.ReflTransGen s.coupledGraph.Adj g u := by
  classical
  simp [GoalState.coupledComponent]

/-- Every active goal belongs to its own coupled component. -/
theorem GoalState.self_mem_coupledComponent {s : GoalState} {g : ℕ} (hg : g ∈ s.goalIds) :
    g ∈ s.coupledComponent g :=
  (s.mem_coupledComponent_iff g g).mpr ⟨hg, Relation.ReflTransGen.refl⟩

/-- Every active goal has cross-section at least `1`. -/
theorem GoalState.crossSection_pos_of_mem {s : GoalState} {g : ℕ} (hg : g ∈ s.goalIds) :
    1 ≤ s.crossSection g :=
  Finset.card_pos.mpr ⟨g, s.self_mem_coupledComponent hg⟩

/-- Cross-section never exceeds the number of active goals. -/
theorem GoalState.crossSection_le_card (s : GoalState) (g : ℕ) :
    s.crossSection g ≤ s.goalIds.card := by
  classical
  exact Finset.card_filter_le _ _

/-- An uncoupled active goal (no neighbors in `coupledGraph`) has cross-section exactly `1`
(`main.tex:337–339`). -/
theorem GoalState.crossSection_eq_one_of_uncoupled {s : GoalState} {g : ℕ}
    (hg : g ∈ s.goalIds) (hunc : ∀ u, ¬ s.coupledGraph.Adj g u) :
    s.crossSection g = 1 := by
  have hcomp : s.coupledComponent g = {g} := by
    ext u
    rw [s.mem_coupledComponent_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hpath⟩
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hadj _ => exact False.elim (hunc _ hadj)
    · rintro rfl
      exact ⟨hg, Relation.ReflTransGen.refl⟩
  simp [GoalState.crossSection, hcomp]

/-- Paper example 1 (`main.tex:336–337`): the coupled goal state
`{?x : ℕ, ?p : ?x - 2 = 0}` has cross-section `2` for both goals. -/
@[expose] def coupledExampleState : GoalState where
  goals := [
    ⟨0, [], .const 1⟩,
    ⟨1, [], .app (.app (.const 2) (.app (.app (.const 3) (.mvar 0)) (.lit 2))) (.lit 0)⟩
  ]
  assignments := fun _ => none
  nextMVar := 2
  nextFVar := 0

/-- Verification of the paper's coupled cross-section example (`main.tex:336–337`). -/
theorem example_coupled_crossSection_eq_two :
    coupledExampleState.crossSection 0 = 2 ∧
      coupledExampleState.crossSection 1 = 2 ∧
      coupledExampleState.maxCrossSection = 2 := by
  have hids : coupledExampleState.goalIds = {0, 1} := by
    decide
  have h01 : coupledExampleState.ImmediatePred 0 1 := by
    refine ⟨by omega, by rw [hids]; simp,
      ⟨1, [], .app (.app (.const 2) (.app (.app (.const 3) (.mvar 0)) (.lit 2))) (.lit 0)⟩,
      ?_, rfl, ?_⟩
    · simp [coupledExampleState]
    · simp [Goal.mentionedMVars, NExpr.mvars_app, NExpr.mvars_const, NExpr.mvars_lit,
        NExpr.mvars_mvar]
  have hadj01 : coupledExampleState.coupledGraph.Adj 0 1 := Or.inl h01
  have hadj10 : coupledExampleState.coupledGraph.Adj 1 0 := Or.inr h01
  have hc0 : coupledExampleState.coupledComponent 0 = {0, 1} := by
    ext u
    rw [coupledExampleState.mem_coupledComponent_iff, hids]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Relation.ReflTransGen.refl⟩
      · exact ⟨Or.inr rfl, Relation.ReflTransGen.single hadj01⟩
  have hc1 : coupledExampleState.coupledComponent 1 = {0, 1} := by
    ext u
    rw [coupledExampleState.mem_coupledComponent_iff, hids]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Relation.ReflTransGen.single hadj10⟩
      · exact ⟨Or.inr rfl, Relation.ReflTransGen.refl⟩
  have hcs0 : coupledExampleState.crossSection 0 = 2 := by
    simp [GoalState.crossSection, hc0]
  have hcs1 : coupledExampleState.crossSection 1 = 2 := by
    simp [GoalState.crossSection, hc1]
  refine ⟨hcs0, hcs1, ?_⟩
  simp [GoalState.maxCrossSection, hids, hcs0, hcs1]

/-- Paper example 2 (`main.tex:337–339`): the uncoupled goal state `{?p : P, ?q : Q}`
has cross-section `1` for both goals. -/
@[expose] def uncoupledExampleState : GoalState where
  goals := [⟨0, [], .const 10⟩, ⟨1, [], .const 11⟩]
  assignments := fun _ => none
  nextMVar := 2
  nextFVar := 0

/-- Verification of the paper's uncoupled cross-section example (`main.tex:337–339`). -/
theorem example_uncoupled_crossSection_eq_one :
    uncoupledExampleState.crossSection 0 = 1 ∧
      uncoupledExampleState.crossSection 1 = 1 ∧
      uncoupledExampleState.maxCrossSection = 1 := by
  have hids : uncoupledExampleState.goalIds = {0, 1} := by decide
  have hnoPred : ∀ a b, ¬ uncoupledExampleState.ImmediatePred a b := by
    intro a b h
    rcases h.2.2 with ⟨goal, hmem, _, hm⟩
    simp only [uncoupledExampleState, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp [Goal.mentionedMVars, Goal.ctxMVars, NExpr.mvars_const] at hm
  have hnoAdj : ∀ a b, ¬ uncoupledExampleState.coupledGraph.Adj a b := by
    intro a b h
    rcases h with h | h
    · exact hnoPred a b h
    · exact hnoPred b a h
  have hcs0 : uncoupledExampleState.crossSection 0 = 1 :=
    uncoupledExampleState.crossSection_eq_one_of_uncoupled (by rw [hids]; simp) (hnoAdj 0)
  have hcs1 : uncoupledExampleState.crossSection 1 = 1 :=
    uncoupledExampleState.crossSection_eq_one_of_uncoupled (by rw [hids]; simp) (hnoAdj 1)
  refine ⟨hcs0, hcs1, ?_⟩
  simp [GoalState.maxCrossSection, hids, hcs0, hcs1]

/-! ### Rainbow Guidance and Maximal Successors (`main.tex:825–832, 1216–1220`) -/

/-- Set of strict predecessors `{?h ∈ goals | ?h ≺⁺ ?g}` of goal `g` in `s`. -/
noncomputable def GoalState.predecessors (s : GoalState) (g : ℕ) : Finset ℕ := by
  classical
  exact s.goalIds.filter (fun h => s.Successor h g)

/-- Rainbow guidance priority score (`main.tex:1216–1220`): number of strict predecessors of `g`.
Higher scores prioritize successor goals over predecessor goals. -/
noncomputable def GoalState.rainbowScore (s : GoalState) (g : ℕ) : ℕ :=
  (s.predecessors g).card

/-- Strict monotonicity of `rainbowScore` along immediate predecessors (`main.tex:1217–1218`):
on any acyclic goal state, `?g ≺ ?h` implies `rainbowScore s g < rainbowScore s h`. -/
theorem GoalState.rainbowScore_strictMono {s : GoalState} (hacyc : s.IsAcyclic)
    {g h : ℕ} (hp : s.ImmediatePred g h) :
    s.rainbowScore g < s.rainbowScore h := by
  classical
  unfold GoalState.rainbowScore GoalState.predecessors
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, Relation.TransGen.tail hu.2 hp⟩
  · intro heq
    have hg_in_h : g ∈ s.goalIds.filter (fun u => s.Successor u h) := by
      simp only [Finset.mem_filter]
      exact ⟨hp.2.1, Relation.TransGen.single hp⟩
    rw [← heq, Finset.mem_filter] at hg_in_h
    exact hacyc g hg_in_h.2

/-- Strict monotonicity of `rainbowScore` along transitive successors `?g ≺⁺ ?h`. -/
theorem GoalState.rainbowScore_strictMono_successor {s : GoalState} (hacyc : s.IsAcyclic)
    {g h : ℕ} (hs : s.Successor g h) :
    s.rainbowScore g < s.rainbowScore h := by
  induction hs with
  | single hp => exact s.rainbowScore_strictMono hacyc hp
  | tail _ hp ih => exact lt_trans ih (s.rainbowScore_strictMono hacyc hp)

private lemma finset_exists_max_nat {α : Type*} (s : Finset α) (f : α → ℕ) (hne : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f b ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert x t hx ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨a, ha, hmax⟩
      by_cases hxa : f a ≤ f x
      · refine ⟨x, Finset.mem_insert_self x t, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact le_rfl
        · exact le_trans (hmax b hbt) hxa
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · omega
        · exact hmax b hbt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
        rw [Finset.mem_singleton.mp hb]⟩

/-- Existence of a maximal successor goal (`main.tex:825–832`): every nonempty acyclic goal state
contains an active goal with no immediate successor, so successor-first state-level transposition
always has a valid choice. -/
theorem GoalState.exists_maximal_successor {s : GoalState} (hacyc : s.IsAcyclic)
    (hne : s.goalIds.Nonempty) :
    ∃ g ∈ s.goalIds, ∀ h, ¬ s.ImmediatePred g h := by
  rcases finset_exists_max_nat s.goalIds s.rainbowScore hne with ⟨g, hg, hmax⟩
  refine ⟨g, hg, fun h hp => ?_⟩
  have hlt := s.rainbowScore_strictMono hacyc hp
  have hle := hmax h hp.mem_goalIds.2
  omega

/-- Index of a goal identifier in `s.goals` (tie-breaker for rainbow guidance; `main.tex:1219`). -/
@[expose] def GoalState.goalIndex (s : GoalState) (g : ℕ) : ℕ :=
  (s.goals.map Goal.id).idxOf g

/-- Rainbow guidance strict priority relation (`main.tex:1216–1220`): `g` has strictly higher
priority than `h` if `g` has a strictly higher `rainbowScore`, or equal `rainbowScore` and
earlier position in `s.goals`. -/
noncomputable def GoalState.rainbowBetter (s : GoalState) (g h : ℕ) : Prop :=
  s.rainbowScore h < s.rainbowScore g ∨
    (s.rainbowScore h = s.rainbowScore g ∧ s.goalIndex g < s.goalIndex h)

/-- Rainbow guidance prioritizes every successor over its predecessor (`main.tex:1217–1218`). -/
theorem GoalState.rainbowBetter_of_pred {s : GoalState} (hacyc : s.IsAcyclic)
    {g h : ℕ} (hp : s.ImmediatePred g h) :
    s.rainbowBetter h g :=
  Or.inl (s.rainbowScore_strictMono hacyc hp)

/-- Rainbow guidance is irreflexive. -/
theorem GoalState.rainbowBetter_irrefl (s : GoalState) (g : ℕ) :
    ¬ s.rainbowBetter g g := by
  rintro (h | ⟨_, h⟩) <;> omega

/-- Rainbow guidance is transitive. -/
theorem GoalState.rainbowBetter_trans {s : GoalState} {a b c : ℕ}
    (h1 : s.rainbowBetter a b) (h2 : s.rainbowBetter b c) :
    s.rainbowBetter a c := by
  rcases h1 with h1 | ⟨heq1, hlt1⟩ <;> rcases h2 with h2 | ⟨heq2, hlt2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · exact Or.inr ⟨heq2.trans heq1, lt_trans hlt1 hlt2⟩

/-- On any goal state, `rainbowBetter` strictly orders any two distinct active goals. -/
theorem GoalState.rainbowBetter_trichotomy {s : GoalState}
    {g h : ℕ} (hg : g ∈ s.goalIds) (hh : h ∈ s.goalIds) (hne : g ≠ h) :
    s.rainbowBetter g h ∨ s.rainbowBetter h g := by
  rcases lt_trichotomy (s.rainbowScore h) (s.rainbowScore g) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hmemg : g ∈ s.goals.map Goal.id := by simpa [GoalState.goalIds] using hg
    have hmemh : h ∈ s.goals.map Goal.id := by simpa [GoalState.goalIds] using hh
    have hidxne : s.goalIndex g ≠ s.goalIndex h := by
      intro hidx
      have h1 : (s.goals.map Goal.id)[s.goalIndex g]'(List.idxOf_lt_length_of_mem hmemg) = g :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmemg)
      have h2 : (s.goals.map Goal.id)[s.goalIndex h]'(List.idxOf_lt_length_of_mem hmemh) = h :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmemh)
      have h12 : g = h := by
        rw [← h1, ← h2]
        congr 1
      exact hne h12
    rcases lt_or_gt_of_ne hidxne with hlt | hgt
    · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hgt⟩)
  · exact Or.inr (Or.inl hgt)

/-! ### Search-View Equivalence (`main.tex:1010–1025`) -/

/-- Essentialize a single expression relative to assignment store `σ` and fuel: maximally
instantiate assigned metavariables, unfold `.letE`/`.mdata`, and erase binder names. -/
@[expose] def essentializeExpr (σ : ℕ → Option NExpr) (fuel : ℕ) (e : NExpr) : NExpr :=
  ((e.maxInstantiate σ fuel).unfold).eraseNames

/-- Essentialize a goal relative to assignment store `σ` and fuel. -/
@[expose] def Goal.essentialize (σ : ℕ → Option NExpr) (fuel : ℕ) (g : Goal) : Goal where
  id := g.id
  ctx := g.ctx.map (fun h => ⟨h.fvarId, essentializeExpr σ fuel h.ty⟩)
  target := essentializeExpr σ fuel g.target

/-- Search-view equivalence of two goal states at fuels `fuel₁`, `fuel₂` (`main.tex:1010–1025`):
after maximal instantiation, unfolding, and binder-name erasure, their active goals coincide. -/
@[expose] def GoalState.SearchViewEquiv (fuel₁ fuel₂ : ℕ) (s₁ s₂ : GoalState) : Prop :=
  s₁.goals.map (Goal.essentialize s₁.assignments fuel₁) =
    s₂.goals.map (Goal.essentialize s₂.assignments fuel₂)

/-- Search-view equivalence at fixed fuel is an equivalence relation. -/
theorem GoalState.searchViewEquiv_equivalence (fuel : ℕ) :
    Equivalence (GoalState.SearchViewEquiv fuel fuel) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Paper example (`main.tex:1011–1025`): `{?g : f(?1), ?1 := λ x. ?2[x]}` is search-view
equivalent to `{?g : f(λ y. ?2[y])}` (even with renamed binder `x` vs `y` and extra assigned
metavariable `?1`). -/
theorem example_searchViewEquiv_delayed :
    let s₁ : GoalState :=
      { goals := [⟨0, [], .app (.const 5) (.mvar 1)⟩]
        assignments := fun m => if m = 1 then some (.lam "x" (.sort 0) (.app (.mvar 2) (.bvar 0)))
          else none
        nextMVar := 3
        nextFVar := 0 }
    let s₂ : GoalState :=
      { goals := [⟨0, [], .app (.const 5) (.lam "y" (.sort 0) (.app (.mvar 2) (.bvar 0)))⟩]
        assignments := fun _ => none
        nextMVar := 3
        nextFVar := 0 }
    GoalState.SearchViewEquiv 1 1 s₁ s₂ := by
  rfl

/-! ### Semantic API Lemmas for `GoalState.findGoal` -/

/-- Characterization of `GoalState.findGoal` via `List.find?`. -/
theorem GoalState.findGoal_eq_find? (s : GoalState) (gid : ℕ) :
    s.findGoal gid = s.goals.find? (fun g => g.id == gid) := rfl

/-- Finding a goal in `s` guarantees membership in `s.goals` and exact ID match. -/
theorem GoalState.mem_of_findGoal {s : GoalState} {gid : ℕ} {g : Goal}
    (hf : s.findGoal gid = some g) : g ∈ s.goals ∧ g.id = gid := by
  unfold GoalState.findGoal at hf
  have hmem := List.mem_of_find?_eq_some hf
  have hpred := List.find?_some hf
  exact ⟨hmem, beq_iff_eq.mp hpred⟩

/-- Looking up the head goal's ID in a non-empty goal list returns that head goal. -/
theorem GoalState.findGoal_head (g : Goal) (rest : List Goal) (σ : ℕ → Option NExpr)
    (nm nf : ℕ) :
    ({ goals := g :: rest, assignments := σ, nextMVar := nm, nextFVar := nf } :
      GoalState).findGoal g.id = some g := by
  simp [GoalState.findGoal]

/-- In a list of goals with distinct IDs, `List.find?` recovers any member by its ID. -/
theorem findGoal_of_mem_nodup {gs : List Goal} {g₀ : Goal}
    (hnodup : (gs.map Goal.id).Nodup) (hg : g₀ ∈ gs) :
    gs.find? (fun g => g.id == g₀.id) = some g₀ := by
  induction gs with
  | nil => cases hg
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hg with rfl | hrest
    · simp
    · have hne : g.id ≠ g₀.id := fun h => hnodup.1 (h ▸ List.mem_map_of_mem hrest)
      rw [beq_eq_false_iff_ne.mpr hne]
      exact ih hnodup.2 hrest

/-- In a well-formed goal state, `findGoal` recovers any active goal by its ID. -/
theorem GoalState.findGoal_of_mem {s : GoalState} {g : Goal}
    (hwf : s.WellFormed) (hg : g ∈ s.goals) : s.findGoal g.id = some g :=
  findGoal_of_mem_nodup hwf.nodup_ids hg

end Papers.arxiv_2602_18767
