module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Joao Marques-Silva,
   "Solving QBF by Clause Selection", arXiv:2608.14274, https://arxiv.org/abs/2608.14274.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14274.GameSemantics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Qesto Data Structures, Condition Initialization, and Loss Analysis (`arXiv:2608.14274`)

This module formalizes the core definitions and subroutines of **Qesto** (Section 4,
`sec:qbf`, `main.tex:426-637`):
- Algorithm 3 (`algorithm:initialization`, `main.tex:499-514`): `initCondition` (repaired
  with $\neg s_C^k$ matching prose rule 2 at `main.tex:448-450`) and `initConditionLiteral`
  (literal `main.tex:510` with $s_C^k$, retained for the formal disproof).
- Algorithm 4 (`algorithm:exists`, `main.tex:540-551`): `analyzeExists`.
- Algorithm 5 (`algorithm:universal`, `main.tex:603-615`): `analyzeUniversal` (supporting
  both the earliest-deselection backtrack level from prose `main.tex:629-630` and the
  maximum-deselected universal level from `main.tex:610`).
- Algorithm 2 (`algorithm:qbf`, `main.tex:471-496`): `QestoState`, `qestoStep`,
  `qestoMeasure`, and the fixed selector-variable count bound (`main.tex:676-681`).

## Main definitions

* `LevelVar`: per-level propositional variables (`block v`, `prevSel C`, `currSel C`).
* `LossRule`, `isTerminalClause`: the two existential early-loss rules (`exactNoLaterLit`
  from `main.tex:448-450` and `noLaterExistLit` from `main.tex:509`).
* `selDefClauses`, `initCondition`, `initConditionLiteral`, `learnedClause`, `levelFormula`,
  `assumpLits`: CNF encodings of $\mathscr{C}_k$, learned clauses $C_L$, and assumptions $\alpha$.
* `analyzeExists`, `analyzeUniversal`: existential and universal loss-analysis routines.
* `QestoState`, `qestoInit`, `qestoStep`, `qestoMeasure`: single-step transition and
  termination measure for Algorithm 2.

## Main results

* `sat_selDefClauses_iff`: exact Tseitin characterization of the selector definitions
  $s_C^k \leftrightarrow (s_C^{k-1} \land) \bigwedge_{l \in C, \mathrm{lv}(l)=k} \neg l$.
* `sat_initCondition_iff`, `sat_levelFormula_iff`: exact semantic characterization of
  $\mathscr{C}_k$ at existential and universal levels.
* `card_globalSelectorVars`: Qesto uses a fixed pool of $n \cdot |\phi|$ selector variables
  across $n$ level solvers, introducing no fresh variables during execution (`main.tex:676-681`).
-/

public section

namespace Papers.arxiv_2608_14274

open Cslib.Logic.PL

/-- Propositional variables for the level-$k$ SAT solver in Qesto: block variables $X_k$,
previous-level selectors $s_C^{k-1}$, and current-level selectors $s_C^k$. -/
inductive LevelVar (V : Type*) (C : Type*)
  /-- A variable belonging to the current quantifier block $X_k$. -/
  | block (v : V)
  /-- Selector variable $s_C^{k-1}$ from the previous quantification level. -/
  | prevSel (c : C)
  /-- Selector variable $s_C^k$ at the current quantification level. -/
  | currSel (c : C)
  deriving DecidableEq

/-- Existential early-loss rule variant:
- `exactNoLaterLit`: prose rule 2 (`main.tex:448-450`), requiring no literal at level $> k$.
- `noLaterExistLit`: Algorithm 3 line 509, requiring no *existential* literal at level $> k$
  (valid on all non-tautological PQCNFs). -/
inductive LossRule : Type
  | exactNoLaterLit
  | noLaterExistLit
  deriving DecidableEq, Repr

/-- Universal backtrack-level selection mode for Algorithm 5:
- `earliestDeselect`: prose `main.tex:629-630`, maximum over earliest deselection levels of
  clauses in $S'_c$.
- `maxDeselected`: literal Algorithm 5 line 610, maximum universal level $k < \text{qlev}$
  with $s_C^k = 0$ for some $C \in S'_c$. -/
inductive UnivBacktrackMode : Type
  | earliestDeselect
  | maxDeselected
  deriving DecidableEq, Repr

section QestoEncoding

variable {V : Type*} [DecidableEq V]

/-- Existential early-loss predicate: whether clause `C` cannot be satisfied at any level $> k$
under the chosen `LossRule`. -/
def isTerminalClause (rule : LossRule) (F : PQCNF V) (k : Fin F.prefixBlocks.length)
    (C : Finset (Literal V)) : Prop :=
  match rule with
  | .exactNoLaterLit =>
      ∀ j : Fin F.prefixBlocks.length, k.val < j.val → ∀ l ∈ C, l.1 ∉ F.blockVars j
  | .noLaterExistLit =>
      ∀ j : Fin F.prefixBlocks.length, k.val < j.val →
        F.blockQuant j = .exists_ → ∀ l ∈ C, l.1 ∉ F.blockVars j

instance (rule : LossRule) (F : PQCNF V) (k : Fin F.prefixBlocks.length)
    (C : Finset (Literal V)) : Decidable (isTerminalClause rule F k C) := by
  cases rule with
  | exactNoLaterLit =>
    exact inferInstanceAs
      (Decidable (∀ j : Fin F.prefixBlocks.length, k.val < j.val → ∀ l ∈ C, l.1 ∉ F.blockVars j))
  | noLaterExistLit =>
    exact inferInstanceAs
      (Decidable (∀ j : Fin F.prefixBlocks.length, k.val < j.val →
        F.blockQuant j = .exists_ → ∀ l ∈ C, l.1 ∉ F.blockVars j))

omit [DecidableEq V] in
/-- Characterization of `isTerminalClause` for `.exactNoLaterLit`. -/
theorem isTerminalClause_exactNoLaterLit_iff (F : PQCNF V) (k : Fin F.prefixBlocks.length)
    (C : Finset (Literal V)) :
    isTerminalClause .exactNoLaterLit F k C ↔
      ∀ j : Fin F.prefixBlocks.length, k.val < j.val → ∀ l ∈ C, l.1 ∉ F.blockVars j := by rfl

omit [DecidableEq V] in
/-- Characterization of `isTerminalClause` for `.noLaterExistLit`. -/
theorem isTerminalClause_noLaterExistLit_iff (F : PQCNF V) (k : Fin F.prefixBlocks.length)
    (C : Finset (Literal V)) :
    isTerminalClause .noLaterExistLit F k C ↔
      ∀ j : Fin F.prefixBlocks.length, k.val < j.val →
        F.blockQuant j = .exists_ → ∀ l ∈ C, l.1 ∉ F.blockVars j := by rfl

/-- Literals of clause `C` belonging to quantifier block `k`. -/
def litsAtLevel (F : PQCNF V) (k : Fin F.prefixBlocks.length) (C : Finset (Literal V)) :
    Finset (Literal V) :=
  C.filter fun l => l.1 ∈ F.blockVars k

/-- CNF Tseitin encoding of the selector definition for clause `C` at level `k`
(Algorithm 3 lines 501–505):
- for $k = 0$ (paper's $k = 1$):
  $s_C^1 \leftrightarrow \bigwedge_{l \in C, \mathrm{lv}(l) = 1} \neg l$;
- for $k > 0$:
  $s_C^k \leftrightarrow s_C^{k-1} \land \bigwedge_{l \in C, \mathrm{lv}(l) = k} \neg l$. -/
def selDefClauses (F : PQCNF V) (k : Fin F.prefixBlocks.length) (C : Finset (Literal V)) :
    ClauseSet (LevelVar V (Finset (Literal V))) :=
  let lits := litsAtLevel F k C
  let fwdLits : ClauseSet (LevelVar V (Finset (Literal V))) :=
    lits.image fun l => { (.currSel C, false), (.block l.1, !l.2) }
  let posLits : Finset (Literal (LevelVar V (Finset (Literal V)))) :=
    lits.image fun l => (.block l.1, l.2)
  if k.val = 0 then
    insert (insert (.currSel C, true) posLits) fwdLits
  else
    insert { (.currSel C, false), (.prevSel C, true) }
      (insert (insert (.currSel C, true) (insert (.prevSel C, false) posLits)) fwdLits)

/-- Exact semantic characterization of `selDefClauses` at level `k = 0`. -/
theorem sat_selDefClauses_zero_iff (F : PQCNF V) {k : Fin F.prefixBlocks.length}
    (hk : k.val = 0) (C : Finset (Literal V))
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (selDefClauses F k C).Sat τ ↔
      (τ (.currSel C) = true ↔ ∀ l ∈ C, l.1 ∈ F.blockVars k → τ (.block l.1) ≠ l.2) := by
  unfold selDefClauses
  simp only [hk, ↓reduceIte]
  rw [ClauseSet.sat_insert_iff, ClauseSet.sat_image_iff]
  simp only [litsAtLevel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ⟨hbwd, hfwd⟩
    constructor
    · intro hsel l hl hlX
      rcases hfwd l ⟨hl, hlX⟩ with hfalse | hneg
      · exact absurd hsel (by simp [hfalse])
      · intro heq
        rw [heq] at hneg
        cases l.2 <;> simp at hneg
    · intro hall
      rcases hbwd with htrue | ⟨w, ⟨l, ⟨hl, hlX⟩, rfl⟩, hsat⟩
      · exact htrue
      · exact absurd hsat (hall l hl hlX)
  · intro hiff
    constructor
    · cases hsel : τ (.currSel C)
      · right
        have hnot : ¬ ∀ l ∈ C, l.1 ∈ F.blockVars k → τ (.block l.1) ≠ l.2 :=
          fun hall => Bool.noConfusion (hsel.symm.trans (hiff.mpr hall))
        push Not at hnot
        obtain ⟨l, hl, hlX, hval⟩ := hnot
        exact ⟨(.block l.1, l.2), ⟨l, ⟨hl, hlX⟩, rfl⟩, hval⟩
      · exact Or.inl rfl
    · intro l ⟨hl, hlX⟩
      cases hsel : τ (.currSel C)
      · exact Or.inl rfl
      · right
        have hne := hiff.mp hsel l hl hlX
        cases hval : τ (.block l.1) <;> cases hl2 : l.2 <;> simp_all

/-- Exact semantic characterization of `selDefClauses` at level `k > 0`. -/
theorem sat_selDefClauses_pos_iff (F : PQCNF V) {k : Fin F.prefixBlocks.length}
    (hk : k.val ≠ 0) (C : Finset (Literal V))
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (selDefClauses F k C).Sat τ ↔
      (τ (.currSel C) = true ↔
        τ (.prevSel C) = true ∧ ∀ l ∈ C, l.1 ∈ F.blockVars k → τ (.block l.1) ≠ l.2) := by
  unfold selDefClauses
  simp only [hk, ↓reduceIte]
  rw [ClauseSet.sat_insert_iff, ClauseSet.sat_insert_iff, ClauseSet.sat_image_iff]
  simp only [litsAtLevel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ⟨hprev, hbwd, hfwd⟩
    constructor
    · intro hsel
      refine ⟨?_, fun l hl hlX => ?_⟩
      · rcases hprev with hfalse | hprevTrue
        · exact absurd hsel (by simp [hfalse])
        · exact hprevTrue
      · rcases hfwd l ⟨hl, hlX⟩ with hfalse | hneg
        · exact absurd hsel (by simp [hfalse])
        · intro heq
          rw [heq] at hneg
          cases l.2 <;> simp at hneg
    · rintro ⟨hprevTrue, hall⟩
      rcases hbwd with htrue | hprevFalse | ⟨w, ⟨l, ⟨hl, hlX⟩, rfl⟩, hsat⟩
      · exact htrue
      · exact absurd hprevTrue (by simp [hprevFalse])
      · exact absurd hsat (hall l hl hlX)
  · intro hiff
    refine ⟨?_, ?_, ?_⟩
    · cases hsel : τ (.currSel C)
      · exact Or.inl rfl
      · exact Or.inr (hiff.mp hsel).1
    · cases hsel : τ (.currSel C)
      · cases hprev : τ (.prevSel C)
        · exact Or.inr (Or.inl rfl)
        · right; right
          have hnot : ¬ ∀ l ∈ C, l.1 ∈ F.blockVars k → τ (.block l.1) ≠ l.2 :=
            fun hall => Bool.noConfusion (hsel.symm.trans (hiff.mpr ⟨hprev, hall⟩))
          push Not at hnot
          obtain ⟨l, hl, hlX, hval⟩ := hnot
          exact ⟨(.block l.1, l.2), ⟨l, ⟨hl, hlX⟩, rfl⟩, hval⟩
      · exact Or.inl rfl
    · intro l ⟨hl, hlX⟩
      cases hsel : τ (.currSel C)
      · exact Or.inl rfl
      · right
        have hne := (hiff.mp hsel).2 l hl hlX
        cases hval : τ (.block l.1) <;> cases hl2 : l.2 <;> simp_all

/-- Repaired Algorithm 3 (`algorithm:initialization`, `main.tex:499-514`): initializes
$\mathscr{C}_k$ with the Tseitin selector definitions plus:
- if $Q_k = \forall$: $\bigvee_{C \in \phi} s_C^k$ (`main.tex:506`);
- if $Q_k = \exists$: $\neg s_C^k$ for every terminal clause $C \in \phi$ (repaired sign from
  `main.tex:510`, matching prose rule 2 at `main.tex:448-450`). -/
def initCondition (rule : LossRule) (F : PQCNF V) (k : Fin F.prefixBlocks.length) :
    ClauseSet (LevelVar V (Finset (Literal V))) :=
  let base := F.matrix.biUnion (selDefClauses F k)
  match F.blockQuant k with
  | .forall_ => insert (F.matrix.image fun C => (.currSel C, true)) base
  | .exists_ => base ∪ (F.matrix.filter (isTerminalClause rule F k)).image
      fun C => { (.currSel C, false) }

/-- Literal Algorithm 3 (`main.tex:510`) with the positive unit clause $s_C^k$ (omitting $\neg$)
retained solely to formalize the Case-1 source-note counterexample. -/
def initConditionLiteral (F : PQCNF V) (k : Fin F.prefixBlocks.length) :
    ClauseSet (LevelVar V (Finset (Literal V))) :=
  let base := F.matrix.biUnion (selDefClauses F k)
  match F.blockQuant k with
  | .forall_ => insert (F.matrix.image fun C => (.currSel C, true)) base
  | .exists_ => base ∪ (F.matrix.filter (isTerminalClause .noLaterExistLit F k)).image
      fun C => { (.currSel C, true) }

/-- Learned clause at level `k` (`main.tex:548`, `main.tex:613`):
- at an existential level: $\bigvee_{C \in T} \neg s_C^k$;
- at a universal level: $\bigvee_{C \in T} s_C^k$. -/
def learnedClause (q : Quantifier) (T : ClauseSet V) :
    Finset (Literal (LevelVar V (Finset (Literal V)))) :=
  match q with
  | .exists_ => T.image fun C => (.currSel C, false)
  | .forall_ => T.image fun C => (.currSel C, true)

/-- Satisfaction of an existential learned clause $\bigvee_{C \in T} \neg s_C^k$. -/
theorem sat_learnedClause_exists_iff (T : ClauseSet V)
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (∃ l ∈ learnedClause .exists_ T, τ l.1 = l.2) ↔
      ∃ C ∈ T, τ (.currSel C) = false := by
  simp [learnedClause]

/-- Satisfaction of a universal learned clause $\bigvee_{C \in T} s_C^k$. -/
theorem sat_learnedClause_forall_iff (T : ClauseSet V)
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (∃ l ∈ learnedClause .forall_ T, τ l.1 = l.2) ↔
      ∃ C ∈ T, τ (.currSel C) = true := by
  simp [learnedClause]

/-- Current level formula $\mathscr{C}_k$ incorporating `initCondition` and all learned clauses
`L` at level `k`. -/
def levelFormula (rule : LossRule) (F : PQCNF V) (k : Fin F.prefixBlocks.length)
    (L : Finset (ClauseSet V)) : ClauseSet (LevelVar V (Finset (Literal V))) :=
  initCondition rule F k ∪ L.image (learnedClause (F.blockQuant k))

/-- Assumption literals $\alpha = \bigwedge_{C \in S} s_C^{k-1} \land \bigwedge_{C \notin S}
\neg s_C^{k-1}$ passed to the SAT solver at Algorithm 2 lines 480–482. -/
def assumpLits (φ S : ClauseSet V) : Finset (Literal (LevelVar V (Finset (Literal V)))) :=
  S.image (fun C => (.prevSel C, true)) ∪ (φ \ S).image (fun C => (.prevSel C, false))

/-- Exact characterization of when `τ` satisfies `assumpLits φ S` for `S ⊆ φ`. -/
theorem sat_assumpLits_iff {φ S : ClauseSet V} (hsub : S ⊆ φ)
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (∀ l ∈ assumpLits φ S, τ l.1 = l.2) ↔
      ∀ C ∈ φ, τ (.prevSel C) = decide (C ∈ S) := by
  simp only [assumpLits, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · intro h C hCφ
    by_cases hCS : C ∈ S
    · simp only [hCS, decide_true]
      exact h (.prevSel C, true) (Or.inl ⟨C, hCS, rfl⟩)
    · simp only [hCS, decide_false]
      exact h (.prevSel C, false) (Or.inr ⟨C, ⟨hCφ, hCS⟩, rfl⟩)
  · intro h l hl
    rcases hl with ⟨C, hCS, rfl⟩ | ⟨C, ⟨hCφ, hnotS⟩, rfl⟩
    · simpa [hCS] using h C (hsub hCS)
    · simpa [hnotS] using h C hCφ

/-- Membership characterization for `assumpLits`. -/
theorem mem_assumpLits {φ S : ClauseSet V}
    {l : Literal (LevelVar V (Finset (Literal V)))} :
    l ∈ assumpLits φ S ↔
      (∃ C ∈ S, l = (.prevSel C, true)) ∨
      (∃ C ∈ φ, C ∉ S ∧ l = (.prevSel C, false)) := by
  simp only [assumpLits, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, eq_comm, and_assoc]

/-- Satisfaction characterization of `levelFormula` at an existential level `k`. -/
theorem sat_levelFormula_exists_iff (rule : LossRule) (F : PQCNF V)
    {k : Fin F.prefixBlocks.length} (hq : F.blockQuant k = .exists_)
    (L : Finset (ClauseSet V)) (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (levelFormula rule F k L).Sat τ ↔
      (∀ C ∈ F.matrix, (selDefClauses F k C).Sat τ) ∧
      (∀ C ∈ F.matrix, isTerminalClause rule F k C → τ (.currSel C) = false) ∧
      (∀ T ∈ L, ∃ C ∈ T, τ (.currSel C) = false) := by
  unfold levelFormula initCondition
  rw [hq, ClauseSet.sat_union_iff, ClauseSet.sat_union_iff, ClauseSet.sat_biUnion_iff,
    ClauseSet.sat_image_iff, ClauseSet.sat_image_iff]
  simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left,
    sat_learnedClause_exists_iff, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => by
    constructor
    · intro h C hC hterm
      exact h C ⟨hC, hterm⟩
    · intro h C ⟨hC, hterm⟩
      exact h C hC hterm

/-- Satisfaction characterization of `levelFormula` at a universal level `k`. -/
theorem sat_levelFormula_forall_iff (rule : LossRule) (F : PQCNF V)
    {k : Fin F.prefixBlocks.length} (hq : F.blockQuant k = .forall_)
    (L : Finset (ClauseSet V)) (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (levelFormula rule F k L).Sat τ ↔
      (∀ C ∈ F.matrix, (selDefClauses F k C).Sat τ) ∧
      (∃ C ∈ F.matrix, τ (.currSel C) = true) ∧
      (∀ T ∈ L, ∃ C ∈ T, τ (.currSel C) = true) := by
  unfold levelFormula initCondition
  rw [hq, ClauseSet.sat_union_iff, ClauseSet.sat_insert_iff, ClauseSet.sat_biUnion_iff,
    ClauseSet.sat_image_iff]
  simp only [Finset.mem_image, sat_learnedClause_forall_iff]
  constructor
  · rintro ⟨⟨⟨w, ⟨C, hC, rfl⟩, htrue⟩, hbase⟩, hlearned⟩
    exact ⟨hbase, ⟨C, hC, htrue⟩, hlearned⟩
  · rintro ⟨hbase, ⟨C, hC, htrue⟩, hlearned⟩
    exact ⟨⟨⟨(.currSel C, true), ⟨C, hC, rfl⟩, htrue⟩, hbase⟩, hlearned⟩

/-- Satisfaction characterization of `initConditionLiteral` at an existential level `k`. -/
theorem sat_initConditionLiteral_exists_iff (F : PQCNF V)
    {k : Fin F.prefixBlocks.length} (hq : F.blockQuant k = .exists_)
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (initConditionLiteral F k).Sat τ ↔
      (∀ C ∈ F.matrix, (selDefClauses F k C).Sat τ) ∧
      (∀ C ∈ F.matrix, isTerminalClause .noLaterExistLit F k C → τ (.currSel C) = true) := by
  unfold initConditionLiteral
  rw [hq, ClauseSet.sat_union_iff, ClauseSet.sat_biUnion_iff, ClauseSet.sat_image_iff]
  simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
  exact and_congr_right fun _ => ⟨fun h C hC ht => h C ⟨hC, ht⟩, fun h C ⟨hC, ht⟩ => h C hC ht⟩

/-- Satisfaction characterization of `initConditionLiteral` at a universal level `k`. -/
theorem sat_initConditionLiteral_forall_iff (F : PQCNF V)
    {k : Fin F.prefixBlocks.length} (hq : F.blockQuant k = .forall_)
    (τ : LevelVar V (Finset (Literal V)) → Bool) :
    (initConditionLiteral F k).Sat τ ↔
      (∀ C ∈ F.matrix, (selDefClauses F k C).Sat τ) ∧
      (∃ C ∈ F.matrix, τ (.currSel C) = true) := by
  unfold initConditionLiteral
  rw [hq, ClauseSet.sat_insert_iff, ClauseSet.sat_biUnion_iff]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨w, ⟨C, hC, rfl⟩, htrue⟩, hbase⟩
    exact ⟨hbase, C, hC, htrue⟩
  · rintro ⟨hbase, C, hC, htrue⟩
    exact ⟨⟨(.currSel C, true), ⟨C, hC, rfl⟩, htrue⟩, hbase⟩

omit [DecidableEq V] in
/-- Structural variable-space bound (`main.tex:676-681`): Qesto introduces a fixed pool of
$n \cdot |\phi|$ selector variables (`Fin n × φ`) across $n$ level solvers, never creating
fresh variables during execution. -/
theorem card_globalSelectorVars (F : PQCNF V) :
    ((Finset.univ : Finset (Fin F.prefixBlocks.length)) ×ˢ F.matrix).card =
    F.prefixBlocks.length * F.matrix.card := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

end QestoEncoding

section LossAnalysis

variable {V : Type*} [DecidableEq V]

/-- Algorithm 4 (`algorithm:exists`, `main.tex:540-551`): existential loss analysis.
Given level `r` and final conflict clause `conflict`, extracts
$S_c = \{C \in \phi \mid \neg s_C^{r-1} \in \text{conflict}\}$ and backtracks to the
maximum existential level $< r$ appearing in $S_c$, returning `none` ($-1$) if none exists. -/
def analyzeExists (F : PQCNF V) (r : ℕ)
    (conflict : Finset (Literal (LevelVar V (Finset (Literal V))))) :
    Option (Fin F.prefixBlocks.length × ClauseSet V) :=
  let Sc := F.matrix.filter fun C => (.prevSel C, false) ∈ conflict
  let existLevels : Finset (Fin F.prefixBlocks.length) :=
    Finset.univ.filter fun j =>
      j.val < r ∧ F.blockQuant j = .exists_ ∧ ∃ C ∈ Sc, ∃ l ∈ C, l.1 ∈ F.blockVars j
  if h : existLevels.Nonempty then
    some (existLevels.max' h, Sc)
  else
    none

/-- Whether clause `C` is satisfied by some existential literal at a level `< r` under the
recorded branch assignments `assigns`. -/
def satByExistsBefore (F : PQCNF V) (r : ℕ)
    (assigns : Fin F.prefixBlocks.length → (V → Bool)) (C : Finset (Literal V)) : Prop :=
  ∃ j : Fin F.prefixBlocks.length,
    j.val < r ∧ F.blockQuant j = .exists_ ∧ ∃ l ∈ C, l.1 ∈ F.blockVars j ∧ assigns j l.1 = l.2

instance (F : PQCNF V) (r : ℕ) (assigns : Fin F.prefixBlocks.length → (V → Bool))
    (C : Finset (Literal V)) : Decidable (satByExistsBefore F r assigns C) :=
  inferInstanceAs (Decidable (∃ j : Fin F.prefixBlocks.length,
    j.val < r ∧ F.blockQuant j = .exists_ ∧ ∃ l ∈ C, l.1 ∈ F.blockVars j ∧ assigns j l.1 = l.2))

/-- Candidate universal backtrack levels for Algorithm 5 under `mode`:
- `.earliestDeselect` (prose `main.tex:629-630`): universal levels `k < r` at which some
  clause `C ∈ S'_c` is first deselected (`C ∈ sel k ∧ C ∉ sel (k + 1)`).
- `.maxDeselected` (Algorithm 5 line 610): universal levels `k < r` at which some
  clause `C ∈ S'_c` is deselected (`C ∉ sel (k + 1)`). -/
def univBacktrackLevels (mode : UnivBacktrackMode) (F : PQCNF V) (r : ℕ)
    (sel : ℕ → ClauseSet V) (Sc' : ClauseSet V) : Finset (Fin F.prefixBlocks.length) :=
  match mode with
  | .earliestDeselect =>
      Finset.univ.filter fun k =>
        k.val < r ∧ F.blockQuant k = .forall_ ∧ ∃ C ∈ Sc', C ∈ sel k.val ∧ C ∉ sel (k.val + 1)
  | .maxDeselected =>
      Finset.univ.filter fun k =>
        k.val < r ∧ F.blockQuant k = .forall_ ∧ ∃ C ∈ Sc', C ∉ sel (k.val + 1)

/-- Algorithm 5 (`algorithm:universal`, `main.tex:603-615`): universal loss analysis.
Given conflicting deselected clauses `Sc` at level `r`, restricts to clauses `Sc'` not
satisfied by any existential literal below `r`, computes universal backtrack level `b`, and
returns learned clause set `Sc \ R` removing clauses satisfied by an existential literal at
a level strictly between `b` and `r`. -/
def analyzeUniversal (mode : UnivBacktrackMode) (F : PQCNF V) (r : ℕ)
    (sel : ℕ → ClauseSet V) (assigns : Fin F.prefixBlocks.length → (V → Bool))
    (Sc : ClauseSet V) : Option (Fin F.prefixBlocks.length × ClauseSet V) :=
  let Sc' := Sc.filter fun C => ¬ satByExistsBefore F r assigns C
  let ulevels := univBacktrackLevels mode F r sel Sc'
  if h : ulevels.Nonempty then
    let b := ulevels.max' h
    let R := Sc.filter fun C =>
      ∃ j : Fin F.prefixBlocks.length,
        b.val < j.val ∧ j.val < r ∧ F.blockQuant j = .exists_ ∧
        ∃ l ∈ C, l.1 ∈ F.blockVars j ∧ assigns j l.1 = l.2
    some (b, Sc \ R)
  else
    none

/-- Mutable state of Algorithm 2 (`algorithm:qbf`, `main.tex:471-496`). -/
structure QestoState (F : PQCNF V) where
  /-- Current quantification level `0 ≤ qlev ≤ n` (`n` corresponds to paper's `n + 1`). -/
  qlev : ℕ
  /-- Learned clause sets at each quantification level. -/
  learned : Fin F.prefixBlocks.length → Finset (ClauseSet V)
  /-- Selected clause sets `sel i` after playing blocks `0, ..., i - 1` (`sel 0 = F.matrix`). -/
  sel : ℕ → ClauseSet V
  /-- Assignments produced by the level SAT solvers along the active prefix `0, ..., qlev - 1`. -/
  assigns : Fin F.prefixBlocks.length → (V → Bool)

/-- Initial state of Algorithm 2 (`main.tex:472-474`): empty learned sets, `qlev = 0`
(paper's level `1`), and `S₀ = φ`. -/
def qestoInit (F : PQCNF V) : QestoState F where
  qlev := 0
  learned := fun _ => ∅
  sel := fun _ => F.matrix
  assigns := fun _ _ => false

/-- Outcome of a single iteration of the main `while` loop of Algorithm 2 (`main.tex:475-494`). -/
inductive QestoStepResult (F : PQCNF V)
  /-- Algorithm terminates and returns `res` (`main.tex:486`). -/
  | done (res : Bool)
  /-- Algorithm transitions to the next state `st'` (backtracking or advancing). -/
  | next (st' : QestoState F)

/-- One iteration of Algorithm 2 (`algorithm:qbf`, `main.tex:475-494`). -/
def qestoStep (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) (st : QestoState F) :
    QestoStepResult F :=
  if hlt : st.qlev < F.prefixBlocks.length then
    let k : Fin F.prefixBlocks.length := ⟨st.qlev, hlt⟩
    let ψ := levelFormula rule F k (st.learned k)
    let α := assumpLits F.matrix (st.sel st.qlev)
    match oracle.solve ψ α with
    | .sat μ =>
      let Snext := F.matrix.filter fun C => μ (.currSel C) = true
      .next {
        qlev := st.qlev + 1
        learned := st.learned
        sel := Function.update st.sel (st.qlev + 1) Snext
        assigns := Function.update st.assigns k (fun v => μ (.block v))
      }
    | .unsat conflict =>
      let analysis :=
        match F.blockQuant k with
        | .exists_ => analyzeExists F st.qlev conflict
        | .forall_ =>
            let Sc := F.matrix.filter fun C => (LevelVar.prevSel C, true) ∈ conflict
            analyzeUniversal mode F st.qlev st.sel st.assigns Sc
      match analysis with
      | none => .done (F.blockQuant k == Quantifier.forall_)
      | some (b, CL) =>
        .next {
          qlev := b.val
          learned := Function.update st.learned b (insert CL (st.learned b))
          sel := st.sel
          assigns := st.assigns
        }
  else
    -- `st.qlev = n` (paper's `qlev = n + 1`, lines 476-478): universal player loses with `Sc = φ`.
    match analyzeUniversal mode F st.qlev st.sel st.assigns F.matrix with
    | none => .done true
    | some (b, CL) =>
      .next {
        qlev := b.val
        learned := Function.update st.learned b (insert CL (st.learned b))
        sel := st.sel
        assigns := st.assigns
      }

/-- Single-step variant using literal Algorithm 3 line 510 (`initConditionLiteral`) to formally
demonstrate unsoundness of the unnegated $s_C^k$ clause on a closed non-tautological PQCNF. -/
def qestoStepLiteral (mode : UnivBacktrackMode) (F : PQCNF V)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) (st : QestoState F) :
    QestoStepResult F :=
  if hlt : st.qlev < F.prefixBlocks.length then
    let k : Fin F.prefixBlocks.length := ⟨st.qlev, hlt⟩
    let ψ := initConditionLiteral F k ∪ (st.learned k).image (learnedClause (F.blockQuant k))
    let α := assumpLits F.matrix (st.sel st.qlev)
    match oracle.solve ψ α with
    | .sat μ =>
      let Snext := F.matrix.filter fun C => μ (.currSel C) = true
      .next {
        qlev := st.qlev + 1
        learned := st.learned
        sel := Function.update st.sel (st.qlev + 1) Snext
        assigns := Function.update st.assigns k (fun v => μ (.block v))
      }
    | .unsat conflict =>
      let analysis :=
        match F.blockQuant k with
        | .exists_ => analyzeExists F st.qlev conflict
        | .forall_ =>
            let Sc := F.matrix.filter fun C => (LevelVar.prevSel C, true) ∈ conflict
            analyzeUniversal mode F st.qlev st.sel st.assigns Sc
      match analysis with
      | none => .done (F.blockQuant k == Quantifier.forall_)
      | some (b, CL) =>
        .next {
          qlev := b.val
          learned := Function.update st.learned b (insert CL (st.learned b))
          sel := st.sel
          assigns := st.assigns
        }
  else
    match analyzeUniversal mode F st.qlev st.sel st.assigns F.matrix with
    | none => .done true
    | some (b, CL) =>
      .next {
        qlev := b.val
        learned := Function.update st.learned b (insert CL (st.learned b))
        sel := st.sel
        assigns := st.assigns
      }

/-- Natural-number termination measure for Algorithm 2:
$(n + 2) \sum_{k=0}^{n-1} (2^{|\phi|} - |L_k|) + (n - \mathrm{qlev})$.
Advancing decreases the second term by $1$; backtracking adds a strictly new learned clause
set at level $b$, decreasing the sum by $1$ and thus decreasing the measure by at least $2$. -/
def qestoMeasure (F : PQCNF V) (st : QestoState F) : ℕ :=
  let n := F.prefixBlocks.length
  (n + 2) * (∑ k : Fin n, (2 ^ F.matrix.card - (st.learned k).card)) + (n - st.qlev)

omit [DecidableEq V] in
/-- Upper bound on the initial termination measure of `qestoInit F`. -/
theorem qestoMeasure_init_le (F : PQCNF V) :
    qestoMeasure F (qestoInit F) ≤
      (F.prefixBlocks.length + 2) * (F.prefixBlocks.length * 2 ^ F.matrix.card) +
        F.prefixBlocks.length := by
  simp [qestoMeasure, qestoInit]

/-- Specification of `analyzeExists` when it returns `none`: no clause in $S_c$ contains an
existential literal at any level $< r$. -/
theorem analyzeExists_eq_none {F : PQCNF V} {r : ℕ}
    {conflict : Finset (Literal (LevelVar V (Finset (Literal V))))}
    (h : analyzeExists F r conflict = none) :
    let Sc := F.matrix.filter fun C => (LevelVar.prevSel C, false) ∈ conflict
    ∀ j : Fin F.prefixBlocks.length, j.val < r → F.blockQuant j = .exists_ →
      ∀ C ∈ Sc, ∀ l ∈ C, l.1 ∉ F.blockVars j := by
  intro Sc j hjr hqj C hC l hl hlj
  unfold analyzeExists at h
  dsimp only at h
  split_ifs at h with hne
  apply hne
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr, hqj, C, hC, l, hl, hlj⟩⟩

/-- Specification of `analyzeExists` when it returns `some (b, Sc)`: $b < r$ is existential,
$S_c = \{C \in \phi \mid \neg s_C^{r-1} \in \text{conflict}\}$, and no clause in $S_c$
contains an existential literal at any level strictly between $b$ and $r$. -/
theorem analyzeExists_eq_some {F : PQCNF V} {r : ℕ}
    {conflict : Finset (Literal (LevelVar V (Finset (Literal V))))}
    {b : Fin F.prefixBlocks.length} {Sc : ClauseSet V}
    (h : analyzeExists F r conflict = some (b, Sc)) :
    Sc = (F.matrix.filter fun C => (LevelVar.prevSel C, false) ∈ conflict) ∧
    b.val < r ∧ F.blockQuant b = .exists_ ∧
    ∀ j : Fin F.prefixBlocks.length, b.val < j.val → j.val < r → F.blockQuant j = .exists_ →
      ∀ C ∈ Sc, ∀ l ∈ C, l.1 ∉ F.blockVars j := by
  unfold analyzeExists at h
  dsimp only at h
  split_ifs at h with hne
  cases h
  have hbmem := Finset.max'_mem _ hne
  obtain ⟨_, hbr, hqb, _⟩ := Finset.mem_filter.mp hbmem
  refine ⟨rfl, hbr, hqb, fun j hbj hjr hqj C hC l hl hlj => ?_⟩
  have hjmem : j ∈ Finset.univ.filter (fun j : Fin F.prefixBlocks.length =>
      j.val < r ∧ F.blockQuant j = .exists_ ∧
      ∃ C ∈ (F.matrix.filter fun C => (LevelVar.prevSel C, false) ∈ conflict),
        ∃ l ∈ C, l.1 ∈ F.blockVars j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr, hqj, C, hC, l, hl, hlj⟩
  have hle := Finset.le_max' _ j hjmem
  exact Nat.not_lt.mpr hle hbj

omit [DecidableEq V] in
/-- Characterization of `satByExistsBefore`. -/
theorem satByExistsBefore_iff (F : PQCNF V) (r : ℕ)
    (assigns : Fin F.prefixBlocks.length → (V → Bool)) (C : Finset (Literal V)) :
    satByExistsBefore F r assigns C ↔
      ∃ j : Fin F.prefixBlocks.length,
        j.val < r ∧ F.blockQuant j = .exists_ ∧ ∃ l ∈ C, l.1 ∈ F.blockVars j ∧
          assigns j l.1 = l.2 := by rfl

/-- Under a valid selection trace, every clause `C ∈ sel 0 \ sel r` has a unique earliest
deselection level `k < r` where `C ∈ sel k`, `C ∉ sel (k + 1)`, and `C` is satisfied by a
literal at level `k`. -/
theorem exists_earliest_deselect {F : PQCNF V} {r : ℕ} (hr : r ≤ F.prefixBlocks.length)
    {sel : ℕ → ClauseSet V} {assigns : Fin F.prefixBlocks.length → (V → Bool)}
    (hsel : ∀ j : Fin F.prefixBlocks.length, j.val < r →
      sel (j.val + 1) = nextSelected F j (sel j.val) (assigns j))
    {C : Finset (Literal V)} (hC0 : C ∈ sel 0) (hCr : C ∉ sel r) :
    ∃ k : Fin F.prefixBlocks.length, k.val < r ∧ C ∈ sel k.val ∧ C ∉ sel (k.val + 1) ∧
      ∃ l ∈ C, l.1 ∈ F.blockVars k ∧ assigns k l.1 = l.2 := by
  induction r with
  | zero => exact absurd hC0 hCr
  | succ m ih =>
    have hm_lt : m < F.prefixBlocks.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hr
    by_cases hCm : C ∈ sel m
    · refine ⟨⟨m, hm_lt⟩, Nat.lt_succ_self m, hCm, hCr, ?_⟩
      have hstep := hsel ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
      rw [hstep, mem_nextSelected] at hCr
      push Not at hCr
      exact hCr hCm
    · obtain ⟨k, hkm, hCk, hCk1, hsat⟩ := ih (Nat.le_of_lt hm_lt)
        (fun j hj => hsel j (Nat.lt_succ_of_lt hj)) hCm
      exact ⟨k, Nat.lt_succ_of_lt hkm, hCk, hCk1, hsat⟩

/-- Monotonicity of a valid selection trace: once deselected at level `i`, a clause stays
deselected at every level `j` with `i ≤ j ≤ r`. -/
theorem notMem_sel_of_le {F : PQCNF V} {r : ℕ} (hr : r ≤ F.prefixBlocks.length)
    {sel : ℕ → ClauseSet V} {assigns : Fin F.prefixBlocks.length → (V → Bool)}
    (hsel : ∀ j : Fin F.prefixBlocks.length, j.val < r →
      sel (j.val + 1) = nextSelected F j (sel j.val) (assigns j))
    {C : Finset (Literal V)} {i j : ℕ} (hij : i ≤ j) (hjr : j ≤ r) (hnot : C ∉ sel i) :
    C ∉ sel j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    exact hi0 ▸ hnot
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hnot
    · have hnotm : C ∉ sel m := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hjr)
      have hm_lt : m < F.prefixBlocks.length := Nat.lt_of_lt_of_le hjr hr
      rw [hsel ⟨m, hm_lt⟩ hjr]
      exact fun hmem => hnotm (nextSelected_subset F ⟨m, hm_lt⟩ (sel m) (assigns ⟨m, hm_lt⟩) hmem)

/-- Specification of `analyzeUniversal` when it returns `none`: under a valid selection trace
where all clauses of `Sc` are deselected by level `r`, every clause of `Sc` is satisfied by
an existential literal at some level `< r`. -/
theorem analyzeUniversal_eq_none {mode : UnivBacktrackMode} {F : PQCNF V} {r : ℕ}
    (hr : r ≤ F.prefixBlocks.length)
    {sel : ℕ → ClauseSet V} {assigns : Fin F.prefixBlocks.length → (V → Bool)}
    (hsel0 : sel 0 = F.matrix)
    (hsel : ∀ j : Fin F.prefixBlocks.length, j.val < r →
      sel (j.val + 1) = nextSelected F j (sel j.val) (assigns j))
    {Sc : ClauseSet V} (hScsub : Sc ⊆ F.matrix) (hScdisj : ∀ C ∈ Sc, C ∉ sel r)
    (h : analyzeUniversal mode F r sel assigns Sc = none) :
    ∀ C ∈ Sc, satByExistsBefore F r assigns C := by
  intro C hC
  by_contra hnotEx
  unfold analyzeUniversal at h
  dsimp only at h
  split_ifs at h with hne
  apply hne
  have hC0 : C ∈ sel 0 := hsel0.symm ▸ hScsub hC
  obtain ⟨k, hkr, hCk, hCk1, l, hlC, hlk, hval⟩ :=
    exists_earliest_deselect hr hsel hC0 (hScdisj C hC)
  have hqk : F.blockQuant k = .forall_ := by
    cases hq : F.blockQuant k with
    | forall_ => rfl
    | exists_ => exact absurd ⟨k, hkr, hq, l, hlC, hlk, hval⟩ hnotEx
  have hCSc' : C ∈ Sc.filter fun D => ¬ satByExistsBefore F r assigns D :=
    Finset.mem_filter.mpr ⟨hC, hnotEx⟩
  cases mode with
  | earliestDeselect =>
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkr, hqk, C, hCSc', hCk, hCk1⟩⟩
  | maxDeselected =>
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkr, hqk, C, hCSc', hCk1⟩⟩

/-- Specification of `analyzeUniversal` when it returns `some (b, CL)`:
- $b < r$ is universal,
- $C_L = S_c \setminus R \subseteq S_c$,
- every clause in $S_c \setminus C_L$ is satisfied by an existential literal at a level in
  $(b, r)$, and
- under a valid selection trace with $S_c$ deselected at level $r$, every clause in $C_L$
  is already deselected at level $b + 1$ ($C \notin \mathrm{sel}(b + 1)$). -/
theorem analyzeUniversal_eq_some {mode : UnivBacktrackMode} {F : PQCNF V} {r : ℕ}
    (hr : r ≤ F.prefixBlocks.length)
    {sel : ℕ → ClauseSet V} {assigns : Fin F.prefixBlocks.length → (V → Bool)}
    (hsel0 : sel 0 = F.matrix)
    (hsel : ∀ j : Fin F.prefixBlocks.length, j.val < r →
      sel (j.val + 1) = nextSelected F j (sel j.val) (assigns j))
    {Sc : ClauseSet V} (hScsub : Sc ⊆ F.matrix) (hScdisj : ∀ C ∈ Sc, C ∉ sel r)
    {b : Fin F.prefixBlocks.length} {CL : ClauseSet V}
    (h : analyzeUniversal mode F r sel assigns Sc = some (b, CL)) :
    b.val < r ∧ F.blockQuant b = .forall_ ∧ CL ⊆ Sc ∧
    (∀ C ∈ Sc, C ∉ CL → ∃ j : Fin F.prefixBlocks.length,
      b.val < j.val ∧ j.val < r ∧ F.blockQuant j = .exists_ ∧
      ∃ l ∈ C, l.1 ∈ F.blockVars j ∧ assigns j l.1 = l.2) ∧
    (∀ C ∈ CL, C ∉ sel (b.val + 1)) := by
  unfold analyzeUniversal at h
  dsimp only at h
  split_ifs at h with hne
  cases h
  set Sc' := Sc.filter fun C => ¬ satByExistsBefore F r assigns C
  set ulevels := univBacktrackLevels mode F r sel Sc'
  set b := ulevels.max' hne
  have hbmem : b ∈ ulevels := Finset.max'_mem ulevels hne
  have hbr_qb : b.val < r ∧ F.blockQuant b = .forall_ := by
    cases mode <;>
      · obtain ⟨_, hbr, hqb, _⟩ := Finset.mem_filter.mp hbmem
        exact ⟨hbr, hqb⟩
  refine ⟨hbr_qb.1, hbr_qb.2, Finset.sdiff_subset, ?_, ?_⟩
  · intro C hC hnotCL
    by_contra hnotR
    apply hnotCL
    refine Finset.mem_sdiff.mpr ⟨hC, fun hR => hnotR (Finset.mem_filter.mp hR).2⟩
  · intro C hCL
    obtain ⟨hCSc, hnotR⟩ := Finset.mem_sdiff.mp hCL
    have hnotExGt : ¬ ∃ j : Fin F.prefixBlocks.length,
        b.val < j.val ∧ j.val < r ∧ F.blockQuant j = .exists_ ∧
        ∃ l ∈ C, l.1 ∈ F.blockVars j ∧ assigns j l.1 = l.2 :=
      fun hex => hnotR (Finset.mem_filter.mpr ⟨hCSc, hex⟩)
    by_cases hEx : satByExistsBefore F r assigns C
    · obtain ⟨j, hjr, hqj, l, hlC, hlj, hval⟩ := hEx
      have hjb : j.val ≤ b.val := by
        by_contra hlt
        exact hnotExGt ⟨j, Nat.lt_of_not_ge hlt, hjr, hqj, l, hlC, hlj, hval⟩
      have hnotj1 : C ∉ sel (j.val + 1) := by
        rw [hsel j hjr, mem_nextSelected]
        rintro ⟨_, hno⟩
        exact hno l hlC hlj hval
      exact notMem_sel_of_le hr hsel (Nat.succ_le_succ hjb) hbr_qb.1 hnotj1
    · have hC0 : C ∈ sel 0 := hsel0.symm ▸ hScsub hCSc
      obtain ⟨k, hkr, hCk, hCk1, l, hlC, hlk, hval⟩ :=
        exists_earliest_deselect hr hsel hC0 (hScdisj C hCSc)
      have hqk : F.blockQuant k = .forall_ := by
        cases hq : F.blockQuant k with
        | forall_ => rfl
        | exists_ => exact absurd ⟨k, hkr, hq, l, hlC, hlk, hval⟩ hEx
      have hCSc' : C ∈ Sc' := Finset.mem_filter.mpr ⟨hCSc, hEx⟩
      have hkmem : k ∈ ulevels := by
        cases mode with
        | earliestDeselect =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkr, hqk, C, hCSc', hCk, hCk1⟩
        | maxDeselected =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkr, hqk, C, hCSc', hCk1⟩
      have hkb : k.val ≤ b.val := Finset.le_max' ulevels k hkmem
      exact notMem_sel_of_le hr hsel (Nat.succ_le_succ hkb) hbr_qb.1 hCk1

omit [DecidableEq V] in
/-- Advancing `qlev` by `1` (with unchanged `learned`) strictly decreases `qestoMeasure`. -/
theorem qestoMeasure_advance_lt {F : PQCNF V} {st : QestoState F}
    (hlt : st.qlev < F.prefixBlocks.length)
    (sel' : ℕ → ClauseSet V) (assigns' : Fin F.prefixBlocks.length → (V → Bool)) :
    qestoMeasure F ⟨st.qlev + 1, st.learned, sel', assigns'⟩ < qestoMeasure F st := by
  unfold qestoMeasure
  dsimp only
  omega

/-- Learning a genuinely new subset `CL ⊆ F.matrix` (`CL ∉ st.learned b`) and backtracking to
`b` strictly decreases `qestoMeasure`. -/
theorem qestoMeasure_backtrack_lt {F : PQCNF V} {st : QestoState F}
    {b : Fin F.prefixBlocks.length} {CL : ClauseSet V}
    (hnotMem : CL ∉ st.learned b)
    (hnewCard : (insert CL (st.learned b)).card ≤ 2 ^ F.matrix.card) :
    qestoMeasure F
        ⟨b.val, Function.update st.learned b (insert CL (st.learned b)), st.sel, st.assigns⟩ <
      qestoMeasure F st := by
  unfold qestoMeasure
  dsimp only
  let f : Fin F.prefixBlocks.length → ℕ := fun k => 2 ^ F.matrix.card - (st.learned k).card
  let g : Fin F.prefixBlocks.length → ℕ := fun k =>
    2 ^ F.matrix.card - (Function.update st.learned b (insert CL (st.learned b)) k).card
  have hcard_ins : (insert CL (st.learned b)).card = (st.learned b).card + 1 :=
    Finset.card_insert_of_notMem hnotMem
  have hgb : g b + 1 = f b := by
    simp only [g, f, Function.update_self, hcard_ins]
    omega
  have hge : ∀ k : Fin F.prefixBlocks.length, k ≠ b → g k = f k := fun k hne => by
    simp only [g, f, Function.update_of_ne hne]
  have hsum : (∑ k : Fin F.prefixBlocks.length, g k) + 1 =
      ∑ k : Fin F.prefixBlocks.length, f k := by
    rw [← Finset.add_sum_erase _ g (Finset.mem_univ b),
      ← Finset.add_sum_erase _ f (Finset.mem_univ b)]
    have hrest : ∑ k ∈ Finset.univ.erase b, g k = ∑ k ∈ Finset.univ.erase b, f k :=
      Finset.sum_congr rfl fun k hk => hge k (Finset.mem_erase.mp hk).1
    rw [hrest]
    omega
  have hlt_sum : ∑ k : Fin F.prefixBlocks.length, g k <
      ∑ k : Fin F.prefixBlocks.length, f k := by omega
  have hmul : (F.prefixBlocks.length + 2) * (∑ k : Fin F.prefixBlocks.length, g k) +
      (F.prefixBlocks.length + 2) ≤
      (F.prefixBlocks.length + 2) * (∑ k : Fin F.prefixBlocks.length, f k) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left (F.prefixBlocks.length + 2) hlt_sum
  have hbn : F.prefixBlocks.length - b.val ≤ F.prefixBlocks.length := Nat.sub_le _ _
  change (F.prefixBlocks.length + 2) * (∑ k : Fin F.prefixBlocks.length, g k) +
      (F.prefixBlocks.length - b.val) <
    (F.prefixBlocks.length + 2) * (∑ k : Fin F.prefixBlocks.length, f k) +
      (F.prefixBlocks.length - st.qlev)
  omega

omit [DecidableEq V] in
/-- Equation lemmas for `qestoInit`. -/
theorem qestoInit_qlev (F : PQCNF V) : (qestoInit F).qlev = 0 := by rfl

omit [DecidableEq V] in
/-- Initial learned clause family is empty at every level. -/
theorem qestoInit_learned (F : PQCNF V) (k : Fin F.prefixBlocks.length) :
    (qestoInit F).learned k = ∅ := by rfl

omit [DecidableEq V] in
/-- Initial selected clause set is `F.matrix`. -/
theorem qestoInit_sel (F : PQCNF V) (i : ℕ) : (qestoInit F).sel i = F.matrix := by rfl

/-- Case characterization of `qestoStep` when `st.qlev < n` and the SAT oracle returns `sat`. -/
theorem qestoStep_lt_sat {rule : LossRule} {mode : UnivBacktrackMode} {F : PQCNF V}
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))} {st : QestoState F}
    (hlt : st.qlev < F.prefixBlocks.length) {μ : LevelVar V (Finset (Literal V)) → Bool}
    (hsolve : oracle.solve (levelFormula rule F ⟨st.qlev, hlt⟩ (st.learned ⟨st.qlev, hlt⟩))
      (assumpLits F.matrix (st.sel st.qlev)) = .sat μ) :
    qestoStep rule mode F oracle st = .next {
      qlev := st.qlev + 1
      learned := st.learned
      sel := Function.update st.sel (st.qlev + 1) (F.matrix.filter fun C => μ (.currSel C) = true)
      assigns := Function.update st.assigns ⟨st.qlev, hlt⟩ (fun v => μ (.block v))
    } := by
  unfold qestoStep
  simp only [hlt, ↓reduceDIte, hsolve]

/-- Case characterization of `qestoStep` when `st.qlev < n`, the SAT oracle returns `unsat`,
and level `st.qlev` is existential. -/
theorem qestoStep_lt_unsat_exists {rule : LossRule} {mode : UnivBacktrackMode} {F : PQCNF V}
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))} {st : QestoState F}
    (hlt : st.qlev < F.prefixBlocks.length) (hq : F.blockQuant ⟨st.qlev, hlt⟩ = .exists_)
    {conflict : Finset (Literal (LevelVar V (Finset (Literal V))))}
    (hsolve : oracle.solve (levelFormula rule F ⟨st.qlev, hlt⟩ (st.learned ⟨st.qlev, hlt⟩))
      (assumpLits F.matrix (st.sel st.qlev)) = .unsat conflict) :
    qestoStep rule mode F oracle st =
      match analyzeExists F st.qlev conflict with
      | none => .done false
      | some (b, CL) => .next {
          qlev := b.val
          learned := Function.update st.learned b (insert CL (st.learned b))
          sel := st.sel
          assigns := st.assigns
        } := by
  unfold qestoStep
  simp only [hlt, ↓reduceDIte, hsolve, hq]
  rfl

/-- Case characterization of `qestoStep` when `st.qlev < n`, the SAT oracle returns `unsat`,
and level `st.qlev` is universal. -/
theorem qestoStep_lt_unsat_forall {rule : LossRule} {mode : UnivBacktrackMode} {F : PQCNF V}
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))} {st : QestoState F}
    (hlt : st.qlev < F.prefixBlocks.length) (hq : F.blockQuant ⟨st.qlev, hlt⟩ = .forall_)
    {conflict : Finset (Literal (LevelVar V (Finset (Literal V))))}
    (hsolve : oracle.solve (levelFormula rule F ⟨st.qlev, hlt⟩ (st.learned ⟨st.qlev, hlt⟩))
      (assumpLits F.matrix (st.sel st.qlev)) = .unsat conflict) :
    let Sc := F.matrix.filter fun C => (LevelVar.prevSel C, true) ∈ conflict
    qestoStep rule mode F oracle st =
      match analyzeUniversal mode F st.qlev st.sel st.assigns Sc with
      | none => .done true
      | some (b, CL) => .next {
          qlev := b.val
          learned := Function.update st.learned b (insert CL (st.learned b))
          sel := st.sel
          assigns := st.assigns
        } := by
  unfold qestoStep
  simp only [hlt, ↓reduceDIte, hsolve, hq]
  rfl

/-- Case characterization of `qestoStep` when `st.qlev ≥ n` (paper's `qlev = n + 1`). -/
theorem qestoStep_ge {rule : LossRule} {mode : UnivBacktrackMode} {F : PQCNF V}
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))} {st : QestoState F}
    (hge : ¬ st.qlev < F.prefixBlocks.length) :
    qestoStep rule mode F oracle st =
      match analyzeUniversal mode F st.qlev st.sel st.assigns F.matrix with
      | none => .done true
      | some (b, CL) => .next {
          qlev := b.val
          learned := Function.update st.learned b (insert CL (st.learned b))
          sel := st.sel
          assigns := st.assigns
        } := by
  unfold qestoStep
  simp only [hge, ↓reduceDIte]
  rfl

/-- Case characterization of `qestoStepLiteral` when `st.qlev < n`. -/
theorem qestoStepLiteral_lt {mode : UnivBacktrackMode} {F : PQCNF V}
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))} {st : QestoState F}
    (hlt : st.qlev < F.prefixBlocks.length) :
    let k : Fin F.prefixBlocks.length := ⟨st.qlev, hlt⟩
    let ψ := initConditionLiteral F k ∪ (st.learned k).image (learnedClause (F.blockQuant k))
    let α := assumpLits F.matrix (st.sel st.qlev)
    qestoStepLiteral mode F oracle st =
      match oracle.solve ψ α with
      | .sat μ =>
        let Snext := F.matrix.filter fun C => μ (.currSel C) = true
        .next {
          qlev := st.qlev + 1
          learned := st.learned
          sel := Function.update st.sel (st.qlev + 1) Snext
          assigns := Function.update st.assigns k (fun v => μ (.block v))
        }
      | .unsat conflict =>
        let analysis :=
          match F.blockQuant k with
          | .exists_ => analyzeExists F st.qlev conflict
          | .forall_ =>
              let Sc := F.matrix.filter fun C => (LevelVar.prevSel C, true) ∈ conflict
              analyzeUniversal mode F st.qlev st.sel st.assigns Sc
        match analysis with
        | none => .done (F.blockQuant k == Quantifier.forall_)
        | some (b, CL) =>
          .next {
            qlev := b.val
            learned := Function.update st.learned b (insert CL (st.learned b))
            sel := st.sel
            assigns := st.assigns
          } := by
  unfold qestoStepLiteral
  simp only [hlt, ↓reduceDIte]
  rfl

end LossAnalysis

end Papers.arxiv_2608_14274

end
