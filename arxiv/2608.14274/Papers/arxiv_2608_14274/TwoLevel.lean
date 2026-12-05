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

public import Papers.arxiv_2608_14274.HittingSetDuality
public import Mathlib.Data.Finset.Powerset

/-!
# Two-Level Selection QCNF Solving (Algorithm 1, `arXiv:2608.14274`)

This module formalizes Section 3 (`sec:2qbf`, `main.tex:255-373`) of Mikoláš Janota and
Joao Marques-Silva, *"Solving QBF by Clause Selection"* (`arXiv:2608.14274`), including
Algorithm 1 (`algorithm:2qbf`, `main.tex:294-317`), its termination bound, soundness,
completeness, and all concrete examples from Section 3 (`main.tex:269-284`, `main.tex:340-373`).

## Main definitions

* `TwoLevelVar`: propositional variables for the selector formula $\mathscr{C}$ (universal
  variables `univ v` and clause selection variables `sel C`).
* `initTwoLevelCond`, `twoLevelBlockClause`, `twoLevelCond`: initial selection constraints
  $\mathscr{C}_0 = \{(\neg s_C \lor \neg l) \mid C \in \phi, l \in C, l \text{ universal}\}$
  and iteratively strengthened formula $\mathscr{C}$ (`main.tex:302`, `main.tex:315`).
* `twoLevelStep`, `solve2QBF`, `twoLevelSteps`: single step, terminating solver (via
  well-founded recursion on permitted selections), and iteration counter for Algorithm 1.

## Main results

* `solve2QBF_eq_true_iff`: for any sound and complete SAT oracles, Algorithm 1 terminates and
  returns `true` iff $\forall X \exists Y.\, \phi$ is true (`main.tex:294-339`).
* `twoLevelSteps_le`: Algorithm 1 terminates in at most $2^{|\phi|} + 1$ iterations.
* `section3_proseExample1_false`, `section3_proseExample2_true`,
  `example1_isTrue_and_trace`: formal verification of all examples and the exact 2-iteration
  Algorithm 1 trace from Section 3 (`main.tex:269-284`, `main.tex:340-373`).
-/

public section

namespace Papers.arxiv_2608_14274

open Cslib.Logic.PL

/-- Propositional variables used by the selection formula $\mathscr{C}$ in Algorithm 1:
universal variables $x \in X$ and clause selectors $s_C$ for $C \in \phi$. -/
inductive TwoLevelVar (V : Type*) (C : Type*)
  /-- A universal variable $x \in X$. -/
  | univ (v : V)
  /-- The selection variable $s_C$ for a clause $C \in \phi$. -/
  | sel (c : C)
  deriving DecidableEq

section Algorithm1

variable {V : Type*} [DecidableEq V]

/-- Initial selection condition $\mathscr{C}_0 = \{(\neg s_C \lor \neg l) \mid C \in \phi,
l \in C, l \text{ universal}\}$ (Algorithm 1 line 302). -/
def initTwoLevelCond (X : Finset V) (φ : ClauseSet V) :
    ClauseSet (TwoLevelVar V (Finset (Literal V))) :=
  φ.biUnion fun C =>
    (C.filter fun l => l.1 ∈ X).image fun l =>
      { (TwoLevelVar.sel C, false), (TwoLevelVar.univ l.1, !l.2) }

/-- Satisfaction characterization for `initTwoLevelCond`: selecting `C` forces every
universal literal of `C` to be false. -/
theorem sat_initTwoLevelCond_iff (X : Finset V) (φ : ClauseSet V)
    (τ : TwoLevelVar V (Finset (Literal V)) → Bool) :
    (initTwoLevelCond X φ).Sat τ ↔
      ∀ C ∈ φ, τ (.sel C) = true → ∀ l ∈ C, l.1 ∈ X → τ (.univ l.1) ≠ l.2 := by
  unfold initTwoLevelCond
  rw [ClauseSet.sat_biUnion_iff]
  refine forall₂_congr fun C _ => ?_
  rw [ClauseSet.sat_image_iff]
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · intro h hsel l hl hlX
    rcases h l ⟨hl, hlX⟩ with hfalse | hneg
    · exact absurd hsel (by simp [hfalse])
    · intro heq
      rw [heq] at hneg
      cases l.2 <;> simp at hneg
  · intro h l ⟨hl, hlX⟩
    cases hsel : τ (.sel C)
    · exact Or.inl rfl
    · right
      have hne := h hsel l hl hlX
      cases hval : τ (.univ l.1) <;> cases hl2 : l.2 <;> simp_all

/-- Blocking clause $\bigvee_{C \in \phi, C \notin S'} s_C$ added at Algorithm 1 line 315. -/
def twoLevelBlockClause (φ S' : ClauseSet V) :
    Finset (Literal (TwoLevelVar V (Finset (Literal V)))) :=
  (φ \ S').image fun C => (TwoLevelVar.sel C, true)

/-- Satisfaction of a blocking clause `twoLevelBlockClause φ S'`: at least one clause of
`φ \ S'` is selected (equivalently, the selected set is not a subset of `S'`). -/
theorem sat_twoLevelBlockClause_iff (φ S' : ClauseSet V)
    (τ : TwoLevelVar V (Finset (Literal V)) → Bool) :
    (∃ l ∈ twoLevelBlockClause φ S', τ l.1 = l.2) ↔
      ¬ ((φ.filter fun C => τ (.sel C) = true) ⊆ S') := by
  unfold twoLevelBlockClause
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨l, ⟨C, ⟨hCφ, hCnotS'⟩, rfl⟩, hτ⟩ hsub
    exact hCnotS' (hsub (Finset.mem_filter.mpr ⟨hCφ, hτ⟩))
  · intro hnotSub
    rw [Finset.not_subset] at hnotSub
    obtain ⟨C, hCmem, hCnotS'⟩ := hnotSub
    obtain ⟨hCφ, hτ⟩ := Finset.mem_filter.mp hCmem
    exact ⟨(.sel C, true), ⟨C, ⟨hCφ, hCnotS'⟩, rfl⟩, hτ⟩

/-- The current selection formula $\mathscr{C}$ after blocking the family `blocked` of
existentially satisfiable subsets. -/
def twoLevelCond (X : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V)) :
    ClauseSet (TwoLevelVar V (Finset (Literal V))) :=
  initTwoLevelCond X φ ∪ blocked.image (twoLevelBlockClause φ)

/-- Satisfaction characterization of `twoLevelCond`. -/
theorem sat_twoLevelCond_iff (X : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V))
    (τ : TwoLevelVar V (Finset (Literal V)) → Bool) :
    (twoLevelCond X φ blocked).Sat τ ↔
      (initTwoLevelCond X φ).Sat τ ∧
      ∀ S' ∈ blocked, ¬ ((φ.filter fun C => τ (.sel C) = true) ⊆ S') := by
  unfold twoLevelCond
  rw [ClauseSet.sat_union_iff, ClauseSet.sat_image_iff]
  exact and_congr_right fun _ => forall₂_congr fun S' _ => sat_twoLevelBlockClause_iff φ S' τ

/-- The finite set of subsets $S \subseteq \phi$ not yet blocked by any $S' \in \text{blocked}$. -/
def allowedSelections (φ : ClauseSet V) (blocked : Finset (ClauseSet V)) :
    Finset (ClauseSet V) :=
  φ.powerset.filter fun S => ∀ S' ∈ blocked, ¬ (S ⊆ S')

/-- Membership in `allowedSelections`. -/
theorem mem_allowedSelections {φ : ClauseSet V} {blocked : Finset (ClauseSet V)}
    {S : ClauseSet V} :
    S ∈ allowedSelections φ blocked ↔ S ⊆ φ ∧ ∀ S' ∈ blocked, ¬ (S ⊆ S') := by
  simp [allowedSelections]

/-- Outcome of one iteration of the `while` loop in Algorithm 1 (`main.tex:303-316`). -/
inductive TwoLevelStepResult (V : Type*)
  /-- Algorithm terminates and returns `res` (`true` at line 308, `false` at line 313). -/
  | done (res : Bool)
  /-- Algorithm blocks all subsets of `S'` and continues with `insert S' blocked` (line 315). -/
  | next (S' : ClauseSet V)

/-- Existential projection $\phi' = \{ \bigvee_{l \in C, \mathrm{var}(l) \in Y} l \mid C \in S \}$
at Algorithm 1 line 310. -/
def existProj (Y : Finset V) (S : ClauseSet V) : ClauseSet V :=
  S.image fun C => C.filter fun l => l.1 ∈ Y

/-- Clauses of `φ` satisfied by an existential assignment `μ` on `Y` (Algorithm 1 line 314). -/
def existSatisfiedClauses (Y : Finset V) (φ : ClauseSet V) (μ : V → Bool) : ClauseSet V :=
  φ.filter fun C => ∃ l ∈ C, l.1 ∈ Y ∧ μ l.1 = l.2

/-- One iteration of Algorithm 1 (`main.tex:304-315`). -/
def twoLevelStep
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V)) :
    TwoLevelStepResult V :=
  match oracle₁.solve (twoLevelCond X φ blocked) with
  | none => .done true
  | some τ =>
    let S := φ.filter fun C => τ (.sel C) = true
    match oracle₂.solve (existProj Y S) with
    | none => .done false
    | some μ => .next (existSatisfiedClauses Y φ μ)

/-- Loop invariant for Algorithm 1: every blocked set $S' \in \text{blocked}$ is existentially
satisfiable over $Y$. -/
def TwoLevelInv (Y : Finset V) (blocked : Finset (ClauseSet V)) : Prop :=
  ∀ S' ∈ blocked, ExistSat Y S'

/-- Strictly decreasing termination lemma: every `next S'` step strictly reduces the number
of permitted clause selections. -/
theorem card_allowedSelections_lt_of_step_next
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V))
    {S' : ClauseSet V}
    (hstep : twoLevelStep oracle₁ oracle₂ X Y φ blocked = .next S') :
    (allowedSelections φ (insert S' blocked)).card < (allowedSelections φ blocked).card := by
  unfold twoLevelStep at hstep
  cases h1 : oracle₁.solve (twoLevelCond X φ blocked) with
  | none => simp [h1] at hstep
  | some τ =>
    simp only [h1] at hstep
    let S := φ.filter fun C => τ (.sel C) = true
    cases h2 : oracle₂.solve (existProj Y S) with
    | none => simp [h2, S] at hstep
    | some μ =>
      simp only [h2, S, TwoLevelStepResult.next.injEq] at hstep
      subst hstep
      have hτsat := (sat_twoLevelCond_iff X φ blocked τ).mp (oracle₁.sound_some h1)
      have hμsat := oracle₂.sound_some h2
      have hSin : S ∈ allowedSelections φ blocked :=
        mem_allowedSelections.mpr ⟨Finset.filter_subset _ φ, hτsat.2⟩
      have hSS' : S ⊆ existSatisfiedClauses Y φ μ := by
        intro C hCS
        have hCφ : C ∈ φ := (Finset.mem_filter.mp hCS).1
        have hproj : (C.filter fun l => l.1 ∈ Y) ∈ existProj Y S :=
          Finset.mem_image.mpr ⟨C, hCS, rfl⟩
        obtain ⟨l, hl, hμl⟩ := hμsat _ hproj
        obtain ⟨hlC, hlY⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨hCφ, ⟨l, hlC, hlY, hμl⟩⟩
      have hSnotIn : S ∉ allowedSelections φ (insert (existSatisfiedClauses Y φ μ) blocked) := by
        intro hmem
        exact (mem_allowedSelections.mp hmem).2 (existSatisfiedClauses Y φ μ)
          (Finset.mem_insert_self _ _) hSS'
      have hsub : allowedSelections φ (insert (existSatisfiedClauses Y φ μ) blocked) ⊆
          allowedSelections φ blocked := by
        intro T hT
        obtain ⟨hTφ, hTall⟩ := mem_allowedSelections.mp hT
        exact mem_allowedSelections.mpr ⟨hTφ, fun U hU => hTall U (Finset.mem_insert_of_mem hU)⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => hSnotIn (heq ▸ hSin)⟩)

/-- Recursive execution of Algorithm 1 (`main.tex:303-316`), terminating via well-founded
recursion on `(allowedSelections φ blocked).card`. -/
def twoLevelRun
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V)) : Bool :=
  match h : twoLevelStep oracle₁ oracle₂ X Y φ blocked with
  | .done res => res
  | .next S' =>
    have _ : (allowedSelections φ (insert S' blocked)).card <
        (allowedSelections φ blocked).card :=
      card_allowedSelections_lt_of_step_next oracle₁ oracle₂ X Y φ blocked h
    twoLevelRun oracle₁ oracle₂ X Y φ (insert S' blocked)
termination_by (allowedSelections φ blocked).card

/-- Iteration counter for Algorithm 1. -/
def twoLevelStepsAux
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V)) : ℕ :=
  match h : twoLevelStep oracle₁ oracle₂ X Y φ blocked with
  | .done _ => 1
  | .next S' =>
    have _ : (allowedSelections φ (insert S' blocked)).card <
        (allowedSelections φ blocked).card :=
      card_allowedSelections_lt_of_step_next oracle₁ oracle₂ X Y φ blocked h
    1 + twoLevelStepsAux oracle₁ oracle₂ X Y φ (insert S' blocked)
termination_by (allowedSelections φ blocked).card

/-- Algorithm 1 (`algorithm:2qbf`, `main.tex:294-317`): Two-level Selection QCNF Solver. -/
def solve2QBF
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) : Bool :=
  twoLevelRun oracle₁ oracle₂ X Y φ ∅

/-- Total number of `while`-loop iterations performed by `solve2QBF`. -/
def twoLevelSteps
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) : ℕ :=
  twoLevelStepsAux oracle₁ oracle₂ X Y φ ∅

private theorem twoLevelStepsAux_le
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) (blocked : Finset (ClauseSet V)) :
    twoLevelStepsAux oracle₁ oracle₂ X Y φ blocked ≤ (allowedSelections φ blocked).card + 1 := by
  fun_induction twoLevelStepsAux oracle₁ oracle₂ X Y φ blocked with
  | case1 blocked _ => omega
  | case2 blocked S' hstep hlt ih => omega

/-- Explicit termination bound for Algorithm 1: at most $2^{|\phi|} + 1$ iterations. -/
theorem twoLevelSteps_le
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    (X Y : Finset V) (φ : ClauseSet V) :
    twoLevelSteps oracle₁ oracle₂ X Y φ ≤ 2 ^ φ.card + 1 := by
  have h1 := twoLevelStepsAux_le oracle₁ oracle₂ X Y φ ∅
  have h2 : (allowedSelections φ ∅).card ≤ φ.powerset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_powerset] at h2
  exact h1.trans (Nat.add_le_add_right h2 1)

private theorem twoLevelRun_eq_true_iff
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    {X Y : Finset V} {φ : ClauseSet V}
    (hdisj : Disjoint X Y) (hclosed : clauseSetVars φ ⊆ X ∪ Y)
    (blocked : Finset (ClauseSet V)) (hinv : TwoLevelInv Y blocked) :
    twoLevelRun oracle₁ oracle₂ X Y φ blocked = true ↔ (twoLevelPQCNF X Y φ).IsTrue := by
  fun_induction twoLevelRun oracle₁ oracle₂ X Y φ blocked with
  | case1 blocked res hstep =>
    unfold twoLevelStep at hstep
    cases h1 : oracle₁.solve (twoLevelCond X φ blocked) with
    | none =>
      simp only [h1, TwoLevelStepResult.done.injEq] at hstep
      subst hstep
      simp only [true_iff]
      by_contra hnotTrue
      obtain ⟨S, hSφ, hsel, hnotSat⟩ :=
        (twoLevel_not_isTrue_iff_univSelectable_existMUS hdisj hclosed).1.mp hnotTrue
      obtain ⟨α, hα⟩ := (univSelectable_iff X S).mp hsel
      let Sα := φ.filter fun C => ∀ l ∈ C, l.1 ∈ X → α l.1 ≠ l.2
      have hSSα : S ⊆ Sα := fun C hCS => Finset.mem_filter.mpr ⟨hSφ hCS, hα C hCS⟩
      let τ : TwoLevelVar V (Finset (Literal V)) → Bool := fun w =>
        match w with
        | .univ v => α v
        | .sel C => decide (C ∈ Sα)
      have hτsat : (twoLevelCond X φ blocked).Sat τ := by
        rw [sat_twoLevelCond_iff]
        refine ⟨(sat_initTwoLevelCond_iff X φ τ).mpr ?_, fun S' hS' hsub => ?_⟩
        · intro C _ hsel l hl hlX
          have hCSα : C ∈ Sα := of_decide_eq_true hsel
          exact (Finset.mem_filter.mp hCSα).2 l hl hlX
        · have hfilt : (φ.filter fun C => τ (.sel C) = true) = Sα := by
            ext C
            simp only [Finset.mem_filter, τ, decide_eq_true_eq]
            exact ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
          rw [hfilt] at hsub
          exact hnotSat (existSat_mono (hSSα.trans hsub) (hinv S' hS'))
      exact oracle₁.sound_none h1 ⟨τ, hτsat⟩
    | some τ =>
      simp only [h1] at hstep
      let S := φ.filter fun C => τ (.sel C) = true
      cases h2 : oracle₂.solve (existProj Y S) with
      | none =>
        simp only [h2, S, TwoLevelStepResult.done.injEq] at hstep
        subst hstep
        simp only [Bool.false_eq_true, false_iff]
        have hτsat := (sat_twoLevelCond_iff X φ blocked τ).mp (oracle₁.sound_some h1)
        have hinit := (sat_initTwoLevelCond_iff X φ τ).mp hτsat.1
        have hsel : UnivSelectable X S :=
          (univSelectable_iff X S).mpr ⟨fun v => τ (.univ v), fun C hCS =>
            hinit C (Finset.mem_filter.mp hCS).1 (Finset.mem_filter.mp hCS).2⟩
        have hunsat : ¬ ExistSat Y S := by
          rw [existSat_iff_proj_satisfiable]
          exact oracle₂.sound_none h2
        exact (twoLevel_not_isTrue_iff_univSelectable_existMUS hdisj hclosed).1.mpr
          ⟨S, Finset.filter_subset _ φ, hsel, hunsat⟩
      | some μ =>
        simp [h2, S] at hstep
  | case2 blocked S' hstep hlt ih =>
    apply ih
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hTold
    · unfold twoLevelStep at hstep
      cases h1 : oracle₁.solve (twoLevelCond X φ blocked) with
      | none => simp [h1] at hstep
      | some τ =>
        simp only [h1] at hstep
        cases h2 : oracle₂.solve (existProj Y (φ.filter fun C => τ (.sel C) = true)) with
        | none => simp [h2] at hstep
        | some μ =>
          simp only [h2, TwoLevelStepResult.next.injEq] at hstep
          subst hstep
          exact (existSat_iff Y _).mpr ⟨μ, fun C hC => (Finset.mem_filter.mp hC).2⟩
    · exact hinv T hTold

/-- Soundness and completeness of Algorithm 1 (`algorithm:2qbf`, `main.tex:294-339`): for any
sound and complete SAT oracles and any closed two-level PQCNF $\forall X \exists Y.\, \phi$,
`solve2QBF` terminates and returns `true` iff $\forall X \exists Y.\, \phi$ is true. -/
theorem solve2QBF_eq_true_iff
    (oracle₁ : SatOracle (TwoLevelVar V (Finset (Literal V))))
    (oracle₂ : SatOracle V)
    {X Y : Finset V} {φ : ClauseSet V}
    (hdisj : Disjoint X Y) (hclosed : clauseSetVars φ ⊆ X ∪ Y) :
    solve2QBF oracle₁ oracle₂ X Y φ = true ↔ (twoLevelPQCNF X Y φ).IsTrue :=
  twoLevelRun_eq_true_iff oracle₁ oracle₂ hdisj hclosed ∅
    (fun _ h => absurd h (Finset.notMem_empty _))

end Algorithm1

section Section3Examples

/-- Section 3 prose example 1 (`main.tex:269-273`):
$\forall u \exists e.\, \{(u \lor e), (u \lor \neg e), (\neg u \lor e)\}$ is false,
witnessed by $\tau(u) = 0$. -/
theorem section3_proseExample1_false :
    let X : Finset (Fin 2) := {0}
    let Y : Finset (Fin 2) := {1}
    let φ : ClauseSet (Fin 2) :=
      { {(0, true), (1, true)}, {(0, true), (1, false)}, {(0, false), (1, true)} }
    ¬ (twoLevelPQCNF X Y φ).IsTrue := by
  intro X Y φ
  have hdisj : Disjoint X Y := by decide
  have hclosed : clauseSetVars φ ⊆ X ∪ Y := fun v _ => by
    have hall : ∀ x : Fin 2, x ∈ X ∪ Y := by decide
    exact hall v
  rw [twoLevelPQCNF_isTrue_iff_forall_restrict_sat hdisj hclosed]
  intro hall
  obtain ⟨σ, hσagree, hσsat⟩ := (satisfiable_restrictOn_iff X (fun _ => false) φ).mp
    (hall (fun _ => false))
  have hu : σ 0 = false := hσagree 0 (by decide)
  obtain ⟨l₁, hl₁, hval₁⟩ := hσsat {(0, true), (1, true)} (by decide)
  obtain ⟨l₂, hl₂, hval₂⟩ := hσsat {(0, true), (1, false)} (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl <;> simp_all

/-- Section 3 prose example 2 (`main.tex:280-283`):
$\forall u \exists e.\, \{(u \lor e), (\neg u \lor \neg e)\}$ is true. -/
theorem section3_proseExample2_true :
    let X : Finset (Fin 2) := {0}
    let Y : Finset (Fin 2) := {1}
    let φ : ClauseSet (Fin 2) :=
      { {(0, true), (1, true)}, {(0, false), (1, false)} }
    (twoLevelPQCNF X Y φ).IsTrue := by
  intro X Y φ
  have hdisj : Disjoint X Y := by decide
  have hclosed : clauseSetVars φ ⊆ X ∪ Y := fun v _ => by
    have hall : ∀ x : Fin 2, x ∈ X ∪ Y := by decide
    exact hall v
  rw [twoLevelPQCNF_isTrue_iff_forall_restrict_sat hdisj hclosed]
  intro τ
  rw [satisfiable_restrictOn_iff]
  refine ⟨fun v => if v = 0 then τ 0 else !τ 0, fun v hv => by
    have : v = 0 := Finset.mem_singleton.mp hv
    simp [this], fun C hC => ?_⟩
  simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl
  · cases hτ : τ 0
    · exact ⟨(1, true), by decide, by simp⟩
    · exact ⟨(0, true), by decide, by simp⟩
  · cases hτ : τ 0
    · exact ⟨(0, false), by decide, by simp⟩
    · exact ⟨(1, false), by decide, by simp⟩

/-- Clause 1 of Example 1 (`main.tex:346`): $u_1 \lor u_2 \lor e_1 \lor e_2$. -/
def ex1C1 : Finset (Literal (Fin 6)) := {(0, true), (1, true), (3, true), (4, true)}

/-- Clause 2 of Example 1 (`main.tex:347`): $u_1 \lor u_3 \lor \neg e_1 \lor e_2$. -/
def ex1C2 : Finset (Literal (Fin 6)) := {(0, true), (2, true), (3, false), (4, true)}

/-- Clause 3 of Example 1 (`main.tex:348`): $\neg u_1 \lor u_2 \lor e_3$. -/
def ex1C3 : Finset (Literal (Fin 6)) := {(0, false), (1, true), (5, true)}

/-- Clause 4 of Example 1 (`main.tex:349`): $\neg u_2 \lor u_3 \lor \neg e_1 \lor e_3$. -/
def ex1C4 : Finset (Literal (Fin 6)) := {(1, false), (2, true), (3, false), (5, true)}

/-- Universal variables $\{u_1, u_2, u_3\}$ (`0, 1, 2`) of Example 1 (`main.tex:341`). -/
def ex1X : Finset (Fin 6) := {0, 1, 2}

/-- Existential variables $\{e_1, e_2, e_3\}$ (`3, 4, 5`) of Example 1 (`main.tex:341`). -/
def ex1Y : Finset (Fin 6) := {3, 4, 5}

/-- Matrix of Example 1 (`main.tex:345-350`). -/
def ex1Matrix : ClauseSet (Fin 6) := {ex1C1, ex1C2, ex1C3, ex1C4}

/-- Complete verification of Example 1 (`main.tex:340-373`), including the exact two-iteration
trace of Algorithm 1:
- Iteration 1: model $\mu_1 = \{e_1 \mapsto 0, e_2 \mapsto 1, e_3 \mapsto 0\}$ satisfies
  $\{C_1, C_2, C_4\}$, producing unit blocking clause $(s_{C_3})$.
- Iteration 2: model $\mu_2 = \{e_1 \mapsto 0, e_2 \mapsto 0, e_3 \mapsto 1\}$ satisfies
  $\{C_2, C_3, C_4\}$, producing unit blocking clause $(s_{C_1})$ (note: `main.tex:369-370`
  has a slip writing clause 2 instead of clause 1, though both $C_1$ and $C_2$ contain $u_1$
  and contradict $C_3$'s $\neg u_1$).
- After both blocking clauses, $\mathscr{C}$ is unsatisfiable (since $C_1$ contains $u_1$ and
  $C_3$ contains $\neg u_1$), certifying that the formula is true. -/
theorem example1_isTrue_and_trace :
    let μ₁ : Fin 6 → Bool := fun v => v == 4
    let μ₂ : Fin 6 → Bool := fun v => v == 5
    let S₁' := existSatisfiedClauses ex1Y ex1Matrix μ₁
    let S₂' := existSatisfiedClauses ex1Y ex1Matrix μ₂
    S₁' = {ex1C1, ex1C2, ex1C4} ∧
    twoLevelBlockClause ex1Matrix S₁' = {(.sel ex1C3, true)} ∧
    S₂' = {ex1C2, ex1C3, ex1C4} ∧
    twoLevelBlockClause ex1Matrix S₂' = {(.sel ex1C1, true)} ∧
    ¬ (twoLevelCond ex1X ex1Matrix {S₁', S₂'}).Satisfiable ∧
    (twoLevelPQCNF ex1X ex1Y ex1Matrix).IsTrue := by
  intro μ₁ μ₂ S₁' S₂'
  have hS1 : S₁' = {ex1C1, ex1C2, ex1C4} := by decide
  have hB1 : twoLevelBlockClause ex1Matrix S₁' = {(.sel ex1C3, true)} := by
    rw [hS1]; decide
  have hS2 : S₂' = {ex1C2, ex1C3, ex1C4} := by decide
  have hB2 : twoLevelBlockClause ex1Matrix S₂' = {(.sel ex1C1, true)} := by
    rw [hS2]; decide
  have hunsat : ¬ (twoLevelCond ex1X ex1Matrix {S₁', S₂'}).Satisfiable := by
    rintro ⟨τ, hτ⟩
    have hcond := (sat_twoLevelCond_iff ex1X ex1Matrix {S₁', S₂'} τ).mp hτ
    have hinit := (sat_initTwoLevelCond_iff ex1X ex1Matrix τ).mp hcond.1
    have hb1 := hcond.2 S₁' (by simp)
    have hb2 := hcond.2 S₂' (by simp)
    have hs3 : τ (.sel ex1C3) = true := by
      by_contra hne
      apply hb1
      intro C hC
      obtain ⟨hCφ, hCτ⟩ := Finset.mem_filter.mp hC
      rw [hS1]
      simp only [ex1Matrix, Finset.mem_insert, Finset.mem_singleton] at hCφ ⊢
      rcases hCφ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hCτ hne
      · exact Or.inr (Or.inr rfl)
    have hs1 : τ (.sel ex1C1) = true := by
      by_contra hne
      apply hb2
      intro C hC
      obtain ⟨hCφ, hCτ⟩ := Finset.mem_filter.mp hC
      rw [hS2]
      simp only [ex1Matrix, Finset.mem_insert, Finset.mem_singleton] at hCφ ⊢
      rcases hCφ with rfl | rfl | rfl | rfl
      · exact absurd hCτ hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hu1_ne_false := hinit ex1C3 (by decide) hs3 (0, false) (by decide) (by decide)
    have hu1_ne_true := hinit ex1C1 (by decide) hs1 (0, true) (by decide) (by decide)
    cases h0 : τ (.univ 0) <;> simp_all
  have htrue : (twoLevelPQCNF ex1X ex1Y ex1Matrix).IsTrue := by
    have hdisj : Disjoint ex1X ex1Y := by decide
    have hclosed : clauseSetVars ex1Matrix ⊆ ex1X ∪ ex1Y := fun v _ => by
      have hall : ∀ x : Fin 6, x ∈ ex1X ∪ ex1Y := by decide
      exact hall v
    have hinv : TwoLevelInv ex1Y {S₁', S₂'} := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact (existSat_iff ex1Y S₁').mpr ⟨μ₁, fun C hC => (Finset.mem_filter.mp hC).2⟩
      · exact (existSat_iff ex1Y S₂').mpr ⟨μ₂, fun C hC => (Finset.mem_filter.mp hC).2⟩
    by_contra hnotTrue
    obtain ⟨S, hSφ, hsel, hnotSat⟩ :=
      (twoLevel_not_isTrue_iff_univSelectable_existMUS hdisj hclosed).1.mp hnotTrue
    obtain ⟨α, hα⟩ := (univSelectable_iff ex1X S).mp hsel
    let Sα := ex1Matrix.filter fun C => ∀ l ∈ C, l.1 ∈ ex1X → α l.1 ≠ l.2
    have hSSα : S ⊆ Sα := fun C hCS => Finset.mem_filter.mpr ⟨hSφ hCS, hα C hCS⟩
    let τ : TwoLevelVar (Fin 6) (Finset (Literal (Fin 6))) → Bool := fun w =>
      match w with
      | .univ v => α v
      | .sel C => decide (C ∈ Sα)
    refine hunsat ⟨τ, (sat_twoLevelCond_iff ex1X ex1Matrix {S₁', S₂'} τ).mpr ?_⟩
    refine ⟨(sat_initTwoLevelCond_iff ex1X ex1Matrix τ).mpr ?_, fun S' hS' hsub => ?_⟩
    · intro C _ hsel l hl hlX
      exact (Finset.mem_filter.mp (of_decide_eq_true hsel)).2 l hl hlX
    · have hfilt : (ex1Matrix.filter fun C => τ (.sel C) = true) = Sα := by
        ext C
        simp only [Finset.mem_filter, τ, decide_eq_true_eq]
        exact ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hfilt] at hsub
      exact hnotSat (existSat_mono (hSSα.trans hsub) (hinv S' hS'))
  exact ⟨hS1, hB1, hS2, hB2, hunsat, htrue⟩

end Section3Examples

end Papers.arxiv_2608_14274

end
