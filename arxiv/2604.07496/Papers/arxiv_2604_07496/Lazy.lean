module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Huvar, Martin Jonáš, Samuel Pastva,
   "SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology",
   arXiv:2604.07496, https://arxiv.org/abs/2604.07496. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07496.Eager

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Basic

/-!
# Eager and Lazy Quantifier Instantiation Procedures (`arXiv:2604.07496`, Sections 5.2–5.3)

This module formalizes the eager decision procedure `SolveEager` (Section 5.2) and the lazy
on-demand instantiation algorithm `SolveLazy` (Algorithm 1, `alg:lazy`, Section 5.3) from
Ondřej Huvar, Martin Jonáš, and Samuel Pastva,
*"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology"*
(`arXiv:2604.07496`).

## Main definitions

- `ModelAssignment T α`: a bundled structure `(A, S) ∈ T` paired with a variable assignment
  `v : α → A`.
- `QFSolver T α`: sound and complete quantifier-free SMT solver oracle for theory `T`
  (modeling `IsSAT` and `GetModel` in Algorithm 1).
- `solveEager`: the eager decision procedure `SolveEager` (Section 5.2).
- `partialInstFormula` / `violatedPairs`: the accumulated formula `φ'` and violated monotonicity
  lemmas computed in each iteration of Algorithm 1.
- `solveLazyLoop` / `solveLazy`: terminating implementation of Algorithm 1 (`alg:lazy`), returning
  both the SAT/UNSAT verdict and the exact iteration count.

## Main results

- `QFSolver.exists_of_theory`: every semantic theory admits a classical `QFSolver`.
- `solveEager_eq_true_iff`: soundness and completeness of `SolveEager`.
- `eagerInstFormula_entails_partialInstFormula`: loop invariant `φ^inst_M ⊨ φ'` of Algorithm 1.
- `solveLazy_sound_sat`, `solveLazy_sound_unsat`, `solveLazy_eq_true_iff`: full soundness and
  completeness of Algorithm 1 (`alg:lazy`).
- `solveLazy_iterations_le_pairs` / `solveLazy_iterations_le_size_sq`: termination bound of at
  most `|monoLemmaPairs M φ| ≤ |φ|²` iterations (Section 5.3).
-/

public section

namespace Papers.arxiv_2604_07496

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Bundled Models and Quantifier-Free SMT Solver Interface -/

/-- A concrete model `(A, S) ∈ T` together with a variable assignment `v : α → A`. -/
structure ModelAssignment {L : Language.{u, v}} (T : SemTheory.{u, v, w} L) (α : Type w') :
    Type (max u v (w + 1) w') where
  /-- Non-empty carrier domain `A`. -/
  Carrier : Type w
  /-- Witness that the domain is non-empty. -/
  nonempty : Nonempty Carrier
  /-- Interpretation of function and relation symbols on `Carrier`. -/
  str : L.Structure Carrier
  /-- Variable assignment into `Carrier`. -/
  val : α → Carrier
  /-- Proof that `(Carrier, str)` belongs to the theory `T`. -/
  mem_theory : T.mem Carrier str

/-- Whether a `ModelAssignment` satisfies a formula `φ`. -/
def ModelAssignment.Realizes {L : Language.{u, v}} {T : SemTheory.{u, v, w} L} {α : Type w'}
    (m : ModelAssignment T α) (φ : L.Formula α) : Prop :=
  @Formula.Realize L m.Carrier m.str α φ m.val

theorem ModelAssignment.realizes_iff {L : Language.{u, v}} {T : SemTheory.{u, v, w} L}
    {α : Type w'} {m : ModelAssignment T α} {φ : L.Formula α} :
    m.Realizes φ ↔ @Formula.Realize L m.Carrier m.str α φ m.val :=
  Iff.rfl

theorem isTSatisfiable_iff_exists_modelAssignment {L : Language.{u, v}}
    {T : SemTheory.{u, v, w} L} {α : Type w'} {φ : L.Formula α} :
    IsTSatisfiable T φ ↔ ∃ m : ModelAssignment T α, m.Realizes φ := by
  rw [isTSatisfiable_iff]
  constructor
  · rintro ⟨A, hne, S, v, hT, hφ⟩
    exact ⟨⟨A, hne, S, v, hT⟩, hφ⟩
  · rintro ⟨m, hm⟩
    exact ⟨m.Carrier, m.nonempty, m.str, m.val, m.mem_theory, hm⟩

/-- A sound and complete SMT solver oracle for quantifier-free formulas modulo `T`, abstracting
`IsSAT` and `GetModel` in Sections 2 and 5.3 (`alg:lazy`). -/
structure QFSolver {L : Language.{u, v}} (T : SemTheory.{u, v, w} L) (α : Type w') :
    Type (max u v (w + 1) w') where
  /-- Returns `some m` (model) if `φ` is `T`-satisfiable, and `none` (`unsat`) otherwise. -/
  solve : L.Formula α → Option (ModelAssignment T α)
  /-- Soundness: any returned model satisfies the quantifier-free input formula. -/
  sound : ∀ {φ : L.Formula α}, φ.IsQF → ∀ m, solve φ = some m → m.Realizes φ
  /-- Completeness: returning `none` certifies `T`-unsatisfiability of the quantifier-free input. -/
  complete : ∀ {φ : L.Formula α}, φ.IsQF → solve φ = none → ¬ IsTSatisfiable T φ

/-- Every semantic theory admits a classical `QFSolver` (confirming non-vacuity of `QFSolver`). -/
theorem QFSolver.exists_of_theory {L : Language.{u, v}} (T : SemTheory.{u, v, w} L)
    (α : Type w') : Nonempty (QFSolver T α) := by
  classical
  refine ⟨⟨fun φ ↦ if h : ∃ m : ModelAssignment T α, m.Realizes φ then
      some (Classical.choose h) else none, ?_, ?_⟩⟩
  · intro φ _ m hm
    by_cases h : ∃ m' : ModelAssignment T α, m'.Realizes φ
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hm
      rw [← hm]
      exact Classical.choose_spec h
    · simp [h] at hm
  · intro φ _ hNone hSat
    have hEx : ∃ m : ModelAssignment T α, m.Realizes φ :=
      isTSatisfiable_iff_exists_modelAssignment.mp hSat
    simp [hEx] at hNone

/-! ### Eager Decision Procedure (`SolveEager`, Section 5.2) -/

/-- The eager decision procedure `SolveEager` from Section 5.2 (lines 709–714): computes
`φ^inst_M` and queries the quantifier-free `T`-solver once. -/
noncomputable def solveEager {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'}
    (solver : QFSolver T α) (M : MonoSpec L) (φ : L.Formula α) : Bool :=
  (solver.solve (eagerInstFormula M φ)).isSome

/-- Soundness and completeness of `SolveEager` (Section 5.2). -/
theorem solveEager_eq_true_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hUnint : IsJointlyUninterpreted T M.support)
    {α : Type w'} (solver : QFSolver T α) {φ : L.Formula α} (hQF : φ.IsQF) :
    solveEager solver M φ = true ↔ IsTMSatisfiable T M φ := by
  rw [eager_equisatisfiable hOrd hDisj hUnint hQF]
  have hInstQF : (eagerInstFormula M φ).IsQF := isQF_eagerInstFormula M hQF
  unfold solveEager
  cases hRes : solver.solve (eagerInstFormula M φ) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact solver.complete hInstQF hRes
  | some m =>
    simp only [Option.isSome_some, true_iff]
    exact isTSatisfiable_iff_exists_modelAssignment.mpr ⟨m, solver.sound hInstQF m hRes⟩

/-! ### Lazy Quantifier Instantiation (`SolveLazy`, Algorithm 1, Section 5.3) -/

/-- The intermediate formula `φ' = φ ∧ ⋀_{p ∈ added} lemmaOfPair M p` maintained across iterations
of the `while` loop in Algorithm 1 (`alg:lazy`). -/
noncomputable def partialInstFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α)
    (added : Finset (L.Term α × L.Term α)) : L.Formula α :=
  φ ⊓ Formula.iInf (fun p : added ↦ lemmaOfPair M p.1)

private theorem isQF_foldr_inf_lazy {L : Language.{u, v}} {α : Type w'}
    (l : List (L.Formula α)) (hl : ∀ ψ ∈ l, ψ.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | cons ψ l ih =>
    exact BoundedFormula.IsQF.inf (hl ψ List.mem_cons_self)
      (ih (fun θ hθ ↦ hl θ (List.mem_cons_of_mem ψ hθ)))

/-- Every intermediate formula `φ'` in Algorithm 1 is quantifier-free whenever `φ` is. -/
theorem isQF_partialInstFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} {φ : L.Formula α} (hQF : φ.IsQF)
    (added : Finset (L.Term α × L.Term α)) :
    (partialInstFormula M φ added).IsQF := by
  refine BoundedFormula.IsQF.inf hQF ?_
  refine isQF_foldr_inf_lazy _ ?_
  intro ψ hψ
  rw [List.mem_map] at hψ
  rcases hψ with ⟨p, _, rfl⟩
  exact isQF_lemmaOfPair M p.1

/-- Realization of `partialInstFormula M φ added`. -/
theorem realizes_partialInstFormula_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (M : MonoSpec L) {α : Type w'}
    (m : ModelAssignment T α) (φ : L.Formula α)
    (added : Finset (L.Term α × L.Term α)) :
    m.Realizes (partialInstFormula M φ added) ↔
      m.Realizes φ ∧ ∀ p ∈ added, m.Realizes (lemmaOfPair M p) := by
  let _ : L.Structure m.Carrier := m.str
  have hiInf : ∀ (g : added → L.Formula α),
      @Formula.Realize L m.Carrier m.str α (Formula.iInf g) m.val ↔
        ∀ p : added, @Formula.Realize L m.Carrier m.str α (g p) m.val := by
    intro g
    simp only [Formula.iInf, BoundedFormula.iInf, Formula.Realize,
      BoundedFormula.realize_foldr_inf, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff]
  change @Formula.Realize L m.Carrier m.str α (partialInstFormula M φ added) m.val ↔
    @Formula.Realize L m.Carrier m.str α φ m.val ∧
      ∀ p ∈ added, @Formula.Realize L m.Carrier m.str α (lemmaOfPair M p) m.val
  rw [partialInstFormula, Formula.realize_inf, hiInf]
  simp only [Subtype.forall]

/-- Realization of `eagerInstFormula M φ` expressed via `monoLemmaPairs M φ`. -/
theorem realizes_eagerInstFormula_iff_pairs {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (M : MonoSpec L) {α : Type w'}
    (m : ModelAssignment T α) (φ : L.Formula α) :
    m.Realizes (eagerInstFormula M φ) ↔
      m.Realizes φ ∧ ∀ p ∈ monoLemmaPairs M φ, m.Realizes (lemmaOfPair M p) :=
  realize_eagerInstFormula_iff_pairs M m.str φ m.val

/-- **Loop invariant of Algorithm 1 (`alg:lazy`, lines 812–813)**:
Whenever `added ⊆ monoLemmaPairs M φ`, the eager instantiation `φ^inst_M` semantically entails
the partial instantiation `φ'`. -/
theorem eagerInstFormula_entails_partialInstFormula {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (M : MonoSpec L) {α : Type w'}
    {φ : L.Formula α} {added : Finset (L.Term α × L.Term α)}
    (hSub : added ⊆ monoLemmaPairs M φ) (m : ModelAssignment T α)
    (hm : m.Realizes (eagerInstFormula M φ)) :
    m.Realizes (partialInstFormula M φ added) := by
  rcases (realizes_eagerInstFormula_iff_pairs M m φ).mp hm with ⟨hφ, hAll⟩
  exact (realizes_partialInstFormula_iff M m φ added).mpr ⟨hφ, fun p hp ↦ hAll p (hSub hp)⟩

/-- The set `violated_lemmas` of pairs in `monoLemmaPairs M φ` whose monotonicity lemma is
violated by the candidate model `m` (Algorithm 1, lines 794–796). -/
noncomputable def violatedPairs {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (M : MonoSpec L) {α : Type w'}
    (φ : L.Formula α) (m : ModelAssignment T α) : Finset (L.Term α × L.Term α) := by
  classical
  exact (monoLemmaPairs M φ).filter fun p ↦ ¬ m.Realizes (lemmaOfPair M p)

private noncomputable def unionPairs {L : Language.{u, v}} {α : Type w'}
    (s t : Finset (L.Term α × L.Term α)) : Finset (L.Term α × L.Term α) := by
  classical
  exact s ∪ t

private theorem violatedPairs_subset {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (M : MonoSpec L) {α : Type w'}
    (φ : L.Formula α) (m : ModelAssignment T α) :
    violatedPairs M φ m ⊆ monoLemmaPairs M φ := by
  classical
  exact Finset.filter_subset _ _

private theorem unionPairs_subset {L : Language.{u, v}} {α : Type w'}
    {s t u : Finset (L.Term α × L.Term α)} (hs : s ⊆ u) (ht : t ⊆ u) :
    unionPairs s t ⊆ u := by
  classical
  exact Finset.union_subset hs ht

private theorem card_rem_union_violated_lt {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {M : MonoSpec L} {α : Type w'}
    {φ : L.Formula α} {added : Finset (L.Term α × L.Term α)} {m : ModelAssignment T α}
    (hSub : added ⊆ monoLemmaPairs M φ)
    (hm : m.Realizes (partialInstFormula M φ added))
    (hNe : (violatedPairs M φ m).Nonempty) :
    (monoLemmaPairs M φ).card - (unionPairs added (violatedPairs M φ m)).card <
      (monoLemmaPairs M φ).card - added.card := by
  classical
  have hSatAdded : ∀ p ∈ added, m.Realizes (lemmaOfPair M p) :=
    ((realizes_partialInstFormula_iff M m φ added).mp hm).2
  rcases hNe with ⟨p₀, hp₀⟩
  have hp₀Mem : p₀ ∈ monoLemmaPairs M φ ∧ ¬ m.Realizes (lemmaOfPair M p₀) := by
    simpa [violatedPairs] using hp₀
  have hp₀NotAdded : p₀ ∉ added := fun hIn ↦ hp₀Mem.2 (hSatAdded p₀ hIn)
  have hLtCard : added.card < (unionPairs added (violatedPairs M φ m)).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨p₀, Finset.mem_union_right _ hp₀, hp₀NotAdded⟩
    · intro q hq
      exact Finset.mem_union_left _ hq
  have hLeTotal : (unionPairs added (violatedPairs M φ m)).card ≤ (monoLemmaPairs M φ).card :=
    Finset.card_le_card (unionPairs_subset hSub (violatedPairs_subset M φ m))
  omega

/-- Core recursive `while` loop of Algorithm 1 (`SolveLazy`, `alg:lazy`, lines 790–803).
Returns `(isSat, refinementSteps)`, where `refinementSteps` is the number of violated-lemma
refinement iterations performed. Termination is proved directly via strict decrease of
`(monoLemmaPairs M φ).card - added.card`. -/
noncomputable def solveLazyLoop {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'}
    (solver : QFSolver T α) (M : MonoSpec L) (φ : L.Formula α) (hQF : φ.IsQF)
    (added : Finset (L.Term α × L.Term α)) (hSub : added ⊆ monoLemmaPairs M φ) : Bool × ℕ :=
  match hRes : solver.solve (partialInstFormula M φ added) with
  | none => (false, 0)
  | some m =>
    let violated := violatedPairs M φ m
    if hEmpty : violated.card = 0 then
      (true, 0)
    else
      have hNe : violated.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hEmpty)
      have hm : m.Realizes (partialInstFormula M φ added) :=
        solver.sound (isQF_partialInstFormula M hQF added) m hRes
      have _hLt : (monoLemmaPairs M φ).card - (unionPairs added violated).card <
          (monoLemmaPairs M φ).card - added.card :=
        card_rem_union_violated_lt hSub hm hNe
      have hSub' : unionPairs added violated ⊆ monoLemmaPairs M φ :=
        unionPairs_subset hSub (violatedPairs_subset M φ m)
      let res := solveLazyLoop solver M φ hQF (unionPairs added violated) hSub'
      (res.1, res.2 + 1)
termination_by (monoLemmaPairs M φ).card - added.card

/-- **Algorithm 1 (`SolveLazy`, `alg:lazy`, Section 5.3)**: lazily solves `(T, M)`-satisfiability
of a quantifier-free formula `φ` by starting with `φ' = φ` (`added = ∅`) and iteratively adding
violated monotonicity lemmas on demand. Returns `(isSat, refinementSteps)`. -/
noncomputable def solveLazy {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'}
    (solver : QFSolver T α) (M : MonoSpec L) {φ : L.Formula α} (hQF : φ.IsQF) : Bool × ℕ :=
  solveLazyLoop solver M φ hQF ∅ (Finset.empty_subset _)

private theorem solveLazyLoop_spec {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'}
    (solver : QFSolver T α) (M : MonoSpec L) (φ : L.Formula α) (hQF : φ.IsQF) :
    ∀ (k : ℕ) (added : Finset (L.Term α × L.Term α)) (hSub : added ⊆ monoLemmaPairs M φ),
      (monoLemmaPairs M φ).card - added.card = k →
      ((solveLazyLoop solver M φ hQF added hSub).1 = true ↔
        IsTSatisfiable T (eagerInstFormula M φ)) ∧
      (solveLazyLoop solver M φ hQF added hSub).2 ≤ k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro added hSub hk
    unfold solveLazyLoop
    split
    · rename_i hNone
      refine ⟨?_, Nat.zero_le _⟩
      simp only [Bool.false_eq_true, false_iff]
      intro hSat
      rcases isTSatisfiable_iff_exists_modelAssignment.mp hSat with ⟨m, hm⟩
      have hPart : IsTSatisfiable T (partialInstFormula M φ added) :=
        isTSatisfiable_iff_exists_modelAssignment.mpr
          ⟨m, eagerInstFormula_entails_partialInstFormula M hSub m hm⟩
      exact solver.complete (isQF_partialInstFormula M hQF added) hNone hPart
    · rename_i m hSome
      dsimp only
      split_ifs with hEmpty
      · refine ⟨?_, Nat.zero_le _⟩
        simp only [true_iff]
        have hm : m.Realizes (partialInstFormula M φ added) :=
          solver.sound (isQF_partialInstFormula M hQF added) m hSome
        have hφ : m.Realizes φ := ((realizes_partialInstFormula_iff M m φ added).mp hm).1
        have hVEmpty : violatedPairs M φ m = ∅ := Finset.card_eq_zero.mp hEmpty
        have hAll : ∀ p ∈ monoLemmaPairs M φ, m.Realizes (lemmaOfPair M p) := by
          intro p hp
          by_contra hNot
          have hMem : p ∈ violatedPairs M φ m := by
            simp [violatedPairs, hp, hNot]
          rw [hVEmpty] at hMem
          exact Finset.notMem_empty p hMem
        exact isTSatisfiable_iff_exists_modelAssignment.mpr
          ⟨m, (realizes_eagerInstFormula_iff_pairs M m φ).mpr ⟨hφ, hAll⟩⟩
      · have hNe : (violatedPairs M φ m).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hEmpty)
        have hm : m.Realizes (partialInstFormula M φ added) :=
          solver.sound (isQF_partialInstFormula M hQF added) m hSome
        have hLt : (monoLemmaPairs M φ).card -
            (unionPairs added (violatedPairs M φ m)).card < k := by
          rw [← hk]
          exact card_rem_union_violated_lt hSub hm hNe
        have hSub' : unionPairs added (violatedPairs M φ m) ⊆ monoLemmaPairs M φ :=
          unionPairs_subset hSub (violatedPairs_subset M φ m)
        have hRec := ih _ hLt (unionPairs added (violatedPairs M φ m)) hSub' rfl
        refine ⟨hRec.1, ?_⟩
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hRec.2 hLt)

/-- **Soundness of Algorithm 1 on `SAT` (`alg:lazy`, lines 808–812)**:
If `SolveLazy` returns `true` (`SAT`), then `φ` is `(T, M)`-satisfiable. -/
theorem solveLazy_sound_sat {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hUnint : IsJointlyUninterpreted T M.support)
    {α : Type w'} (solver : QFSolver T α) {φ : L.Formula α} (hQF : φ.IsQF)
    (hSat : (solveLazy solver M hQF).1 = true) :
    IsTMSatisfiable T M φ := by
  have hSpec := solveLazyLoop_spec solver M φ hQF _ ∅ (Finset.empty_subset _) rfl
  exact (eager_equisatisfiable hOrd hDisj hUnint hQF).mpr (hSpec.1.mp hSat)

/-- **Soundness of Algorithm 1 on `UNSAT` (`alg:lazy`, lines 812–816)**:
If `SolveLazy` returns `false` (`UNSAT`), then `φ` is not `(T, M)`-satisfiable. -/
theorem solveLazy_sound_unsat {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hUnint : IsJointlyUninterpreted T M.support)
    {α : Type w'} (solver : QFSolver T α) {φ : L.Formula α} (hQF : φ.IsQF)
    (hUnsat : (solveLazy solver M hQF).1 = false) :
    ¬ IsTMSatisfiable T M φ := by
  have hSpec := solveLazyLoop_spec solver M φ hQF _ ∅ (Finset.empty_subset _) rfl
  rw [eager_equisatisfiable hOrd hDisj hUnint hQF, ← hSpec.1]
  change ¬ (solveLazy solver M hQF).1 = true
  simp [hUnsat]

/-- **Full Correctness of Algorithm 1 (`alg:lazy`, Section 5.3)**:
`SolveLazy` returns `true` (`SAT`) if and only if `φ` is `(T, M)`-satisfiable. -/
theorem solveLazy_eq_true_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hUnint : IsJointlyUninterpreted T M.support)
    {α : Type w'} (solver : QFSolver T α) {φ : L.Formula α} (hQF : φ.IsQF) :
    (solveLazy solver M hQF).1 = true ↔ IsTMSatisfiable T M φ := by
  have hSpec := solveLazyLoop_spec solver M φ hQF _ ∅ (Finset.empty_subset _) rfl
  exact hSpec.1.trans (eager_equisatisfiable hOrd hDisj hUnint hQF).symm

/-- **Exact Lemma-Count Termination Bound of Algorithm 1 (`alg:lazy`, lines 816–819)**:
`SolveLazy` performs at most `|monoLemmaPairs M φ|` refinement iterations. -/
theorem solveLazy_iterations_le_pairs {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'}
    (solver : QFSolver T α) (M : MonoSpec L) {φ : L.Formula α} (hQF : φ.IsQF) :
    (solveLazy solver M hQF).2 ≤ (monoLemmaPairs M φ).card := by
  have hSpec := solveLazyLoop_spec solver M φ hQF _ ∅ (Finset.empty_subset _) rfl
  simpa [solveLazy] using hSpec.2

/-- **Quadratic Termination Bound `O(|φ|²)` of Algorithm 1 (`alg:lazy`, lines 816–819)**:
`SolveLazy` terminates in at most `|φ|²` refinement iterations. -/
theorem solveLazy_iterations_le_size_sq {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'}
    (solver : QFSolver T α) (M : MonoSpec L) {φ : L.Formula α} (hQF : φ.IsQF) :
    (solveLazy solver M hQF).2 ≤ (formulaSize φ) ^ 2 :=
  le_trans (solveLazy_iterations_le_pairs solver M hQF) (card_monoLemmaPairs_le_size_sq M φ)

end Papers.arxiv_2604_07496

end
