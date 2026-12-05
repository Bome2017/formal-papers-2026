module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.MasterAndCuts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# IBBD Transition Relation, Invariants, and Step-Trace Termination (`arXiv:2604.01018`)

Formalizes the algorithmic state (`IBBDState`), single-step transition relation (`IBBDStep` and
`ibbdStepState`), strict candidate elimination and cardinality decrease, loop invariants
(`IBBDLoopInvariant`), and general finite cutting-plane step-trace termination for Algorithm 1
from Section 3.3 of
Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel Integer Programming Approach for the
Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Enumerative IBBD state and step relation**: `IBBDState`, `IsRemainingCandidate`,
  `isMasterFeasible_iff_isRemainingCandidate`, `finite_isRemainingCandidate`,
  `ncard_isRemainingCandidate_le`, `IBBDStep`, `ibbdStepState`,
  `exists_ibbdStep_iff_exists_isMasterFeasible`, `ibbdStep_masterFeasible_ssubset`,
  `ibbdStep_remainingCandidates_ssubset`, `ibbdStep_ncard_lt`.
- **Invariants and step-trace termination**: `IBBDLoopInvariant`,
  `ibbdStep_preserves_invariant_false`, `ibbdStep_preserves_invariant_true`,
  `ibbdStep_preserves_sacpInvariant_true`, `ibbd_step_trace_finite_termination`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3.3 (`\label{subsec:benders-algorithm}`,
  lines 1416–1448): `IBBDState`, `IsRemainingCandidate`, `IBBDStep`, `ibbdStepState`,
  `exists_ibbdStep_iff_exists_isMasterFeasible`, `ibbdStep_masterFeasible_ssubset`,
  `ibbdStep_remainingCandidates_ssubset`, `ibbdStep_ncard_lt`, `IBBDLoopInvariant`,
  `ibbdStep_preserves_invariant_false`, `ibbdStep_preserves_invariant_true`,
  `ibbdStep_preserves_sacpInvariant_true`, `ibbd_step_trace_finite_termination`.

## Formalization Notes

See `BendersAlgorithm` and `README.md#formalization-notes` regarding the horizon distinction
between `IsULPMinimalControl N Tmax` and `sacpMinimalControls N.toBooleanNetwork Tmax` at finite
`Tmax`.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Enumerative IBBD State, Step Relation, and Invariants -/

section IBBDStepRelation

/-- Algorithmic state `(prevControls, cuts)` of the enumerative IBBD algorithm, recording the
set `prevControls` of minimal controls discovered
so far and the intersection `cuts` of all accumulated Benders feasibility cuts. -/
@[ext]
structure IBBDState {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene) where
  /-- Accumulated minimal controls `D` discovered in prior iterations. -/
  prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)
  /-- Feasible control region cut out by the accumulated Benders cuts `V`. -/
  cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)

section RemainingCandidates

variable {Gene : Type*} [DecidableEq Gene]

/-- Size-independent remaining candidate predicate: `d` is a valid control satisfying all
minimality cuts from `s.prevControls` and lying in `s.cuts`. -/
def IsRemainingCandidate (N : CNFBooleanNetwork Gene) (s : IBBDState N)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : Prop :=
  IsControl d ∧
    (∀ dHat ∈ s.prevControls,
      1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k)) ∧ d ∈ s.cuts

lemma isRemainingCandidate_def (N : CNFBooleanNetwork Gene) (s : IBBDState N)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    IsRemainingCandidate N s d = (IsControl d ∧ (∀ dHat ∈ s.prevControls,
      1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k)) ∧ d ∈ s.cuts) := rfl

@[simp, grind =]
lemma isRemainingCandidate_iff {N : CNFBooleanNetwork Gene} {s : IBBDState N}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} :
    IsRemainingCandidate N s d ↔ IsControl d ∧ (∀ dHat ∈ s.prevControls,
      1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k)) ∧ d ∈ s.cuts :=
  Iff.rfl

lemma isMasterFeasible_iff_isRemainingCandidate {N : CNFBooleanNetwork Gene} {targetSize : ℕ}
    {s : IBBDState N} {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} :
    IsMasterFeasible N targetSize s.prevControls s.cuts d ↔
      IsRemainingCandidate N s d ∧ controlSize d = (targetSize : ℝ) := by
  rw [isMasterFeasible_iff, isRemainingCandidate_iff]; tauto

/-- The set of remaining candidate controls in any `IBBDState` is finite. -/
theorem finite_isRemainingCandidate (N : CNFBooleanNetwork Gene) (s : IBBDState N) :
    {d | IsRemainingCandidate N s d}.Finite := finite_isControl.subset fun _ hd ↦ hd.1

/-- Every `IBBDState` has at most `3 ^ N.ctrl.card` remaining candidate controls. -/
theorem ncard_isRemainingCandidate_le (N : CNFBooleanNetwork Gene) (s : IBBDState N) :
    {d | IsRemainingCandidate N s d}.ncard ≤ 3 ^ N.ctrl.card := by
  have hsub : {d | IsRemainingCandidate N s d} ⊆ {d | IsControl d} := fun _ hd ↦ hd.1
  have hle := (Set.ncard_le_ncard hsub finite_isControl).trans
    (ncard_isControl_le (Ctrl := {j : Gene // j ∈ N.ctrl}))
  rwa [Fintype.card_coe] at hle

end RemainingCandidates

section StepAndInvariants

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Single iteration relation of the inner `while` loop of the enumerative IBBD algorithm at
horizon `Tmax`, trap-space cut toggle `useTScut`, and target control size `targetSize`. -/
def IBBDStep (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) (targetSize : ℕ)
    (s₁ s₂ : IBBDState N) : Prop :=
  ∃ d, IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d ∧
    ((useTScut = true ∧ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv ∧
        s₂ = ⟨s₁.prevControls, s₁.cuts ∩ {d' | 1 ≤ trapSpaceCutLHS N sv.u sv.h d'}⟩) ∨
      ((useTScut = false ∨ ¬ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv) ∧
        ((∃ (T₀ : Fin Tmax) (sol₀ : LLPVars N Tmax), IsSubproblemOptimal N Tmax d T₀ sol₀ ∧
            sol₀.p = 0 ∧ (∀ T < T₀, ¬ ∃ sol, IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0) ∧
            s₂ = ⟨s₁.prevControls,
              s₁.cuts ∩ {d' | 1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T₀.isLt) sol₀ d'}⟩) ∨
          ((¬ ∃ (T : Fin Tmax) (sol : LLPVars N Tmax),
              IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0) ∧
            (((∀ T : Fin Tmax, ¬ ∃ sol, IsSubproblemFeasible N Tmax d T sol) ∧
                s₂ = ⟨s₁.prevControls, s₁.cuts ∩ {d' | 1 ≤ noGoodCutLHS d d'}⟩) ∨
              ((∃ (T : Fin Tmax) (sol : LLPVars N Tmax), IsSubproblemFeasible N Tmax d T sol) ∧
                s₂ = ⟨insert d s₁.prevControls, s₁.cuts⟩))))))

lemma ibbdStep_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) (targetSize : ℕ)
    (s₁ s₂ : IBBDState N) :
    IBBDStep N Tmax useTScut targetSize s₁ s₂ =
      ∃ d, IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d ∧
        ((useTScut = true ∧ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv ∧
            s₂ = ⟨s₁.prevControls, s₁.cuts ∩ {d' | 1 ≤ trapSpaceCutLHS N sv.u sv.h d'}⟩) ∨
          ((useTScut = false ∨ ¬ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv) ∧
            ((∃ (T₀ : Fin Tmax) (sol₀ : LLPVars N Tmax), IsSubproblemOptimal N Tmax d T₀ sol₀ ∧
                sol₀.p = 0 ∧ (∀ T < T₀, ¬ ∃ sol, IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0) ∧
                s₂ = ⟨s₁.prevControls,
                  s₁.cuts ∩ {d' | 1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T₀.isLt) sol₀ d'}⟩) ∨
              ((¬ ∃ (T : Fin Tmax) (sol : LLPVars N Tmax),
                  IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0) ∧
                (((∀ T : Fin Tmax, ¬ ∃ sol, IsSubproblemFeasible N Tmax d T sol) ∧
                    s₂ = ⟨s₁.prevControls, s₁.cuts ∩ {d' | 1 ≤ noGoodCutLHS d d'}⟩) ∨
                  ((∃ (T : Fin Tmax) (sol : LLPVars N Tmax), IsSubproblemFeasible N Tmax d T sol) ∧
                    s₂ = ⟨insert d s₁.prevControls, s₁.cuts⟩)))))) := rfl

@[simp, grind =]
lemma ibbdStep_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {useTScut : Bool}
    {targetSize : ℕ} {s₁ s₂ : IBBDState N} :
    IBBDStep N Tmax useTScut targetSize s₁ s₂ ↔
      ∃ d, IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d ∧
        ((useTScut = true ∧ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv ∧
            s₂ = ⟨s₁.prevControls, s₁.cuts ∩ {d' | 1 ≤ trapSpaceCutLHS N sv.u sv.h d'}⟩) ∨
          ((useTScut = false ∨ ¬ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv) ∧
            ((∃ (T₀ : Fin Tmax) (sol₀ : LLPVars N Tmax), IsSubproblemOptimal N Tmax d T₀ sol₀ ∧
                sol₀.p = 0 ∧ (∀ T < T₀, ¬ ∃ sol, IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0) ∧
                s₂ = ⟨s₁.prevControls,
                  s₁.cuts ∩ {d' | 1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T₀.isLt) sol₀ d'}⟩) ∨
              ((¬ ∃ (T : Fin Tmax) (sol : LLPVars N Tmax),
                  IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0) ∧
                (((∀ T : Fin Tmax, ¬ ∃ sol, IsSubproblemFeasible N Tmax d T sol) ∧
                    s₂ = ⟨s₁.prevControls, s₁.cuts ∩ {d' | 1 ≤ noGoodCutLHS d d'}⟩) ∨
                  ((∃ (T : Fin Tmax) (sol : LLPVars N Tmax), IsSubproblemFeasible N Tmax d T sol) ∧
                    s₂ = ⟨insert d s₁.prevControls, s₁.cuts⟩)))))) := Iff.rfl

/-- Canonical next-state transition of the enumerative IBBD inner loop from state `s` given
nonemptiness `hex` of the master feasible set. -/
noncomputable def ibbdStepState (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool)
    (targetSize : ℕ) (s : IBBDState N)
    (hex : ∃ d, IsMasterFeasible N targetSize s.prevControls s.cuts d) : IBBDState N := by
  classical
  let d := Classical.choose hex
  exact if hTS : useTScut = true ∧ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv then
    ⟨s.prevControls, s.cuts ∩ {d' | 1 ≤ trapSpaceCutLHS N (Classical.choose hTS.2).u
      (Classical.choose hTS.2).h d'}⟩
  else if hAT : ∃ n : ℕ, ∃ (hn : n < Tmax) (sol : LLPVars N Tmax),
      IsSubproblemOptimal N Tmax d ⟨n, hn⟩ sol ∧ sol.p = 0 then
    ⟨s.prevControls, s.cuts ∩ {d' | 1 ≤ attractorCutLHS
      (Nat.zero_lt_of_lt (Classical.choose (Nat.find_spec hAT)))
      (Classical.choose (Classical.choose_spec (Nat.find_spec hAT))) d'}⟩
  else if ∀ T : Fin Tmax, ¬ ∃ sol : LLPVars N Tmax, IsSubproblemFeasible N Tmax d T sol then
    ⟨s.prevControls, s.cuts ∩ {d' | 1 ≤ noGoodCutLHS d d'}⟩
  else ⟨insert d s.prevControls, s.cuts⟩

lemma ibbdStep_ibbdStepState (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool)
    (targetSize : ℕ) (s : IBBDState N)
    (hex : ∃ d, IsMasterFeasible N targetSize s.prevControls s.cuts d) :
    IBBDStep N Tmax useTScut targetSize s (ibbdStepState N Tmax useTScut targetSize s hex) := by
  classical
  let d := Classical.choose hex
  have hNotTS_of : ¬ (useTScut = true ∧ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv) →
      useTScut = false ∨ ¬ ∃ sv : SubspaceVars N, IsSubspaceFeasible N d sv := fun h ↦ by
    cases useTScut; exacts [Or.inl rfl, Or.inr fun hexSV ↦ h ⟨rfl, hexSV⟩]
  refine ⟨d, Classical.choose_spec hex, ?_⟩; dsimp only [ibbdStepState, d]
  split_ifs with hTS hAT hNG
  · exact Or.inl ⟨hTS.1, Classical.choose hTS.2, Classical.choose_spec hTS.2, rfl⟩
  · have hspec₀ := Classical.choose_spec (Classical.choose_spec (Nat.find_spec hAT))
    exact Or.inr ⟨hNotTS_of hTS, Or.inl ⟨⟨Nat.find hAT, Classical.choose (Nat.find_spec hAT)⟩,
      Classical.choose (Classical.choose_spec (Nat.find_spec hAT)), hspec₀.1, hspec₀.2,
      fun T hlt ⟨sol, hopt, hp0⟩ ↦ Nat.find_min hAT (Fin.lt_def.mp hlt) ⟨T.isLt, sol, hopt, hp0⟩,
      rfl⟩⟩
  · exact Or.inr ⟨hNotTS_of hTS, Or.inr
      ⟨fun ⟨T, sol, hopt, hp0⟩ ↦ hAT ⟨T.val, T.isLt, sol, hopt, hp0⟩, Or.inl ⟨hNG, rfl⟩⟩⟩
  · push Not at hNG
    exact Or.inr ⟨hNotTS_of hTS, Or.inr
      ⟨fun ⟨T, sol, hopt, hp0⟩ ↦ hAT ⟨T.val, T.isLt, sol, hopt, hp0⟩, Or.inr ⟨hNG, rfl⟩⟩⟩

/-- Progress equivalence: an `IBBDStep` transition from `s₁` exists if and only if the master
problem `M(targetSize, s₁.prevControls, s₁.cuts)` admits a feasible control. -/
theorem exists_ibbdStep_iff_exists_isMasterFeasible {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {useTScut : Bool} {targetSize : ℕ} {s₁ : IBBDState N} :
    (∃ s₂, IBBDStep N Tmax useTScut targetSize s₁ s₂) ↔
      ∃ d, IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d :=
  ⟨fun ⟨_, d, hd, _⟩ ↦ ⟨d, hd⟩, fun hex ↦ ⟨ibbdStepState N Tmax useTScut targetSize s₁ hex,
    ibbdStep_ibbdStepState N Tmax useTScut targetSize s₁ hex⟩⟩

private lemma ibbdStep_candidate_eliminated {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {useTScut : Bool} {targetSize : ℕ} {s₁ s₂ : IBBDState N}
    (hstep : IBBDStep N Tmax useTScut targetSize s₁ s₂) :
    s₁.prevControls ⊆ s₂.prevControls ∧ s₂.cuts ⊆ s₁.cuts ∧
      ∃ d, IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d ∧
        ¬ IsRemainingCandidate N s₂ d := by
  obtain ⟨d, hd, ⟨_, sv, hsv, rfl⟩ | ⟨_, ⟨T₀, sol₀, hopt₀, _, _, rfl⟩ |
    ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩⟩ := hstep
  · exact ⟨Set.Subset.rfl, Set.inter_subset_left, d, hd, fun hrem ↦
      not_one_le_trapSpaceCutLHS_of_isSubspaceFeasible hd.isControl.1 hsv hrem.2.2.2⟩
  · exact ⟨Set.Subset.rfl, Set.inter_subset_left, d, hd, fun hrem ↦
      attractorCut_cuts_inducing_controls hd.isControl hopt₀ hrem.2.2.2⟩
  · exact ⟨Set.Subset.rfl, Set.inter_subset_left, d, hd, fun hrem ↦
      not_one_le_noGoodCutLHS_self hd.isControl.1 hrem.2.2.2⟩
  · exact ⟨Set.subset_insert d _, Set.Subset.rfl, d, hd, fun hrem ↦
      (one_le_minimalityCut_iff_not_isSubcontrol hd.isControl.1 hd.isControl.1).mp
        (hrem.2.1 d (Set.mem_insert d _)) (isSubcontrol_refl d)⟩

/-- Every `IBBDStep` strictly shrinks the size-independent set of remaining candidate controls. -/
theorem ibbdStep_remainingCandidates_ssubset {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {useTScut : Bool} {targetSize : ℕ} {s₁ s₂ : IBBDState N}
    (hstep : IBBDStep N Tmax useTScut targetSize s₁ s₂) :
    {d | IsRemainingCandidate N s₂ d} ⊂ {d | IsRemainingCandidate N s₁ d} := by
  obtain ⟨hprev, hcuts, d, hd, hnot⟩ := ibbdStep_candidate_eliminated hstep
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨fun d' hd' ↦ ⟨hd'.1, fun dHat hdHat ↦ hd'.2.1 dHat (hprev hdHat), hcuts hd'.2.2⟩,
      fun heq ↦ ?_⟩
  have hd_rem : d ∈ {d' | IsRemainingCandidate N s₁ d'} :=
    (isMasterFeasible_iff_isRemainingCandidate.mp hd).1
  rw [← heq] at hd_rem; exact hnot hd_rem

/-- Every `IBBDStep` strictly shrinks the master-feasible set at `targetSize`. -/
theorem ibbdStep_masterFeasible_ssubset {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {useTScut : Bool} {targetSize : ℕ} {s₁ s₂ : IBBDState N}
    (hstep : IBBDStep N Tmax useTScut targetSize s₁ s₂) :
    {d | IsMasterFeasible N targetSize s₂.prevControls s₂.cuts d} ⊂
      {d | IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d} := by
  obtain ⟨hprev, hcuts, d, hd, hnot⟩ := ibbdStep_candidate_eliminated hstep
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun d' hd' ↦ hd'.mono hprev hcuts, fun heq ↦ ?_⟩
  have hd_mem : d ∈ {d' | IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d'} := hd
  rw [← heq] at hd_mem; exact hnot (isMasterFeasible_iff_isRemainingCandidate.mp hd_mem).1

/-- Every `IBBDStep` strictly decreases the cardinality of the master-feasible set at `targetSize`.
-/
theorem ibbdStep_ncard_lt {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {useTScut : Bool} {targetSize : ℕ} {s₁ s₂ : IBBDState N}
    (hstep : IBBDStep N Tmax useTScut targetSize s₁ s₂) :
    {d | IsMasterFeasible N targetSize s₂.prevControls s₂.cuts d}.ncard <
      {d | IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d}.ncard :=
  Set.ncard_lt_ncard (ibbdStep_masterFeasible_ssubset hstep)
    (finite_isMasterFeasible N targetSize s₁.prevControls s₁.cuts)

private lemma isULPFeasible_of_accept_branch {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    {s₁ : IBBDState N} {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    (hd : IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d)
    (hNoZeroOpt : ¬ ∃ (T : Fin Tmax) (sol : LLPVars N Tmax),
      IsSubproblemOptimal N Tmax d T sol ∧ sol.p = 0)
    (hSomeFeas : ∃ (T : Fin Tmax) (sol : LLPVars N Tmax), IsSubproblemFeasible N Tmax d T sol) :
    0 < Tmax ∧ IsULPFeasible N Tmax targetSize s₁.prevControls d 1 := by
  obtain ⟨T, sol, hsub⟩ := hSomeFeas
  have hall_one : ∀ sol' : LLPVars N Tmax, IsLLPFeasible N Tmax d sol' → sol'.p = 1 := by
    intro sol' hfeas'; by_contra hne1
    have hp0 : sol'.p = 0 := hfeas'.isBinary.p.eq_zero_of_ne_one hne1
    obtain ⟨T', hsub'⟩ := (isLLPFeasible_iff_exists_isSubproblemFeasible N Tmax d sol').mp hfeas'
    exact hNoZeroOpt ⟨T', sol',
      ⟨hsub', fun sol'' hsub'' ↦ hp0 ▸ (isSubproblemFeasible_iff.mp hsub'').1.isBinary.p.nonneg⟩,
      hp0⟩
  have hllp : IsLLPFeasible N Tmax d sol := (isSubproblemFeasible_iff.mp hsub).1
  have hp1 : sol.p = 1 := hall_one sol hllp
  exact ⟨Nat.zero_lt_of_lt T.isLt, isULPFeasible_iff.mpr
    ⟨hd.isControl, Optimization.isBinary_one, hd.controlSize_eq,
      fun dHat hdHat ↦ hd.minimality_cut hdHat, rfl, sol,
      ⟨hllp, fun sol' hfeas' ↦ by rw [hp1, hall_one sol' hfeas']⟩, hp1⟩⟩

/-- Loop invariant for the inner `while` loop at `targetSize`: every control in `s.prevControls` is
ULP-minimal of size `≤ targetSize`, every ULP-minimal control of size `< targetSize` already lies
in `s.prevControls`, and `s.cuts` is a ULP Benders feasibility cut. -/
def IBBDLoopInvariant (N : CNFBooleanNetwork Gene) (Tmax targetSize : ℕ)
    (s : IBBDState N) : Prop :=
  (∀ d ∈ s.prevControls, IsULPMinimalControl N Tmax d ∧ controlSize d ≤ (targetSize : ℝ)) ∧
    (∀ d, IsULPMinimalControl N Tmax d → controlSize d < (targetSize : ℝ) →
      d ∈ s.prevControls) ∧ IsULPBendersCut N Tmax s.cuts

lemma ibbdLoopInvariant_def (N : CNFBooleanNetwork Gene) (Tmax targetSize : ℕ)
    (s : IBBDState N) :
    IBBDLoopInvariant N Tmax targetSize s =
      ((∀ d ∈ s.prevControls, IsULPMinimalControl N Tmax d ∧ controlSize d ≤ (targetSize : ℝ)) ∧
        (∀ d, IsULPMinimalControl N Tmax d → controlSize d < (targetSize : ℝ) →
          d ∈ s.prevControls) ∧ IsULPBendersCut N Tmax s.cuts) := rfl

@[simp, grind =]
lemma ibbdLoopInvariant_iff {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    {s : IBBDState N} :
    IBBDLoopInvariant N Tmax targetSize s ↔
      (∀ d ∈ s.prevControls, IsULPMinimalControl N Tmax d ∧ controlSize d ≤ (targetSize : ℝ)) ∧
        (∀ d, IsULPMinimalControl N Tmax d → controlSize d < (targetSize : ℝ) →
          d ∈ s.prevControls) ∧ IsULPBendersCut N Tmax s.cuts := Iff.rfl

private lemma ibbdStep_preserves_invariant {N : CNFBooleanNetwork Gene}
    {Tmax targetSize : ℕ} {useTScut : Bool}
    (hTSValid : useTScut = true → 0 < Tmax ∧ IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    {s₁ s₂ : IBBDState N} (hinv : IBBDLoopInvariant N Tmax targetSize s₁)
    (hstep : IBBDStep N Tmax useTScut targetSize s₁ s₂) :
    IBBDLoopInvariant N Tmax targetSize s₂ := by
  obtain ⟨hprevSub, hprevLt, hcuts⟩ := hinv
  obtain ⟨d, hd, ⟨huse, sv, hsv, rfl⟩ | ⟨_, ⟨T₀, sol₀, hopt₀, hp0, _, rfl⟩ |
    ⟨hNoZero, ⟨hInfeas, rfl⟩ | ⟨hSome, rfl⟩⟩⟩⟩ := hstep
  · obtain ⟨hTmax, hLarge⟩ := hTSValid huse
    exact ⟨hprevSub, hprevLt, hcuts.inter (trapSpaceCut_isULPBendersCut hTmax hLarge hsv)⟩
  · exact ⟨hprevSub, hprevLt, hcuts.inter (attractorCut_isULPBendersCut hd.isControl hopt₀ hp0)⟩
  · exact ⟨hprevSub, hprevLt, hcuts.inter (noGoodCut_valid_ulp hd.isControl hInfeas).1⟩
  · obtain ⟨hTmax, hulp⟩ := isULPFeasible_of_accept_branch hd hNoZero hSome
    have hdNotMem : d ∉ s₁.prevControls := fun hmem ↦
      (one_le_minimalityCut_iff_not_isSubcontrol hd.isControl.1 hd.isControl.1).mp
        (hd.minimality_cut hmem) (isSubcontrol_refl d)
    have hdMin := (isULPFeasible_iff_isULPMinimalControl hTmax targetSize
      (fun d' hd' ↦ (hprevSub d' hd').1) hprevLt hdNotMem).mp ⟨1, hulp⟩
    refine ⟨fun d' hd' ↦ ?_, fun d' hd' hlt ↦ Set.mem_insert_of_mem d (hprevLt d' hd' hlt), hcuts⟩
    rcases Set.mem_insert_iff.mp hd' with rfl | hmem
    exacts [⟨hdMin.1, hdMin.2.le⟩, hprevSub d' hmem]

/-- Invariant preservation for `useTScut = false`: every `IBBDStep N Tmax false targetSize`
preserves `IBBDLoopInvariant N Tmax targetSize`. -/
theorem ibbdStep_preserves_invariant_false {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    {s₁ s₂ : IBBDState N} (hinv : IBBDLoopInvariant N Tmax targetSize s₁)
    (hstep : IBBDStep N Tmax false targetSize s₁ s₂) :
    IBBDLoopInvariant N Tmax targetSize s₂ :=
  ibbdStep_preserves_invariant (fun h ↦ Bool.noConfusion h) hinv hstep

/-- Invariant preservation for `useTScut = true`: when `0 < Tmax` is sufficiently large, every
`IBBDStep N Tmax true targetSize` preserves `IBBDLoopInvariant N Tmax targetSize`. -/
theorem ibbdStep_preserves_invariant_true {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    (hTmax : 0 < Tmax) (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    {s₁ s₂ : IBBDState N} (hinv : IBBDLoopInvariant N Tmax targetSize s₁)
    (hstep : IBBDStep N Tmax true targetSize s₁ s₂) :
    IBBDLoopInvariant N Tmax targetSize s₂ :=
  ibbdStep_preserves_invariant (fun _ ↦ ⟨hTmax, hLarge⟩) hinv hstep

/-- `sacpMinimalControls`-level invariant preservation for `useTScut = true` when `0 < Tmax` is
sufficiently large and every valid control induces an attractor of period at most `Tmax`. -/
theorem ibbdStep_preserves_sacpInvariant_true {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    (hTmax : 0 < Tmax) (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    (hAll : ∀ d, IsControl d → HasAttractorWithin N Tmax d) {s₁ s₂ : IBBDState N}
    (hprevSub : ∀ d ∈ s₁.prevControls,
      d ∈ sacpMinimalControls N.toBooleanNetwork Tmax ∧ controlSize d ≤ (targetSize : ℝ))
    (hprevLt : ∀ d ∈ sacpMinimalControls N.toBooleanNetwork Tmax,
      controlSize d < (targetSize : ℝ) → d ∈ s₁.prevControls)
    (hcuts : IsULPBendersCut N Tmax s₁.cuts) (hstep : IBBDStep N Tmax true targetSize s₁ s₂) :
    (∀ d ∈ s₂.prevControls,
        d ∈ sacpMinimalControls N.toBooleanNetwork Tmax ∧ controlSize d ≤ (targetSize : ℝ)) ∧
      (∀ d ∈ sacpMinimalControls N.toBooleanNetwork Tmax,
        controlSize d < (targetSize : ℝ) → d ∈ s₂.prevControls) ∧
      IsULPBendersCut N Tmax s₂.cuts := by
  have hiff := isULPMinimalControl_iff_isMinimalControl_of_forall_hasAttractorWithin hAll
  have hinv₁ : IBBDLoopInvariant N Tmax targetSize s₁ :=
    ⟨fun d hd ↦ ⟨(hiff d).mpr
        (mem_sacpMinimalControls_iff (bn := N.toBooleanNetwork) (d := d) |>.mp (hprevSub d hd).1),
        (hprevSub d hd).2⟩,
      fun d hd hlt ↦ hprevLt d
        (mem_sacpMinimalControls_iff (bn := N.toBooleanNetwork) (d := d) |>.mpr ((hiff d).mp hd))
        hlt, hcuts⟩
  obtain ⟨hSub₂, hLt₂, hCuts₂⟩ := ibbdStep_preserves_invariant_true hTmax hLarge hinv₁ hstep
  exact ⟨fun d hd ↦ ⟨mem_sacpMinimalControls_iff (bn := N.toBooleanNetwork) (d := d) |>.mpr
      ((hiff d).mp (hSub₂ d hd).1), (hSub₂ d hd).2⟩,
    fun d hd hlt ↦ hLt₂ d ((hiff d).mpr
      (mem_sacpMinimalControls_iff (bn := N.toBooleanNetwork) (d := d) |>.mp hd)) hlt, hCuts₂⟩

/-- General finite cutting-plane termination for any `IBBDStep` trace proved via
`Optimization.cuttingPlane_finite_termination`: at most `3 ^ N.ctrl.card` steps are non-terminal
and termination occurs at some `K ≤ 3 ^ N.ctrl.card`. -/
theorem ibbd_step_trace_finite_termination {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {useTScut : Bool} (s : ℕ → IBBDState N) (targetSizes : ℕ → ℕ) (done : ℕ → Prop)
    (hStep : ∀ t, ¬ done t → IBBDStep N Tmax useTScut (targetSizes t) (s t) (s (t + 1)))
    (hHold : ∀ t, done t →
      {d | IsRemainingCandidate N (s (t + 1)) d} ⊆ {d | IsRemainingCandidate N (s t) d}) :
    let nonterm : Set ℕ := {t | ¬ done t}
    nonterm.Finite ∧ nonterm.ncard ≤ 3 ^ N.ctrl.card ∧
      nonterm.ncard ≤ (N.ctrl.card + 1) * 3 ^ N.ctrl.card ∧ ∃ K ≤ 3 ^ N.ctrl.card, done K := by
  classical
  intro nonterm
  have hRemMono : ∀ a b, a ≤ b →
      {d | IsRemainingCandidate N (s b) d} ⊆ {d | IsRemainingCandidate N (s a) d} := by
    intro a b hab; induction hab with
    | refl => exact Set.Subset.rfl
    | @step m _ ih =>
      by_cases hm : done m
      · exact (hHold m hm).trans ih
      · exact (ibbdStep_remainingCandidates_ssubset (hStep m hm)).subset.trans ih
  let cand : ℕ → {j : Gene // j ∈ N.ctrl} → Bool → ℝ := fun t ↦
    if ht : ¬ done t then Classical.choose (ibbdStep_candidate_eliminated (hStep t ht)).2.2
    else zeroControl
  have hcandSpec : ∀ t (ht : ¬ done t),
      IsMasterFeasible N (targetSizes t) (s t).prevControls (s t).cuts (cand t) ∧
        ¬ IsRemainingCandidate N (s (t + 1)) (cand t) := fun t ht ↦ by
    simp only [cand, ht]
    exact Classical.choose_spec (ibbdStep_candidate_eliminated (hStep t ht)).2.2
  let eval : ({j : Gene // j ∈ N.ctrl} → Bool → ℝ) →
      ({j : Gene // j ∈ N.ctrl} → Bool → ℝ) → ℝ := fun c x ↦ if x = c then 1 else 0
  let θ : ℕ → ℝ := fun t ↦ if done t then 1 else 0
  have hCP := Optimization.cuttingPlane_finite_termination (C := {d | IsControl d}) finite_isControl
    eval cand θ cand done
    (fun t₁ t₂ hlt ht₁ ↦ by
      by_cases ht₂ : done t₂
      · simp only [eval, θ, ht₂, ↓reduceIte]; split_ifs <;> norm_num
      · have hmem₂ := (isMasterFeasible_iff_isRemainingCandidate.mp (hcandSpec t₂ ht₂).1).1
        have hne : cand t₂ ≠ cand t₁ := fun heq ↦ (hcandSpec t₁ ht₁).2
          (heq ▸ hRemMono (t₁ + 1) t₂ (Nat.succ_le_of_lt hlt) hmem₂)
        simp only [eval, θ, hne, ht₂, ↓reduceIte, le_rfl])
    (fun t ht ↦ ⟨(hcandSpec t ht).1.isControl, by simp only [eval, θ, ht, ↓reduceIte, zero_lt_one]⟩)
  rcases hCP with ⟨_, hFin, hLePool, K, hKPool, hDoneK⟩
  have hPoolCard : {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ | IsControl d}.ncard ≤
      3 ^ N.ctrl.card := by
    have hle := ncard_isControl_le (Ctrl := {j : Gene // j ∈ N.ctrl}); rwa [Fintype.card_coe] at hle
  have hBound : nonterm.ncard ≤ 3 ^ N.ctrl.card := hLePool.trans hPoolCard
  exact ⟨hFin, hBound, hBound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    K, hKPool.trans hPoolCard, hDoneK⟩

end StepAndInvariants

end IBBDStepRelation

end Papers.arxiv_2604_01018
