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

public import Papers.arxiv_2604_01018.IBBDStep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Executable Enumerative IBBD Algorithm and Finite-Horizon Discrepancy (`arXiv:2604.01018`)

Formalizes the executable enumerative infeasibility-based Benders decomposition (IBBD) algorithm
(`ibbdWhile`, `ibbdOuterLoop`, `runIBBD`), total iteration bounds, exact ULP-minimal and
sufficiently-large-`Tmax` completeness theorems from Section 3.3 of Kyungduk Moon, Kangbok Lee,
and Loïc Paulevé, *A Bilevel Integer Programming Approach for the Synchronous Attractor Control
Problem* (`ijoc_main.tex`, `arXiv:2604.01018`), together with
non-vacuity witnesses on `toyTwoGeneCNF` and an explicit 3-gene finite-horizon counterexample
(`discrepancyCNF` at `Tmax = 2`) showing why `runIBBD` returns `IsULPMinimalControl` rather than
`sacpMinimalControls` when some control admits only attractors of length `> Tmax`.

## Main declarations

- **Executable IBBD algorithm and step bounds**: `ibbdWhile`, `ibbdWhile_terminates_le`,
  `ibbdOuterLoop`, `runIBBD`, `runIBBD_total_steps_le`.
- **Exact completeness**: `runIBBD_false_correct`,
  `runIBBD_true_eq_isULPMinimalControl_of_isSufficientlyLarge`,
  `runIBBD_true_correct_of_isSufficientlyLarge`, `runIBBD_false_eq_sacpInf_of_two_pow_le`,
  `runIBBD_true_eq_sacpInf_of_two_pow_le`.
- **Witnesses and finite-horizon discrepancy**: `runIBBD_toyTwoGeneCNF_two_false`,
  `runIBBD_toyTwoGeneCNF_two_true`, `discrepancyCNF`, `discrepancyFixZeroTrue`,
  `sacpMinimalControls_discrepancyCNF_two_ne_runIBBD_false`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3.3 (`\label{subsec:benders-algorithm}`,
  lines 1392–1448): `ibbdWhile`, `ibbdWhile_terminates_le`, `ibbdOuterLoop`, `runIBBD`,
  `runIBBD_total_steps_le`, `runIBBD_false_correct`, `runIBBD_true_correct_of_isSufficientlyLarge`,
  `runIBBD_false_eq_sacpInf_of_two_pow_le`, `runIBBD_true_eq_sacpInf_of_two_pow_le`.

## Formalization Notes

Section 3.3 (`\label{alg:benders-algorithm}`, line 1445) states that for `useTScut = false`,
Algorithm 1 "exactly solves `SACP(Tmax)`". However, under `SACP(Tmax)` (Section 1.2, lines 715–719:
attractors longer than `Tmax` are discarded), a control whose attractors all have period `> Tmax`
is vacuously `SACP(Tmax)`-feasible, whereas `ULP` coupling (`\label{eq:ulp-llp-opt}`, lines
1030–1031) and the no-good cut (`\label{eq:no-good-cut}`, lines 1424–1427) exclude such controls
without inserting them into `prevControls`. Thus `runIBBD N Tmax false` computes
`{d | IsULPMinimalControl N Tmax d}` (`runIBBD_false_correct`) rather than
`sacpMinimalControls N.toBooleanNetwork Tmax`
(`sacpMinimalControls_discrepancyCNF_two_ne_runIBBD_false`), coinciding whenever
`∀ d, IsControl d → HasAttractorWithin N Tmax d` (for example, `2 ^ Fintype.card Gene ≤ Tmax`).
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Executable Enumerative IBBD Algorithm and Exact Completeness -/

section ExecutableAlgorithm

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Inner `while` loop of the enumerative IBBD algorithm, repeatedly selecting a master-feasible
candidate control and updating `(prevControls, cuts)` until the master feasible set is empty. -/
noncomputable def ibbdWhile (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool)
    (targetSize : ℕ) (s : IBBDState N) : IBBDState N :=
  @dite (IBBDState N) (∃ d, IsMasterFeasible N targetSize s.prevControls s.cuts d)
    (Classical.propDecidable _)
    (fun hex ↦
      ibbdWhile N Tmax useTScut targetSize (ibbdStepState N Tmax useTScut targetSize s hex))
    (fun _ ↦ s)
termination_by {d | IsMasterFeasible N targetSize s.prevControls s.cuts d}.ncard
decreasing_by
  exact ibbdStep_ncard_lt (ibbdStep_ibbdStepState N Tmax useTScut targetSize s hex)

lemma ibbdWhile_of_not_exists {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {useTScut : Bool}
    {targetSize : ℕ} {s : IBBDState N}
    (hno : ¬ ∃ d, IsMasterFeasible N targetSize s.prevControls s.cuts d) :
    ibbdWhile N Tmax useTScut targetSize s = s := by rw [ibbdWhile]; simp only [hno, ↓reduceDIte]

lemma ibbdWhile_step {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {useTScut : Bool}
    {targetSize : ℕ} {s : IBBDState N}
    (hex : ∃ d, IsMasterFeasible N targetSize s.prevControls s.cuts d) :
    ibbdWhile N Tmax useTScut targetSize s =
      ibbdWhile N Tmax useTScut targetSize (ibbdStepState N Tmax useTScut targetSize s hex) := by
  rw [ibbdWhile]; simp only [hex, ↓reduceDIte]

/-- Strong induction principle and finite step-count witness for `ibbdWhile`. -/
theorem ibbdWhile_terminates_le (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool)
    (targetSize : ℕ) {P : IBBDState N → Prop}
    (hP : ∀ s₁ s₂, P s₁ → IBBDStep N Tmax useTScut targetSize s₁ s₂ → P s₂)
    (s : IBBDState N) (hs : P s) :
    let sEnd := ibbdWhile N Tmax useTScut targetSize s
    P sEnd ∧ (¬ ∃ d, IsMasterFeasible N targetSize sEnd.prevControls sEnd.cuts d) ∧
      {d | IsRemainingCandidate N sEnd d} ⊆ {d | IsRemainingCandidate N s d} ∧
      ∃ (K : ℕ) (seq : ℕ → IBBDState N),
        K ≤ {d | IsMasterFeasible N targetSize s.prevControls s.cuts d}.ncard ∧
        K ≤ 3 ^ N.ctrl.card ∧
        K ≤ {d | IsRemainingCandidate N s d}.ncard - {d | IsRemainingCandidate N sEnd d}.ncard ∧
        seq 0 = s ∧ seq K = sEnd ∧
        ∀ i < K, IBBDStep N Tmax useTScut targetSize (seq i) (seq (i + 1)) := by
  suffices hmain : ∀ n (s₀ : IBBDState N),
      {d | IsMasterFeasible N targetSize s₀.prevControls s₀.cuts d}.ncard = n → P s₀ →
      let sEnd := ibbdWhile N Tmax useTScut targetSize s₀
      P sEnd ∧ (¬ ∃ d, IsMasterFeasible N targetSize sEnd.prevControls sEnd.cuts d) ∧
        {d | IsRemainingCandidate N sEnd d} ⊆ {d | IsRemainingCandidate N s₀ d} ∧
        ∃ (K : ℕ) (seq : ℕ → IBBDState N), K ≤ n ∧
          K ≤ {d | IsRemainingCandidate N s₀ d}.ncard -
            {d | IsRemainingCandidate N sEnd d}.ncard ∧
          seq 0 = s₀ ∧ seq K = sEnd ∧
          ∀ i < K, IBBDStep N Tmax useTScut targetSize (seq i) (seq (i + 1)) by
    obtain ⟨hPs, hEmpty, hSub, K, seq, hKle, hKrem, h0, hLast, hSteps⟩ := hmain _ s rfl hs
    exact ⟨hPs, hEmpty, hSub, K, seq, hKle,
      hKle.trans (ncard_isMasterFeasible_le N targetSize s.prevControls s.cuts),
      hKrem, h0, hLast, hSteps⟩
  intro n; refine Nat.strongRecOn n fun m ih s₀ hm hPs₀ ↦ ?_
  by_cases hex : ∃ d, IsMasterFeasible N targetSize s₀.prevControls s₀.cuts d
  · let s₁ := ibbdStepState N Tmax useTScut targetSize s₀ hex
    have hstep₀ : IBBDStep N Tmax useTScut targetSize s₀ s₁ :=
      ibbdStep_ibbdStepState N Tmax useTScut targetSize s₀ hex
    have hlt_m : {d | IsMasterFeasible N targetSize s₁.prevControls s₁.cuts d}.ncard < m :=
      hm ▸ ibbdStep_ncard_lt hstep₀
    have hlt_rem : {d | IsRemainingCandidate N s₁ d}.ncard <
        {d | IsRemainingCandidate N s₀ d}.ncard :=
      Set.ncard_lt_ncard (ibbdStep_remainingCandidates_ssubset hstep₀)
        (finite_isRemainingCandidate N s₀)
    obtain ⟨hPsEnd, hEmpty, hSub₁, K', seq', hK'le, hK'rem, h0', hLast', hSteps'⟩ :=
      ih _ hlt_m s₁ rfl (hP s₀ s₁ hPs₀ hstep₀)
    have heqEnd : ibbdWhile N Tmax useTScut targetSize s₀ =
        ibbdWhile N Tmax useTScut targetSize s₁ := ibbdWhile_step hex
    have hSubEnd₁ := Set.ncard_le_ncard hSub₁ (finite_isRemainingCandidate N s₁)
    dsimp only; rw [heqEnd]
    refine ⟨hPsEnd, hEmpty, hSub₁.trans (ibbdStep_remainingCandidates_ssubset hstep₀).subset,
      K' + 1, fun | 0 => s₀ | k + 1 => seq' k, by omega, by omega, rfl, hLast', fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa only [h0'] using hstep₀
    | succ j => exact hSteps' j (Nat.lt_of_succ_lt_succ hi)
  · dsimp only; rw [ibbdWhile_of_not_exists hex]
    exact ⟨hPs₀, hex, Set.Subset.rfl, 0, fun _ ↦ s₀, Nat.zero_le m, Nat.zero_le _, rfl, rfl,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- Outer loop of the enumerative IBBD algorithm, running `ibbdWhile` sequentially across
`targetSize = 0, 1, ..., numSizes - 1` from `(∅, Set.univ)`. -/
noncomputable def ibbdOuterLoop (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) :
    ℕ → IBBDState N
  | 0 => ⟨∅, Set.univ⟩
  | m + 1 => ibbdWhile N Tmax useTScut m (ibbdOuterLoop N Tmax useTScut m)

lemma ibbdOuterLoop_zero (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) :
    ibbdOuterLoop N Tmax useTScut 0 = ⟨∅, Set.univ⟩ := rfl

@[simp, grind =]
lemma ibbdOuterLoop_succ (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) (m : ℕ) :
    ibbdOuterLoop N Tmax useTScut (m + 1) =
      ibbdWhile N Tmax useTScut m (ibbdOuterLoop N Tmax useTScut m) := rfl

/-- Enumerative IBBD algorithm: executes the outer target-size loop across `0, 1, ..., N.ctrl.card`
from `(∅, Set.univ)` and returns the set of minimal controls `prevControls`. -/
noncomputable def runIBBD (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) :
    Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ) :=
  (ibbdOuterLoop N Tmax useTScut (N.ctrl.card + 1)).prevControls

lemma runIBBD_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) :
    runIBBD N Tmax useTScut =
      (ibbdOuterLoop N Tmax useTScut (N.ctrl.card + 1)).prevControls := rfl

/-- Total master-problem step bound across all `N.ctrl.card + 1` outer target-size iterations of
`runIBBD`: each inner `while` loop takes `K t ≤ 3 ^ N.ctrl.card` steps and their sum across
`0 ≤ t ≤ N.ctrl.card` is at most `3 ^ N.ctrl.card` (hence `≤ (N.ctrl.card + 1) * 3 ^ N.ctrl.card`).
-/
theorem runIBBD_total_steps_le (N : CNFBooleanNetwork Gene) (Tmax : ℕ) (useTScut : Bool) :
    ∃ K : ℕ → ℕ,
      (∀ t ≤ N.ctrl.card, ∃ seq : ℕ → IBBDState N,
        seq 0 = ibbdOuterLoop N Tmax useTScut t ∧
        seq (K t) = ibbdOuterLoop N Tmax useTScut (t + 1) ∧
        ∀ i < K t, IBBDStep N Tmax useTScut t (seq i) (seq (i + 1))) ∧
      (∀ t ≤ N.ctrl.card, K t ≤ 3 ^ N.ctrl.card) ∧
      (∑ t ∈ Finset.range (N.ctrl.card + 1), K t) ≤ 3 ^ N.ctrl.card ∧
      (∑ t ∈ Finset.range (N.ctrl.card + 1), K t) ≤ (N.ctrl.card + 1) * 3 ^ N.ctrl.card := by
  have hrec : ∀ m, ∃ K : ℕ → ℕ,
      (∀ t < m, ∃ seq : ℕ → IBBDState N,
        seq 0 = ibbdOuterLoop N Tmax useTScut t ∧
        seq (K t) = ibbdOuterLoop N Tmax useTScut (t + 1) ∧
        ∀ i < K t, IBBDStep N Tmax useTScut t (seq i) (seq (i + 1))) ∧
      (∀ t < m, K t ≤ 3 ^ N.ctrl.card) ∧
      {d | IsRemainingCandidate N (ibbdOuterLoop N Tmax useTScut m) d} ⊆
        {d | IsRemainingCandidate N (ibbdOuterLoop N Tmax useTScut 0) d} ∧
      (∑ t ∈ Finset.range m, K t) ≤
        {d | IsRemainingCandidate N (ibbdOuterLoop N Tmax useTScut 0) d}.ncard -
          {d | IsRemainingCandidate N (ibbdOuterLoop N Tmax useTScut m) d}.ncard := by
    intro m; induction m with
    | zero =>
      exact ⟨fun _ ↦ 0, fun _ ht ↦ absurd ht (Nat.not_lt_zero _),
        fun _ ht ↦ absurd ht (Nat.not_lt_zero _), Set.Subset.rfl, by simp⟩
    | succ m ih =>
      obtain ⟨Km, hSeqM, hBoundM, hSubM, hSumM⟩ := ih
      obtain ⟨_, _, hSubStep, Km_last, seq_last, _, hKm3, hKmRem, h0, hLast, hSteps⟩ :=
        ibbdWhile_terminates_le N Tmax useTScut m (P := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
          (ibbdOuterLoop N Tmax useTScut m) trivial
      rw [← ibbdOuterLoop_succ] at hSubStep hKmRem hLast
      let K : ℕ → ℕ := fun t ↦ if t = m then Km_last else Km t
      have hCardSub1 := Set.ncard_le_ncard hSubStep (finite_isRemainingCandidate N _)
      have hCardSub0 := Set.ncard_le_ncard hSubM (finite_isRemainingCandidate N _)
      refine ⟨K, fun t ht ↦ ?_, fun t ht ↦ ?_, hSubStep.trans hSubM, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
        · simp only [K, ↓reduceIte]; exact ⟨seq_last, h0, hLast, hSteps⟩
        · simp only [K, hlt.ne, ↓reduceIte]; exact hSeqM t hlt
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
        · simp only [K, ↓reduceIte]; exact hKm3
        · simp only [K, hlt.ne, ↓reduceIte]; exact hBoundM t hlt
      · rw [Finset.sum_range_succ]
        have hEqSum : ∑ t ∈ Finset.range m, K t = ∑ t ∈ Finset.range m, Km t :=
          Finset.sum_congr rfl fun t ht ↦ by simp only [K, (Finset.mem_range.mp ht).ne, ↓reduceIte]
        have hLastK : K m = Km_last := by simp only [K, ↓reduceIte]
        rw [hEqSum, hLastK]; omega
  obtain ⟨K, hSeq, hKt, _, hSumRem⟩ := hrec (N.ctrl.card + 1)
  have hInitLe := ncard_isRemainingCandidate_le N (ibbdOuterLoop N Tmax useTScut 0)
  have hSumLe : (∑ t ∈ Finset.range (N.ctrl.card + 1), K t) ≤ 3 ^ N.ctrl.card := by omega
  exact ⟨K, fun t ht ↦ hSeq t (Nat.lt_succ_of_le ht), fun t ht ↦ hKt t (Nat.lt_succ_of_le ht),
    hSumLe, hSumLe.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

private lemma ibbdWhile_completes_targetSize {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) {useTScut : Bool} (targetSize : ℕ)
    (hStepInv : ∀ s₁ s₂, IBBDLoopInvariant N Tmax targetSize s₁ →
      IBBDStep N Tmax useTScut targetSize s₁ s₂ → IBBDLoopInvariant N Tmax targetSize s₂)
    {s : IBBDState N} (hs : IBBDLoopInvariant N Tmax targetSize s) :
    let sEnd := ibbdWhile N Tmax useTScut targetSize s
    sEnd.prevControls =
        {d | IsULPMinimalControl N Tmax d ∧ controlSize d < ((targetSize + 1 : ℕ) : ℝ)} ∧
      IsULPBendersCut N Tmax sEnd.cuts := by
  obtain ⟨⟨hSubEnd, hLtEnd, hCutsEnd⟩, hEmpty, _⟩ :=
    ibbdWhile_terminates_le N Tmax useTScut targetSize hStepInv s hs
  refine ⟨Set.ext fun d ↦ ⟨fun hd ↦ ⟨(hSubEnd d hd).1,
      (controlSize_lt_succ_iff_le_of_isControl (hSubEnd d hd).1.isControl targetSize).mpr
        (hSubEnd d hd).2⟩, fun ⟨hdMin, hlt⟩ ↦ ?_⟩, hCutsEnd⟩
  rcases lt_or_eq_of_le
      ((controlSize_lt_succ_iff_le_of_isControl hdMin.isControl targetSize).mp hlt) with hlt' | heq'
  · exact hLtEnd d hdMin hlt'
  · by_contra hdNotMem
    obtain ⟨_, hulp⟩ := (isULPFeasible_iff_isULPMinimalControl hTmax targetSize
      (fun d' hd' ↦ (hSubEnd d' hd').1) hLtEnd hdNotMem).mpr ⟨hdMin, heq'⟩
    exact hEmpty ⟨d, isMasterFeasible_of_isULPFeasible hCutsEnd hulp⟩

private lemma ibbdOuterLoop_spec {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    {useTScut : Bool}
    (hStepInv : ∀ targetSize s₁ s₂, IBBDLoopInvariant N Tmax targetSize s₁ →
      IBBDStep N Tmax useTScut targetSize s₁ s₂ → IBBDLoopInvariant N Tmax targetSize s₂)
    (m : ℕ) :
    (ibbdOuterLoop N Tmax useTScut m).prevControls =
        {d | IsULPMinimalControl N Tmax d ∧ controlSize d < (m : ℝ)} ∧
      IsULPBendersCut N Tmax (ibbdOuterLoop N Tmax useTScut m).cuts := by
  induction m with
  | zero =>
    refine ⟨Set.ext fun d ↦ ?_, isULPBendersCut_univ N Tmax⟩
    simp only [ibbdOuterLoop_zero, Set.mem_empty_iff_false, Nat.cast_zero, Set.mem_ofPred_eq,
      false_iff, not_and]
    exact fun hdMin ↦ not_lt_of_ge (controlSize_nonneg_of_isControl hdMin.isControl)
  | succ m ih =>
    simpa only [ibbdOuterLoop_succ] using ibbdWhile_completes_targetSize hTmax m (hStepInv m)
      ⟨fun d hd ↦ by rw [ih.1] at hd; exact ⟨hd.1, hd.2.le⟩,
        fun d hdMin hlt ↦ by rw [ih.1]; exact ⟨hdMin, hlt⟩, ih.2⟩

private lemma runIBBD_eq_isULPMinimalControl_of_step_inv {N : CNFBooleanNetwork Gene}
    {Tmax : ℕ} (hTmax : 0 < Tmax) {useTScut : Bool}
    (hStepInv : ∀ targetSize s₁ s₂, IBBDLoopInvariant N Tmax targetSize s₁ →
      IBBDStep N Tmax useTScut targetSize s₁ s₂ → IBBDLoopInvariant N Tmax targetSize s₂) :
    runIBBD N Tmax useTScut = {d | IsULPMinimalControl N Tmax d} := by
  rw [runIBBD_def, (ibbdOuterLoop_spec hTmax hStepInv (N.ctrl.card + 1)).1]
  ext d; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro hdMin
  obtain ⟨k, hk, hsz⟩ := exists_nat_eq_controlSize_of_isControl hdMin.isControl
  rw [hsz]; exact_mod_cast Nat.lt_succ_of_le hk

/-- Exact ULP-minimal completeness of `runIBBD` with `useTScut = false`: for any `0 < Tmax`,
`runIBBD N Tmax false` returns the exact set of ULP-minimal controls
`{d | IsULPMinimalControl N Tmax d}`. -/
theorem runIBBD_false_correct (N : CNFBooleanNetwork Gene) {Tmax : ℕ} (hTmax : 0 < Tmax) :
    runIBBD N Tmax false = {d | IsULPMinimalControl N Tmax d} :=
  runIBBD_eq_isULPMinimalControl_of_step_inv hTmax
    fun _ _ _ hinv hstep ↦ ibbdStep_preserves_invariant_false hinv hstep

/-- Exact ULP-minimal completeness of `runIBBD` with `useTScut = true` when `0 < Tmax` is
sufficiently large. -/
theorem runIBBD_true_eq_isULPMinimalControl_of_isSufficientlyLarge (N : CNFBooleanNetwork Gene)
    {Tmax : ℕ} (hTmax : 0 < Tmax) (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax) :
    runIBBD N Tmax true = {d | IsULPMinimalControl N Tmax d} :=
  runIBBD_eq_isULPMinimalControl_of_step_inv hTmax
    fun _ _ _ hinv hstep ↦ ibbdStep_preserves_invariant_true hTmax hLarge hinv hstep

/-- Exact `SACP(Tmax)` and `SACP(∞)` completeness of `runIBBD` with `useTScut = true`: when
`0 < Tmax` is sufficiently large and every valid control induces an attractor of period at most
`Tmax`, `runIBBD N Tmax true` equals both `sacpMinimalControls N.toBooleanNetwork Tmax` and
`sacpInfMinimalControls N.toBooleanNetwork`. -/
theorem runIBBD_true_correct_of_isSufficientlyLarge (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (hTmax : 0 < Tmax) (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    (hAll : ∀ d, IsControl d → HasAttractorWithin N Tmax d) :
    runIBBD N Tmax true = sacpMinimalControls N.toBooleanNetwork Tmax ∧
      runIBBD N Tmax true = sacpInfMinimalControls N.toBooleanNetwork := by
  have heq_sacp : runIBBD N Tmax true = sacpMinimalControls N.toBooleanNetwork Tmax := by
    rw [runIBBD_true_eq_isULPMinimalControl_of_isSufficientlyLarge N hTmax hLarge,
      sacpMinimalControls_def]
    ext d; exact isULPMinimalControl_iff_isMinimalControl_of_forall_hasAttractorWithin hAll d
  exact ⟨heq_sacp,
    heq_sacp.trans (sacpMinimalControls_eq_sacpInf_of_isSufficientlyLarge hLarge)⟩

/-- Whenever `2 ^ Fintype.card Gene ≤ Tmax`, `runIBBD N Tmax false` coincides with the unrestricted
minimal control set `sacpInfMinimalControls N.toBooleanNetwork`. -/
theorem runIBBD_false_eq_sacpInf_of_two_pow_le (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (hTmax : 2 ^ Fintype.card Gene ≤ Tmax) :
    runIBBD N Tmax false = sacpInfMinimalControls N.toBooleanNetwork := by
  have hPos : 0 < Tmax := lt_of_lt_of_le (Nat.two_pow_pos (Fintype.card Gene)) hTmax
  have hLarge := isSufficientlyLargeTmax_of_two_pow_le N hTmax
  rw [runIBBD_false_correct N hPos, ← sacpMinimalControls_eq_sacpInf_of_isSufficientlyLarge hLarge,
    sacpMinimalControls_def]
  ext d; exact isULPMinimalControl_iff_isMinimalControl_of_two_pow_le hTmax d

/-- Whenever `2 ^ Fintype.card Gene ≤ Tmax`, `runIBBD N Tmax true` coincides with the unrestricted
minimal control set `sacpInfMinimalControls N.toBooleanNetwork`. -/
theorem runIBBD_true_eq_sacpInf_of_two_pow_le (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (hTmax : 2 ^ Fintype.card Gene ≤ Tmax) :
    runIBBD N Tmax true = sacpInfMinimalControls N.toBooleanNetwork := by
  have hPos : 0 < Tmax := lt_of_lt_of_le (Nat.two_pow_pos (Fintype.card Gene)) hTmax
  exact (runIBBD_true_correct_of_isSufficientlyLarge N hPos
    (isSufficientlyLargeTmax_of_two_pow_le N hTmax)
    (fun d _ ↦ hasAttractorWithin_of_two_pow_le N hTmax d)).2

end ExecutableAlgorithm

/-! ### Concrete Non-Vacuity Witnesses and Finite-`Tmax` Discrepancy Counterexample -/

section Examples

private lemma toyTwoGeneCNF_fixedPt_false_of_true_zero
    {d : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} → Bool → ℝ} (hd : IsControl d)
    (hdt0 : d ⟨0, by decide⟩ true = 0) :
    Function.IsFixedPt (toyTwoGeneCNF.toBooleanNetwork.controlledUpdate d) (fun _ ↦ false) ∧
      toyTwoGeneCNF.toBooleanNetwork.phenotype (fun _ ↦ false) = false := by
  have hctrl : toyTwoGeneCNF.ctrl = {0} := rfl
  have hphen : toyTwoGeneCNF.phenGene = 1 := rfl
  have hpos0 : toyTwoGeneCNF.posClauses 0 = {⟨{0}, ∅⟩} := rfl
  have hpos1 : toyTwoGeneCNF.posClauses 1 = {⟨{0}, ∅⟩} := rfl
  have h0_mem : (0 : Fin 2) ∈ toyTwoGeneCNF.toBooleanNetwork.ctrl := by
    rw [CNFBooleanNetwork.toBooleanNetwork_ctrl, hctrl]; decide
  have hnot1 : (1 : Fin 2) ∉ toyTwoGeneCNF.toBooleanNetwork.ctrl := by
    rw [CNFBooleanNetwork.toBooleanNetwork_ctrl, hctrl]; decide
  let xFalse : Fin 2 → Bool := fun _ ↦ false
  refine ⟨?_, by
    rw [CNFBooleanNetwork.toBooleanNetwork_phenotype, hphen, hpos1]
    simp [evalCNF_singleton, CNFClause.eval_apply]⟩
  ext i; fin_cases i
  · change toyTwoGeneCNF.toBooleanNetwork.controlledUpdate d xFalse 0 = false
    rcases (Optimization.isBinary_iff _).mp (hd.binary ⟨0, by decide⟩ false) with hdf0 | hdf1
    · rw [BooleanNetwork.controlledUpdate_of_eq_zero (bn := toyTwoGeneCNF.toBooleanNetwork)
          (d := d) h0_mem hdf0 hdt0, CNFBooleanNetwork.toBooleanNetwork_update, hpos0]
      simp [evalCNF_singleton, CNFClause.eval_apply, xFalse]
    · exact BooleanNetwork.controlledUpdate_of_eq_one (bn := toyTwoGeneCNF.toBooleanNetwork)
        (d := d) hd h0_mem hdf1
  · change toyTwoGeneCNF.toBooleanNetwork.controlledUpdate d xFalse 1 = false
    rw [BooleanNetwork.controlledUpdate_of_not_mem (bn := toyTwoGeneCNF.toBooleanNetwork)
        (d := d) hnot1, CNFBooleanNetwork.toBooleanNetwork_update, hpos1]
    simp [evalCNF_singleton, CNFClause.eval_apply, xFalse]

private lemma eq_toyFixZeroTrueCtrl_of_true_one
    {d : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} → Bool → ℝ} (hd : IsControl d)
    (hdt1 : d ⟨0, by decide⟩ true = 1) : d = toyFixZeroTrueCtrl := by
  have hctrl : toyTwoGeneCNF.ctrl = {0} := rfl
  have hfix_val : ∀ j k, toyFixZeroTrueCtrl j k = if k then 1 else 0 := fun _ _ ↦ rfl
  have hdf0 : d ⟨0, by decide⟩ false = 0 := hd.eq_zero_of_eq_one hdt1
  ext ⟨j, hj⟩ k; obtain rfl : j = 0 := Finset.mem_singleton.mp (hctrl ▸ hj)
  rw [hfix_val]; cases k; exacts [hdf0, hdt1]

private lemma isULPMinimalControl_toyTwoGeneCNF_two_iff
    (d : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} → Bool → ℝ) :
    IsULPMinimalControl toyTwoGeneCNF 2 d ↔ d = toyFixZeroTrueCtrl := by
  obtain ⟨hd_fix, _, _, _, hp1, sol, hopt, hsolp⟩ :=
    isULPFeasible_iff.mp toyTwoGeneCNF_ulp_and_subproblem_witness.1
  obtain ⟨hfc_fix, hatt_fix⟩ := (exists_isLLPOptimal_one_iff (by decide : 0 < 2) hd_fix).mp
    ⟨sol, hopt, hsolp.trans hp1⟩
  have heq_of_fc : ∀ d' : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} → Bool → ℝ,
      IsFeasibleControl toyTwoGeneCNF.toBooleanNetwork 2 d' → d' = toyFixZeroTrueCtrl := by
    intro d' hfc'
    have hd' := (isFeasibleControl_iff (bn := toyTwoGeneCNF.toBooleanNetwork) (Tmax := 2)
      (d := d') |>.mp hfc').1
    rcases (Optimization.isBinary_iff _).mp (hd'.binary ⟨0, by decide⟩ true) with hdt0 | hdt1
    · obtain ⟨hfix0, hph0⟩ := toyTwoGeneCNF_fixedPt_false_of_true_zero hd' hdt0
      have hph1 := (isFeasibleControl_iff (bn := toyTwoGeneCNF.toBooleanNetwork) (Tmax := 2)
        (d := d') |>.mp hfc').2 (fun _ ↦ false) ⟨1, Nat.one_pos, hfix0.isPeriodicPt 1⟩
        ((Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix0).trans_le (by decide))
      rw [hph0] at hph1; exact Bool.noConfusion hph1
    · exact eq_toyFixZeroTrueCtrl_of_true_one hd' hdt1
  exact ⟨fun hmin ↦ heq_of_fc d hmin.1,
    fun h ↦ h ▸ ⟨hfc_fix, hatt_fix, fun d' hd' _ _ ↦ heq_of_fc d' hd'⟩⟩

/-- Concrete non-vacuity verification on `toyTwoGeneCNF` at `Tmax = 2` without trap space cuts:
`runIBBD toyTwoGeneCNF 2 false` returns `{toyFixZeroTrueCtrl}`. -/
theorem runIBBD_toyTwoGeneCNF_two_false :
    runIBBD toyTwoGeneCNF 2 false = {toyFixZeroTrueCtrl} := by
  rw [runIBBD_false_correct toyTwoGeneCNF (by decide : 0 < 2)]; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isULPMinimalControl_toyTwoGeneCNF_two_iff]

/-- Concrete non-vacuity verification on `toyTwoGeneCNF` at `Tmax = 2` with trap space cuts:
`runIBBD toyTwoGeneCNF 2 true` returns `{toyFixZeroTrueCtrl}`. -/
theorem runIBBD_toyTwoGeneCNF_two_true :
    runIBBD toyTwoGeneCNF 2 true = {toyFixZeroTrueCtrl} := by
  rw [runIBBD_true_eq_isULPMinimalControl_of_isSufficientlyLarge toyTwoGeneCNF (by decide : 0 < 2)
    isSufficientlyLargeTmax_toyTwoGeneCNF_two]; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isULPMinimalControl_toyTwoGeneCNF_two_iff]

/-- Augmented 3-gene CNF Boolean network (`ctrl = {0}`, `phenGene = 2`) with uncontrolled
3-cycle `{(0,0,0), (1,0,0), (0,1,1)}`: `f₀(x) = ¬x₀ ∧ ¬x₁`, `f₁(x) = x₀ ∧ ¬x₁`, and phenotype
`φ(x) = x₀`. At finite `Tmax = 2`, `zeroControl` has no attractor of period `≤ 2` and hence
separates `sacpMinimalControls` from `runIBBD`. -/
def discrepancyCNF : CNFBooleanNetwork (Fin 3) where
  ctrl := {0}
  phenGene := 2
  phenGene_not_mem_ctrl := by decide
  posClauses
    | 0 => {⟨∅, {0}⟩, ⟨∅, {1}⟩}
    | 1 => {⟨{0}, ∅⟩, ⟨∅, {1}⟩}
    | 2 => {⟨{0}, ∅⟩}
  negClauses
    | 0 => {⟨{0, 1}, ∅⟩}
    | 1 => {⟨{1}, {0}⟩}
    | 2 => {⟨∅, {0}⟩}
  negClauses_spec i x := by
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_eq_true_iff, Bool.not_eq_true', evalCNF_eq_false_iff]
    fin_cases i
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp [CNFClause.eval_eq_true_iff, CNFClause.eval_eq_false_iff, hx0, hx1]
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp [CNFClause.eval_eq_true_iff, CNFClause.eval_eq_false_iff, hx0, hx1]
    · cases hx0 : x 0 <;>
        simp [CNFClause.eval_eq_true_iff, CNFClause.eval_eq_false_iff, hx0]

/-- Control fixing gene `0` of `discrepancyCNF` to `true`, which induces a period-2 attractor
`{(1,0,1), (1,1,1)}` satisfying the phenotype `x₀ = true`. -/
def discrepancyFixZeroTrue : {j : Fin 3 // j ∈ discrepancyCNF.ctrl} → Bool → ℝ :=
  fun _ k ↦ if k then 1 else 0

private lemma isControl_discrepancyFixZeroTrue : IsControl discrepancyFixZeroTrue :=
  ⟨fun ⟨_, _⟩ k ↦ by cases k <;> simp [discrepancyFixZeroTrue],
    fun ⟨_, _⟩ ↦ by simp [discrepancyFixZeroTrue]⟩

private lemma discrepancyCNF_zeroControl_update_eq (x : Fin 3 → Bool) :
    discrepancyCNF.toBooleanNetwork.controlledUpdate zeroControl x =
      fun | 0 => !x 0 && !x 1 | 1 => x 0 && !x 1 | 2 => x 0 := by
  rw [BooleanNetwork.controlledUpdate_zeroControl]
  ext i
  fin_cases i <;>
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [discrepancyCNF, CNFBooleanNetwork.toBooleanNetwork_update,
        evalCNF_eq_true_iff, CNFClause.eval_eq_true_iff, hx0, hx1]

private lemma discrepancyCNF_zeroControl_no_period_le_two :
    ∀ x ∈ Function.periodicPts (discrepancyCNF.toBooleanNetwork.controlledUpdate zeroControl),
      ¬ Function.minimalPeriod (discrepancyCNF.toBooleanNetwork.controlledUpdate zeroControl) x ≤
        2 := by
  set g := discrepancyCNF.toBooleanNetwork.controlledUpdate zeroControl
  have hg_cycle : ∀ z : Fin 3 → Bool,
      g (g (g (g (g z)))) = g (g z) ∧ g (g (g z)) ≠ g (g z) ∧ g (g (g (g z))) ≠ g (g z) := by
    intro z
    have hg_vec : ∀ a b c : Bool, g ![a, b, c] = ![!a && !b, a && !b, a] := fun a b c ↦ by
      ext i; fin_cases i <;>
        · dsimp only [g]
          rw [discrepancyCNF_zeroControl_update_eq]
          rfl
    have hz_vec : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
    cases h0 : z 0 <;> cases h1 : z 1 <;>
      refine ⟨by rw [hz_vec]; ext i; fin_cases i <;> simp [hg_vec, h0, h1], fun h ↦ ?_,
        fun h ↦ ?_⟩ <;>
      · rw [hz_vec] at h
        have h0' := congrFun h 0
        have h1' := congrFun h 1
        simp [hg_vec, h0, h1] at h0' h1'
  intro x ⟨n, hn, hper⟩ hle
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ 2 * n by omega)
  have h2n : (g^[2 * n]) x = x := by rw [mul_comm]; exact (hper.mul_const 2).eq
  have hx_gg : x = g (g ((g^[k]) x)) := by
    calc x = (g^[k + 2]) x := by rw [← hk, h2n]
      _ = (g^[2]) ((g^[k]) x) := by rw [add_comm, Function.iterate_add_apply]
      _ = g (g ((g^[k]) x)) := rfl
  obtain ⟨_, hne1, hne2⟩ := hg_cycle ((g^[k]) x)
  have hpos : 0 < Function.minimalPeriod g x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, hper⟩
  rcases (show Function.minimalPeriod g x = 1 ∨ Function.minimalPeriod g x = 2 by omega) with
    hm1 | hm2
  · have hfix : g x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hm1
    rw [hx_gg] at hfix; exact hne1 hfix
  · have hper2 : Function.IsPeriodicPt g 2 x := hm2 ▸ Function.isPeriodicPt_minimalPeriod g x
    have hgg : g (g x) = x := hper2.eq
    rw [hx_gg] at hgg; exact hne2 hgg

private lemma discrepancyFixZeroTrue_feasible_and_attractor :
    IsFeasibleControl discrepancyCNF.toBooleanNetwork 2 discrepancyFixZeroTrue ∧
      HasAttractorWithin discrepancyCNF 2 discrepancyFixZeroTrue := by
  set g := discrepancyCNF.toBooleanNetwork.controlledUpdate discrepancyFixZeroTrue
  have h0_mem : (0 : Fin 3) ∈ discrepancyCNF.toBooleanNetwork.ctrl := by decide
  have hg0 : ∀ x : Fin 3 → Bool, g x 0 = true := fun x ↦
    BooleanNetwork.controlledUpdate_of_eq_one (bn := discrepancyCNF.toBooleanNetwork)
      isControl_discrepancyFixZeroTrue h0_mem (by simp [discrepancyFixZeroTrue])
  have hg1 : ∀ x : Fin 3 → Bool, g x 1 = (x 0 && !x 1) := fun x ↦ by
    have hnot1 : (1 : Fin 3) ∉ discrepancyCNF.toBooleanNetwork.ctrl := by decide
    have hupd := BooleanNetwork.controlledUpdate_of_not_mem (bn := discrepancyCNF.toBooleanNetwork)
      (d := (discrepancyFixZeroTrue :
        {j : Fin 3 // j ∈ discrepancyCNF.toBooleanNetwork.ctrl} → Bool → ℝ)) hnot1 (x := x)
    dsimp only [g]
    rw [hupd, CNFBooleanNetwork.toBooleanNetwork_update]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [discrepancyCNF, evalCNF_eq_true_iff, CNFClause.eval_eq_true_iff, hx0, hx1]
  have hg2 : ∀ x : Fin 3 → Bool, g x 2 = x 0 := fun x ↦ by
    have hnot2 : (2 : Fin 3) ∉ discrepancyCNF.toBooleanNetwork.ctrl := by decide
    have hupd := BooleanNetwork.controlledUpdate_of_not_mem (bn := discrepancyCNF.toBooleanNetwork)
      (d := (discrepancyFixZeroTrue :
        {j : Fin 3 // j ∈ discrepancyCNF.toBooleanNetwork.ctrl} → Bool → ℝ)) hnot2 (x := x)
    dsimp only [g]
    rw [hupd, CNFBooleanNetwork.toBooleanNetwork_update]
    cases hx0 : x 0 <;> simp [discrepancyCNF, CNFClause.eval_eq_true_iff, hx0]
  have hfeas : IsFeasibleControl discrepancyCNF.toBooleanNetwork 2 discrepancyFixZeroTrue := by
    refine ⟨isControl_discrepancyFixZeroTrue, fun x ⟨n, hn, hper⟩ _ ↦ ?_⟩
    have hpos_m : 1 ≤ n := hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos_m
    have hx0 : x 0 = true := by
      have heq := congrFun hper.eq 0
      change ((g^[n]) x) 0 = x 0 at heq
      rw [hm, add_comm, Function.iterate_add_apply, Function.iterate_one, hg0] at heq
      exact heq.symm
    simp [CNFBooleanNetwork.toBooleanNetwork_phenotype, discrepancyCNF,
      CNFClause.eval_eq_true_iff, hx0]
  let x₀ : Fin 3 → Bool := ![true, false, true]
  have hper2 : Function.IsPeriodicPt g 2 x₀ := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one]
    ext i; fin_cases i
    · exact hg0 (g x₀)
    · change g (g x₀) 1 = x₀ 1
      rw [hg1 (g x₀), hg0 x₀, hg1 x₀]
      rfl
    · change g (g x₀) 2 = x₀ 2
      rw [hg2 (g x₀), hg0 x₀]
      rfl
  refine ⟨hfeas, x₀, ⟨2, by decide, hper2⟩,
    Function.IsPeriodicPt.minimalPeriod_le (by decide) hper2⟩

/-- Explicit finite-`Tmax` discrepancy counterexample on `discrepancyCNF` at `Tmax = 2`:
`zeroControl` belongs to `sacpMinimalControls` yet is excluded from
`runIBBD discrepancyCNF 2 false`, whereas `discrepancyFixZeroTrue` belongs to
`runIBBD discrepancyCNF 2 false` yet is not in `sacpMinimalControls`. Consequently,
`runIBBD discrepancyCNF 2 false ≠ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2`. -/
theorem sacpMinimalControls_discrepancyCNF_two_ne_runIBBD_false :
    zeroControl ∈ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2 ∧
      zeroControl ∉ runIBBD discrepancyCNF 2 false ∧
      discrepancyFixZeroTrue ∈ runIBBD discrepancyCNF 2 false ∧
      discrepancyFixZeroTrue ∉ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2 ∧
      runIBBD discrepancyCNF 2 false ≠ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2 := by
  have hzero_fc : IsFeasibleControl discrepancyCNF.toBooleanNetwork 2 zeroControl :=
    ⟨isControl_zeroControl, fun x hx hle ↦
      absurd hle (discrepancyCNF_zeroControl_no_period_le_two x hx)⟩
  have hzero_min : IsMinimalControl discrepancyCNF.toBooleanNetwork 2 zeroControl :=
    ⟨hzero_fc, fun d' hd' hsub ↦
      isSubcontrol_antisymm hsub (zeroControl_isSubcontrol hd'.1.1)⟩
  have hzero_sacp : zeroControl ∈ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2 :=
    (mem_sacpMinimalControls_iff (bn := discrepancyCNF.toBooleanNetwork) (Tmax := 2)).mpr hzero_min
  have hzero_not_ulp : ¬ IsULPMinimalControl discrepancyCNF 2 zeroControl := fun h ↦ by
    obtain ⟨x, hx, hle⟩ := h.2.1
    exact discrepancyCNF_zeroControl_no_period_le_two x hx hle
  have hfix_sub : ∀ d' : {j : Fin 3 // j ∈ discrepancyCNF.ctrl} → Bool → ℝ,
      IsFeasibleControl discrepancyCNF.toBooleanNetwork 2 d' →
      HasAttractorWithin discrepancyCNF 2 d' → IsSubcontrol d' discrepancyFixZeroTrue →
      d' = discrepancyFixZeroTrue := by
    intro d' hd' hatt' hsub
    have h0_mem : (0 : Fin 3) ∈ discrepancyCNF.ctrl := by decide
    have hdf0 : d' ⟨0, h0_mem⟩ false = 0 :=
      le_antisymm (by simpa [discrepancyFixZeroTrue] using hsub ⟨0, h0_mem⟩ false)
        (hd'.1.binary ⟨0, h0_mem⟩ false).nonneg
    have hctrl : discrepancyCNF.ctrl = {0} := rfl
    by_cases ht1 : d' ⟨0, h0_mem⟩ true = 1
    · ext ⟨j, hj⟩ k
      obtain rfl : j = 0 := Finset.mem_singleton.mp (hctrl ▸ hj)
      cases k <;> simp [hdf0, ht1, discrepancyFixZeroTrue]
    · exfalso
      have hd0 : d' = zeroControl := by
        ext ⟨j, hj⟩ k
        obtain rfl : j = 0 := Finset.mem_singleton.mp (hctrl ▸ hj)
        cases k
        · exact hdf0
        · exact (hd'.1.binary ⟨0, hj⟩ true).eq_zero_of_ne_one ht1
      rw [hd0] at hatt'
      obtain ⟨x, hx, hle⟩ := hatt'
      exact discrepancyCNF_zeroControl_no_period_le_two x hx hle
  have hfix_ulp : IsULPMinimalControl discrepancyCNF 2 discrepancyFixZeroTrue :=
    ⟨discrepancyFixZeroTrue_feasible_and_attractor.1,
      discrepancyFixZeroTrue_feasible_and_attractor.2, hfix_sub⟩
  have hfix_not_sacp :
      discrepancyFixZeroTrue ∉ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2 := by
    intro hmem
    have hmin :=
      ((mem_sacpMinimalControls_iff (bn := discrepancyCNF.toBooleanNetwork) (Tmax := 2)
        (d := (discrepancyFixZeroTrue :
          {j : Fin 3 // j ∈ discrepancyCNF.toBooleanNetwork.ctrl} → Bool → ℝ))).mp hmem).2
    have hsub : IsSubcontrol (zeroControl :
        {j : Fin 3 // j ∈ discrepancyCNF.toBooleanNetwork.ctrl} → Bool → ℝ)
        discrepancyFixZeroTrue :=
      zeroControl_isSubcontrol isControl_discrepancyFixZeroTrue.1
    have heq := hmin zeroControl hzero_fc hsub
    have h1 := congrFun (congrFun heq ⟨0, by decide⟩) true
    simp [zeroControl_apply, discrepancyFixZeroTrue] at h1
  have hrun : runIBBD discrepancyCNF 2 false = {d | IsULPMinimalControl discrepancyCNF 2 d} :=
    runIBBD_false_correct discrepancyCNF (by decide : 0 < 2)
  refine ⟨hzero_sacp, ?_, ?_, hfix_not_sacp, ?_⟩
  · rwa [hrun]
  · rwa [hrun]
  · intro heq
    have hmem : zeroControl ∈ runIBBD discrepancyCNF 2 false := heq ▸ hzero_sacp
    rw [hrun] at hmem
    exact hzero_not_ulp hmem

end Examples

end Papers.arxiv_2604_01018
