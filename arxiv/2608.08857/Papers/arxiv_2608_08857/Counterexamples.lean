module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Britikov, Martin Blicha, Grigory
   Fedyukovich, Natasha Sharygina, "Termination analysis with interpolation-based transition
   invariant generation", arXiv:2608.08857v1, https://arxiv.org/abs/2608.08857. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08857.Examples

/-!
# Compiling Counterexamples for Formalization Notes

This module provides concrete, `sorry`-free counterexamples under standard Lean axioms on
1-variable LIA transition systems (`State = ℤ`) documenting the exact statement and pseudocode
discrepancies noted in `README.md` (`## Formalization Notes`):

1. **Bounded-length termination vs. Lemma 2 (`main.tex:443-445`, `main.tex:829-839`)**:
   `lemma_term_bounded_counterexample` constructs `infBranchTS : TransitionSystem ℤ` satisfying
   all hypotheses of Lemma 2 (with explicit bounded integer ranking functions), yet violating
   `BoundedTerminating` (`main.tex:445`) because `x = 0` branches infinitely to all `x' > 0`.
2. **Literal `BlockTerm` loop bound `while i > 0` (`main.tex:571`) vs. Lemmas 3 & 5
   (`main.tex:1021`, `main.tex:1179`)**:
   - `blockTermLiteral_drops_nonterminating_init` shows `blockTermLiteral` turns the
     nonterminating LIA system `nondetInitTS` into a terminating one.
   - `snaTermLiteral_unsound_term_counterexample` exhibits a full execution
     `SNATermReturnsLiteral nondetInitTS .term` while `nondetInitTS.Nonterminating`.
   - `snaRefinedLiteral_unsound_term_counterexample` exhibits a full 3-iteration execution
     `SNARefinedReturnsLiteral refinedLitTS .term` while `refinedLitTS.Nonterminating`.
3. **Missing recurrent-set nonemptiness guard (`main.tex:521, 929, 1122`) vs. Lemmas 1, 4, 6**:
   `snaLiteral_unsound_nonterm_counterexample`, `snaTermLiteral_unsound_nonterm_counterexample`,
   and `snaRefinedLiteral_unsound_nonterm_counterexample` show that on the nonempty-initial-state
   terminating 1-step system `oneStepTS`, the literal checks without `∃ x, φ x ∧ x ∈ P.init` return
   `NONTERM` (independently of the `while i > 0` bug, since `blockTerm` and `blockTermLiteral`
   agree on `oneStepTS`).
4. **Worked example notes (`main.tex:736`, `main.tex:818`)**:
   `exTn_nt1_conjunction_counterexample` and `exC_interpolant_sat_counterexample`.
-/

public section

namespace Papers.arxiv_2608_08857

/-! ## 1. Bounded-Length Termination vs. Lemma 2 (`main.tex:443-445`, `829-839`) -/

/-- Infinitely-branching 1-variable LIA transition system: from `x = 0`, nondeterministically jump
to any `x' > 0`, then count down by 1 to the sink state `x = 1`. -/
def infBranchTS : TransitionSystem ℤ where
  init := { x | x = 0 }
  tr := { p | (p.1 = 0 ∧ p.2 > 0) ∨ (p.1 > 1 ∧ p.2 = p.1 - 1) }

private theorem infBranchTS_init_iff (x : ℤ) : x ∈ infBranchTS.init ↔ x = 0 := by
  simp [infBranchTS]

private theorem infBranchTS_step_iff (x x' : ℤ) :
    infBranchTS.step x x' ↔ (x = 0 ∧ x' > 0) ∨ (x > 1 ∧ x' = x - 1) := by
  rw [TransitionSystem.step_iff]
  simp [infBranchTS, Set.mem_ofPred_eq]

/-- `infBranchTS` can take a trace of length `k` from `k + 1` down to `1`. -/
private theorem infBranchTS_countdown (k : ℕ) :
    Relation.RelatesInSteps infBranchTS.step ((k : ℤ) + 1) 1 k := by
  induction k with
  | zero => exact Relation.RelatesInSteps.refl 1
  | succ m ih =>
    have hstep : infBranchTS.step ((m : ℤ) + 1 + 1) ((m : ℤ) + 1) :=
      (infBranchTS_step_iff _ _).mpr (Or.inr ⟨by omega, by omega⟩)
    have hEq : (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 1 + 1 := by omega
    rw [hEq]
    exact ih.head _ _ _ m hstep

/-- Disproof of the literal line-445 bounded-termination conclusion of Lemma 2 (`Lem:Term`):
`infBranchTS` satisfies all hypotheses of Lemma 2 with explicit bounded integer ranking functions
(and is terminating under the standard infinite-run definition), yet
`¬ infBranchTS.BoundedTerminating`. -/
theorem lemma_term_bounded_counterexample :
    ∃ (C : ℤ → Prop) (trInv : ℤ → ℤ → Prop),
      (∀ x, infBranchTS.Reachable x → C x) ∧
      IsDisjunctivelyWellFounded trInv ∧
      IsCoverageFormula infBranchTS trInv C ∧
      infBranchTS.Terminating ∧
      ¬ infBranchTS.BoundedTerminating := by
  let w₁ : ℤ → ℤ → Prop := fun x x' ↦ x = 0 ∧ x' > 0
  let w₂ : ℤ → ℤ → Prop := fun x x' ↦ x > 1 ∧ x' < x ∧ x' ≥ 1
  let trInv : ℤ → ℤ → Prop := fun x x' ↦ w₁ x x' ∨ w₂ x x'
  have hwf₁ : IsWellFoundedRel w₁ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨fun x ↦ -x, 0,
        fun _ _ h ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩⟩)
  have hwf₂ : IsWellFoundedRel w₂ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 1,
        fun _ _ h ↦ ⟨by dsimp [id]; omega, by dsimp [id]; omega⟩⟩)
  have hdwf : IsDisjunctivelyWellFounded trInv :=
    isDisjunctivelyWellFounded_or
      (isDisjunctivelyWellFounded_of_isWellFoundedRel hwf₁)
      (isDisjunctivelyWellFounded_of_isWellFoundedRel hwf₂)
  have hcov : IsCoverageFormula infBranchTS trInv (fun _ ↦ True) := by
    refine ⟨?_, ?_⟩
    · intro x x' _ htr
      rw [infBranchTS_step_iff] at htr
      rcases htr with ⟨rfl, hpos⟩ | ⟨hgt, rfl⟩
      · exact Or.inl ⟨rfl, hpos⟩
      · exact Or.inr ⟨hgt, by omega, by omega⟩
    · intro x x' x'' _ htr hinv
      rw [infBranchTS_step_iff] at htr
      rcases htr with ⟨rfl, hpos⟩ | ⟨hgt, rfl⟩
      · rcases hinv with ⟨hx0, _⟩ | ⟨_, _, hge1⟩
        · omega
        · exact Or.inl ⟨rfl, by omega⟩
      · rcases hinv with ⟨hx0, _⟩ | ⟨_, hlt, hge1⟩
        · omega
        · exact Or.inr ⟨hgt, by omega, hge1⟩
  refine ⟨fun _ ↦ True, trInv, fun _ _ ↦ trivial, hdwf, hcov,
    lemma_term (fun _ _ ↦ trivial) hdwf hcov.step_cov hcov.trans_cov, ?_⟩
  rw [TransitionSystem.boundedTerminating_iff]
  intro hbdd
  obtain ⟨n, hn⟩ := hbdd 0 ((infBranchTS_init_iff 0).mpr rfl)
  apply hn
  cases n with
  | zero => exact ⟨0, Relation.RelatesInSteps.refl 0⟩
  | succ k =>
    refine ⟨1, ?_⟩
    have hfirst : infBranchTS.step 0 ((k : ℤ) + 1) :=
      (infBranchTS_step_iff 0 ((k : ℤ) + 1)).mpr (Or.inl ⟨rfl, by omega⟩)
    exact (infBranchTS_countdown k).head _ _ _ k hfirst

/-! ## 2. Literal `BlockTerm` (`while i > 0`, `main.tex:571`) vs. Lemmas 3 & 5 -/

/-- 1-variable LIA transition system refuting literal Algorithm 2 (`while i > 0`) and literal
Lemma 3 (`Lem:TERM_N`): `x = -1` has both an infinite self-loop `-1 → -1` and a 1-step sink
transition `-1 → 0`, while `x = 2` terminates in 2 steps `2 → 1 → 0`. -/
def nondetInitTS : TransitionSystem ℤ where
  init := { x | x = -1 ∨ x = 2 }
  tr := { p | (p.1 = -1 ∧ (p.2 = -1 ∨ p.2 = 0)) ∨ (p.1 ≥ 1 ∧ p.2 = p.1 - 1) }

private theorem nondetInitTS_init_iff (x : ℤ) : x ∈ nondetInitTS.init ↔ x = -1 ∨ x = 2 := by
  simp [nondetInitTS, Set.mem_ofPred_eq]

private theorem nondetInitTS_step_iff (x x' : ℤ) :
    nondetInitTS.step x x' ↔ (x = -1 ∧ (x' = -1 ∨ x' = 0)) ∨ (x ≥ 1 ∧ x' = x - 1) := by
  rw [TransitionSystem.step_iff]
  simp [nondetInitTS, Set.mem_ofPred_eq]

/-- Exact sink characterization for `nondetInitTS`: `Sink(x) ↔ x ≠ -1 ∧ x ≤ 0`. -/
theorem nondetInitTS_sink_iff (x : ℤ) : nondetInitTS.sink x ↔ x ≠ -1 ∧ x ≤ 0 := by
  rw [TransitionSystem.sink_iff]
  simp only [nondetInitTS_step_iff]
  constructor
  · intro h
    by_contra hnot
    by_cases hm1 : x = -1
    · exact h ⟨0, Or.inl ⟨hm1, Or.inr rfl⟩⟩
    · exact h ⟨x - 1, Or.inr ⟨by omega, rfl⟩⟩
  · rintro ⟨hne, hle⟩ ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega

/-- `nondetInitTS` is nonterminating (`-1 → -1 → -1 → ...`). -/
theorem nondetInitTS_nonterminating : nondetInitTS.Nonterminating := by
  rw [TransitionSystem.nonterminating_iff]
  exact ⟨fun _ ↦ -1, ⟨(nondetInitTS_init_iff (-1)).mpr (Or.inl rfl),
    fun _ ↦ (nondetInitTS_step_iff (-1) (-1)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩⟩

/-- Disproof showing literal `blockTermLiteral` (`while i > 0`, `main.tex:571`) drops the
nonterminating initial state `x = -1` on a 1-step trace, turning a nonterminating system into a
terminating one. -/
theorem blockTermLiteral_drops_nonterminating_init :
    nondetInitTS.Nonterminating ∧
      (blockTermLiteral nondetInitTS.toSinkSafetyProblem 1).toTransitionSystem.Terminating := by
  refine ⟨nondetInitTS_nonterminating, ?_⟩
  have hstep_eq : nondetInitTS.toSinkSafetyProblem.step = nondetInitTS.step :=
    congrArg TransitionSystem.step nondetInitTS.toSinkSafetyProblem_toTransitionSystem
  have hP₁ : blockTermLiteral nondetInitTS.toSinkSafetyProblem 1 =
      { nondetInitTS.toSinkSafetyProblem with
        init := { x | x ∈ nondetInitTS.toSinkSafetyProblem.init ∧
          ¬ traceSlice nondetInitTS.toSinkSafetyProblem 1 0 x } } :=
    blockTermLiteral_of_le_one nondetInitTS.toSinkSafetyProblem (le_refl 1)
  rw [hP₁]
  have hinit_eq : ∀ x, x ∈ ({ nondetInitTS.toSinkSafetyProblem with
      init := { x | x ∈ nondetInitTS.toSinkSafetyProblem.init ∧
        ¬ traceSlice nondetInitTS.toSinkSafetyProblem 1 0 x } } :
      SafetyProblem ℤ).init → x = 2 := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rcases hx with ⟨hinit, hnotS0⟩
    rw [TransitionSystem.toSinkSafetyProblem_init, nondetInitTS_init_iff] at hinit
    rcases hinit with rfl | rfl
    · exfalso
      apply hnotS0
      rw [traceSlice_zero_iff, TransitionSystem.toSinkSafetyProblem_init,
        TransitionSystem.toSinkSafetyProblem_bad, hstep_eq, nondetInitTS_init_iff]
      refine ⟨Or.inl rfl, 0, ?_, ?_⟩
      · exact Relation.RelatesInSteps.single
          ((nondetInitTS_step_iff (-1) 0).mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · simpa [Set.mem_ofPred_eq] using (nondetInitTS_sink_iff 0).mpr (by omega)
    · rfl
  let trInv : ℤ → ℤ → Prop := fun x x' ↦ x' < x ∧ x ≥ 1 ∧ x' ≥ 0
  have hwf : IsWellFoundedRel trInv :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 1, fun _ _ h ↦ ⟨by dsimp [id]; omega, h.1⟩⟩)
  refine lemma_term (C := fun x ↦ x ≥ 0) ?_
    (isDisjunctivelyWellFounded_of_isWellFoundedRel hwf) ?_ ?_
  · intro x hx
    obtain ⟨x₀, hx₀, hrtc⟩ := (TransitionSystem.reachable_iff _).mp hx
    clear hx
    have hx₀2 : x₀ = 2 := hinit_eq x₀ hx₀
    subst hx₀2
    induction hrtc with
    | refl => omega
    | @tail b c _ hstep ih =>
      have hstep' : nondetInitTS.step b c := (TransitionSystem.step_iff nondetInitTS b c).mpr (by
        rw [TransitionSystem.step_iff, TransitionSystem.toSinkSafetyProblem_tr] at hstep
        exact hstep)
      rw [nondetInitTS_step_iff] at hstep'
      rcases hstep' with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> omega
  · intro x x' hx htr
    have htr' : nondetInitTS.step x x' := (TransitionSystem.step_iff nondetInitTS x x').mpr (by
      rw [TransitionSystem.step_iff, TransitionSystem.toSinkSafetyProblem_tr] at htr; exact htr)
    rw [nondetInitTS_step_iff] at htr'
    rcases htr' with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> omega
  · intro x x' x'' hx htr hinv
    have htr' : nondetInitTS.step x x' := (TransitionSystem.step_iff nondetInitTS x x').mpr (by
      rw [TransitionSystem.step_iff, TransitionSystem.toSinkSafetyProblem_tr] at htr; exact htr)
    rw [nondetInitTS_step_iff] at htr'
    rcases htr' with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> omega

/-- Exact 1-step `NT¹` formula for `nondetInitTS`: `NT¹(x) ↔ x = -1 ∨ x ≥ 2`. -/
private theorem nondetInitTS_nt1_iff (x : ℤ) :
    ntSet nondetInitTS.toSinkSafetyProblem 1 x ↔ x = -1 ∨ x ≥ 2 := by
  rw [ntSet_iff]
  have hstep_eq : nondetInitTS.toSinkSafetyProblem.step = nondetInitTS.step :=
    congrArg TransitionSystem.step nondetInitTS.toSinkSafetyProblem_toTransitionSystem
  rw [hstep_eq]
  simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, nondetInitTS_sink_iff]
  constructor
  · rintro ⟨y, hsteps, hnotSink⟩
    obtain ⟨z, h0, hstep⟩ := hsteps.succ
    have hxz : x = z := h0.zero
    subst hxz
    rw [nondetInitTS_step_iff] at hstep
    rcases hstep with ⟨rfl, rfl | rfl⟩ | ⟨hge, rfl⟩ <;> omega
  · rintro (rfl | hge)
    · exact ⟨-1, Relation.RelatesInSteps.single
        ((nondetInitTS_step_iff (-1) (-1)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)), by omega⟩
    · exact ⟨x - 1, Relation.RelatesInSteps.single
        ((nondetInitTS_step_iff x (x - 1)).mpr (Or.inr ⟨by omega, rfl⟩)), by omega⟩

/-- **Disproof of literal Lemma 3 (`Lem:TERM_N`, `main.tex:1021`) under literal Algorithm 2
(`while i > 0`, `main.tex:571`)**: on `nondetInitTS`, literal Algorithm 4 returns `TERM` in two
iterations while `nondetInitTS` is nonterminating. -/
theorem snaTermLiteral_unsound_term_counterexample :
    SNATermReturnsLiteral nondetInitTS .term ∧ nondetInitTS.Nonterminating := by
  refine ⟨?_, nondetInitTS_nonterminating⟩
  rw [snaTermReturnsLiteral_iff]
  have hstep_eq : nondetInitTS.toSinkSafetyProblem.step = nondetInitTS.step :=
    congrArg TransitionSystem.step nondetInitTS.toSinkSafetyProblem_toTransitionSystem
  -- Iteration 1: 1-step trace `-1 → 0` yields `TrInv = (x' < x ∧ x ≥ 1 ∧ x' ≥ 0)`.
  have hbad1 : nondetInitTS.toSinkSafetyProblem.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff, TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad, hstep_eq]
    simp only [nondetInitTS_init_iff]
    refine ⟨-1, 0, Or.inl rfl, Relation.RelatesInSteps.single
      ((nondetInitTS_step_iff (-1) 0).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)), ?_⟩
    simpa [Set.mem_ofPred_eq] using (nondetInitTS_sink_iff 0).mpr (by omega)
  let d₁ : ℤ → ℤ → Prop := fun x x' ↦ x' < x ∧ x ≥ 1 ∧ x' ≥ 0
  let d₂ : ℤ → ℤ → Prop := fun x _ ↦ x = -1
  let itp₁ : ℤ → ℤ → Prop := fun x x' ↦ d₂ x x' ∨ d₁ x x'
  have hitp₁ : IsCraigInterpolant
      (fun x x' ↦ Relation.RelatesInSteps nondetInitTS.toSinkSafetyProblem.step x x' 1)
      (fun x x' ↦ ¬ ntSet nondetInitTS.toSinkSafetyProblem 1 x ∧
        x' ∉ nondetInitTS.toSinkSafetyProblem.bad)
      itp₁ := by
    refine ⟨?_, ?_⟩
    · intro x x' hsteps
      rw [hstep_eq] at hsteps
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x = z := h0.zero
      subst hxz
      rw [nondetInitTS_step_iff] at hstep
      rcases hstep with ⟨rfl, _⟩ | ⟨hge, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, hge, by omega⟩
    · rintro x x' ⟨hitp_s, hnotNT, hnotBad⟩
      rw [nondetInitTS_nt1_iff] at hnotNT
      rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
        nondetInitTS_sink_iff] at hnotBad
      rcases hitp_s with rfl | ⟨hlt, hge1, hge0⟩ <;> omega
  have hwf_d₁ : IsWellFoundedRel d₁ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 1, fun _ _ h ↦ ⟨by dsimp [id]; omega, h.1⟩⟩)
  set C₁ := coverageFormula nondetInitTS.toSinkSafetyProblem (unionRel [d₁])
  have hsynth₁ : TrInvGenStep nondetInitTS.toSinkSafetyProblem 1 [] [d₁] C₁ := by
    rw [trInvGenStep_iff]
    refine ⟨itp₁, [d₂, d₁], [d₁], hitp₁, isUnderApproxDNF_iff.mpr fun d hd x x' hdx ↦ ?_,
      fun d hd ↦ ?_, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inl hdx
      · exact Or.inr hdx
    · simp only [List.mem_singleton] at hd; subst hd
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, hwf_d₁⟩
  have hnotC₁_m1 : ¬ C₁ (-1) := by
    dsimp only [C₁]
    rw [coverageFormula_iff, hstep_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, nondetInitTS_sink_iff]
    rintro (⟨hne, _⟩ | hnot)
    · exact hne rfl
    · apply hnot
      refine ⟨-1, -1, (nondetInitTS_step_iff (-1) (-1)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩),
        Or.inl rfl, ?_⟩
      rw [unionRel_cons, unionRel_nil, or_false]
      intro h; omega
  have hnotC₁ : ({ nondetInitTS.toSinkSafetyProblem with bad := { x | ¬ C₁ x } } :
      SafetyProblem ℤ).HasBadTrace 0 := by
    rw [SafetyProblem.hasBadTrace_iff]
    simp only [TransitionSystem.toSinkSafetyProblem_init, Set.mem_ofPred_eq, nondetInitTS_init_iff]
    exact ⟨-1, -1, Or.inl rfl, Relation.RelatesInSteps.refl (-1), hnotC₁_m1⟩
  apply SNATermExecLiteral.unsafe_continue hbad1 hsynth₁ hnotC₁
  -- Iteration 2: `blockTermLiteral` removed `-1` from `Init`, leaving only `x = 2`, which has a
  -- 2-step trace `2 → 1 → 0`, and `d₁` already covers all states `x ≥ 0`.
  set P₁ := blockTermLiteral nondetInitTS.toSinkSafetyProblem 1
  have hP₁_eq : P₁ = { nondetInitTS.toSinkSafetyProblem with
      init := { x | x ∈ nondetInitTS.toSinkSafetyProblem.init ∧
        ¬ traceSlice nondetInitTS.toSinkSafetyProblem 1 0 x } } :=
    blockTermLiteral_of_le_one nondetInitTS.toSinkSafetyProblem (le_refl 1)
  have hP₁_step : ∀ x x', P₁.step x x' ↔
      (x = -1 ∧ (x' = -1 ∨ x' = 0)) ∨ (x ≥ 1 ∧ x' = x - 1) := by
    intro x x'
    rw [TransitionSystem.step_iff, hP₁_eq, TransitionSystem.toSinkSafetyProblem_tr]
    exact (TransitionSystem.step_iff nondetInitTS x x').symm.trans (nondetInitTS_step_iff x x')
  have hP₁_init_2 : (2 : ℤ) ∈ P₁.init := by
    rw [hP₁_eq]
    simp only [Set.mem_ofPred_eq, TransitionSystem.toSinkSafetyProblem_init, traceSlice_zero_iff,
      hstep_eq, TransitionSystem.toSinkSafetyProblem_bad, nondetInitTS_init_iff,
      nondetInitTS_sink_iff]
    refine ⟨Or.inr trivial, ?_⟩
    rintro ⟨_, y, hsteps, hsink⟩
    obtain ⟨z, h0, hstep⟩ := hsteps.succ
    have hz : (2 : ℤ) = z := h0.zero
    subst hz
    rw [nondetInitTS_step_iff] at hstep
    rcases hstep with ⟨h1, _⟩ | ⟨_, rfl⟩ <;> omega
  have hP₁_init_eq : ∀ x, x ∈ P₁.init → x = 2 := by
    intro x hx
    rw [hP₁_eq, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨hinit, hnotS0⟩
    rw [TransitionSystem.toSinkSafetyProblem_init, nondetInitTS_init_iff] at hinit
    rcases hinit with rfl | rfl
    · exfalso
      apply hnotS0
      rw [traceSlice_zero_iff, TransitionSystem.toSinkSafetyProblem_init,
        TransitionSystem.toSinkSafetyProblem_bad, hstep_eq, nondetInitTS_init_iff]
      exact ⟨Or.inl rfl, 0, Relation.RelatesInSteps.single
        ((nondetInitTS_step_iff (-1) 0).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)),
        by simpa [Set.mem_ofPred_eq] using (nondetInitTS_sink_iff 0).mpr (by omega)⟩
    · rfl
  have hbad2 : P₁.HasBadTrace 2 := by
    rw [SafetyProblem.hasBadTrace_iff]
    refine ⟨2, 0, hP₁_init_2, ?_, ?_⟩
    · exact Relation.RelatesInSteps.tail 2 1 0 1
        (Relation.RelatesInSteps.single ((hP₁_step 2 1).mpr (Or.inr ⟨by omega, rfl⟩)))
        ((hP₁_step 1 0).mpr (Or.inr ⟨by omega, rfl⟩))
    · rw [hP₁_eq, TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq]
      exact (nondetInitTS_sink_iff 0).mpr (by omega)
  set C₂ := coverageFormula P₁ (unionRel [d₁])
  have hsynth2 : TrInvGenStep P₁ 2 [d₁] [d₁] C₂ := by
    rw [trInvGenStep_iff]
    refine ⟨fun x x' ↦ Relation.RelatesInSteps P₁.step x x' 2, [], [], ?_, ?_, ?_,
      (List.append_nil _).symm, rfl⟩
    · exact ⟨fun _ _ h ↦ h, ntSet_interpolation_unsat P₁ 2⟩
    · exact isUnderApproxDNF_iff.mpr (fun _ hd ↦ by cases hd)
    · exact fun _ hd ↦ by cases hd
  refine SNATermExecLiteral.unsafe_term hbad2 hsynth2 (invC := fun x ↦ x ≥ 0) ⟨?_, ?_, ?_⟩
  · intro x hx
    have h2 := hP₁_init_eq x hx
    omega
  · intro x x' hx htr
    rw [hP₁_step] at htr
    rcases htr with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> omega
  · intro x hx hnotC
    apply hnotC
    dsimp only [C₂]
    rw [coverageFormula_iff]
    simp only [hP₁_eq, TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
      nondetInitTS_sink_iff]
    by_cases h0 : x = 0
    · exact Or.inl ⟨by omega, by omega⟩
    · refine Or.inr ?_
      rintro ⟨x', x'', htr, rfl | hunion, hnot⟩
      · have htr' : nondetInitTS.step x x' := (TransitionSystem.step_iff nondetInitTS x x').mpr (by
          rw [TransitionSystem.step_iff, TransitionSystem.toSinkSafetyProblem_tr] at htr
          exact htr)
        rw [nondetInitTS_step_iff] at htr'
        rcases htr' with ⟨h1, _⟩ | ⟨hge, rfl⟩
        · omega
        · apply hnot; rw [unionRel_cons, unionRel_nil, or_false]; exact ⟨by omega, hge, by omega⟩
      · have htr' : nondetInitTS.step x x' := (TransitionSystem.step_iff nondetInitTS x x').mpr (by
          rw [TransitionSystem.step_iff, TransitionSystem.toSinkSafetyProblem_tr] at htr
          exact htr)
        rw [nondetInitTS_step_iff] at htr'
        rw [unionRel_cons, unionRel_nil, or_false] at hunion
        rcases htr' with ⟨h1, _⟩ | ⟨hge, rfl⟩
        · omega
        · apply hnot; rw [unionRel_cons, unionRel_nil, or_false]; exact ⟨by omega, hge, by omega⟩

/-- 1-variable LIA transition system refuting literal Lemma 5 (`Lem:FinalTermination`,
`main.tex:1179`) under literal Algorithm 2 (`while i > 0`, `main.tex:571`): `x = 10` branches both
to sink `0` and to the self-loop `5 → 5`, while `x = 22` terminates via `22 → 21 → 0`. -/
def refinedLitTS : TransitionSystem ℤ where
  init := { x | x = 10 ∨ x = 22 }
  tr := { p | (p.1 = 10 ∧ (p.2 = 0 ∨ p.2 = 5)) ∨ (p.1 = 5 ∧ p.2 = 5) ∨
    (p.1 = 22 ∧ p.2 = 21) ∨ (p.1 = 21 ∧ p.2 = 0) }

private theorem refinedLitTS_init_iff (x : ℤ) : x ∈ refinedLitTS.init ↔ x = 10 ∨ x = 22 := by
  simp [refinedLitTS, Set.mem_ofPred_eq]

private theorem refinedLitTS_step_iff (x x' : ℤ) :
    refinedLitTS.step x x' ↔
      (x = 10 ∧ (x' = 0 ∨ x' = 5)) ∨ (x = 5 ∧ x' = 5) ∨
      (x = 22 ∧ x' = 21) ∨ (x = 21 ∧ x' = 0) := by
  rw [TransitionSystem.step_iff]
  simp [refinedLitTS, Set.mem_ofPred_eq]

/-- Exact sink characterization for `refinedLitTS`. -/
theorem refinedLitTS_sink_iff (x : ℤ) :
    refinedLitTS.sink x ↔ x ≠ 10 ∧ x ≠ 5 ∧ x ≠ 22 ∧ x ≠ 21 := by
  rw [TransitionSystem.sink_iff]
  simp only [refinedLitTS_step_iff]
  constructor
  · intro h
    refine ⟨fun h10 ↦ h ⟨0, Or.inl ⟨h10, Or.inl rfl⟩⟩,
      fun h5 ↦ h ⟨5, Or.inr (Or.inl ⟨h5, rfl⟩)⟩,
      fun h22 ↦ h ⟨21, Or.inr (Or.inr (Or.inl ⟨h22, rfl⟩))⟩,
      fun h21 ↦ h ⟨0, Or.inr (Or.inr (Or.inr ⟨h21, rfl⟩))⟩⟩
  · rintro ⟨h10, h5, h22, h21⟩ ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega

/-- `refinedLitTS` is nonterminating (`10 → 5 → 5 → 5 → ...`). -/
theorem refinedLitTS_nonterminating : refinedLitTS.Nonterminating := by
  rw [TransitionSystem.nonterminating_iff]
  refine ⟨fun i ↦ if i = 0 then 10 else 5,
    ⟨(refinedLitTS_init_iff 10).mpr (Or.inl rfl), fun i ↦ ?_⟩⟩
  rw [refinedLitTS_step_iff]
  cases i with
  | zero => exact Or.inl ⟨rfl, Or.inr rfl⟩
  | succ k => exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- **Disproof of literal Lemma 5 (`Lem:FinalTermination`, `main.tex:1179`) under literal
Algorithm 2 (`while i > 0`, `main.tex:571`)**: on `refinedLitTS`, literal Algorithm 5 returns
`TERM` in three iterations while `refinedLitTS` is nonterminating. -/
theorem snaRefinedLiteral_unsound_term_counterexample :
    SNARefinedReturnsLiteral refinedLitTS .term ∧ refinedLitTS.Nonterminating := by
  refine ⟨?_, refinedLitTS_nonterminating⟩
  rw [snaRefinedReturnsLiteral_iff]
  have hstep_eq : refinedLitTS.toSinkSafetyProblem.step = refinedLitTS.step :=
    congrArg TransitionSystem.step refinedLitTS.toSinkSafetyProblem_toTransitionSystem
  let d₁ : ℤ → ℤ → Prop := fun x x' ↦ x = 10 ∧ 0 ≤ x' ∧ x' < 10
  let d₂ : ℤ → ℤ → Prop := fun x x' ↦ x = 21 ∧ x' = 0
  let d₃ : ℤ → ℤ → Prop := fun x x' ↦ x = 22 ∧ (x' = 21 ∨ x' = 0)
  have hwf₁ : IsWellFoundedRel d₁ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 10,
        fun _ _ h ↦ ⟨by dsimp [id]; omega, by dsimp [id]; omega⟩⟩)
  have hwf₂ : IsWellFoundedRel d₂ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 21,
        fun _ _ h ↦ ⟨by dsimp [id]; omega, by dsimp [id]; omega⟩⟩)
  have hwf₃ : IsWellFoundedRel d₃ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 22,
        fun _ _ h ↦ ⟨by dsimp [id]; omega, by dsimp [id]; omega⟩⟩)
  -- Iteration 1: 1-step trace `10 → 0` synthesizes `[d₁, d₂]`, covering `10`, `21`, `0`, while
  -- leaving `22` uncovered at `m = 0`.
  have hbad1 : refinedLitTS.toSinkSafetyProblem.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff, TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad, hstep_eq]
    simp only [refinedLitTS_init_iff]
    refine ⟨10, 0, Or.inl rfl, Relation.RelatesInSteps.single
      ((refinedLitTS_step_iff 10 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)), ?_⟩
    simpa [Set.mem_ofPred_eq] using (refinedLitTS_sink_iff 0).mpr (by omega)
  have hnt1_iff : ∀ x, ntSet refinedLitTS.toSinkSafetyProblem 1 x ↔ x = 10 ∨ x = 5 ∨ x = 22 := by
    intro x
    rw [ntSet_iff, hstep_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, refinedLitTS_sink_iff]
    constructor
    · rintro ⟨y, hsteps, hnotSink⟩
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x = z := h0.zero
      subst hxz
      rw [refinedLitTS_step_iff] at hstep
      rcases hstep with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨5, Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 10 5).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)), by omega⟩
      · exact ⟨5, Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 5 5).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by omega⟩
      · exact ⟨21, Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 22 21).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), by omega⟩
  let itp₁ : ℤ → ℤ → Prop := fun x x' ↦ d₁ x x' ∨ d₂ x x' ∨ x = 5 ∨ x = 22
  have hitp₁ : IsCraigInterpolant
      (fun x x' ↦ Relation.RelatesInSteps refinedLitTS.toSinkSafetyProblem.step x x' 1)
      (fun x x' ↦ ¬ ntSet refinedLitTS.toSinkSafetyProblem 1 x ∧
        x' ∉ refinedLitTS.toSinkSafetyProblem.bad)
      itp₁ := by
    refine ⟨?_, ?_⟩
    · intro x x' hsteps
      rw [hstep_eq] at hsteps
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x = z := h0.zero
      subst hxz
      rw [refinedLitTS_step_iff] at hstep
      rcases hstep with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro x x' ⟨hitp_s, hnotNT, hnotBad⟩
      rw [hnt1_iff] at hnotNT
      rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
        refinedLitTS_sink_iff] at hnotBad
      rcases hitp_s with ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | rfl | rfl <;> omega
  set C₁ := coverageFormula refinedLitTS.toSinkSafetyProblem (unionRel [d₁, d₂])
  have hsynth₁ : TrInvGenStep refinedLitTS.toSinkSafetyProblem 1 [] [d₁, d₂] C₁ := by
    rw [trInvGenStep_iff]
    refine ⟨itp₁, [d₁, d₂], [d₁, d₂], hitp₁, isUnderApproxDNF_iff.mpr fun d hd x x' hdx ↦ ?_,
      fun d hd ↦ ?_, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inl hdx
      · exact Or.inr (Or.inl hdx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨List.mem_cons_self, hwf₁⟩
      · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, hwf₂⟩
  have hC₁_10 : C₁ 10 := by
    dsimp only [C₁]
    rw [coverageFormula_iff, hstep_eq]
    refine Or.inr ?_
    rintro ⟨x', x'', htr, rfl | hunion, hnot⟩
    · rw [refinedLitTS_step_iff] at htr
      rcases htr with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · apply hnot; rw [unionRel_cons]; exact Or.inl ⟨rfl, by omega, by omega⟩
      · apply hnot; rw [unionRel_cons]; exact Or.inl ⟨rfl, by omega, by omega⟩
      · omega
      · omega
      · omega
    · rw [refinedLitTS_step_iff] at htr
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false] at hunion
      rcases htr with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hC₁_21 : C₁ 21 := by
    dsimp only [C₁]
    rw [coverageFormula_iff, hstep_eq]
    refine Or.inr ?_
    rintro ⟨x', x'', htr, rfl | hunion, hnot⟩
    · rw [refinedLitTS_step_iff] at htr
      rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · omega
      · omega
      · omega
      · apply hnot; rw [unionRel_cons, unionRel_cons]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [refinedLitTS_step_iff] at htr
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false] at hunion
      rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> omega
  have hC₁_0 : C₁ 0 := by
    simp only [C₁, coverageFormula_iff, TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
      refinedLitTS_sink_iff]
    exact Or.inl (by omega)
  have hnotC₁_22 : ¬ C₁ 22 := by
    dsimp only [C₁]
    rw [coverageFormula_iff, hstep_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, refinedLitTS_sink_iff]
    rintro (h | hnot)
    · omega
    · apply hnot
      refine ⟨21, 21, (refinedLitTS_step_iff 22 21).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        Or.inl rfl, ?_⟩
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false]
      rintro (h | h) <;> omega
  have hnotC₁_5 : ¬ C₁ 5 := by
    dsimp only [C₁]
    rw [coverageFormula_iff, hstep_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, refinedLitTS_sink_iff]
    rintro (h | hnot)
    · omega
    · apply hnot
      refine ⟨5, 5, (refinedLitTS_step_iff 5 5).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inl rfl, ?_⟩
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false]
      rintro (h | h) <;> omega
  have hnotC₁ : ({ refinedLitTS.toSinkSafetyProblem with bad := { x | ¬ C₁ x } } :
      SafetyProblem ℤ).HasBadTrace 0 := by
    rw [SafetyProblem.hasBadTrace_iff]
    simp only [TransitionSystem.toSinkSafetyProblem_init, Set.mem_ofPred_eq, refinedLitTS_init_iff]
    exact ⟨22, 22, Or.inr rfl, Relation.RelatesInSteps.refl 22, hnotC₁_22⟩
  apply SNARefinedExecLiteral.unsafe_push hbad1 hsynth₁ hnotC₁
  -- Iteration 2: subproblem `Psub = ⟨{22}, Tr, C₁⟩` has 1-step trace `22 → 21 ∈ C₁`, synthesizes
  -- `d₃`, covers `{22, 21, 0}`, and pops off the stack.
  set Psub : SafetyProblem ℤ :=
    { init := { x | uncoveredSlice refinedLitTS.toSinkSafetyProblem C₁ 0 x }
      tr := refinedLitTS.toSinkSafetyProblem.tr
      bad := { x | C₁ x } }
  have hPsub_step : Psub.step = refinedLitTS.step := by
    funext a b
    rw [TransitionSystem.step_iff, TransitionSystem.step_iff]
    exact congrArg (fun t ↦ (a, b) ∈ t) refinedLitTS.toSinkSafetyProblem_tr
  have hPsub_init_iff : ∀ x, x ∈ Psub.init ↔ x = 22 := by
    intro x
    rw [Set.mem_ofPred_eq, uncoveredSlice_iff]
    simp only [Relation.RelatesInSteps.zero_iff, TransitionSystem.toSinkSafetyProblem_init,
      refinedLitTS_init_iff]
    constructor
    · rintro ⟨x₀, rfl | rfl, rfl, hnotC⟩
      · exact False.elim (hnotC hC₁_10)
      · rfl
    · rintro rfl
      exact ⟨22, Or.inr rfl, rfl, hnotC₁_22⟩
  have hbad2 : Psub.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff]
    refine ⟨22, 21, (hPsub_init_iff 22).mpr rfl, ?_, ?_⟩
    · rw [hPsub_step]
      exact Relation.RelatesInSteps.single
        ((refinedLitTS_step_iff 22 21).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · rw [Set.mem_ofPred_eq]; exact hC₁_21
  have hntPsub1_iff : ∀ x, ntSet Psub 1 x ↔ x = 10 ∨ x = 5 := by
    intro x
    rw [ntSet_iff, hPsub_step]
    constructor
    · rintro ⟨y, hsteps, hnotC⟩
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x = z := h0.zero
      subst hxz
      rw [refinedLitTS_step_iff] at hstep
      rcases hstep with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hnotC hC₁_21)
      · exact False.elim (hnotC hC₁_0)
    · rintro (rfl | rfl)
      · exact ⟨5, Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 10 5).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)), hnotC₁_5⟩
      · exact ⟨5, Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 5 5).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hnotC₁_5⟩
  let itp₂ : ℤ → ℤ → Prop := fun x x' ↦ d₃ x x' ∨ x = 10 ∨ x = 5 ∨ (x = 21 ∧ x' = 0)
  have hitp₂ : IsCraigInterpolant
      (fun x x' ↦ Relation.RelatesInSteps Psub.step x x' 1)
      (fun x x' ↦ ¬ ntSet Psub 1 x ∧ x' ∉ Psub.bad)
      itp₂ := by
    refine ⟨?_, ?_⟩
    · intro x x' hsteps
      rw [hPsub_step] at hsteps
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x = z := h0.zero
      subst hxz
      rw [refinedLitTS_step_iff] at hstep
      rcases hstep with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro x x' ⟨hitp_s, hnotNT, hnotBad⟩
      rw [hntPsub1_iff] at hnotNT
      change ¬ C₁ x' at hnotBad
      rcases hitp_s with ⟨rfl, rfl | rfl⟩ | rfl | rfl | ⟨rfl, rfl⟩
      · exact hnotBad hC₁_21
      · exact hnotBad hC₁_0
      · exact hnotNT (Or.inl rfl)
      · exact hnotNT (Or.inr rfl)
      · exact hnotBad hC₁_0
  set C₂ := coverageFormula Psub (unionRel [d₁, d₂, d₃])
  have hsynth₂ : TrInvGenStep Psub 1 [d₁, d₂] [d₁, d₂, d₃] C₂ := by
    rw [trInvGenStep_iff]
    refine ⟨itp₂, [d₃], [d₃], hitp₂, isUnderApproxDNF_iff.mpr fun d hd x x' hdx ↦ ?_,
      fun d hd ↦ ?_, rfl, rfl⟩
    · simp only [List.mem_singleton] at hd; subst hd; exact Or.inl hdx
    · simp only [List.mem_singleton] at hd; subst hd; exact ⟨List.mem_singleton.mpr rfl, hwf₃⟩
  have hcov_22_21_0 : ∀ (P : SafetyProblem ℤ),
      P.tr = refinedLitTS.tr →
      ∀ x, (x = 22 ∨ x = 21 ∨ x = 0) → coverageFormula P (unionRel [d₁, d₂, d₃]) x := by
    intro P htrEq x hx
    have hstepEq : P.step = refinedLitTS.step := by
      funext a b
      rw [TransitionSystem.step_iff, TransitionSystem.step_iff]
      exact congrArg (fun t ↦ (a, b) ∈ t) htrEq
    rw [coverageFormula_iff, hstepEq]
    refine Or.inr ?_
    rintro ⟨x', x'', htr, rfl | hunion, hnot⟩
    · rw [refinedLitTS_step_iff] at htr
      rcases hx with rfl | rfl | rfl
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · omega
        · omega
        · apply hnot; rw [unionRel_cons, unionRel_cons, unionRel_cons]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        · omega
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · omega
        · omega
        · omega
        · apply hnot; rw [unionRel_cons, unionRel_cons]
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · rw [refinedLitTS_step_iff] at htr
      rw [unionRel_cons, unionRel_cons, unionRel_cons, unionRel_nil, or_false] at hunion
      rcases hx with rfl | rfl | rfl
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · omega
        · omega
        · rcases hunion with ⟨h, _, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · omega
          · apply hnot; rw [unionRel_cons, unionRel_cons, unionRel_cons]
            exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
          · omega
        · omega
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · omega
        · omega
        · omega
        · rcases hunion with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hsafe₂ : ({ Psub with bad := { x | ¬ C₂ x } } :
      SafetyProblem ℤ).IsInductiveInvariant (fun x ↦ x = 22 ∨ x = 21 ∨ x = 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; exact Or.inl ((hPsub_init_iff x).mp hx)
    · intro x x' hx htr
      rw [hPsub_step, refinedLitTS_step_iff] at htr
      rcases hx with rfl | rfl | rfl
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> omega
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> omega
      · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · intro x hx hnot
      exact hnot (hcov_22_21_0 Psub refinedLitTS.toSinkSafetyProblem_tr x hx)
  apply SNARefinedExecLiteral.unsafe_pop_continue hbad2 hsynth₂ hsafe₂
  -- Iteration 3: `Pbot = blockTermLiteral refinedLitTS.toSinkSafetyProblem 1` has `init = {22}`
  -- because `while i > 0` dropped `10`! Now `[d₁, d₂, d₃]` proves `Pbot` terminating.
  set Pbot := blockTermLiteral refinedLitTS.toSinkSafetyProblem 1
  have hPbot_eq : Pbot = { refinedLitTS.toSinkSafetyProblem with
      init := { x | x ∈ refinedLitTS.toSinkSafetyProblem.init ∧
        ¬ traceSlice refinedLitTS.toSinkSafetyProblem 1 0 x } } :=
    blockTermLiteral_of_le_one refinedLitTS.toSinkSafetyProblem (le_refl 1)
  have hPbot_init_iff : ∀ x, x ∈ Pbot.init ↔ x = 22 := by
    intro x
    rw [hPbot_eq]
    simp only [Set.mem_ofPred_eq, TransitionSystem.toSinkSafetyProblem_init, traceSlice_zero_iff,
      hstep_eq, TransitionSystem.toSinkSafetyProblem_bad, refinedLitTS_init_iff,
      refinedLitTS_sink_iff]
    constructor
    · rintro ⟨rfl | rfl, hnotS0⟩
      · exfalso
        exact hnotS0 ⟨Or.inl rfl, 0, Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 10 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)), by omega⟩
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro ⟨_, y, hsteps, hsink⟩
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hz : (22 : ℤ) = z := h0.zero
      subst hz
      rw [refinedLitTS_step_iff] at hstep
      rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> omega
  have hPbot_tr : Pbot.tr = refinedLitTS.tr := by
    rw [hPbot_eq]; exact refinedLitTS.toSinkSafetyProblem_tr
  have hPbot_step : Pbot.step = refinedLitTS.step := by
    funext x x'
    rw [TransitionSystem.step_iff, TransitionSystem.step_iff]
    exact congrArg (fun t ↦ (x, x') ∈ t) hPbot_tr
  have hbad3 : Pbot.HasBadTrace 2 := by
    rw [SafetyProblem.hasBadTrace_iff]
    refine ⟨22, 0, (hPbot_init_iff 22).mpr rfl, ?_, ?_⟩
    · rw [hPbot_step]
      exact Relation.RelatesInSteps.tail 22 21 0 1
        (Relation.RelatesInSteps.single
          ((refinedLitTS_step_iff 22 21).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        ((refinedLitTS_step_iff 21 0).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · rw [hPbot_eq, TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq]
      exact (refinedLitTS_sink_iff 0).mpr (by omega)
  set C₃ := coverageFormula Pbot (unionRel [d₁, d₂, d₃])
  have hsynth3 : TrInvGenStep Pbot 2 [d₁, d₂, d₃] [d₁, d₂, d₃] C₃ := by
    rw [trInvGenStep_iff]
    refine ⟨fun x x' ↦ Relation.RelatesInSteps Pbot.step x x' 2, [], [], ?_, ?_, ?_,
      (List.append_nil _).symm, rfl⟩
    · exact ⟨fun _ _ h ↦ h, ntSet_interpolation_unsat Pbot 2⟩
    · exact isUnderApproxDNF_iff.mpr (fun _ hd ↦ by cases hd)
    · exact fun _ hd ↦ by cases hd
  refine SNARefinedExecLiteral.unsafe_term hbad3 hsynth3
    (invC := fun x ↦ x = 22 ∨ x = 21 ∨ x = 0) ⟨?_, ?_, ?_⟩
  · intro x hx; exact Or.inl ((hPbot_init_iff x).mp hx)
  · intro x x' hx htr
    rw [hPbot_step, refinedLitTS_step_iff] at htr
    rcases hx with rfl | rfl | rfl
    · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> omega
    · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> omega
    · rcases htr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro x hx hnot
    exact hnot (hcov_22_21_0 Pbot hPbot_tr x hx)

/-! ## 3. Missing Recurrent-Set Nonemptiness Guard (`main.tex:521, 929, 1122`) -/

/-- Simple terminating 1-variable LIA transition system with nonempty initial state `x = 0` and a
single deterministic transition `0 → 1` to sink `1`. -/
def oneStepTS : TransitionSystem ℤ where
  init := { x | x = 0 }
  tr := { p | p.1 = 0 ∧ p.2 = 1 }

private theorem oneStepTS_init_iff (x : ℤ) : x ∈ oneStepTS.init ↔ x = 0 := by
  simp [oneStepTS]

private theorem oneStepTS_step_iff (x x' : ℤ) : oneStepTS.step x x' ↔ x = 0 ∧ x' = 1 := by
  rw [TransitionSystem.step_iff]
  simp [oneStepTS, Set.mem_ofPred_eq]

/-- Exact sink characterization for `oneStepTS`: `Sink(x) ↔ x ≠ 0`. -/
theorem oneStepTS_sink_iff (x : ℤ) : oneStepTS.sink x ↔ x ≠ 0 := by
  rw [TransitionSystem.sink_iff]
  simp only [oneStepTS_step_iff]
  constructor
  · intro h h0
    exact h ⟨1, h0, rfl⟩
  · intro hne ⟨_, h0, _⟩
    exact hne h0

/-- `oneStepTS` is terminating (and bounded-terminating). -/
theorem oneStepTS_terminating : oneStepTS.Terminating ∧ oneStepTS.BoundedTerminating := by
  have hbdd : oneStepTS.BoundedTerminating := by
    rw [TransitionSystem.boundedTerminating_iff]
    intro s₀ _
    refine ⟨2, ?_⟩
    rintro ⟨s₂, hsteps⟩
    obtain ⟨s₁, h1, hstep2⟩ := hsteps.succ
    obtain ⟨s₀', h0, hstep1⟩ := h1.succ
    rw [oneStepTS_step_iff] at hstep1 hstep2
    omega
  exact ⟨oneStepTS.terminating_of_boundedTerminating hbdd, hbdd⟩

/-- On `oneStepTS`, repaired `blockTerm` and literal `blockTermLiteral` both reduce `Init` to
`False` (showing that the missing nonemptiness guard at lines 521, 929, 1122 is independent of the
`while i > 0` bug). -/
private theorem oneStepTS_blockTerm_init_false :
    ∀ x, x ∉ (blockTermLiteral oneStepTS.toSinkSafetyProblem 1).init := by
  have hP₁ := blockTermLiteral_of_le_one oneStepTS.toSinkSafetyProblem (le_refl 1)
  have hstep_eq : oneStepTS.toSinkSafetyProblem.step = oneStepTS.step :=
    congrArg TransitionSystem.step oneStepTS.toSinkSafetyProblem_toTransitionSystem
  intro x hx
  rw [hP₁, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨hinit, hnotS0⟩
  rw [TransitionSystem.toSinkSafetyProblem_init, oneStepTS_init_iff] at hinit
  apply hnotS0
  rw [traceSlice_zero_iff, TransitionSystem.toSinkSafetyProblem_init,
    TransitionSystem.toSinkSafetyProblem_bad, hstep_eq, oneStepTS_init_iff]
  exact ⟨hinit, 1, Relation.RelatesInSteps.single ((oneStepTS_step_iff x 1).mpr ⟨hinit, rfl⟩),
    by simpa [Set.mem_ofPred_eq] using (oneStepTS_sink_iff 1).mpr (by omega)⟩

/-- `oneStepTS` admits a 1-step trace `0 → 1` to its sink states. -/
private theorem oneStepTS_hasBadTrace_one : oneStepTS.toSinkSafetyProblem.HasBadTrace 1 := by
  have hstep_eq : oneStepTS.toSinkSafetyProblem.step = oneStepTS.step :=
    congrArg TransitionSystem.step oneStepTS.toSinkSafetyProblem_toTransitionSystem
  rw [SafetyProblem.hasBadTrace_iff, TransitionSystem.toSinkSafetyProblem_init,
    TransitionSystem.toSinkSafetyProblem_bad, hstep_eq]
  simp only [oneStepTS_init_iff]
  exact ⟨0, 1, rfl, Relation.RelatesInSteps.single ((oneStepTS_step_iff 0 1).mpr ⟨rfl, rfl⟩),
    by simpa [Set.mem_ofPred_eq] using (oneStepTS_sink_iff 1).mpr (by omega)⟩

/-- Empty-DNF `TrInvGenStep` on `oneStepTS`, leaving `0` uncovered. -/
private theorem oneStepTS_empty_trInvGen :
    TrInvGenStep oneStepTS.toSinkSafetyProblem 1 [] []
      (coverageFormula oneStepTS.toSinkSafetyProblem (unionRel [])) ∧
    ¬ coverageFormula oneStepTS.toSinkSafetyProblem (unionRel []) 0 := by
  have hstep_eq : oneStepTS.toSinkSafetyProblem.step = oneStepTS.step :=
    congrArg TransitionSystem.step oneStepTS.toSinkSafetyProblem_toTransitionSystem
  refine ⟨?_, ?_⟩
  · rw [trInvGenStep_iff]
    refine ⟨fun x x' ↦ Relation.RelatesInSteps oneStepTS.toSinkSafetyProblem.step x x' 1,
      [], [], ⟨fun _ _ h ↦ h, ntSet_interpolation_unsat oneStepTS.toSinkSafetyProblem 1⟩,
      ?_, ?_, rfl, rfl⟩
    · exact isUnderApproxDNF_iff.mpr (fun _ hd ↦ by cases hd)
    · exact fun _ hd ↦ by cases hd
  · rw [coverageFormula_iff, hstep_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, oneStepTS_sink_iff,
      unionRel_nil]
    rintro (hne | hnot)
    · exact hne rfl
    · exact hnot ⟨1, 1, (oneStepTS_step_iff 0 1).mpr ⟨rfl, rfl⟩, Or.inl rfl, id⟩

/-- Disproof of literal Lemma 1 (`main.tex:521`) without `∃ x, φ x ∧ x ∈ P.init`: on `oneStepTS`,
literal Algorithm 1 blocks `x = 0` from `Init` and then accepts the empty invariant `φ = ⊥`,
returning `NONTERM` on a terminating system. -/
theorem snaLiteral_unsound_nonterm_counterexample :
    SNAReturnsLiteral oneStepTS .nonterm ∧ oneStepTS.Terminating := by
  refine ⟨?_, oneStepTS_terminating.1⟩
  rw [snaReturnsLiteral_iff]
  apply SNAExecLiteral.unsafe_step oneStepTS_hasBadTrace_one
  exact SNAExecLiteral.safe_nonterm (φ := fun _ ↦ False)
    ⟨fun x hx ↦ False.elim (oneStepTS_blockTerm_init_false x hx),
     fun _ _ h _ ↦ h, fun _ h _ ↦ h⟩
    (fun _ h ↦ False.elim h)

/-- Disproof of literal Lemma 4 (`main.tex:929`) without `∃ x, φ x ∧ x ∈ P.init`: on `oneStepTS`,
literal Algorithm 4 returns `NONTERM` on a terminating system. -/
theorem snaTermLiteral_unsound_nonterm_counterexample :
    SNATermReturnsLiteral oneStepTS .nonterm ∧ oneStepTS.Terminating := by
  refine ⟨?_, oneStepTS_terminating.1⟩
  rw [snaTermReturnsLiteral_iff]
  set C₁ := coverageFormula oneStepTS.toSinkSafetyProblem (unionRel [])
  obtain ⟨hsynth1, hnotC₁_0⟩ := oneStepTS_empty_trInvGen
  have hnotC₁ : ({ oneStepTS.toSinkSafetyProblem with bad := { x | ¬ C₁ x } } :
      SafetyProblem ℤ).HasBadTrace 0 := by
    rw [SafetyProblem.hasBadTrace_iff]
    simp only [TransitionSystem.toSinkSafetyProblem_init, Set.mem_ofPred_eq, oneStepTS_init_iff]
    exact ⟨0, 0, rfl, Relation.RelatesInSteps.refl 0, hnotC₁_0⟩
  apply SNATermExecLiteral.unsafe_continue oneStepTS_hasBadTrace_one hsynth1 hnotC₁
  exact SNATermExecLiteral.safe_nonterm (φ := fun _ ↦ False)
    ⟨fun x hx ↦ False.elim (oneStepTS_blockTerm_init_false x hx),
     fun _ _ h _ ↦ h, fun _ h _ ↦ h⟩
    (fun _ h ↦ False.elim h)

/-- Disproof of literal Lemma 6 (`main.tex:1122`) without `∃ x, φ x ∧ x ∈ P.init`: on `oneStepTS`,
literal Algorithm 5 returns `NONTERM` on a terminating system. -/
theorem snaRefinedLiteral_unsound_nonterm_counterexample :
    SNARefinedReturnsLiteral oneStepTS .nonterm ∧ oneStepTS.Terminating := by
  refine ⟨?_, oneStepTS_terminating.1⟩
  rw [snaRefinedReturnsLiteral_iff]
  set C₁ := coverageFormula oneStepTS.toSinkSafetyProblem (unionRel [])
  obtain ⟨hsynth1, hnotC₁_0⟩ := oneStepTS_empty_trInvGen
  have hC₁_1 : C₁ 1 := by
    simp only [C₁, coverageFormula_iff, TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
      oneStepTS_sink_iff]
    exact Or.inl (by omega)
  have hnotC₁ : ({ oneStepTS.toSinkSafetyProblem with bad := { x | ¬ C₁ x } } :
      SafetyProblem ℤ).HasBadTrace 0 := by
    rw [SafetyProblem.hasBadTrace_iff]
    simp only [TransitionSystem.toSinkSafetyProblem_init, Set.mem_ofPred_eq, oneStepTS_init_iff]
    exact ⟨0, 0, rfl, Relation.RelatesInSteps.refl 0, hnotC₁_0⟩
  apply SNARefinedExecLiteral.unsafe_push oneStepTS_hasBadTrace_one hsynth1 hnotC₁
  -- Iteration 2: subproblem `Psub` synthesizes `d = (x = 0 ∧ x' = 1)`, covers all states, and pops.
  set Psub : SafetyProblem ℤ :=
    { init := { x | uncoveredSlice oneStepTS.toSinkSafetyProblem C₁ 0 x }
      tr := oneStepTS.toSinkSafetyProblem.tr
      bad := { x | C₁ x } }
  have hPsub_step : Psub.step = oneStepTS.step := by
    funext a b
    rw [TransitionSystem.step_iff, TransitionSystem.step_iff]
    exact congrArg (fun t ↦ (a, b) ∈ t) oneStepTS.toSinkSafetyProblem_tr
  have hbad2 : Psub.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff]
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, uncoveredSlice_iff]
      refine ⟨0, ?_, Relation.RelatesInSteps.refl 0, hnotC₁_0⟩
      rw [TransitionSystem.toSinkSafetyProblem_init, oneStepTS_init_iff]
    · rw [hPsub_step]
      exact Relation.RelatesInSteps.single ((oneStepTS_step_iff 0 1).mpr ⟨rfl, rfl⟩)
    · rw [Set.mem_ofPred_eq]; exact hC₁_1
  let d : ℤ → ℤ → Prop := fun x x' ↦ x = 0 ∧ x' = 1
  have hwf_d : IsWellFoundedRel d :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨fun x ↦ -x, 0,
        fun _ _ h ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩⟩)
  set C₂ := coverageFormula Psub (unionRel [d])
  have hsynth2 : TrInvGenStep Psub 1 [] [d] C₂ := by
    rw [trInvGenStep_iff]
    refine ⟨fun x x' ↦ Relation.RelatesInSteps Psub.step x x' 1, [d], [d],
      ⟨fun _ _ h ↦ h, ntSet_interpolation_unsat Psub 1⟩,
      isUnderApproxDNF_iff.mpr fun e he x x' hex ↦ ?_,
      fun e he ↦ ?_, rfl, rfl⟩
    · simp only [List.mem_singleton] at he; subst he
      rw [hPsub_step]
      exact Relation.RelatesInSteps.single ((oneStepTS_step_iff x x').mpr hex)
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨List.mem_singleton.mpr rfl, hwf_d⟩
  have hsafe2 : ({ Psub with bad := { x | ¬ C₂ x } } :
      SafetyProblem ℤ).IsInductiveInvariant (fun _ ↦ True) := by
    refine ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun x _ hnot ↦ hnot ?_⟩
    dsimp only [C₂]
    rw [coverageFormula_iff, hPsub_step]
    refine Or.inr ?_
    rintro ⟨x', x'', htr, rfl | hunion, hnotInv⟩
    · apply hnotInv; rw [unionRel_cons]
      exact Or.inl ((oneStepTS_step_iff x x').mp htr)
    · rw [unionRel_cons, unionRel_nil, or_false] at hunion
      rw [oneStepTS_step_iff] at htr
      rcases htr with ⟨_, hx'1⟩
      rcases hunion with ⟨hx'0, _⟩
      omega
  apply SNARefinedExecLiteral.unsafe_pop_continue hbad2 hsynth2 hsafe2
  -- Iteration 3: `Pbot` has `Init = ⊥`, so `φ = ⊥` vacuously passes literal line 1122!
  exact SNARefinedExecLiteral.safe_nonterm (φ := fun _ ↦ False)
    ⟨fun x hx ↦ False.elim (oneStepTS_blockTerm_init_false x hx),
     fun _ _ h _ ↦ h, fun _ h _ ↦ h⟩
    (fun _ h ↦ False.elim h)

/-! ## 4. Worked Example Notes (`main.tex:736`, `main.tex:818`) -/

/-- Note on Example 2 (`Ex:Tn`, `main.tex:736`): `x = 2` belongs to `NT¹`, disproving the printed
conjunction `x > 1 ∧ x < -10` (the exact formula is the disjunction `x > 1 ∨ x < -10`, proved in
`exTn_nt1_iff`). -/
theorem exTn_nt1_conjunction_counterexample :
    ntSet exTn.toSinkSafetyProblem 1 2 ∧ ¬ ((2 : ℤ) > 1 ∧ (2 : ℤ) < -10) := by
  refine ⟨(exTn_nt1_iff 2).mpr (Or.inl (by omega)), by omega⟩

/-- Note on Example 3 (`Ex:C`, `main.tex:818`): the stated interpolant
`itp(x, x') := x' < x ∧ (x > 0 ∨ x < -10)` is jointly satisfiable with
`¬ NT¹(x) ∧ ¬ Sink(x')` at `(x = 1, x' = -11)`. -/
theorem exC_interpolant_sat_counterexample :
    let itp : ℤ → ℤ → Prop := fun x x' ↦ x' < x ∧ (x > 0 ∨ x < -10)
    itp 1 (-11) ∧ ¬ ntSet exTn.toSinkSafetyProblem 1 1 ∧ ¬ exTn.sink (-11) := by
  refine ⟨⟨by omega, Or.inl (by omega)⟩, ?_, ?_⟩
  · rw [exTn_nt1_iff]; omega
  · rw [exTn_sink_iff]; omega

end Papers.arxiv_2608_08857
