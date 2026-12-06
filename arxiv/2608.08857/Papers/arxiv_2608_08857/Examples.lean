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

public import Papers.arxiv_2608_08857.Algorithms

/-!
# Worked Paper Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes all four LIA transition-system examples from Britikov, Blicha,
Fedyukovich, and Sharygina (`arXiv:2608.08857v1`), simultaneously serving as concrete
intended-domain non-vacuity witnesses on infinite-state LIA systems (`ℤ` and `ℤ × ℤ`) for all
headline algorithms and soundness lemmas:

- **Example 1 (`Ex:SNA`, `main.tex:601-638`)**:
  - `exSNA`: nonterminating 1-variable LIA system (`Init = ⊤`, `Tr = (x' = x - 1 ∨ x' = x - 2) ∧
    x ≠ 0`), proving `SNAReturns exSNA .nonterm` and `exSNA.Nonterminating`.
  - `exSNATerm`: terminating modification (`x > 0`), proved terminating via `lemma_term` using
    `TrInv(x, x') := x' < x ∧ x > 0`.
- **Examples 2, 3, and 4a (`Ex:Tn`, `Ex:C`, `main.tex:727-740`, `816-822`, `964-980`)**:
  - `exTn`: `Init(x) := x > 0`, `Tr(x, x') := (x' = x - 1 ∨ x' = x - 2) ∧ (x > 0 ∨ x < -10)`.
  - Proves exact sink formula, exact `NT¹(x) ↔ x > 1 ∨ x < -10`, exact coverage formula
    `C(x) ↔ (x ≥ -10 ∧ x ≤ 0) ∨ x > 0`, `SNATermReturns exTn .term`, `exTn.Terminating`, and
    `exTn.BoundedTerminating`.
- **Example 4b (`main.tex:981-1009`, two-variable limitation & Algorithm 5 resolution)**:
  - `exTwoVar`: state space `ℤ × ℤ`, `Init(x, u) := u < 10 ∧ x > 0`, proving `exTwoVar.Terminating`
    and `exTwoVar.BoundedTerminating` via a 2-disjunct disjunctively well-founded transition
    invariant and exhibiting an explicit execution `SNARefinedReturns exTwoVar .term`.
- **Non-vacuity witnesses for Lemmas 4 & 6**: `exSNANeg` (`ℤ`), proving
  `SNATermReturns exSNANeg .nonterm` and `SNARefinedReturns exSNANeg .nonterm`.
-/

public section

namespace Papers.arxiv_2608_08857

/-! ## Example 1 (`Ex:SNA`, `main.tex:601-638`) -/

/-- Example 1a (`Ex:SNA`, `main.tex:602-606`): `Init(x) := True`,
`Tr(x, x') := (x' = x - 1 ∨ x' = x - 2) ∧ x ≠ 0`. -/
def exSNA : TransitionSystem ℤ where
  init := Set.univ
  tr := { p | (p.2 = p.1 - 1 ∨ p.2 = p.1 - 2) ∧ p.1 ≠ 0 }

private theorem exSNA_init_iff (x : ℤ) : x ∈ exSNA.init ↔ True := by
  simp [exSNA]

private theorem exSNA_step_iff (x x' : ℤ) :
    exSNA.step x x' ↔ (x' = x - 1 ∨ x' = x - 2) ∧ x ≠ 0 := by
  rw [TransitionSystem.step_iff]
  simp [exSNA, Set.mem_ofPred_eq]

/-- Exact sink characterization for `exSNA` (`main.tex:605`): `Sink(x) ↔ x = 0`. -/
theorem exSNA_sink_iff (x : ℤ) : exSNA.sink x ↔ x = 0 := by
  rw [TransitionSystem.sink_iff]
  simp only [exSNA_step_iff]
  constructor
  · intro h
    by_contra hne
    exact h ⟨x - 1, Or.inl rfl, hne⟩
  · rintro rfl ⟨_, _, hne⟩
    exact hne rfl

/-- Algorithm 1 (`Alg:SNA`) returns `NONTERM` on `exSNA` in two `blockTerm` iterations
(`main.tex:609-614`), serving as a concrete non-vacuity witness for Lemma 1 (`Lem:NONTERM`). -/
theorem exSNA_snaReturns_nonterm : SNAReturns exSNA .nonterm := by
  rw [snaReturns_iff]
  -- Iteration 1: 0-step trace at `x = 0` blocks `x = 0` from `Init`.
  have hbad0 : exSNA.toSinkSafetyProblem.HasBadTrace 0 := by
    rw [SafetyProblem.hasBadTrace_iff, TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad]
    refine ⟨0, 0, (exSNA_init_iff 0).mpr trivial, Relation.RelatesInSteps.refl 0, ?_⟩
    simpa [Set.mem_ofPred_eq] using (exSNA_sink_iff 0).mpr rfl
  apply SNAExec.unsafe_step hbad0
  set P₁ := blockTerm exSNA.toSinkSafetyProblem 0
  have hP₁_eq : P₁ = { exSNA.toSinkSafetyProblem with
      init := { x | x ∈ exSNA.toSinkSafetyProblem.init ∧
        ¬ traceSlice exSNA.toSinkSafetyProblem 0 0 x } } :=
    blockTerm_zero exSNA.toSinkSafetyProblem
  have hP₁_init : ∀ x, x ∈ P₁.init ↔ x ≠ 0 := by
    intro x
    rw [hP₁_eq]
    simp only [Set.mem_ofPred_eq, traceSlice_zero_iff, Relation.RelatesInSteps.zero_iff,
      TransitionSystem.toSinkSafetyProblem_init, TransitionSystem.toSinkSafetyProblem_bad,
      exSNA_init_iff, exSNA_sink_iff]
    constructor
    · rintro ⟨_, hnot⟩ hx0
      exact hnot ⟨trivial, 0, hx0, rfl⟩
    · intro hne
      exact ⟨trivial, fun ⟨_, _, hxy, hy0⟩ ↦ hne (hxy.trans hy0)⟩
  have hP₁_tr : P₁.tr = exSNA.tr := by rw [hP₁_eq]; exact exSNA.toSinkSafetyProblem_tr
  have hP₁_step : ∀ x x', P₁.step x x' ↔ (x' = x - 1 ∨ x' = x - 2) ∧ x ≠ 0 := by
    intro x x'
    rw [TransitionSystem.step_iff, hP₁_tr]
    exact (TransitionSystem.step_iff exSNA x x').symm.trans (exSNA_step_iff x x')
  have hP₁_bad : ∀ x, x ∈ P₁.bad ↔ x = 0 := by
    intro x
    rw [hP₁_eq, TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exSNA_sink_iff]
  -- Iteration 2: 1-step trace `1 → 0` blocks `x' = 0` from `Tr` (since `1 → -1` avoids `S₁`).
  have hbad1 : P₁.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff]
    refine ⟨1, 0, (hP₁_init 1).mpr (by omega), ?_, (hP₁_bad 0).mpr rfl⟩
    exact Relation.RelatesInSteps.single ((hP₁_step 1 0).mpr ⟨Or.inl (by omega), by omega⟩)
  apply SNAExec.unsafe_step hbad1
  set P₂ := blockTerm P₁ 1
  have hS₁ : ∀ x, traceSlice P₁ 1 1 x ↔ x = 0 := by
    intro x
    rw [traceSlice_iff]
    simp only [Nat.sub_self, Relation.RelatesInSteps.zero_iff, hP₁_bad]
    constructor
    · rintro ⟨_, y, rfl, hy0⟩; exact hy0
    · rintro rfl
      refine ⟨⟨1, (hP₁_init 1).mpr (by omega), ?_⟩, 0, rfl, rfl⟩
      exact Relation.RelatesInSteps.single ((hP₁_step 1 0).mpr ⟨Or.inl (by omega), by omega⟩)
  have hS₀_1 : traceSlice P₁ 1 0 1 := by
    rw [traceSlice_zero_iff]
    refine ⟨(hP₁_init 1).mpr (by omega), 0, ?_, (hP₁_bad 0).mpr rfl⟩
    exact Relation.RelatesInSteps.single ((hP₁_step 1 0).mpr ⟨Or.inl (by omega), by omega⟩)
  have hsat : ∃ x x', traceSlice P₁ 1 0 x ∧ P₁.step x x' ∧ ¬ traceSlice P₁ 1 1 x' := by
    refine ⟨1, -1, hS₀_1, (hP₁_step 1 (-1)).mpr ⟨Or.inr (by omega), by omega⟩, ?_⟩
    rw [hS₁]; omega
  have hP₂_eq : P₂ = { P₁ with
      tr := { p | P₁.step p.1 p.2 ∧ ¬ traceSlice P₁ 1 1 p.2 } } :=
    blockTerm_one_of_sat P₁ hsat
  -- Iteration 3: `Inv(x) := x ≠ 0` is an inductive invariant and recurrent set for `P₂`.
  refine SNAExec.safe_nonterm (φ := fun x ↦ x ≠ 0) ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hP₂_eq] at hx
      exact (hP₁_init x).mp hx
    · intro x x' _ htr
      rw [TransitionSystem.step_iff, hP₂_eq, Set.mem_ofPred_eq] at htr
      exact fun hx'0 ↦ htr.2 ((hS₁ x').mpr hx'0)
    · intro x hx hbad
      rw [hP₂_eq] at hbad
      rw [hP₁_bad] at hbad
      exact hx hbad
  · intro x hx
    by_cases hx1 : x = 1
    · refine ⟨-1, ?_⟩
      change (x, (-1 : ℤ)) ∈ P₂.tr
      rw [hP₂_eq, Set.mem_ofPred_eq]
      exact ⟨(hP₁_step x (-1)).mpr ⟨Or.inr (by omega), by omega⟩, by rw [hS₁]; omega⟩
    · refine ⟨x - 1, ?_⟩
      change (x, x - 1) ∈ P₂.tr
      rw [hP₂_eq, Set.mem_ofPred_eq]
      exact ⟨(hP₁_step x (x - 1)).mpr ⟨Or.inl rfl, hx⟩, by rw [hS₁]; omega⟩
  · refine ⟨-1, by omega, ?_⟩
    rw [hP₂_eq]
    exact (hP₁_init (-1)).mpr (by omega)

/-- `exSNA` is nonterminating, deduced directly from `lemma_nonterm`. -/
theorem exSNA_nonterminating : exSNA.Nonterminating :=
  lemma_nonterm exSNA_snaReturns_nonterm

/-- Example 1b (`Ex:SNA`, `main.tex:616-635`): terminating modification
`Tr(x, x') := (x' = x - 1 ∨ x' = x - 2) ∧ x > 0`. -/
def exSNATerm : TransitionSystem ℤ where
  init := Set.univ
  tr := { p | (p.2 = p.1 - 1 ∨ p.2 = p.1 - 2) ∧ p.1 > 0 }

private theorem exSNATerm_step_iff (x x' : ℤ) :
    exSNATerm.step x x' ↔ (x' = x - 1 ∨ x' = x - 2) ∧ x > 0 := by
  rw [TransitionSystem.step_iff]
  simp [exSNATerm, Set.mem_ofPred_eq]

/-- `exSNATerm` is terminating via `lemma_term` with `TrInv(x, x') := x' < x ∧ x > 0`
(`main.tex:634-635`). -/
theorem exSNATerm_terminating : exSNATerm.Terminating := by
  let trInv : ℤ → ℤ → Prop := fun x x' ↦ x' < x ∧ x > 0
  have hwf : IsWellFoundedRel trInv :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 0, fun _ _ h ↦ ⟨by dsimp [id]; omega, h.1⟩⟩)
  refine lemma_term (C := fun _ ↦ True) (fun _ _ ↦ trivial)
    (isDisjunctivelyWellFounded_of_isWellFoundedRel hwf) ?_ ?_
  · intro x x' _ hstep
    rcases (exSNATerm_step_iff x x').mp hstep with ⟨_, hpos⟩
    exact ⟨by omega, hpos⟩
  · intro x x' x'' _ hstep ⟨hlt, _⟩
    rcases (exSNATerm_step_iff x x').mp hstep with ⟨_, hpos⟩
    exact ⟨by omega, hpos⟩

/-! ## Examples 2, 3, and 4a (`Ex:Tn`, `Ex:C`, `main.tex:727-740, 816-822, 964-980`) -/

/-- Example 2/3/4a (`Ex:Tn`, `main.tex:733-735`): `Init(x) := x > 0`,
`Tr(x, x') := (x' = x - 1 ∨ x' = x - 2) ∧ (x > 0 ∨ x < -10)`. -/
def exTn : TransitionSystem ℤ where
  init := { x | x > 0 }
  tr := { p | (p.2 = p.1 - 1 ∨ p.2 = p.1 - 2) ∧ (p.1 > 0 ∨ p.1 < -10) }

private theorem exTn_init_iff (x : ℤ) : x ∈ exTn.init ↔ x > 0 := by
  simp [exTn, Set.mem_ofPred_eq]

private theorem exTn_step_iff (x x' : ℤ) :
    exTn.step x x' ↔ (x' = x - 1 ∨ x' = x - 2) ∧ (x > 0 ∨ x < -10) := by
  rw [TransitionSystem.step_iff]
  simp [exTn, Set.mem_ofPred_eq]

/-- `exTn` is finitely branching (each state has at most 2 successors). -/
theorem exTn_finitelyBranching : exTn.FinitelyBranching := by
  rw [TransitionSystem.finitelyBranching_iff]
  intro x
  refine (Finset.finite_toSet {x - 1, x - 2}).subset ?_
  intro x' hx'
  rw [Set.mem_ofPred_eq, exTn_step_iff] at hx'
  simpa using hx'.1

/-- Exact sink characterization for `exTn` (`main.tex:735`): `Sink(x) ↔ x ≤ 0 ∧ x ≥ -10`. -/
theorem exTn_sink_iff (x : ℤ) : exTn.sink x ↔ x ≤ 0 ∧ x ≥ -10 := by
  rw [TransitionSystem.sink_iff]
  simp only [exTn_step_iff]
  constructor
  · intro h
    by_contra hnot
    have hor : x > 0 ∨ x < -10 := by omega
    exact h ⟨x - 1, Or.inl rfl, hor⟩
  · rintro ⟨h1, h2⟩ ⟨_, _, hor⟩
    omega

/-- Exact 1-step `NT¹` formula for `exTn`: `NT¹(x) ↔ x > 1 ∨ x < -10`. -/
theorem exTn_nt1_iff (x : ℤ) : ntSet exTn.toSinkSafetyProblem 1 x ↔ x > 1 ∨ x < -10 := by
  rw [ntSet_iff]
  have hstep_eq : exTn.toSinkSafetyProblem.step = exTn.step :=
    congrArg TransitionSystem.step exTn.toSinkSafetyProblem_toTransitionSystem
  rw [hstep_eq]
  simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exTn_sink_iff]
  constructor
  · rintro ⟨y, hsteps, hnotSink⟩
    obtain ⟨z, h0, hstep⟩ := hsteps.succ
    have hxz : x = z := h0.zero
    subst hxz
    rw [exTn_step_iff] at hstep
    rcases hstep with ⟨rfl | rfl, hpos | hneg⟩ <;> omega
  · rintro (hgt | hlt)
    · refine ⟨x - 1, Relation.RelatesInSteps.single
        ((exTn_step_iff x (x - 1)).mpr ⟨Or.inl rfl, Or.inl (by omega)⟩), by omega⟩
    · refine ⟨x - 1, Relation.RelatesInSteps.single
        ((exTn_step_iff x (x - 1)).mpr ⟨Or.inl rfl, Or.inr hlt⟩), by omega⟩

/-- Exact coverage formula for `exTn` with `TrInv(x, x') := x' < x ∧ x > 0` (`main.tex:821`):
`C(x) ↔ (x ≥ -10 ∧ x ≤ 0) ∨ x > 0`. -/
theorem exTn_coverage_iff (x : ℤ) :
    coverageFormula exTn.toSinkSafetyProblem (fun a b ↦ b < a ∧ a > 0) x ↔
      (x ≥ -10 ∧ x ≤ 0) ∨ x > 0 := by
  rw [coverageFormula_iff]
  have hstep_eq : exTn.toSinkSafetyProblem.step = exTn.step :=
    congrArg TransitionSystem.step exTn.toSinkSafetyProblem_toTransitionSystem
  rw [hstep_eq]
  simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exTn_sink_iff,
    exTn_step_iff]
  constructor
  · rintro (⟨h1, h2⟩ | hnot)
    · exact Or.inl ⟨h2, h1⟩
    · by_contra hlt
      have hx : x < -10 := by omega
      exact hnot ⟨x - 1, x - 1, ⟨Or.inl rfl, Or.inr hx⟩, Or.inl rfl, by omega⟩
  · rintro (⟨h1, h2⟩ | hpos)
    · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr ?_
      rintro ⟨x', x'', ⟨hstep, _⟩, rfl | ⟨hlt, _⟩, hnot⟩ <;> omega

/-- Algorithm 4 (`Alg:SNA_Term`) returns `TERM` on `exTn` in one iteration (`main.tex:975-979`),
serving as a concrete intended-domain non-vacuity witness for Lemma 3 (`Lem:TERM_N`). -/
theorem exTn_snaTermReturns_term : SNATermReturns exTn .term := by
  rw [snaTermReturns_iff]
  have hstep_eq : exTn.toSinkSafetyProblem.step = exTn.step :=
    congrArg TransitionSystem.step exTn.toSinkSafetyProblem_toTransitionSystem
  have hbad : exTn.toSinkSafetyProblem.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff, TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad, hstep_eq]
    refine ⟨1, 0, (exTn_init_iff 1).mpr (by omega), ?_, ?_⟩
    · exact Relation.RelatesInSteps.single
        ((exTn_step_iff 1 0).mpr ⟨Or.inl (by omega), Or.inl (by omega)⟩)
    · simpa [Set.mem_ofPred_eq] using (exTn_sink_iff 0).mpr (by omega)
  let d₁ : ℤ → ℤ → Prop := fun x x' ↦ x' < x ∧ x > 0 ∧ x' ≥ -1
  let d₂ : ℤ → ℤ → Prop := fun x x' ↦ x' < x ∧ x < -10
  let itp : ℤ → ℤ → Prop := fun x x' ↦ d₁ x x' ∨ d₂ x x'
  have hitp : IsCraigInterpolant
      (fun x x' ↦ Relation.RelatesInSteps exTn.toSinkSafetyProblem.step x x' 1)
      (fun x x' ↦ ¬ ntSet exTn.toSinkSafetyProblem 1 x ∧ x' ∉ exTn.toSinkSafetyProblem.bad)
      itp := by
    refine ⟨?_, ?_⟩
    · intro x x' hsteps
      rw [hstep_eq] at hsteps
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x = z := h0.zero
      subst hxz
      rw [exTn_step_iff] at hstep
      rcases hstep with ⟨rfl | rfl, hpos | hneg⟩
      · exact Or.inl ⟨by omega, hpos, by omega⟩
      · exact Or.inr ⟨by omega, hneg⟩
      · exact Or.inl ⟨by omega, hpos, by omega⟩
      · exact Or.inr ⟨by omega, hneg⟩
    · rintro x x' ⟨hitp_xx', hnotNT, hnotBad⟩
      rw [exTn_nt1_iff] at hnotNT
      rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exTn_sink_iff] at hnotBad
      rcases hitp_xx' with ⟨hlt, hpos, hge⟩ | ⟨_, hneg⟩ <;> omega
  have hwf_d₁ : IsWellFoundedRel d₁ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨id, 0, fun _ _ h ↦ ⟨by dsimp [id]; omega, h.1⟩⟩)
  have hsynth : TrInvGenStep exTn.toSinkSafetyProblem 1 [] [d₁]
      (coverageFormula exTn.toSinkSafetyProblem (unionRel [d₁])) := by
    rw [trInvGenStep_iff]
    refine ⟨itp, [d₁, d₂], [d₁], hitp, isUnderApproxDNF_iff.mpr ?_, ?_, rfl, rfl⟩
    · intro d hd x x' hdx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inl hdx
      · exact Or.inr hdx
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst hd
      exact ⟨List.mem_cons_self, hwf_d₁⟩
  refine SNATermExec.unsafe_term hbad hsynth (invC := fun x ↦ x ≥ -1) ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [TransitionSystem.toSinkSafetyProblem_init, exTn_init_iff] at hx
    exact le_trans (by omega) (le_of_lt hx)
  · intro x x' hx htr
    rw [hstep_eq, exTn_step_iff] at htr
    rcases htr with ⟨rfl | rfl, hpos | hneg⟩ <;> omega
  · intro x hx hnotC
    apply hnotC
    rw [coverageFormula_iff, hstep_eq]
    by_cases hpos : x > 0
    · refine Or.inr ?_
      rintro ⟨x', x'', htr, rfl | hunion, hnot⟩
      · rw [exTn_step_iff] at htr
        apply hnot
        rw [unionRel_cons, unionRel_nil, or_false]
        rcases htr with ⟨rfl | rfl, _⟩ <;> exact ⟨by omega, hpos, by omega⟩
      · rw [exTn_step_iff] at htr
        rw [unionRel_cons, unionRel_nil, or_false] at hunion
        apply hnot
        rw [unionRel_cons, unionRel_nil, or_false]
        rcases htr with ⟨rfl | rfl, _⟩ <;> exact ⟨by omega, hpos, by omega⟩
    · refine Or.inl ?_
      rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exTn_sink_iff]
      omega

/-- `exTn` is terminating, deduced directly from `lemma_term_n`. -/
theorem exTn_terminating : exTn.Terminating :=
  lemma_term_n exTn_snaTermReturns_term

/-- `exTn` is bounded-terminating, deduced from `lemma_term_n_bounded_of_finitelyBranching`. -/
theorem exTn_boundedTerminating : exTn.BoundedTerminating :=
  lemma_term_n_bounded_of_finitelyBranching exTn_finitelyBranching exTn_snaTermReturns_term

/-! ## Example 4b (`main.tex:981-1009`, Two-Variable System & Algorithm 5 Resolution) -/

/-- Example 4b (`main.tex:982-983`): two-variable LIA system over `(x, u) : ℤ × ℤ` with
`Init(x, u) := u < 10 ∧ x > 0` and
`Tr((x, u), (x', u')) := ((x' = x - 1 ∧ u' = u) ∨ (x' = x + 1 ∧ u' = u + 1 ∧ u < 10)) ∧ x > 0`. -/
def exTwoVar : TransitionSystem (ℤ × ℤ) where
  init := { s | s.2 < 10 ∧ s.1 > 0 }
  tr := { p | ((p.2.1 = p.1.1 - 1 ∧ p.2.2 = p.1.2) ∨
    (p.2.1 = p.1.1 + 1 ∧ p.2.2 = p.1.2 + 1 ∧ p.1.2 < 10)) ∧ p.1.1 > 0 }

private theorem exTwoVar_init_iff (s : ℤ × ℤ) : s ∈ exTwoVar.init ↔ s.2 < 10 ∧ s.1 > 0 := by
  simp [exTwoVar, Set.mem_ofPred_eq]

private theorem exTwoVar_step_iff (s s' : ℤ × ℤ) :
    exTwoVar.step s s' ↔
      ((s'.1 = s.1 - 1 ∧ s'.2 = s.2) ∨
       (s'.1 = s.1 + 1 ∧ s'.2 = s.2 + 1 ∧ s.2 < 10)) ∧ s.1 > 0 := by
  rw [TransitionSystem.step_iff]
  simp [exTwoVar, Set.mem_ofPred_eq]

/-- `exTwoVar` is finitely branching (each state has at most 2 successors). -/
theorem exTwoVar_finitelyBranching : exTwoVar.FinitelyBranching := by
  rw [TransitionSystem.finitelyBranching_iff]
  intro s
  refine (Finset.finite_toSet {(s.1 - 1, s.2), (s.1 + 1, s.2 + 1)}).subset ?_
  intro s' hs'
  rw [Set.mem_ofPred_eq, exTwoVar_step_iff] at hs'
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs'.1 with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

/-- Exact sink characterization for `exTwoVar` (`main.tex:988`): `Sink(x, u) ↔ x ≤ 0`. -/
theorem exTwoVar_sink_iff (s : ℤ × ℤ) : exTwoVar.sink s ↔ s.1 ≤ 0 := by
  rw [TransitionSystem.sink_iff]
  simp only [exTwoVar_step_iff]
  constructor
  · intro h
    by_contra hpos
    exact h ⟨(s.1 - 1, s.2), Or.inl ⟨rfl, rfl⟩, by omega⟩
  · rintro hle ⟨_, _, hpos⟩
    omega

/-- `exTwoVar` is terminating via `lemma_term` using the 2-disjunct disjunctively well-founded
transition invariant `(u < 10 ∧ u' > u) ∨ (x > 0 ∧ x' < x ∧ u' = u)` (`main.tex:1006`). -/
theorem exTwoVar_terminating : exTwoVar.Terminating := by
  let w₁ : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun s s' ↦ s.2 < 10 ∧ s.2 < s'.2
  let w₂ : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun s s' ↦ s.1 > 0 ∧ s'.1 < s.1 ∧ s'.2 = s.2
  have hwf₁ : IsWellFoundedRel w₁ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨fun s ↦ 10 - s.2, 0,
        fun _ _ h ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩⟩)
  have hwf₂ : IsWellFoundedRel w₂ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨fun s ↦ s.1, 0,
        fun _ _ h ↦ ⟨by dsimp only; omega, h.2.1⟩⟩)
  have hdwf : IsDisjunctivelyWellFounded (fun s s' ↦ w₁ s s' ∨ w₂ s s') :=
    isDisjunctivelyWellFounded_or
      (isDisjunctivelyWellFounded_of_isWellFoundedRel hwf₁)
      (isDisjunctivelyWellFounded_of_isWellFoundedRel hwf₂)
  refine lemma_term (C := fun s ↦ s.2 ≤ 10) ?_ hdwf ?_ ?_
  · intro s hs
    obtain ⟨s₀, hs₀, hrtc⟩ := exTwoVar.reachable_iff.mp hs
    rw [exTwoVar_init_iff] at hs₀
    clear hs
    induction hrtc with
    | refl => exact le_of_lt hs₀.1
    | tail _ hstep ih =>
      rw [exTwoVar_step_iff] at hstep
      rcases hstep with ⟨⟨_, hu⟩ | ⟨_, hu, hlt⟩, _⟩ <;> omega
  · intro s s' _ htr
    rw [exTwoVar_step_iff] at htr
    rcases htr with ⟨⟨hx, hu⟩ | ⟨hx, hu, hlt⟩, hpos⟩
    · exact Or.inr ⟨hpos, by omega, hu⟩
    · exact Or.inl ⟨hlt, by omega⟩
  · intro s s' s'' _ htr hinv
    rw [exTwoVar_step_iff] at htr
    rcases htr with ⟨⟨hx, hu⟩ | ⟨hx, hu, hlt⟩, hpos⟩
    · rcases hinv with ⟨h1, h2⟩ | ⟨_, h2, h3⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨hpos, by omega, by omega⟩
    · rcases hinv with ⟨_, h2⟩ | ⟨_, _, h3⟩
      · exact Or.inl ⟨hlt, by omega⟩
      · exact Or.inl ⟨hlt, by omega⟩

/-- Concrete non-vacuity witness for Lemma 5 (`Lem:FinalTermination`) on `exTwoVar` (`ℤ × ℤ`):
Algorithm 5 (`Alg:SNA_Refined`) returns `TERM`, using the subproblem stack to synthesize the
second disjunct `w₁` covering `u < 10` (`main.tex:1007-1008`). -/
theorem exTwoVar_snaRefinedReturns_term : SNARefinedReturns exTwoVar .term := by
  rw [snaRefinedReturns_iff]
  have hstep_eq : exTwoVar.toSinkSafetyProblem.step = exTwoVar.step :=
    congrArg TransitionSystem.step exTwoVar.toSinkSafetyProblem_toTransitionSystem
  let w₁ : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun s s' ↦ s.2 < 10 ∧ s.2 < s'.2 ∧ s.1 > 0
  let w₂ : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun s s' ↦ s.1 > 0 ∧ s'.1 < s.1 ∧ s'.2 = s.2
  have hwf₁ : IsWellFoundedRel w₁ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨fun s ↦ 10 - s.2, 0,
        fun _ _ h ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩⟩)
  have hwf₂ : IsWellFoundedRel w₂ :=
    isWellFoundedRel_of_hasBoundedIntRankingFunction
      (hasBoundedIntRankingFunction_iff.mpr ⟨fun s ↦ s.1, 0,
        fun _ _ h ↦ ⟨by dsimp only; omega, h.2.1⟩⟩)
  -- Iteration 1: 1-step trace `(1, 9) → (0, 9)` yields `w₂`, leaving `u < 10` uncovered.
  have hbad1 : exTwoVar.toSinkSafetyProblem.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff, TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad, hstep_eq]
    simp only [exTwoVar_init_iff]
    refine ⟨(1, 9), (0, 9), ⟨by omega, by omega⟩, ?_, ?_⟩
    · exact Relation.RelatesInSteps.single
        ((exTwoVar_step_iff (1, 9) (0, 9)).mpr ⟨Or.inl ⟨by omega, rfl⟩, by omega⟩)
    · simpa [Set.mem_ofPred_eq] using (exTwoVar_sink_iff (0, 9)).mpr (by omega)
  let itp₁ : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun s s' ↦
    w₂ s s' ∨ (s'.1 = s.1 + 1 ∧ s'.2 = s.2 + 1 ∧ s.2 < 10 ∧ s.1 > 0)
  have hitp₁ : IsCraigInterpolant
      (fun s s' ↦ Relation.RelatesInSteps exTwoVar.toSinkSafetyProblem.step s s' 1)
      (fun s s' ↦ ¬ ntSet exTwoVar.toSinkSafetyProblem 1 s ∧
        s' ∉ exTwoVar.toSinkSafetyProblem.bad)
      itp₁ := by
    refine ⟨?_, ?_⟩
    · intro s s' hsteps
      rw [hstep_eq] at hsteps
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hsz : s = z := h0.zero
      subst hsz
      rw [exTwoVar_step_iff] at hstep
      rcases hstep with ⟨⟨hx, hu⟩ | ⟨hx, hu, hlt⟩, hpos⟩
      · exact Or.inl ⟨hpos, by omega, hu⟩
      · exact Or.inr ⟨hx, hu, hlt, hpos⟩
    · rintro s s' ⟨hitp_s, hnotNT, hnotBad⟩
      rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
        exTwoVar_sink_iff] at hnotBad
      rcases hitp_s with ⟨hpos, hlt, hu⟩ | ⟨hx, hu, hlt, hpos⟩
      · apply hnotNT
        rw [ntSet_iff, hstep_eq, TransitionSystem.toSinkSafetyProblem_bad]
        refine ⟨(s.1 - 1, s.2), Relation.RelatesInSteps.single
          ((exTwoVar_step_iff s (s.1 - 1, s.2)).mpr ⟨Or.inl ⟨rfl, rfl⟩, hpos⟩), ?_⟩
        rw [Set.mem_ofPred_eq, exTwoVar_sink_iff]; omega
      · apply hnotNT
        rw [ntSet_iff, hstep_eq, TransitionSystem.toSinkSafetyProblem_bad]
        refine ⟨(s.1 + 1, s.2 + 1), Relation.RelatesInSteps.single
          ((exTwoVar_step_iff s (s.1 + 1, s.2 + 1)).mpr ⟨Or.inr ⟨rfl, rfl, hlt⟩, hpos⟩), ?_⟩
        rw [Set.mem_ofPred_eq, exTwoVar_sink_iff]; omega
  set C₁ := coverageFormula exTwoVar.toSinkSafetyProblem (unionRel [w₂])
  have hsynth₁ : TrInvGenStep exTwoVar.toSinkSafetyProblem 1 [] [w₂] C₁ := by
    rw [trInvGenStep_iff]
    refine ⟨itp₁, [w₂], [w₂], hitp₁, isUnderApproxDNF_iff.mpr fun d hd s s' hds ↦ ?_,
      fun d hd ↦ ?_, rfl, rfl⟩
    · simp only [List.mem_singleton] at hd; subst hd; exact Or.inl hds
    · simp only [List.mem_singleton] at hd; subst hd; exact ⟨List.mem_singleton.mpr rfl, hwf₂⟩
  have hC₁_iff : ∀ s : ℤ × ℤ, C₁ s ↔ s.1 ≤ 0 ∨ s.2 ≥ 10 := by
    intro s
    simp only [C₁, coverageFormula_iff]
    rw [hstep_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exTwoVar_sink_iff,
      exTwoVar_step_iff]
    constructor
    · rintro (hle | hnot)
      · exact Or.inl hle
      · by_contra hcontra
        have hpos : s.1 > 0 := by omega
        have hlt : s.2 < 10 := by omega
        apply hnot
        refine ⟨(s.1 + 1, s.2 + 1), (s.1 + 1, s.2 + 1),
          ⟨Or.inr ⟨rfl, rfl, hlt⟩, hpos⟩, Or.inl rfl, ?_⟩
        rw [unionRel_cons, unionRel_nil, or_false]
        intro h; omega
    · rintro (hle | hge)
      · exact Or.inl hle
      · refine Or.inr ?_
        rintro ⟨s', s'', htr, rfl | hunion, hnot⟩
        · rcases htr with ⟨⟨hx, hu⟩ | ⟨_, _, hlt⟩, hpos⟩
          · apply hnot; rw [unionRel_cons, unionRel_nil, or_false]; exact ⟨hpos, by omega, hu⟩
          · omega
        · rw [unionRel_cons, unionRel_nil, or_false] at hunion
          rcases htr with ⟨⟨hx, hu⟩ | ⟨_, _, hlt⟩, hpos⟩
          · apply hnot; rw [unionRel_cons, unionRel_nil, or_false]
            exact ⟨hpos, by omega, by omega⟩
          · omega
  have hnotC₁_witness : ¬ C₁ (1, 9) := by rw [hC₁_iff]; omega
  have hnotC₁ : ({ exTwoVar.toSinkSafetyProblem with bad := { s | ¬ C₁ s } } :
      SafetyProblem (ℤ × ℤ)).HasBadTrace 0 := by
    rw [SafetyProblem.hasBadTrace_iff]
    simp only [TransitionSystem.toSinkSafetyProblem_init, Set.mem_ofPred_eq, exTwoVar_init_iff]
    exact ⟨(1, 9), (1, 9), ⟨by omega, by omega⟩, Relation.RelatesInSteps.refl _, hnotC₁_witness⟩
  apply SNARefinedExec.unsafe_push hbad1 hsynth₁ hnotC₁
  -- Iteration 2: subproblem `Psub` synthesizes `w₁`, covering `s.2 ≤ 10`, and pops off the stack.
  set Psub : SafetyProblem (ℤ × ℤ) :=
    { init := { s | uncoveredSlice exTwoVar.toSinkSafetyProblem C₁ 0 s }
      tr := exTwoVar.toSinkSafetyProblem.tr
      bad := { s | C₁ s } }
  have hPsub_step_eq : Psub.step = exTwoVar.step := by
    funext a b
    rw [TransitionSystem.step_iff, TransitionSystem.step_iff]
    exact congrArg (fun t ↦ (a, b) ∈ t) exTwoVar.toSinkSafetyProblem_tr
  have hbad2 : Psub.HasBadTrace 1 := by
    rw [SafetyProblem.hasBadTrace_iff]
    refine ⟨(1, 9), (2, 10), ?_, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, uncoveredSlice_iff]
      refine ⟨(1, 9), ?_, Relation.RelatesInSteps.refl _, hnotC₁_witness⟩
      rw [TransitionSystem.toSinkSafetyProblem_init, exTwoVar_init_iff]; exact ⟨by omega, by omega⟩
    · rw [hPsub_step_eq]
      exact Relation.RelatesInSteps.single
        ((exTwoVar_step_iff (1, 9) (2, 10)).mpr ⟨Or.inr ⟨rfl, rfl, by omega⟩, by omega⟩)
    · rw [Set.mem_ofPred_eq]; exact (hC₁_iff (2, 10)).mpr (by omega)
  let itp₂ : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun s s' ↦
    w₁ s s' ∨ (s'.1 = s.1 - 1 ∧ s'.2 = s.2 ∧ s.1 > 0)
  have hitp₂ : IsCraigInterpolant
      (fun s s' ↦ Relation.RelatesInSteps Psub.step s s' 1)
      (fun s s' ↦ ¬ ntSet Psub 1 s ∧ s' ∉ Psub.bad)
      itp₂ := by
    refine ⟨?_, ?_⟩
    · intro s s' hsteps
      rw [hPsub_step_eq] at hsteps
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hsz : s = z := h0.zero
      subst hsz
      rw [exTwoVar_step_iff] at hstep
      rcases hstep with ⟨⟨hx, hu⟩ | ⟨hx, hu, hlt⟩, hpos⟩
      · exact Or.inr ⟨hx, hu, hpos⟩
      · exact Or.inl ⟨hlt, by omega, hpos⟩
    · rintro s s' ⟨hitp_s, hnotNT, hnotBad⟩
      have hnotC₁' : s'.1 > 0 ∧ s'.2 < 10 := by
        have h := hnotBad; change ¬ C₁ s' at h; rw [hC₁_iff] at h; omega
      rcases hitp_s with ⟨hlt, hinc, hpos⟩ | ⟨hx, hu, hpos⟩
      · apply hnotNT
        rw [ntSet_iff, hPsub_step_eq]
        refine ⟨(s.1 + 1, s.2 + 1), ?_, ?_⟩
        · exact Relation.RelatesInSteps.single
            ((exTwoVar_step_iff s (s.1 + 1, s.2 + 1)).mpr ⟨Or.inr ⟨rfl, rfl, hlt⟩, hpos⟩)
        · change ¬ C₁ (s.1 + 1, s.2 + 1)
          rw [hC₁_iff]; omega
      · apply hnotNT
        rw [ntSet_iff, hPsub_step_eq]
        refine ⟨(s.1 - 1, s.2), ?_, ?_⟩
        · exact Relation.RelatesInSteps.single
            ((exTwoVar_step_iff s (s.1 - 1, s.2)).mpr ⟨Or.inl ⟨rfl, rfl⟩, hpos⟩)
        · change ¬ C₁ (s.1 - 1, s.2)
          rw [hC₁_iff]; omega
  set C₂ := coverageFormula Psub (unionRel [w₂, w₁])
  have hsynth₂ : TrInvGenStep Psub 1 [w₂] [w₂, w₁] C₂ := by
    rw [trInvGenStep_iff]
    refine ⟨itp₂, [w₁], [w₁], hitp₂, isUnderApproxDNF_iff.mpr fun d hd s s' hds ↦ ?_,
      fun d hd ↦ ?_, rfl, rfl⟩
    · simp only [List.mem_singleton] at hd; subst hd; exact Or.inl hds
    · simp only [List.mem_singleton] at hd; subst hd; exact ⟨List.mem_singleton.mpr rfl, hwf₁⟩
  have hcov_all : ∀ (P : SafetyProblem (ℤ × ℤ)),
      (∀ s s', P.step s s' → exTwoVar.step s s') →
      ∀ s : ℤ × ℤ, coverageFormula P (unionRel [w₂, w₁]) s := by
    intro P hsub s
    rw [coverageFormula_iff]
    refine Or.inr ?_
    rintro ⟨s', s'', htrP, rfl | hunion, hnot⟩
    · have htr := (exTwoVar_step_iff s s').mp (hsub s s' htrP)
      apply hnot
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false]
      rcases htr with ⟨⟨hx, hu⟩ | ⟨hx, hu, hlt⟩, hpos⟩
      · exact Or.inl ⟨hpos, by omega, hu⟩
      · exact Or.inr ⟨hlt, by omega, hpos⟩
    · have htr := (exTwoVar_step_iff s s').mp (hsub s s' htrP)
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false] at hunion
      apply hnot
      rw [unionRel_cons, unionRel_cons, unionRel_nil, or_false]
      rcases htr with ⟨⟨hx, hu⟩ | ⟨hx, hu, hlt⟩, hpos⟩
      · rcases hunion with ⟨_, h2, h3⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨hpos, by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega, hpos⟩
      · rcases hunion with ⟨_, _, h3⟩ | ⟨_, h2, _⟩
        · exact Or.inr ⟨hlt, by omega, hpos⟩
        · exact Or.inr ⟨hlt, by omega, hpos⟩
  have hsafe₂ : ({ Psub with bad := { s | ¬ C₂ s } } :
      SafetyProblem (ℤ × ℤ)).IsInductiveInvariant (fun _ ↦ True) :=
    ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
      fun s _ hnot ↦ hnot (hcov_all Psub (fun a b hab ↦ hPsub_step_eq ▸ hab) s)⟩
  apply SNARefinedExec.unsafe_pop_continue hbad2 hsynth₂ hsafe₂
  -- Iteration 3: bottom problem `Pbot = blockTerm exTwoVar.toSinkSafetyProblem 1` finds the 3-step
  -- trace `(1, 9) → (2, 10) → (1, 10) → (0, 10) ∈ Sink`, and `[w₂, w₁]` covers all states.
  set Pbot := blockTerm exTwoVar.toSinkSafetyProblem 1
  have hS₁_iff : ∀ s : ℤ × ℤ,
      traceSlice exTwoVar.toSinkSafetyProblem 1 1 s ↔ s.1 = 0 ∧ s.2 < 10 := by
    intro s
    rw [traceSlice_iff, hstep_eq]
    simp only [Nat.sub_self, Relation.RelatesInSteps.zero_iff,
      TransitionSystem.toSinkSafetyProblem_init, TransitionSystem.toSinkSafetyProblem_bad,
      Set.mem_ofPred_eq, exTwoVar_init_iff, exTwoVar_sink_iff]
    constructor
    · rintro ⟨⟨x₀, hx₀, hsteps⟩, y, rfl, hy⟩
      obtain ⟨z, h0, hstep⟩ := hsteps.succ
      have hxz : x₀ = z := h0.zero
      subst hxz
      rw [exTwoVar_step_iff] at hstep
      rcases hx₀ with ⟨hx₀u, hx₀x⟩
      rcases hstep with ⟨⟨hx, hu⟩ | ⟨hx, hu, _⟩, hpos⟩ <;> omega
    · rintro ⟨hx0, hu10⟩
      refine ⟨⟨(1, s.2), ⟨hu10, by omega⟩, ?_⟩, s, rfl, by omega⟩
      exact Relation.RelatesInSteps.single
        ((exTwoVar_step_iff (1, s.2) s).mpr ⟨Or.inl ⟨by omega, rfl⟩, by omega⟩)
  have hS₀_witness : traceSlice exTwoVar.toSinkSafetyProblem 1 0 (1, 9) := by
    rw [traceSlice_zero_iff, TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad, hstep_eq, exTwoVar_init_iff]
    refine ⟨⟨by omega, by omega⟩, (0, 9), ?_, ?_⟩
    · exact Relation.RelatesInSteps.single
        ((exTwoVar_step_iff (1, 9) (0, 9)).mpr ⟨Or.inl ⟨by omega, rfl⟩, by omega⟩)
    · simpa [Set.mem_ofPred_eq] using (exTwoVar_sink_iff (0, 9)).mpr (by omega)
  have hsatBot : ∃ s s', traceSlice exTwoVar.toSinkSafetyProblem 1 0 s ∧
      exTwoVar.toSinkSafetyProblem.step s s' ∧
      ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 s' := by
    refine ⟨(1, 9), (2, 10), hS₀_witness, ?_, ?_⟩
    · rw [hstep_eq, exTwoVar_step_iff]
      exact ⟨Or.inr ⟨rfl, rfl, by omega⟩, by omega⟩
    · rw [hS₁_iff]; omega
  have hPbot_eq : Pbot = { exTwoVar.toSinkSafetyProblem with
      tr := { p | exTwoVar.toSinkSafetyProblem.step p.1 p.2 ∧
        ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 p.2 } } :=
    blockTerm_one_of_sat exTwoVar.toSinkSafetyProblem hsatBot
  have hbad3 : Pbot.HasBadTrace 3 := by
    rw [SafetyProblem.hasBadTrace_iff, hPbot_eq]
    simp only [TransitionSystem.toSinkSafetyProblem_init,
      TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq, exTwoVar_init_iff]
    refine ⟨(1, 9), (0, 10), ⟨by omega, by omega⟩, ?_, (exTwoVar_sink_iff (0, 10)).mpr (by omega)⟩
    have hstep1 : exTwoVar.step (1, 9) (2, 10) ∧
        ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 (2, 10) :=
      ⟨(exTwoVar_step_iff (1, 9) (2, 10)).mpr ⟨Or.inr ⟨rfl, rfl, by omega⟩, by omega⟩,
        by rw [hS₁_iff]; omega⟩
    have hstep2 : exTwoVar.step (2, 10) (1, 10) ∧
        ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 (1, 10) :=
      ⟨(exTwoVar_step_iff (2, 10) (1, 10)).mpr ⟨Or.inl ⟨by omega, rfl⟩, by omega⟩,
        by rw [hS₁_iff]; omega⟩
    have hstep3 : exTwoVar.step (1, 10) (0, 10) ∧
        ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 (0, 10) :=
      ⟨(exTwoVar_step_iff (1, 10) (0, 10)).mpr ⟨Or.inl ⟨by omega, rfl⟩, by omega⟩,
        by rw [hS₁_iff]; omega⟩
    have hstep1' : ({ exTwoVar.toSinkSafetyProblem with
        tr := { p | exTwoVar.toSinkSafetyProblem.step p.1 p.2 ∧
          ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 p.2 } } :
        SafetyProblem (ℤ × ℤ)).step (1, 9) (2, 10) := by
      rw [TransitionSystem.step_iff, Set.mem_ofPred_eq, hstep_eq]; exact hstep1
    have hstep2' : ({ exTwoVar.toSinkSafetyProblem with
        tr := { p | exTwoVar.toSinkSafetyProblem.step p.1 p.2 ∧
          ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 p.2 } } :
        SafetyProblem (ℤ × ℤ)).step (2, 10) (1, 10) := by
      rw [TransitionSystem.step_iff, Set.mem_ofPred_eq, hstep_eq]; exact hstep2
    have hstep3' : ({ exTwoVar.toSinkSafetyProblem with
        tr := { p | exTwoVar.toSinkSafetyProblem.step p.1 p.2 ∧
          ¬ traceSlice exTwoVar.toSinkSafetyProblem 1 1 p.2 } } :
        SafetyProblem (ℤ × ℤ)).step (1, 10) (0, 10) := by
      rw [TransitionSystem.step_iff, Set.mem_ofPred_eq, hstep_eq]; exact hstep3
    exact Relation.RelatesInSteps.tail _ _ _ 2
      (Relation.RelatesInSteps.tail _ _ _ 1 (Relation.RelatesInSteps.single hstep1') hstep2')
      hstep3'
  set C₃ := coverageFormula Pbot (unionRel [w₂, w₁])
  have hsynth3 : TrInvGenStep Pbot 3 [w₂, w₁] [w₂, w₁] C₃ := by
    rw [trInvGenStep_iff]
    refine ⟨fun s s' ↦ Relation.RelatesInSteps Pbot.step s s' 3, [], [], ?_, ?_, ?_,
      (List.append_nil _).symm, rfl⟩
    · exact ⟨fun _ _ h ↦ h, ntSet_interpolation_unsat Pbot 3⟩
    · exact isUnderApproxDNF_iff.mpr (fun _ hd ↦ by cases hd)
    · exact fun _ hd ↦ by cases hd
  have hsafe3 : ({ Pbot with bad := { s | ¬ C₃ s } } :
      SafetyProblem (ℤ × ℤ)).IsInductiveInvariant (fun _ ↦ True) :=
    ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
      fun s _ hnot ↦ hnot (hcov_all Pbot (fun a b hab ↦ by
        have h := blockTerm_tr_subset exTwoVar.toSinkSafetyProblem 1 a b hab
        rwa [hstep_eq] at h) s)⟩
  exact SNARefinedExec.unsafe_term hbad3 hsynth3 hsafe3

/-- `exTwoVar` is bounded-terminating, deduced from
`lemma_final_termination_bounded_of_finitelyBranching`. -/
theorem exTwoVar_boundedTerminating : exTwoVar.BoundedTerminating :=
  lemma_final_termination_bounded_of_finitelyBranching
    exTwoVar_finitelyBranching exTwoVar_snaRefinedReturns_term

/-! ## Additional Intended-Domain Non-Vacuity Witnesses for Lemmas 4 & 6 -/

/-- Non-vacuity witness for Lemma 4 (`lemma_snaTerm_nonterm`) and Lemma 6
(`lemma_final_nontermination`) on `ℤ`: `Init(x) := x < 0`,
`Tr(x, x') := (x' = x - 1 ∨ x' = x - 2) ∧ x ≠ 0`. -/
def exSNANeg : TransitionSystem ℤ where
  init := { x | x < 0 }
  tr := { p | (p.2 = p.1 - 1 ∨ p.2 = p.1 - 2) ∧ p.1 ≠ 0 }

private theorem exSNANeg_init_iff (x : ℤ) : x ∈ exSNANeg.init ↔ x < 0 := by
  simp [exSNANeg, Set.mem_ofPred_eq]

private theorem exSNANeg_step_iff (x x' : ℤ) :
    exSNANeg.step x x' ↔ (x' = x - 1 ∨ x' = x - 2) ∧ x ≠ 0 := by
  rw [TransitionSystem.step_iff]
  simp [exSNANeg, Set.mem_ofPred_eq]

/-- Algorithm 4 (`Alg:SNA_Term`) returns `NONTERM` on `exSNANeg` (`ℤ`). -/
theorem exSNANeg_snaTermReturns_nonterm : SNATermReturns exSNANeg .nonterm := by
  rw [snaTermReturns_iff]
  have hstep_eq : exSNANeg.toSinkSafetyProblem.step = exSNANeg.step :=
    congrArg TransitionSystem.step exSNANeg.toSinkSafetyProblem_toTransitionSystem
  refine SNATermExec.safe_nonterm (φ := fun x ↦ x < 0) ⟨?_, ?_, ?_⟩ ?_ ?_
  · intro x hx
    rwa [TransitionSystem.toSinkSafetyProblem_init, exSNANeg_init_iff] at hx
  · intro x x' hx htr
    rw [hstep_eq, exSNANeg_step_iff] at htr
    rcases htr with ⟨rfl | rfl, _⟩ <;> omega
  · intro x hx hbad
    rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
      TransitionSystem.sink_iff] at hbad
    exact hbad ⟨x - 1, (exSNANeg_step_iff x (x - 1)).mpr ⟨Or.inl rfl, by omega⟩⟩
  · intro x hx
    refine ⟨x - 1, ?_, by omega⟩
    rw [hstep_eq, exSNANeg_step_iff]
    exact ⟨Or.inl rfl, by omega⟩
  · refine ⟨-1, by omega, ?_⟩
    rw [TransitionSystem.toSinkSafetyProblem_init, exSNANeg_init_iff]
    omega

/-- Algorithm 5 (`Alg:SNA_Refined`) returns `NONTERM` on `exSNANeg` (`ℤ`). -/
theorem exSNANeg_snaRefinedReturns_nonterm : SNARefinedReturns exSNANeg .nonterm := by
  rw [snaRefinedReturns_iff]
  have hstep_eq : exSNANeg.toSinkSafetyProblem.step = exSNANeg.step :=
    congrArg TransitionSystem.step exSNANeg.toSinkSafetyProblem_toTransitionSystem
  refine SNARefinedExec.safe_nonterm (φ := fun x ↦ x < 0) ⟨?_, ?_, ?_⟩ ?_ ?_
  · intro x hx
    rwa [TransitionSystem.toSinkSafetyProblem_init, exSNANeg_init_iff] at hx
  · intro x x' hx htr
    rw [hstep_eq, exSNANeg_step_iff] at htr
    rcases htr with ⟨rfl | rfl, _⟩ <;> omega
  · intro x hx hbad
    rw [TransitionSystem.toSinkSafetyProblem_bad, Set.mem_ofPred_eq,
      TransitionSystem.sink_iff] at hbad
    exact hbad ⟨x - 1, (exSNANeg_step_iff x (x - 1)).mpr ⟨Or.inl rfl, by omega⟩⟩
  · intro x hx
    refine ⟨x - 1, ?_, by omega⟩
    rw [hstep_eq, exSNANeg_step_iff]
    exact ⟨Or.inl rfl, by omega⟩
  · refine ⟨-1, by omega, ?_⟩
    rw [TransitionSystem.toSinkSafetyProblem_init, exSNANeg_init_iff]
    omega

end Papers.arxiv_2608_08857
