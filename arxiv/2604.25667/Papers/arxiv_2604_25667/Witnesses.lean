module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesper Larsson Träff, "Two Efficient
   Message-passing Exclusive Scan Algorithms", arXiv:2604.25667,
   https://arxiv.org/abs/2604.25667. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Papers.arxiv_2604_25667.LowerBound
public import Papers.arxiv_2604_25667.QDoubling
public import Papers.arxiv_2604_25667.RoughlyHalving

/-!
# Intended-Domain Witnesses and Concrete Table 1 Checks

This module provides unconditional, non-degenerate intended-domain witnesses for all headline
theorems of Jesper Larsson Träff, *"Two Efficient Message-passing Exclusive Scan Algorithms"*
(`arXiv:2604.25667`).

All algorithmic witnesses operate on vector-valued inputs `Fin 3 → FreeSemigroup ℕ` over the free
semigroup on `ℕ` (which is genuinely non-commutative, non-invertible, and lacks an identity
element), and the lower-bound witnesses inhabit `OnePortProtocol` directly via `straightDoublingRun`
and `alg2Run`, confirming tightness and joint non-vacuity.

## Main results

* `Papers.arxiv_2604_25667.freeSemigroup_noncommutative`: witnesses that `FreeSemigroup ℕ` is
  genuinely non-commutative.
* `Papers.arxiv_2604_25667.witness_proposition_1_p24`: concrete non-commutative vector witness
  instantiating `proposition_1` and `corollary_1` at `p = 24, q' = 2` (Table 1).
* `Papers.arxiv_2604_25667.witness_proposition_2_p24`, `witness_proposition_2_p33`: concrete
  non-commutative vector witnesses instantiating `proposition_2` at even (`p = 24`) and odd
  (`p = 33`) processor counts (Table 1).
* `Papers.arxiv_2604_25667.witness_inclusive_lower_bound_tight`: wraps straight doubling into a
  `OnePortProtocol` over `Multiplicative ℕ` showing `inclusiveScan_round_lower_bound` is exact.
* `Papers.arxiv_2604_25667.witness_exclusive_lower_bound_inhabited`: wraps Algorithm 2 into a
  `OnePortProtocol` over `Multiplicative ℕ` witnessing joint non-vacuity of
  `exclusiveScan_round_lower_bound`.
-/

public section

namespace Papers.arxiv_2604_25667

/-- The free semigroup on `ℕ` is genuinely non-commutative, confirming that our scan witnesses do
not rely on commutativity or inverses. -/
theorem freeSemigroup_noncommutative :
    FreeSemigroup.of (0 : ℕ) * FreeSemigroup.of (1 : ℕ) ≠
      FreeSemigroup.of (1 : ℕ) * FreeSemigroup.of (0 : ℕ) := by
  intro h
  have hhead := congrArg FreeSemigroup.head h
  simp at hhead

/-- Concrete intended-domain witness for `proposition_1` and `corollary_1` at `p = 24`, `q' = 2`
(Table 1, `main.tex:503-509`), using 3-element vectors over the non-commutative semigroup
`FreeSemigroup ℕ`. -/
theorem witness_proposition_1_p24 :
    let V : Fin 24 → Fin 3 → FreeSemigroup ℕ :=
      fun r j ↦ FreeSemigroup.of (3 * r.1 + j.1)
    bestQ' 24 = 2 ∧
    alg1Rounds 24 2 (by omega) = 5 ∧
    (∀ r : Fin 24, (hr : 0 < r.1) →
      (alg1Run 2 (by omega) V).buf r = some (exclusiveScan V r hr)) ∧
    (∀ r : Fin 24, (alg1Run 2 (by omega) V).opCount r ≤ 5) := by
  intro V
  have hclog : Nat.clog 2 24 = 5 := by decide
  have hbest : bestQ' 24 = 2 := by
    rw [bestQ'_eq, hclog]
    decide
  have hrounds : alg1Rounds 24 2 (by omega) = 5 := by
    have hcor := (corollary_1 (p := 24) (by omega)).2.2.2.1
    simpa [hclog, hbest] using hcor
  have hprop := proposition_1 (p := 24) (by omega) 2 (by omega) (by rw [hclog]; omega) V
  refine ⟨hbest, hrounds, hprop.2.2.2.2.1, fun r ↦ ?_⟩
  have h := hprop.2.2.2.2.2 r
  rw [hrounds] at h
  exact h

/-- Concrete intended-domain witness for `proposition_2` at even processor count `p = 24`
(Table 1, `main.tex:503-509`): `5` rounds and at most `5 + 4 - 2 - 1 = 6` operator applications on
3-element vectors over `FreeSemigroup ℕ`. -/
theorem witness_proposition_2_p24 :
    let V : Fin 24 → Fin 3 → FreeSemigroup ℕ :=
      fun r j ↦ FreeSemigroup.of (3 * r.1 + j.1)
    (alg2Specs 24 (Fin 3 → FreeSemigroup ℕ)).length = 5 ∧
    popcnt 23 = 4 ∧
    (∀ r : Fin 24, (hr : 0 < r.1) →
      (alg2Run V).buf r = some (exclusiveScan V r hr)) ∧
    (∀ r : Fin 24, (alg2Run V).opCount r ≤ 6) := by
  dsimp only
  have hclog : Nat.clog 2 24 = 5 := by decide
  have hpop : popcnt 23 = 4 := by
    rw [popcnt_eq_digits_sum]
    decide
  have heven : Even (24 : ℕ) := ⟨12, rfl⟩
  let V : Fin 24 → Fin 3 → FreeSemigroup ℕ :=
    fun r j ↦ FreeSemigroup.of (3 * r.1 + j.1)
  have hprop := proposition_2 (p := 24) (by omega) V
  refine ⟨by rw [hprop.1, hclog], hpop, hprop.2.2.1, fun r ↦ ?_⟩
  have h := hprop.2.2.2.2.1 r
  simp only [hclog, show 24 - 1 = 23 from rfl, hpop, heven, ↓reduceIte] at h
  omega

/-- Concrete intended-domain witness for `proposition_2` at odd processor count `p = 33`
(Table 1, `main.tex:566-572`): `6` rounds and at most `6 + 1 - 2 - 0 = 5` operator applications on
3-element vectors over `FreeSemigroup ℕ`. -/
theorem witness_proposition_2_p33 :
    let V : Fin 33 → Fin 3 → FreeSemigroup ℕ :=
      fun r j ↦ FreeSemigroup.of (3 * r.1 + j.1)
    (alg2Specs 33 (Fin 3 → FreeSemigroup ℕ)).length = 6 ∧
    popcnt 32 = 1 ∧
    (∀ r : Fin 33, (hr : 0 < r.1) →
      (alg2Run V).buf r = some (exclusiveScan V r hr)) ∧
    (∀ r : Fin 33, (alg2Run V).opCount r ≤ 5) := by
  dsimp only
  have hclog : Nat.clog 2 33 = 6 := by decide
  have hpop : popcnt 32 = 1 := by
    rw [popcnt_eq_digits_sum]
    decide
  have hneven : ¬ Even (33 : ℕ) := by decide
  let V : Fin 33 → Fin 3 → FreeSemigroup ℕ :=
    fun r j ↦ FreeSemigroup.of (3 * r.1 + j.1)
  have hprop := proposition_2 (p := 33) (by omega) V
  refine ⟨by rw [hprop.1, hclog], hpop, hprop.2.2.1, fun r ↦ ?_⟩
  have h := hprop.2.2.2.2.1 r
  simp only [hclog, show 33 - 1 = 32 from rfl, hpop, hneven, ↓reduceIte] at h
  omega

/-- Embed any `OnePortRoundSpec` into a general `OnePortStep` whose local state stores `(V r, W r)`
and whose messages carry `Option α`. -/
def roundSpecToStep {p : ℕ} {α : Type*} (spec : OnePortRoundSpec p α) :
    OnePortStep p (α × Option α) (Option α) where
  topo := spec.topo
  sendMsg r s := (spec.prepareSend r s.1 s.2).1
  update r s incoming :=
    let msg := incoming.join
    (s.1, (spec.onRecv r s.1 s.2 msg).1)

private theorem execSteps_roundSpecToStep {p : ℕ} {α : Type*}
    (specs : List (OnePortRoundSpec p α)) (V : Fin p → α) (st : ScanState p α) :
    execSteps (specs.map roundSpecToStep) (fun i ↦ (V i, st.buf i)) =
      fun i ↦ (V i, (execRounds specs V st).buf i) := by
  induction specs generalizing st with
  | nil => simp
  | cons spec rest ih =>
    simp only [List.map_cons, execSteps_cons, execRounds_cons]
    have hstep : execStep (roundSpecToStep spec) (fun i ↦ (V i, st.buf i)) =
        fun i ↦ (V i, (execOnePortRound spec V st).buf i) := by
      funext r
      rw [execStep_apply, execOnePortRound_buf]
      simp only [roundSpecToStep]
      cases spec.topo.recvFrom r <;> rfl
    rw [hstep]
    exact ih (execOnePortRound spec V st)

/-- Wrapping straight doubling inclusive scan as a `OnePortProtocol` over `Multiplicative ℕ`
proves that `inclusiveScan_round_lower_bound` is jointly inhabited and tight for every `p ≥ 2`. -/
theorem witness_inclusive_lower_bound_tight {p : ℕ} :
    ∃ prot : OnePortProtocol p (Multiplicative ℕ) (Multiplicative ℕ × Option (Multiplicative ℕ))
        (Option (Multiplicative ℕ)),
      (∀ (V : Fin p → Multiplicative ℕ) (r : Fin p), prot.eval V r = inclusiveScan V r) ∧
      prot.steps.length = Nat.clog 2 p ∧
      Nat.clog 2 p ≤ prot.steps.length := by
  let prot : OnePortProtocol p (Multiplicative ℕ) (Multiplicative ℕ × Option (Multiplicative ℕ))
      (Option (Multiplicative ℕ)) :=
    { init := fun _ v ↦ (v, some v)
      steps := (straightDoublingSpecs p (Multiplicative ℕ)).map roundSpecToStep
      output := fun _ s ↦ s.2.getD s.1 }
  have hsolves : ∀ (V : Fin p → Multiplicative ℕ) (r : Fin p), prot.eval V r = inclusiveScan V r :=
    by
      intro V r
      rw [OnePortProtocol.eval_eq]
      dsimp only [prot]
      have hinit : (fun i : Fin p ↦ (V i, some (V i))) =
          (fun i ↦ (V i, (initInclusiveState V).buf i)) := by
        funext i
        rw [initInclusiveState_buf]
      have hsim := execSteps_roundSpecToStep (straightDoublingSpecs p (Multiplicative ℕ)) V
        (initInclusiveState V)
      have hcor := (straightDoubling_correct V).2.1 r
      rw [hinit, hsim]
      dsimp only
      rw [← straightDoublingRun_eq_execRounds, hcor]
      rfl
  refine ⟨prot, hsolves, ?_, inclusiveScan_round_lower_bound prot hsolves⟩
  simp [prot, straightDoublingSpecs_length]

/-- Wrapping Algorithm 2 as a `OnePortProtocol` over `Multiplicative ℕ` witnesses joint non-vacuity
of `exclusiveScan_round_lower_bound` for every `p ≥ 2`. -/
theorem witness_exclusive_lower_bound_inhabited {p : ℕ} (hp : 2 ≤ p) :
    ∃ prot : OnePortProtocol p (Multiplicative ℕ) (Multiplicative ℕ × Option (Multiplicative ℕ))
        (Option (Multiplicative ℕ)),
      (∀ (V : Fin p → Multiplicative ℕ) (r : Fin p) (hr : 0 < r.1),
        prot.eval V r = exclusiveScan V r hr) ∧
      prot.steps.length = Nat.clog 2 p ∧
      Nat.clog 2 (p - 1) ≤ prot.steps.length := by
  let prot : OnePortProtocol p (Multiplicative ℕ) (Multiplicative ℕ × Option (Multiplicative ℕ))
      (Option (Multiplicative ℕ)) :=
    { init := fun _ v ↦ (v, none)
      steps := (alg2Specs p (Multiplicative ℕ)).map roundSpecToStep
      output := fun _ s ↦ s.2.getD s.1 }
  have hsolves : ∀ (V : Fin p → Multiplicative ℕ) (r : Fin p) (hr : 0 < r.1),
      prot.eval V r = exclusiveScan V r hr := by
    intro V r hr
    rw [OnePortProtocol.eval_eq]
    dsimp only [prot]
    have hinit : (fun i : Fin p ↦ (V i, (none : Option (Multiplicative ℕ)))) =
        (fun i ↦ (V i, (initScanState p (Multiplicative ℕ)).buf i)) := by
      funext i
      rw [initScanState_buf]
    have hsim := execSteps_roundSpecToStep (alg2Specs p (Multiplicative ℕ)) V
      (initScanState p (Multiplicative ℕ))
    have hcor := (alg2Run_correct_all (by omega : 1 ≤ p) V).2.1 r hr
    have hrun := alg2Run_of_ne_one (p := p) (by omega) V
    rw [hinit, hsim]
    dsimp only
    rw [← hrun, hcor]
    rfl
  refine ⟨prot, hsolves, ?_, exclusiveScan_round_lower_bound hp prot hsolves⟩
  simp [prot, alg2Specs_length]

end Papers.arxiv_2604_25667
