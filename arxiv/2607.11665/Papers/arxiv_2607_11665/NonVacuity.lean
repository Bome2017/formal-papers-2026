module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11665.ExistFailGeneral
public import Papers.arxiv_2607_11665.FirstFail
public import Papers.arxiv_2607_11665.Stability

import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Vacuity Witnesses

This module exhibits concrete, non-degenerate, multi-qubit (`q = 2`, `n = 4`, `T = 2`) and
non-deterministic gapped (`q = 1`, `n = 2`, `η = 1 / 2`) witnesses showing joint satisfiability
of all headline structures and predicates in `Papers.arxiv_2607_11665`:
- `QuantumProgram`, `HasDeterministicFailurePattern`, and `HasGapPromise` on a 2-qubit,
  4-assertion program with mixed pass/fail pattern `F = (0, 1, 0, 1)`.
- Disjoint multi-round strategies solving `ListAll`, `ExistFail`, and `FirstFail`, and their
  induced `MultiRoundUTS` instances.
- Non-deterministic gapped programs (`instabilityQ1`, `instabilityQ2`) witnessing `HasGapPromise`
  with strictly fractional failure probabilities and distinct `listAllProb` answers.
- Concrete prime-moduli CRT instance (`n = 5`, `T = 2`, primes `2, 3`) for `crt_prime_exist_ub`.
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum

/-- Non-degenerate 2-qubit, 4-assertion quantum program with prescribed deterministic failure
pattern `F : Fin 4 → Bool`, acting on computational basis state `|00⟩` with rank-1 pass/fail
projectors `|00⟩⟨00|` (pass) and `|11⟩⟨11|` (fail). -/
noncomputable def twoQubitWitnessProgram (F : Fin 4 → Bool) : QuantumProgram 2 4 where
  init := ket (zeroBits 2)
  init_norm := norm_ket (zeroBits 2)
  segments _ := 1
  projectors i := pureState (ket (fun _ : Fin 2 => F i))
  isProjector i := IsProjector.pureState (norm_ket (fun _ : Fin 2 => F i))

private theorem bareStep_twoQubitWitnessProgram (F : Fin 4 → Bool) (k : ℕ) :
    bareStep (twoQubitWitnessProgram F) k = ket (zeroBits 2) := by
  induction k with
  | zero => rw [bareStep_zero]; rfl
  | succ k ih =>
    by_cases h : k ≤ 4
    · rw [bareStep_succ_of_le _ h]
      change Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) 1
        (bareStep (twoQubitWitnessProgram F) k) = _
      rw [map_one, one_apply_eq_self, ih]
    · rw [bareStep_succ_of_gt _ h, ih]

theorem hasDeterministicFailurePattern_twoQubitWitnessProgram (F : Fin 4 → Bool) :
    HasDeterministicFailurePattern (twoQubitWitnessProgram F) F := by
  rw [hasDeterministicFailurePattern_iff]
  intro i
  have hstate : bareStateBefore (twoQubitWitnessProgram F) i = ket (zeroBits 2) := by
    rw [bareStateBefore_eq]
    exact bareStep_twoQubitWitnessProgram F (i.1 + 1)
  rw [hstate]
  constructor
  · intro hfalse
    ext y
    simp only [twoQubitWitnessProgram, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      pureState_apply, ket_apply]
    rw [Finset.sum_eq_single (zeroBits 2)]
    · have heq : (fun _ : Fin 2 => F i) = zeroBits 2 := by ext j; simp [zeroBits_apply, hfalse]
      simp [heq]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro htrue
    ext y
    simp only [twoQubitWitnessProgram, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      pureState_apply, ket_apply, WithLp.ofLp_zero, Pi.zero_apply]
    rw [Finset.sum_eq_single (zeroBits 2)]
    · have hne : zeroBits 2 ≠ (fun _ : Fin 2 => F i) := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        simp [zeroBits_apply, htrue] at h0
      simp [hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Joint non-vacuity witness for core programs, promises, strategies, and UTS reductions**:
Exhibits concrete multi-qubit (`q = 2`, `n = 4`, `T = 2`) non-degenerate objects jointly
satisfying `HasDeterministicFailurePattern`, `HasGapPromise`, `Strategy.isDisjoint`,
`Strategy.SolvesTask` (for `ListAll`, `ExistFail`, and `FirstFail`), and
`MultiRoundUTS.SolvesTask` with nontrivial Hilbert-space dimensions (`4` and `8`). -/
theorem nonvacuity_joint_strategies_and_programs :
    let F : Fin 4 → Bool := fun i => decide (i.1 = 1 ∨ i.1 = 3)
    let Q := twoQubitWitnessProgram F
    let S_list := partitionedFullReporting 4 2
    let S_first := partitionedModuloDecrement 4 2
    HasDeterministicFailurePattern Q F ∧
    HasGapPromise Q (1 / 2) ∧
    (taskList F).card = 2 ∧
    taskExist F = true ∧
    taskFirst F = some ⟨1, by omega⟩ ∧
    S_list.isDisjoint ∧
    S_list.SolvesTask (@taskList 4) ∧
    S_list.spaceBudget = 2 ∧
    S_first.isDisjoint ∧
    S_first.SolvesTask (@taskFirst 4) ∧
    S_first.SolvesTask (@taskExist 4) ∧
    S_first.spaceBudget = 3 ∧
    (inducedMultiUTS S_first).SolvesTask (@taskFirst 4) ∧
    (∀ t : Fin 2, Fintype.card (Fin (S_first.rounds t).ancillas → Bool) = 8) := by
  intro F Q S_list S_first
  have hceil : ceilDiv 4 2 = 2 := by
    have h1 := le_ceilDiv_mul (n := 4) (T := 2) (by omega)
    have h2 := ceilDiv_mul_le 4 2
    omega
  have hdet : HasDeterministicFailurePattern Q F :=
    hasDeterministicFailurePattern_twoQubitWitnessProgram F
  have hgap : HasGapPromise Q (1 / 2) := hdet.hasGapPromise (by norm_num) (by norm_num)
  have hlist_card : (taskList F).card = 2 := by
    have hset : taskList F = {⟨1, by omega⟩, ⟨3, by omega⟩} := by
      ext i
      rw [mem_taskList]
      fin_cases i <;> decide
    rw [hset]
    decide
  have hex : taskExist F = true :=
    (taskExist_eq_true_iff F).mpr ⟨⟨1, by omega⟩, by decide⟩
  have hfirst : taskFirst F = some ⟨1, by omega⟩ :=
    (moduloDecrement_example_n4).2.1
  have hlist_disj : S_list.isDisjoint := partitionedFullReporting_isDisjoint 4 2
  have hlist_sol : S_list.SolvesTask (@taskList 4) :=
    partitionedFullReporting_solves_listAll (by omega)
  have hlist_sp : S_list.spaceBudget = 2 := by
    rw [partitionedFullReporting_spaceBudget (by omega), hceil]
  have hfirst_disj : S_first.isDisjoint := partitionedModuloDecrement_isDisjoint 4 2
  have hfirst_sol : S_first.SolvesTask (@taskFirst 4) :=
    partitionedModuloDecrement_solves_firstFail (by omega)
  have hex_sol : S_first.SolvesTask (@taskExist 4) := Strategy.solvesTask_exist_of_first hfirst_sol
  have hfirst_sp : S_first.spaceBudget = 3 := by
    rw [partitionedModuloDecrement_spaceBudget (by omega), hceil]
    decide
  have huts : (inducedMultiUTS S_first).SolvesTask (@taskFirst 4) :=
    strategy_to_uts_reduction_first S_first hfirst_sol
  have hdim : ∀ t : Fin 2, Fintype.card (Fin (S_first.rounds t).ancillas → Bool) = 8 := by
    intro t
    have hanc : (S_first.rounds t).ancillas = 3 := by
      rw [partitionedModuloDecrement_ancillas 4 2 t, hceil]
      decide
    rw [Fintype.card_pi]
    simp [hanc]
  exact ⟨hdet, hgap, hlist_card, hex, hfirst, hlist_disj, hlist_sol, hlist_sp,
    hfirst_disj, hfirst_sol, hex_sol, hfirst_sp, huts, hdim⟩

/-- **Joint non-vacuity witness for Appendix B gapped programs and CRT prime-moduli strategy**:
Exhibits the non-deterministic gapped programs `instabilityQ1` and `instabilityQ2` (with
`η = 1 / 2` and distinct `listAllProb` answers `{0}` vs `{0, 1}`), plus a concrete 2-round CRT
strategy (`n = 5`, `T = 2`, primes `2, 3`) for `ExistFail`. -/
theorem nonvacuity_stability_gapped_and_crt :
    HasGapPromise instabilityQ1 (1 / 2) ∧
    HasGapPromise instabilityQ2 (1 / 2) ∧
    listAllProb instabilityQ1 (1 / 2) = {0} ∧
    listAllProb instabilityQ2 (1 / 2) = {0, 1} ∧
    (∃ S : Strategy 5 2, S.SolvesTask (@taskExist 5) ∧ S.spaceBudget ≤ 3) := by
  have hfacts := instability_example_facts
  have hcrt : ∃ S : Strategy 5 2, S.SolvesTask (@taskExist 5) ∧ S.spaceBudget ≤ 3 := by
    let p : Fin 2 → ℕ := ![2, 3]
    have hp_prime : ∀ t : Fin 2, Nat.Prime (p t) := by
      intro t; fin_cases t <;> decide
    have hp_inj : Function.Injective p := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [p]
    have hp_prod : 5 < ∏ t : Fin 2, p t := by
      simp [p, Fin.prod_univ_two]
    have hp_le : ∀ t : Fin 2, p t ≤ 3 := by
      intro t; fin_cases t <;> decide
    rcases crt_prime_exist_ub p hp_prime hp_inj hp_prod hp_le with ⟨S, hsol, hsp⟩
    have hclog3 : Nat.clog 2 3 + 1 = 3 := by decide
    rw [hclog3] at hsp
    exact ⟨S, hsol, hsp⟩
  exact ⟨hfacts.1, hfacts.2.1, hfacts.2.2.1, hfacts.2.2.2, hcrt⟩

end Papers.arxiv_2607_11665
