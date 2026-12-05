module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slim Barkallah, Luke Bailey, Kaiyue Wen,
   Mohammed Abouzaid, Tengyu Ma, "Pseudo-Formalization for Automatic Proof Verification",
   arXiv:2605.20531, https://arxiv.org/abs/2605.20531. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20531.PseudoFormal
public import Papers.arxiv_2605_20531.TuringSimulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Context Cost of Block-Wise Verification

This module proves the main theoretical results of Barkallah et al. (arXiv:2605.20531),
**Theorem 2** (`thm:context-formal`, Appendix A) and **Theorem 1** (`thm:context-informal`,
Section 2), together with concrete non-degenerate positive and negative joint non-vacuity
witnesses.

## Main definitions

- `callAccepts`: extracts the Boolean module accept/reject verdict from a Transformer call's
  generated output sequence.
- `scanHasTrueTM`, `hasTrueVerifier`: concrete linear-time `BlockWiseVerifier Bool` backed by a
  genuine scanning/erasing `Cslib.Turing.SingleTapeTM (ContextSymbol Bool)`.
- `witnessForest`, `witnessDepGraph`, `witnessAcceptedProof`, `witnessRejectedProof`: concrete
  3-node, depth-2, `(2, 3)`-good Pseudo-Formal proofs with non-trivial DAG dependencies.

## Main results

- `context_cost_of_block_wise_verification_formal` (Theorem 2, `thm:context-formal`):
  for any fixed block-wise verification algorithm `A`, there exist a fixed-size Transformer `T₁`
  and a constant `c_A` (depending only on `A`) such that for every `(D, L)`-good Pseudo-Formal
  proof `P` on `n` modules (`1 ≤ L`), `A` on `P` is simulated by `n` calls to `T₁`, each with
  total autoregressive context length at most `c_A * L * (L + D + 1)`, whose conjunction equals
  `A.accepts P`.
- `context_cost_of_block_wise_verification` (Theorem 1, `thm:context-informal`):
  corollary showing the per-call context-length bound depends only on `(D, L)` and is independent
  of the proof size `n`.
- `witness_joint_nonvacuity`: unconditional instantiation of Theorem 2 on both
  `witnessAcceptedProof` (accepted) and `witnessRejectedProof` (rejected) under `hasTrueVerifier`.
-/

public section

namespace Papers.arxiv_2605_20531

open Cslib.Turing

/-- Extract the Boolean verdict from a Transformer call's generated token sequence: returns `true`
iff the output sequence emits `.outSym ContextSymbol.accept`. -/
def callAccepts {α State : Type} (generated : List (SimVocab (ContextSymbol α) State)) : Bool :=
  generated.any fun tok ↦
    match tok with
    | .outSym .accept => true
    | _ => false

private lemma callAccepts_eq_true_iff {α State : Type}
    (generated : List (SimVocab (ContextSymbol α) State)) :
    callAccepts generated = true ↔ .outSym .accept ∈ generated := by
  simp only [callAccepts, List.any_eq_true]
  constructor
  · rintro ⟨tok, hmem, htok⟩
    cases tok with
    | outSym s =>
      cases s with
      | accept => exact hmem
      | _ => simp at htok
    | _ => simp at htok
  · intro hmem
    exact ⟨.outSym .accept, hmem, rfl⟩

lemma callAccepts_simGenerated_verdict {α : Type} [Fintype α]
    (tm : SingleTapeTM (ContextSymbol α)) (input : List (ContextSymbol α)) (b : Bool) (T : ℕ) :
    callAccepts (simGenerated tm input
      [if b then ContextSymbol.accept else ContextSymbol.reject] T) = b := by
  rw [Bool.eq_iff_iff, callAccepts_eq_true_iff, mem_simGenerated_iff]
  have hnot := mem_cotTokens_ne_outSym tm input T ContextSymbol.accept
  cases b <;> simp [hnot]

/-- **Theorem 2** (`thm:context-formal`, Appendix A of arXiv:2605.20531):
Fix a block-wise verification algorithm `A` (Definition 3). There exist a fixed-size decoder-only
projected pre-norm Transformer `T₁` and a constant `c_A : ℕ` depending solely on `A` such that for
every `n D L : ℕ` with `1 ≤ L` and every `(D, L)`-good Pseudo-Formal proof `P` on `n` modules
(Definition 2), `A` on `P` is simulated by `n` calls to `T₁` (one per module `v : Fin n`), each
call runs autoregressively with total prompt-plus-generation context length at most
`c_A * L * (L + D + 1)`, and aggregating the `n` call verdicts by conjunction equals `A.accepts P`.
Proved unconditionally under standard Lean axioms. -/
theorem context_cost_of_block_wise_verification_formal {α : Type} [Fintype α]
    (A : BlockWiseVerifier α) :
    ∃ (T₁ : ProjectedPreNormTransformer (SimVocab (ContextSymbol α) A.tm.State))
      (c_A : ℕ),
      ∀ {n D L : ℕ} (P : PseudoFormalProof α n),
        P.IsGood D L → 1 ≤ L →
        ∃ gen : Fin n → List (SimVocab (ContextSymbol α) A.tm.State),
          (∀ v : Fin n,
            let prompt := simPrompt A.tm (serializeContext (P.moduleContext v))
            T₁.Generates prompt (gen v) ∧
            (prompt ++ gen v).length ≤ c_A * L * (L + D + 1)) ∧
          ((List.finRange n).all fun v ↦ callAccepts (gen v)) = A.accepts P := by
  refine ⟨tmSimulator A.tm, 7 * (A.timeSlope + 1) + A.timeOffset + 3, ?_⟩
  intro n D L P hgood hL
  have hper : ∀ v : Fin n,
      ∃ g : List (SimVocab (ContextSymbol α) A.tm.State),
        (tmSimulator A.tm).Generates (simPrompt A.tm (serializeContext (P.moduleContext v))) g ∧
        (simPrompt A.tm (serializeContext (P.moduleContext v)) ++ g).length ≤
          (7 * (A.timeSlope + 1) + A.timeOffset + 3) * L * (L + D + 1) ∧
        callAccepts g = A.decide (P.moduleContext v) := by
    intro v
    let ctx := P.moduleContext v
    let x := serializeContext ctx
    let outSym : ContextSymbol α :=
      if A.decide ctx then ContextSymbol.accept else ContextSymbol.reject
    obtain ⟨T, _, hgen, hlen⟩ :=
      merrill_sabharwal_tm_simulation A.tm (A.verifies_in_linear_time ctx)
    refine ⟨simGenerated A.tm x [outSym] T, hgen, ?_, ?_⟩
    · have hx_le : x.length ≤ 7 * L * (L + D + 1) := hgood.serializeContext_length_le hL v
      have hpos : 1 ≤ L * (L + D + 1) := by nlinarith
      simp only [List.length_singleton] at hlen
      calc
        (simPrompt A.tm x ++ simGenerated A.tm x [outSym] T).length
            ≤ 1 + x.length + (A.timeSlope * x.length + A.timeOffset) + 1 + 1 := hlen
        _ = (A.timeSlope + 1) * x.length + (A.timeOffset + 3) := by ring
        _ ≤ (A.timeSlope + 1) * (7 * L * (L + D + 1)) +
              (A.timeOffset + 3) * (L * (L + D + 1)) :=
            Nat.add_le_add
              (Nat.mul_le_mul_left (A.timeSlope + 1) hx_le)
              (Nat.le_mul_of_pos_right _ (by omega))
        _ = (7 * (A.timeSlope + 1) + A.timeOffset + 3) * L * (L + D + 1) := by ring
    · exact callAccepts_simGenerated_verdict A.tm x (A.decide ctx) T
  choose gen hgen using hper
  refine ⟨gen, fun v ↦ ⟨(hgen v).1, (hgen v).2.1⟩, ?_⟩
  rw [Bool.eq_iff_iff, BlockWiseVerifier.accepts_eq_true_iff, List.all_eq_true]
  constructor
  · intro hall v
    rw [← (hgen v).2.2]
    exact hall v (List.mem_finRange v)
  · intro hall v _
    rw [(hgen v).2.2]
    exact hall v

/-- **Theorem 1** (`thm:context-informal`, Section 2 of arXiv:2605.20531):
Fix a block-wise verification algorithm `A` (Definition 3). There exist a fixed-size Transformer
`T₁` and a context-length bound `contextBound D L` completely independent of the number of modules
`n` such that for any `(D, L)`-good Pseudo-Formal proof `P` on `n` modules (`1 ≤ L`), `A` on `P`
is simulated by `n = O(n)` calls to `T₁`, each with context length at most `contextBound D L`,
whose conjunction matches `A.accepts P`. -/
theorem context_cost_of_block_wise_verification {α : Type} [Fintype α]
    (A : BlockWiseVerifier α) :
    ∃ (T₁ : ProjectedPreNormTransformer (SimVocab (ContextSymbol α) A.tm.State))
      (contextBound : ℕ → ℕ → ℕ),
      ∀ {n D L : ℕ} (P : PseudoFormalProof α n),
        P.IsGood D L → 1 ≤ L →
        ∃ gen : Fin n → List (SimVocab (ContextSymbol α) A.tm.State),
          (∀ v : Fin n,
            let prompt := simPrompt A.tm (serializeContext (P.moduleContext v))
            T₁.Generates prompt (gen v) ∧
            (prompt ++ gen v).length ≤ contextBound D L) ∧
          ((List.finRange n).all fun v ↦ callAccepts (gen v)) = A.accepts P := by
  obtain ⟨T₁, c_A, h⟩ := context_cost_of_block_wise_verification_formal A
  exact ⟨T₁, fun D L ↦ c_A * L * (L + D + 1), fun P hgood hL ↦ h P hgood hL⟩

/-!
## Concrete Non-Degenerate Joint Non-Vacuity Witnesses

We construct an explicit linear-time `BlockWiseVerifier Bool` (`hasTrueVerifier`, backed by the
2-state scanning/erasing single-tape Turing machine `scanHasTrueTM`) together with two concrete
3-node, depth-2, `(2, 3)`-good Pseudo-Formal proofs (`witnessAcceptedProof` and
`witnessRejectedProof`) having non-trivial DAG edges and scope inheritance, and instantiate
Theorem 2 on both proofs simultaneously.
-/

section NonVacuityWitnesses

/-- A concrete 2-state single-tape Turing machine over `ContextSymbol Bool` that scans the entire
input string left-to-right, erases every input cell, tracks whether `.char true` appeared, and
halts with `[.accept]` if so and `[.reject]` otherwise, in exactly `input.length + 1` steps. -/
def scanHasTrueTM : SingleTapeTM (ContextSymbol Bool) where
  State := Bool
  q₀ := false
  tr seen sym :=
    match sym with
    | some c =>
        (⟨none, some .right⟩, some (seen || decide (c = .char true)))
    | none =>
        (⟨some (if seen then .accept else .reject), none⟩, none)

private lemma biTape_moveRight_write_none_mk₁ (c : ContextSymbol Bool)
    (rest : List (ContextSymbol Bool)) :
    ((BiTape.mk₁ (c :: rest)).write none).moveRight = BiTape.mk₁ rest := by
  cases rest <;> rfl

private lemma scanHasTrueTM_relatesInSteps (xs : List (ContextSymbol Bool)) (seen : Bool) :
    Relation.RelatesInSteps scanHasTrueTM.TransitionRelation
      ⟨some seen, BiTape.mk₁ xs⟩
      (scanHasTrueTM.haltCfg
        [if seen || xs.any (fun c ↦ decide (c = .char true)) then .accept else .reject])
      (xs.length + 1) := by
  induction xs generalizing seen with
  | nil =>
    have hstep : scanHasTrueTM.TransitionRelation ⟨some seen, BiTape.mk₁ []⟩
        (scanHasTrueTM.haltCfg [if seen then .accept else .reject]) := by
      cases seen <;> rfl
    simpa [List.any_nil, Bool.or_false] using
      Relation.RelatesInSteps.tail _ _ _ 0 (Relation.RelatesInSteps.refl _) hstep
  | cons c rest ih =>
    have hstep : scanHasTrueTM.TransitionRelation
        ⟨some seen, BiTape.mk₁ (c :: rest)⟩
        ⟨some (seen || decide (c = .char true)), BiTape.mk₁ rest⟩ := by
      rw [tm_transitionRelation_iff, tm_step_some scanHasTrueTM seen (BiTape.mk₁ (c :: rest))]
      change some (SingleTapeTM.Cfg.mk (tm := scanHasTrueTM)
        (some (seen || decide (c = .char true)))
        ((BiTape.mk₁ (c :: rest)).write none).moveRight) = _
      rw [biTape_moveRight_write_none_mk₁]
    have htail := ih (seen || decide (c = .char true))
    have hor : ((seen || decide (c = .char true)) || rest.any fun x ↦ decide (x = .char true)) =
        (seen || (c :: rest).any fun x ↦ decide (x = .char true)) := by
      simp [List.any_cons, Bool.or_assoc]
    rw [hor] at htail
    have hcomb := Relation.RelatesInSteps.head _ _ _ _ hstep htail
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- Concrete linear-time `BlockWiseVerifier Bool` that accepts a module context iff its serialized
representation contains at least one `.char true` symbol (`timeSlope = 1`, `timeOffset = 1`). -/
def hasTrueVerifier : BlockWiseVerifier Bool where
  tm := scanHasTrueTM
  decide ctx := (serializeContext ctx).any fun c ↦ decide (c = .char true)
  timeSlope := 1
  timeOffset := 1
  verifies_in_linear_time ctx := by
    refine ⟨(serializeContext ctx).length + 1, by omega, ?_⟩
    have hinit : scanHasTrueTM.initCfg (serializeContext ctx) =
        ⟨some false, BiTape.mk₁ (serializeContext ctx)⟩ := rfl
    rw [hinit]
    simpa [Bool.false_or] using scanHasTrueTM_relatesInSteps (serializeContext ctx) false

private lemma transGen_val_lt {n : ℕ} {r : Fin n → Fin n → Prop}
    (hdec : ∀ a b, r a b → b.val < a.val) {a b : Fin n} (h : Relation.TransGen r a b) :
    b.val < a.val := by
  induction h with
  | single h1 => exact hdec _ _ h1
  | tail _ hlast ih => exact Nat.lt_trans (hdec _ _ hlast) ih

/-- Concrete depth-2 scope-inheritance forest on `Fin 3` (`0 ← 1 ← 2`). -/
def witnessForest : RootedForest 3 where
  parent
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some 0
    | ⟨2, _⟩ => some 1
  acyclic v h := by
    have hlt := transGen_val_lt (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> cases hab <;> decide) h
    omega

/-- Concrete non-trivial invocation-dependency DAG on `Fin 3` (`2 → 1`, `2 → 0`, `1 → 0`). -/
def witnessDepGraph : Digraph (Fin 3) where
  Adj a b := b.val < a.val

lemma witnessDepGraph_isDAG : IsDAG witnessDepGraph := by
  intro v h
  have hlt := transGen_val_lt (fun _ _ hab ↦ hab) h
  omega

/-- Concrete 3-node, depth-2, `(2, 3)`-good Pseudo-Formal proof accepted by `hasTrueVerifier`. -/
def witnessAcceptedProof : PseudoFormalProof Bool 3 where
  modules
    | ⟨0, _⟩ => ⟨[true], [true], [true]⟩
    | ⟨1, _⟩ => ⟨[false, true], [true], [true, false]⟩
    | ⟨2, _⟩ => ⟨[true], [false, true], [true, true, false]⟩
  depGraph := witnessDepGraph
  depGraph_isDAG := witnessDepGraph_isDAG
  scopeForest := witnessForest
  dep_card_le_proof_length v := by
    classical
    fin_cases v
    · have h : (Finset.univ.filter fun u : Fin 3 ↦ witnessDepGraph.Adj 0 u) = ∅ := by
        ext u; fin_cases u <;> simp [witnessDepGraph]
      simp [h]
    · have h : (Finset.univ.filter fun u : Fin 3 ↦ witnessDepGraph.Adj 1 u) = {0} := by
        ext u; fin_cases u <;> simp [witnessDepGraph]
      simp [h]
    · have h : (Finset.univ.filter fun u : Fin 3 ↦ witnessDepGraph.Adj 2 u) = {0, 1} := by
        ext u; fin_cases u <;> simp [witnessDepGraph]
      simp [h]

/-- Concrete 3-node, depth-2, `(2, 3)`-good Pseudo-Formal proof rejected by `hasTrueVerifier`. -/
def witnessRejectedProof : PseudoFormalProof Bool 3 where
  modules
    | ⟨0, _⟩ => ⟨[false], [false], [false]⟩
    | ⟨1, _⟩ => ⟨[false, false], [false], [false, false]⟩
    | ⟨2, _⟩ => ⟨[false], [false, false], [false, false, false]⟩
  depGraph := witnessDepGraph
  depGraph_isDAG := witnessDepGraph_isDAG
  scopeForest := witnessForest
  dep_card_le_proof_length v := by
    classical
    fin_cases v
    · have h : (Finset.univ.filter fun u : Fin 3 ↦ witnessDepGraph.Adj 0 u) = ∅ := by
        ext u; fin_cases u <;> simp [witnessDepGraph]
      simp [h]
    · have h : (Finset.univ.filter fun u : Fin 3 ↦ witnessDepGraph.Adj 1 u) = {0} := by
        ext u; fin_cases u <;> simp [witnessDepGraph]
      simp [h]
    · have h : (Finset.univ.filter fun u : Fin 3 ↦ witnessDepGraph.Adj 2 u) = {0, 1} := by
        ext u; fin_cases u <;> simp [witnessDepGraph]
      simp [h]

private lemma witnessForest_depth (v : Fin 3) : witnessForest.depth v = v.val := by
  have h0 : witnessForest.depth 0 = 0 :=
    witnessForest.depth_eq_zero_of_parent_none rfl
  have h1 : witnessForest.depth 1 = 1 := by
    rw [witnessForest.depth_eq_succ_of_parent_some (p := 0) rfl, h0]
  have h2 : witnessForest.depth 2 = 2 := by
    rw [witnessForest.depth_eq_succ_of_parent_some (p := 1) rfl, h1]
  fin_cases v
  · exact h0
  · exact h1
  · exact h2

lemma witnessAcceptedProof_isGood : witnessAcceptedProof.IsGood 2 3 where
  depth_lt := by decide
  depth_le v := by
    change witnessForest.depth v ≤ 2
    rw [witnessForest_depth v]; omega
  premises_le v := by fin_cases v <;> decide
  conclusion_le v := by fin_cases v <;> decide
  proof_le v := by fin_cases v <;> decide

lemma witnessRejectedProof_isGood : witnessRejectedProof.IsGood 2 3 where
  depth_lt := by decide
  depth_le v := by
    change witnessForest.depth v ≤ 2
    rw [witnessForest_depth v]; omega
  premises_le v := by fin_cases v <;> decide
  conclusion_le v := by fin_cases v <;> decide
  proof_le v := by fin_cases v <;> decide

lemma hasTrueVerifier_accepts_witnessAcceptedProof :
    hasTrueVerifier.accepts witnessAcceptedProof = true := by
  rw [BlockWiseVerifier.accepts_eq_true_iff]
  intro v
  simp only [hasTrueVerifier, List.any_eq_true, decide_eq_true_eq]
  refine ⟨ContextSymbol.char true, ?_, rfl⟩
  rw [char_mem_serializeContext_moduleContext_iff]
  right; right; right; right
  fin_cases v <;> decide

lemma hasTrueVerifier_rejects_witnessRejectedProof :
    hasTrueVerifier.accepts witnessRejectedProof = false := by
  have h0 : hasTrueVerifier.decide (witnessRejectedProof.moduleContext 0) = false := by
    simp only [hasTrueVerifier, List.any_eq_false, decide_eq_true_eq]
    intro c hc hEq
    subst hEq
    rw [char_mem_serializeContext_moduleContext_iff] at hc
    rcases hc with ⟨u, _, hmem⟩ | ⟨u, _, hmem⟩ | hmem | hmem | hmem
    · fin_cases u <;> simp [witnessRejectedProof] at hmem
    · fin_cases u <;> simp [witnessRejectedProof] at hmem
    · simp [witnessRejectedProof] at hmem
    · simp [witnessRejectedProof] at hmem
    · simp [witnessRejectedProof] at hmem
  cases h : hasTrueVerifier.accepts witnessRejectedProof with
  | false => rfl
  | true =>
    have hall := (BlockWiseVerifier.accepts_eq_true_iff hasTrueVerifier witnessRejectedProof).mp h 0
    rw [h0] at hall
    cases hall

/-- Joint non-vacuity witness for Theorem 2: on the concrete linear-time verifier `hasTrueVerifier`,
there exist a fixed-size Transformer `T₁` and constant `c_A` simultaneously simulating
`hasTrueVerifier` on both the accepted 3-node depth-2 proof `witnessAcceptedProof` (verdict `true`)
and the rejected 3-node depth-2 proof `witnessRejectedProof` (verdict `false`), with every call's
context length bounded by `c_A * 3 * (3 + 2 + 1)`. -/
theorem witness_joint_nonvacuity :
    ∃ (T₁ : ProjectedPreNormTransformer (SimVocab (ContextSymbol Bool) hasTrueVerifier.tm.State))
      (c_A : ℕ)
      (genAcc genRej : Fin 3 → List (SimVocab (ContextSymbol Bool) hasTrueVerifier.tm.State)),
      (∀ v : Fin 3,
        let pAcc := simPrompt hasTrueVerifier.tm
          (serializeContext (witnessAcceptedProof.moduleContext v))
        T₁.Generates pAcc (genAcc v) ∧ (pAcc ++ genAcc v).length ≤ c_A * 3 * (3 + 2 + 1)) ∧
      ((List.finRange 3).all fun v ↦ callAccepts (genAcc v)) = true ∧
      (∀ v : Fin 3,
        let pRej := simPrompt hasTrueVerifier.tm
          (serializeContext (witnessRejectedProof.moduleContext v))
        T₁.Generates pRej (genRej v) ∧ (pRej ++ genRej v).length ≤ c_A * 3 * (3 + 2 + 1)) ∧
      ((List.finRange 3).all fun v ↦ callAccepts (genRej v)) = false := by
  obtain ⟨T₁, c_A, hthm⟩ := context_cost_of_block_wise_verification_formal hasTrueVerifier
  obtain ⟨genAcc, hAccCalls, hAccAgg⟩ := hthm witnessAcceptedProof witnessAcceptedProof_isGood
    (by decide : 1 ≤ 3)
  obtain ⟨genRej, hRejCalls, hRejAgg⟩ := hthm witnessRejectedProof witnessRejectedProof_isGood
    (by decide : 1 ≤ 3)
  rw [hasTrueVerifier_accepts_witnessAcceptedProof] at hAccAgg
  rw [hasTrueVerifier_rejects_witnessRejectedProof] at hRejAgg
  exact ⟨T₁, c_A, genAcc, genRej, hAccCalls, hAccAgg, hRejCalls, hRejAgg⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_20531
