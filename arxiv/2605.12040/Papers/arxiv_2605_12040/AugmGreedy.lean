module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12040.Defs
import Mathlib.Tactic.Linarith

/-!
# Unified Augmented Greedy State Machine and Core Invariants

Density pair order, mode-parameterized augmented greedy state machine covering Mechanism 1
(`alg:augm_greedy`, literal and repaired), Mechanism 3 (`alg:augm_greedy_fix`), the Appendix B
no-stop variant (`prop:stop`), and Reading-A re-insertion semantics, together with exact
branch-transition lemmas and global trace invariants for *Position Auctions with a Capacity
Constraint* (`arXiv:2605.12040`).

## Main definitions

* `pairLt`, `minPair`: decreasing-density strict linear order on agent-position pairs.
* `AugmGreedyMode`, `AugmGreedyState`, `initState`, `augmGreedyStep`, `augmGreedyTrace`,
  `augmGreedyFinal`, `augmGreedyAlloc`: unified state machine.
* `augmGreedyLiteral`, `augmGreedy`, `augmGreedyFix`, `augmGreedyFixNoStop`,
  `augmGreedyFixReadingA`: mode specializations and Reading-A variant.
* `expectedWelfareFinalMech`, `expectedWelfareFinalMechLiteral`, `expectedWelfareFinalMechFix`:
  expected social welfare of Mechanism 2 (`alg:final_mech`) and Mechanism 4 (`alg:final_mech_fix`).

## Main results

* `augmGreedyStep_of_halted`, `augmGreedyStep_of_empty`, `augmGreedyStep_none_fit`,
  `augmGreedyStep_none_fail_stop`, `augmGreedyStep_none_fail_cont`, `augmGreedyStep_some_replace`,
  `augmGreedyStep_some_reject`, `augmGreedyStep_some_fail_stop`, `augmGreedyStep_some_fail_cont`:
  exact branch transition equations.
* `augmGreedyTrace_active_and_matching`, `augmGreedyTrace_card_ge_or_halted`,
  `augmGreedyFinal_halted`, `augmGreedyTrace_remCap_add_usedCapacity`,
  `augmGreedyTrace_remCap_nonneg`, `augmGreedyAlloc_isFeasible`: global feasibility, termination,
  and capacity-accounting invariants.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Pair Density Order -/

/-- Strict total order on agent-position pairs `(i, j)` by decreasing density `v_{ij} / s_i`,
breaking ties lexicographically first by agent index `i` and then by position index `j`
(`main.tex:309,327,472,489`). -/
@[expose] def pairLt {n k : ℕ} (inst : MatchingInstance n k)
    (p q : Fin n × Fin k) : Prop :=
  inst.density q.1 q.2 < inst.density p.1 p.2 ∨
    (inst.density p.1 p.2 = inst.density q.1 q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- Characterization of `pairLt` via density comparison and lexicographic tie-breaking. -/
theorem pairLt_iff {n k : ℕ} (inst : MatchingInstance n k) (p q : Fin n × Fin k) :
    pairLt inst p q ↔
      inst.density q.1 q.2 < inst.density p.1 p.2 ∨
        (inst.density p.1 p.2 = inst.density q.1 q.2 ∧
          (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := Iff.rfl

/-- `pairLt` is irreflexive. -/
theorem pairLt_irrefl {n k : ℕ} (inst : MatchingInstance n k) (p : Fin n × Fin k) :
    ¬ pairLt inst p p := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

/-- `pairLt` is transitive. -/
theorem pairLt_trans {n k : ℕ} (inst : MatchingInstance n k) {p q r : Fin n × Fin k}
    (hpq : pairLt inst p q) (hqr : pairLt inst q r) : pairLt inst p r := by
  rcases hpq with h₁ | ⟨he₁, h₁ | ⟨hp₁, h₁⟩⟩ <;> rcases hqr with h₂ | ⟨he₂, h₂ | ⟨hp₂, h₂⟩⟩
  · exact Or.inl (lt_trans h₂ h₁)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₁.symm ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂, Or.inl (lt_trans h₁ h₂)⟩
  · exact Or.inr ⟨he₁.trans he₂, Or.inl (hp₂ ▸ h₁)⟩
  · exact Or.inl (he₁.symm ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂, Or.inl (hp₁.symm ▸ h₂)⟩
  · exact Or.inr ⟨he₁.trans he₂, Or.inr ⟨hp₁.trans hp₂, lt_trans h₁ h₂⟩⟩

/-- `pairLt` is asymmetric. -/
theorem pairLt_asymm {n k : ℕ} (inst : MatchingInstance n k) {p q : Fin n × Fin k}
    (h : pairLt inst p q) : ¬ pairLt inst q p :=
  fun h' ↦ pairLt_irrefl inst p (pairLt_trans inst h h')

/-- `pairLt` satisfies trichotomy. -/
theorem pairLt_trichotomy {n k : ℕ} (inst : MatchingInstance n k) (p q : Fin n × Fin k) :
    pairLt inst p q ∨ p = q ∨ pairLt inst q p := by
  rcases lt_trichotomy (inst.density q.1 q.2) (inst.density p.1 p.2) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
    · exact Or.inl (Or.inr ⟨h.symm, Or.inl h₁⟩)
    · rcases lt_trichotomy p.2 q.2 with h₂ | h₂ | h₂
      · exact Or.inl (Or.inr ⟨h.symm, Or.inr ⟨h₁, h₂⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext h₁ h₂))
      · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inr ⟨h₁.symm, h₂⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inl h₁⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- If `pairLt inst p q`, then `inst.density q.1 q.2 ≤ inst.density p.1 p.2`. -/
theorem pairLt_density_le {n k : ℕ} {inst : MatchingInstance n k} {p q : Fin n × Fin k}
    (h : pairLt inst p q) : inst.density q.1 q.2 ≤ inst.density p.1 p.2 := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- The unique highest-priority pair (minimum under `pairLt`) in a nonempty finset `S`. -/
noncomputable def minPair {n k : ℕ} (inst : MatchingInstance n k)
    (S : Finset (Fin n × Fin k)) (hS : S.Nonempty) : Fin n × Fin k :=
  Classical.choose (exists_min_of_strictLinear (pairLt inst)
    (fun a b ↦ pairLt_trans inst a b) (pairLt_trichotomy inst) S hS)

/-- `minPair` belongs to `S`. -/
theorem minPair_mem {n k : ℕ} (inst : MatchingInstance n k) (S : Finset (Fin n × Fin k))
    (hS : S.Nonempty) : minPair inst S hS ∈ S :=
  (Classical.choose_spec (exists_min_of_strictLinear (pairLt inst)
    (fun a b ↦ pairLt_trans inst a b) (pairLt_trichotomy inst) S hS)).1

/-- `minPair` precedes every other element of `S` under `pairLt`. -/
theorem minPair_le {n k : ℕ} (inst : MatchingInstance n k) (S : Finset (Fin n × Fin k))
    (hS : S.Nonempty) {q : Fin n × Fin k} (hq : q ∈ S) :
    q = minPair inst S hS ∨ pairLt inst (minPair inst S hS) q :=
  (Classical.choose_spec (exists_min_of_strictLinear (pairLt inst)
    (fun a b ↦ pairLt_trans inst a b) (pairLt_trichotomy inst) S hS)).2 q hq

/-- Characterization of `minPair` by uniqueness. -/
theorem minPair_eq_of_mem_of_le {n k : ℕ} (inst : MatchingInstance n k)
    (S : Finset (Fin n × Fin k)) (hS : S.Nonempty) {p : Fin n × Fin k}
    (hp : p ∈ S) (hmin : ∀ q ∈ S, q = p ∨ pairLt inst p q) :
    minPair inst S hS = p := by
  rcases hmin (minPair inst S hS) (minPair_mem inst S hS) with heq | hlt
  · exact heq
  · rcases minPair_le inst S hS hp with heq' | hlt'
    · exact heq'.symm
    · exact absurd hlt' (pairLt_asymm inst hlt)

/-! ### Augmented Greedy Modes and State Machine -/

/-- Algorithm mode distinguishing Mechanism 1 (literal with `s_i ≥ s_{i'}` and repaired without
`s_i ≥ s_{i'}`), Mechanism 3 (`alg:augm_greedy_fix`), and the no-stop relaxation of Appendix B
(`prop:stop`). -/
inductive AugmGreedyMode where
  /-- Literal Mechanism 1 (`main.tex:306-324`): occupied fit check `w + s_{i'} - s_i ≥ 0` and
  replacement condition `v_{ij} > v_{i'j} ∧ s_i ≥ s_{i'}`. -/
  | mech1Literal
  /-- Repaired Mechanism 1: occupied fit check `w + s_{i'} - s_i ≥ 0` and replacement condition
  `v_{ij} > v_{i'j}`. -/
  | mech1Repaired
  /-- Mechanism 3 (`main.tex:469-487`): occupied fit check `w - s_i ≥ 0` and replacement condition
  `v_{ij} > v_{i'j} ∨ (v_{ij} = v_{i'j} ∧ (s_i < s_{i'} ∨ (s_i = s_{i'} ∧ i < i')))`. -/
  | mech3Fix
  /-- Appendix B no-stop relaxation of Mechanism 3 (`main.tex:754-763`): skips non-fitting pairs
  instead of halting. -/
  | mech3NoStop
  deriving DecidableEq, Repr

/-- Occupied-position capacity check for a given mode. -/
@[expose] def AugmGreedyMode.fitsOccupied (mode : AugmGreedyMode) (w s_i s_ip : ℝ) : Prop :=
  match mode with
  | .mech1Literal | .mech1Repaired => s_i ≤ w + s_ip
  | .mech3Fix | .mech3NoStop => s_i ≤ w

/-- Occupied-position fit condition for literal Mechanism 1. -/
@[simp] theorem AugmGreedyMode.fitsOccupied_mech1Literal (w s_i s_ip : ℝ) :
    AugmGreedyMode.mech1Literal.fitsOccupied w s_i s_ip ↔ s_i ≤ w + s_ip := Iff.rfl

/-- Occupied-position fit condition for repaired Mechanism 1. -/
@[simp] theorem AugmGreedyMode.fitsOccupied_mech1Repaired (w s_i s_ip : ℝ) :
    AugmGreedyMode.mech1Repaired.fitsOccupied w s_i s_ip ↔ s_i ≤ w + s_ip := Iff.rfl

/-- Occupied-position fit condition for Mechanism 3. -/
@[simp] theorem AugmGreedyMode.fitsOccupied_mech3Fix (w s_i s_ip : ℝ) :
    AugmGreedyMode.mech3Fix.fitsOccupied w s_i s_ip ↔ s_i ≤ w := Iff.rfl

/-- Occupied-position fit condition for no-stop Mechanism 3. -/
@[simp] theorem AugmGreedyMode.fitsOccupied_mech3NoStop (w s_i s_ip : ℝ) :
    AugmGreedyMode.mech3NoStop.fitsOccupied w s_i s_ip ↔ s_i ≤ w := Iff.rfl

/-- Whether failing a capacity check halts execution (`true`) or skips the pair (`false`). -/
@[expose] def AugmGreedyMode.stopOnFail (mode : AugmGreedyMode) : Bool :=
  match mode with
  | .mech3NoStop => false
  | _ => true

/-- Literal Mechanism 1 halts on capacity failure. -/
@[simp] theorem AugmGreedyMode.stopOnFail_mech1Literal :
    AugmGreedyMode.mech1Literal.stopOnFail = true := rfl

/-- Repaired Mechanism 1 halts on capacity failure. -/
@[simp] theorem AugmGreedyMode.stopOnFail_mech1Repaired :
    AugmGreedyMode.mech1Repaired.stopOnFail = true := rfl

/-- Mechanism 3 halts on capacity failure. -/
@[simp] theorem AugmGreedyMode.stopOnFail_mech3Fix :
    AugmGreedyMode.mech3Fix.stopOnFail = true := rfl

/-- No-stop Mechanism 3 continues on capacity failure. -/
@[simp] theorem AugmGreedyMode.stopOnFail_mech3NoStop :
    AugmGreedyMode.mech3NoStop.stopOnFail = false := rfl

/-- Replacement predicate `replaces mode inst i ip j` deciding whether agent `i` replaces current
occupant `ip` at position `j`. -/
@[expose] def AugmGreedyMode.replaces {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (i ip : Fin n) (j : Fin k) : Prop :=
  match mode with
  | .mech1Literal => inst.val ip j < inst.val i j ∧ inst.size ip ≤ inst.size i
  | .mech1Repaired => inst.val ip j < inst.val i j
  | .mech3Fix | .mech3NoStop =>
    inst.val ip j < inst.val i j ∨
      (inst.val i j = inst.val ip j ∧ inst.size i < inst.size ip) ∨
      (inst.val i j = inst.val ip j ∧ inst.size i = inst.size ip ∧ i < ip)

/-- Replacement characterization for literal Mechanism 1. -/
theorem AugmGreedyMode.replaces_mech1Literal {n k : ℕ} (inst : MatchingInstance n k)
    (i ip : Fin n) (j : Fin k) :
    AugmGreedyMode.mech1Literal.replaces inst i ip j ↔
      inst.val ip j < inst.val i j ∧ inst.size ip ≤ inst.size i := Iff.rfl

/-- Replacement characterization for repaired Mechanism 1. -/
theorem AugmGreedyMode.replaces_mech1Repaired {n k : ℕ} (inst : MatchingInstance n k)
    (i ip : Fin n) (j : Fin k) :
    AugmGreedyMode.mech1Repaired.replaces inst i ip j ↔ inst.val ip j < inst.val i j := Iff.rfl

/-- Replacement characterization for Mechanism 3. -/
theorem AugmGreedyMode.replaces_mech3Fix {n k : ℕ} (inst : MatchingInstance n k)
    (i ip : Fin n) (j : Fin k) :
    AugmGreedyMode.mech3Fix.replaces inst i ip j ↔
      inst.val ip j < inst.val i j ∨
        (inst.val i j = inst.val ip j ∧ inst.size i < inst.size ip) ∨
        (inst.val i j = inst.val ip j ∧ inst.size i = inst.size ip ∧ i < ip) := Iff.rfl

/-- Replacement characterization for no-stop Mechanism 3. -/
theorem AugmGreedyMode.replaces_mech3NoStop {n k : ℕ} (inst : MatchingInstance n k)
    (i ip : Fin n) (j : Fin k) :
    AugmGreedyMode.mech3NoStop.replaces inst i ip j ↔
      inst.val ip j < inst.val i j ∨
        (inst.val i j = inst.val ip j ∧ inst.size i < inst.size ip) ∨
        (inst.val i j = inst.val ip j ∧ inst.size i = inst.size ip ∧ i < ip) := Iff.rfl

/-- Execution state of the augmented greedy state machine. -/
@[ext] structure AugmGreedyState (n k : ℕ) where
  /-- Current partial matching mapping positions to occupants. -/
  occ : Allocation n k
  /-- Pairs already popped and processed without halting. -/
  examined : Finset (Fin n × Fin k)
  /-- Pairs currently in the density ordering. -/
  active : Finset (Fin n × Fin k)
  /-- Remaining available capacity `w`. -/
  remCap : ℝ
  /-- The pair at which the algorithm halted due to capacity, if any. -/
  stopPair : Option (Fin n × Fin k)
  /-- The most recently popped pair (whether halted or not), if any. -/
  lastPopped : Option (Fin n × Fin k)
  /-- Whether execution has terminated. -/
  halted : Bool

/-- Initial state before any pair is examined: empty matching, all pairs active, `w = W`. -/
@[expose] def initState {n k : ℕ} (inst : MatchingInstance n k) : AugmGreedyState n k where
  occ := emptyAllocation n k
  examined := ∅
  active := Finset.univ
  remCap := inst.cap
  stopPair := none
  lastPopped := none
  halted := false

/-- Matching projection of `initState`. -/
@[simp] theorem initState_occ {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).occ = emptyAllocation n k := rfl

/-- Examined-set projection of `initState`. -/
@[simp] theorem initState_examined {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).examined = ∅ := rfl

/-- Active-set projection of `initState`. -/
@[simp] theorem initState_active {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).active = Finset.univ := rfl

/-- Remaining-capacity projection of `initState`. -/
@[simp] theorem initState_remCap {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).remCap = inst.cap := rfl

/-- Stop-pair projection of `initState`. -/
@[simp] theorem initState_stopPair {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).stopPair = none := rfl

/-- Last-popped projection of `initState`. -/
@[simp] theorem initState_lastPopped {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).lastPopped = none := rfl

/-- Halted-flag projection of `initState`. -/
@[simp] theorem initState_halted {n k : ℕ} (inst : MatchingInstance n k) :
    (initState inst).halted = false := rfl

/-- Single step of the augmented greedy algorithm (`main.tex:306-324,469-487`). -/
@[expose] noncomputable def augmGreedyStep {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (st : AugmGreedyState n k) : AugmGreedyState n k := by
  classical
  exact if st.halted then st
  else if hact : st.active.Nonempty then
    let p := minPair inst st.active hact
    let i := p.1
    let j := p.2
    let act' := st.active.erase p
    let exam' := insert p st.examined
    match st.occ j with
    | none =>
      if inst.size i ≤ st.remCap then
        { occ := Function.update st.occ j (some i)
          examined := exam'
          active := act'.filter (fun q ↦ q.1 ≠ i)
          remCap := st.remCap - inst.size i
          stopPair := none
          lastPopped := some p
          halted := false }
      else if mode.stopOnFail then
        { st with
          stopPair := some p
          lastPopped := some p
          halted := true }
      else
        { st with
          examined := exam'
          active := act'
          lastPopped := some p }
    | some ip =>
      if mode.fitsOccupied st.remCap (inst.size i) (inst.size ip) then
        if mode.replaces inst i ip j then
          let returned := Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ exam')
          { occ := Function.update st.occ j (some i)
            examined := exam'
            active := (act'.filter (fun q ↦ q.1 ≠ i)) ∪ returned
            remCap := st.remCap + inst.size ip - inst.size i
            stopPair := none
            lastPopped := some p
            halted := false }
        else
          { st with
            examined := exam'
            active := act'
            lastPopped := some p }
      else if mode.stopOnFail then
        { st with
          stopPair := some p
          lastPopped := some p
          halted := true }
      else
        { st with
          examined := exam'
          active := act'
          lastPopped := some p }
  else
    { st with halted := true }

/-- Iterate `augmGreedyStep` for `t` steps starting from `initState inst`. -/
@[expose] noncomputable def augmGreedyTrace {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) : ℕ → AugmGreedyState n k
  | 0 => initState inst
  | t + 1 => augmGreedyStep mode inst (augmGreedyTrace mode inst t)

/-- Base case of `augmGreedyTrace`. -/
@[simp] theorem augmGreedyTrace_zero {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) : augmGreedyTrace mode inst 0 = initState inst := rfl

/-- Inductive step of `augmGreedyTrace`. -/
theorem augmGreedyTrace_succ {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k)
    (t : ℕ) :
    augmGreedyTrace mode inst (t + 1) =
      augmGreedyStep mode inst (augmGreedyTrace mode inst t) := rfl

/-- Final state of the augmented greedy algorithm (terminates within `n * k + 1` steps, matching
`main.tex:329`). -/
@[expose] noncomputable def augmGreedyFinal {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) : AugmGreedyState n k :=
  augmGreedyTrace mode inst (n * k + 1)

/-- Final allocation produced by the augmented greedy algorithm in a given `mode`. -/
@[expose] noncomputable def augmGreedyAlloc {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) : Allocation n k :=
  (augmGreedyFinal mode inst).occ

/-- `augmGreedyAlloc` equals the matching of the final state. -/
theorem augmGreedyAlloc_eq_occ {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k) :
    augmGreedyAlloc mode inst = (augmGreedyFinal mode inst).occ := rfl

/-- **Mechanism 1 (literal, `alg:augm_greedy`, `main.tex:306-324`)** with `s_i ≥ s_{i'}`. -/
@[expose] noncomputable def augmGreedyLiteral {n k : ℕ} (inst : MatchingInstance n k) :
    Allocation n k :=
  augmGreedyAlloc .mech1Literal inst

/-- Literal Mechanism 1 is `augmGreedyAlloc .mech1Literal`. -/
theorem augmGreedyLiteral_eq {n k : ℕ} (inst : MatchingInstance n k) :
    augmGreedyLiteral inst = augmGreedyAlloc .mech1Literal inst := rfl

/-- **Mechanism 1 (repaired)**: drops the extraneous `s_i ≥ s_{i'}` condition in Step 2. -/
@[expose] noncomputable def augmGreedy {n k : ℕ} (inst : MatchingInstance n k) : Allocation n k :=
  augmGreedyAlloc .mech1Repaired inst

/-- Repaired Mechanism 1 is `augmGreedyAlloc .mech1Repaired`. -/
theorem augmGreedy_eq {n k : ℕ} (inst : MatchingInstance n k) :
    augmGreedy inst = augmGreedyAlloc .mech1Repaired inst := rfl

/-- **Mechanism 3 (`alg:augm_greedy_fix`, `main.tex:469-487`)**. -/
@[expose] noncomputable def augmGreedyFix {n k : ℕ} (inst : MatchingInstance n k) :
    Allocation n k :=
  augmGreedyAlloc .mech3Fix inst

/-- Mechanism 3 is `augmGreedyAlloc .mech3Fix`. -/
theorem augmGreedyFix_eq {n k : ℕ} (inst : MatchingInstance n k) :
    augmGreedyFix inst = augmGreedyAlloc .mech3Fix inst := rfl

/-- **Appendix B relaxation (`prop:stop`, `main.tex:754-763`)**: Mechanism 3 skipping non-fitting
pairs instead of halting. -/
@[expose] noncomputable def augmGreedyFixNoStop {n k : ℕ} (inst : MatchingInstance n k) :
    Allocation n k :=
  augmGreedyAlloc .mech3NoStop inst

/-- No-stop Mechanism 3 is `augmGreedyAlloc .mech3NoStop`. -/
theorem augmGreedyFixNoStop_eq {n k : ℕ} (inst : MatchingInstance n k) :
    augmGreedyFixNoStop inst = augmGreedyAlloc .mech3NoStop inst := rfl

/-- Expected social welfare of **Mechanism 2 (`alg:final_mech`, `main.tex:346-350`)** using
repaired Mechanism 1: `(1/2) v(M^G) + (1/2) v(G(v_max))`. -/
@[expose] noncomputable def expectedWelfareFinalMech {n k : ℕ} (inst : MatchingInstance n k) : ℝ :=
  (1 / 2 : ℝ) * welfare inst (augmGreedy inst) + (1 / 2 : ℝ) * welfare inst (gVMax inst)

/-- Expected welfare formula for Mechanism 2 (repaired). -/
theorem expectedWelfareFinalMech_eq {n k : ℕ} (inst : MatchingInstance n k) :
    expectedWelfareFinalMech inst =
      (1 / 2 : ℝ) * welfare inst (augmGreedy inst) +
        (1 / 2 : ℝ) * welfare inst (gVMax inst) := rfl

/-- Expected social welfare of **Mechanism 2 (`alg:final_mech`)** using literal Mechanism 1. -/
@[expose] noncomputable def expectedWelfareFinalMechLiteral {n k : ℕ}
    (inst : MatchingInstance n k) : ℝ :=
  (1 / 2 : ℝ) * welfare inst (augmGreedyLiteral inst) + (1 / 2 : ℝ) * welfare inst (gVMax inst)

/-- Expected welfare formula for Mechanism 2 (literal). -/
theorem expectedWelfareFinalMechLiteral_eq {n k : ℕ} (inst : MatchingInstance n k) :
    expectedWelfareFinalMechLiteral inst =
      (1 / 2 : ℝ) * welfare inst (augmGreedyLiteral inst) +
        (1 / 2 : ℝ) * welfare inst (gVMax inst) := rfl

/-- Expected social welfare of **Mechanism 4 (`alg:final_mech_fix`, `main.tex:562-566`)**:
`(1/4) v(M^G_mod) + (3/4) v(G(v_max))`. -/
@[expose] noncomputable def expectedWelfareFinalMechFix {n k : ℕ}
    (inst : MatchingInstance n k) : ℝ :=
  (1 / 4 : ℝ) * welfare inst (augmGreedyFix inst) + (3 / 4 : ℝ) * welfare inst (gVMax inst)

/-- Expected welfare formula for Mechanism 4. -/
theorem expectedWelfareFinalMechFix_eq {n k : ℕ} (inst : MatchingInstance n k) :
    expectedWelfareFinalMechFix inst =
      (1 / 4 : ℝ) * welfare inst (augmGreedyFix inst) +
        (3 / 4 : ℝ) * welfare inst (gVMax inst) := rfl

/-! ### Reading-A Re-Insertion Semantics -/

/-- Alternative state tracking only previously *assigned* pairs (literal wording of `main.tex:481`,
"except those for positions that `i'` has previously been assigned to"), used to verify that the
Section 4 counterexample holds under both re-insertion conventions. -/
@[ext] structure AugmGreedyStateReadingA (n k : ℕ) where
  /-- Current partial matching. -/
  occ : Allocation n k
  /-- Pairs `(i, j)` such that agent `i` has previously been assigned to position `j`. -/
  prevAssigned : Finset (Fin n × Fin k)
  /-- Pairs currently in the density ordering. -/
  active : Finset (Fin n × Fin k)
  /-- Remaining capacity `w`. -/
  remCap : ℝ
  /-- Whether execution has halted. -/
  halted : Bool

/-- Single step under the `prevAssigned` re-insertion convention (Reading A) for Mechanism 3. -/
@[expose] noncomputable def augmGreedyFixStepReadingA {n k : ℕ} (inst : MatchingInstance n k)
    (st : AugmGreedyStateReadingA n k) : AugmGreedyStateReadingA n k := by
  classical
  exact if st.halted then st
  else if hact : st.active.Nonempty then
    let p := minPair inst st.active hact
    let i := p.1
    let j := p.2
    let act' := st.active.erase p
    match st.occ j with
    | none =>
      if inst.size i ≤ st.remCap then
        { occ := Function.update st.occ j (some i)
          prevAssigned := insert p st.prevAssigned
          active := act'.filter (fun q ↦ q.1 ≠ i)
          remCap := st.remCap - inst.size i
          halted := false }
      else
        { st with halted := true }
    | some ip =>
      if inst.size i ≤ st.remCap then
        if AugmGreedyMode.mech3Fix.replaces inst i ip j then
          let pa' := insert p st.prevAssigned
          let returned := Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ pa')
          { occ := Function.update st.occ j (some i)
            prevAssigned := pa'
            active := (act'.filter (fun q ↦ q.1 ≠ i)) ∪ returned
            remCap := st.remCap + inst.size ip - inst.size i
            halted := false }
        else
          { st with active := act' }
      else
        { st with halted := true }
  else
    { st with halted := true }

/-- Iterate Reading-A Mechanism 3 for `t` steps. -/
@[expose] noncomputable def augmGreedyFixTraceReadingA {n k : ℕ} (inst : MatchingInstance n k) :
    ℕ → AugmGreedyStateReadingA n k
  | 0 =>
    { occ := emptyAllocation n k
      prevAssigned := ∅
      active := Finset.univ
      remCap := inst.cap
      halted := false }
  | t + 1 => augmGreedyFixStepReadingA inst (augmGreedyFixTraceReadingA inst t)

/-- Base case of `augmGreedyFixTraceReadingA`. -/
theorem augmGreedyFixTraceReadingA_zero {n k : ℕ} (inst : MatchingInstance n k) :
    augmGreedyFixTraceReadingA inst 0 =
      { occ := emptyAllocation n k, prevAssigned := ∅, active := Finset.univ,
        remCap := inst.cap, halted := false } := rfl

/-- Inductive step of `augmGreedyFixTraceReadingA`. -/
theorem augmGreedyFixTraceReadingA_succ {n k : ℕ} (inst : MatchingInstance n k) (t : ℕ) :
    augmGreedyFixTraceReadingA inst (t + 1) =
      augmGreedyFixStepReadingA inst (augmGreedyFixTraceReadingA inst t) := rfl

/-- Final allocation of Reading-A Mechanism 3 (terminates within `(n * k + 1)^2` steps). -/
@[expose] noncomputable def augmGreedyFixReadingA {n k : ℕ} (inst : MatchingInstance n k) :
    Allocation n k :=
  (augmGreedyFixTraceReadingA inst ((n * k + 1) * (n * k + 1))).occ

/-- `augmGreedyFixReadingA` equals the matching of the final Reading-A trace state. -/
theorem augmGreedyFixReadingA_eq_occ {n k : ℕ} (inst : MatchingInstance n k) :
    augmGreedyFixReadingA inst =
      (augmGreedyFixTraceReadingA inst ((n * k + 1) * (n * k + 1))).occ := rfl

/-! ### Exact Branch Transition Lemmas -/

/-- A halted state is fixed by `augmGreedyStep`. -/
theorem augmGreedyStep_of_halted {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k)
    {st : AugmGreedyState n k} (h : st.halted = true) :
    augmGreedyStep mode inst st = st := by
  classical
  unfold augmGreedyStep; simp [h]

/-- A non-halted state with empty active set halts without changing other fields. -/
theorem augmGreedyStep_of_empty {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k)
    {st : AugmGreedyState n k} (hh : st.halted = false) (hemp : ¬ st.active.Nonempty) :
    augmGreedyStep mode inst st = { st with halted := true } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hemp, ↓reduceDIte]

/-- Transition when `minPair = p`, position `p.2` is unoccupied, and `p.1` fits. -/
theorem augmGreedyStep_none_fit {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k)
    {st : AugmGreedyState n k} (hh : st.halted = false) (hne : st.active.Nonempty)
    {p : Fin n × Fin k} (hp : minPair inst st.active hne = p) (hocc : st.occ p.2 = none)
    (hfit : inst.size p.1 ≤ st.remCap) :
    augmGreedyStep mode inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        examined := insert p st.examined
        active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)
        remCap := st.remCap - inst.size p.1
        stopPair := none
        lastPopped := some p
        halted := false } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hfit]

/-- Transition when `minPair = p`, position `p.2` is unoccupied, `p.1` does not fit, and
`mode.stopOnFail = true`. -/
theorem augmGreedyStep_none_fail_stop {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} (hh : st.halted = false)
    (hne : st.active.Nonempty) {p : Fin n × Fin k} (hp : minPair inst st.active hne = p)
    (hocc : st.occ p.2 = none) (hnfit : ¬ inst.size p.1 ≤ st.remCap)
    (hstop : mode.stopOnFail = true) :
    augmGreedyStep mode inst st =
      { st with stopPair := some p, lastPopped := some p, halted := true } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hnfit, hstop]

/-- Transition when `minPair = p`, position `p.2` is unoccupied, `p.1` does not fit, and
`mode.stopOnFail = false`. -/
theorem augmGreedyStep_none_fail_cont {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} (hh : st.halted = false)
    (hne : st.active.Nonempty) {p : Fin n × Fin k} (hp : minPair inst st.active hne = p)
    (hocc : st.occ p.2 = none) (hnfit : ¬ inst.size p.1 ≤ st.remCap)
    (hstop : mode.stopOnFail = false) :
    augmGreedyStep mode inst st =
      { st with
        examined := insert p st.examined
        active := st.active.erase p
        lastPopped := some p } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hnfit, hstop]

/-- Transition when `minPair = p`, position `p.2` is occupied by `ip`, `p.1` fits, and `p.1`
replaces `ip`. -/
theorem augmGreedyStep_some_replace {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} (hh : st.halted = false)
    (hne : st.active.Nonempty) {p : Fin n × Fin k} (hp : minPair inst st.active hne = p)
    {ip : Fin n} (hocc : st.occ p.2 = some ip)
    (hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip))
    (hrep : mode.replaces inst p.1 ip p.2) :
    augmGreedyStep mode inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        examined := insert p st.examined
        active := ((st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)) ∪
          Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ insert p st.examined)
        remCap := st.remCap + inst.size ip - inst.size p.1
        stopPair := none
        lastPopped := some p
        halted := false } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hfit, hrep]

/-- Transition when `minPair = p`, position `p.2` is occupied by `ip`, `p.1` fits, and `p.1`
does not replace `ip`. -/
theorem augmGreedyStep_some_reject {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} (hh : st.halted = false)
    (hne : st.active.Nonempty) {p : Fin n × Fin k} (hp : minPair inst st.active hne = p)
    {ip : Fin n} (hocc : st.occ p.2 = some ip)
    (hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip))
    (hnrep : ¬ mode.replaces inst p.1 ip p.2) :
    augmGreedyStep mode inst st =
      { st with
        examined := insert p st.examined
        active := st.active.erase p
        lastPopped := some p } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hfit, hnrep]

/-- Transition when `minPair = p`, position `p.2` is occupied by `ip`, `p.1` does not fit, and
`mode.stopOnFail = true`. -/
theorem augmGreedyStep_some_fail_stop {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} (hh : st.halted = false)
    (hne : st.active.Nonempty) {p : Fin n × Fin k} (hp : minPair inst st.active hne = p)
    {ip : Fin n} (hocc : st.occ p.2 = some ip)
    (hnfit : ¬ mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip))
    (hstop : mode.stopOnFail = true) :
    augmGreedyStep mode inst st =
      { st with stopPair := some p, lastPopped := some p, halted := true } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hnfit, hstop]

/-- Transition when `minPair = p`, position `p.2` is occupied by `ip`, `p.1` does not fit, and
`mode.stopOnFail = false`. -/
theorem augmGreedyStep_some_fail_cont {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} (hh : st.halted = false)
    (hne : st.active.Nonempty) {p : Fin n × Fin k} (hp : minPair inst st.active hne = p)
    {ip : Fin n} (hocc : st.occ p.2 = some ip)
    (hnfit : ¬ mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip))
    (hstop : mode.stopOnFail = false) :
    augmGreedyStep mode inst st =
      { st with
        examined := insert p st.examined
        active := st.active.erase p
        lastPopped := some p } := by
  classical
  unfold augmGreedyStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hnfit, hstop]

/-- Once halted at step `t`, the trace remains constant for all `t' ≥ t`. -/
theorem augmGreedyTrace_eq_of_halted {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {t t' : ℕ} (h : (augmGreedyTrace mode inst t).halted = true)
    (hle : t ≤ t') :
    augmGreedyTrace mode inst t' = augmGreedyTrace mode inst t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, augmGreedyTrace_succ, ih, augmGreedyStep_of_halted mode inst h]

/-- A halted Reading-A state is fixed by `augmGreedyFixStepReadingA`. -/
theorem augmGreedyFixStepReadingA_of_halted {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (h : st.halted = true) :
    augmGreedyFixStepReadingA inst st = st := by
  classical
  unfold augmGreedyFixStepReadingA; simp [h]

/-- Reading-A transition when non-halted with empty active set. -/
theorem augmGreedyFixStepReadingA_of_empty {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (hh : st.halted = false) (hemp : ¬ st.active.Nonempty) :
    augmGreedyFixStepReadingA inst st = { st with halted := true } := by
  classical
  unfold augmGreedyFixStepReadingA
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hemp, ↓reduceDIte]

/-- Reading-A transition when `minPair = p`, position `p.2` is unoccupied, and `p.1` fits. -/
theorem augmGreedyFixStepReadingA_none_fit {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (hh : st.halted = false) (hne : st.active.Nonempty)
    {p : Fin n × Fin k} (hp : minPair inst st.active hne = p) (hocc : st.occ p.2 = none)
    (hfit : inst.size p.1 ≤ st.remCap) :
    augmGreedyFixStepReadingA inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        prevAssigned := insert p st.prevAssigned
        active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)
        remCap := st.remCap - inst.size p.1
        halted := false } := by
  classical
  unfold augmGreedyFixStepReadingA
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hfit]

/-- Reading-A transition when `minPair = p`, position `p.2` is unoccupied, and `p.1` does not
fit. -/
theorem augmGreedyFixStepReadingA_none_fail {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (hh : st.halted = false) (hne : st.active.Nonempty)
    {p : Fin n × Fin k} (hp : minPair inst st.active hne = p) (hocc : st.occ p.2 = none)
    (hnfit : ¬ inst.size p.1 ≤ st.remCap) :
    augmGreedyFixStepReadingA inst st = { st with halted := true } := by
  classical
  unfold augmGreedyFixStepReadingA
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hnfit]

/-- Reading-A transition when `minPair = p`, position `p.2` is occupied by `ip`, `p.1` fits, and
`p.1` replaces `ip`. -/
theorem augmGreedyFixStepReadingA_some_replace {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (hh : st.halted = false) (hne : st.active.Nonempty)
    {p : Fin n × Fin k} (hp : minPair inst st.active hne = p) {ip : Fin n}
    (hocc : st.occ p.2 = some ip) (hfit : inst.size p.1 ≤ st.remCap)
    (hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2) :
    augmGreedyFixStepReadingA inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        prevAssigned := insert p st.prevAssigned
        active := ((st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)) ∪
          Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ insert p st.prevAssigned)
        remCap := st.remCap + inst.size ip - inst.size p.1
        halted := false } := by
  classical
  unfold augmGreedyFixStepReadingA
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hfit, hrep]

/-- Reading-A transition when `minPair = p`, position `p.2` is occupied by `ip`, `p.1` fits, and
`p.1` does not replace `ip`. -/
theorem augmGreedyFixStepReadingA_some_reject {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (hh : st.halted = false) (hne : st.active.Nonempty)
    {p : Fin n × Fin k} (hp : minPair inst st.active hne = p) {ip : Fin n}
    (hocc : st.occ p.2 = some ip) (hfit : inst.size p.1 ≤ st.remCap)
    (hnrep : ¬ AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2) :
    augmGreedyFixStepReadingA inst st = { st with active := st.active.erase p } := by
  classical
  unfold augmGreedyFixStepReadingA
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hfit, hnrep]

/-- Reading-A transition when `minPair = p`, position `p.2` is occupied by `ip`, and `p.1` does
not fit. -/
theorem augmGreedyFixStepReadingA_some_fail {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} (hh : st.halted = false) (hne : st.active.Nonempty)
    {p : Fin n × Fin k} (hp : minPair inst st.active hne = p) {ip : Fin n}
    (hocc : st.occ p.2 = some ip) (hnfit : ¬ inst.size p.1 ≤ st.remCap) :
    augmGreedyFixStepReadingA inst st = { st with halted := true } := by
  classical
  unfold augmGreedyFixStepReadingA
  simp only [hh, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hp, hocc, hnfit]

/-- Once halted at step `t`, the Reading-A trace remains constant for all `t' ≥ t`. -/
theorem augmGreedyFixTraceReadingA_eq_of_halted {n k : ℕ} (inst : MatchingInstance n k)
    {t t' : ℕ} (h : (augmGreedyFixTraceReadingA inst t).halted = true) (hle : t ≤ t') :
    augmGreedyFixTraceReadingA inst t' = augmGreedyFixTraceReadingA inst t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, augmGreedyFixTraceReadingA_succ, ih,
      augmGreedyFixStepReadingA_of_halted inst h]

/-! ### Global Trace Invariants -/

/-- Case-split eliminator over all branches of `augmGreedyStep`. -/
theorem augmGreedyStep_cases {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k)
    (st : AugmGreedyState n k) (P : AugmGreedyState n k → Prop)
    (hhalted : st.halted = true → P st)
    (hempty : st.halted = false → ¬ st.active.Nonempty → P { st with halted := true })
    (hnoneFit : st.halted = false → ∀ (hne : st.active.Nonempty) (p : Fin n × Fin k),
      minPair inst st.active hne = p → st.occ p.2 = none → inst.size p.1 ≤ st.remCap →
      P { occ := Function.update st.occ p.2 (some p.1)
          examined := insert p st.examined
          active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)
          remCap := st.remCap - inst.size p.1
          stopPair := none, lastPopped := some p, halted := false })
    (hstop : st.halted = false → ∀ (hne : st.active.Nonempty) (p : Fin n × Fin k),
      minPair inst st.active hne = p → mode.stopOnFail = true →
      P { st with stopPair := some p, lastPopped := some p, halted := true })
    (hskip : st.halted = false → ∀ (hne : st.active.Nonempty) (p : Fin n × Fin k),
      minPair inst st.active hne = p →
      P { st with
          examined := insert p st.examined
          active := st.active.erase p
          lastPopped := some p })
    (hsomeRep : st.halted = false → ∀ (hne : st.active.Nonempty) (p : Fin n × Fin k),
      minPair inst st.active hne = p → ∀ ip, st.occ p.2 = some ip →
      mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip) →
      mode.replaces inst p.1 ip p.2 →
      P { occ := Function.update st.occ p.2 (some p.1)
          examined := insert p st.examined
          active := ((st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)) ∪
            Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ insert p st.examined)
          remCap := st.remCap + inst.size ip - inst.size p.1
          stopPair := none, lastPopped := some p, halted := false }) :
    P (augmGreedyStep mode inst st) := by
  cases hh : st.halted with
  | true => rw [augmGreedyStep_of_halted mode inst hh]; exact hhalted hh
  | false =>
    by_cases hne : st.active.Nonempty
    · set p := minPair inst st.active hne
      have hp : minPair inst st.active hne = p := rfl
      cases hj : st.occ p.2 with
      | none =>
        by_cases hfit : inst.size p.1 ≤ st.remCap
        · rw [augmGreedyStep_none_fit mode inst hh hne hp hj hfit]
          exact hnoneFit hh hne p hp hj hfit
        · cases hs : mode.stopOnFail with
          | true =>
            rw [augmGreedyStep_none_fail_stop mode inst hh hne hp hj hfit hs]
            exact hstop hh hne p hp hs
          | false =>
            rw [augmGreedyStep_none_fail_cont mode inst hh hne hp hj hfit hs]
            exact hskip hh hne p hp
      | some ip =>
        by_cases hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip)
        · by_cases hrep : mode.replaces inst p.1 ip p.2
          · rw [augmGreedyStep_some_replace mode inst hh hne hp hj hfit hrep]
            exact hsomeRep hh hne p hp ip hj hfit hrep
          · rw [augmGreedyStep_some_reject mode inst hh hne hp hj hfit hrep]
            exact hskip hh hne p hp
        · cases hs : mode.stopOnFail with
          | true =>
            rw [augmGreedyStep_some_fail_stop mode inst hh hne hp hj hfit hs]
            exact hstop hh hne p hp hs
          | false =>
            rw [augmGreedyStep_some_fail_cont mode inst hh hne hp hj hfit hs]
            exact hskip hh hne p hp
    · rw [augmGreedyStep_of_empty mode inst hh hne]; exact hempty hh hne

private theorem isMatching_update_of_unassigned {n k : ℕ} {occ : Allocation n k}
    (hm : IsMatching occ) {i : Fin n} {j : Fin k} (hun : ∀ j', occ j' ≠ some i) :
    IsMatching (Function.update occ j (some i)) := by
  intro j₁ j₂ a h₁ h₂
  by_cases hj₁ : j₁ = j <;> by_cases hj₂ : j₂ = j
  · exact hj₁.trans hj₂.symm
  · rw [hj₁, Function.update_self] at h₁; rw [Function.update_of_ne hj₂] at h₂
    cases h₁; exact absurd h₂ (hun j₂)
  · rw [Function.update_of_ne hj₁] at h₁; rw [hj₂, Function.update_self] at h₂
    cases h₂; exact absurd h₁ (hun j₁)
  · rw [Function.update_of_ne hj₁] at h₁; rw [Function.update_of_ne hj₂] at h₂
    exact hm j₁ j₂ a h₁ h₂

private theorem occ_mem_insert_examined {n k : ℕ} {occ : Allocation n k}
    {ex : Finset (Fin n × Fin k)} (hocc : ∀ j i, occ j = some i → (i, j) ∈ ex)
    (p : Fin n × Fin k) :
    ∀ j' a, Function.update occ p.2 (some p.1) j' = some a → (a, j') ∈ insert p ex := by
  intro j' a ha
  by_cases hj' : j' = p.2
  · subst hj'; rw [Function.update_self] at ha; cases ha; exact Finset.mem_insert_self _ _
  · rw [Function.update_of_ne hj'] at ha; exact Finset.mem_insert_of_mem (hocc j' a ha)

/-- Active-set invariant: at every step `t`, `st.active` consists precisely of unexamined pairs
belonging to currently unassigned agents, and `st.occ` is a valid matching. -/
theorem augmGreedyTrace_active_and_matching {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (t : ℕ) :
    let st := augmGreedyTrace mode inst t
    IsMatching st.occ ∧
    (∀ p : Fin n × Fin k, p ∈ st.active ↔ p ∉ st.examined ∧ ∀ j, st.occ j ≠ some p.1) ∧
    (∀ j i, st.occ j = some i → (i, j) ∈ st.examined) := by
  induction t with
  | zero =>
    refine ⟨isMatching_empty n k, fun p ↦ ?_, fun j i h ↦ ?_⟩
    · simp [emptyAllocation_eq_none]
    · simp [emptyAllocation_eq_none] at h
  | succ t ih =>
    rcases ih with ⟨hm, hact, hocc⟩
    rw [augmGreedyTrace_succ]
    refine augmGreedyStep_cases mode inst (augmGreedyTrace mode inst t)
      (fun s ↦ IsMatching s.occ ∧
        (∀ p : Fin n × Fin k, p ∈ s.active ↔ p ∉ s.examined ∧ ∀ j, s.occ j ≠ some p.1) ∧
        (∀ j i, s.occ j = some i → (i, j) ∈ s.examined))
      (fun _ ↦ ⟨hm, hact, hocc⟩) (fun _ _ ↦ ⟨hm, hact, hocc⟩) ?_
      (fun _ _ _ _ _ ↦ ⟨hm, hact, hocc⟩) ?_ ?_
    · intro _ hne p hp hj _
      set st := augmGreedyTrace mode inst t
      have hp_un : ∀ j', st.occ j' ≠ some p.1 :=
        (hact p).1 (hp ▸ minPair_mem inst st.active hne) |>.2
      refine ⟨isMatching_update_of_unassigned hm hp_un, fun q ↦ ?_, occ_mem_insert_examined hocc p⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨hqne, hqact⟩, hq1⟩
        refine ⟨⟨hqne, (hact q).1 hqact |>.1⟩, fun j' ↦ ?_⟩
        by_cases hj' : j' = p.2
        · subst hj'; simp [Function.update_self, Ne.symm hq1]
        · rw [Function.update_of_ne hj']; exact (hact q).1 hqact |>.2 j'
      · rintro ⟨⟨hqne, hqexam⟩, hqun⟩
        have hq1 : q.1 ≠ p.1 := fun heq ↦ by
          have := hqun p.2; rw [Function.update_self, heq] at this; exact this rfl
        refine ⟨⟨hqne, (hact q).2 ⟨hqexam, fun j' ↦ ?_⟩⟩, hq1⟩
        by_cases hj' : j' = p.2
        · subst hj'; rw [hj]; simp
        · have := hqun j'; rwa [Function.update_of_ne hj'] at this
    · intro _ _ p _
      refine ⟨hm, fun q ↦ ?_, fun j' a ha ↦ Finset.mem_insert_of_mem (hocc j' a ha)⟩
      simp only [Finset.mem_erase, Finset.mem_insert, not_or]; rw [hact q]; tauto
    · intro _ hne p hp ip hj _ _
      set st := augmGreedyTrace mode inst t
      have hp_un : ∀ j', st.occ j' ≠ some p.1 :=
        (hact p).1 (hp ▸ minPair_mem inst st.active hne) |>.2
      have hip_ne : ip ≠ p.1 := fun h ↦ hp_un p.2 (hj.trans (congrArg some h))
      refine ⟨isMatching_update_of_unassigned hm hp_un, fun q ↦ ?_, occ_mem_insert_examined hocc p⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, Finset.mem_insert, not_or]
      constructor
      · rintro (⟨⟨hqne, hqact⟩, hq1⟩ | ⟨hqip, hqne, hqexam⟩)
        · refine ⟨⟨hqne, (hact q).1 hqact |>.1⟩, fun j' ↦ ?_⟩
          by_cases hj' : j' = p.2
          · subst hj'; simp [Function.update_self, Ne.symm hq1]
          · rw [Function.update_of_ne hj']; exact (hact q).1 hqact |>.2 j'
        · refine ⟨⟨hqne, hqexam⟩, fun j' ↦ ?_⟩
          by_cases hj' : j' = p.2
          · subst hj'; rw [Function.update_self, hqip]
            exact fun h ↦ hip_ne (Option.some.inj h).symm
          · rw [Function.update_of_ne hj', hqip]; exact fun h' ↦ hj' (hm j' p.2 ip h' hj)
      · rintro ⟨⟨hqne, hqexam⟩, hqun⟩
        have hq1 : q.1 ≠ p.1 := fun heq ↦ by
          have := hqun p.2; rw [Function.update_self, heq] at this; exact this rfl
        by_cases hqip : q.1 = ip
        · exact Or.inr ⟨hqip, hqne, hqexam⟩
        · refine Or.inl ⟨⟨hqne, (hact q).2 ⟨hqexam, fun j' ↦ ?_⟩⟩, hq1⟩
          by_cases hj' : j' = p.2
          · subst hj'; rw [hj]; exact fun h ↦ hqip (Option.some.inj h).symm
          · have := hqun j'; rwa [Function.update_of_ne hj'] at this

/-- At every step `t`, either the algorithm has already halted or at least `t` pairs have been
examined. -/
theorem augmGreedyTrace_card_ge_or_halted {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (t : ℕ) :
    (augmGreedyTrace mode inst t).halted = true ∨
      t ≤ (augmGreedyTrace mode inst t).examined.card := by
  induction t with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ t ih =>
    rcases ih with hh | hcard
    · exact Or.inl (by rw [augmGreedyTrace_succ, augmGreedyStep_of_halted mode inst hh]; exact hh)
    · have hact := (augmGreedyTrace_active_and_matching mode inst t).2.1
      rw [augmGreedyTrace_succ]
      refine augmGreedyStep_cases mode inst (augmGreedyTrace mode inst t)
        (fun s ↦ s.halted = true ∨ t + 1 ≤ s.examined.card)
        (fun hh ↦ Or.inl hh) (fun _ _ ↦ Or.inl rfl)
        (fun _ hne p hp _ _ ↦ Or.inr (by
          rw [Finset.card_insert_of_notMem ((hact p).1 (hp ▸ minPair_mem inst _ hne)).1]; omega))
        (fun _ _ _ _ _ ↦ Or.inl rfl)
        (fun _ hne p hp ↦ Or.inr (by
          rw [Finset.card_insert_of_notMem ((hact p).1 (hp ▸ minPair_mem inst _ hne)).1]; omega))
        (fun _ hne p hp _ _ _ _ ↦ Or.inr (by
          rw [Finset.card_insert_of_notMem ((hact p).1 (hp ▸ minPair_mem inst _ hne)).1]; omega))

/-- The augmented greedy algorithm terminates within `n * k + 1` steps (`main.tex:329`). -/
theorem augmGreedyFinal_halted {n k : ℕ} (mode : AugmGreedyMode) (inst : MatchingInstance n k) :
    (augmGreedyFinal mode inst).halted = true := by
  rcases augmGreedyTrace_card_ge_or_halted mode inst (n * k + 1) with hh | hcard
  · exact hh
  · exfalso
    have hle : (augmGreedyFinal mode inst).examined.card ≤ Fintype.card (Fin n × Fin k) :=
      Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    exact absurd (le_trans hcard hle) (Nat.not_succ_le_self (n * k))

/-- If the trace halts at step `t ≤ n * k + 1`, then `augmGreedyFinal` equals the state at `t`. -/
theorem augmGreedyFinal_eq_of_halted {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {t : ℕ} (h : (augmGreedyTrace mode inst t).halted = true)
    (ht : t ≤ n * k + 1) :
    augmGreedyFinal mode inst = augmGreedyTrace mode inst t :=
  augmGreedyTrace_eq_of_halted mode inst h ht

/-- At every step `t`, the capacity accounting `remCap + usedCapacity = cap` holds. -/
theorem augmGreedyTrace_remCap_add_usedCapacity {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (t : ℕ) :
    (augmGreedyTrace mode inst t).remCap +
      usedCapacity inst (augmGreedyTrace mode inst t).occ = inst.cap := by
  induction t with
  | zero => simp [usedCapacity_empty]
  | succ t ih =>
    rw [augmGreedyTrace_succ]
    refine augmGreedyStep_cases mode inst (augmGreedyTrace mode inst t)
      (fun s ↦ s.remCap + usedCapacity inst s.occ = inst.cap)
      (fun _ ↦ ih) (fun _ _ ↦ ih) ?_ (fun _ _ _ _ _ ↦ ih) (fun _ _ _ _ ↦ ih) ?_
    · intro _ _ p _ hj _
      have hu := usedCapacity_update inst (augmGreedyTrace mode inst t).occ p.2 p.1
      rw [hj] at hu; linarith
    · intro _ _ p _ ip hj _ _
      have hu := usedCapacity_update inst (augmGreedyTrace mode inst t).occ p.2 p.1
      rw [hj] at hu; linarith

/-- Remaining capacity stays nonnegative at every step `t` when `0 ≤ inst.cap` and sizes are
strictly positive. -/
theorem augmGreedyTrace_remCap_nonneg {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) (hsize : ∀ i, 0 < inst.size i) (t : ℕ) :
    0 ≤ (augmGreedyTrace mode inst t).remCap := by
  induction t with
  | zero => exact hcap
  | succ t ih =>
    rw [augmGreedyTrace_succ]
    refine augmGreedyStep_cases mode inst (augmGreedyTrace mode inst t)
      (fun s ↦ 0 ≤ s.remCap) (fun _ ↦ ih) (fun _ _ ↦ ih)
      (fun _ _ _ _ _ hfit ↦ by linarith) (fun _ _ _ _ _ ↦ ih) (fun _ _ _ _ ↦ ih) ?_
    intro _ _ _ _ ip _ hfit _
    cases mode <;> simp only [AugmGreedyMode.fitsOccupied] at hfit <;> linarith [hsize ip]

/-- Every augmented greedy mode produces a feasible matching. -/
theorem augmGreedyAlloc_isFeasible {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) (hsize : ∀ i, 0 < inst.size i) :
    IsFeasible inst (augmGreedyAlloc mode inst) := by
  refine ⟨(augmGreedyTrace_active_and_matching mode inst (n * k + 1)).1, ?_⟩
  have h1 := augmGreedyTrace_remCap_add_usedCapacity mode inst (n * k + 1)
  have h2 := augmGreedyTrace_remCap_nonneg mode inst hcap hsize (n * k + 1)
  rw [augmGreedyAlloc_eq_occ, augmGreedyFinal]
  linarith

end Papers.arxiv_2605_12040
