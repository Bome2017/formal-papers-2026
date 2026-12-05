module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien-Ping Lu, "A Relative-Computability
   Theory of Self-Improving Agents", arXiv:2605.27381, https://arxiv.org/abs/2605.27381.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27381.LayerRevision
import TauCeti.Computability.FriedbergMuchnik.Basic

/-!
# Fixed Systems, Inference-Time Closure, External Guidance, and Capability Internalization

This module formalizes Section 8 (*"Implications for Recursive Self-Improvement: Fixed Systems,
External Guidance, and Internalization"*, `main.tex:373-431`) of Chien-Ping Lu (`arXiv:2605.27381`)
together with unconditional intended-domain non-vacuity and sharpness witnesses under standard Lean
axioms:

* **Proposition 3 (`inference_time_closure`, `main.tex:385-391`)**: if a decision task $D$ is
  inference-realizable in a settled deployed system $S_A$ over $A$, then $D \in \mathcal{C}(A)$.
* **System expressiveness and sharpness (`canonicalSettledSystem`, `trivialSettledSystem`)**:
  `canonicalSettledSystem A` inference-realizes the entire layer $\mathcal{C}(A)$, whereas
  `trivialSettledSystem A` inference-realizes only the unrelativized computable sets, strictly
  smaller than $\mathcal{C}(A)$ whenever $A$ is non-computable.
* **Proposition 4 (`capability_internalization_forces_ascent`, `main.tex:405-414`)**: if a
  successor system $S_B$ over $B$ capability-internalizes a task $D$ that is externally essential
  relative to $S_A$, then $A <_T B$.
* **Proposition 5 (`limit_guided_internalization_reaches_beyond_base_layer` &
  `limit_guided_internalization_strictly_intermediate`, `main.tex:416-430`)**: if $D \not\leq_T A$
  is the stabilized outcome of a one-level stable revision process over $A$ and is
  capability-internalized by a successor system $S_B$ over $B$, then $A <_T B$ and $D \leq_T A'$
  (and when $B <_T A'$, $A <_T B <_T A'$ witnesses a strict intermediate degree).
* **Joint non-vacuity witnesses (`nonvacuity_jump_internalization` &
  `nonvacuity_friedberg_muchnik_intermediate_internalization`)**: concrete non-degenerate systems
  satisfying all hypotheses of Propositions 3–5 simultaneously both at the jump $B = \emptyset'$
  and at the strictly intermediate Friedberg–Muchnik c.e. degree $\emptyset <_T B <_T \emptyset'$.
-/

public section

open Denumerable Encodable TauCeti.Oracle.Single

namespace Papers.arxiv_2605_27381

/-! ### Inference-time closure (`main.tex:385-391`) -/

private theorem oracleStep_task_turingReducible {Q : Set ℕ} {c : Code}
    (hc : ∀ x, ∃ b < 2, b ∈ Code.eval Q.oracle c x) :
    SetTuringReducible {x : ℕ | 1 ∈ Code.eval Q.oracle c x} Q := by
  rw [setTuringReducible_iff_turingReducible]
  refine Code.turingReducible_iff_exists_code.mpr ⟨c, ?_⟩
  ext x y
  obtain ⟨b, hb₂, hbx⟩ := hc x
  have heq : Code.eval Q.oracle c x = Part.some b := Part.eq_some_iff.mpr hbx
  rcases b with _ | _ | b
  · simp [heq]
  · simp [heq]
  · omega

private theorem realizedTask_mem_computationalLayer {A : Set ℕ} {SA : SettledDeployedSystem A}
    (p : InferenceTimeProcedure SA) :
    p.realizedTask ∈ computationalLayer A := by
  induction p with
  | base i =>
    rw [InferenceTimeProcedure.realizedTask_base]
    exact SA.baseTask_mem_computationalLayer i
  | join p₁ p₂ ih₁ ih₂ =>
    rw [InferenceTimeProcedure.realizedTask_join]
    exact turingJoin_mem_computationalLayer ih₁ ih₂
  | oracleStep c p ih =>
    by_cases hc : ∀ x, ∃ b < 2, b ∈ Code.eval p.realizedTask.oracle c x
    · rw [InferenceTimeProcedure.realizedTask_oracleStep_of_isDecider c p hc]
      exact (local_closure_and_escape A).1 ih (oracleStep_task_turingReducible hc)
    · rw [InferenceTimeProcedure.realizedTask_oracleStep_of_not_isDecider c p hc]
      exact ih

/-- **Proposition 3 (`main.tex:385-391`, Framework consequence: inference-time closure).**
Let $S_A$ be a settled deployed system over $A$. If a decision task $D \subseteq \mathbb{N}$ is
inference-realizable in $S_A$, then $D \in \mathcal{C}(A)$. -/
public theorem inference_time_closure {A : Set ℕ} (SA : SettledDeployedSystem A) {D : Set ℕ}
    (hD : IsInferenceRealizable SA D) :
    D ∈ computationalLayer A := by
  obtain ⟨p, rfl⟩ := isInferenceRealizable_iff.mp hD
  exact realizedTask_mem_computationalLayer p

/-! ### Canonical and trivial settled deployed systems (sharpness of `IsInferenceRealizable`) -/

/-- The canonical settled deployed system over $A$, whose single repeated base procedure directly
queries `A.oracle` (`Code.oracle`). -/
public def canonicalSettledSystem (A : Set ℕ) : SettledDeployedSystem A where
  proc := fun _ ↦ Code.oracle
  computable_proc := Computable.const Code.oracle
  is_decider := fun _ x ↦ by
    by_cases hx : x ∈ A
    · exact ⟨1, by omega, by simp [Code.eval_oracle, hx]⟩
    · exact ⟨0, by omega, by simp [Code.eval_oracle, hx]⟩

@[simp]
public theorem canonicalSettledSystem_baseTask (A : Set ℕ) (i : ℕ) :
    (canonicalSettledSystem A).baseTask i = A := by
  ext x
  by_cases hx : x ∈ A <;> simp [canonicalSettledSystem, Code.eval_oracle, hx]

/-- In `canonicalSettledSystem A`, inference-realizable tasks coincide with the full computational
layer $\mathcal{C}(A)$. -/
public theorem isInferenceRealizable_canonicalSettledSystem_iff {A D : Set ℕ} :
    IsInferenceRealizable (canonicalSettledSystem A) D ↔ D ∈ computationalLayer A := by
  refine ⟨inference_time_closure (canonicalSettledSystem A), fun hD ↦ ?_⟩
  rw [mem_computationalLayer_iff, setTuringReducible_iff_turingReducible] at hD
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hD
  have hbase : (InferenceTimeProcedure.base (S := canonicalSettledSystem A) 0).realizedTask = A :=
    (InferenceTimeProcedure.realizedTask_base (canonicalSettledSystem A) 0).trans
      (canonicalSettledSystem_baseTask A 0)
  have hdec : ∀ x, ∃ b < 2,
      b ∈ Code.eval
        (InferenceTimeProcedure.base (S :=
          canonicalSettledSystem A) 0).realizedTask.oracle c x := by
    intro x
    rw [hbase, hc]
    by_cases hx : x ∈ D
    · exact ⟨1, by omega, by simp [hx]⟩
    · exact ⟨0, by omega, by simp [hx]⟩
  refine isInferenceRealizable_iff.mpr ⟨.oracleStep c (.base 0), ?_⟩
  rw [InferenceTimeProcedure.realizedTask_oracleStep_of_isDecider c (.base 0) hdec, hbase, hc]
  ext x
  by_cases hx : x ∈ D <;> simp [hx]

/-- The query-free trivial settled deployed system over $A$, whose base procedures return `0`. -/
public def trivialSettledSystem (A : Set ℕ) : SettledDeployedSystem A where
  proc := fun _ ↦ Code.zero
  computable_proc := Computable.const Code.zero
  is_decider := fun _ x ↦ ⟨0, by omega, by simp [Code.eval_zero]⟩

@[simp]
public theorem trivialSettledSystem_baseTask (A : Set ℕ) (i : ℕ) :
    (trivialSettledSystem A).baseTask i = ∅ := by
  ext x
  simp [trivialSettledSystem, Code.eval_zero]

/-- Every task inference-realizable in `trivialSettledSystem A` is unrelativizedly computable
(`D ∈ computationalLayer ∅`), so `trivialSettledSystem (turingJump ∅)` cannot inference-realize
`turingJump ∅` even though `turingJump ∅ ∈ computationalLayer (turingJump ∅)`. -/
public theorem not_isInferenceRealizable_trivialSettledSystem_jump_empty :
    ¬IsInferenceRealizable (trivialSettledSystem (turingJump ∅)) (turingJump ∅) := by
  have hmem : ∀ q : InferenceTimeProcedure (trivialSettledSystem (turingJump ∅)),
      q.realizedTask ∈ computationalLayer ∅ := by
    intro q
    induction q with
    | base i =>
      rw [InferenceTimeProcedure.realizedTask_base, trivialSettledSystem_baseTask]
      exact self_mem_computationalLayer ∅
    | join p₁ p₂ ih₁ ih₂ =>
      rw [InferenceTimeProcedure.realizedTask_join]
      exact turingJoin_mem_computationalLayer ih₁ ih₂
    | oracleStep c p ih =>
      by_cases hc : ∀ x, ∃ b < 2, b ∈ Code.eval p.realizedTask.oracle c x
      · rw [InferenceTimeProcedure.realizedTask_oracleStep_of_isDecider c p hc]
        exact (local_closure_and_escape ∅).1 ih (oracleStep_task_turingReducible hc)
      · rw [InferenceTimeProcedure.realizedTask_oracleStep_of_not_isDecider c p hc]
        exact ih
  intro hreal
  obtain ⟨p, hp⟩ := isInferenceRealizable_iff.mp hreal
  exact (local_closure_and_escape ∅).2 (hp ▸ hmem p)

/-! ### Capability Internalization and Ascent (`main.tex:405-431`) -/

/-- **Proposition 4 (`main.tex:405-414`, Framework consequence: capability internalization forces
ascent).** Let $S_A$ be a settled deployed system over $A$, and let $S_B$ be a successor system
over $B$. If $S_B$ capability-internalizes a task $D$ that is externally essential relative to
$S_A$, then $A <_T B$. -/
public theorem capability_internalization_forces_ascent {A B : Set ℕ}
    (SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B) {D : Set ℕ}
    (hsucc : IsSuccessorSystem SA SB)
    (hess : IsExternallyEssentialTask SA D)
    (hint : CapabilityInternalizes SA SB D) :
    StrictSetTuringReducible A B := by
  refine strictSetTuringReducible_iff.mpr ⟨isSuccessorSystem_iff.mp hsucc, fun hBA ↦ ?_⟩
  have hDB : SetTuringReducible D B :=
    mem_computationalLayer_iff.mp (inference_time_closure SB (capabilityInternalizes_iff.mp hint))
  exact (isExternallyEssentialTask_iff.mp hess) (hDB.trans hBA)

/-- Resource-explicit companion to Proposition 4 (`main.tex:393-414`): given a concrete externally
essential guidance resource $E$ for $D$ relative to $S_A$, capability internalization of $D$ in a
successor system $S_B$ over $B$ forces $A <_T B$. -/
public theorem capability_internalization_forces_ascent_of_guidance {A B : Set ℕ}
    (SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B) {D E : Set ℕ}
    (hsucc : IsSuccessorSystem SA SB)
    (hE : IsExternallyEssentialGuidance SA D E)
    (hint : CapabilityInternalizes SA SB D) :
    StrictSetTuringReducible A B :=
  capability_internalization_forces_ascent SA SB hsucc
    (isExternallyEssentialTask_iff_exists_guidance.mpr ⟨E, hE⟩) hint

/-- **Proposition 5 (`main.tex:416-430`, Framework consequence: limit-guided internalization
reaches beyond the base layer).** Let $S_A$ be a settled deployed system over $A$, and let $D$ be
the stabilized outcome of a one-level stable revision process `P` over $A$. If $D \not\leq_T A$ and
a successor system $S_B$ over $B$ capability-internalizes $D$ relative to $S_A$, then $A <_T B$ and
$D \leq_T A'$. -/
public theorem limit_guided_internalization_reaches_beyond_base_layer {A B : Set ℕ}
    (SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B)
    (P : OneLevelStableRevisionProcess A) {D : Set ℕ}
    (hD_out : P.HasSetOutcome D)
    (hD_not : ¬SetTuringReducible D A)
    (hsucc : IsSuccessorSystem SA SB)
    (hint : CapabilityInternalizes SA SB D) :
    StrictSetTuringReducible A B ∧ SetTuringReducible D (turingJump A) :=
  ⟨capability_internalization_forces_ascent SA SB hsucc
      (isExternallyEssentialTask_iff.mpr hD_not) hint,
    stabilization_set_turingReducible_jump P hD_out⟩

/-- Conditional intermediate-regime clause of Proposition 5 (`main.tex:425`): if in addition
$B <_T A'$, then capability internalization of the limit-computable task $D$ witnesses a strictly
intermediate degree $A <_T B <_T A'$ with $D \leq_T A'$. -/
public theorem limit_guided_internalization_strictly_intermediate {A B : Set ℕ}
    (SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B)
    (P : OneLevelStableRevisionProcess A) {D : Set ℕ}
    (hD_out : P.HasSetOutcome D)
    (hD_not : ¬SetTuringReducible D A)
    (hsucc : IsSuccessorSystem SA SB)
    (hint : CapabilityInternalizes SA SB D)
    (hBA' : StrictSetTuringReducible B (turingJump A)) :
    StrictSetTuringReducible A B ∧
      StrictSetTuringReducible B (turingJump A) ∧
      SetTuringReducible D (turingJump A) := by
  obtain ⟨hAB, hDA'⟩ :=
    limit_guided_internalization_reaches_beyond_base_layer SA SB P hD_out hD_not hsucc hint
  exact ⟨hAB, hBA', hDA'⟩

/-! ### Unconditional Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness at the jump ($A = \emptyset$, $D = B = \emptyset'$): all hypotheses
of Propositions 3, 4,
  and 5 hold simultaneously on non-degenerate computability-theoretic objects. -/
public theorem nonvacuity_jump_internalization :
    ∃ (A B D E : Set ℕ) (SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B)
      (P : OneLevelStableRevisionProcess A),
      P.HasSetOutcome D ∧
      IsExternallyEssentialGuidance SA D E ∧
      IsSuccessorSystem SA SB ∧
      CapabilityInternalizes SA SB D ∧
      StrictSetTuringReducible A B ∧
      SetTuringReducible D (turingJump A) := by
  let A : Set ℕ := ∅
  let B : Set ℕ := turingJump ∅
  let SA := canonicalSettledSystem A
  let SB := canonicalSettledSystem B
  obtain ⟨P, hP⟩ := (stabilized_revision_iff_jump A B).mpr (SetTuringReducible.refl B)
  have hnot : ¬SetTuringReducible B A := fun hBA ↦
    Set.not_jump_turingReducible ∅ (setTuringReducible_iff_turingReducible.mp hBA)
  have hres : IsExternalGuidanceResource SA B B :=
    isExternalGuidanceResource_iff.mpr
      (setTuringReducible_iff_turingReducible.mpr
        (Set.oracle_turingReducible_turingJoin_right A B))
  have hE : IsExternallyEssentialGuidance SA B B :=
    isExternallyEssentialGuidance_iff.mpr ⟨hres, hnot⟩
  have hsucc : IsSuccessorSystem SA SB :=
    isSuccessorSystem_iff.mpr
      (setTuringReducible_iff_turingReducible.mpr (Set.turingReducible_jump ∅))
  have hint : CapabilityInternalizes SA SB B :=
    capabilityInternalizes_iff.mpr
      (isInferenceRealizable_canonicalSettledSystem_iff.mpr (self_mem_computationalLayer B))
  obtain ⟨hAB, hBA'⟩ :=
    limit_guided_internalization_reaches_beyond_base_layer SA SB P hP hnot hsucc hint
  exact ⟨A, B, B, B, SA, SB, P, hP, hE, hsucc, hint, hAB, hBA'⟩

/-- **Strictly intermediate joint non-vacuity witness (`main.tex:425, 462-465`)**: using the
Friedberg–Muchnik c.e. set $B = \mathrm{friedbergMuchnikSetA}$ over $A = \emptyset$, all hypotheses
of Proposition 5 **together with** the strict intermediate condition $B <_T A'$ hold simultaneously,
witnessing $\emptyset <_T B <_T \emptyset'$ for a limit-guided internalized task $D = B$. -/
public theorem nonvacuity_friedberg_muchnik_intermediate_internalization :
    ∃ (A B D : Set ℕ) (SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B)
      (P : OneLevelStableRevisionProcess A),
      P.HasSetOutcome D ∧
      ¬SetTuringReducible D A ∧
      IsSuccessorSystem SA SB ∧
      CapabilityInternalizes SA SB D ∧
      StrictSetTuringReducible A B ∧
      StrictSetTuringReducible B (turingJump A) ∧
      SetTuringReducible D (turingJump A) := by
  let A : Set ℕ := ∅
  let B : Set ℕ := TauCeti.friedbergMuchnikSetA
  let SA := canonicalSettledSystem A
  let SB := canonicalSettledSystem B
  have hB_le_jump : SetTuringReducible B (turingJump A) :=
    setTuringReducible_iff_turingReducible.mpr
      (Set.turingReducible_jump_of_rePred ∅ TauCeti.rePred_mem_friedbergMuchnikSetA)
  obtain ⟨P, hP⟩ := (stabilized_revision_iff_jump A B).mpr hB_le_jump
  have hB_not_A : ¬SetTuringReducible B A := fun hBA ↦
    TauCeti.not_computablePred_mem_friedbergMuchnikSetA
      ((Set.turingReducible_empty_iff B).mp (setTuringReducible_iff_turingReducible.mp hBA))
  have hsucc : IsSuccessorSystem SA SB :=
    isSuccessorSystem_iff.mpr
      (setTuringReducible_iff_turingReducible.mpr (Set.empty_turingReducible B.oracle))
  have hint : CapabilityInternalizes SA SB B :=
    capabilityInternalizes_iff.mpr
      (isInferenceRealizable_canonicalSettledSystem_iff.mpr (self_mem_computationalLayer B))
  have hjump_not_B : ¬SetTuringReducible (turingJump A) B := fun hJB ↦
    TauCeti.not_turingReducible_friedbergMuchnikSetB_friedbergMuchnikSetA <|
      (Set.turingReducible_jump_of_rePred ∅ TauCeti.rePred_mem_friedbergMuchnikSetB).trans
        (setTuringReducible_iff_turingReducible.mp hJB)
  have hBA' : StrictSetTuringReducible B (turingJump A) :=
    strictSetTuringReducible_iff.mpr ⟨hB_le_jump, hjump_not_B⟩
  obtain ⟨hAB, hstrictBA', hDA'⟩ :=
    limit_guided_internalization_strictly_intermediate SA SB P hP hB_not_A hsucc hint hBA'
  exact ⟨A, B, B, SA, SB, P, hP, hB_not_A, hsucc, hint, hAB, hstrictBA', hDA'⟩

end Papers.arxiv_2605_27381
