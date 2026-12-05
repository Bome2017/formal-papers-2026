# A Relative-Computability Theory of Self-Improving Agents (`arXiv:2605.27381`)

Lean 4 formalization under standard Lean axioms of Chien-Ping Lu, *"A Relative-Computability Theory of Self-Improving Agents"* (compiled manuscript title: *"The Computational Boundary of Inference: Capability Internalization, Training, and the Turing Jump"*, `arXiv:2605.27381`).

## Source & Attribution

- **Title**: *A Relative-Computability Theory of Self-Improving Agents*
- **Author(s)**: Chien-Ping Lu
- **Copyright**: Copyright © 2026 Chien-Ping Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27381 (`arXiv:2605.27381`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

This package formalizes 100% of the compiled mathematical definitions, theorems, propositions, and Conjecture 1 of `arXiv:2605.27381` (`main.tex`) inside `namespace Papers.arxiv_2605_27381`, grounded on `Mathlib`, `TauCeti`, and `PaperLib` oracle-computability carriers (`TuringReducible`, `Set.oracle`, `Set.jump`, `Set.turingJoin`, `TauCeti.Oracle.Single.Code`, `TauCeti.Approximation.Converges`, and `PaperLib.Approximation.IteratedConverges`):

1. **Classical preliminaries and local closure vs. escape (§2, §4)**: set-level Turing reducibility $B \leq_T A$, strict reducibility $A <_T B$, the relative halting jump $A'$, the computational layer $\mathcal{C}(A) = \{B : B \leq_T A\}$, limit-computability relative to $A$, the classical jump theorem ($A <_T A'$), Shoenfield's relativized limit lemma ($B \leq_T A' \iff B$ is limit-computable in $A$), downward/join closure of $\mathcal{C}(A)$, and canonical escape $A' \notin \mathcal{C}(A)$.
2. **Degree-bounded finite internal revision vs. jump-level stabilization (§3, §5, §6, §7)**:
   - Every finite stage $e_{s+1} = F(e_s)$ of an $A$-computable index update rule decides only sets inside $\mathcal{C}(A)$, never decides $A'$, and never yields any set $C$ with $A <_T C$.
   - One-level stable revision over $A$ produces stabilized outcomes computable in $A'$ and characterizes $\mathcal{C}(A')$ exactly.
   - Two-level nested stable revision over $A$ characterizes $\mathcal{C}(A'')$ exactly.
   - Conjecture 1 (`main.tex:352-354`, $n$-level nested stable revision vs. the $n$-th jump $A^{(n)}$ for $n \ge 3$) is proved unconditionally via the polymorphic iterated relativized Limit Lemma in `PaperLib.Computability.TuringDegree.IteratedLimit`.
3. **Settled deployed systems, inference-time closure, external guidance, and capability internalization (§8)**:
   - Concrete single-oracle procedure families `SettledDeployedSystem A` and inductive finite-composition combinators `InferenceTimeProcedure` satisfy inference-time closure (`IsInferenceRealizable SA D → D ∈ computationalLayer A`), with `canonicalSettledSystem A` realizing all of $\mathcal{C}(A)$ and `trivialSettledSystem A` realizing only unrelativized computable tasks.
   - Capability internalization of an externally essential task $D$ by a successor system $S_B$ over $B$ forces strict ascent $A <_T B$; when $D \not\leq_T A$ is the stabilized outcome of a one-level stable revision process over $A$, capability internalization yields $A <_T B$ and $D \leq_T A'$ (and witnesses a strictly intermediate regime $A <_T B <_T A'$ when $B <_T A'$, inhabited unconditionally via the Friedberg–Muchnik c.e. degree).

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_27381/Defs.lean` | Definitions from §2, §3, §7, and §8 (`SetTuringReducible`, `StrictSetTuringReducible`, `turingJump`, `computationalLayer`, `IsLimitComputableIn`, `FiniteInternalRevisionProcess`, `OneLevelStableRevisionProcess`, `TwoLevelStableRevisionProcess`, `NLevelStableRevisionProcess`, `SettledDeployedSystem`, `InferenceTimeProcedure`, `IsExternalGuidanceResource`, `IsExternallyEssentialGuidance`, `IsSuccessorSystem`, `CapabilityInternalizes`) |
| `Papers/arxiv_2605_27381/LayerRevision.lean` | Theorems 1–6, Propositions 1–2, unconditional proof of Conjecture 1 (`nested_stable_revision_iff_iterate_jump`, `nested_stable_revision_correspondence_of_three_le`), and hierarchy separation witnesses |
| `Papers/arxiv_2605_27381/Internalization.lean` | Propositions 3–5, `canonicalSettledSystem` and `trivialSettledSystem` sharpness, and unconditional jump-level and Friedberg–Muchnik intermediate-degree joint non-vacuity witnesses |
| `Papers/arxiv_2605_27381.lean` | Root umbrella re-exporting all modules of `Papers.arxiv_2605_27381` |
| `PaperLib/Computability/TuringDegree/IteratedLimit.lean` | Shared textbook extension proving the `Primcodable`-polymorphic and $n$-iterated relativized Shoenfield Limit Lemmas |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_27381`) |
| :--- | :--- |
| Definition 1 (`main.tex:138-140`, Turing reducibility) | `charFun`, `SetTuringReducible`, `StrictSetTuringReducible` |
| Definition 2 (`main.tex:142-147`, Turing jump) | `oracleEval`, `turingJump`, `mem_turingJump_iff` |
| Theorem 1 (`main.tex:149-152`) | `classical_jump_theorem` |
| Definition 3 (`main.tex:154-159`, computational layer) | `computationalLayer` |
| Definition 4 (`main.tex:161-163`, limit-computability) | `IsLimitComputableIn` |
| Theorem 2 (`main.tex:165-168`) | `relativized_limit_lemma` |
| Definition 5 (`main.tex:174-179`, finite internal revision) | `FiniteInternalRevisionProcess`, `FiniteInternalRevisionProcess.stageIndex` |
| Definition 6 (`main.tex:181-187`, one-level stable revision) | `OneLevelStableRevisionProcess`, `OneLevelStableRevisionProcess.limitFun` |
| Definition 7 (`main.tex:189-199`, two-level nested revision) | `TwoLevelStableRevisionProcess`, `innerLimit`, `outerLimit` |
| Theorem 3 (`main.tex:213-220`) | `local_closure_and_escape` |
| Theorem 4 (`main.tex:234-245`) | `internal_self_modification_degree_bounded` |
| Proposition 1 (`main.tex:247-254`) | `finite_internal_iteration_no_ascent` |
| Theorem 5 (`main.tex:264-273`) | `stabilized_revision_iff_jump` |
| Proposition 2 (`main.tex:275-286`) | `stabilization_computableIn_jump`, `stabilization_set_turingReducible_jump` |
| Theorem 6 (`main.tex:296-346`) | `two_level_stable_revision_iff_second_jump` |
| Conjecture 1 (`main.tex:352-354`, $n$-level nested revision) | `NLevelStableRevisionProcess`, `nested_stable_revision_iff_iterate_jump`, `nested_stable_revision_correspondence_of_three_le` |
| Definition 8 (`main.tex:377-379`, settled deployed system) | `SettledDeployedSystem`, `SettledDeployedSystem.baseTask` |
| Definition 9 (`main.tex:381-383`, inference-time procedure) | `InferenceTimeProcedure`, `IsInferenceRealizable` |
| Proposition 3 (`main.tex:385-391`, inference-time closure) | `inference_time_closure` |
| Definition 10 (`main.tex:393-399`, external guidance resource) | `IsExternalGuidanceResource`, `IsExternallyEssentialGuidance`, `IsExternallyEssentialTask` |
| Definition 11 (`main.tex:401-403`, successor & internalization) | `IsSuccessorSystem`, `CapabilityInternalizes` |
| Proposition 4 (`main.tex:405-414`, internalization forces ascent) | `capability_internalization_forces_ascent`, `capability_internalization_forces_ascent_of_guidance` |
| Proposition 5 (`main.tex:416-430`, limit-guided internalization) | `limit_guided_internalization_reaches_beyond_base_layer`, `limit_guided_internalization_strictly_intermediate` |

## Formalization Notes

No statement discrepancies were encountered in the compiled mathematical results of `arXiv:2605.27381`.
