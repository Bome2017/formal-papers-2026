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

public import Papers.arxiv_2605_27381.Defs
public import Papers.arxiv_2605_27381.LayerRevision
public import Papers.arxiv_2605_27381.Internalization

/-!
# A Relative-Computability Theory of Self-Improving Agents (`arXiv:2605.27381`)

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Chien-Ping Lu, *"A Relative-Computability Theory of Self-Improving Agents"*
(compiled manuscript title: *"The Computational Boundary of Inference: Capability Internalization,
Training, and the Turing Jump"*, `arXiv:2605.27381`).

## Module Structure

* `Papers.arxiv_2605_27381.Defs`: classical oracle-computability preliminaries (§2), iterative
  and nested stable revision processes (§3, §7), and settled deployed systems, inference-time
  procedures, external guidance resources, and capability internalization (§8).
* `Papers.arxiv_2605_27381.LayerRevision`: Theorem 1 (`classical_jump_theorem`), Theorem 2
  (`relativized_limit_lemma`), Theorem 3 (`local_closure_and_escape`), Theorem 4
  (`internal_self_modification_degree_bounded`), Proposition 1
  (`finite_internal_iteration_no_ascent`), Theorem 5 (`stabilized_revision_iff_jump`),
  Proposition 2 (`stabilization_computableIn_jump`), Theorem 6
  (`two_level_stable_revision_iff_second_jump`), unconditional resolution of Conjecture 1
  (`nested_stable_revision_iff_iterate_jump`,
  `nested_stable_revision_correspondence_of_three_le`), and separation witnesses.
* `Papers.arxiv_2605_27381.Internalization`: Proposition 3 (`inference_time_closure`),
  canonical/trivial system sharpness, Proposition 4
  (`capability_internalization_forces_ascent`), Proposition 5
  (`limit_guided_internalization_reaches_beyond_base_layer`,
  `limit_guided_internalization_strictly_intermediate`), and unconditional jump-level and
  Friedberg–Muchnik intermediate-degree joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2605_27381

end Papers.arxiv_2605_27381
