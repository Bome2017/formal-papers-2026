# Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, theorems, algorithms, and
coordinate-level worked constructions from *"Defect-Adaptive Lattice Surgery on Irregular Boundary
Surface-Code Patches"* (`arXiv:2604.25524`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches*
- **Author(s)**: GunSik Min, Youshin Chung, Yujin Kang, Jun Heo
- **Copyright**: Copyright © 2026 GunSik Min, Youshin Chung, Yujin Kang, Jun Heo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25524 (`arXiv:2604.25524`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the algebraic and quantum-stabilizer framework of Sections 2–3 and
Appendix B of `arXiv:2604.25524` under standard Lean axioms, built directly on canonical shared
carriers from `Mathlib`, `TauCeti` (`TauCeti.InformationTheory.Coding.Matrix`), and `PaperLib`
(`PaperLib.InformationTheory.Coding.StabilizerCode.Basic` and
`PaperLib.InformationTheory.Coding.CSSCode.Basic`).

Section 4 and Appendix A report
empirical circuit-level Monte Carlo simulations (`Stim` and `PyMatching` under SI1000-MR noise)
and carry no additional mathematical theorems beyond the synthesized parity rule formalized here.

## Modules

- [`Papers/arxiv_2604_25524.lean`](Papers/arxiv_2604_25524/): top-level re-export umbrella.
- [`Papers/arxiv_2604_25524/Defs.lean`](Papers/arxiv_2604_25524/Defs.lean): merge Pauli types (`PauliType`), CSS
  $X \leftrightarrow Z$ duality (`cssSwapXZ`, `cssPauliStabilizer`), admissible seam-measurement
  grammars (`SeamGrammar`), local admissibility filtering (`IsAdmissibleSeamCandidate`,
  `filterAdmissibleSeamGrammar`), and physical executability (`SeamGrammar.IsExecutable`).
- [`Papers/arxiv_2604_25524/Synthesis.lean`](Papers/arxiv_2604_25524/Synthesis.lean): code-subspace stabilizer equivalence,
  Theorem 1 (`SeamGrammar.certified_realizability`), raw-gauge selector descent and executable
  parity extraction, quantum Pauli-frame eigenvalue semantics, $X \leftrightarrow Z$ duality,
  grammar-enrichment monotonicity, and support-preserving ancilla-repurposing commutation.
- [`Papers/arxiv_2604_25524/Algorithm.lean`](Papers/arxiv_2604_25524/Algorithm.lean): computable GF(2) Gaussian
  elimination with explicit row-combination certificates (`gf2SolveRowSpaceOn`,
  `gf2SolveRowSpace`) and Algorithm 1 (`certifiedSeamParitySynthesisOn`,
  `certifiedSeamParitySynthesis`) with full soundness, completeness, and failure semantics.
- [`Papers/arxiv_2604_25524/ThreeDefectExample.lean`](Papers/arxiv_2604_25524/ThreeDefectExample.lean): coordinate-level
  formalization of Section 3.5 and Appendix B (`D = {A47, A57, B41}`), Standard vs. Proposed
  separation on the three-defect cluster, and non-degenerate joint non-vacuity and Table 2
  failure-separation witnesses on a two-patch `[[8, 2, 2]]` surface code.

## Correspondence with the Source Paper

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2604_25524.*`) |
| :--- | :--- |
| §3.2 Local admissibility conditions (L300–305) | `IsAdmissibleSeamCandidate`, `filterAdmissibleSeamGrammar` |
| §3.2 Fig. 2 ancilla repurposing & super-stabilizer (L264–294) | `ancilla_repurposing_superStabilizer_commute`, `ancilla_repurposing_witness` |
| §3.3 Eq. (1) `\label{eq:certified_synthesis}` (L316) | `SeamGrammar.IsSynthesizable`, `SeamGrammar.isSynthesizable_iff_mem_sup`, `SeamGrammar.isSynthesizable_iff_mem_fromRows` |
| §3.3 Theorem 1 `\label{thm:certified_realizability}` (L321–342) | `SeamGrammar.certified_realizability`, `SeamGrammar.seam_diff_target_mem_sepCheck`, `SeamGrammar.oppCheck_mulVec_seam_vecMul` |
| §3.3–3.4 Eqs. (3)–(5) `\label{eq:executable_parity}` (L329–335, L359–364) | `SeamGrammar.rawSelector_vecMul_rawGaugeMatrix`, `SeamGrammar.executableParity_eq_seam_dotProduct`, `SeamGrammar.toLin_pauliOp_target_of_rawGauge_eigenstate` |
| §3.3–3.4 Algorithm 1 `\label{alg:certified_seam_parity}` (L376–400) | `gf2SolveRowSpaceOn`, `gf2SolveRowSpace`, `certifiedSeamParitySynthesisOn`, `certifiedSeamParitySynthesis`, `certifiedSeamParitySynthesisOn_sound`, `certifiedSeamParitySynthesisOn_isSome_iff_isExecutable`, `certifiedSeamParitySynthesisOn_eq_none_iff` |
| §3.3 & §4.3 $X \leftrightarrow Z$ transposed merge duality (L310, L600–618) | `cssSwapXZ`, `SeamGrammar.transposeXZ`, `SeamGrammar.isExecutable_transposeXZ_iff` |
| §4.2 Table 1–2 grammar enrichment & failure separation (L434–472) | `SeamGrammar.isSynthesizable_of_row_subset`, `standardThreeDefect_fails_synthesis`, `twoPatch_joint_nonvacuity`, `twoPatch_valid_patch_synthesis_failure` |
| §3.5 & App. B.1–B.2 `\label{eq:fused_seam_row}`, `\label{eq:reduced_Z_cluster}` (L663–749) | `SeamQubit`, `threeDefect_damage_profile`, `fused_seam_row_eq`, `reduced_Z_cluster_eq`, `threeDefect_admissibility` |
| §3.5 & App. B.3–B.4 `\label{eq:EX_three_defect}`–`\label{eq:exec_three_defect}` (L751–876) | `threeDefectGrammar`, `threeDefect_matrix_entries`, `threeDefect_alpha_unique`, `fused_seam_gauge_product_eq`, `threeDefect_synthesis_and_execution` |

## Formalization Notes

- **Quantum code-subspace semantics for Theorem 1:** Physical executability
  (`SeamGrammar.IsExecutable`) is formalized directly on the Hilbert-space code subspace
  `C_sep.toStabilizerCode.codeSubspace` of any canonical `InformationTheory.Coding.CSSCode` whose
  $P$-type stabilizer subspace equals `G.sepCheck.generatedBy`. The "only if" direction of
  Theorem 1 (`SeamGrammar.certified_realizability`) is proved non-tautologically via the
  stabilizer projector trace (`pauliOp_fixes_codeSubspace_iff_mem_stabilizer`), rather than by
  defining executability syntactically as row-space membership.
- **Constructive GF(2) solver for Algorithm 1:** Gaussian elimination over $\mathrm{GF}(2)$
  (`gf2SolveRowSpaceOn` / `gf2SolveRowSpace`) is implemented as a computable echelon-basis
  algorithm carrying explicit row-combination certificates, yielding both constructive selector
  extraction (`certifiedSeamParitySynthesisOn_sound`) and exact completeness / failure
  certification (`certifiedSeamParitySynthesisOn_isSome_iff_isSynthesizable`,
  `certifiedSeamParitySynthesisOn_eq_none_iff`).
- **Source discrepancies:** None identified in the compiled mathematical statements or Appendix B
  binary calculations of `main.tex` (`arXiv:2604.25524`).
