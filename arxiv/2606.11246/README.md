# Nineteen to the Dozen: Embedding the Neo-Riemannian Tonnetz into a Cyclic $19_3$ Symmetric Configuration

Lean 4 formalization of Pawel Nurowski's paper *"Nineteen to the Dozen: Embedding the Neo-Riemannian Tonnetz into a Cyclic $19_3$ Symmetric Configuration"* (`arXiv:2606.11246v1`).

## Source & Attribution

- **Title**: *Nineteen to the Dozen: Embedding the Neo-Riemannian Tonnetz into a Cyclic 19_3 Symmetric Configuration*
- **Author(s)**: Pawel Nurowski
- **Copyright**: Copyright © 2026 Pawel Nurowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11246 (`arXiv:2606.11246v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, observations, and theorems in Sections 2, 3, 4, 5, and 7 (including Tables 1–2 and Figures 1–4) of `arXiv:2606.11246v1` are formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 discusses historical musicology (Nicola Vicentino's 1555 *archicembalo* and the "Vicentino Hypothesis" regarding Renaissance compositional practice) and contains no mathematical statements.

## Module Overview

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_11246.TonnetzConfigs` | Section 2 (Defs. 1–2, Obs. 1, Fig. 1) | $12_3$ Tonnetz ($D_{222}$) and $19_3$ configuration graphs (`tonnetz12`, `tonnetz19`), common-tone equivalences, $3$-regularity, edge counts ($36$ and $57$), girth $\ge 6$, alternating $(+14, -6)$ Hamiltonian cycle (`hamiltonian19`), and difference-set enumeration ($16 + 5 = 21$). |
| `Papers.arxiv_2606_11246.CyclicConfigurations19` | Section 2 (Obs. 1) | Quotient multiplier group $G = (\mathbb{Z}/19\mathbb{Z})^\times / \{\pm 1\} \cong \mathbb{Z}_9$ (`AffineMultiplier19`), three-orbit decomposition ($9 + 9 + 3$) on `validDiffTriples19`, stabilizer $\langle [7] \rangle$ of $\{1, 7, 8\}$, closed $10$-walk counts ($4853$, $5913$, $4713$), and full graph-isomorphism classification (`cyclicLevi19_iso_iff_same_orbit`). |
| `Papers.arxiv_2606_11246.OptimalEmbeddingSearch` | Sections 3–4 (Tables 1–2) | 5-limit Just Intonation subset $S_{JI} \subset \mathbb{Z}_{19}$ (`jiSubset19`), pitch map $\phi : \mathbb{Z}_{12} \to \mathbb{Z}_{19}$ (`jiPitchMap`), $16$ anchor chords (`perfectChords12`), $8$ wolf chords (`wolfChords12`), preservation of all $20$ anchor-anchor edges (`anchor_edges_preserved`), explicit realizations `solution1`–`solution5`, and branch-and-bound pruning invariants. |
| `Papers.arxiv_2606_11246.OptimalEmbeddingSearchData` | Section 4 (Tables 1–2) | Exhaustive branch-and-bound state evaluation establishing that `solution1` through `solution5` are the exact five anchor-compatible realizations achieving $32$ preserved edges (`anchor_compatible_classify`). |
| `Papers.arxiv_2606_11246.OptimalEmbedding` | Section 4 (Thm. 1, Figs. 2–3) | Adjacency matrices $A \in \mathbb{Q}^{24 \times 24}$ and $B \in \mathbb{Q}^{38 \times 38}$, admissible assignment matrices $X$ (`IsAdmissibleAssignment`), trace objective $\frac{1}{2}\mathrm{Tr}(X^T A X B) \le 32$ (`preservedEdgesMatrix_le_32`), exact five optimal assignments (`optimal_assignments_exact_five`), uniqueness of `solution1`'s contiguous $14$-vertex void (`solution1_unique_contiguous_void`), the $4$ enharmonic diesis scars (`solution1_four_scars`), and the $24$-vertex Möbius–Kantor Hamiltonian unraveling (`unraveled24_mobius_kantor`). |
| `Papers.arxiv_2606_11246.SymmetryAndErgonomics` | Sections 5 & 7 (Fig. 4) | Affine pitch-class bijections $n \mapsto a n + b$ on $\mathbb{Z}_{19}$, acoustic interval preservation iff $a \in \{\pm 1\}$ (`affinePitchMap19_preserves_intervals_iff`), transposition (`transposition19Iso`), Riemannian negative harmony (`negativeHarmony19Iso`), harmonic cryptography (`harmonicCryptography19_shadow_iso`), 19-TET split-key keyboard centroids (`keyboard19Centroid`), and biomechanical cost optimization over $S_{19}$ (`biomechanicalCost`, `exists_optimal_keyboard_perm`, `biomechanicalCost_lt_top_iff`, `keyboard19_sequential_exceeds_handSpan`). |
