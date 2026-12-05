# Formalization of `arXiv:2602.18317`

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> Édouard Bonnet, Jadwiga Czyżewska, Tomáš Masařík, Marcin Pilipczuk, and Paweł Rzążewski,
> *QPTAS for MWIS and finding large sparse induced subgraphs in graphs with few independent long
> holes* (`arXiv:2602.18317v1`).

All declarations live in `namespace Papers.arxiv_2602_18317` and are re-exported by the root
entry point [`Papers/arxiv_2602_18317.lean`](Papers/arxiv_2602_18317/).

## Source & Attribution

- **Title**: *QPTAS for MWIS and finding large sparse induced subgraphs in graphs with few independent long holes*
- **Author(s)**: Édouard Bonnet, Jadwiga Czyżewska, Tomáš Masařík, Marcin Pilipczuk, Paweł Rzążewski
- **Copyright**: © 2026 Édouard Bonnet, Jadwiga Czyżewska, Tomáš Masařík, Marcin Pilipczuk, Paweł Rzążewski
- **Source**: https://arxiv.org/abs/2602.18317 (`arXiv:2602.18317v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external background results cited in the paper—Chudnovsky–Pilipczuk–Pilipczuk–Thomassé (2024)
Lemma 4.1 (Lemma 2), Gyárfás's balanced path separator for hole-free graphs, blob-graph
hole extraction, and Nešetřil–Ossona de Mendez Theorem 16.5 (weak hyperfiniteness of bounded
treewidth classes)—are proved self-contained under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Upstream Carriers Reused

- `Mathlib.Combinatorics.SimpleGraph.*`: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.IsTree`,
  `SimpleGraph.ConnectedComponent`, `SimpleGraph.IsIndepSet`, `SimpleGraph.induce`,
  `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.sum`.
- `Cslib.Algorithms.Lean.TimeM`: step-counted monad (`TimeM ℕ α`) used for all QPTAS and
  subroutine running-time bounds.
- `PaperLib.Combinatorics.GraphMinor.Treewidth`: `SimpleGraph.treewidth`,
  `SimpleGraph.HasTreewidthLe`, `SimpleGraph.TreeDecomposition`, `SimpleGraph.treewidth_bot`,
  `SimpleGraph.Iso.treewidth_eq`.

## Module Overview

| Module | Contents |
| --- | --- |
| `Defs.lean` | Core graph-minor models (`IsInducedMinorModel`, `IsInducedMinor`, `sFoldCycle`), holes (`IsHoleList`, `HasLongHole`), MWIS weights, quasipolynomial time bounds (`IsQuasipolyBound`), and step-counted `AdjListRep`. |
| `LogicAndBlobs.lean` | Blob graphs (`blobGraph`, `finBlobGraph`), induced `ℋ`-packings (`IsInducedPacking`, `maxPackingSize`, `maxPackingWeight`), weak hyperfiniteness (`IsWeaklyHyperfinite`), and full $\mathsf{CMSO}_2$ syntax/semantics (`CMSO2Formula`, `CMSO2Sentence`, `IsTwPsiSolution`, `maxTwPsiSize`). |
| `BFS.lean` | Step-counted BFS, shortest paths, connected-component decomposition (`timedComponents`), and induced adjacency-list construction (`AdjListRep.induceFinset`). |
| `FindHole.lean` | Step-counted shortest long-hole finder (`findShortestLongHole`) and Lemma 1 (`lemma_find_hole`). |
| `DeleteHeavy.lean` | Self-contained double-counting proof of Lemma 2 (`lemma_delete_heavy`), cardinality bound `heavyCoverBound`, and boundary counterexamples. |
| `GyarfasSeparator.lean` | Self-contained step-counted Gyárfás balanced path separator (`gyarfas_balanced_separator_spec`) for graphs with no long holes. |
| `CyclicArcs.lean` | Cyclic arc geometry and modular distance arithmetic along a hole. |
| `HoleGeometry.lean` | BFS layer geometry around a shortest long hole $H$: Claims 2–8 (`claim_attach_to_hole` through `claim_two_strata_disconnecting`). |
| `LayerCones.lean` | Step-counted layer BFS, cone computation, and light-stratum selection on $G_2$. |
| `BranchingSetup.lean` | Parameter arithmetic (`branchParams_arith`) and step-counted branching primitives. |
| `BranchingFamily.lean` | Step-counted branching-family algorithm (`buildBranchingFamily`) and Claim 1 (`claim_set_X`). |
| `MWIS.lean` | Recursive branching QPTAS (`mwisQPTAS`), quasipolynomial step bound (`mwisTimeBound`, `isQuasipolyBound_mwisTimeBound`), and Theorem 1 (`theorem_mwis`). |
| `TreewidthHyperfinite.lean` | Self-contained proof of Nešetřil–Ossona de Mendez Theorem 16.5 (`weaklyHyperfinite_treewidthLe`) via balanced tree-decomposition separators. |
| `BlobMinors.lean` | Blob-graph touching/connectivity lemmas and Theorem 3 (`theorem_blob_induced_minor_iff`). |
| `BlobPacking.lean` | Lemma 3 (`lemma_use_blobs`), Theorem 4 (`theorem_hyperfinite`), Theorem 2 (`theorem_pack`), and concrete joint non-vacuity witness (`nonvacuity_witness_all_main_theorems`). |

## Claim-to-Lean Map

Every compiled theorem, lemma, and claim in `main.tex` (`arXiv:2602.18317v1`) is formalized
under `namespace Papers.arxiv_2602_18317`:

| Paper Item | Source Location | Lean Declaration | Module |
| --- | --- | --- | --- |
| Theorem 1 (`thm:mwis`) | `main.tex:349-356` | `theorem_mwis` | `MWIS.lean` |
| Theorem 2 (`thm:pack`) | `main.tex:365-373` | `theorem_pack` | `BlobPacking.lean` |
| Lemma 1 (`lem:find-hole`) | `main.tex:397-402` | `lemma_find_hole` | `FindHole.lean` |
| Lemma 2 (`lem:delete-heavy`) | `main.tex:416-420` | `lemma_delete_heavy` (see Notes) | `DeleteHeavy.lean` |
| Claim 1 (`clm:set_X`) | `main.tex:451-472` | `claim_set_X` | `BranchingFamily.lean` |
| Claim 2 (`clm:attach-to-hole`) | `main.tex:565-568` | `claim_attach_to_hole` | `HoleGeometry.lean` |
| Claim 3 (`clm:bounded_cones_length-pre`) | `main.tex:616-620` | `claim_bounded_cones_length_pre` | `HoleGeometry.lean` |
| Claim 4 (`clm:bounded_cones_length`) | `main.tex:655-658` | `claim_bounded_cones_length` (see Notes) | `HoleGeometry.lean` |
| Claim 5 (`cor:small_cone`) | `main.tex:668-670` | `claim_small_cone` (see Notes) | `HoleGeometry.lean` |
| Claim 6 (`cor:small-cone-edge`) | `main.tex:672-675` | `claim_small_cone_edge` (see Notes) | `HoleGeometry.lean` |
| Claim 7 (`clm:disjoint-Dab`) | `main.tex:685-687` | `claim_disjoint_strata` | `HoleGeometry.lean` |
| Claim 8 (`clm:two-strata-disconnecting`) | `main.tex:691-695` | `claim_two_strata_disconnecting` | `HoleGeometry.lean` |
| Theorem 3 (`thm:blobimfree`) | `main.tex:773-776` | `theorem_blob_induced_minor_iff` | `BlobMinors.lean` |
| Lemma 3 (`lem:useblobs`) | `main.tex:812-817` | `lemma_use_blobs` | `BlobPacking.lean` |
| Theorem 4 (`thm:hyperfinite`) | `main.tex:824-832` | `theorem_hyperfinite` | `BlobPacking.lean` |

Additionally, `nonvacuity_witness_all_main_theorems` (`BlobPacking.lean`) exhibits concrete
non-degenerate finite-graph witnesses instantiating the joint hypotheses of Theorems 1–4.

## Formalization Notes

- **Boundary cases of Lemma 2 (`lem:delete-heavy`, `main.tex:416-420`, `arXiv:2602.18317v1`)**:
  The statement of Lemma 2 asserts that for every weighted graph $(G, \mathsf{w})$ on
  $n$ vertices, $\gamma \in (0, 1)$, and independent set $I$, there exists a subset
  $I' \subseteq I$ of size at most $\lceil \gamma^{-1} \ln n \rceil$ whose closed neighborhood
  covers all $\gamma$-heavy vertices. Two boundary edge cases require mild side conditions:
  1. When $\mathsf{w}(I) = 0$ (e.g., on $K_2$ with $\mathsf{w} \equiv 0$ and $I = \emptyset$), every
     vertex satisfies $\mathsf{w}(N[v] \cap I) = 0 \ge \gamma \cdot \mathsf{w}(I)$, so every vertex
     is $\gamma$-heavy, yet no subset $I' \subseteq \emptyset$ can cover any vertex. This is
     witnessed by `Papers.arxiv_2602_18317.counterexample_delete_heavy_zero_weight`
     (`DeleteHeavy.lean`).
  2. When $n = |V(G)| = 1$ (e.g., on $K_1$ with $\mathsf{w}(0) = 1$, $I = \{0\}$),
     $\lceil \gamma^{-1} \ln 1 \rceil = 0$, so no subset $I' \subseteq I$ of size at most
     $\lceil \gamma^{-1} \ln 1 \rceil$ can cover the single $\gamma$-heavy vertex. This is
     witnessed by `Papers.arxiv_2602_18317.counterexample_delete_heavy_one_vertex`
     (`DeleteHeavy.lean`).

  Our repaired statement `Papers.arxiv_2602_18317.lemma_delete_heavy` adds the hypothesis
  `0 < vertexSetWeight w I` and uses the cardinality bound
  `heavyCoverBound n γ := if n ≤ 1 then 1 else Nat.ceil (γ⁻¹ * Real.log n)` (which coincides with
  $\lceil \gamma^{-1} \ln n \rceil$ for all $n \ge 2$). All downstream results (`claim_set_X`,
  `theorem_mwis`, `theorem_hyperfinite`, `theorem_pack`) hold unconditionally for all finite graphs
  and non-negative weight functions (including $n \le 1$ and $\mathsf{w}(I) = 0$, handled cleanly
  via $I' = \emptyset$).

- **Boundary and cyclic-arc length side conditions in Claims 4–6 (`HoleGeometry.lean`)**:
  In Section 3 of `main.tex`, Claims 4, 5, and 6 bound the arc of the shortest long hole $H$
  containing the cones of one or two vertices in BFS layers around $H$. Formalizing these
  statements standalone in `HoleGeometry.lean` requires making explicit both a $1 \le p$ layer
  hypothesis and hole-length lower bounds that prevent cyclic wrap-around along $H$:
  1. **Claim 4 (`clm:bounded_cones_length`, `main.tex:655-658`, `claim_bounded_cones_length`)**:
     Pairwise distance bounds along a cycle do not force a subset of cycle vertices to lie in a
     single short arc unless the cycle is sufficiently long relative to the distance bound.
     Accordingly, `claim_bounded_cones_length` adds the explicit side conditions $1 \le p$ and
     $5(p + q + \ell - 1) < |V(H)|$ (where $\ell = |V(P)|$ is the number of vertices of $P$), and
     aligns the non-adjacency assumption on $P$ with Claim 3 so that the inner vertices of $P$ are
     non-adjacent to $H$.
  2. **Claim 5 (`cor:small_cone`, `main.tex:668-670`, `claim_small_cone`)**:
     The literal statement asserts that for any $p$ and $v \in L_p$, the cone of $v$ is contained
     in a subpath of $H$ with at most $4p$ vertices. At $p = 0$, every vertex $v \in L_0 = V(H)$
     has cone $\{v\}$ of size $1 > 4 \cdot 0 = 0$. Accordingly, `claim_small_cone` adds $1 \le p$
     together with the cyclic-arc length condition $6p < |V(H)|$.
  3. **Claim 6 (`cor:small-cone-edge`, `main.tex:672-675`, `claim_small_cone_edge`)**:
     Similarly, at $p = 0$, two adjacent vertices $v_1, v_2 \in L_0 = V(H)$ have a $2$-vertex
     cone union $\{v_1, v_2\}$, exceeding $4 \cdot 0 + 1 = 1$. Accordingly,
     `claim_small_cone_edge` adds $1 \le p$ together with $6p + 3 < |V(H)|$.

  In the downstream proof of Claim 1 (`claim_set_X`, `BranchingFamily.lean`) and Theorem 1
  (`theorem_mwis`, `MWIS.lean`), short holes are handled directly by deleting $N_{G_0}[V(H)]$ and
  the remaining geometric regime satisfies these length and layer conditions without affecting the
  main theorems. (Claims 3, 7, and 8 in `HoleGeometry.lean` likewise make explicit the ambient
  Section 3 hypotheses—including $1 \le p$, $|V(H)| > 2t + 8$, and 3-vertex-arc attachment—and
  clarify the paper's $\tilde{G}$/$G'$ notation in Claim 8 to $G_2$.)

- **Small-graph regimes in Theorem 2 (`thm:pack`, `main.tex:365-373`) and Theorem 4
  (`thm:hyperfinite`, `main.tex:824-832`)**:
  `theorem_hyperfinite` slightly generalizes Theorem 4 by omitting the unused non-emptiness
  hypothesis on $\mathcal{H}$. In `theorem_pack`, `PackOutcome` distinguishes all three regimes of
  a hereditary $\mathsf{CMSO}_2$ sentence $\psi$ ($K_1 \models \psi$; $K_1 \not\models \psi$ and
  $K_0 \models \psi$; and $K_1 \not\models \psi$ and $K_0 \not\models \psi$, where no solution
  exists and `twPsiPackingQPTAS` returns `.noSolution`).
