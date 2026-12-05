# Circumventing the FLP Impossibility Result with Open Atomic Ethernet (`arXiv:2602.20444`)

Lean 4 (`v4.36.0`) formalization of Paul Borrill's *"Circumventing the FLP Impossibility Result
with Open Atomic Ethernet"* (`arXiv:2602.20444`). All definitions and theorems live inside
`namespace Papers.arxiv_2602_20444`, are exported through `Papers/arxiv_2602_20444.lean`, and are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry` and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Circumventing the FLP Impossibility Result with Open Atomic Ethernet*
- **Author(s)**: Paul Borrill
- **Copyright**: Copyright © 2026 Paul Borrill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20444 (`arXiv:2602.20444`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The source paper (`arXiv:2602.20444`) argues that the Fischer–Lynch–Paterson (FLP) impossibility
theorem is a theorem about the asynchronous system model rather than a physical law, and that Open
Atomic Ethernet (OAE) circumvents FLP by establishing a *bisynchronous* link-layer model built on
Shannon Slots (paired-register bilateral reconciliation with known bounded duration $\Delta$) and
bilateral swaps, paired at the fabric level with an octavalent mesh supporting per-node spanning
trees and local atomic fault healing.

This formalization establishes each mathematical component of that argument on canonical upstream
carriers from `Cslib`, `CslibFrontier`, and `Mathlib`:

1. **Upstream Impossibility and Solvability Benchmarks (`UpstreamFoundations.lean`):** 1:1 recalls
   of FLP impossibility (1985) and bivalency non-termination (`Cslib.Computability.Distributed.FLP`),
   Chandra–Toueg unreliable failure-detector consensus (`◇S`), Dwork–Lynch–Stockmeyer partial
   synchrony consensus (omission and Byzantine), Herlihy's Level-1 read/write register impossibility
   and Level-2 single-location `swapObj` bound (`CslibFrontier.Computability.Distributed.SharedMemory`),
   and hard partition-cut atomic-commit impossibility (`CslibFrontier.Computability.Distributed.AtomicCommit`).
2. **Memory-to-Memory Swap Consensus Number $\infty$ & Universality (`MemSwapHierarchy.lean`):**
   formalizes atomic two-location memory-to-memory swap (`memSwapBankObj`) as a
   `Cslib.Distributed.SharedMemory.ObjSpec`, proves it breaks Herlihy's Level-2 interference barrier
   (`not_isCommutingOrOverwriting_memSwapBankObj_fin`), constructs Herlihy's explicit wait-free
   $n$-process consensus protocol (`memSwapConsensusProtocol`) and proves
   `solvesWaitFreeConsensus_memSwap` for arbitrary finite process sets `P` and arbitrary value types
   `V`, and bridges to `Cslib.Distributed.SharedMemory.universalInvoke_linearizable_of_validSlotSchedule`.
3. **Halpern–Moses Common Knowledge, Two Generals, and Bisynchrony (`EpistemicBisynchrony.lean`):**
   formalizes multi-agent interpreted systems (`EpistemicSystem`), S5 knowledge axioms, the
   infinite-regress and fixed-point characterizations of common knowledge, Halpern–Moses
   asynchronous non-gain (`asynchronous_commonKnowledge_time_invariant`), the Two Generals
   impossibility over lossy links (`twoGenerals_no_commonKnowledge`), OAE Shannon Slot bisynchrony
   (`oaeShannonSlot_isBisynchronous`, `oaeShannonSlot_commonKnowledge_outcome`, zero ambiguous
   ownership `(M, M)` vs `(∅, ∅)`), strict separation of bisynchrony from synchrony
   (`exists_synchronous_not_bisynchronous`), and Alice–Bob Milner bisimilarity via
   `Cslib.LTS.Bisimilarity` (`oaeSwap_alice_bob_bisimilar`).
4. **Synchronous & Bisynchronous Deterministic Consensus and FLP Separation
   (`SynchronousConsensus.lean`):** constructs the deterministic synchronous crash-stop Min-FloodSet
   protocol (`floodSetProtocol`) and proves `floodSet_solvesSyncCrashConsensus` in exact bounded
   round $f + 1$ (with zero arbitrary timeouts), lifts it to clean OAE bisynchronous fabrics
   (`oae_bisynchronous_solves_consensus`), and synthesizes Section 5 in
   `circumventing_flp_model_separation`.
5. **Octavalent Mesh, Kirchhoff's Matrix-Tree Theorem, and Local Fault Healing
   (`OctavalentMesh.lean`):** defines the planar `n × n` octavalent mesh (`octavalentMesh`, interior
   degree 8) and toroidal `n × n` octavalent mesh (`octavalentTorus`, universal degree 8 for
   $n \ge 3$), invokes Kirchhoff's directed matrix-tree theorem from
   `CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree`
   (`octavalentMesh_kirchhoff_matrix_tree`), proves the explicit lower bound $3^{(n-1)^2}$ and
   super-exponential growth in $n$ (`octavalentMesh_spanningTrees_superexponential`), and proves
   single-cell local atomic link-failure healing for every root $r$ and every non-root cell $v \ne r$
   (`octavalentMesh_local_atomic_healing`).

## Module Map & Source Correspondence

| Source section / claim (`main.tex`) | Module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| §1 Theorem [FLP, 1985] (`main.tex:234–236`) | `UpstreamFoundations.lean` | `flp_impossibility_one`, `flp_impossibility` |
| §1 Bivalency non-terminating run (`main.tex:239`) | `UpstreamFoundations.lean` | `flp_bivalent_non_terminating` |
| §2 Chandra–Toueg failure detectors (`main.tex:260`) | `UpstreamFoundations.lean` | `chandra_toueg_consensus_iff` |
| §2 Dwork–Lynch–Stockmeyer partial synchrony (`main.tex:260`) | `UpstreamFoundations.lean` | `dls_omission_consensus_iff`, `dls_byzantine_consensus_iff` |
| §4.2 Herlihy Level-1 register impossibility (`main.tex:343`) | `UpstreamFoundations.lean` | `herlihy_register_impossibility`, `herlihy_register_consensus_iff` |
| §4.2 Single-location `swapObj` Level-2 bound (`main.tex:343, 393`) | `UpstreamFoundations.lean` | `herlihy_single_swap_impossibility_three` |
| §4.2 Memory-to-memory swap consensus number $\infty$ & universality (`main.tex:343, 393`) | `MemSwapHierarchy.lean` | `memSwapBankObj`, `solvesWaitFreeConsensus_memSwap`, `memSwap_consensus_number_infinite`, `not_isCommutingOrOverwriting_memSwapBankObj_fin`, `memSwap_drives_universal_construction` |
| §4.1 & §4.4 Halpern–Moses common knowledge (`main.tex:317, 372`) | `EpistemicBisynchrony.lean` | `EpistemicSystem.commonKnowledge_iff_forall_iterKnows`, `commonKnowledge_fixedPoint`, `commonKnowledge_induction`, `asynchronous_commonKnowledge_time_invariant` |
| §6 Two Generals impossibility (`main.tex:420, 424`) | `EpistemicBisynchrony.lean` | `twoGenerals_no_commonKnowledge` |
| §4.1 & §4.4 OAE Shannon Slots, bisynchrony & strict taxonomy (`main.tex:307–317, 355–383`) | `EpistemicBisynchrony.lean` | `oaeShannonSlot_isBisynchronous`, `oaeShannonSlot_commonKnowledge_outcome`, `oaeShannonSlot_no_ambiguous_ownership`, `bisynchronous_implies_synchronous`, `exists_synchronous_not_bisynchronous` |
| §4.4 Milner bisimulation symmetry (`main.tex:380`) | `EpistemicBisynchrony.lean` | `oaeSwap_bilateral_isBisimulation`, `oaeSwap_alice_bob_bisimilar` |
| §1, §4.3 & §5 Synchronous & OAE bisynchronous deterministic consensus (`main.tex:251, 258, 351–354, 386–414`) | `SynchronousConsensus.lean` | `floodSet_solvesSyncCrashConsensus`, `oae_bisynchronous_solves_consensus`, `circumventing_flp_model_separation` |
| §6 Hard partition-cut impossibility (`main.tex:422, 434`) | `UpstreamFoundations.lean` | `hard_partition_atomic_commit_impossible`, `hard_partition_cut_impossible_of_two_le` |
| §6 Octavalent mesh degree-8, Kirchhoff matrix-tree & super-exponential spanning trees (`main.tex:428–430`) | `OctavalentMesh.lean` | `octavalentMesh_interior_degree_eq_eight`, `octavalentTorus_degree_eq_eight`, `octavalentMesh_kirchhoff_matrix_tree`, `octavalentMesh_spanningTree_card_ge`, `octavalentMesh_spanningTrees_superexponential` |
| §6 Local atomic single-link spanning-tree healing (`main.tex:428, 432`) | `OctavalentMesh.lean` | `octavalentMesh_local_atomic_healing` |

## Formalization Notes

1. **Unbundled figure assets (`main.tex:301, 325, 367`):** The staged TeX directory
   `arXiv:2602.20444` contains `main.tex` without the three external PNG figures
   (`metcalfe-aloha.png`, `dual-diamond.png`, `spekkens-epi.png`). All formalized definitions and
   theorems are derived strictly from the compiled LaTeX text, capturing the bilateral register-pair
   reconciliation invariant `(M, M)` vs `(∅, ∅)` and symmetric endpoint views described in §§4.1–4.4
   (including `oaeSwap_alice_bob_bisimilar`) without conjecturing unstated Petri-net transition labels
   from missing raster graphics.
2. **Single-location swap vs. two-location memory-to-memory swap (`main.tex:343, 393`):**
   Section 4.2 (`main.tex:343`) specifically invokes Herlihy's *memory-to-memory swap* as having
   infinite consensus number, while Section 5 (`main.tex:393`) refers to bilateral swaps more
   briefly. In Herlihy's consensus hierarchy (1991), single-location register-to-memory `swap`
   (`Cslib.Distributed.SharedMemory.swapObj`) is overwriting and has consensus number at most `2`
   (recorded via `herlihy_single_swap_impossibility_three`), whereas two-location atomic
   memory-to-memory swap (`memSwapBankObj`) has consensus number `∞` (proved via
   `solvesWaitFreeConsensus_memSwap` and `memSwap_consensus_number_infinite`). Both results are
   included to make the distinction precise.
3. **Message-passing FLP vs. shared-memory read/write impossibility (`main.tex:393`):**
   At `main.tex:393`, the prose briefly describes FLP as proving impossibility with read/write
   operations. Formally, Fischer–Lynch–Paterson (1985) proves impossibility in the asynchronous
   message-passing model (`flp_impossibility`), whereas wait-free impossibility for atomic
   read/write shared registers is due to Loui–Abu-Amara (1987) and Herlihy (1991)
   (`herlihy_register_impossibility`). Both theorems are formalized and contrasted against
   synchronous/bisynchronous and memory-to-memory swap consensus in
   `circumventing_flp_model_separation`.
