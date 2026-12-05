# Formalization of `arXiv:2610.25451`

Lean 4 formalization of Philippe Mullhaupt's paper *An A--B--C Coordinate Encoding for Exact
Boundary-Cycle Extraction on Hexagonal Lattices* (`arXiv:2610.25451`).

## Source & Attribution

- **Title**: *An A-B-C Coordinate Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices*
- **Author(s)**: Philippe Mullhaupt
- **Copyright**: Copyright © 2026 Philippe Mullhaupt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25451 (`arXiv:2610.25451`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, theorems, propositions, lemmas, and corollaries are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using
canonical triangular/dual-hexagonal lattice and Jordan-domain types alongside `Mathlib` linear
algebra and graph theory.

Scope notes faithful to the source preprint (`arXiv:2610.25451`):
- The mathematical parity-extended coordinate formulas (`forwardABC`, `reverseABC`, `decodeABC`)
  hold on all of $\mathbb{Z}^2$; the literal C truncating integer division comparison
  (`forwardABCTdiv`, `reverseABCTdiv`) proves exact agreement for $y \ge -1$ and separation at
  $y = -2$, and Section 10 (`sec:implementation`) distinguishes the fixed-capacity C game routine's
  array bounds, sentinel values, and closure conventions as outside the mathematical claim (as
  explicitly stated by the paper).
- The combinatorial equivalence with cube-coordinate half-edge hashing (`prop:comparison`) is proved
  for all finite cell sets $R \subset \mathbb{Z}^2$; the manuscript's finite Python regression tests
  and timing diagnostics (504 sample sets, `app:verification`) are finite verification checks rather
  than additional theorems.

## Module & Section Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Coordinates, normalization & division (`eq:normalize`, `eq:forward`, `eq:reverse`, `app:formulas`) | `Coordinates.lean` | `AbcTriple`, `AbcClass`, `abcClassLinearEquivQuotient`, `normalizeABC`, `existsUnique_canonical_normalize`, `forwardABC`, `decodeABC`, `forwardReverseEquiv`, `forwardABCTdiv_eq_forwardABC_of_neg_one_le`, `forwardABCTdiv_ne_forwardABC_at_neg_two`, `reverseABCTdiv_normalizeABC_eq_decodeABC`, `decodeABC_abcShift`, `abcClassLinearEquivPlane` |
| Six records, 6-cycle, 12 neighbor identities & vertex incidence (`eq:aux`, `eq:records`, `lem:cellcycle`, `thm:neighbors`, `tab:even`, `tab:odd`, `app:vertices`, `app:neighbors`) | `RecordsAndNeighbors.lean` | `RoleTag`, `RoleVertex`, `EdgeRecord`, `edgeRecordSym2`, `cellAuxCoord`, `cellRecord`, `cellAuxCoord_even`, `cellAuxCoord_odd`, `cellRecord_even`, `cellRecord_odd`, `point_coords_nodup`, `tail_coords_nodup`, `cellCycleWalk_isCycle`, `neighborOffset`, `cellRecord_neighbor`, `cellRecord_unique_partner`, `incidentCellSides`, `incidentCells`, `card_incidentCells`, `card_incidentEdgeRecords` |
| Global role-qualified incidence isomorphism & role collapse (`thm:incidence`, Fig. 4) | `IncidenceCorrespondence.lean` | `staggeredToTriEquiv`, `staggeredAdj_iff_triangularAdj`, `cellHexEdge`, `abcBipartiteGraph`, `roleVertexToHexVertexEquiv`, `abcToHexGraphIso`, `abcBipartiteGraph_neighborSet_ncard`, `ncard_edgeRecord_cells_eq_two`, `voronoi_inter_eq_dualSeg`, `mem_cellRecordsFinset_iff_dualSeg_subset_voronoi`, `unqualifiedCellGraph_degree_self` |
| Pair cancellation, degree 0/2, cycle decomposition (`thm:cancel`, `thm:degree`, `thm:cycles`) | `BoundaryCycles.lean` | `cellRecordMultiset`, `boundaryRecords`, `mem_boundaryRecords_iff_ncard_cells_inter_eq_one`, `cellRecord_mem_boundaryRecords_iff_dualSeg_unique`, `boundaryGraph`, `boundaryGraph_degree_eq_xor_sum`, `boundaryGraph_degree_zero_or_two`, `boundaryRecordEquivBdryEdges`, `boundaryWalkFromDirEdge_isCycle`, `boundaryCycleDecomposition`, `existsUnique_cycle_mem_edgeSet`, `exists_disjoint_cycle_decomposition` |
| Indexed algorithm & linear complexity (`thm:algorithm`) | `IndexedExtraction.lean` | `toggleRecord`, `toggleCellRecords`, `indexedDictionaryStage`, `indexedDictionaryWithTrace`, `indexedDictionaryStage_eq_boundaryRecords`, `endpointIncidenceIndex`, `buildEndpointIndex`, `endpointIndexEntries_buildEndpointIndex`, `otherEndpoint`, `otherIncidentEdge_spec`, `stepBoundaryEdge`, `traceLoopWithTable`, `extractCyclesFromTable`, `runIndexedExtractionPipeline`, `runIndexedExtraction`, `runIndexedExtraction_partition`, `runIndexedExtraction_bijection_boundaryCycleDecomposition`, `indexedTotalOperations_le_linear`, `indexedPeakSpace_le_linear`, `extractIndexedCycles_terminates_and_exact` |
| Cube-coordinate half-edge comparison (`sec:comparison`, `eq:cubemap`, `eq:cubevertex`, `eq:cubehalf`, `eq:adjtable`, `prop:comparison`) | `CubeComparison.lean` | `staggeredToCubeTriple`, `staggeredToCubeEquiv`, `sort3`, `sort3_eq_iff`, `cubeCorner`, `cubePointAdj`, `cubeTailAdj`, `CubeHalfEdge`, `cubeHalfEdge`, `roleVertexToCubeCorner_injective`, `cubeHalfEdge_eq_roleVertex`, `cubeHalfEdge_eq_iff`, `cubeRecordsFinset`, `cubeRecordMultiset`, `cubeBoundaryRecords`, `cubeBoundaryRecords_eq_image_boundaryRecords`, `cubeHalfEdge_mem_cubeBoundaryRecords_iff`, `cubeBoundaryGraph`, `cubeBoundaryGraph_map_iff`, `exists_cube_disjoint_cycle_decomposition` |
| Primal components, Voronoi connectivity & hole-filling (`cor:holes`) | `HoleFilling.lean` | `selectedComponents`, `selectedComponentCount`, `voronoiUnion`, `isConnected_voronoiUnion_of_mem_selectedComponents`, `voronoiUnion_disjoint_of_mem_selectedComponents`, `natCard_connectedComponents_voronoiUnion_eq`, `fillHoles`, `isHexJordanDomain_fillHoles` |
| Bounded holes & Euler-type cycle count $m = c + h$ (`cor:holes`) | `TopologyAndHoles.lean` | `holeCells`, `holes`, `holeCount`, `holeVoronoiRegion`, `unboundedComplVoronoiRegion`, `natCard_bounded_connectedComponents_compl_voronoiUnion_eq`, `boundaryCycleCount_eq_components_add_holes`, `boundaryCycleCount_eq_voronoi_components_add_bounded_holes`, `isJordanCurve_hexCycleCurve_of_mem_bdryOrbitReps`, `pairwiseDisjoint_hexCycleCurve_bdryOrbitReps` |
