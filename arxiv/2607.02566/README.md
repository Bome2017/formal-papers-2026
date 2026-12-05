# Earth-Baseline VLBI Restores the Observability of a Lunar Surface Station in Joint Orbit-and-Clock Determination

Lean 4 formalization of the mathematical theory in **Chakshu Baweja**, *"Earth-baseline VLBI restores the observability of a lunar surface station in joint orbit-and-clock determination"*, `arXiv:2607.02566v1` (2026).

## Formalization Notes

Source paper: Chakshu Baweja, *"Earth-baseline VLBI restores the observability of a lunar surface station in joint orbit-and-clock determination"*, `arXiv:2607.02566v1` (2026).

None.

## Source & Attribution

- **Title**: *Earth-baseline VLBI restores the observability of a lunar surface station in joint orbit-and-clock determination*
- **Author(s)**: Chakshu Baweja
- **Copyright**: Copyright © 2026 Chakshu Baweja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02566 (`arXiv:2607.02566v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, Jacobian derivation, null-space identity, rigidity theorem, Cramér–Rao bound, far-field limit, datum-defect ladder theorem, and observation-count decomposition in Sections 2–4 of `arXiv:2607.02566v1` is formalized inside `namespace Papers.arxiv_2607_02566` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture hypotheses.

Empirical Monte-Carlo ensemble statistics (200-seed medians and interquartile ranges), numerical orbit-ephemeris plots (Figures 1–5 and Tables 1–3 numerical values), and software architecture details of the `kshana` Rust toolkit (Sections 5–8) are numerical simulation outputs rather than mathematical theorems; their underlying exact algebraic mechanisms (restore-vs-sharpen dichotomy, weight-degradation divergence at fixed observation count, selective pseudorange clock-position coupling, far-field $\Delta$-DOR limit, and the $6 \to 2 \to 0 = (3 \to 1 \to 0) + (3 \to 1 \to 0)$ starvation decomposition) are proved in full generality.

## Module Overview

| Module | Mathematical Content (`arXiv:2607.02566v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.02566/FisherInformation.lean` | Gaussian Fisher information $M = H^\top W H$ (Eq. (1)), rank-one outer-product additivity, null-space observability, linear Gauss–Markov / Cramér–Rao bound and weighted-least-squares attainment (§3.1, §3.5), Loewner sharpening (Table 2), and vanishing-weight divergence vs. continuity (§2.3, §4.2). | `fisherMatrix`, `fisherMatrix_eq_sum_rankOne`, `ker_fisherMatrix_eq_ker`, `IsObservableDir`, `IsBlockObservable`, `exists_linearUnbiased_iff_isObservableDir`, `crlb_le_variance_of_linearUnbiased`, `crlb_attained_by_weightedLeastSquares`, `crlb_sharpen_of_posSemidef_le`, `tendsto_crlb_append_weight_atTop`, `tendsto_crlb_append_weight_posDef` |
| `Papers/arxiv-2607.02566/InternalDatumDefect.lean` | Joint cluster state (`4(K+1)` parameters, §2.1), centroid and 6 rigid-body generators, exact Fréchet range Jacobian, **Theorem 1** (Internal datum defect: linear independence, $H_{\mathrm{int}} g_m = 0$, 6-D completeness $\ker M_{\mathrm{int}} = \mathrm{span}(g_1,\dots,g_6)$, global $O(3)$ congruence and continuous $SO(3)$ path completeness), clock-sync reduction (§3.2), and $K=3$ pseudorange clock-position coupling (§4.3). | `ClusterIdx`, `PosCoord`, `StateCoord`, `card_stateCoord`, `rigidGen`, `hasFDerivAt_pairDist`, `linearIndependent_rigidGen`, `internalRangeJacobian_mulVec_rigidGen`, `ker_internalRangeFisher_eq_span_rigidGen`, `finrank_ker_internalRangeFisher`, `rigidityGroup_complete_of_affineSpan_eq_top`, `continuous_rigidityPath_mem_SO3`, `ker_syncedJoint_purely_positional`, `sparse_three_sat_pseudorange_coupling` |
| `Papers/arxiv-2607.02566/EarthBaselineModel.lean` | Surface-station coordinate block embedding, Earth-to-satellite radiometric range Jacobian and Fréchet derivative, Earth-baseline geodetic VLBI delay observable and Fréchet Jacobian, and indirect-tie / full joint positional Fisher matrices (§2.1, §3.3). | `stationPosEmbed`, `earthSatRangeJacobian`, `hasFDerivAt_earthSatDist`, `indirectTieFisher`, `vlbiDelay`, `vlbiJacobian`, `hasFDerivAt_vlbiDelay`, `vlbiFisher`, `jointPositionalFisher` |
| `Papers/arxiv-2607.02566/EarthFrameTies.lean` | Indirect-tie satellite anchoring and look-direction kernel isomorphism (`3 - \mathrm{rank}(u)`), far-field $\Delta$-DOR delay and scaled baseline-gradient limits (§4.7), single-epoch plane-of-sky rank-2 ceiling (§3.3), and the restore-versus-sharpen CRLB design law (Table 2, §3.3). | `earthSatRangeJacobian_pins_satellites`, `kerIndirectTieEquiv`, `finrank_ker_indirectTieFisher`, `isBlockObservable_indirectTieFisher_iff`, `tendsto_vlbiDelay_farField`, `tendsto_scaled_vlbiGrad_planeOfSky`, `rank_farFieldVlbi_le_two`, `ker_farFieldVlbi_eq_span_los_of_three`, `vlbi_restores_sparse_station`, `vlbi_sharpens_rich_station` |
| `Papers/arxiv-2607.02566/DatumDefectLadder.lean` | Rigid-motion chord evaluation identity, Earth-station rigid stabilizer isomorphism, the **Three-Station Datum-Defect Ladder** ($n_E = 0 \mapsto 6$, $1 \mapsto 3$, $2 \mapsto 1$, $3 \mapsto 0$, Eq. (2)), and observation-count starvation decomposition ($6 \to 2 \to 0 = (3 \to 1 \to 0) + (3 \to 1 \to 0)$ at $K=3$ vs. non-starved $K \ge 6$, §2.2, §3.4, §4.5). | `earthRigidStabilizer`, `ker_jointPositionalFisher_equiv_earthRigidStabilizer`, `finrank_ker_joint_one_earth`, `finrank_ker_joint_two_earth`, `finrank_ker_joint_three_earth`, `posDef_and_isBlockObservable_joint_three_earth`, `sparse_default_counts`, `non_starved_iff_six_le_sat`, `sparse_three_sat_ladder_decomposition`, `sparse_fullState_nullity_lower_bounds` |
| `Papers/arxiv-2607.02566/ObservabilityWitnesses.lean` | Concrete non-degenerate 3-D lunar-cluster and Earth-station configurations jointly instantiating Theorem 1, the sparse polar restoration & weight-degradation divergence regime, the rich 6-satellite sharpening & 3-station ladder regime, and the far-field plane-of-sky rank-2 ceiling. | `earthTriad`, `polarSparseCluster`, `polar_sparse_restore_and_divergence_witness`, `richCluster6`, `rich_six_sat_complete_witness`, `farField_planeOfSky_witness` |
| `Papers/arxiv-2607.02566.lean` | Top-level umbrella module re-exporting all modules above. | — |
