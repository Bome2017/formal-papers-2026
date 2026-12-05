# Convex Approximation and the Hilbert Geometry (`arXiv:2607.28885`)

Lean 4 (`v4.36.0`) formalization of Ahmed Abdelkader and David M. Mount, *"Convex Approximation
and the Hilbert Geometry"* (`arXiv:2607.28885`). All declarations live under
`namespace Papers.arxiv_2607_28885`, exported via `Papers/arxiv_2607_28885.lean`,
and every proof is verified with zero `sorry`s strictly under standard Lean axioms.

All 14 compiled results of `main.tex` are formalized, including a
self-contained proof of Hilbert-ball volume growth (`VolumeEntropy.lean`), a constructive
Stage 1–3 APM preprocessing algorithm (`HalfspacePruner.lean`, `EllipsoidRounding.lean`,
`Construction.lean`), and concrete non-degenerate 2D and 1D polytope witnesses
(`Witnesses.lean`). For `d = 1`, `size_bound_false_dim_one` disproves the literal `O(1)` Delone
size bound (`1 / ε^((d-1)/2) = 1`) and is paired with sharp 1D counterparts
(`delone_size_bound_dim_one`, `apm_space_bound_dim_one`, `main_theorem_dim_one`); see
`## Formalization Notes` below. For preprocessing time in Theorem 1.1 (`main.thm`), `main_theorem`
proves the `O(n + (1 / ε)^(2 * d))` bound established by Lemma 4.5 (`apm-construction.lem`,
`O(n + 1 / ε^{O(d)})`); see `## Proof & Algorithmic Notes` below.

## Source & Attribution

- **Title**: *Convex Approximation and the Hilbert Geometry*
- **Author(s)**: Ahmed Abdelkader, David M. Mount
- **Copyright**: Copyright © 2026 Ahmed Abdelkader, David M. Mount (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28885 (`arXiv:2607.28885`); DOI: https://doi.org/10.1137/1.9781611977936.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Dimension `d ≥ 2` in Theorem 3.1 (`size-bound.thm`, `main.tex:741–745`) and Lemma 4.4 (`apm-space-bound.lem`, `main.tex:855–859`, `arXiv:2607.28885`):**
  The statements of Theorem 3.1 (`size-bound.thm`, `main.tex:741–745`) and Lemma 4.4
  (`apm-space-bound.lem`, `main.tex:855–859`) assert `|X_ε| = O(1 / ε^{(d - 1) / 2})` and
  storage `O(1 / ε^{(d - 1) / 2})` without an explicit restriction `d ≥ 2`. At `d = 1`, the
  exponent `(d - 1) / 2` vanishes (`(1 / ε)^0 = 1`), whereas any maximal Macbeath-based Delone set
  on a 1-canonical interval in `ℝ¹` has cardinality growing as `Ω(log (1 / ε))` as `ε → 0⁺`.
  - **Counterexample witness (standard Lean axioms):**
    `Papers.arxiv_2607_28885.size_bound_false_dim_one` (`Delone.lean`) proves that for every
    constant `C : ℝ`, there exist `ε ∈ (0, 1 / 2)` and a finite maximal Delone set `X` over the
    `1`-canonical body `unitIntervalBody1D = [-1/2, 1/2] ⊆ ℝ¹`
    (`unitIntervalBody1D_isCanonicalForm`, satisfying all standing hypotheses of the paper) with
    `C < (X.card : ℝ)`.
  - **Sharp repair and 1D counterparts:** `delone_size_bound` (`VolumeEntropy.lean`),
    `apm_space_bound` (`APMQuery.lean`), `apm_construction` (`Construction.lean`), and
    `main_theorem` (`MainTheorem.lean`) carry the sharp condition `2 ≤ d`. For `d = 1`,
    `delone_size_bound_dim_one` and `apm_space_bound_dim_one` prove the exact
    `O_γ(1 + log (1 / ε))` bounds for Macbeath-based Delone sets and APM graphs, and
    `main_theorem_dim_one` gives a linear-time `O(n)`-preprocessing, `O(1)`-space, `O(1)`-query
    exact membership structure via `extractInterval1D`.

## Proof & Algorithmic Notes

- **Self-contained Hilbert-ball volume growth (`VolumeEntropy.lean`):**
  Rather than axiomatizing Benoist–Hulin or Tholozan (`main.tex:750`), the formalization proves
  the full Hilbert-ball volume growth bound `hilbert_ball_volume_bound` (`O(e^{(d - 1) r})` for
  `d ≥ 2`) directly under standard Lean axioms via polar bodies, Rogers–Shephard, the
  John–Mahler volume lower bound, a projective Jacobian formula (`PolarVolume.lean`), and
  near-polarity volume bounds (`NearPolarity.lean`).
- **Post-erosion ray-shooting bound in Lemma 4.3 (`apm-query-time.lem`, `main.tex:837–849`):**
  The theorem statement `O(1 + log (1 / ε))` holds unconditionally for all `q ∈ ℝᵈ`. Because a
  covering ellipsoid centered in `K_ε` may protrude into `K \ K_ε`, a ray leaving `K_ε` at
  `q' ∈ ∂K_ε` can traverse more than one covering ellipsoid beyond `q'` (cf. the informal remark
  at `main.tex:847`). `APMQuery.lean` proves `apm_query_time_parametric` and `apm_query_time`
  rigorously by geodesic chaining (`macbeathRegion_subset_of_hilbertDist_le_nat`,
  `card_centers_in_hilbertBall_le`, `hilbertDist_post_vertex_le`), showing all post-`∂K_ε`
  vertices lie in a Hilbert ball of constant radius around `q'` and hence number `O_{d,γ}(1)`.
- **Preprocessing exponent in Theorem 1.1 (`main.thm`, `main.tex:490–494`) vs. Lemma 4.5 (`apm-construction.lem`, `main.tex:865–872`):**
  The introduction states preprocessing time `O(n + 1 / ε^d)` (`main.tex:492`), whereas Lemma 4.5
  (`main.tex:867`, followed by "This completes the proof of Theorem 1.1" at `main.tex:872`) states
  and proves `O(n + 1 / ε^{O(d)})` with an exponent constant independent of `ε` and `d`. Our
  constructive Stage 1–3 builder `constructAPM` (`Construction.lean`) achieves the explicit
  polynomial bound `O_{d,γ}(n + (1 / ε)^{2 d})` in both `apm_construction` and `main_theorem`.
- **Upstream library reuse (`Mathlib`, `TauCeti`, `CslibFrontier`):**
  - `TauCeti`: `TauCeti.exists_isMaxVolumeEllipsoid` (John's maximum-volume ellipsoid),
    `LinearMap.det_adjoint`, `LinearMap.det_one_add_comp_comm`,
    `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi` (polar integration).
  - `CslibFrontier`: `Matrix.ellipsoid` and its volume/membership API
    (`Matrix.mem_ellipsoid`, `Matrix.volume_ellipsoid`, `Matrix.volume_ellipsoid_sq_smul_one`,
    `Matrix.PosDef.sq_smul_one`), and the ellipsoid algorithm
    (`Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle`, `Cslib.Algorithms.Ellipsoid.run`,
    `Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset`) for Stage 3 intersection testing.

## Theorem Mapping (`main.tex`)

| Source item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_2607_28885` | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`main.thm`, L490–494) | `main_theorem` (`d ≥ 2`), `main_theorem_dim_one` (`d = 1`) | `MainTheorem.lean` |
| Lemma 2.1 (`erosion_gap.lem`, L553–557) | `erosion_gap` | `HilbertErosion.lean` |
| Lemma 2.2 (`hilbert-radius.lem`, L563–572) | `hilbert_radius` | `HilbertErosion.lean` |
| Lemma 2.3 (`macbeath-to-hilbert.lem`, L619–628) | `macbeath_to_hilbert` | `HilbertErosion.lean` |
| Corollary 2.1 (`macbeath-to-hilbert.cor`, L636–645) | `macbeath_ellipsoid_to_hilbert` | `JohnMacbeath.lean` |
| Lemma 3.1 (`exp-con.lem`, L687–692) | `expansion_containment` | `JohnMacbeath.lean` |
| Corollary 3.1 (`exp-con-ellipse.lem`, L698–702) | `expansion_containment_ellipsoid` | `JohnMacbeath.lean` |
| Lemma 3.2 (`packing-covering.lem`, L722–727) | `packing_covering`, `exists_maximalDeloneSet` | `Delone.lean` |
| Theorem 3.1 (`size-bound.thm`, L741–745) | `delone_size_bound` (`d ≥ 2`), `delone_size_bound_dim_one` (`d = 1`), `size_bound_false_dim_one` (1D disproof) | `VolumeEntropy.lean`, `Delone.lean` |
| Lemma 4.1 (`apm-overlap-bound.lem`, L788–792) | `apm_overlap_bound`, `apm_overlap_bound_approx` | `APMGraph.lean` |
| Lemma 4.2 (`apm-finger-search.lem`, L798–802) | `apm_finger_search`, `apm_finger_search_parametric` | `APMGraph.lean` |
| Lemma 4.3 (`apm-query-time.lem`, L837–841) | `apm_query_time`, `apm_query_time_parametric` | `APMQuery.lean` |
| Lemma 4.4 (`apm-space-bound.lem`, L855–859) | `apm_space_bound` (`d ≥ 2`), `apm_space_bound_dim_one` (`d = 1`) | `APMQuery.lean` |
| Lemma 4.5 (`apm-construction.lem`, L865–869) | `apm_construction`, `constructAPM` | `Construction.lean` |

## Concrete Non-Vacuity Witnesses

`Witnesses.lean` constructs the explicit `1/2`-canonical 2D square `quarterSquare = [-1/4, 1/4]²`
(`4` halfspaces, `ε = 1/8`) and 1D interval `quarterInterval = [-1/4, 1/4]` (`2` halfspaces),
jointly instantiating all main theorems on distinct interior and exterior query points:
`witness_delone_and_apm_quarterSquare`, `witness_apm_construction_quarterSquare`,
`witness_main_theorem_quarterSquare`, and `witness_main_theorem_dim_one_quarterInterval`.
