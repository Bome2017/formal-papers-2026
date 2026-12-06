# The Asayama–Matsumoto Conjecture and a Refined Discrepancy Bound

Lean 4 formalization of **Alessio Basti and Tommaso Cremaschi**, *The Asayama–Matsumoto conjecture and a refined discrepancy bound*, `arXiv:2608.21585` (August 21, 2026).

## Source & Attribution

- **Title**: *The Asayama–Matsumoto conjecture and a refined discrepancy bound*
- **Author(s)**: Alessio Basti (Department of Engineering and Geology, "G. d'Annunzio" University of Chieti–Pescara, Italy) and Tommaso Cremaschi (School of Mathematics, Trinity College Dublin, Ireland)
- **Copyright**: Copyright © 2026 Alessio Basti, Tommaso Cremaschi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21585 (`arXiv:2608.21585`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of `CC BY 4.0`; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_21585.lean` and `Papers/arxiv_2608_21585/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every combinatorial definition, theorem, modulo-$6$ residue identity, parity and small-order ($3 \le n \le 9$) discrepancy identity, `{0, 2}` and `{1, 3}` dichotomy at $n \in \{10, 11, 12\}$, and explicit $3$-connected bound-attaining sphere triangulation construction in `arXiv:2608.21585`, including the Kawarabayashi–Yoneda–Yoneda Balanced Four-Color Theorem (`SimpleGraph.IsWagnerPlanar.hasBalancedFourColoring` and `SimpleGraph.IsWagnerPlanar.exists_balanced_coloring_four` in `PaperLib.Combinatorics.StructuralDecomposition.BalancedFourColor`).

Two external algorithmic and computational-census items in the source preprint are outside formal proof verification:

1. **RAM running-time complexity clauses (Section 2, Theorems 2.1 and 2.2)**: The $O(n \log n)$ RAM-model running-time clauses in Theorems 2.1 and 2.2—which invoke the external $O(n \log n)$ balanced $4$-coloring algorithm of Kawarabayashi, Yoneda, and Yoneda (2026, Corollary 17)—are not modeled on a machine-cost model. The combinatorial $2 + 2$ merging map (`Papers.arxiv_2608_21585.twoPlusTwoMerge`) and $3$-color subset-splitting construction (`Papers.arxiv_2608_21585.isTrianglePolychromatic_threeColorSplit`) used by the reductions are formalized explicitly.
2. **Exhaustive isomorphism-class census counts for $10 \le n \le 12$ (Section 3, Table 2)**: Section 3 reports a `plantri` / `discrepancy_census.py` computer enumeration of all $9{,}150$ non-isomorphic sphere triangulations for $4 \le n \le 12$ (counts $1, 1, 2, 5, 14, 50, 233, 1249, 7595$). Those isomorphism-class counts, the exact $231$-versus-$2$ and $7{,}579$-versus-$16$ distribution splits at $n = 10$ and $n = 12$, and the finite check of all $1{,}249$ triangulations at the first open order $n = 11$ (`Papers.arxiv_2608_21585.RefinedDiscrepancyModSixFiveAt 11`) are computational census items not re-run inside Lean. Instead, `SmallOrders.lean` and `Sharpness.lean` prove **universally** for all sphere triangulations (without finite graph enumeration) that $\mathrm{disc}(T) = 0$ for every triangulation of order $n \in \{4, 6, 8\}$, $\mathrm{disc}(T) = 1$ for every triangulation of order $n \in \{3, 5, 7, 9\}$, $\mathrm{disc}(T) \in \{0, 2\}$ for every triangulation of order $n \in \{10, 12\}$, and $\mathrm{disc}(T) \in \{1, 3\}$ for every triangulation of order $n = 11$ (with `= 1` equivalent to `RefinedDiscrepancyModSixFiveAt 11`), and construct explicit $3$-vertex-connected sphere triangulations attaining $\mathrm{disc}(T) = 2$ at $n = 10$ and $n = 12$ (as well as infinite families at $n = 6k + 4$ and $n = 6k$).

## Carriers & Core Definitions

All paper-level definitions and theorems reside in `namespace Papers.arxiv_2608_21585`. Plane (sphere) triangulations are formalized simultaneously on both canonical topological-combinatorial carriers, bridged bidirectionally in `PaperLib.Combinatorics.SurfaceEmbedding.PlanarRotation`:

| Paper concept | Lean carrier / declaration |
|:--- |:--- |
| Closed 2-cell sphere triangulation $T$ on $n$ vertices | `Φ : G.SurfaceEmbedding.{u, w}` with `Φ.genus = 0` and `∀ f : Φ.Face, Φ.sides f = 3` (which implies `Φ.IsOrientable` and `Φ.IsStrong`) |
| Combinatorial planar rotation triangulation | `P : G.PlanarRotation` with `G.Connected` and `P.IsTriangularRotation` |
| Genus-$0$ surface $\leftrightarrow$ planar rotation equivalence | `SimpleGraph.SurfaceEmbedding.toPlanarRotation`, `SimpleGraph.PlanarRotation.toSurfaceEmbedding` |
| Red–blue discrepancy $\bigl\lvert\lvert R \rvert - \lvert B \rvert\bigr\rvert$ | `Papers.arxiv_2608_21585.coloringDiscrepancy` |
| Polychromatic 2-coloring | `IsSurfacePolychromatic`, `IsRotationPolychromatic`, `IsTrianglePolychromatic` |
| Minimum discrepancy $\mathrm{disc}(T)$ | `surfaceDiscrepancy` (`ℕ`), `enatSurfaceDiscrepancy` (`ℕ∞`), `rotationDiscrepancy` (`ℕ`), `enatRotationDiscrepancy` (`ℕ∞`) |
| Universal bound $B(n) = n - 2\lceil n / 3 \rceil$ | `baselineBound` (with exact `ℤ` cast `baselineBound_cast_int_eq` for $n \ge 2$) |
| Refined bound $U(n) = n - 2\lceil (n + 2) / 3 \rceil$ | `refinedBound` (with exact `ℤ` cast `refinedBound_cast_int_eq` for $n \ge 6$) |
| Open $n \equiv 5 \pmod 6$ problem ($n \ge 11$) | `RefinedDiscrepancyModSixFiveAt`, `RefinedDiscrepancyModSixFiveConjecture` |

## Section-to-Module Mapping

| Paper section / item | Module | Key Lean declarations (in `Papers.arxiv_2608_21585`) |
|:--- |:--- |:--- |
| Prerequisite: Kawarabayashi–Yoneda–Yoneda Balanced Four-Color Theorem | `PaperLib.Combinatorics.StructuralDecomposition.BalancedFourColor` | `SimpleGraph.Coloring.IsStrictHalfBounded`, `SimpleGraph.HasBalancedFourColoring`, `SimpleGraph.IsWagnerPlanar.hasBalancedFourColoring`, `SimpleGraph.IsWagnerPlanar.exists_balanced_coloring_four` |
| Prerequisite: Genus-$0$ surface embeddings $\leftrightarrow$ planar rotations | `PaperLib.Combinatorics.SurfaceEmbedding.PlanarRotation` | `SimpleGraph.SurfaceEmbedding.toPlanarRotation`, `SimpleGraph.SurfaceEmbedding.isTriangularRotation_toPlanarRotation`, `SimpleGraph.PlanarRotation.toSurfaceEmbedding`, `SimpleGraph.PlanarRotation.sides_toSurfaceEmbedding_eq_three` |
| Section 1: Discrepancy and polychromaticity definitions | `Papers.arxiv_2608_21585.Defs` | `coloringDiscrepancy`, `IsRotationPolychromatic`, `IsSurfacePolychromatic`, `IsTrianglePolychromatic`, `rotationDiscrepancy`, `surfaceDiscrepancy`, `surfaceDiscrepancy_toPlanarRotation` |
| Section 1 & Section 2: Bounds, Table 1 modulo-$6$ identities, $2 + 2$ merge, $3$-color split | `Papers.arxiv_2608_21585.Bounds` | `baselineBound`, `refinedBound`, `baselineBound_le_floor_div_three`, `refinedBound_add_two_eq_baselineBound`, `refinedBound_eq_baselineBound_of_mod_three_eq_one`, `twoPlusTwoMerge`, `twoPlusTwoMerge_bounds`, `isTrianglePolychromatic_threeColorSplit`, `exists_polychromatic_coloring_of_colorable_three` |
| Section 2, Theorem 2.1 (`\label{thm:universal}`, Asayama–Matsumoto conjecture) | `Papers.arxiv_2608_21585.UniversalBound` | `rotationDiscrepancy_le_baselineBound`, `surfaceDiscrepancy_le_baselineBound`, `surfaceDiscrepancy_cast_int_le_universal`, `surfaceDiscrepancy_cast_le_div_three`, `wagnerPlanar_exists_polychromatic_le_baselineBound`, `exists_triangulation_attaining_universal_hypotheses` |
| Section 2, Theorem 2.2 (`\label{thm:refined}`, refined bound) | `Papers.arxiv_2608_21585.RefinedBound` | `exists_isTrianglePolychromatic_refinedBound_of_balanced_four`, `rotationDiscrepancy_le_refinedBound`, `surfaceDiscrepancy_le_refinedBound`, `surfaceDiscrepancy_cast_int_le_refined`, `exists_triangulation_attaining_refined_hypotheses` |
| Section 1 & Section 3: Open $n \equiv 5 \pmod 6$ class and threshold sharpness | `Papers.arxiv_2608_21585.ModSixFiveConjecture` | `RefinedDiscrepancyModSixFiveAt`, `RefinedDiscrepancyModSixFiveConjecture`, `forall_surfaceDiscrepancy_le_refinedBound_iff`, `forall_rotationDiscrepancy_le_refinedBound_iff`, `not_refinedDiscrepancyModSixFiveAt_five` |
| Section 3: Parity, exact values ($3 \le n \le 9$), $\{0, 2\}$ and $\{1, 3\}$ dichotomies | `Papers.arxiv_2608_21585.SmallOrders` | `surfaceDiscrepancy_mod_two_eq`, `surfaceDiscrepancy_eq_zero_of_card`, `surfaceDiscrepancy_eq_one_of_card`, `surfaceDiscrepancy_eq_zero_or_two_of_card`, `surfaceDiscrepancy_eq_one_or_three_of_eleven`, `forall_surfaceDiscrepancy_eleven_eq_one_iff` |
| Section 1 & Section 3: Stellar-subdivision gadgets and apex color-cap invariant | `Papers.arxiv_2608_21585.StellarGadgets` | `TripleBichromatic`, `DartBichromatic`, `IsPolychromaticAway`, `ApexGadgetInv`, `stellarGadget2_exists`, `stellarGadget3_exists` |
| Section 1 (line 66) & Section 3: Bound-attaining $3$-connected triangulations ($n = 10, 12, 6k + 4, 6k$) | `Papers.arxiv_2608_21585.Sharpness` | `exists_triangulation_ten_surfaceDiscrepancy_eq_two`, `exists_triangulation_twelve_surfaceDiscrepancy_eq_two`, `exists_triangulation_six_mul_add_four_surfaceDiscrepancy_eq`, `exists_triangulation_six_mul_surfaceDiscrepancy_eq` |
