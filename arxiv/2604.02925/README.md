# Formalization of arXiv:2604.02925 — *On the Maximum Volume Solid Wrappable by a Given Sheet of Paper*

## Source & Attribution

- **Title**: *On the maximum volume solid wrappable by a given sheet of paper*
- **Author(s)**: R. Nandakumar
- **Source**: https://arxiv.org/abs/2604.02925v1
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

**Source Paper**: R. Nandakumar, *On the Maximum Volume Solid Wrappable by a Given Sheet of Paper*
(`arXiv:2604.02925v1`, `math.MG`, `math.CO`, submitted 2026-04-03, updated 2026-04-06;
`wrapping.tex`).  
**Umbrella Target**: `Papers.arxiv_2604_02925` (`Papers/arxiv_2604_02925.lean`).  
**Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only);
zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Scope

This formalization covers all definitions, explicit constructions, structural equivalences,
implications, and the resolution of Question 1 in `wrapping.tex`:

- **Proved results**:
  - Setup, bounded-interval path equivalence (`wrapsWith_iff_bounded_paths`), Euclidean isometry
    invariance, diameter enclosure (`WrapsWith.subset_closedBall_diam`), finiteness/positivity of
    `maxWrappableVolume` and `maxWrappableConvexVolume`, and scaled positive-radius ball wrapping for
    every valid planar sheet (`IsSheet.exists_closedBall_wrapped`).
  - The spherical exponential wrap `sphereExpMap` from the closed disk `diskPi` of radius $\pi$
    onto `frontier unitBall3` ($S^2$), with exact area $\pi^3 \in (31, 31.1)$, surface area
    $4\pi$, area ratio $\pi^2 / 4 \in (2.46, 2.47)$, pointwise boundary gluing, and failure of
    neatness (`not_isNeatWrap_sphereExpMap`).
  - The equivalence between the supremum and existential formulations of the main conjecture
    (`mainConjectureFor_iff_existential`) via the convex-solid denting lemma
    (`exists_nonConvex_dimple_of_convex`), together with the non-attainment implications
    (`mainConjectureFor_of_not_supremumAttained`,
    `mainConjectureExistentialFor_of_not_supremumAttained`) and specialization to convex sheets
    (`mainConjecture_implies_constrained`).
  - Affirmative resolution of Question 1 (`diskPiWrapsLargerNonConvex_true` and the
    pointwise boundary-glued strengthening `diskPiBoundaryGluedWrapsLargerNonConvex_true`) via an
    explicit dimpled axisymmetric barrel `nonConvexBarrel` of volume $> \frac{4}{3}\pi$.
  - Multi-layered wrapping (`IsLayeredWrap`), equivalence at $k = 1$, a $2$-layered wrapping
    witness (`isLayeredWrap_two_diskPi_halfBall`), and the obstruction showing `sphereExpMap` is
    not $2$-layered (`not_isLayeredWrap_two_sphereExpMap`).
- **Open conjectures and qualitative remarks**:
  - The main claim (`Papers.arxiv_2604_02925.MainConjecture`), its convex-sheet specialization
    (`Papers.arxiv_2604_02925.ConstrainedMainConjecture`), and the attainment question
    (`Papers.arxiv_2604_02925.AttainmentConjecture`) are open conjectures stated as `Prop`
    predicates.
  - Section 3's background literature discussion (Bleecker, Pak, Karasev) and Section 5's
    qualitative singularity question and general $2$-layered maximization question are omitted as
    non-theorem prose/open-ended inquiries.

## Highlights & Mathematical Formulation

- **Canonical Euclidean & Measure-Theoretic Carriers**: Planar sheets (`IsSheet`) and solids
  (`IsSolid`) live on `Set (EuclideanSpace ℝ (Fin 2))` and `Set (EuclideanSpace ℝ (Fin 3))` using
  ambient Lebesgue volume (`Measure.real`) and $2$-dimensional Euclidean Hausdorff measure
  (`μHE[2]`, via `TauCeti.euclideanHausdorffMeasure_sphere`).
- **Topological $1$-Lipschitz Wrapping**: `WrapsWith D B f` enforces `LipschitzOnWith 1 f D` and
  requires every continuous path $\gamma : [0, \infty) \to \mathbb{R}^3$ from $\partial B$ to
  infinity to intersect $f(D)$. Boundary gluing (`IsPointwiseBoundaryGlued`, `IsBoundaryGlued`),
  neat wraps (`IsNeatWrap`), and $k$-layered wraps (`IsLayeredWrap`) are modeled directly via
  topological, metric, and measure-theoretic conditions.
- **Explicit Piecewise-Linear Barrel Witnesses**: `BarrelGeometry.lean` and `QuestionOne.lean`
  construct the convex piecewise-linear barrel `convexBarrel` (volume
  $\frac{4078083}{3000000}\pi > \frac{4}{3}\pi$) and non-convex star-convex dimpled barrel
  `nonConvexBarrel` (volume $\ge \frac{4072083}{3000000}\pi > \frac{4}{3}\pi$) together with
  explicit piecewise-linear $1$-Lipschitz maps `convexBarrelMap` and `nonConvexBarrelMap` from
  `diskPi` onto their boundaries, collapsing $\partial(\mathrm{diskPi})$ to a single point.

## Module Architecture

| Module | Role & Source Coverage |
|:--- |:--- |
| `Defs.lean` | Sections 1, 2, and 5 (item 2): `IsSheet`, `IsSolid`, `WrapsWith`, `Wraps`, `IsPointwiseBoundaryGlued`, `IsBoundaryGlued`, `IsNeatWrap`, `IsLayeredWrap`, `maxWrappableVolume`, `maxWrappableConvexVolume`, bounded-path equivalence, diameter enclosure bound, and supremum bounds. |
| `SphereWrapping.lean` | Sections 3, 4, and 5 (item 2): `radialRevMap` $1$-Lipschitz criterion, `sphereExpMap` onto $S^2$ with area ratio $\approx 2.47$ and non-neatness, scaled ball wrapping and strict positivity of `maxWrappableVolume` for every sheet, and $2$-layered wrap witnesses (`doubleSphereExpMap`) vs. obstructions. |
| `Conjecture.lean` | Sections 2 and 5 (item 3): `MainConjecture`, `MainConjectureExistentialFor`, `ConstrainedMainConjecture`, `AttainmentConjecture`, the convex-solid denting lemma (`exists_nonConvex_dimple_of_convex`), the equivalence `mainConjectureFor_iff_existential`, and non-attainment implications. |
| `BarrelGeometry.lean` | Supporting geometry for Section 4 Question 1: piecewise-linear curve arc-length lemma (`plCoord_sq_diff_le`), Fubini slice integration (`volume_real_slice_closedBall`), and exact/bounded volumes for `convexBarrel` and `nonConvexBarrel`. |
| `QuestionOne.lean` | Section 4 Question 1 and statement discrepancy: explicit $1$-Lipschitz boundary-glued wraps of `convexBarrel` and `nonConvexBarrel` by `diskPi`, proof of `DiskPiWrapsLargerNonConvex` and `DiskPiBoundaryGluedWrapsLargerNonConvex`, and counterexample/repair theorems for lines 111–113 of `wrapping.tex`. |

## Formalization Notes

1. **Exact Source Location**: `wrapping.tex` (`arXiv:2604.02925v1`, submitted 2026-04-03, updated
   2026-04-06), Section 4 (*A key subquestion: wrapping a sphere with a disk*), lines 111–113
   (immediately following Question 1):
   > *"A positive answer to this subquestion would constitute the first concrete instance of the
   > main conjecture, for the specific case of a disk sheet."*

2. **Note**: In Section 2 (`lines 59–66`), the main conjecture for a given planar
   sheet $D$ states that no convex compact connected solid wrappable by $D$ attains the supremum
   `maxWrappableVolume D`, or equivalently that for *every* convex solid $B$ wrappable by $D$ there
   exists a non-convex solid $B'$ wrappable by $D$ with $\mathrm{Vol}(B') > \mathrm{Vol}(B)$.

   Question 1 (`lines 98–101`) asks only whether the disk $D = \overline{B}(0, \pi)$ wraps a
   non-convex solid of volume strictly greater than $\frac{4}{3}\pi = \mathrm{Vol}(B^3)$. A
   positive answer to Question 1 does not establish the main conjecture for $D = \overline{B}(0,
   \pi)$, because the unit ball $B^3$ does not maximize volume among convex solids wrappable by a
   disk of radius $\pi$.

3. **Machine-Checked Witnesses**: All declarations below live in
   `Papers/arxiv_2604_02925/QuestionOne.lean` on the canonical Euclidean carriers `diskPi` (verified
   to satisfy `IsSheet` via `isSheet_diskPi`), `unitBall3`, `convexBarrel`, and `nonConvexBarrel`:
   - `Papers.arxiv_2604_02925.exists_convex_wrappedBy_diskPi_volume_gt_unitBall` proves that
     `Papers.arxiv_2604_02925.convexBarrel` is a compact, connected, convex solid
     (`isSolid_convexBarrel`, `convex_convexBarrel`) wrappable by `diskPi` (`wraps_diskPi_convexBarrel`,
     and pointwise boundary-glued via `isPointwiseBoundaryGlued_convexBarrelMap`) whose volume is
     $\frac{4078083}{3000000}\pi > \frac{4}{3}\pi$ (`volume_real_convexBarrel_eq`,
     `volume_real_convexBarrel_gt`).
   - `Papers.arxiv_2604_02925.questionOne_witness_not_max_among_convex` further exhibits that the
     affirmative Question 1 witness `nonConvexBarrel` (which also admits a pointwise boundary-glued
     wrap of volume $> \frac{4}{3}\pi$) itself satisfies
     $\mathrm{Vol}(\mathrm{nonConvexBarrel}) < \mathrm{Vol}(\mathrm{convexBarrel})$. Thus a single
     non-convex solid surpassing the unit ball does not establish that no convex solid attains
     `maxWrappableVolume diskPi`.

4. **Amended Statements**:
   - **Specialization at the unit ball**:
     `Papers.arxiv_2604_02925.mainConjectureFor_diskPi_at_unitBall` formalizes what a positive
     answer to Question 1 directly proves—namely, the existential conclusion of the main conjecture
     for `diskPi` specialized to the single convex solid `B = unitBall3`.
   - **Sufficient condition for the disk-sheet conjecture**:
     `Papers.arxiv_2604_02925.mainConjectureFor_of_beats_convexSup` proves that for any valid sheet
     $D$ (and in particular `diskPi`), exhibiting a wrappable solid $B'$ with
     $\mathrm{Vol}(B') > \mathrm{maxWrappableConvexVolume}(D)$ (rather than merely
     $\mathrm{Vol}(B') > \frac{4}{3}\pi$) suffices to deduce `MainConjectureFor D`.
