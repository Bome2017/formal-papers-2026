# Formalization of *Constructive Notes on Locally Convex Spaces* (`arXiv:2606.12746`)

Formalization in Lean 4 of all definitions and formalizable results from Sections 2–4 of Douglas S.
Bridges, *Constructive Notes on Locally Convex Spaces*.

## Formalization Notes

Formalization notes for Douglas S. Bridges, *Constructive Notes on Locally Convex Spaces*
(`locally_convex_spaces_110626.tex`, `arXiv:2606.12746`). Every
item below refers to the compiled TeX source before `\end{document}`, pairs a concrete
discrepancy with a compiling Lean counterexample on canonical separating locally convex spaces in
[ErrataCounterexamples.lean](Papers/arxiv_2606_12746/ErrataCounterexamples.lean), and points to the repaired declaration.

### 1. Locally convex topology defined via finite unions of open `F`-balls

- **Source location**: Section 2, `locally_convex_spaces_110626.tex` (lines 174–175).
- **Note**: The text defines the locally convex topology $\tau_X$ as consisting of *finite*
  unions of open $F$-balls, whereas a topology must be closed under arbitrary unions.
- **Counterexample**: In $(\mathbb{R}, |\cdot|)$, the open set
  $U = \bigcup_{n \in \mathbb{Z}} (2n, 2n + 1)$ is not a finite union of open $F$-balls
  (`Papers.arxiv_2606_12746.LocallyConvex.erratum_finiteUnion_not_open_topology`).
- **Formalization**: Model the topology via Mathlib's `WithSeminorms p` (arbitrary unions of finite
  intersections / open `F`-balls via `Papers.arxiv_2606_12746.LocallyConvex.mem_nhds_iff_openFBall`).

### 2. Boundedness quantified over $\exists F$ instead of $\forall F$

- **Source location**: Section 2, `locally_convex_spaces_110626.tex` (lines 182–184).
- **Note**: The definition states that $S \subset X$ is bounded if *there exists* a finitely
  enumerable $F \subset I$ (with $c > 0, r > 0$) such that $S \subset c B^F(r)$, rather than
  quantifying over *all* finitely enumerable $F \subset I$.
- **Counterexample**: On $\mathbb{R}^2$ with coordinate seminorms $p_0(x, y) = |x|$ and
  $p_1(x, y) = |y|$, the unbounded vertical axis $\{0\} \times \mathbb{R}$ satisfies the
  $\exists F$ condition at $F = \{0\}$, while failing von Neumann boundedness at $F = \{1\}$
  (`Papers.arxiv_2606_12746.LocallyConvex.erratum_existsF_bounded_counterexample`).
- **Formalization**: `Papers.arxiv_2606_12746.LocallyConvex.IsLCBounded` quantifies over all nonempty finite `F : Finset ι`,
  which coincides with Mathlib's `Bornology.IsVonNBounded`
  (`Papers.arxiv_2606_12746.LocallyConvex.isLCBounded_iff_isVonNBounded`).

### 3. Target seminorm sum written over $J$ instead of $G$

- **Source location**: Section 2, `locally_convex_spaces_110626.tex` (lines 228–229, 233, and
  Proposition 2, equation `(30a)` on line 283).
- **Note**: In the definitions of continuity and uniform continuity and in `(30a)`, the
  codomain sum is written $\sum_{j \in J} q_j(\cdot)$ over the entire index set $J$ instead of
  $\sum_{j \in G} q_j(\cdot)$ over the chosen finitely enumerable subset $G \subset J$.
- **Counterexample**: On $\mathbb{R}^{\mathbb{N}}$ with coordinate seminorms $p_j(x) = |x_j|$,
  the identity map is continuous, yet $\sum_{j \in \mathbb{N}} p_j(\mathrm{id}(x))$ fails to be
  summable at $x = (1, 1, \dots)$ (`Papers.arxiv_2606_12746.LocallyConvex.erratum_sum_over_all_J_not_summable`).
- **Formalization**: `Papers.arxiv_2606_12746.LocallyConvex.IsContinuousWithinAt`,
  `Papers.arxiv_2606_12746.LocallyConvex.IsUniformlyContinuousOn`, and
  `Papers.arxiv_2606_12746.LocallyConvex.linearMap_continuous_tfae` sum over the finite subset `G`.

### 4. Typographical image set $f(X)$ instead of $f(S)$ in Proposition 6

- **Source location**: Section 3, Proposition 6, `locally_convex_spaces_110626.tex`
  (line 532).
- **Note**: The proposition statement writes that $f(X)$ is totally bounded in $Y$ even
  though $f$ is only defined and uniformly continuous on a totally bounded subset $S \subset X$
  (the proof on line 544 establishes total boundedness of $f(S)$).
- **Counterexample**: For $S = [0, 1] \subset \mathbb{R}$ and $f = \mathrm{id} : \mathbb{R} \to \mathbb{R}$,
  $S$ is totally bounded and $f$ is uniformly continuous on $S$, yet $f(\mathbb{R}) = \mathbb{R}$
  is not totally bounded (`Papers.arxiv_2606_12746.LocallyConvex.erratum_jan20p2_image_univ_not_totallyBounded`).
- **Formalization**: `Papers.arxiv_2606_12746.LocallyConvex.IsLCTotallyBounded.image_isUniformlyContinuousOn` concludes
  `IsLCTotallyBounded q (f '' S)`.

### 5. Closedness ambient space and closure operator in Proposition 11

- **Source location**: Section 3, Proposition 11, `locally_convex_spaces_110626.tex`
  (statement line 642 and proof line 691).
- **Note**:
  1. Line 642 asks for a subset $K \subset S$ that is closed in $X$ (in the sense of Section 2)
     satisfying $S \cap B^F(x_0, r) \subset K$, without assuming $S$ is closed in $X$.
  2. Proof line 691 defines $K$ as the ambient $\tau_X$-closure of $\bigcup_{n=1}^\infty S_n$ in
     $X$ rather than the $F$-ball closure intersected with $S$. When $S_n$ are only
     $(F, 2^{-n}r)$-approximations, the ambient closure need not cover $S \cap B^F(x_0, r)$
     (and need not remain inside $S$ unless $S$ is closed).
- **Counterexamples**:
  1. Statement: in $\mathbb{R}$, for $S = (0, 1)$, $x_0 = 1/2$, $r = 1/2$, any $K \subset S$
     with $S \cap B^F(x_0, r) \subset K$ equals $(0, 1)$, which is not closed in $\mathbb{R}$
     (`Papers.arxiv_2606_12746.LocallyConvex.erratum_p11_closed_in_ambient_false`).
  2. Proof: in $\mathbb{R}^2$ with coordinate seminorms, $S = [-1, 1]^2$, $F = \{0\}$,
     $x_0 = (0, 0)$, $r = 2$, taking $S_n \subset [-1, 1] \times \{0\}$ gives
     $\overline{\bigcup_n S_n} \subset [-1, 1] \times \{0\}$, omitting $(0, 1) \in S \cap B^F(x_0, r)$
     (`Papers.arxiv_2606_12746.LocallyConvex.erratum_p11_ambient_closure_counterexample`).
- **Formalization**: Taking $K = S \cap \mathrm{cl}_F(\bigcup_n S_n)$ yields $K \subset S$ closed in
  the subspace topology of $S$ (`Papers.arxiv_2606_12746.LocallyConvex.exists_closed_isFTotallyBounded_subset_between`),
  and closed in $X$ whenever `IsClosed S` (`Papers.arxiv_2606_12746.LocallyConvex.exists_isClosed_isFTotallyBounded_of_isClosed`).

### 6. Proof step $C > 0$ in Proposition 15

- **Source location**: Section 3, Proposition 15, `locally_convex_spaces_110626.tex`
  (line 872).
- **Note**: In the proof, after defining $C = \sup \{ |u(x)| : x \in K \}$, the text claims
  that $C$ is clearly positive because $u \neq 0$. This fails if $K \subset \ker u$, although the
  proposition's conclusion $K \cap \ker u$ is totally bounded still holds trivially since
  $K \cap \ker u = K$.
- **Counterexample**: In $\mathbb{R}^2$ with coordinate seminorms, $K = [-1, 1] \times \{0\}$ is
  balanced, convex, and totally bounded, and $u(x, y) = y$ is a nonzero continuous linear
  functional, yet $\sup_{z \in K} |u(z)| = 0$ (`Papers.arxiv_2606_12746.LocallyConvex.erratum_p22_sup_norm_not_pos`).
- **Formalization**: `Papers.arxiv_2606_12746.LocallyConvex.IsLCTotallyBounded.inter_ker` splits on $C = 0$ (where
  $K \cap \ker u = K$) vs. $0 < C$ (where the proof's construction applies).

## Source & Attribution

- **Title**: *Constructive Notes on Locally Convex Spaces*
- **Author**: Douglas S. Bridges
- **Copyright**: Copyright © 2026 Douglas S. Bridges (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2606.12746](https://arxiv.org/abs/2606.12746) (`arXiv:2606.12746`,
  2026-06-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization, and `README.md`
  are an AI-generated adaptation derived from the source preprint. Mathematical statements and
  proofs were translated into Lean 4 using Mathlib's locally convex, weak-dual, and Hilbert-space
  libraries, with statement repairs and clarifications recorded in
  `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

- **Scope**: Complete formalization of all definitions and formalizable theorems, propositions,
  lemmas, and corollaries in Sections 2–4 of `locally_convex_spaces_110626.tex`
  (Sections 1 and 5 are informal introduction/concluding remarks).
- **Classical vs. constructive context**: In Mathlib's classical type theory over Dedekind-complete
  `ℝ`, several Bishop-constructive existence statements (`IsLUB`/`IsGLB`) hold classically from
  boundedness and nonemptiness; in those cases (`Lemma l32`, `Proposition p33`, `Corollary jan20c2`,
  `Theorem t11`), we formalize both the paper's stated equivalences/existence assertions and the
  explicit quantitative formulas proved in the paper, and omit redundant classical nonvanishing or
  positivity hypotheses where the stronger general statement holds (`FAITHFUL` / `GENERALIZES`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2606.12746/Topology.lean` | Section 2 (topologies, canonical spaces, continuity, locatedness) | `openFBall`, `closedFBall`, `IsSeparating`, `fClosure`, `IsLCClosed`, `IsLCDense`, `IsLCSeparable`, `IsLCBounded`, `IsContinuousWithinAt`, `IsUniformlyContinuousOn`, `fDist`, `IsFLocated`, `IsLocatedOn`, `IsLocated`, `unitNormFamily`, `sotSeminormFamily`, `weakStarSeminormFamily`, `wotSeminormFamily`, `uniformContinuous_sum_seminorm_sub` (`jan22p2`), `linearMap_continuous_tfae` (`jan20p1`) |
| `Papers/arxiv-2606.12746/Normable.lean` | Section 2 (`F`-normability and `ker u` locatedness) | `scaleSet`, `fNorm`, `IsFNormed`, `IsNormed`, `ker_isFLocated_and_scaleSet_pos` (`l32`), `fNorm_eq_sSup_unitSphere` (`zz1`), `norm_le_fNorm_mul_sum`, `fNorm_eq_sInf_bounds`, `isFNormed_iff_isFLocated_ker` (`p33`), `fDist_ker_eq_norm_div_fNorm`, `fNorm_eq_inv_sInf_scaleSet` |
| `Papers/arxiv-2606.12746/TotalBounded.lean` | Section 3 (total boundedness and sublevel sets) | `IsFApprox`, `IsFTotallyBounded`, `IsLCTotallyBounded`, `isLCTotallyBounded_iff_totallyBounded`, `IsFBounded`, `fDiam`, `fBallClosure`, `IsFTotallyBounded.isFBounded` (`feb02p1`), `IsLCTotallyBounded.image_isUniformlyContinuousOn` (`jan20p2`), `IsLCTotallyBounded.image_linearMap` (`jan22c1`), `IsLCTotallyBounded.exists_isLUB_isGLB_of_isUniformlyContinuousOn` (`jan20c2`), `IsLCTotallyBounded.isLocated` (`jan22p1`), `IsLCTotallyBounded.of_subset_isLocatedOn` (`jan23p1`), `exists_closed_isFTotallyBounded_subset_between` (`p11`), `exists_fin_cover_fDiam_le` (`c11`), `countable_complement_isFTotallyBounded_sublevel` (`t11`), `countable_complement_isLCTotallyBounded_sublevel` (`c22`), `IsLCTotallyBounded.inter_ker` (`p22`) |
| `Papers/arxiv-2606.12746/Applications.lean` | Section 4 (completeness, unit balls, representation theorems) | `IsLCCauchySeq`, `LCTendsto`, `IsLCSeqCompleteOn`, `IsLCSeqComplete`, `opUnitBall`, `dualUnitBall`, `hilbertOpUnitBall`, `banachAlaoglu_dualUnitBall` (`jan30t1`), `weakStar_continuous_linearFunctional_eq_eval` (`jan30t2`), `wot_continuous_linearFunctional_rep` (`jan30t3`) |
| `Papers/arxiv-2606.12746/ErrataCounterexamples.lean` | Discrepancy witnesses and non-vacuity checks | `coordSeminormFamily`, `piSeminormFamily`, `erratum_*`, `separableSpace_l2Nat`, `l2Nat_banachAlaoglu_and_weakStar_eval_nonvacuous`, `l2Nat_wot_rep_nonvacuous`, `coordSpace_p33_nonvacuous`, `coordSpace_inter_ker_nonvacuous` |
| `Papers/arxiv-2606.12746.lean` | Root umbrella | Re-exports all five submodules |
