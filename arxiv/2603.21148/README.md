# Fast Nearest Neighbor Search for $\ell_p$ Metrics (`arXiv:2603.21148v1`)

This directory contains a complete Lean 4 formalization of *Fast Nearest Neighbor Search for
$\ell_p$ Metrics* by Robert Krauthgamer and Nir Petruschka (`arXiv:2603.21148v1`).

All definitions, intermediate lemmas, base data structures, counterexamples, adjusted formulations,
claims, main theorem, and remarks are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two local discrepancies were identified in `arXiv:2603.21148v1`. Both are
repaired without affecting Theorem 1.2, Claim 4.4, or Remarks 1–2.

### 1. Range of $\beta$ in Sparse Neighborhood Covers (Theorem 4.2, `ANN.tex:60-64`)

- **Compiled statement (`ANN.tex:60-64`, `arXiv:2603.21148v1`)**: States that for any
  $n$-point metric space $\mathcal{M}$ and parameters $\beta > 1$ and $r > 0$, there exists a
  $(\beta, r)$-sparse cover of sparsity $O(n^{1 + 1/\beta})$.
- **Counterexample**: When $1 < \beta < 2$, no $(\beta, r)$-sparse cover exists for the 3-point
  metric space $X = \{0, r, 2r\} \subset \mathbb{R}$, because the closed ball $B(r, r) = X$ has
  diameter $2r > \beta r$, so no cluster of diameter at most $\beta r$ can contain $B(r, r)$.
  - Formalized disproof: `Papers.arxiv_2603_21148.not_exists_sparseCover_of_lt_two`
    (`Papers/arxiv_2603_21148/SparseCover.lean`)
  - Non-vacuity witness: `Papers.arxiv_2603_21148.sparseCover_counterexample_nonvacuous`
    (`Papers/arxiv_2603_21148/SparseCover.lean`)
- **Formalization**: For every integer $k \ge 1$ (giving diameter parameter $\beta = 4k - 2 \ge 2$)
  and $r > 0$, every finite nonempty pseudometric space admits a $(4k - 2, r)$-sparse cover of
  nonempty clusters with sparsity at most $2 k |X|^{1 + 1/k}$.
  - Formalized repair: `Papers.arxiv_2603_21148.exists_sparseCover_sharp`
    (`Papers/arxiv_2603_21148/SparseCover.lean`)
  - Downstream impact: Taking $k = \lceil \log_2 p \rceil \ge 2$ (or
    $k = \lceil (\log_2 p) / \delta \rceil$ in Remark 1) gives $\beta = 4k - 2 = O(\log p)$
    and preserves all asymptotic bounds in Claim 4.4, Theorem 1.2, and Remarks 1–2.

### 2. Mazur Map Scaling Radius in Claim 4.3 (`ANN.tex:101, 119-146`)

- **Compiled statement (`ANN.tex:101, 119-146`, `arXiv:2603.21148v1`)**: Scales the shifted Mazur
  map $M^y : \ell_p^d \to \ell_t^d$ by $\frac{p}{t} C_0^{p/t - 1}$ with
  $C_0 = 2 \beta c_{\mathrm{base}} r$, and applies Theorem 2.1 to both $x^* - y$ and
  $q - y$ to conclude $\|M^y(x^* - y) - M^y(q - y)\|_t \le r$ and
  $\|z_{\mathrm{out}} - q\|_p \le c_{\mathrm{new}} r$ where
  $c_{\mathrm{new}} = (p/t)^{t/p} c_t^{t/p} (4 \beta c_{\mathrm{base}})^{1 - t/p}$.
- **Counterexample**: Every cluster point $x \in S$ satisfies $\|x - y\|_p \le 2 \beta c_{\mathrm{base}} r = C_0$,
  but the shifted query $q - y$ only satisfies
  $\|q - y\|_p \le \|q - x^*\|_p + \|x^* - y\|_p \le (2 \beta c_{\mathrm{base}} + 1) r$, so
  $q - y$ need not lie in $B_{\ell_p}(0, C_0)$. In dimension $d = 1$ with $p = 4$, $t = 2$,
  $\beta = 2$, $c_{\mathrm{base}} = c_t = 1$, $X = \{0, 4r\}$, $y = 0$, $x^* = 4r$, and $q = 5r$,
  we have $\|q - x^*\|_p = r$ while $\|M^y(x^* - y) - M^y(q - y)\|_t = \frac{9}{8} r > r$.
  Consequently, $M^y(q - y)$ has no $r$-near neighbor in $M^y(S - y)$, and a valid deterministic
  $(1, r)$-ANN on $M^y(S - y)$ can return $M^y(0)$, giving
  $\|0 - q\|_p = 5r > 4r = c_{\mathrm{new}} r$.
  - Formalized disproof: `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_counterexample`
    (`Papers/arxiv_2603_21148/MazurStep.lean`)
  - Non-vacuity witness: `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_counterexample_nonvacuous`
    (`Papers/arxiv_2603_21148/MazurStep.lean`)
- **Formalization**: Enlarging the scaling radius from $2 \beta c_{\mathrm{base}} r$ to
  $C_0 = (2 \beta c_{\mathrm{base}} + 1) r$ ensures that both $x^* - y$ and $q - y$ lie in
  $B_{\ell_p}(0, C_0)$, so Theorem 2.1 applies cleanly and yields the repaired
  approximation factor
  $c_{\mathrm{new}} = (p/t)^{t/p} c_t^{t/p} (4 \beta c_{\mathrm{base}} + 2)^{1 - t/p}$.
  - Formalized repairs: `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_repaired` and
    `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_repaired_two_thirds`
    (`Papers/arxiv_2603_21148/MazurStep.lean`)
  - Downstream impact: Since $4 \beta c_{\mathrm{base}} + 2 \le 5 \beta c_{\mathrm{base}}$ for
    $\beta \ge 2$ and $c_{\mathrm{base}} \ge 1$, the inner recursion still contracts to
    $20 \beta c_t$ in $\lceil \log_2 \log_2 c_0 \rceil$ steps and all downstream claims
    (Claim 4.4, Theorem 1.2, Remarks 1–2) hold in full.

## Source & Attribution

- **Title**: *Fast Nearest Neighbor Search for $\ell_p$ Metrics*
- **Author(s)**: Robert Krauthgamer, Nir Petruschka
- **Copyright**: Copyright © 2026 Robert Krauthgamer and Nir Petruschka (from source
  `\Copyright{Robert Krauthgamer and Nir Petruschka}`)
- **Source**: https://arxiv.org/abs/2603.21148 (`arXiv:2603.21148v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Module Structure

- `Papers/arxiv_2603_21148.lean`: Top-level umbrella importing all modules below.
- `Papers/arxiv_2603_21148/Defs.lean`: $\ell_p^d$ space carrier `LpSpace p d` (via `PiLp`),
  approximate near neighbor definitions, sparse neighborhood covers, and finite probability
  amplification.
- `Papers/arxiv_2603_21148/MazurMap.lean`: Scaled Mazur map $M_{p,q}$ distortion bounds
  (Theorem 2.1) and factor-$2$ Hölder dimension/exponent reductions (`lp_log_dim_two_equiv`,
  `lp_small_dim_two_equiv`).
- `Papers/arxiv_2603_21148/SparseCover.lean`: Thorup–Zwick hierarchy sparse neighborhood cover
  construction (`exists_sparseCover_sharp`), $\beta < 2$ counterexample
  (`not_exists_sparseCover_of_lt_two`), and cluster-size $\alpha$-power charging
  (`sum_card_rpow_le_sparsity_mul`, `exists_sparseCover_general_shaving`).
- `Papers/arxiv_2603_21148/DataStructure.lean`: Concrete inductive data structure `ConcreteANN d`
  with balanced `KeyTree` lookup, structural `space`/`queryTime`/`preprocTime` accounting, and
  measurable randomized ANN probability API.
- `Papers/arxiv_2603_21148/GridBase.lean`: Shifted-grid $(3 d^2, r)$-ANN base data structure for
  $\ell_p^d$ ($p \ge 1$) with worst-case space $O(d n)$, query time $O(d \log n)$, and
  preprocessing time $O(d n \log n)$.
- `Papers/arxiv_2603_21148/JLBase.lean`: Johnson–Lindenstrauss plus lattice-ball $(2, r)$-ANN
  base data structure for $\ell_2^d$ using `ProbabilityTheory.jlGaussianMatrixMeasure`, achieving
  $\mathrm{poly}(d n)$ space/preprocessing (`jlSpaceExp = 123`) and $\mathrm{poly}(d \log n)$
  query time.
- `Papers/arxiv_2603_21148/MazurStep.lean`: Single-step Mazur-cover layer (`buildMazurLayer`),
  counterexample to the unshifted scaling radius (`claim_ANN_Mazur_Map_counterexample`), sharp
  amended Claim 4.3 (`claim_ANN_Mazur_Map_repaired`, `claim_ANN_Mazur_Map_repaired_two_thirds`),
  and inner approximation sequence `innerApproxSeq`.
- `Papers/arxiv_2603_21148/MazurChain.lean`: Multi-layer sequential Mazur-cover chain
  `buildMazurChain`, correctness and complexity bounds, and Section 3 overview recurrences
  (`bg19_approx_recurrence`, `kps25_single_level_approx`, `kps25_approx_space_recurrence`).
- `Papers/arxiv_2603_21148/OuterRecursion.lean`: Outer doubling recursion `buildOuter` over
  $\ell_{2^{i+1}}^d$, arbitrary-$p$ top-level builder `buildTopLp`, and Claim 4.4
  (`claim_Space_Analysis`).
- `Papers/arxiv_2603_21148/MainResults.lean`: Main Theorem 1.2 (`thm_ANN_for_lp`), Remark 1
  (`remark1_space_tradeoff`), Remark 2 (`remark2_general_norms_space_shaving`), and concrete
  non-vacuity witnesses.

## Source Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2603_21148.*`) |
| --- | --- | --- |
| Definition ($(c,r)$-ANN) | `intro.tex:15-31` | `IsDeterministicANN`, `IsRandomizedANN`, `IsMeasurableRandomizedANN` |
| Theorem 1.2 | `intro.tex:43-58`, `ANN.tex:69-293` | `thm_ANN_for_lp` |
| Theorem 2.1 | `preliminaries.tex:12-21` | `mazur_map_distortion`, `mazur_map_dist_bounds` |
| Section 3 Overviews (BG19, KPS25) | `Overviews.tex:6-46` | `bg19_approx_recurrence`, `kps25_single_level_approx`, `kps25_approx_space_recurrence` |
| Definition (Sparse Cover) | `ANN.tex:52-58` | `IsSparseCover`, `coverSparsity` |
| Theorem 4.2 | `ANN.tex:60-64` | `not_exists_sparseCover_of_lt_two`, `exists_sparseCover_sharp` |
| Claim 4.3 | `ANN.tex:101, 119-146` | `claim_ANN_Mazur_Map_counterexample`, `claim_ANN_Mazur_Map_repaired`, `claim_ANN_Mazur_Map_repaired_two_thirds` |
| Claim 4.4 | `ANN.tex:188-270` | `space_buildOuter_le`, `preprocTime_buildOuter_le`, `claim_Space_Analysis` |
| Remark 1 ($\delta$-tradeoff) | `ANN.tex:295-297` | `remark1_space_tradeoff` |
| Remark 2 | `ANN.tex:299-301` | `remark2_general_norms_space_shaving` |
