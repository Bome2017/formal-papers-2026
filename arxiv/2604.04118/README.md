# Heavy Tailed Homogeneous Structural Causal Models (`arXiv:2604.04118`)

## Formalization Notes

The following three statement discrepancies were identified while formalizing Vishal Routh and Shuyang Bai, *Heavy Tailed Homogeneous Structural Causal Models* (`main.tex`, `arXiv:2604.04118`). Each item is paired with a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2604_04118/ErrataCounterexamples.lean) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Inheritance of Coordinate Deletion Monotonicity Along a DAG

- **Source location**: Section 3.1, Definition  (Property 5, lines 173–177) and line 197.
- **Note**: Property 5 requires each local structural function $f_{\mathrm{pa}(i)}$ to satisfy coordinate deletion monotonicity ($f_{\mathrm{pa}(i)}(x) \ge f_{\mathrm{pa}(i)}(\sum_{j \in J} x_j \mathbf{e}_j)$ for every nonempty subset $J$), and line 197 states that each recursively composed ancestral aggregation map $F_{\mathrm{An}(i)}$ inherits Properties 1–5 from the local structural functions. Coordinate deletion monotonicity alone is not closed under composition along a directed acyclic graph.
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_deletionMono_not_preserved`): On the 3-node chain $0 \to 1 \to 2$ (`V = Fin 3`), define $f_{\mathrm{pa}(0)}(z) = z$ and, for $k \in \{1, 2\}$,
  $$f_{\mathrm{pa}(k)}(x, z) = \max(x, z) + \mathbf{1}_{x + z > 0}\,\frac{1000\,x^4 z^4}{(x + z)^7}.$$
  Each local structural function is non-negative, vanishes only at the origin, is continuous, is positively 1-homogeneous, and satisfies coordinate deletion monotonicity (`IsLocalStructuralFn`). However, for the composed map $F_{\mathrm{An}(2)}(\varepsilon_0, \varepsilon_1, \varepsilon_2) = f_{\mathrm{pa}(2)}(f_{\mathrm{pa}(1)}(\varepsilon_0, \varepsilon_1), \varepsilon_2)$ and subset $J = \{1, 2\}$,
  $$F_{\mathrm{An}(2)}(2, 1, 1) = 3 + \frac{81000}{16384} < 1 + \frac{1000}{128} = F_{\mathrm{An}(2)}(0, 1, 1).$$
- **Formalization resolution**: `HTHSCM` in [`Defs.lean`](Papers/arxiv_2604_04118/Defs.lean) includes coordinatewise monotonicity (`IsCoordMono`: $x \le y \implies f_{\mathrm{pa}(i)}(x) \le f_{\mathrm{pa}(i)}(y)$, which holds in all linear, max-linear, and $\ell_p$ examples of Section 3.2). Coordinatewise monotonicity is preserved under DAG composition (`ancestralAgg_coordMono`) and implies coordinate deletion monotonicity (`ancestralAgg_coordDeletionMono`).

### 2. Ancestral Impulse-Responses in the $\ell_p$ Model on Multi-Path DAGs

- **Source location**: Section 3.2, Example 3 ($\ell_p$ Model, lines 298 and 303–312).
- **Note**: For $f_{\mathrm{pa}(i)}(x_{\mathrm{pa}(i)}, z) = \|((c_{hi} x_h)_{h \in \mathrm{pa}(i)}, z)\|_p$ with $p \in (0, \infty)$ and $c_{hi} \ge 0$, the text states that the AIR entries $F_{hi}$ coincide with the linear SCM formula $\sum_{\pi \in \mathcal{P}_{hi}} \prod_{(u,v) \in \pi} c_{uv}$ for $h \in \mathrm{an}(i)$. Because $\ell_p$-aggregation combines parallel path contributions via $p$-norms rather than sums when $p \ne 1$, the exact AIR entry for $h \in \mathrm{an}(i)$ is
  $$F_{hi} = \left(\sum_{\pi \in \mathcal{P}_{hi}} \prod_{(u, v) \in \pi} c_{uv}^p\right)^{1/p}.$$
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_lp_air_ne_linear`): On the 4-node diamond DAG (`V = Fin 4`, edges $0 \to 1$, $0 \to 2$, $1 \to 3$, $2 \to 3$) with unit edge weights $c_{uv} = 1$ and $p = 2$, there are two directed paths from $0$ to $3$, yielding $F_{0,3} = \sqrt{2} \ne 2$.
- **Formalization resolution**: [`LpAndNonVacuity.lean`](Papers/arxiv_2604_04118/LpAndNonVacuity.lean) establishes the general identity $F_{hi}^p = \sum_{\pi \in \mathcal{P}_{hi}} \prod_{(u,v) \in \pi} c_{uv}^p$ (`ancestralAgg_lp_rpow_single`) as well as agreement with the linear formula when $p = 1$ (`ancestralAgg_lp_single_of_p_eq_one`) or when at most one directed path connects $h$ to $i$ (`ancestralAgg_lp_single_of_subsingleton_walk`).

### 3. Missing $\alpha$-th Power in the Recursive AIR Recovery Update

- **Source location**: Section 5, Algorithm  (line 441) and Proposition  (lines 480–483 and 492; cf. also Supplementary Material line 694).
- **Note**: Lemma  (line 361) establishes $\Gamma^*_{ij} = \sum_{h \in \mathrm{An}(i) \cap \mathrm{An}(j)} \widetilde{F}_{hi}^\alpha$. For $i \in \mathrm{De}(j)$, $\mathrm{An}(i) \cap \mathrm{An}(j) = \mathrm{An}(j) = \{j\} \cup \mathrm{an}(j)$, giving $\Gamma^*_{ij} = \widetilde{F}_{ji}^\alpha + \sum_{k \in \mathrm{an}(j)} \widetilde{F}_{ki}^\alpha$. Line 441 of Algorithm  (and lines 482, 492 in the proof of Proposition ) omits the exponent $\alpha$, writing $\widetilde{F}_{ji} \gets \Gamma^*_{ij} - \sum_{k \in \mathrm{an}(j)} \widetilde{F}_{ki}$ instead of
  $$\widetilde{F}_{ji} \gets \left(\Gamma^*_{ij} - \sum_{k \in \mathrm{an}(j)} \widetilde{F}_{ki}^\alpha\right)^{1/\alpha}.$$
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_alg_unpowered_update`): On the 2-node DAG $0 \to 1$ (`V = Fin 2`) with unit linear weight $c_{0,1} = 1$ and tail index $\alpha = 2$, $\widetilde{F}_{0,1} = 1/\sqrt{2}$ and $\Gamma^*_{1,0} = \widetilde{F}_{0,1}^2 = 1/2$ (with $\mathrm{an}(0) = \emptyset$), so the unpowered formula gives $1/2 - 0 = 1/2 \ne 1/\sqrt{2}$, whereas $(1/2 - 0)^{1/2} = 1/\sqrt{2}$.
- **Formalization resolution**: [`Identifiability.lean`](Papers/arxiv_2604_04118/Identifiability.lean) defines Algorithm  (`recoverStdAirFromCTC`) with the $\alpha$-powered update and proves exact recovery of $\widetilde{F}$ (`recoverStdAirFromCTC_stdCTCMatrix`).

## Source & Attribution

- **Title**: *Heavy Tailed Homogeneous Structural Causal Models*
- **Author(s)**: Vishal Routh, Shuyang Bai
- **Copyright**: Copyright © 2026 Vishal Routh, Shuyang Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04118 (`arXiv:2604.04118`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Vishal Routh and Shuyang Bai, *Heavy Tailed Homogeneous Structural Causal Models* (`arXiv:2604.04118`), covering Sections 2–4 and the Supplementary Material under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- All declarations reside inside `namespace Papers.arxiv_2604_04118` and are re-exported by [`Papers/arxiv_2604_04118.lean`](Papers/arxiv_2604_04118/).
- Core mathematical objects are built directly on canonical shared carriers: finite directed acyclic graphs `Digraph V` with `Digraph.IsAcyclic` and `TauCeti.ArrowWalk`, regular variation `Asymptotics.IsRegularlyVarying`, cumulative distribution functions `ProbabilityTheory.cdf`, i.i.d. samples `ProbabilityTheory.IsIIDSample`, and Pareto laws `ProbabilityTheory.paretoMeasure`.
- Three minor mathematical discrepancies in the preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2604_04118/ErrataCounterexamples.lean).

## Module Map & Source Correspondence

| Module | Main declarations | Source correspondence (`main.tex`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2604_04118/Defs.lean) | `pa`, `an`, `An`, `de`, `De`, `DirectedPath`, `IsRVPos`, `IsLocalStructuralFn`, `IsCoordMono`, `ancestralAgg`, `HTHSCM`, `HTHSCM.airMatrix`, `HTHSCM.stdAirMatrix`, `HTHSCM.stdCTC`, `HTHSCM.stdCTCMatrix` | Section 2, Definition , `\eqref{eq:anc agg}`, Definition , Definition , Definition  |
| [`Examples.lean`](Papers/arxiv_2604_04118/Examples.lean) | `linearLocalFn`, `isLocalStructuralFn_linearLocalFn`, `ancestralAgg_linear_single`, `maxLinearLocalFn`, `isLocalStructuralFn_maxLinearLocalFn`, `ancestralAgg_maxLinear_single` | Section 3.2 Example 1 (Linear SCM, `\eqref{eq:linear SCM AIR}`) and Example 2 (Max-Linear Model) |
| [`LpAndNonVacuity.lean`](Papers/arxiv_2604_04118/LpAndNonVacuity.lean) | `lpLocalFn`, `isLocalStructuralFn_lpLocalFn`, `ancestralAgg_lp_rpow_single`, `ancestralAgg_lp_single_of_p_eq_one`, `ancestralAgg_lp_single_of_subsingleton_walk`, `exists_nondegenerate_HTHSCM` | Section 3.2 Example 3 ($\ell_p$ Model, `\eqref{eq:htlp}`) and joint non-vacuity witness on i.i.d. Pareto noise |
| [`RegularVariationTail.lean`](Papers/arxiv_2604_04118/RegularVariationTail.lean) | `paretoTailMeasure`, `IsRVPos.tendsto_tail_Ioi_div`, `vagueTendsto_paretoTailMeasure_iff_isRVPos` | Supplementary Material Lemma  (univariate regular variation vague convergence) |
| [`MultivariateTail.lean`](Papers/arxiv_2604_04118/MultivariateTail.lean) | `iidAxisTailMeasure`, `vagueTendsto_iidAxisTailMeasure` | Supplementary Material Lemma  (i.i.d. product vague convergence onto coordinate axes) |
| [`HTHSCMTail.lean`](Papers/arxiv_2604_04118/HTHSCMTail.lean) | `HTHSCM.tendsto_tailRatio_eq_sum_airMatrix_rpow`, `HTHSCM.tendsto_maxTailRatio_eq_sum_airMatrix_rpow`, `HTHSCM.tendsto_excess_without_singleJump_div_eq_zero` | Supplementary Material Lemma  and Lemma  (single big jump asymptotics) |
| [`CausalTail.lean`](Papers/arxiv_2604_04118/CausalTail.lean) | `IsLocalStructuralFn.ge_mul_indicator`, `HTHSCM.stdCTC_eq_sum_stdAirMatrix_rpow`, `HTHSCM.stdCTC_eq_two_mul_origCTC_sub_one`, `HTHSCM.causal_cases_iff` | Remark `\eqref{eq:monotone imp}`, Lemma , Theorem , and Table `\ref{tab:causal_cases}` |
| [`Identifiability.lean`](Papers/arxiv_2604_04118/Identifiability.lean) | `recoverStdAirFromCTC`, `recoverStdAirFromCTC_apply`, `HTHSCM.an_eq_setOf_stdCTC_eq_one`, `HTHSCM.card_anFinset_eq_sum_stdCTC`, `HTHSCM.recoverStdAirFromCTC_stdCTCMatrix` | Section 5 Algorithm , Lemma , and Proposition  |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2604_04118/ErrataCounterexamples.lean) | `counterexample_deletionMono_not_preserved`, `counterexample_lp_air_ne_linear`, `counterexample_alg_unpowered_update` | Compiling counterexamples for the three source discrepancies documented in `## Formalization Notes` |
