# Formalization of `arxiv-2603.18755`

**Paper**: Germana Landi, Arianna Scaravelli, Maria Carla Tesi, and Claudia Testa, *Spreading of
pathological proteins through brain networks: a case study for Alzheimer's disease*
(`main_arxiv_2.tex`, `arXiv:2603.18755v1`).

**Umbrella module**: `Papers.arxiv_2603_18755` (`Papers/arxiv_2603_18755.lean`).  
**Namespace**: `Papers.arxiv_2603_18755`.

## Formalization Notes

Informal source: Germana Landi, Arianna Scaravelli, Maria Carla Tesi, and Claudia Testa,
*Spreading of pathological proteins through brain networks: a case study for Alzheimer's disease*,
staged at `main_arxiv_2.tex` (`arXiv:2603.18755v1`).

---

### Formalization notes

### Note 1: Graph Laplacian Sign Convention Mismatch (PSD vs. NSD Out-Laplacian)

1. **Exact source location**: `main_arxiv_2.tex` (`arXiv:2603.18755v1`),
   Section 2 Equations `\eqref{eq:u1}`–`\eqref{eq:u2}` (lines 180–186) vs. Equation `\eqref{eq:w}`
   (line 190) and Equation `\eqref{eq:diff}` (lines 206–209):
   > `\eqref{eq:u1}`–`\eqref{eq:u2}` (lines 180–186):
   > `$\epsilon \frac{d\mathbf{u}_i(t)}{dt} = -\gamma_i L_{A\beta} \mathbf{u}_i(t) + \dots$`
   > `\eqref{eq:w}` (line 190) & `\eqref{eq:diff}` (line 207):
   > `$\frac{d\mathbf{w}(t)}{dt} = +\gamma_3 K[\mathbf{w}] + \dots$`, `$K[\mathbf{w}] = L_\tau \mathbf{w}$`
   > (citing Grigor'yan \cite{grigor2018introduction} on line 209, vs. Shuman \cite{shuman2013emerging}
   > on line 220).
2. **Mathematical falsehood / counterexample**: Dissipative network diffusion requires a positive
   semidefinite (Shuman) Laplacian $L^{\mathrm{PSD}} = D - W$ in $-\gamma_i L \mathbf{u}_i$, or
   equivalently a negative semidefinite (Grigor'yan) Laplacian $L^{\mathrm{NSD}} = W - D = -(D - W)$
   in $+\gamma_3 L \mathbf{w}$. Using the same convention in both equations reverses the sign of one
   operator. Specifically, adopting the PSD out-Laplacian $D - W$ in $+\gamma_3 L_\tau \mathbf{w}$
   on the unit complete graph $K_2$ with nonnegative symmetric adjacency $W$:
   - violates the Metzler (essential nonnegativity) condition (`(D - W) 0 1 = -1 < 0`);
   - maps the nonnegative vector $(0, 1)^\top$ to a strictly negative coordinate
     `((D - W) *ᵥ ![0, 1]) 0 = -1 < 0`, and yields a strictly negative unit-time exponential
     entry `(exp (1 • (D - W)) *ᵥ ![0, 1]) 0 < 0`;
   - reverses dissipation (`⟪(D - W) ![1, -1], ![1, -1]⟫ = 4 > 0`); and
   - drives the unique solution of `\eqref{eq:w}` (`dw/dt = (D - W) w`, `γ₃ = 1`, `C_w = σ₄ = 0`,
     `s_w ≡ 0`, `w(0) = (0, 1)^\top`) to `w(t) = ((1 - e^{2t})/2, (1 + e^{2t})/2)^\top`, whose
     node-0 concentration is strictly negative (`w t 0 < 0`) for every `t > 0`.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2603_18755.erratum_shuman_psd_breaks_metzler_and_positivity`
     (`Papers/arxiv_2603_18755/GraphOperators.lean`)
   - `Papers.arxiv_2603_18755.erratum_shuman_psd_tau_negativity_on_k2`
     (`Papers/arxiv_2603_18755/Benchmarks.lean`)
4. **Amended formalization**: `Papers/arxiv_2603_18755/GraphOperators.lean` distinguishes both
   sign conventions cleanly via `Papers.arxiv_2603_18755.psdWeightedLaplacian` /
   `Papers.arxiv_2603_18755.psdLaplacianCLM` ($D - W$, used in $-\gamma_i L_{A\beta} \mathbf{u}_i$
   and `structuralLaplacianL` / `structuralLaplacianNL`) and
   `Papers.arxiv_2603_18755.nsdWeightedLaplacian` / `Papers.arxiv_2603_18755.nsdLaplacianCLM`
   ($W - D = -(D - W)$, used in $+\gamma_3 L_\tau \mathbf{w}$, `cumulativeDiffusionCLM`,
   `structuralDiffusionCLML`, and `structuralDiffusionCLMNL`), proving dissipativity, Metzler
   exponential positivity, and forward orthant invariance (`tau_nonneg_of_nsdLaplacian` in
   `SpreadingDynamics.lean`).

---

### Note 2: Missing Graph Adjacency Condition in Intrinsic Proximity Weight $w_{\textsc{p}}$

1. **Exact source location**: `main_arxiv_2.tex` (`arXiv:2603.18755v1`),
   Section 3 display for $w_{\textsc{p}}(i, j)$ (lines 270–276) vs. Section 1 (line 128) and
   Section 3 prose (lines 267–268):
   > Lines 128 & 267–268: "only if there already exists an edge connecting them, shorter than a
   > chosen threshold."
   > Display (lines 270–276):
   > `$w_{\textsc{p}}(i, j) = e^{-\ell_{ij}^2 / \delta_{\textsc{p}}}$` if `$\ell_{ij} \le R_{\textsc{p}}$`,
   > and `$0$` otherwise.
2. **Mathematical falsehood / counterexample**: The displayed formula for $w_{\textsc{p}}(i, j)$ omits
   the adjacency guard $(i, j) \in E(\mathcal{G})$. If $\ell : V \times V \to \mathbb{R}$ is any
   ambient or default zero function on pairs without an edge (for example, `ℓ ≡ 0` on the edgeless
   graph `(⊥ : SimpleGraph (Fin 2))`), then `literalProximityWeight` assigns weight
   `exp (-(0 ^ 2 / 150)) = 1` to every pair `(i, j)`—creating spurious self-loops and complete-graph
   edges between unconnected vertices—whereas the intrinsic proximity connectome $\mathcal{G}_{\textsc{p}}$
   should be a subgraph of $\mathcal{G}$ ($\mathcal{G}_{\textsc{p}} \le \mathcal{G}$) with zero
   weight outside $E(\mathcal{G}_{\textsc{p}})$.
3. **Compiling Lean counterexamples**: In `Papers/arxiv_2603_18755/WeightedConnectomes.lean`:
   - `Papers.arxiv_2603_18755.literalProximityWeight`
   - `Papers.arxiv_2603_18755.erratum_literalProximityWeight_edgeless_one`
4. **Amended formalization**: `Papers/arxiv_2603_18755/WeightedConnectomes.lean` defines the
   adjacency-guarded subgraph `Papers.arxiv_2603_18755.proximityGraph`
   (`G.Adj i j ∧ ℓ i j ≤ R_P ∧ ℓ j i ≤ R_P`, ensuring symmetry and `proximityGraph G ℓ R_P ≤ G`)
   and weight function `Papers.arxiv_2603_18755.proximityWeight`
   (`e^{-\ell_{ij}^2 / \delta_{\textsc{p}}}` when `(proximityGraph G ℓ R_P).Adj i j`, and `0`
   otherwise).

---

### Note 3: Eigenvector Matrix Sign Non-Uniqueness in Spectral Convolution `\eqref{eq:conv}`

1. **Exact source location**: `main_arxiv_2.tex` (`arXiv:2603.18755v1`),
   Section 2 Equation `\eqref{eq:conv}` (lines 212–216), Section 3 (lines 260, 309), and Section 5
   (lines 446–448):
   > Lines 212–216: "$K[\mathbf{w}] = U(\hat{\mathbf{k}}_\tau \odot \hat{\mathbf{w}})$,
   > $\hat{\mathbf{k}}_\tau = U^* \mathbf{k}_\tau$, $\hat{\mathbf{w}} = U^* \mathbf{w}$, where
   > $\mathbf{k}_\tau$ is a kernel defined on the chosen graph, $U$ is a matrix whose columns are
   > the eigenvectors of the graph Laplacian matrix..."
   > Lines 446–447: "This leads us to define two distinct Fourier transform operators:
   > $U_{\textsc{nl}}$ ... and $U_{\textsc{l}}$..."
2. **Mathematical falsehood / counterexample**: Unlike the spectral projectors of $L$ (which depend
   only on $L$ and a scalar spectral filter $g(\lambda)$), the vector-Hadamard convolution
   $K[\mathbf{w}] = U((U^* \mathbf{k}_\tau) \odot (U^* \mathbf{w}))$ with a fixed spatial kernel
   vector $\mathbf{k}_\tau$ is **not invariant** under choice of orthonormal eigenbasis $U$ for the
   same Laplacian $L$ (not even when all eigenvalues of $L$ are simple). Even on the two-vertex
   complete graph $K_2$ with simple Laplacian spectrum $\mu = (0, 2)$, negating the first column of
   the orthogonal eigenbasis matrix $U_{\mathrm{pos}}$ yields a valid orthogonal eigenbasis
   $U_{\mathrm{neg}} \in O(2)$ for the exact same PSD Laplacian and eigenvalues $\mu$, yet on
   $\mathbf{k} = \mathbf{w} = (1, 1)^\top$ one obtains
   $K_{U_{\mathrm{neg}}}[\mathbf{k}, \mathbf{w}] = -K_{U_{\mathrm{pos}}}[\mathbf{k}, \mathbf{w}]$
   with $K_{U_{\mathrm{pos}}}[\mathbf{k}, \mathbf{w}]_0 = 2/\sqrt{2} \neq -2/\sqrt{2} =
   K_{U_{\mathrm{neg}}}[\mathbf{k}, \mathbf{w}]_0$.
3. **Compiling Lean counterexample**: In `Papers/arxiv_2603_18755/GraphOperators.lean`:
   - `Papers.arxiv_2603_18755.erratum_graphConv_column_sign_ambiguity`
4. **Amended formalization**: `Papers/arxiv_2603_18755/GraphOperators.lean` parameterizes
   `graphFourier`, `graphInvFourier`, `graphConv`, and `graphConvCLM` explicitly by the chosen
   unitary eigenbasis `U : Matrix.unitaryGroup V ℝ`, defines the relation
   `IsLaplacianEigenbasis L U μ`, and fixes canonical realizations via
   `Papers.arxiv_2603_18755.standardLaplacianBasis` (`hL.eigenvectorUnitary`) along with
   `structuralFourierBasisL` and `structuralFourierBasisNL` in `Benchmarks.lean`.

---

### Note 4: Printed Table 1 AD $\tau$ Means Contradict `TLOS` and Tie $F = O$ in `TFOLS`

1. **Exact source location**: `main_arxiv_2.tex` (`arXiv:2603.18755v1`),
   Section 4 Table 1 (`\label{tab:signif}`, lines 358–377) vs. Subsection 5.2 (line 477):
   > Table 1 (`AD τ conc.`, lines 364–373):
   > Fusiform (Occipital) `1.6`, Inferior temporal (Temporal) `1.7`, Middle temporal (Temporal) `1.6`,
   > Lingual (Occipital) `1.4`, Lateral orbitofrontal (Limbic) `1.5`, Amygdala (Limbic) `1.4`,
   > Temporalpole (Temporal) `1.4`, Enthorinal (Limbic) `1.4`, Parsorbitalis (Frontal) `1.5`,
   > Lateraloccipital (Occipital) `1.5`.
   > Line 477: "we considered six ROIs (grouped into three networks) obtaining the clinical
   > deterioration pattern represented by the string TLOS since $w^{(*)}_T > w^{(*)}_L > w^{(*)}_O >
   > w^{(*)}_S$. In this work, with ten ROIs (grouped into four networks), the corresponding string
   > becomes TFOLS."
2. **Mathematical falsehood / counterexample**:
   - Computing the exact arithmetic means across the first six rows of Table 1 from the printed
     1-decimal AD $\tau$ concentrations gives:
     $$w^{(*)}_T = \frac{1.7 + 1.6}{2} = 1.65 = \frac{33}{20}, \qquad
       w^{(*)}_O = \frac{1.6 + 1.4}{2} = 1.50 = \frac{3}{2}, \qquad
       w^{(*)}_L = \frac{1.5 + 1.4}{2} = 1.45 = \frac{29}{20}.$$
     Hence on the printed values $w^{(*)}_T > w^{(*)}_O > w^{(*)}_L$ (yielding `TOLS`, not `TLOS`),
     directly refuting $w^{(*)}_L > w^{(*)}_O$.
   - Across all ten rows printed in Table 1, the exact network averages are
     $$w^{(*)}_T = \frac{1.7 + 1.6 + 1.4}{3} = \frac{47}{30}, \quad
       w^{(*)}_F = 1.5 = \frac{3}{2}, \quad
       w^{(*)}_O = \frac{1.6 + 1.4 + 1.5}{3} = 1.5 = \frac{3}{2}, \quad
       w^{(*)}_L = \frac{1.5 + 1.4 + 1.4}{3} = \frac{43}{30},$$
     so the frontal and occipital network averages tie ($w^{(*)}_F = w^{(*)}_O$), making
     `refPatternTFOLS` fail strict descent on the printed values.
   Both patterns `TLOS` and `TFOLS` become strictly descending once unobserved 1-decimal rounding
   ($< 0.05 = 1/20$ per ROI) in Table 1 is accounted for.
3. **Compiling Lean counterexamples and witnesses**: In `Papers/arxiv_2603_18755/ClinicalEvaluation.lean`:
   - `Papers.arxiv_2603_18755.erratum_sixROIs_ordering_refutes_TLOS`
   - `Papers.arxiv_2603_18755.sixROIs_isDescendingPattern_TOLS`
   - `Papers.arxiv_2603_18755.tenROIs_ordering_exact`,
     `Papers.arxiv_2603_18755.tenROIs_strict_F_gt_O_false`,
     `Papers.arxiv_2603_18755.tenSignificantROIs_not_isDescendingPattern_TFOLS`
   - `Papers.arxiv_2603_18755.exists_sixROIs_unrounded_witness_TLOS`
   - `Papers.arxiv_2603_18755.exists_tenROIs_unrounded_witness_TFOLS`
   - `Papers.arxiv_2603_18755.unrounded_witnesses_isDescendingPattern`
4. **Amended formalization**: `Papers/arxiv_2603_18755/ClinicalEvaluation.lean` records the exact
   printed Table 1 rationals in `tenSignificantROIs`, defines `refPatternTLOS` and
   `refPatternTFOLS` faithful to line 477, proves both the printed-value discrepancies and exact
   Tables 3–6 Hamming distances/complementarity against `refPatternTLOS` and `refPatternTFOLS`,
   and constructs explicit 1-decimal-consistent unrounded ROI witnesses realizing strict
   `IsDescendingPattern` for both patterns.

---

### Minor Source Typos & Notation Notes (Non-Blocking)

- **Shortest-path kernel reachability guard and minus-sign macro (`main_arxiv_2.tex:538–542`)**:
  Line 538 prints $k^{\textsc{sp}}_\tau(i) = \sum_{j \in \Gr_\textsc{l}} e^{\-\ell^{\textsc{sp}}_{ij} / \tilde{\delta}_\textsc{k}}$,
  using LaTeX `\-` instead of `-` and summing over all vertices $j \in \Gr_\textsc{l}$ instead of
  the admissible reachability set $\mathcal{M}(i)$ where $\ell^{\textsc{sp}}_{ij}$ is defined
  (contrasting with $d_i$ on line 324). `WeightedConnectomes.lean` sums over
  `reachableVertices G ℓ R_C i` with negative exponent `-(shortestAdmissibleDist G ℓ R_C i j / δtilde)`
  and proves that an unguarded sum over all vertices inflates the kernel by `|V| - |M(i)|`
  (`literalShortestPathKernel`, `erratum_literalShortestPathKernel_unreachable_inflation`,
  `erratum_literalShortestPathKernel_edgeless_inflation`).
- **Cumulative admissible-path threshold prose (`main_arxiv_2.tex:542` vs. `284, 290, 325`)**:
  Section 3 explicitly defines admissible paths by $\ell_{\textsc{l}}(p) \le R_{\textsc{c}}$
  (`at most R_c`, lines 284, 290, 325), whereas line 542 informally writes `"below the fixed
  threshold R_c"`. Matching lines 284, 290, and 325 consistently across both kernels,
  `admissiblePaths` filters by `p.1.weight ℓ ≤ R_C`.
- **Omitted fast $A\beta$ timescale $\varepsilon$ in Table 2 (`main_arxiv_2.tex:416–429`)**: Table 2 lists fixed values for $\gamma_1, \gamma_2, \alpha, C_{\mathbf{u}_1},
  U_{\mathbf{w}}, \sigma_1, \sigma_2, \sigma_3, \sigma_4$ and notes $\gamma_3, C_{\mathbf{w}}$ vary,
  omitting the positive numerical value used for $\varepsilon$ in `\eqref{eq:u1}`–`\eqref{eq:u3}`.
  `Benchmarks.lean` keeps `eps` explicitly parameterized in `stdSpreadingRates eps gamma3 cw`
  and proves all Table 2, steady-state, and `[0, 500]` benchmark results for every `0 < eps`.
- **Figure 1 caption and spelling typos (`main_arxiv_2.tex:253, 371, 400, 468`)**: Table 1
  line 371 and text line 400 spell `"Enthorinal"`/`"enthorinal"` for entorhinal; Figure 1 caption
  line 468 writes `"temporal, occipital, fusiform and limbic networks"` instead of `"frontal"`
  (whereas lines 459 and 476 name frontal, matching Table 1 and the `T, F, O, L` colorbar in
  `Figure_AIMS.png`); and line 253 writes `"lenght"` for `"length"`.

## Source & Attribution

- **Title**: *Spreading of pathological proteins through brain networks: a case study for Alzheimers disease*
- **Author(s)**: G. Landi, A. Scaravelli, M. C. Tesi, C. Testa
- **Copyright**: Copyright © 2026 G. Landi, A. Scaravelli, M. C. Tesi, C. Testa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18755 (`arXiv:2603.18755v1`); DOI: https://doi.org/10.3934/mbe.2026024; arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream `PaperLib` Prerequisites

- [`PaperLib.Combinatorics.WeightedGraph.Metric`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/WeightedGraph/Metric.lean)
  (`1,002` LOC) — Positive symmetric edge weights `SimpleGraph.IsPosEdgeWeight`, walk lengths
  `SimpleGraph.Walk.weight`, and intrinsic weighted graph distance `SimpleGraph.weightedDist`.
- [`PaperLib.Combinatorics.Digraph.WeightedLaplacian`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/WeightedLaplacian.lean)
  (`832` LOC) — Support digraphs, `Matrix.IsNonnegWeightMatrix`, `Matrix.IsWeightBalanced`,
  out-Laplacian `Matrix.outLaplacian`, constant-vector kernel `outLaplacian_mulVec_const`, and
  Dirichlet quadratic-form identities.
- [`PaperLib.LinearAlgebra.Matrix.Metzler`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/Metzler.lean)
  (`885` LOC) — `Matrix.IsEntrywiseNonneg`, `Matrix.IsMetzler`, scalar/diagonal shift invariance,
  and orthant invariance of `NormedSpace.exp (t • A)` (`isMetzler_iff_forall_exp_mulVec_nonneg`).
- [`PaperLib.Analysis.ODE.Compartmental`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/Compartmental.lean)
  (`910` LOC) — Canonical `ODE.nonnegOrthant`, `ODE.boxCube`, `ODE.clampCube`, inward-pointing
  orthant invariance (`ODE.mem_nonnegOrthant_of_inward`), and global Picard–Lindelöf
  existence/uniqueness on compact intervals (`ODE.existsUnique_sol_on_Icc_of_lipschitz`).

## Module Architecture

| Module | LOC | Mathematical Scope | Source Sections / Lines |
|---|---:|---|---|
| [`WeightedConnectomes.lean`](Papers/arxiv_2603_18755/WeightedConnectomes.lean) | 1,429 | Budapest vertex count (`N = 1015`), structural weights $w_{\textsc{nl}}, w_{\textsc{l}}$ & `SimpleGraph.IsPosEdgeWeight`, adjacency-guarded proximity connectome $\mathcal{G}_{\textsc{p}}$ & Note 2 counterexample, `SimpleGraph.Path`-based admissible paths $\mathcal{A}_{ij}$, cumulative connectome $\mathcal{G}_{\textsc{c}}$, connectivity $d_i$, cumulative kernel $k_\tau$, shortest-path kernel $k_\tau^{\textsc{sp}}$ & reachability guard, and concrete 3-node witness `path3Graph` | Sec. 1 (L128–137), Sec. 3 `\label{sect:connectome}` Eqs. `\eqref{eq:ws}`, `\eqref{eq:ws2}`, `\eqref{eq:kernel}` (L246–333), Sec. 5 (L446–447, L536–542) |
| [`GraphOperators.lean`](Papers/arxiv_2603_18755/GraphOperators.lean) | 915 | Shuman PSD vs. Grigor'yan NSD weighted out-Laplacians (`psdWeightedLaplacian` / `nsdWeightedLaplacian`, `psdLaplacianCLM` / `nsdLaplacianCLM`), Dirichlet quadratic forms, Metzler matrix exponential positivity, Note 1 $K_2$ counterexample, unitary graph Fourier transform & Plancherel/Parseval bounds, `IsLaplacianEigenbasis` & `standardLaplacianBasis`, operator commutation, and Note 3 eigenvector-sign counterexample | Sec. 2 `\eqref{eq:u1}`–`\eqref{eq:u2}`, `\eqref{eq:w}`, `\eqref{eq:diff}`, `\eqref{eq:conv}` (L180–220), Sec. 3 (L260, L309), Sec. 5 (L446–448) |
| [`ClinicalEvaluation.lean`](Papers/arxiv_2603_18755/ClinicalEvaluation.lean) | 1,082 | ADNI3 cohort metadata (261 subjects, 83 FreeSurfer ROIs, 4 unaffected sensorimotor baseline ROIs), exact Table 1 clinical `τ` records & `p`-value threshold split, exact 6-ROI and 10-ROI means & Note 4 refutation of `TLOS` + `< 1/20` unrounded witnesses, `IsDescendingPattern` characterization/uniqueness/affine invariance, permutation Hamming obstruction, and Tables 3–6 exact verification & complementarity | Sec. 4 Table 1 `\label{tab:signif}` (L347–378), Sec. 5.2 (L450–484), Sec. 5.3 & Sec. 6 Tables 3–6 (L485–607) |
| [`SpreadingDynamics.lean`](Papers/arxiv_2603_18755/SpreadingDynamics.lean) | 1,482 | Vector helpers (`constVec`, `posPartVec`, `entorhinalSource`), quadratic aggregation conservation identity, `SpreadingRates`, zero-sum Laplacian conservation, coupled ODE right-hand sides & fast-timescale equivalence, global existence, uniqueness, forward nonnegativity & $L^1$ $A\beta$ mass bounds on `[a, b]`, NSD $\tau$ nonnegativity, synergy threshold gating, parameter/source monotonicity, and $\ell^2$ convolution Grönwall bounds | Sec. 2 System `\eqref{eq:system}`, Equations `\eqref{eq:u1}`–`\eqref{eq:w}`, `\eqref{eq:diff}`, `\eqref{eq:conv}` (L175–220) |
| [`Benchmarks.lean`](Papers/arxiv_2603_18755/Benchmarks.lean) | 1,233 | Simulation horizon `[0, 500]`, parameterized Table 2 rates `stdSpreadingRates eps gamma3 cw` & positivity across Tables 3–6, connectome-instantiated `proximityLaplacianCLM`, `cumulativeDiffusionCLM`, `structuralLaplacian{L,NL}`, `structuralFourierBasis{L,NL}`, `cumulativeConvCLM`, `shortestPathConvCLM`, `path3TauOp` & norm bounds, IVT positive uniform $A\beta$ steady state above `U_w`, nontrivial coupled `[0, 500]` trajectories on `path3Graph` (diffusion and spectral convolution for any `U`), and Note 1 dynamical $K_2$ ODE counterexample | Sec. 3 (L259–333), Sec. 5.1 Table 2 `\label{tab:parametri}` (L398–448), Sec. 5.3 Tables 3–6 (L488–592) |
| [`../arxiv-2603.18755.lean`](Papers/arxiv_2603_18755/) | 184 | Umbrella module re-exporting all 5 paper modules | Full paper |
| **Total (`Papers/arxiv-2603.18755`)** | **6,325** | 5 core modules + umbrella (built over `3,629` LOC of upstream `PaperLib` modules) | Complete paper |

## Key Design Highlights

1. **Canonical shared carriers**: Connectomes use `Mathlib`'s `SimpleGraph V` and finite
   `SimpleGraph.Path u v` (eliminating infinite backtracking walks), operators act on finite
   `EuclideanSpace ℝ V` via `→L[ℝ]` and `Matrix.unitaryGroup V ℝ`, Hamming evaluation uses
   `Mathlib`'s `hammingDist`, and qualitative ODE well-posedness and invariance build directly on
   `PaperLib` `WeightedLaplacian`, `Metzler`, and `ODE.Compartmental`.
2. **Formalization notes 1–4 disproofs and adjusted formulations (`## Formalization Notes`)**: Documents, refutes via
   compiling standard-Lean-axioms counterexamples (`Papers.arxiv_2603_18755.erratum_shuman_psd_breaks_metzler_and_positivity`,
   `Papers.arxiv_2603_18755.erratum_shuman_psd_tau_negativity_on_k2`,
   `Papers.arxiv_2603_18755.erratum_literalProximityWeight_edgeless_one`,
   `Papers.arxiv_2603_18755.erratum_graphConv_column_sign_ambiguity`,
   `Papers.arxiv_2603_18755.erratum_sixROIs_ordering_refutes_TLOS`), and sharply repairs the
   Laplacian sign mismatch, proximity adjacency guard, spectral eigenbasis ambiguity, and Table 1
   clinical mean discrepancies.
3. **Intended-domain `[0, 500]` non-vacuity & ODE qualitative theorems**: Proves global existence,
   uniqueness, $L^1$ mass bounds, NSD orthant invariance, and synergy/source monotonicity for
   `\eqref{eq:system}` on arbitrary intervals (noting that the source paper integrates the system
   numerically via MATLAB R2021a `ode45`), constructs a strictly positive IVT uniform $A\beta$
   steady state above `U_w`, and instantiates nontrivial coupled `[0, 500]` trajectories on
   `path3Graph` across the Table 3–4 exact-match parameter regimes for every `0 < eps`.
