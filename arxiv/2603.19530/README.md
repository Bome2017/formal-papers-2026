# On Locational Marginal Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental Theorems

Lean 4 formalization of the mathematical theory in `arXiv:2603.19530v1`.

## Formalization Notes

All references below refer to the compiled LaTeX source `managment_science_paper.tex` of
`arXiv:2603.19530v1` (Luc Cote and Andy Sun, March 2026). Every note below is backed by a compiling
Lean 4 counterexample on concrete network or linear programming instances in
`Papers/arxiv_2603_19530/Examples.lean` together with the sharpened theorem proved in the main
development.

### 1. Line-Congestion Complementarity in the First Fundamental Theorems

- **Source locations (`arXiv:2603.19530v1`)**: Section 1.2, Theorem `\label{thm:lmp:sw}` item
  `\label{thm:lmp:fft}` (lines 134–137); Section 3.2, Theorem `\label{thm:fft}` (lines 422–477);
  Section 4, Theorem `\label{thm:stor-fft}` (lines 709–714, proof in Appendix B lines 1259–1295).
- **Note**: As stated, the sufficiency theorems require only that each generator (and
  storage resource, in the storage variant) solves its decentralized profit / carbon-profit
  problem against $(\hat{\mathrm{LMP}}, \hat{\mathrm{LME}})$ and that the resulting dispatch and
  induced flows are primal-feasible. In a network with a congested transmission line, however,
  generators at both ends can be indifferent at their nodal prices ($c_g = \hat{\pi}_g$ and
  $\sigma_g = \hat{\mathrm{LME}}_g$), allowing a feasible dispatch with strictly smaller flow on
  the congested line and strictly higher system cost or emissions. In the proof of
  `\label{thm:fft}` (lines 466 and 470), the incidence sum $\sum_{\ell=(i,j)} \Delta f_\ell
  (\hat{p}_{\pi,i} - \hat{p}_{\pi,j})$ has opposite sign to the written
  $\sum_{\ell=(i,j)} \Delta f_\ell (\hat{p}_{\pi,j} - \hat{p}_{\pi,i})$, so the congestion-slack
  contribution $\Delta f_\ell (\hat{p}^+_{\rho,\ell} + \hat{p}^-_{\rho,\ell})$ is nonnegative
  rather than nonpositive unless transmission flows satisfy complementary slackness with the
  supporting congestion multipliers.
- **Lean counterexamples**:
  - `Papers.arxiv_2603_19530.counterexample_lmp_fft_without_line_complementarity` (2-bus, 1-line
    congested network `twoBusNet` at load $(0, 150)$: candidate dispatch $(0, 150)$ with zero line
    flow is feasible and satisfies `GenLMPBestResp` for every generator yet has cost $150 > 50$).
  - `Papers.arxiv_2603_19530.counterexample_lme_fft_without_line_complementarity` (2-bus
    zero-cost network `twoBusZeroCostNet` at load $(0, 150)$: candidate dispatch $(0, 150)$ is
    globally DC-OPF cost-optimal with trivial economic congestion multipliers and satisfies
    `GenCarbonBestResp` for every generator, yet has emissions $150 > 50$).
  - `Papers.arxiv_2603_19530.counterexample_stor_fft_without_line_complementarity` (1-period
    storage lifting on `StorageGridNetwork`).
- **Amended statements**: `lmp_first_fundamental_theorem` (`DCOPF.lean`),
  `first_fundamental_theorem_lme` (`FundamentalTheorems.lean`), and
  `storage_first_fundamental_theorem_lme` (`StorageTheorems.lean`) add line-congestion
  complementary slackness with respect to the supporting dual multipliers $(\hat{\rho}^+,
  \hat{\rho}^-)$ and $(\hat{p}^+_\rho, \hat{p}^-_\rho)$ (reflecting transmission-operator
  congestion-rent maximization in competitive market clearing). When no line has nonzero
  congestion multipliers, the original hypotheses suffice verbatim
  (`first_fundamental_theorem_lme_uncongested`).

### 2. Non-Uniqueness of Combined Model Dual Solutions

- **Source locations (`arXiv:2603.19530v1`)**: Section 2.2.1, Corollary `\label{corr:unique}`
  (lines 273–275); Section 2.3, Theorem `\label{thm:LME}` (lines 313–319).
- **Note**: Both statements assume primal and dual solution uniqueness of the Combined
  Model. However, for any Combined-feasible primal-dual pair $(x, d)$ and any
  optimal Combined Model dual $p$, translating $p$ along the ray $p + \lambda (d, +1, x)$ for any
  $\lambda \le 0$ (shifting $p_o \mapsto p_o + \lambda$ while leaving $p_\pi + p_o \pi$ invariant)
  always yields another distinct optimal Combined Model dual solution. Consequently, literal
  uniqueness of the Combined Model dual vector $p$ never holds on any feasible instance.
- **Lean counterexample**: `Papers.arxiv_2603_19530.counterexample_combined_dual_never_unique`
  (general theorem for every feasible Combined Model instance) and
  `Papers.arxiv_2603_19530.twoBus_combinedDualOptimal_not_unique` (concrete witness on
  `twoBusNet`).
- **Amended statements**: `nodalEmissions_subdifferential_bounds`,
  `hasDerivAt_nodalEmissions_iff_unique_extendedLME`, `hasDerivAt_nodalEmissions_eq_extendedLME`,
  `classicalLME_eq_extendedLME_of_hasDerivAt`, and
  `hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf` (`SensitivityAndEquivalence.lean`)
  establish an intrinsic characterization on any interior demand point (`0 ∈ interior D_i`) where
  the optimal DC-OPF LMP $\pi_i$ is unique: the set of optimal extended LMEs equals the exact
  subdifferential $[f_i'(0^-), f_i'(0^+)]$, so $f_i$ is differentiable at $0$ with derivative
  $f_i'(0) = p_{\pi,i} + p_o \pi_i$ if and only if the ray-invariant value `extendedLME d p i` is
  unique across all optimal Combined Model duals (and unconditionally at nondegenerate PTDF bases).

### 3. Orientation of the PTDF System Matrix in the Ruiz et al. Formula (Section 2.1 & Section 2.3 Corollary)

- **Source locations (`arXiv:2603.19530v1`)**: Section 2.1, display equation (lines 204–212);
  Section 2.3, unlabelled Corollary (lines 323–335).
- **Note**: The matrix applied to the marginal-generator response vector is written as
  $[\vec{1} \mid \tilde{\Psi}^\top]^{-1} \begin{bmatrix} \vec{1} \\ \tilde{\psi}_i \end{bmatrix}$
  instead of $\begin{bmatrix} \mathbf{1}^\top \\ \tilde{\Psi} \end{bmatrix}^{-1}
  \begin{bmatrix} 1 \\ \tilde{\psi}_i \end{bmatrix}$. Because conservation of total power
  requires $\mathbf{1}^\top \Delta P^G_{\mathrm{marg}} = 1$ and constant flow on each tight line
  $\ell$ requires $\sum_{g} \Psi_{\ell, \mathrm{bus}(g)} \Delta P^G_g = \Psi_{\ell, i}$, the
  linear system matrix has rows $[\mathbf{1}^\top; \tilde{\Psi}]$ rather than its transpose.
- **Lean counterexample**: `Papers.arxiv_2603_19530.counterexample_ruiz_ptdf_transpose` (3-bus
  triangle network `threeBusTriangleNet` with unit susceptances and one congested line $(0, 2)$,
  where $\tilde{\Psi} = [\tfrac{2}{3}, 0]$: the transposed formula evaluates to $1$ at bus 1,
  whereas the true LME and the corrected PTDF formula both equal $\tfrac{1}{2}$).
- **Amended statements**: `dcopf_lmp_eq_ruiz_ptdf_formula`, `extendedLME_eq_ruiz_ptdf_formula`,
  `extendedLME_eq_ruiz_ptdf_inv`, and `hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf`
  (`SensitivityAndEquivalence.lean`), stated using `ruizMatrix`
  ($\begin{bmatrix} \mathbf{1}^\top \\ \tilde{\Psi} \end{bmatrix}$).

### 4. Dual Multiplier Sign in the Combined LP Dual (`\label{p:DCLP}` in Proof of `\label{s:CombinedEQ}`)

- **Source locations (`arXiv:2603.19530v1`)**: Appendix D, proof of Lemma `\label{s:CombinedEQ}`,
  display `\label{p:DCLP}` (lines 1513–1529).
- **Note**: For the inequality constraint $A^\top p \le c$ in `\label{p:CLP}` (line 1503),
  the dual variable $\pi_D$ in the maximization dual `\label{p:DCLP}` with objective
  $c^\top \pi_D + b^\top \pi_P$ and constraint $A \pi_D - b \pi_O = 0$ must satisfy $\pi_D \le 0$
  rather than $\pi_D \ge 0$ (line 1517). Under $\pi_D \ge 0$, weak duality fails and the dual
  objective can strictly exceed the primal optimum. Correspondingly, the constructive dual witness
  at a nondegenerate optimal basis takes $\pi_O = -M < 0$ sufficiently negative and
  $\pi_D = \pi_O x^* \le 0$ rather than $\pi_O = 1$ and $\pi_D = x^*$. The statement of Lemma
  `\label{s:CombinedEQ}` itself remains true as stated.
- **Lean counterexample**: `Papers.arxiv_2603_19530.counterexample_combined_lp_dual_sign`
  (concrete 1-row, 2-variable standard-form LP where a triple satisfying lines 1516–1518 with
  $\pi_D \ge 0$ achieves dual objective $2 > 0 = \hat{c}^\top x^*$).
- **Amended formulation and proof**: `LinearProgramming.IsCombinedLPDualFeasible`,
  `LinearProgramming.combinedLP_weak_duality`, and
  `LinearProgramming.exists_isCombinedLPDualOptimal_of_nondegenerateBasis`
  (`PaperLib/Optimization/LinearProgramming/TwoLevelLP.lean`), re-exported for the paper as
  `combinedLP_nondegenerate_basis_equivalence` (`SensitivityAndEquivalence.lean`).

### 5. Non-Differentiability Note on Lemma `\label{thm:freund}` (Section 2.2)

- **Source locations (`arXiv:2603.19530v1`)**: Section 2.2, Lemma `\label{thm:freund}`
  (lines 241–253).
- **Note**: As noted in the paper's footnote on line 239 and in Appendix C (line 1418),
  Freund's derivative formula $z'(\alpha) = -(p^*)^\top G x^*$ requires differentiability /
  nondegeneracy (or convergent optimal primal-dual selectors), which is left implicit in the
  statement of Lemma `\label{thm:freund}` ("for the optimal primal and dual solutions $x^*$ and
  $p^*$"). Without uniqueness or nondegeneracy, $z(\alpha)$ can exhibit a kink where two bases
  meet and fail to be differentiable.
- **Lean counterexample**: `Papers.arxiv_2603_19530.counterexample_freund_kink_not_differentiableAt`
  (in `Papers/arxiv_2603_19530/Examples.lean`, instantiating
  `LinearProgramming.exists_freund_kink_not_differentiableAt_fin2`), exhibiting a 2-variable LP
  whose optimal value has right derivative $-1$ and left derivative $0$ at $\alpha = 0$.
- **Amended statements**: `freund_lp_matrix_perturbation_deriv` and
  `freund_lp_matrix_perturbation_deriv_of_nondegenerateBasis` (`SensitivityAndEquivalence.lean`),
  building on `LinearProgramming.deriv_eq_neg_dotProduct_mulVec_of_hasDerivAt` and
  `LinearProgramming.hasDerivAt_perturbedLP_of_isNondegenerateOptimalBasis`.

### 6. Sign Conventions in the Appendix B Combined Storage Dual

- **Source locations (`arXiv:2603.19530v1`)**: Appendix B, display `\label{p:CDualOPFstorage}`
  (lines 1173–1198, specifically lines 1179 and 1183–1190) and proof of `\label{thm:stor-sft}`
  (lines 1327–1329).
- **Note**: In `\label{p:CDualOPFstorage}`, the strong-duality multiplier $p_o$ appears in
  the stationarity equation $-p_o c_g + p_{\pi,g,t} + p^+_{\gamma,g,t} + p^-_{\gamma,g,t} =
  \sigma_g$ (line 1179) together with upper/lower bounds $p_{f,\ell,t} \le p_o f^{\max}_\ell$,
  $p_{f,\ell,t} \ge -p_o f^{\max}_\ell$, $0 \le p_{E,s,t} \le p_o E^{\max}_s$, and
  $p^+_{PS}, p^-_{PS} \ge 0$ (lines 1183–1190). Under the sign $p_o \le 0$ required by the
  $\le 0$ strong-duality inequality in `\label{p:storageCOPF}` (line 1149, matching
  $\mathrm{LME}_{i,t} = p_{\pi,i,t} + p_o \pi_{i,t}$ in line 1205), the bounds
  $0 \le p_{E,s,t} \le p_o E^{\max}_s$ and $-p_o f^{\max}_\ell \le p_{f,\ell,t} \le p_o
  f^{\max}_\ell$ are infeasible whenever $p_o < 0$ and $E^{\max}_s, f^{\max}_\ell > 0$. Conversely,
  if $p_o > 0$ is allowed to satisfy lines 1183–1190, then line 1179 reverses the sign of $p_o c_g$
  and permits feasible dual solutions whose objective strictly exceeds the optimal primal
  emissions, violating LP weak duality. In addition, in the proof of `\label{thm:stor-sft}` (lines
  1327–1329), multiplying the primary LMP optimality inequality by $p_o \le 0$ reverses the
  inequality sign; the conclusion holds unconditionally because primary optimality gives exact
  equality on the $p_o \pi$ term.
- **Lean counterexample**: `Papers.arxiv_2603_19530.counterexample_storage_combined_dual_sign`
  (on `twoBusStorageNet 100` from Figure `\label{fig:2bus:stor}`: proves both infeasibility of
  $0 \le p_E \le p_o E^{\max}$ for every $p_o < 0$, and an explicit $p_o = 1$ solution satisfying
  lines 1179–1198 verbatim with dual objective $600 > 200 = E^*$).
- **Amended formulation and proof**: `StorageCombinedDualFeasible`, `storageCombined_weak_duality`,
  `storageCombined_complementary_slackness_iff` (`StorageModel.lean`),
  `storageCombined_strong_duality_of_primalOptimal` (`StorageDuality.lean`), and
  `storage_second_fundamental_theorem_lme` / `exists_storage_lme_supporting_dispatch`
  (`StorageTheorems.lean`), using the exact Lagrangian dual sign convention $p_o \le 0$,
  $p_o P^{\max}_{g,t} \le p_{PG,g,t} \le p_o P^{\min}_{g,t}$,
  $p_o f^{\max}_\ell \le p_{f,\ell,t} \le -p_o f^{\max}_\ell$,
  $p_o E^{\max}_s \le p_{E,s,t+1} \le 0$, and $p^+_{PS}, p^-_{PS} \le 0$.

## Source & Attribution

- **Title**: *On Locational Marginal Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental Theorems*
- **Author(s)**: Luc Cote, Andy Sun
- **Copyright**: Copyright © 2026 Luc Cote, Andy Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19530v1 (`arXiv:2603.19530v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and analytical worked examples in Sections 1–4 and Appendices B–D of `arXiv:2603.19530v1`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or conjectures:

- **Single-period DC-OPF and LMP welfare** (Sections 1.2 & 2.1): DC-OPF primal/dual formulations, exact duality gap, weak and strong LP duality, complementary slackness, and the LMP First and Second Fundamental Theorems.
- **Two-layered Combined Model and emissions regularity** (Section 2.2): strong-duality reformulation of lexicographic cost-then-emissions dispatch, exact Combined Model dual with strong duality and dual ray-shift invariance, and unconditional piecewise-affine continuity (`TauCeti.IsPiecewiseAffineOn`) of the nodal emissions function $f_i : D_i \to \mathbb{R}$.
- **Sensitivity analysis, LME characterization, and PTDF/basis equivalence** (Sections 2.2–2.3, Appendices C–D): convex matrix-perturbation envelope theorem, Freund LP perturbation sensitivity, Combined Model finite-difference sandwich inequalities, intrinsic subdifferential and LME derivative characterization $f_i'(0) = p_{\pi,i} + p_o \pi_i$, equivalence with the Ruiz et al. (2010) PTDF formula, standard-form Combined LP basis containment, and closedness of optimal basis intervals.
- **Fundamental Theorems of Two-Layered Mechanisms & Carbon Footprint Theorem** (Section 3): decentralized two-tiered generator carbon-profit problem, First and Second Fundamental Theorems of LME mechanisms, and exact carbon account additivity across loads, generators, and transmission lines.
- **Inter-temporal energy storage extension** (Section 4 & Appendix B): multi-period DC-OPF with positive-efficiency storage, Combined Storage Model and exact Lagrangian dual, LP strong duality and lexicographic equivalence, single-period and multi-period Storage Carbon Footprint Theorems, and First and Second Fundamental Theorems for storage and generation.
- **Analytical network examples and formalization notes** (Sections 2.2.1, 3.5, 4.1): formal verification of the 3-generator non-convex/non-concave emissions curve (`emission_function.tex`), the transmission-constrained and capacity-constrained two-bus networks (`twobus_transmission.tex`, `twobus_capacity.tex`), the two-period two-bus baseline and storage networks (`twobus_no_storage.tex`, `twobus_storage.tex`), and explicit counterexamples for all notes in `## Formalization Notes`.

**Out of scope**: Section 5 (ERCOT Case Study) presents empirical simulation experiments on a 385-node Texas grid dataset derived from external ERCOT/NOAA/EIA data and is not a formal mathematical theorem.

Several statements in `arXiv:2603.19530v1` require minor hypotheses or notation corrections (line-congestion complementarity in the First Fundamental Theorems, ray-invariant LME uniqueness rather than literal dual uniqueness in the Combined Model, the orientation of the Ruiz et al. PTDF system matrix, dual sign conventions in the Appendix B and Appendix D combined duals, and differentiability/nondegeneracy in Freund's lemma); see `## Formalization Notes` for precise details and compiling Lean counterexamples.

## Section-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.2 (`thm:lmp:sw`), Sec. 2.1 (`p:dcOPF`, `eq:dcopf:*`) | `Papers/arxiv_2603_19530/DCOPF.lean` | `GridNetwork`, `DCOPFOptimal`, `dcopf_strong_duality_of_primalOptimal`, `dcopf_cost_eq_dualObj_of_optimal`, `lmp_first_fundamental_theorem`, `lmp_second_fundamental_theorem` |
| Sec. 2.2 (`p:OPF`, `eq:cm:*`, `prop:contpiece`), Sec. 2.3–2.4 (`def:lme`, `def:extlme`, `eq:acc:*`) | `Papers/arxiv_2603_19530/CombinedModel.lean` | `CombinedOptimal`, `CombinedDualOptimal`, `combined_strong_duality_of_primalOptimal`, `combined_emissions_eq_dualObj_of_optimal`, `combinedDualOptimal_rayShift`, `extendedLME`, `shadowCarbonIntensity`, `nodalEmissions_piecewiseAffine_and_continuousOn` |
| Sec. 3 (`eq:gen-dec`, `thm:fft`, `thm:sft`, `thm:carbonfootprint`) | `Papers/arxiv_2603_19530/FundamentalTheorems.lean` | `GenCarbonBestResp`, `first_fundamental_theorem_lme`, `second_fundamental_theorem_lme`, `exists_lme_supporting_dispatch`, `carbon_footprint_theorem` |
| Sec. 2.2 (`thm:freund`, `corr:unique`), Sec. 2.3 (`thm:LME`, Ruiz Corollary), App. C (`thm:envelope`), App. D (`s:CombinedEQ`, `lma:basiscontain`, `lma:basisclosed`) | `Papers/arxiv_2603_19530/SensitivityAndEquivalence.lean` | `convex_matrix_perturbation_envelope`, `freund_lp_matrix_perturbation_deriv`, `nodalEmissions_subdifferential_bounds`, `hasDerivAt_nodalEmissions_iff_unique_extendedLME`, `hasDerivAt_nodalEmissions_eq_extendedLME`, `classicalLME_eq_extendedLME_of_hasDerivAt`, `IsPTDFMatrix`, `extendedLME_eq_ruiz_ptdf_inv`, `hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf`, `combinedLP_nondegenerate_basis_equivalence`, `combinedLP_basis_contains_primal_basis`, `combinedLP_basis_optimal_Icc_of_Ioo` |
| Sec. 4 (`p:dcOPFstorage`), App. B (`p:storageCOPF`, `p:CDualOPFstorage`) | `Papers/arxiv_2603_19530/StorageModel.lean` | `StorageGridNetwork`, `StorageCombinedOptimal`, `StorageCombinedDualOptimal`, `storageDCOPF_duality_gap_eq`, `storageCombined_complementary_slackness_iff`, `storageExtendedLME`, `storageSCI` |
| Sec. 4 & App. B (Storage LP Strong Duality & Lexicographic Equivalence) | `Papers/arxiv_2603_19530/StorageDuality.lean` | `storageDCOPF_strong_duality_of_primalOptimal`, `StorageLexDCOPFOptimal`, `exists_storageCombinedFeasible_iff_storageDCOPFOptimal`, `exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal`, `storageCombined_strong_duality_of_primalOptimal` |
| Sec. 4 (`eq:carbonfootprintstorage`, `thm:stor-fft`, `thm:stor-sft`), App. B Corollary | `Papers/arxiv_2603_19530/StorageTheorems.lean` | `storage_carbon_footprint_single_period`, `storage_carbon_footprint_theorem`, `storage_carbon_footprint_theorem_of_lexOptimal`, `StorageLMPBestResp`, `StorageCarbonBestResp`, `storage_second_fundamental_theorem_lme`, `exists_storage_lme_supporting_dispatch`, `storage_first_fundamental_theorem_lme` |
| Figs. `fig:emissionsfunc`, `fig:2bus:*` & Formalization notes Witnesses | `Papers/arxiv_2603_19530/Examples.lean` | `threeGen_nodalEmissions_not_convexOn`, `threeGen_nodalEmissions_not_concaveOn`, `twoBus_transmission_example`, `twoBus_capacity_example`, `twoBus_noStorage_example`, `twoBus_withStorage_example`, `counterexample_*` |
| Reusable Parametric LP & Two-Level LP Library | `PaperLib/Optimization/LinearProgramming/{ParametricSensitivity,TwoLevelLP}.lean` | `LinearProgramming.perturbedConvexKKT_diff_sandwich_of_lt`, `LinearProgramming.hasDerivAt_perturbedLP_of_isNondegenerateOptimalBasis`, `LinearProgramming.exists_isCombinedLPDualOptimal_of_nondegenerateBasis`, `LinearProgramming.exists_basis_subset_of_combinedStdMatrix_basis`, `LinearProgramming.isLexPrimalOptimal_basisPrimalVec_Icc_of_Ioo`, `LinearProgramming.twoLevelPolyhedral_isPiecewiseAffineOn_and_continuousOn` |
| Top-Level Export | `Papers/arxiv_2603_19530.lean` | Re-exports all eight paper modules |
