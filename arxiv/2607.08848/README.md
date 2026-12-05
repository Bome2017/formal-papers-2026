# An Explicit Higher-Order Dual Basis for a Multiplicatively Calderón Preconditioned Electric Field Integral Equation (`arXiv:2607.08848v1`)

Lean 4 formalization of Bernd Hofmann, Thomas F. Eibert, Francesco P. Andriulli, and Simon B. Adrian, *"An Explicit Higher-Order Dual Basis for a Multiplicatively Calderón Preconditioned Electric Field Integral Equation"*, `arXiv:2607.08848v1` (2026), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies listed below are verified against the compiled LaTeX source (`main.tex`, `arXiv:2607.08848v1`) and accompanied by machine-checked counterexamples and amended statements in `Papers/arxiv_2607_08848/`.

### 1. Maximum Internal Knot Multiplicity $p - 1$ at Lowest Degree $p = 1$ (Section III.A)

- **Source Location**: `main.tex`, Section III.A (*Primal Basis*), lines 265 and 277.
- **Note**: Section III.A states that the polynomial degrees satisfy $p_u \ge 1$ and $p_v \ge 1$ while requiring "a maximum multiplicity $p_u - 1$ for the internal knots" of the open knot vector $U$. For $p_u = 1$, $p_u - 1 = 0$, which prohibits any internal knots (allowing only the single-element Bézier mesh $N_u = 2$); whenever $N_u \ge 3$, an open unit knot vector of degree $1$ contains $N_u - 2 \ge 1$ internal knots of multiplicity $1 > p_u - 1 = 0$.
- **Lean Counterexample & Amended Formulation (`Papers/arxiv_2607_08848/PrimalBasis.lean` & `CalderonProperties.lean`)**:
  - `not_hasStrictInternalMultBound_of_isOpenUnitKnot_p_one` and `not_exists_openUnitKnot_p_one_of_strictInternalMult` prove that for every $N \ge 3$, no knot sequence simultaneously satisfies `IsOpenUnitKnot k 1 N` and `HasStrictInternalMultBound k 1 N` (internal multiplicity $\le p - 1$).
  - Standard $C^0$ continuity of degree-$p$ B-splines on $(0, 1)$ holds for all $p \ge 1$ under the sharp internal multiplicity bound $\le p$ (`IsOpenUnitKnot.card_internal_knot_le_deg` and `continuousAt_basis_of_card_le`).

### 2. Sign of the Greville-Matching Slope $\Delta_{p_u}$, Singular Case $N_u = 2p_u - 1$, and Continuity Domain of $\mu_a$ (Section III.C)

- **Source Location**: `main.tex`, Section III.C (*Dual Basis -- Refinement Strategy*), Eq. (30) (line 454), line 458, and Eqs. (32)–(33) (lines 465–474).
- **Note**:
  1. Line 458 describes the slope $\Delta_{p_u}$ defined by Eq. (30) as "a negative slope $\Delta_{p_u}$ in (26)". For all $p_u \ge 2$ and $N_u \ge 2p_u$, both the numerator and denominator of Eq. (30) are strictly negative, so their quotient evaluates to
     $$\Delta_{p_u} = \frac{p_u - 1}{4(N_u - p_u)} > 0.$$
     For instance, in the paper's canonical example $p_u = 2, N_u = 5$, $\Delta_2 = 1/12 > 0$ (whereas any $\Delta < 0$ strictly increases the Greville mismatch above the unshifted $\Delta = 0$ mismatch).
  2. At the boundary $N_u = 2p_u - 1$ ($p_u \ge 2$), the refined knots $\bar{u}_{2p_u - 1 + j}$ and $\bar{u}_{2p_u + j}$ ($1 \le j \le p_u - 1$) are symmetric about $1/2$, so the denominator of Eq. (30) vanishes identically ($0/0$) and the $p_u$-th Greville matching equation holds for every $\Delta \in \mathbb{R}$, whereas the closed form $\Delta_{p_u} = (p_u - 1)/(4(N_u - p_u))$ extends smoothly to all $N_u \ge p_u + 1$.
  3. The clipped shift function $\mu_a(u)$ in Eq. (32) with $a = p_u / (2N_u - 1 - p_u)$ in Eq. (33) is continuous on $[0, 1]$ if and only if $a \le 1/2$, i.e., $3p_u + 1 \le 2N_u$. For $p_u + 1 \le N_u < (3p_u + 1)/2$ (for example $p_u = 3, N_u = 4$, which lies within the range $N_{uv} \in \{p_{uv} + 1, \dots, 75\}$ plotted in Fig. 6), $a > 1/2$ and $\mu_a$ has a jump discontinuity at $u = a$.
- **Lean Counterexamples & Amended Formulations (`Papers/arxiv_2607_08848/KnotRefinement.lean`)**:
  - `grevilleSlopeNum_neg`, `grevilleSlopeDenom_neg`, `grevilleSlopeQuot_eq_closed`, and `grevilleSlopeQuot_pos` prove $\Delta_p = (p - 1)/(4(N - p)) > 0$ for all $p \ge 2$ and $N \ge 2p$; `grevilleSlopeQuot_two_five` and `greville_mismatch_gt_unshifted_of_neg` verify $\Delta_2 = 1/12 > 0$ at $(p, N) = (2, 5)$ and prove that any $\Delta < 0$ strictly worsens the Greville mismatch.
  - `grevilleSlopeDenom_two_mul_sub_one`, `grevilleSlopeClosed_two_mul_sub_one`, and `greville_eq_midpoint_two_mul_sub_one` verify the $0/0$ indeterminacy of Eq. (30) at $N = 2p - 1$ and the smooth extension via `grevilleSlopeClosed`.
  - `continuousOn_clippedShiftMu_clipParam_iff` proves `ContinuousOn (clippedShiftMu (clipParam p N)) (Set.Icc 0 1) ↔ 3 * p + 1 ≤ 2 * N`, and `clippedShiftMu_three_four_jump` exhibits the jump discontinuity from $1/2$ to $-1/6$ at $u = 3/4$ for $(p, N) = (3, 4)$.

## Source & Attribution

- **Title**: *An Explicit Higher-Order Dual Basis for a Multiplicatively Calderón Preconditioned Electric Field Integral Equation*
- **Authors**: Bernd Hofmann, Thomas F. Eibert, Francesco P. Andriulli, and Simon B. Adrian
- **Copyright**: Copyright © 2026 Bernd Hofmann, Thomas F. Eibert, Francesco P. Andriulli, and Simon B. Adrian (retained under the upstream license)
- **Source**: `arXiv:2607.08848v1` (`https://arxiv.org/abs/2607.08848`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`; full legal code at `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Under Section 5 of the Creative Commons Attribution 4.0 International Public License (`https://creativecommons.org/licenses/by/4.0/legalcode`), the upstream work and this adapted formalization are provided without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2607_08848.lean`, `Papers/arxiv_2607_08848/**/*.lean`, and `README.md`) is an AI-generated derivative adaptation translating and formally verifying the mathematical definitions, constructions, and proofs of `arXiv:2607.08848v1` in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers the analytical, algebraic, and discrete spline constructions of Sections II and III (and the relative error metric in Section IV.A) of `arXiv:2607.08848v1`:

1. **Continuous & Discretized EFIE and Multiplicative Calderón Preconditioning (Section II, Eqs. (1)–(11))**:
   - 3D Helmholtz Green's function $G_k(\mathbf{r}, \mathbf{r}')$, vector-potential operator $\mathcal{T}_{\mathrm{A},k}$, scalar-potential operator $\mathcal{T}_{\Phi,k}$, and EFIE operator $\mathcal{T}_k$ (Eqs. (1)–(4)).
   - Regular $C^2$ curvilinear surface patches, contravariant Piola transformation, physical divergence identity, metric-independence of the mixed Gram matrix $\mathbf{G}$ (`patchGramEntry_eq_paramGramEntry`, Eq. (34)), and algebraic cancellation of the $O(k^{-1}\tilde{k}^{-1})$ hypersingular term in $\mathbf{G}^{-\mathrm{T}} \widetilde{\mathbf{T}}_{\tilde k} \mathbf{G}^{-1} \mathbf{T}_k$ (Eq. (8)) when $\widetilde{\mathbf{T}}_{\Phi,\tilde k} \mathbf{G}^{-1} \mathbf{T}_{\Phi,k} = \mathbf{0}$ (Eq. (11)).
2. **Higher-Order Primal and Dual B-Spline / Curry–Schoenberg Bases (Sections III.A–III.B, Eqs. (12)–(25))**:
   - Divergence-conforming tensor-product B-spline / Curry–Schoenberg primal basis $\hat{\mathbf{f}}_{ij}^{u/v}$ on open knot vectors (Eqs. (12)–(15)), primal local loop basis $\mathbf{\Lambda}$ and its solenoidality, and refined basis $\hat{\mathbf{g}}_{ij}^{u/v}$ with $\bar{N}_{u/v} = 2N_{u/v} - 1$ (Eqs. (18)–(22)).
   - Explicit 6-function interior dual stencil with weights $\{1, 1/2\}$ (Eqs. (23)–(24)), dual local loops around refined Greville vertices with weights $\{2, 1, 1/2\}$ (`dualLocalLoop_paramDiv_eq_zero`), open-surface boundary modifications (`openDualBasis`) preserving zero net charge (`integral_openDualBasisDiv_eq_zero`), closed-surface multi-patch interface Cases (a), (b), and (c) with corner weights $\alpha_{\mathrm{c}i} = 1 - 2i/N_{\mathrm{c}}$ (Eq. (25), `sum_cornerWeight_eq_zero`, `cornerDualDiff_net_charge_balance`), and lowest-order ($p_u = p_v = 1$) RWG / Buffa–Christiansen reduction.
3. **Non-Uniform Greville-Matching Knot Refinement (Section III.C, Eqs. (26)–(33))**:
   - Linear knot shift $\mu(u)$ (Eqs. (26)–(27)), Greville-matching slope $\Delta_p = (p - 1)/(4(N - p))$ (Eqs. (28)–(30), `grevilleSlopeQuot_eq_closed`), clipped shift $\mu_a(u)$ with $a = p/(2N - 1 - p)$ (Eqs. (31)–(33)), strict open-knot preservation (`isSimpleOpenKnot_clippedRefinedKnot`), and interior Greville midpoint alignment (`clippedRefinedKnot_greville_midpoint_eq`).
4. **Calderón Properties, Annihilation, and Sparse Bézier Assembly (Sections III.D–III.E & IV.A, Eqs. (34)–(42))**:
   - Property (i): interior continuity of active B-splines up to multiplicity $p$ and normal trace continuity of refined linear combinations across interior knot lines (`continuousAt_piolaMap_conormalU_refinedLinComb`, `continuousAt_piolaMap_conormalV_refinedLinComb`).
   - Property (iii): loop–star–harmonic scalar-potential annihilation (Eqs. (35)–(38)), $C^2$ stream-function Gram orthogonality (`paramGramEntry_curl2D_eq_zero`), rank–nullity Calderón vanishing $\widetilde{\mathbf{T}}_{\Phi,\tilde k} \mathbf{G}^{-1} \mathbf{T}_{\Phi,k} = \mathbf{0}$ (`calderon_scalarPotential_vanishing`), and a concrete quadratic curved-paraboloid witness (`quadratic_five_curvedParaboloid_calderon_witness`).
   - Sparse dual and primal matrix factorizations (Eqs. (39)–(41)), lowest-order ($p_u = p_v = 1$) primal knot-insertion matrix $\mathbf{R}_1$ (`lowest_order_gram_factorization`), Bézier mesh non-alignment for all even degrees $p \ge 2$ (`primalUniformKnot_notMem_range_clippedRefinedKnot_of_even`), and worst-case relative field error $\aleph$ (Eq. (42), `relWorstCaseFieldError`).

Numerical conditioning plots and full-wave BEM scattering simulations (Figs. 6–12, Section IV) are empirical experiments outside the formal theorem scope.

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section II & IV.A (Eqs. (1)–(11), (42)) | `Papers/arxiv_2607_08848/SurfaceEFIE.lean` | `helmholtzGreen3D`, `CurvilinearPatch`, `piolaMap`, `patchGramEntry_eq_paramGramEntry`, `efieMatrix`, `calderonPrecondMatrix_efieMatrix_of_vanishing`, `relWorstCaseFieldError` |
| Sections III.A–III.B (Eqs. (12)–(22)) | `Papers/arxiv_2607_08848/PrimalBasis.lean` | `IsOpenUnitKnot`, `primalBasis`, `primalBasisDiv`, `primalLoopMatrix`, `refinedBasis`, `refinedBasisDiv` |
| Section III.B (Eqs. (23)–(24)) | `Papers/arxiv_2607_08848/DualBasis.lean` | `interiorDualBasis`, `dualLocalLoop`, `dualLocalLoop_paramDiv_eq_zero`, `openDualBasis`, `integral_openDualBasisDiv_eq_zero` |
| Section III.B (Eq. (25) & BC) | `Papers/arxiv_2607_08848/MultiPatchDualBasis.lean` | `cornerWeight`, `cornerDualDiff_net_charge_balance`, `primalBasis_one_one_uDir_shared_edge_flux`, `openDualBasis_one_one_eq_six_rooftop_bc` |
| Section III.C (Eqs. (26)–(33)) | `Papers/arxiv_2607_08848/KnotRefinement.lean` | `knotShiftMu`, `grevilleSlopeQuot_eq_closed`, `clipParam`, `clippedRefinedKnot`, `isSimpleOpenKnot_clippedRefinedKnot`, `clippedRefinedKnot_greville_midpoint_eq` |
| Section III.D (Eqs. (35)–(38)) | `Papers/arxiv_2607_08848/CalderonProperties.lean` | `continuousAt_basis_of_card_le`, `primal_loop_scalarPotential_annihilation`, `dual_loop_scalarPotential_annihilation`, `calderon_scalarPotential_vanishing`, `quadratic_five_curvedParaboloid_calderon_witness` |
| Section III.E (Eqs. (39)–(41)) | `Papers/arxiv_2607_08848/SparseAssembly.lean` | `dualEfieMatrix_sparse_factorization`, `primalEfieMatrix_sparse_factorization`, `mixedGramMatrix_sparse_factorization`, `lowest_order_gram_factorization`, `primalUniformKnot_notMem_range_clippedRefinedKnot_of_even` |
| Root Umbrella | `Papers/arxiv_2607_08848.lean` | Re-exports all modules in `Papers.arxiv_2607_08848` |

Reusable univariate Curry–Schoenberg spline foundations (`BSpline.currySchoenberg`, `BSpline.greville`, derivative telescoping, and Marsden affine reproduction) are formalized in `PaperLib/NumericalAnalysis/Approximation/CurrySchoenberg.lean`.
