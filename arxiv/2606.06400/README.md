# Analytic Patch Trees: Branch Interface Inheritance and Fractal Dimension Fields

Lean 4 formalization of Henk Mulder, *Analytic patch trees: branch interface inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Henk Mulder, *Analytic patch trees: branch interface inheritance and fractal dimension fields* (`arXiv:2606.06400v1`, compiled source `AG2_final.tex`). Each item pairs a compiling counterexample to the literal unamended statement under the paper's standing assumptions with the amended theorem proved under standard Lean axioms.

### 1. Branching Multiplicity $N \ge 2$ for Strict Positivity of the Slice Dimension Field

- **Source location**: `AG2_final.tex`, Section 2, line 206 (`N \geq 1`) and Theorem 2.3, lines 254–281, part (iii) ($d_{\mathrm{slice}} : [0, W] \to \mathbb{R}_{>0}$).
- **Observation**: Section 2 defines surface patch trees with $N \ge 1$ child patches at each branch interface, and Theorem 2.3 assumes $A \in (0, 1)$ and $0 < r(c) < 1$ for all $c \in [0, W]$ while concluding in part (iii) that $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ takes values in $\mathbb{R}_{>0}$. When $N = 1$, $\log 1 = 0$, so $d_{\mathrm{slice}}(c) = 0 \notin \mathbb{R}_{>0}$ even though $A \in (0, 1)$ and $r(c) \in (0, 1)$ hold for all $c \in [0, W]$.
- **Counterexample & repair (`Papers/arxiv_2606_06400/Foliation.lean`)**:
  - Counterexample: `Papers.arxiv_2606_06400.counterexample_foliation_N_one` ($N = 1$, $W = 1$, $L = 1$, $A = 1/2$, $\rho_0(c) = 1$).
  - Repair: `Papers.arxiv_2606_06400.sliceDim_nonneg` establishes $0 \le d_{\mathrm{slice}}(c)$ for all $N$, and `Papers.arxiv_2606_06400.sliceDim_pos` and `Papers.arxiv_2606_06400.thm_foliation_by_fractal_curve_trees` establish $0 < d_{\mathrm{slice}}(c)$ for $N \ge 2$.

### 2. Branch Separation (Open Set Condition) in Moran's Slice Hausdorff Dimension Formula

- **Source location**: `AG2_final.tex`, Section 2, Theorem 2.3(ii) (`\label{prop:foliation}`, `\eqref{eq:dimension_spectrum}`), lines 269–291, together with Section 3.1, Definition 3.1, lines 338–340.
- **Observation**: Theorem 2.3(ii) states that under $0 < r(c) < 1$, each slice attractor has Hausdorff dimension $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ by Moran's equation (citing Falconer, *Fractal Geometry*, 2003). Without a branch-separation hypothesis such as Moran's Open Set Condition — for example under transparent transport $T^{(k)} = \mathrm{id}$ (explicitly permitted in Definition 3.1), where all $N \ge 2$ child branches coincide — the Moran exponent $d_{\mathrm{slice}}(c)$ is an upper bound rather than the exact Hausdorff dimension.
- **Counterexample & repair (`Papers/arxiv_2606_06400/Foliation.lean`)**:
  - Counterexample: `Papers.arxiv_2606_06400.counterexample_foliation_transparent_no_osc` ($N = 2$, $W = 1$, $L = 1$, $A = 1/2$, $\rho_0(c) = 1$, identical similarities $S_0(x) = S_1(x) = \frac{1}{2}x$, where the unique nonempty compact Hutchinson attractor is $\{0\}$ with $\dim_{\mathrm{H}}(\{0\}) = 0 < 1 = d_{\mathrm{slice}}(c)$).
  - Repair: `Papers.arxiv_2606_06400.dimH_sliceAttractor_le` proves the unconditional upper bound $\dim_{\mathrm{H}}(\Lambda(c)) \le d_{\mathrm{slice}}(c)$ without separation assumptions, while `Papers.arxiv_2606_06400.thm_foliation_by_fractal_curve_trees` and `Papers.arxiv_2606_06400.thm_foliation_by_fractal_curve_trees_attractor` prove exact equality $\dim_{\mathrm{H}}(\Lambda(c)) = d_{\mathrm{slice}}(c)$ for similarity conformal iterated function systems satisfying the Open Set Condition (`Dynamics.IsConformalIFS`), instantiated concretely by `Papers.arxiv_2606_06400.isConformalIFS_sinusoidalSliceIFS` and `Papers.arxiv_2606_06400.dimH_limitSet_sinusoidalSliceIFS`.

### 3. Constant-Field Specialization in the Uniform Interface Translation Formula

- **Source location**: `AG2_final.tex`, Section 4.1, lines 398–456.
- **Observation**: Section 4.1 assumes $s_1$-independent generator fields $\rho(s_1, s_2) = \rho(s_2)$ and $\theta(s_1, s_2) = \theta(s_2)$, obtains $\Gamma_1(s_1) = \Gamma_0(s_1) + \int_0^L \rho(t)(\cos \theta(t), \sin \theta(t))^T\,dt$, and then writes $E(\Gamma_0) = \Gamma_0 + L\rho_0(\cos \theta_0, \sin \theta_0)^T$ (lines 446–456) without stating that $\rho(t) = \rho_0$ and $\theta(t) = \theta_0$ are constant in $s_2$. For non-constant $s_2$-dependent fields, the evolution operator still acts by rigid translation across $s_1$, but the translation vector is the integral $\int_0^L \rho(t)(\cos \theta(t), \sin \theta(t))^T\,dt$, which can vanish even when $\rho > 0$ everywhere.
- **Counterexample & repair (`Papers/arxiv_2606_06400/UniformClasses.lean`)**:
  - Counterexample: `Papers.arxiv_2606_06400.counterexample_uniform_nonconstant_translation` ($\rho(t) = 1$, $\theta(t) = 2\pi t$, $L = 1$, $\Gamma_0(s_1) = (s_1, 0)^T$, where $\int_0^1 \rho(t)(\cos\theta(t), \sin\theta(t))^T\,dt = 0$ so $\Gamma_1 = \Gamma_0$, differing from $\Gamma_0 + L\rho(0)(\cos\theta(0), \sin\theta(0))^T = \Gamma_0 + (1, 0)^T$ and from $\Gamma_0 + L\rho_0(\cos\theta_0, \sin\theta_0)^T$ for every $\rho_0 \neq 0$).
  - Repair: `Papers.arxiv_2606_06400.uniformTipInterface_eq_add_translationVec` and `Papers.arxiv_2606_06400.uniformAnalyticPatchTree_isInterfacePreserving` prove translation-preserving evolution for general $s_2$-dependent real-analytic fields $(\rho, \theta)$, and `Papers.arxiv_2606_06400.uniformRealisation_const`, `Papers.arxiv_2606_06400.uniformTipInterface_const`, and `Papers.arxiv_2606_06400.uniformAnalyticPatchTree_interfaceEvolution_const` prove the closed form $\Gamma_0 + L\rho_0(\cos\theta_0, \sin\theta_0)^T$ for constant fields.

### 4. Nonzero Complex Gradient $k \neq 0$ in the Canonical Self-Similar Conformal Tree Theorem

- **Source location**: `AG2_final.tex`, Section 4.3.1, Theorem 4.2, lines 693–740, and proof lines 741–806.
- **Observation**: Theorem 4.2 states that for any constant $A, k \in \mathbb{C}$, the conformal generator $\phi(z) = A + k z$ yields a realised patch map satisfying $F(z + i L) = a F(z) + b$ with $a = e^{i k L}$ and $b = (1 - a) F_0$ (integrating $F'(z) = e^A e^{k z}$ to $F(z) = D e^{k z} + F_0$ at line 750) and fixed-point formula $F_* = b / (1 - a) = F_0$. When $k = 0$ and $L > 0$, $\phi(z) = A$ is constant, every holomorphic primitive of $e^{\phi(z)} = e^A$ has the affine-translation form $F(z) = e^A z + c_0$, and $a = e^{i \cdot 0 \cdot L} = 1$, $b = 0$, so $F(z + i L) = F(z) + i L e^A \neq a F(z) + b = F(z)$. In addition, the algebraic quotient $b / (1 - a) = F_0$ requires $a = e^{i k L} \neq 1$, which holds automatically in the contractive regime $\mathrm{Im}(k) > 0$, $L > 0$.
- **Counterexample & repair (`Papers/arxiv_2606_06400/Conformal.lean`)**:
  - Counterexample: `Papers.arxiv_2606_06400.counterexample_canonical_selfsimilar_k_zero` and `Papers.arxiv_2606_06400.counterexample_canonical_selfsimilar_k_zero_witness`.
  - Repair: `Papers.arxiv_2606_06400.thm_canonical_selfsimilar` proves the exponential primitive and similarity evolution under $k \neq 0$, while `Papers.arxiv_2606_06400.thm_canonical_selfsimilar_fixedPoint` and `Papers.arxiv_2606_06400.thm_canonical_selfsimilar_fixedPoint_of_contractive` prove the fixed-point formula under $e^{i k L} \neq 1$ and under $\mathrm{Im}(k) > 0, L > 0$.

## Source & Attribution

- **Title**: *Analytic patch trees: branch interface inheritance and fractal dimension fields*
- **Author(s)**: Henk Mulder
- **Copyright**: Copyright © 2026 Henk Mulder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06400 (`arXiv:2606.06400v1`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved constructively under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `PaperLib.Analysis.PDE.FrobeniusSystem` (parametric real-analytic ODEs, overdetermined Frobenius integrability, and global convex analytic extension) and `PaperLib.Dynamics.{IteratedFunctionSystem,ConformalIFS}` (Hutchinson attractors and Moran Hausdorff dimension for conformal iterated function systems).

The formalization covers all mathematical definitions, theorems, remarks, and figure constructions in `AG2_final.tex` (Sections 2–5):

1. **Analytic Surface Patches, Frobenius Integrability & Recursive Inheritance (Section 2, Section 3.1–3.2, Theorem 2.1, Definitions 2.2, 3.1, 3.3, Remark 3.2)**:
   - Rectangular generator domains $D = [0, W] \times [0, L]$, first-order generator systems $\partial_{s_1} X = V_1(s_1, s_2, X)$, $\partial_{s_2} X = V_2(s_1, s_2, X)$, Frobenius commutator compatibility, geometric realisations $\gamma(s_1, s_2) = \Pi(X(s_1, s_2))$, recursive `SurfacePatchTree` and `AnalyticPatchTree` structures, branch interfaces $\Gamma_0, \Gamma_1$, transparent and modified seam transport maps $T^{(k)}$, and the interface evolution operator $E : \Gamma_0 \mapsto \Gamma_1$.
   - Full two-way equivalence between Frobenius compatibility and local real-analytic well-posedness (`thm_integrability_iff`), connected and coordinate-rectangle solution uniqueness, global analytic extension across $D = [0, W] \times [0, L]$ under finite radial/ray trajectories (`thm_integrability_global_raySol_extension`, `thm_integrability_global_radial_extension`), Riccati blow-up sharpness (`integrability_blowup_without_finiteness`), Cauchy boundary admissibility and intertwining transport preservation, recursive uniqueness of patch-tree states and embedded unions from the root corner state, and layered junction geometry resolving planar branch overlaps (`rem_junction_layered_vs_planar_overlap`).
2. **Foliation by Fractal Curve Trees & Slice Dimension Fields (Section 2, Theorem 2.3, Remark 2.4)**:
   - Longitudinal slice contraction $r(c) = \rho_0(c) A^L$ and slice Hausdorff dimension field $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ (`thm_foliation_by_fractal_curve_trees`, `thm_foliation_by_fractal_curve_trees_attractor`, `AnalyticPatchTree.foliation_by_sliceCurveTrees`), smoothness and real-analyticity of $d_{\mathrm{slice}}$, unconditional Moran upper bound $\dim_{\mathrm{H}}(\Lambda(c)) \le d_{\mathrm{slice}}(c)$, exact equality under the Open Set Condition, monotonicity and strict-gap comparison between local slice dimension and global patch-tree attractor dimension, concrete sinusoidal progression witness, and sharpness counterexamples at $N = 1$ and without branch separation (see `## Formalization Notes`).
3. **Patch Tree Classes, Conformal Structure & Elementary Classification (Section 4.1–4.4, Theorems 4.1–4.2, Remark 4.3, Figures 1–3)**:
   - **Interface-preserving evolution (Section 4.1, Figure 1)**: rigid translation evolution for $s_1$-independent generator fields $(\rho(s_2), \theta(s_2))$, constant-field specialization $E(\Gamma_0) = \Gamma_0 + L\rho_0(\cos\theta_0, \sin\theta_0)^\top$, and non-constant counterexample (see `## Formalization Notes`).
   - **Interface-modifying evolution (Section 4.2, Figure 2)**: spatially varying progression $\rho(s_1, s_2) = \rho_b(s_1) A^{s_2}$ with sinusoidal profile $\rho_b(s_1)$, linearly rotating angle $\theta(s_2) = \theta_0 + \omega s_2$, non-vanishing displacement vector $v$, accumulative `AnalyticPatchTree` realisation, and midpoint collinearity defect proving non-affinity of evolved interfaces.
   - **Conformal and canonical self-similar conformal trees (Section 4.3, Theorems 4.1–4.2, Remark 4.3, Figure 3)**: equivalence of log-polar Cauchy–Riemann equations with complex-analyticity of $\phi = \log \rho + i \theta$, local conformality of $F$ and $\gamma$, induced isotropic metric $g = \rho^2 I$, orthogonality of coordinate foliations, canonical affine field $\phi(z) = A + k z$ ($k \neq 0$) yielding $F(z + i L) = a F(z) + b$ with $a = e^{i k L}$, contractive fixed point $F_* = b / (1 - a) = F_0$ for $\mathrm{Im}(k) > 0$, circular-arc and logarithmic-spiral base interfaces, and $k = 0$ counterexample (see `## Formalization Notes`).
   - **Elementary classification (Section 4.4)**: formal predicates and strict inclusion/separation witnesses for interface-preserving, interface-modifying, conformal, and canonical self-similar conformal patch trees.
4. **Higher-Dimensional Patch Trees & Analytical Regimes (Section 5.1–5.2)**:
   - Hyperrectangular domains $D = \prod_i [0, W_i]$, arbitrary-dimensional generator systems $\partial X / \partial s_i = V_i(s, X)$, Frobenius bracket compatibility $[V_i, V_j] = 0$, local and global convex real-analytic integrability, $(n - 1)$-dimensional base/tip interfaces, recursive `HigherDimAnalyticPatchTree` realisations, slice-foliation and $(n - 1)$-dimensional slice Hausdorff dimension fields with 3D/2D witnesses, and independent realizability across the combined ($d_p \approx d_b$), geometric ($d_p \ll d_b$), and operational ($d_p \gg d_b$) dimension regimes.

*Scope boundary*: Sections 1 and 6 of `AG2_final.tex` are narrative introduction and outlook prose, and `uniform-tree.png`, `interface-modifying.png`, and `conformal-canonical.png` are illustrative figures whose mathematical constructions (Figures 1–3) are formalized in `UniformClasses.lean`, `HeterogeneousClasses.lean`, and `Classification.lean`.

## Module Map

- [`Papers/arxiv_2606_06400.lean`](Papers/arxiv_2606_06400/): Root umbrella importing all ten modules.
- [`Defs.lean`](Papers/arxiv_2606_06400/Defs.lean): Foundational definitions (`patchDomain`, `PatchGeneratorSystem`, `IsFrobeniusCompatible2DOn`, `realisedPatch`, `interfaceEvolutionOp`, `SurfacePatchTree`, `AnalyticPatchTree`) and binary witness.
- [`Foliation.lean`](Papers/arxiv_2606_06400/Foliation.lean): Theorem 2.3 foliation by fractal curve trees, slice Hausdorff dimension field, Remark 2.4 local/global comparison, and sharpness counterexamples.
- [`Conformal.lean`](Papers/arxiv_2606_06400/Conformal.lean): Theorem 4.1 log-polar Cauchy–Riemann conformality, Theorem 4.2 canonical self-similar conformal trees, Remark 4.3 base interfaces, and $k = 0$ counterexample.
- [`UniformClasses.lean`](Papers/arxiv_2606_06400/UniformClasses.lean): Section 4.1 interface-preserving evolution, constant-field specialization, and non-constant counterexample.
- [`HeterogeneousClasses.lean`](Papers/arxiv_2606_06400/HeterogeneousClasses.lean): Section 4.2 interface-modifying evolution, sinusoidal profile, accumulative tree realisation, and non-affine midpoint defect.
- [`Classification.lean`](Papers/arxiv_2606_06400/Classification.lean): Subsubsection 4.3.1 canonical conformal tree realisation and Section 4.4 classification hierarchy with strict separation witnesses.
- [`HigherDimRealisation.lean`](Papers/arxiv_2606_06400/HigherDimRealisation.lean): Section 5.1 $n$-dimensional generator systems, Frobenius equivalence, $(n - 1)$-D interfaces, and `HigherDimAnalyticPatchTree`.
- [`HigherDimFoliation.lean`](Papers/arxiv_2606_06400/HigherDimFoliation.lean): Section 5.1 higher-dimensional slice foliation and $(n - 1)$-D slice dimension fields with 3D and 2D witnesses.
- [`DimensionRegimes.lean`](Papers/arxiv_2606_06400/DimensionRegimes.lean): Section 5.2 patch-versus-branching dimension invariants, $2^d$-cube conformal IFS realisations, and combined/geometric/operational regime witnesses.
- [`Integrability.lean`](Papers/arxiv_2606_06400/Integrability.lean): Theorem 2.1 Frobenius integrability, local well-posedness, global convex analytic extension, Riccati blow-up sharpness, boundary admissibility, recursive tree uniqueness, and Remark 3.2 layered junction geometry.
- `## Formalization Notes`: Notes on four source statement discrepancies and their formal repairs.
