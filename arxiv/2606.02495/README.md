# Formalization of `arXiv:2606.02495`: *Construction of Lyapunov Functions for Switched Systems using Meshfree Collocation*

## Formalization Notes

1. **Example 4.2 (`main.tex`, lines 720–723): quadrant intersection instead of union with the origin.**
   - **Printed statement**: The four planar quadrants used to define the switching regions in Example 4.2 are written with set intersection $\cap \{(0,0)\}$:
     $$Q_1 := \{(x,y) : x > 0 \text{ and } y \ge 0\} \cap \{(0,0)\}, \qquad Q_2 := \{(x,y) : x \le 0 \text{ and } y > 0\} \cap \{(0,0)\},$$
     $$Q_3 := \{(x,y) : x < 0 \text{ and } y \le 0\} \cap \{(0,0)\}, \qquad Q_4 := \{(x,y) : x \ge 0 \text{ and } y < 0\} \cap \{(0,0)\}.$$
   - **Note**: Because $(0,0)$ satisfies $x = 0$ and $y = 0$, it fails the strict coordinate inequality in each of the four half-quadrant sets, so each intersection with $\{(0,0)\}$ collapses to the empty set: $Q_1 = Q_2 = Q_3 = Q_4 = \emptyset$. Consequently, $(0,0) \notin Q_2 \cup Q_4$, $(Q_2 \cup Q_4) \cup (Q_1 \cup Q_3) = \emptyset \neq \mathbb{R}^2$, and the partition cells $\Omega^{\{1\}} = Q_2 \cup Q_4$ and $\Omega^{\{2\}} = Q_1 \cup Q_3$ stated on line 735 are empty rather than covering $\mathbb{R}^2$.
   - **Formalization & repair**: In [`Examples.lean`](Papers/arxiv_2606_02495/Examples.lean), `brokenQ1`–`brokenQ4` record the literal printed definitions and `brokenQuadrants_errata_counterexample` proves $Q_1 = Q_2 = Q_3 = Q_4 = \emptyset$, $(0,0) \notin Q_2 \cup Q_4$, and $(Q_2 \cup Q_4) \cup (Q_1 \cup Q_3) \neq \mathbb{R}^2$. Replacing $\cap \{(0,0)\}$ by $\cup \{(0,0)\}$ (`quadrant1`–`quadrant4`) restores $Q_1 \cup Q_2 \cup Q_3 \cup Q_4 = \mathbb{R}^2$ (`quadrant_iUnion_eq_univ`), places $(0,0)$ in $(Q_2 \cup Q_4) \cap (Q_1 \cup Q_3)$ (`zero_mem_quadrant_inter`), and yields the active-mode partition cells $\Omega^{\{1\}} = (Q_2 \cup Q_4) \setminus \{0\}$, $\Omega^{\{2\}} = (Q_1 \cup Q_3) \setminus \{0\}$, and $\Omega^{\{1,2\}} = \{0\}$ (`exVarStruct_partition`, and analogously in `exCombo_partition` for Example 4.3).

## Source & Attribution

- **Title**: *Construction of Lyapunov Functions for Switched Systems using Meshfree Collocation*
- **Author(s)**: Jay Ward, Nicos Georgiou, Peter Giesl
- **Copyright**: Copyright © 2026 Jay Ward, Nicos Georgiou, Peter Giesl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02495 (`arXiv:2606.02495`); DOI: https://doi.org/10.1016/j.ifacol.2025.11.009; Proceedings of the 13th IFAC Symposium on Nonlinear Control Systems (NOLCOS), Reykjavík, Iceland, 2025, 49–54 ()
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2606_02495.lean` and `Papers/arxiv_2606_02495/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, stability theorems, RKHS collocation quadratic programming theory, and benchmark examples in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2606.02495` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - Non-Zeno switched dynamical systems $\dot{\mathbf{x}}(t) = \mathbf{f}_i(\mathbf{x}(t))$ ($i \in I$, $\mathbf{x}(t) \in C_i \subseteq \Omega$), strict switched Lyapunov functions with class-$\mathcal{K}$ orbital decay rate $\gamma$, Lyapunov stability and asymptotic stability of the origin (`thmStability`, Theorem 3.1), and the disjoint active-mode state-space partition $\Omega^P = (\bigcap_{i \in P} C_i) \cap (\bigcap_{j \in I \setminus P} C_j^c)$ (`partitionCell`, Section 3.1, Figure 1).
  - Reproducing Kernel Hilbert Spaces (`IsPaperRKHS`, Definition 3.2) bridged to Mathlib's `RKHS ℝ H Ω ℝ`, strict positive definiteness of reproducing kernels (`Matrix.IsStrictlyPosDefKernel`), orbital derivative functionals, Riesz representers in $H$, and unconditional uniqueness of the minimum-norm RKHS solution via the parallelogram law (`rkhsMinNormSol_unique`, Section 3.3).
  - Local vector-field basis selection at each collocation node, the linear-dependence matrix $Q = \binom{I}{\widetilde{Q}}$ (`Qtilde`, `Q`, Section 3.4), the positive-definite Gram matrix $A$ (`gramMatrixA`, `gramMatrixA_posDef`), Hilbert-space squared norm identity $\|v\|_H^2 = \beta^T A \beta$, equivalence of RKHS feasibility on spanned candidates with $Q A \beta \le \mathbf{b}$, uniqueness of the optimal quadratic program solution (`lemUnibTAb`, Lemma 3.3), optimality and uniqueness of the reconstructed RKHS candidate Lyapunov function (`lemMain`, Theorem 3.4), and mathematical soundness of Algorithm 1 Steps 1–6 (`algMain_sound`).
  - Closed-form Wendland $\phi_{4,2}(r) = (1 - r)_+^6 (35 r^2 + 18 r + 3)$ kernel, identification with the twofold Wendland dimension walk $1680 \, I^2 \phi_4(r)$, recursive radial derivatives $\Psi_1, \Psi_2$ at scale $c = 5/6$, the $49$-point collocation grid $\frac{1}{6}\mathbb{Z}^2 \cap [-0.5, 0.5]^2$ ($48$ nonzero nodes), and the state-space partitions and system definitions for Examples 4.1, 4.2, and 4.3, including an explicit strict Lyapunov function and asymptotic stability proof for Example 4.1 (`exArb_lyapunov_and_asympStable`) and a formal counterexample and repair for the Example 4.2 quadrant intersection typo (`brokenQuadrants_errata_counterexample`, `quadrant1`–`quadrant4`).
- **Computational visualization boundary**: Numerical evaluation and surface plotting of computed Lyapunov functions and orbital derivatives on evaluation grids (Algorithm 1 Step 7 and Figures 2–5 in Section 4) are numerical visualizations rather than formal theorem claims.

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2, §3, §3.1, Fig. 1 | Non-Zeno switched trajectories, strict switched Lyapunov functions, Theorem 3.1 (`thmStability`), active-mode partition cells $\Omega^P$ | [`SwitchedStability.lean`](Papers/arxiv_2606_02495/SwitchedStability.lean) |
| §3, §3.2, §3.3, §3.4, §3.5 | RKHS Definition 3.2, Riesz representers, minimum-norm uniqueness, local basis matrix $Q$, Gram matrix $A$, Lemma 3.3 (`lemUnibTAb`), Theorem 3.4 (`lemMain`), Algorithm 1 Steps 1–6 | [`CollocationQP.lean`](Papers/arxiv_2606_02495/CollocationQP.lean) |
| §3.3 (`main.tex:453`), §4 | Wendland $\phi_{4,2}$ kernel & radial derivatives, $49$-point grid, Examples 4.1–4.3, Example 4.1 Lyapunov certificate, Example 4.2 quadrant formalization notes counterexample & repair | [`Examples.lean`](Papers/arxiv_2606_02495/Examples.lean) |
| Umbrella re-export | Re-exports all three modules under `namespace Papers.arxiv_2606_02495` | [`Papers/arxiv_2606_02495.lean`](Papers/arxiv_2606_02495/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_02495'
lake exe axioms --module 'Papers.arxiv_2606_02495'
```
