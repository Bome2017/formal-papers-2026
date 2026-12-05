# Positive Solutions to Semipositone Problems with Mean Curvature Operator in Minkowski Space

Lean 4 formalization of Ao Xiao, *Positive solutions to semipositone problems with mean curvature operator in Minkowski space* (`arXiv:2608.05711v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Ao Xiao, *Positive solutions to semipositone problems with mean curvature operator in Minkowski space* (`arXiv:2608.05711v1`, `xiao_arxiv_fixed.tex`).

### 1. Missing Outer-Sphere Gradient Bound in Theorem 1.2 (`(3.22)`)

- **Source location**: `xiao_arxiv_fixed.tex`, Section 1, Theorem 1.2 (lines 187–190), and Section 3, Proof of Theorem 1.2, inequality `(3.22)` (lines 600–607).
- **Note**: In the proof of Theorem 1.2, for a hypothetical element $u_3 \in K \cap \partial\Omega_2$ ($\|u_3\| = R$) and $\tau_3 \ge 0$ solving $u_3 = A u_3 + \tau_3 \phi_1(b_3)$ (`(3.21)`), line 606 asserts
  $$h(u_3') = \bigl(1 - (u_3')^2\bigr)^{3/2} \ge \rho^3$$
  by citing the definition `(1.4)` of a solution of the original boundary value problem `(1.2)`. However:
  1. $u_3$ is an element of a homotopy ray $u_3 = A u_3 + \tau_3 \phi_1(b_3)$ rather than a fixed point of $A$ (i.e. a solution of `(1.2)`), so `(1.4)` does not apply to $u_3$; and
  2. Unlike Theorem 1.1 (where $r > 0$ can be taken arbitrarily small so that $\|u_0'\|_\infty$ becomes small), Theorem 1.2 evaluates on an outer sphere $\|u_3\| = R > \gamma$ while imposing only the lower growth condition `(H5)` ($f(t, u) \ge b_3(t)\varphi(u)$ near $u = 1$) and no upper bound on $f(t, u)$ or $\tau_3$. Consequently, $\|u_3'\|_\infty$ can exceed $\sqrt{1 - \rho^2}$, giving $h(u_3') < \rho^3$ so that `(3.22)` need not hold.
- **Counterexample**: `theorem12_counterexample_outer_slope_fails` in [Papers/arxiv_2608_05711/ExamplesAndErrata.lean](Papers/arxiv_2608_05711/ExamplesAndErrata.lean) constructs an explicit continuous nonlinearity `theorem12CounterexampleF` with $\beta \equiv 0$, $b_2 \equiv 1$, $b_3 \equiv 1000$, $\rho = 9/10$, $\sigma = 69/10000$, and $C_1 = 300$ satisfying `(H1)`, `(H4)`, `(H5)`, $\lambda_1(b_2) > 1$, $\lambda_1(b_3) < \rho^3$, and `(1.6)`, together with an outer-sphere element $u_3 \in K$ ($\gamma < \|u_3\| < 1$) and $\tau_3 = 1/10000 \ge 0$ satisfying $u_3 = A u_3 + \tau_3 \phi_1(b_3)$ for which $h(u_3'(1)) < \rho^3$.
- **Formalization**: `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear` in [Papers/arxiv_2608_05711/MainTheorems.lean](Papers/arxiv_2608_05711/MainTheorems.lean) adds the explicit outer-sphere gradient bound $|u_3'(t)|^2 \le 1 - \rho^2$ along $u_3 - A u_3 = \tau_3 \phi_1(b_3)$ (`\tau_3 \ge 0`), and `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded` proves that this gradient bound holds automatically whenever $f(t, u) \le M_f$ on $[0, 1] \times [0, R]$ and $\beta(t) \le M_\beta$ satisfy the explicit smallness condition $(M_f + M_\beta R + R \lambda_1(b_3)\int_0^1 b_3(t)\,dt)^2 \le 1 - \rho^2$.

### 2. Existential Quantifier on Offset Constants $C_0$ and $C_1$ in `(1.5)` and `(1.6)`

- **Source location**: `xiao_arxiv_fixed.tex`, Section 1, Theorem 1.1 (`(1.5)`, lines 179–180) and Theorem 1.2 (`(1.6)`, lines 188–189), compared with Section 3, `(3.8)` (lines 486–489) and `(3.19)` (lines 576–584).
- **Note**: Both theorem statements write "There exists some constant $C_0 > 0$ such that `(1.5)` holds" (respectively $C_1 > 0$ such that `(1.6)` holds) without stating in the theorem hypotheses how $C_0$ or $C_1$ is coupled to $f$. Taken literally as an existential statement over $C_0 > 0$ (or $C_1 > 0$), `(1.5)` and `(1.6)` would hold trivially for any $f$ by choosing $C_0$ or $C_1$ sufficiently small whenever $\lambda_1(b_1) > 1/\rho$ or $\lambda_1(b_3) < \rho^3$. In the proofs (`(3.8)` and `(3.19)`), $C_0$ and $C_1$ are specifically the compact-box approximation bounds
  $$C_0 = \max_{(t, \xi) \in [0, 1] \times [0, \gamma]} |f(t, \xi) - b_1(t)\varphi(\xi)|, \qquad
    C_1 = \max_{(t, u) \in [0, 1] \times [0, \gamma]} |f(t, u) - b_3(t)\varphi(u)|,$$
  ensuring $f(t, u) \le b_1(t)\varphi(u) + C_0$ and $f(t, u) \ge b_3(t)\varphi(u) - C_1$ on $[0, 1] \times [0, 1)$.
- **Formalization**: `MainTheorems.lean` defines `unitSublinearOffset` and `unitSuperlinearOffset`, proves the global bounds `le_unitSublinearOffset_add` and `unitSuperlinearOffset_sub_le`, and requires $f(t, u) \le b_1(t)\varphi(u) + C_0$ in `exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear` (with specialization `exists_positiveMinkowskiMixedSol_of_unitSublinearOffset`) and $b_3(t)\varphi(u) - C_1 \le f(t, u)$ in `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear`.

## Source & Attribution

- **Title**: *Positive solutions to semipositone problems with mean curvature operator in Minkowski space*
- **Author(s)**: Ao Xiao
- **Copyright**: Copyright © 2026 Ao Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05711 (`arXiv:2608.05711v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms**: Every theorem in `Papers/arxiv_2608_05711/` and its supporting `PaperLib` modules is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the Guo–Lakshmikantham omitted-direction cone compression and expansion theorems and the Sturm–Liouville mixed Neumann–Dirichlet Green's function and principal eigenpair theory.
- **Function-space setting**: Because the truncated auxiliary operator $(A u)(t) = \int_0^1 G_\beta(t, s)\bigl(f(s, u(s)) h(u'(s)) + \beta(s) u(s)\bigr)\,ds$ depends pointwise on $u'(s)$, the cone fixed-point argument is formalized on the Banach space $C^1([0, 1])$ equipped with the scaled norm $\|(u, \varepsilon u')\| = \max(\|u\|_\infty, \varepsilon \|u'\|_\infty)$ (equivalent to the standard $C^1([0, 1])$ norm), preserving all classical solution regularity and equivalence properties.
- **Statement clarifications (`## Formalization Notes`)**: Theorem 1.1 is formalized with the exact compact-box upper comparison $f(t, u) \le b_1(t)\varphi(u) + C_0$ used in its proof (`(3.8)`). Theorem 1.2 is formalized with the symmetric lower comparison $f(t, u) \ge b_3(t)\varphi(u) - C_1$ (`(3.19)`) together with an explicit outer-sphere gradient bound along $u - A u = \tau \phi_1(b_3)$ (`(3.22)`), accompanied by a corollary discharging that bound when $f$ is bounded above on $[0, 1] \times [0, R]$ and a compiling counterexample showing why the unguarded outer-sphere slope step in `(3.22)` cannot hold without an upper growth condition; see `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2608_05711.lean](Papers/arxiv_2608_05711/): Umbrella export module for `Papers.arxiv_2608_05711`.
- [Papers/arxiv_2608_05711/MinkowskiOperator.lean](Papers/arxiv_2608_05711/MinkowskiOperator.lean): Minkowski flux homeomorphism $\varphi(s) = s / \sqrt{1 - s^2}$, global inverse $\varphi^{-1}(s) = s / \sqrt{1 + s^2}$, truncation $h(s) = (1 - s^2)^{3/2}\mathbf{1}_{|s|\le 1}$, mixed boundary value problems `(1.2)` and `(2.2)`, hypotheses `(H1)`–`(H5)`, equivalence theorem (Lemma 2.1), and uniform *a priori* derivative/amplitude bounds.
- [Papers/arxiv_2608_05711/ConeOperator.lean](Papers/arxiv_2608_05711/ConeOperator.lean): Weighted Banach space $C^1([0, 1])$, positive cone $K$, principal eigenfunction membership $\phi_1(b) \in K \setminus \{0\}$, complete continuity of $A$ on truncated cone balls $K_R$ ($0 \le R < 1$) via Arzelà–Ascoli, and one-to-one correspondence between positive solutions and nontrivial fixed points of $A$ in $K$.
- [Papers/arxiv_2608_05711/MainTheorems.lean](Papers/arxiv_2608_05711/MainTheorems.lean): Compact-box offset constants (`unitSublinearOffset`, `unitSuperlinearOffset`), Theorem 1.1 (`exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear`), amended Theorem 1.2 (`exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear`), and a bounded-nonlinearity corollary (`exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded`).
- [Papers/arxiv_2608_05711/ExamplesAndErrata.lean](Papers/arxiv_2608_05711/ExamplesAndErrata.lean): Full verification of Example 3.1 (`(3.27)`) and a compiling counterexample (`theorem12_counterexample_outer_slope_fails`) demonstrating the necessity of the outer-sphere slope hypothesis in Theorem 1.2.
- [Papers/arxiv_2608_05711/Application.lean](Papers/arxiv_2608_05711/Application.lean): Application of Theorem 1.1 to Example 3.1 (`example31_exists_positive_solution`).
- Supporting reusable `PaperLib` modules:
  - `PaperLib.Analysis.FixedPoint.ConeOmittedDirection`: Guo–Lakshmikantham annular cone compression and expansion fixed-point theorems (`Lemmas 2.4–2.5`).
  - `PaperLib.Analysis.ODE.MixedSturmGreen`: Mixed Neumann–Dirichlet fundamental solutions $\eta_\beta, \zeta_\beta$, Wronskian constancy, and Green's kernel bounds (`Lemma 2.2`).
  - `PaperLib.Analysis.ODE.MixedSturmEigen`: Mixed Neumann–Dirichlet Green's operator $S_\beta$, uniqueness, cone inequalities (`Lemma 2.3`), and principal Sturm–Liouville eigenpair $(\lambda_1(b), \phi_1(b))$.

## Source Correspondence

| Compiled Source Item (`xiao_arxiv_fixed.tex`) | Formalized Declaration(s) (`Papers.arxiv_2608_05711` / `PaperLib`) |
|:--- |:--- |
| Section 1, `(1.2)`–`(1.4)` | `minkowskiPhi`, `minkowskiPhiInv`, `abs_minkowskiPhiInv_lt_one`, `IsMinkowskiMixedSol`, `IsPositiveMinkowskiMixedSol` |
| Section 1, `(H1)`–`(H5)` | `IsSemipositoneNonlinearity`, `HasOriginSuperlinearBound`, `HasUnitSublinearBound`, `HasOriginSublinearBound`, `HasUnitSuperlinearBound` |
| Section 1, Theorem 1.1 (`(1.5)`) | `exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear`, `exists_positiveMinkowskiMixedSol_of_unitSublinearOffset` |
| Section 1, Theorem 1.2 (`(1.6)`) | `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear`, `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded` |
| Section 2, `(2.1)`–`(2.4)` & Lemma 2.1 | `minkowskiAuxH`, `IsAuxMixedSol`, `isMinkowskiMixedSol_iff_isAuxMixedSol`, `isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol` |
| Section 2, `(2.5)` & Lemma 2.2 | `ODE.mixedBvpGreen`, `ODE.mixedBvpDelta`, `ODE.mixedBvpGreen_pos`, `ODE.mixedBvpGreen_le_diag`, `ODE.mixedBvpDelta_mul_diag_le_mixedBvpGreen` |
| Section 2, Lemma 2.3 | `ODE.mixedBvpGreenOp`, `ODE.mixedBvpGreenOp_unique`, `ODE.mixedBvpDelta_mul_diag_mul_iSup_abs_mixedBvpGreenOp_le` |
| Section 2, `(2.6)`–`(2.7)` | `positiveCone`, `isProperConvexCone_positiveCone`, `nonlinearOp`, `continuousOn_nonlinearOp`, `isCompact_closure_image_nonlinearOp`, `isPositiveMinkowskiMixedSol_iff_fixedPoint_nonlinearOp` |
| Section 2, Lemma 2.4 | `IsProperConvexCone.exists_strict_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne` |
| Section 2, Lemma 2.5 | `IsProperConvexCone.exists_strict_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul` |
| Section 3, Example 3.1 (`(3.27)`) | `example31M`, `example31F`, `isSemipositoneNonlinearity_example31F`, `hasOriginSuperlinearBound_example31F`, `hasUnitSublinearBound_example31F`, `example31_ineq_15`, `example31_exists_positive_solution` |
