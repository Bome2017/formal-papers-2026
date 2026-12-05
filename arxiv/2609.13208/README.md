# Formalization of `arXiv:2609.13208`

## Formalization Notes

The notes below record three mathematical discrepancies identified in Keshav Raj Acharya (listed as Keshav Acharya in `main.tex`), *"H-integrable solutions to 2d dimensional canonical systems"* (`arXiv:2609.13208v1`, `main.tex`), together with compiling Lean 4 counterexamples in [Papers/arxiv_2609_13208/ErrataCounterexamples.lean](Papers/arxiv_2609_13208/ErrataCounterexamples.lean) and sharp amended theorems in [Papers/arxiv_2609_13208/GronwallAndIdentities.lean](Papers/arxiv_2609_13208/GronwallAndIdentities.lean) and [Papers/arxiv_2609_13208/DimensionAndOptimality.lean](Papers/arxiv_2609_13208/DimensionAndOptimality.lean).

---

### 1. Lemma 2.1 (`main.tex:112–122`): Integral Grönwall Inequality Without Monotonicity of $v$

- **Source statement**: For $a < b$, continuous $u : [a, b] \to [0, \infty)$, nonnegative $\alpha \in L^1([a, b])$, and absolutely continuous $v : [a, b] \to \mathbb{R}$, if
  $$u(t) \le v(t) + \int_a^t \alpha(s)\,u(s)\,ds \qquad (t \in [a, b]),$$
  then $u(t) \le v(t) \exp\!\bigl(\int_a^t \alpha(s)\,ds\bigr)$ for all $t \in [a, b]$.
- **Note**: Without assuming $v$ is nondecreasing on $[a, b]$ (or applying integration by parts to obtain $u(t) \le v(t) + \int_a^t v(s)\alpha(s)\exp(\int_s^t \alpha(r)\,dr)\,ds$), the pointwise bound $u(t) \le v(t)\exp(\int_a^t \alpha(s)\,ds)$ can fail when $v$ decreases.
- **Counterexample (`gronwall_counterexample_nonmonotone` in [Papers/arxiv_2609_13208/ErrataCounterexamples.lean](Papers/arxiv_2609_13208/ErrataCounterexamples.lean))**: On $[a, b] = [0, 1]$, set $u(t) = 1$, $\alpha(t) = 1$, and $v(t) = 1 - t$ (Lipschitz, hence absolutely continuous). Then $u(t) = 1 = (1 - t) + \int_0^t 1\,ds = v(t) + \int_0^t \alpha(s)\,u(s)\,ds$ holds for all $t \in [0, 1]$, yet at $t = 1$ we have $u(1) = 1 > 0 = v(1)\exp(\int_0^1 1\,ds)$.
- **Amended formalization (`gronwall_integral_of_monotoneOn` in [Papers/arxiv_2609_13208/GronwallAndIdentities.lean](Papers/arxiv_2609_13208/GronwallAndIdentities.lean))**: Assumes `MonotoneOn v (Icc a b)` and proves $u(t) \le v(t)\exp(\int_a^t \alpha(s)\,ds)$ for all $t \in [a, b]$.

---

### 2. Theorem 2.6 (`main.tex:319–332`): Limit-Point Dimension Bound $\dim_{\mathbb{C}} \mathcal{S} \le d$

- **Source statement**: *"$\mathcal{S}$ is an isotropic subspace of $\mathbb{C}^{2d}$. If $\operatorname{trace} H = 1$, then $\dim \mathcal{S} \le d$."*
- **Note**: In lines 328–331 of `main.tex`, the proof defines $\phi(y_1, y_2) = \lim_{N \to \infty} y_1(N, z)^* J y_2(N, z) - (z - \bar{z}) \int_0^\infty y_1(t, z)^* H(t) y_2(t, z)\,dt$ and asserts both $\phi(y_1, y_2) = \overline{\phi(y_2, y_1)}$ and $\overline{\phi(y_2, y_1)} = -\lim_{N \to \infty} y_1(N, z)^* J y_2(N, z) - (\bar{z} - z)\int_0^\infty y_1(t, z)^* H(t) y_2(t, z)\,dt$. Because $J^* = -J$ and $\overline{z - \bar{z}} = \bar{z} - z = -(z - \bar{z})$, taking the conjugate of $\phi(y_2, y_1)$ negates **both** terms, yielding $\overline{\phi(y_2, y_1)} = -\phi(y_1, y_2)$ rather than $+\phi(y_1, y_2)$. Consequently, the boundary term $\lim_{N \to \infty} y_1(N, z)^* J y_2(N, z)$ need not vanish in general, and $\dim_{\mathbb{C}} \mathcal{S}$ can exceed $d$ (in particular, limit-circle systems have $\dim_{\mathbb{C}} \mathcal{S} = 2d > d$).
- **Counterexample (`not_isLimitPointAtTop_rankOneDiagH2` in [Papers/arxiv_2609_13208/ErrataCounterexamples.lean](Papers/arxiv_2609_13208/ErrataCounterexamples.lean))**: For $d = 2$ and $z = i$, take the constant rank-one trace-normed Hamiltonian $H(t) = \operatorname{diag}(1, 0, 0, 0)$. Since $(JH)^2 = 0$, the fundamental matrix is $Y(t, i) = I - i t J H$, so $H(t) Y(t, i) c = c_1 e_1$. Hence $\mathcal{S} = \{c \in \mathbb{C}^4 : c_1 = 0\}$ has $\dim_{\mathbb{C}} \mathcal{S} = 3 > 2 = d$ and is not $J$-isotropic (as $\langle e_2, J e_4 \rangle = 1 \ne 0$).
- **Amended formalization (`isJIsotropic_hIntegrableSubspace_iff_boundary_eq`, `finrank_hIntegrableSubspace_le_of_boundary_eq`, and `isLimitPointAtTop_of_boundary_eq` in [Papers/arxiv_2609_13208/DimensionAndOptimality.lean](Papers/arxiv_2609_13208/DimensionAndOptimality.lean))**: Proves the exact equivalence that $\mathcal{S}$ is $J$-isotropic if and only if
  $$\lim_{N \to \infty} \langle Y(N, z) c_1, J Y(N, z) c_2 \rangle = (z - \bar{z}) \int_0^\infty \langle Y(t, z) c_1, H(t) Y(t, z) c_2 \rangle\,dt \qquad (\forall c_1, c_2 \in \mathcal{S}),$$
  and deduces $\dim_{\mathbb{C}} \mathcal{S} \le d$ (`IsLimitPointAtTop hH z`).

---

### 3. Theorem 2.7 (`main.tex:335–394`): Coercive Rank-$d$ Subspace Without Definiteness of the System

- **Source statement**: Suppose $S \subset \mathbb{C}^{2d}$ is a rank-$d$ subspace and there exist $\delta > 0$ and $T \ge 0$ such that $v^* H(t) v \ge \delta \|v\|^2$ for all $v \in S$ and a.e. $t \ge T$. Then $\dim \mathcal{S} = d$, and any solution $u(t)$ with a nonzero component along $S^\perp$ satisfies $\int_0^\infty u(t)^* H(t) u(t)\,dt = \infty$.
- **Note**: Two steps in the proof (`main.tex:354` and `main.tex:380`) assume more than the stated hypotheses:
  1. Line 354 states *"Since $Y(t) v$ is $H$-integrable for every $v \in S$"*, which is not implied by $v^* H(t) v \ge \delta \|v\|^2$ on $S$ (for example, $H(t) = \frac{1}{2d} I_{2d}$ is coercive on every $d$-dimensional subspace $S$, yet has $\mathcal{S} = \{0\}$ for $z = i$).
  2. Line 380 asserts that $H(t)$ has rank at most $d$ a.e., whereas the theorem only assumes $\operatorname{tr} H(t) = 1$ and $v^* H(t) v \ge \delta \|v\|^2$ on $S$. Even when $\operatorname{rank} H(t) = 1 \le d$, solutions starting in $S^\perp$ can lie in $\ker H(t)$ and have zero $H$-energy.
- **Counterexample (`isHIntegrable_solOfVec_cOrth` in [Papers/arxiv_2609_13208/ErrataCounterexamples.lean](Papers/arxiv_2609_13208/ErrataCounterexamples.lean))**: For $d = 1$ and $z = i$, take $H(t) = \operatorname{diag}(1, 0)$ (trace-normed, positive semidefinite) and $S = \operatorname{span}_{\mathbb{C}}\{e_1\}$ ($\dim_{\mathbb{C}} S = 1 = d$). Then $v^* H(t) v = \|v\|^2$ for all $v \in S$ and $t \ge 0$, yet the nonzero orthogonal initial vector $c = e_2 \in S^\perp$ satisfies $H(t) c = 0$, giving the constant solution $u(t) = e_2$ with $\int_0^\infty u(t)^* H(t) u(t)\,dt = 0 < \infty$.
- **Amended formalization ([Papers/arxiv_2609_13208/DimensionAndOptimality.lean](Papers/arxiv_2609_13208/DimensionAndOptimality.lean))**:
  - `posDefOn_tailGram_of_coercive`: if $S \subseteq \mathcal{S}$ and $H(t)$ is coercive on $S$ for a.e. $t \ge T$, then $\int_T^\infty (Y(t, z) c)^* H(t) (Y(t, z) c)\,dt > 0$ for every nonzero $c \in S$.
  - `not_isHIntegrable_of_coercive_of_not_integrableOn_norm_sq`: if $u(t) \in S$ on $[T, \infty)$ and $\int_T^\infty \|u(t)\|^2\,dt = \infty$, then $\int_0^\infty u(t)^* H(t) u(t)\,dt = \infty$.
  - `finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le` and `not_isHIntegrable_of_starProjection_ne_zero`: if $S \subseteq \mathcal{S}$ has $\dim_{\mathbb{C}} S = d$ and the system is in the limit-point case $\dim_{\mathbb{C}} \mathcal{S} \le d$, then $\mathcal{S} = S$, $\dim_{\mathbb{C}} \mathcal{S} = d$, and every trajectory whose initial vector has a nonzero orthogonal projection onto $S^\perp$ fails to be $H$-integrable.

## Source & Attribution

- **Title**: *H-integrable solutions to 2d dimensional canonical systems*
- **Author(s)**: Keshav Raj Acharya (listed as Keshav Acharya in `main.tex`)
- **Copyright**: Copyright © 2026 Keshav Raj Acharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13208 (`arXiv:2609.13208v1`; arXiv math.DS, submitted 2026-08-22, updated 2026-09-15; manuscript dated March 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository contains a complete, `sorry`-free Lean 4 formalization of Keshav Raj Acharya's paper *"H-integrable solutions to 2d dimensional canonical systems"* (`arXiv:2609.13208v1`, source file `main.tex`), placed inside the namespace `Papers.arxiv_2609_13208` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper investigates $2d$-dimensional canonical differential systems
$$J u'(t) = z H(t) u(t), \qquad t \in [0, \infty),$$
where $J = \begin{pmatrix} 0 & I_d \\ -I_d & 0 \end{pmatrix}$ is the canonical $2d \times 2d$ complex symplectic matrix, $z \in \mathbb{C}$ is the spectral parameter, and $H(t)$ is a locally integrable $2d \times 2d$ positive semidefinite matrix satisfying the trace-normalization $\operatorname{tr} H(t) = 1$ for almost every $t \ge 0$.

## Module Map

| Module | Source Reference | Key Formalized Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2609_13208.lean](Papers/arxiv_2609_13208/) | Full paper | Top-level module re-exporting all five formalization modules. |
| [Papers/arxiv_2609_13208/Defs.lean](Papers/arxiv_2609_13208/Defs.lean) | Equation (1.1), Section 2 preliminaries, Definition 2.8 (`main.tex:69–111, 278–282, 397`) | `J`, `IsTraceNormedHamiltonian`, `IsCanonicalSolution`, `IsFundamentalMatrix`, global `fundMatrix` and `isUnit_fundMatrix`, `IsHIntegrable`, `hIntegrableSubspace` ($\mathcal{S}$), `IsLimitCircleAtTop`, `IsLimitPointAtTop`. |
| [Papers/arxiv_2609_13208/GronwallAndIdentities.lean](Papers/arxiv_2609_13208/GronwallAndIdentities.lean) | Lemma 2.1, Lemma 2.2, Lemma 2.3, Equation (2.4) (`main.tex:112–162, 284–290`) | `gronwall_integral_of_monotoneOn` (amended Lemma 2.1), `norm_fundMatrix_le_exp_integral` & `exists_constants_norm_fundMatrix_le` (Lemma 2.2), `gramMatrixR` ($Q_R$), `ae_hasDerivAt_conjTranspose_fundMatrix_mul_J_mul` & `conjTranspose_fundMatrix_mul_J_mul_sub` (Lemma 2.3), `lagrange_identity_solOfVec`, `exists_tendsto_inner_J_solOfVec_of_isHIntegrable`. |
| [Papers/arxiv_2609_13208/ExistenceHIntegrable.lean](Papers/arxiv_2609_13208/ExistenceHIntegrable.lean) | Lemma 2.4, Theorem 2.5 (`main.tex:164–276`) | `rayleighFuncR` ($\varphi_R$), `exists_isMinOn_sphere_rayleighFuncR`, `lambdaMinR` ($\lambda_{\min}(R)$), `lambdaMinR_le_inv_two_mul_im`, `exists_nontrivial_hIntegrable_solution`, `hIntegrableSubspace_ne_bot`. |
| [Papers/arxiv_2609_13208/DimensionAndOptimality.lean](Papers/arxiv_2609_13208/DimensionAndOptimality.lean) | Symplectic isotropic preliminaries, Theorem 2.6, Theorem 2.7 (`main.tex:294–394`) | `IsJIsotropic`, `jSympOrth`, `finrank_le_of_isJIsotropic` ($\dim_{\mathbb{C}} W \le d$), `isJIsotropic_hIntegrableSubspace_iff_boundary_eq` & `isLimitPointAtTop_of_boundary_eq` (amended Theorem 2.6), `not_isLimitPointAtTop_of_isLimitCircleAtTop`, `posDefOn_tailGram_of_coercive` & `finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le` & `not_isHIntegrable_of_starProjection_ne_zero` (amended Theorem 2.7). |
| [Papers/arxiv_2609_13208/ErrataCounterexamples.lean](Papers/arxiv_2609_13208/ErrataCounterexamples.lean) | Counterexamples to unamended Lemma 2.1, Theorem 2.6, Theorem 2.7 | `gronwall_counterexample_nonmonotone`, `not_isLimitPointAtTop_rankOneDiagH2`, `isHIntegrable_solOfVec_cOrth`. |

## Mathematical Scope & Source Clarifications

Every compiled definition, lemma, and theorem in `main.tex` is formalized under standard Lean axioms. Three statements in the source manuscript omit hypotheses needed for their conclusions to hold in full generality:

1. **Lemma 2.1 (Integral Grönwall inequality, `main.tex:112–122`)**: requires the inhomogeneous term $v : [a, b] \to \mathbb{R}$ to be monotone nondecreasing on $[a, b]$. Formalized in its sharp form as `gronwall_integral_of_monotoneOn` and demonstrated necessary via `gronwall_counterexample_nonmonotone`.
2. **Theorem 2.6 ($J$-isotropy and limit-point bound $\dim_{\mathbb{C}} \mathcal{S} \le d$, `main.tex:319–332`)**: holds precisely when the asymptotic boundary symplectic inner product matches the $H$-energy integral, $\lim_{N \to \infty} \langle Y(N,z)c_1, J Y(N,z)c_2\rangle = (z - \bar{z}) \int_0^\infty \langle Y(t,z)c_1, H(t) Y(t,z)c_2\rangle\,dt$ for all $c_1, c_2 \in \mathcal{S}$. Formalized as `isJIsotropic_hIntegrableSubspace_iff_boundary_eq` and `isLimitPointAtTop_of_boundary_eq`, with a rank-one $d=2$ counterexample (`not_isLimitPointAtTop_rankOneDiagH2`) showing $\dim_{\mathbb{C}} \mathcal{S} = 3 > d$ without the boundary matching condition.
3. **Theorem 2.7 (Sharpness $\dim_{\mathbb{C}} \mathcal{S} = d$ and divergence on $S^\perp$, `main.tex:335–394`)**: holds when $S \subseteq \mathcal{S}$ is a coercive $d$-dimensional subspace and the system is in the limit-point case $\dim_{\mathbb{C}} \mathcal{S} \le d$. Formalized as `finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le` and `not_isHIntegrable_of_starProjection_ne_zero`, with a rank-one $d=1$ counterexample (`isHIntegrable_solOfVec_cOrth`) showing that coercivity on $S$ alone allows a zero-energy $H$-integrable solution starting in $S^\perp$.

See `## Formalization Notes` for full mathematical details and exact line references.
