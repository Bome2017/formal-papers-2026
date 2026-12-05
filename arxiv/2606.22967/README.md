# Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation (`arXiv:2606.22967v1`)

Lean 4 formalization of Ivan Kryven and Elena Magnanini, *Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation*, `arXiv:2606.22967v1` (`arXiv math.AP`, 2026), built on the shared coagulation and Mercer-kernel framework in `PaperLib.Analysis.Coagulation.*`.

## Formalization Notes

The notes below record the four statement, normalization, and spectral discrepancies in the compiled source of Ivan Kryven and Elena Magnanini, *Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation* (`arXiv:2606.22967v1`, `main.tex`). Every item below is accompanied by a machine-checked counterexample on a classical spatial Smoluchowski trajectory (`PreGelationSystem`) or continuous-time reversible Markov semigroup in `Papers/arxiv_2606_22967/Errata.lean` and `Papers/arxiv_2606_22967/ErrataSpectral.lean`.

### 1. Section 3, Corollary 3.9 (`main.tex` lines 660--664) — Constant Row Sums vs. Row-Stochasticity

- **Compiled claim (`arXiv:2606.22967v1`)**: On finite $\mathcal{S}$, the uniform distribution $p_0(x) = \lvert \mathcal{S} \rvert^{-1}$ is stated to be a fixed point of the replicator equation "if and only if $G$ is row-stochastic, that is $\sum_{y \in \mathcal{S}} G(x, y) = \sum_{y \in \mathcal{S}} G(x', y)$ for all $x, x' \in \mathcal{S}$."
- **Note**: The displayed constant-row-sum identity $\sum_{y \in \mathcal{S}} G(x, y) = \sum_{y \in \mathcal{S}} G(x', y)$ is the exact necessary and sufficient condition for $p_0(x) = \lvert \mathcal{S} \rvert^{-1}$ to satisfy $p_0(x)((G p_0)(x) - \alpha(0)) = 0$ (and hence $p_t \equiv p_0$). Standard row-stochasticity ($\sum_y G(x, y) = 1$) requires normalizing by the common positive row sum $c > 0$ ($c^{-1} G$), whereas any strictly positive constant-row-sum kernel with $c \neq 1$ still has uniform stationary profile without being row-stochastic.
- **Counterexample and formalization**: `Papers.arxiv_2606_22967.counterexample_uniform_stationary_not_rowStochastic` in `Papers/arxiv_2606_22967/Errata.lean` constructs a strictly positive classical trajectory `sys : PreGelationSystem (Fin 2)` with $G \equiv 1 > 0$ (common row sum $c = 2 \neq 1$) and $p_0 = (1/2, 1/2)$ such that $p_t \equiv p_0$ on $[0, t_{\mathrm{gel}})$ while `¬ ProbabilityTheory.IsStochasticMatrix (Matrix.of G)`. The sharp constant-row-sum equivalence (together with `c⁻¹ * G` row-stochasticity for `c > 0`) is proved in `Papers/arxiv_2606_22967/Replicator.lean` (`PreGelationSystem.uniform_fixed_point_iff_constant_row_sum` and `uniform_stationary_rescaled_stochastic`).

### 2. Section 3.1, Example 3.12 (Translation-Invariant Kernel on $\mathbb{Z}/L\mathbb{Z}$, `main.tex` lines 720--755) — Unitary Discrete Fourier Transform $\sqrt{L}$ Normalization

- **Compiled claim (`arXiv:2606.22967v1`)**: Using the unitary discrete Fourier transform $\hat{g}(k) = L^{-1/2} \sum_{\Delta \in \mathcal{S}} g(\Delta) e^{-2 \pi \mathrm{i} k \Delta / L}$ on $\mathcal{S} = \mathbb{Z}/L\mathbb{Z}$ and the feature map $\Phi(x) = L^{-1/4}(\sqrt{\hat{g}(k)} e^{2 \pi \mathrm{i} k x / L})_{k \in \mathcal{S}}$, the example writes
  $$
    \alpha(t) = \sum_{k \in \mathcal{S}} \hat{g}(k) \, \lvert \widehat{p_t}(k) \rvert^2,
    \qquad
    \alpha_{\max} = \max_{k \in \mathcal{S}} \hat{g}(k),
  $$
  and deduces $\bigl(M_2(0) \max_k \hat{g}(k)\bigr)^{-1} \le t_{\mathrm{gel}} \le \bigl(M_2(0) \sum_k \hat{g}(k)\lvert\widehat{p_0}(k)\rvert^2\bigr)^{-1}$.
- **Note**: Under the stated unitary normalization $\hat{f}(k) = L^{-1/2} \sum_{x \in \mathcal{S}} f(x) e^{-2 \pi \mathrm{i} k x / L}$, Plancherel's identity introduces a factor of $\sqrt{L}$:
  $$
    \alpha(t) = \sqrt{L} \sum_{k \in \mathcal{S}} \hat{g}(k) \, \lvert \widehat{p_t}(k) \rvert^2,
    \qquad
    \alpha_{\max} = G(0, 0) = g(0) = \frac{1}{\sqrt{L}} \sum_{k \in \mathcal{S}} \hat{g}(k)
    \le \sqrt{L} \max_{k \in \mathcal{S}} \hat{g}(k).
  $$
  Consequently, both unscaled formulas and both unscaled gelation-time inequalities fail when $L \ge 2$ and $\hat{g}$ is nonconstant (because $\sum_k \lvert \widehat{p_t}(k) \rvert^2 = \sum_x p_t(x)^2 \le 1$, with Dirac distributions achieving $1/L$ in every Fourier mode rather than concentrating weight $1$ on $\arg\max_k \hat{g}(k)$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2606_22967.counterexample_cyclicKernel_dft_scaling_ZModFour` in `Papers/arxiv_2606_22967/Errata.lean` constructs a strictly positive kernel $G(x, y) = g(x - y) \ge 1 > 0$ on $\mathbb{Z}/4\mathbb{Z}$ ($g(0) = 5$, $g(1) = g(2) = g(3) = 1$, strictly positive DFT $\hat{g}(0) = 4$, $\hat{g}(1) = \hat{g}(2) = \hat{g}(3) = 2$) and a classical trajectory `sys : PreGelationSystem (ZMod 4)` starting from $p_0 = \delta_0$ ($M_2(0) = 1$), proving $\alpha(0) = 5 \ne 5/2$, $\alpha_{\max} = 5 \ne 4 = \max_k \hat{g}(k)$, and $t_{\mathrm{gel}} = 1/5 < 1/4 < 2/5$, which strictly refutes both displayed gelation-time bounds in `main.tex:748-754`.
  - `Papers.arxiv_2606_22967.counterexample_cyclicKernel_dft_scaling_ZModThree` records the $\sqrt{3}$ Plancherel scaling factor on $\mathbb{Z}/3\mathbb{Z}$.
  - `PreGelationSystem.cyclicKernel_gelation` in `Papers/arxiv_2606_22967/Examples.lean` formalizes the exact $\sqrt{L}$-normalized formulas and bounds.

### 3. Section 3.1, Example 3.13 (`main.tex` lines 758--803) — Symmetrized Markov Semigroup Conjugation

- **Compiled claim (`arXiv:2606.22967v1`)**: For a reversible Markov semigroup $(P_s)_{s > 0}$ with reversible measure $\pi$ ($\pi(x) P_s(x, y) = \pi(y) P_s(y, x)$), the example sets $G(x, y) := P_s(x, y) / \sqrt{\pi(x) \pi(y)}$ and asserts that $G$ is symmetric positive semidefinite with orthonormal $\ell^2(\mathcal{S})$ eigenbasis $(\psi_k)$ and eigenvalues $\lambda_k^s \in [0, 1]$.
- **Note**: Detailed balance gives
  $$
    \frac{P_s(y, x)}{\sqrt{\pi(y)\pi(x)}} = \frac{\pi(x)}{\pi(y)} \frac{P_s(x, y)}{\sqrt{\pi(x)\pi(y)}},
  $$
  so $P_s(x, y) / \sqrt{\pi(x) \pi(y)}$ fails symmetry whenever $P_s(x, y) > 0$ and $\pi(x) \neq \pi(y)$ (hence cannot be a Mercer kernel), and its entries/eigenvalues need not remain bounded by $1$ (e.g., at $x = y$, $P_s(x, x)/\pi(x) > 1$ whenever $P_s(x, x) > \pi(x)$). The symmetric, positive semidefinite unitary conjugation between $\ell^2(\pi)$ and $\ell^2(\mathcal{S})$ with eigenvalues $\lambda_k^s \in [0, 1]$ and diagonal entries $S_s(x, x) = P_s(x, x) \le 1$ is
  $$
    S_s(x, y) = \sqrt{\frac{\pi(x)}{\pi(y)}} \, P_s(x, y).
  $$
- **Counterexample and formalization**:
  - `Papers.arxiv_2606_22967.counterexample_continuous_semigroup_asymMarkovKernel_not_mercer` in `Papers/arxiv_2606_22967/Errata.lean` constructs a full continuous-time strictly positive reversible Markov semigroup $(P_s)_{s \ge 0}$ on `Fin 2` ($P_0 = I$, $P_{s+t} = P_s P_t$, stationary $\pi = (1/3, 2/3)$) and shows that at every $s > 0$, `asymMarkovKernel (P s) π` fails symmetry, fails `IsMercerKernel`, and satisfies `1 < asymMarkovKernel (P s) π 0 0`, while `symmMarkovKernel (P s) π` is strictly positive, symmetric, bounded by $1$, Mercer, and drives a classical `PreGelationSystem (Fin 2)`.
  - `Papers.arxiv_2606_22967.counterexample_asymMarkovKernel_not_mercer` verifies the same separation on the rational semigroup square $P = P_{1/2}^2$.
  - `PreGelationSystem.symmMarkovKernel_general_bounds` and `PreGelationSystem.symmMarkovKernel_spectral_gelation` in `Papers/arxiv_2606_22967/Examples.lean` formalize the corrected kernel $S_s$.

### 4. Section 3.1, Example 3.13 (`main.tex` lines 282, 765--798) — Eigenbasis Expansion on Countably Infinite Site Spaces

- **Compiled claim (`arXiv:2606.22967v1`)**: Throughout Section 2 (`main.tex:282`), $\mathcal{S}$ may be finite or countably infinite; Example 3.13 asserts without restricting $\mathcal{S}$ to be finite that the symmetrized Markov semigroup kernel admits an orthonormal eigenbasis $(\psi_k)_{k \in K}$ of $\ell^2(\mathcal{S})$ with eigenvalues $\lambda_k^s \in [0, 1]$ and spectral expansion $G(x, y) = \sum_{k \in K} \lambda_k^s \psi_k(x) \psi_k(y)$.
- **Note**: On a countably infinite site space $\mathcal{S}$, a strictly positive reversible Markov semigroup $(P_s)_{s > 0}$ need not be compact on $\ell^2(\mathcal{S})$ and can have purely continuous spectrum with no $\ell^2(\mathcal{S})$ eigenvectors at all.
- **Counterexample & Scope**:
  - `Papers.arxiv_2606_22967.counterexample_semigroup_Z_no_l2_eigenvector` in `Papers/arxiv_2606_22967/ErrataSpectral.lean` constructs the continuous-time simple symmetric random walk semigroup `rwSemigroup` on $\mathcal{S} = \mathbb{Z}$, proves $P_0 = I$, $P_{s+t} = P_s P_t$, row-sum $1$, reversibility with respect to $\pi \equiv 1$, strict positivity $P_s(x, y) > 0$ ($s > 0$), and Mercer status (driving a classical `PreGelationSystem ℤ`), and proves via Fourier transformation on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ that for every $s > 0$ and $\mu \in \mathbb{R}$, no nonzero $f \in \ell^2(\mathbb{Z})$ satisfies $\sum_{y \in \mathbb{Z}} S_s(x, y) f(y) = \mu f(x)$ (and hence no $\ell^2(\mathbb{Z})$ orthonormal eigenbasis exists).
  - Accordingly, in `Papers/arxiv_2606_22967/Examples.lean`, `PreGelationSystem.symmMarkovKernel_general_bounds` proves $\alpha_{\max} = \sup_x P_s(x, x) \le 1$ for arbitrary countable $\mathcal{S}$, while `PreGelationSystem.symmMarkovKernel_spectral_gelation` establishes the orthonormal eigenbasis decomposition and three-tier spectral gelation bounds under `[Fintype S]`.

## Source & Attribution

- **Title**: *Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation*
- **Author(s)**: Ivan Kryven, Elena Magnanini
- **Copyright**: Copyright © 2026 Ivan Kryven, Elena Magnanini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22967 (`arXiv:2606.22967v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, assumptions, remarks, propositions, theorems, corollaries, and examples in `main.tex` (`arXiv:2606.22967v1`, lines 1--1288) — subject to the explicit scope notes below — are formalized inside `namespace Papers.arxiv_2606_22967` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s and **zero** external axioms or megatheorems:

- **Maximal pre-gelation existence (`main.tex` lines 338--343)**: the Norris-type pre-gelation existence, uniqueness, and second-moment blow-up theorem (`exists_unique_preGelationSystem`) is proved from first principles via finite-mass-cutoff truncated systems (`Coagulation.spatialCoag_maximal_existence`) under $M_4(0) < \infty$ (automatically satisfied for normalized monodisperse initial data in `exists_unique_preGelationSystem_of_monodisperse`), so fourth-moment Grönwall propagation supplies the uniform size-series tail control (`HasSizeSeriesUniformControl`) used for term-by-term differentiation of $m_2(x, t)$. Unconditional local existence on $[0, (e B)^{-1})$ for monodisperse data is proved in `Coagulation.spatialRecSeq_isSpatialCoagSol_local`.
- **Example 3.13 spectral scope**: the general Mercer diagonal bound $\alpha_{\max} = \sup_x P_s(x, x) \le 1$ (`PreGelationSystem.symmMarkovKernel_general_bounds`) holds for arbitrary countable site spaces $\mathcal{S}$, whereas the orthonormal $\ell^2(\mathcal{S})$ eigenbasis expansion and spectral gelation bounds (`PreGelationSystem.symmMarkovKernel_spectral_gelation`) are scoped to finite site spaces `[Fintype S]` because a reversible Markov semigroup on countably infinite $\mathcal{S}$ can fail to have any $\ell^2$ eigenvector (witnessed on $\mathcal{S} = \mathbb{Z}$ in `ErrataSpectral.lean`).
- **Asymptotic KKT remark (`main.tex` lines 666--671)**: the instantaneous mass-gain/mass-loss sign law (`PreGelationSystem.rescaledProfile_deriv_sign`) is formalized, while the prose remark citing Hofbauer--Sigmund for $\tau \to \infty$ convergence of $p_\tau$ to stationary KKT points of $V(q)$ is omitted.
- **Statement, normalization, and spectral discrepancies**: four discrepancies in `arXiv:2606.22967v1` are repaired and documented with machine-checked counterexamples in `## Formalization Notes`.

## Module Map

- **`Papers.arxiv_2606_22967`** ([`Papers/arxiv_2606_22967.lean`](Papers/arxiv_2606_22967/)): root export module importing all seven paper modules.
- **`Papers.arxiv_2606_22967.Defs`** ([`Defs.lean`](Papers/arxiv_2606_22967/Defs.lean)): Section 2 general placement equation (Eq. (2.1)), multiplicative size-space kernel (Eqs. (2.5)--(2.6)), normalized monodisperse initial data (Eq. (2.2)), moments (Eq. (2.3)), gelation time (Definition 2.1, Eq. (2.4)), moment-control assumptions `(A1)` and `(A2)` (Assumption 2.2), Remark 2.3 and single-site reduction, maximal classical trajectory bundle `PreGelationSystem`, existence/uniqueness `exists_unique_preGelationSystem`, and joint non-vacuous `Fin 2` trajectory `samplePreGelationSystemFinTwo`.
- **`Papers.arxiv_2606_22967.Moments`** ([`Moments.lean`](Papers/arxiv_2606_22967/Moments.lean)): Section 3 Proposition 3.1 (local and global mass conservation Eq. (3.1), local and global second-moment ODEs Eqs. (3.2)--(3.3), third- and fourth-moment Grönwall bounds) and Theorem 3.2 (linear triangular ODE Eq. (3.4), source Eq. (3.5), recursive Duhamel formula Eq. (3.6), uniqueness up to $t_{\mathrm{gel}}$, and Borel--Tanner specialization).
- **`Papers.arxiv_2606_22967.Riccati`** ([`Riccati.lean`](Papers/arxiv_2606_22967/Riccati.lean)): Section 3 Theorem 3.3 (normalized second-moment profile Eq. (3.7), effective rate Eq. (3.9), Riccati ODE Eq. (3.8), and integral characterization of $t_{\mathrm{gel}}$), Corollary 3.4 (Eqs. (3.10)--(3.11)), Corollary 3.5, and constant-kernel sharpness equivalence.
- **`Papers.arxiv_2606_22967.Replicator`** ([`Replicator.lean`](Papers/arxiv_2606_22967/Replicator.lean)): Section 3 Definition 3.6 (Eq. (3.12)), Kolmogorov--Aronszajn characterization, geometric barycenter Remark 3.7, Theorem 3.8 (rescaled time Eq. (3.13), replicator ODE Eq. (3.14), variance dissipation $\frac{d}{d\tau}\alpha = 2\,\mathrm{Var}_{p_\tau}(Gp_\tau) \ge 0$, simplex maximum Eq. (3.16), sharp Mercer bounds Eq. (3.15), and comparison with extrema bounds), Corollary 3.9 (stationary profiles, non-gelation when $\alpha(0) = 0$, and constant-row-sum criterion on finite site sets), and non-stationary mass-gain/mass-loss sign law (`rescaledProfile_deriv_sign`).
- **`Papers.arxiv_2606_22967.Examples`** ([`Examples.lean`](Papers/arxiv_2606_22967/Examples.lean)): Section 3.1 constant-kernel recovery, finite nonnegative linear combinations of rank-one kernels (`rankOneSumKernel`, `main.tex:708`), and Examples 3.10--3.14 (rank-one kernel, finite-dimensional feature map, cyclic translation-invariant kernel on $\mathbb{Z}/L\mathbb{Z}$, diffusion/Markov semigroup kernel, and radial kernel on a metric space) instantiated on classical `PreGelationSystem` trajectories.
- **`Papers.arxiv_2606_22967.Errata`** ([`Errata.lean`](Papers/arxiv_2606_22967/Errata.lean)): formal counterexamples and normalization witnesses for Discrepancies 1--3 (`counterexample_uniform_stationary_not_rowStochastic`, `counterexample_cyclicKernel_dft_scaling_ZModThree`, `counterexample_cyclicKernel_dft_scaling_ZModFour`, `counterexample_asymMarkovKernel_not_mercer`, `counterexample_continuous_semigroup_asymMarkovKernel_not_mercer`).
- **`Papers.arxiv_2606_22967.ErrataSpectral`** ([`ErrataSpectral.lean`](Papers/arxiv_2606_22967/ErrataSpectral.lean)): formal counterexample on $\mathcal{S} = \mathbb{Z}$ (`rwSemigroup`, `counterexample_semigroup_Z_no_l2_eigenvector`, Discrepancy 4 in `## Formalization Notes`) showing that a strictly positive reversible Mercer Markov semigroup on a countably infinite space need not admit any $\ell^2$ eigenvector.
