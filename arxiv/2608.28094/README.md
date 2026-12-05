# A Tight Analysis of Khatri-Rao Oblivious Subspace Embeddings (`arXiv:2608.28094`)

This directory contains a complete Lean 4 (`v4.36.0`) formalization of Lorenzo Beretta and
Cameron Musco, *A Tight Analysis of Khatri-Rao Oblivious Subspace Embeddings* (`arXiv:2608.28094`).
Every definition, lemma, proposition, observation, imported theorem (including sub-Gaussian moment
bounds, Lieb's concavity theorem, Tropp's master MGF bound, and Tropp's Matrix Chernoff upper and
lower tail bounds), and the main oblivious subspace embedding theorem is proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Tight Analysis of Khatri-Rao Oblivious Subspace Embeddings*
- **Author(s)**: Lorenzo Beretta, Cameron Musco
- **Copyright**: Copyright © 2026 Lorenzo Beretta, Cameron Musco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28094 (`arXiv:2608.28094`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2608_28094` and are re-exported by
[`Papers/arxiv_2608_28094.lean`](Papers/arxiv_2608_28094/). Upstream carriers are reused directly
from `Mathlib`, `TauCeti`, and `PaperLib`:

- `Matrix.khatriRao` / `Matrix.piKhatriRao` from `PaperLib.LinearAlgebra.Matrix.CrossApproximation`
- `ProbabilityTheory.IsSubgaussianVec` from `PaperLib.Statistics.HighDimensional.SubgaussianProcess`
- `ProbabilityTheory.HasSubgaussianMGF` from `Mathlib.Probability.Moments.SubGaussian` and moment
  helpers from `TauCeti.Probability.Moments.SubGaussian`
- Matrix functional calculus, Loewner order, operator norm, Klein's inequality, and data-processing
  inequality for Umegaki relative entropy from `TauCeti.Analysis.Matrix.{StrongSubadditivity,Entropy,Order,Exponential.Log,FunctionalCalculus,L2OpNorm,Eigenvalues.Basic,Eigenvalues.OperatorNorm}`

### Modules

- [`Defs.lean`](Papers/arxiv_2608_28094/Defs.lean): Khatri-Rao product and sketch matrix (`khatriRao`, `piKhatriRao`,
  `piKroneckerVec`, `khatriRaoSketch`), oblivious subspace embeddings
  (`IsObliviousSubspaceEmbedding`), isotropic random vectors (`IsIsotropicVec`), sub-Gaussian
  `ψ₂`-norm (`HasSubgaussianPsi2`, `HasSubgaussianPsi2Vec`), orthonormal columns
  (`HasOrthonormalCols`), expected matrices (`expectedMatrix`), and Loewner / spectral bridges.
- [`Isotropy.lean`](Papers/arxiv_2608_28094/Isotropy.lean): Isotropy of Kronecker products (Lemma 2.1), columnwise
  independence and isotropy of Khatri-Rao sketches (Observation 2.2), and orthonormal projection
  isotropy.
- [`ChaosTail.lean`](Papers/arxiv_2608_28094/ChaosTail.lean): Sub-Gaussian moment bounds (Imported Theorem 1) plus
  mean-zero sharpness witness, multilinear sub-Gaussian chaos moment bound (Lemma 2.4), and
  stretched-exponential upper tail bound for `‖Uᵀ φ‖₂²` (Proposition 2.3).
- [`LiebConcavity.lean`](Papers/arxiv_2608_28094/LiebConcavity.lean): Unconditional proofs of joint convexity of Umegaki
  relative entropy, Lieb's concavity theorem (`concaveOn_liebFun`), Lieb's expectation inequality,
  and Tropp's master MGF bound (`integral_re_trace_exp_sum_le`).
- [`MatrixChernoff.lean`](Papers/arxiv_2608_28094/MatrixChernoff.lean): Unconditional proofs of Tropp's Matrix Chernoff
  upper and lower tail bounds (Imported Theorem 2).
- [`MainTheorem.lean`](Papers/arxiv_2608_28094/MainTheorem.lean): Truncated vectors and rank-one outer products
  (`truncVec`, `truncOuter`), truncation immateriality (Observation 2.5), layer-cake tail integral
  and truncated expectation bounds (Lemma 2.6), Matrix Chernoff concentration of the truncated
  average (Lemma 2.7), and Theorem 1.3 (`khatriRao_ose`, `khatriRao_ose_of_isSubgaussianVec`,
  `khatriRao_ose_fin`, and `khatriRao_ose_literal_log` recovering the literal unshifted
  `log(k / (ε δ))` factor for `2 ≤ k / (ε δ)` and literal `d^(C' d)` for `2 ≤ d`).
- [`Witnesses.lean`](Papers/arxiv_2608_28094/Witnesses.lean): Concrete sharpness counterexample for the unshifted
  logarithmic factor at `k = 1` (`not_khatriRao_ose_literal_log_unrestricted`) and a non-degenerate
  intended-domain joint non-vacuity witness (`khatriRao_ose_nonvacuous`, with `d = 2`,
  `n₁ = n₂ = 2`, `N = 4`, `k = 2`, `ε = δ = 1/2`, and i.i.d. Rademacher `±1` factors).

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1.1 (Khatri-Rao product, `main.tex:669-682`) | `khatriRao`, `piKhatriRao`, `piKroneckerVec`, `khatriRaoSketch` (`Defs.lean`) |
| Definition 1.2 (Oblivious subspace embedding, `main.tex:700-708`) | `IsObliviousSubspaceEmbedding` (`Defs.lean`) |
| Theorem 1.3 / `thm: main thm` (`main.tex:730-740`) | `khatriRao_ose`, `khatriRao_ose_of_isSubgaussianVec`, `khatriRao_ose_fin`, `khatriRao_ose_literal_log` (`MainTheorem.lean`) |
| Lemma 2.1 / `lem: isotropy` (`main.tex:798-802`) | `isIsotropicVec_kronecker`, `isIsotropicVec_piKronecker` (`Isotropy.lean`) |
| Observation 2.2 (`main.tex:822-824`) | `iIndepFun_khatriRao_cols`, `isIsotropicVec_khatriRao_col` (`Isotropy.lean`) |
| Proposition 2.3 / `lem: tail` (`main.tex:832-842`) | `proj_norm_sq_tail_bound` (`ChaosTail.lean`) |
| Imported Theorem 1 / `thm: subgaussian moment` (`main.tex:858-866`) | `eLpNorm_dotProduct_le_of_hasSubgaussianPsi2Vec`, `eLpNorm_dotProduct_le_of_iIndepFun_hasSubgaussianMGF` (`ChaosTail.lean`) |
| Lemma 2.4 / `lem: chaos moment` (`main.tex:870-880`) | `chaos_moment_bound`, `chaos_moment_bound_of_hasSubgaussianPsi2Vec` (`ChaosTail.lean`) |
| Imported Theorem 2 / `thm: matrix chernoff` (`main.tex:987-1002`) | `matrix_chernoff_upper`, `matrix_chernoff_lower` (`MatrixChernoff.lean`) |
| Observation 2.5 / `obs:truncation immaterial` (`main.tex:1020-1023`) | `truncation_immaterial` (`MainTheorem.lean`) |
| Lemma 2.6 / `lem:expectation of Y_i` (`main.tex:1031-1034`) | `expectation_truncOuter_bounds` (`MainTheorem.lean`) |
| Lemma 2.7 / `lem:concentration of sum Y_i` (`main.tex:1066-1069`) | `concentration_truncOuter_avg` (`MainTheorem.lean`) |

## Formalization Notes

1. **Unshifted logarithmic factor at `k = 1` (Theorem 1.3 / `thm: main thm`, `main.tex:730-740`, `arXiv:2608.28094`)**:
   In the stated threshold $m \ge d^{O(d)} \cdot (k / \varepsilon^2) \cdot (\log(k / (\varepsilon \delta)))^{d+1}$,
   when $k = 1$ and $\varepsilon, \delta \to 1^{-}$, the factor $\log(k / (\varepsilon \delta)) = \log(1 / (\varepsilon \delta)) \to 0^{+}$,
   allowing $m = 1$ for any fixed $d$-dependent prefactor $M$. However, for every $d \ge 1$ and
   $n_1, \dots, n_d \ge 2$, the 3-point symmetric isotropic bounded sub-Gaussian coordinate
   distribution ($\pm\sqrt{10}$ with probability $1/20$ each, $0$ with probability $9/10$, universal
   variance proxy $c = 10$ and $\psi_2$-norm $K = 2\sqrt{10}$) fails the $(\varepsilon, \delta, 1)$-OSE
   guarantee at $m = 1$ for all $\varepsilon, \delta \in (0, 1)$ with probability at least $9/10$ on
   a coordinate line. This is formalized unconditionally under standard Lean axioms in
   `Papers.arxiv_2608_28094.not_khatriRao_ose_literal_log_unrestricted` (`Witnesses.lean`).
   In `MainTheorem.lean`, `Papers.arxiv_2608_28094.khatriRao_ose` (and
   `khatriRao_ose_of_isSubgaussianVec`, `khatriRao_ose_fin`) uses the shifted logarithm
   $\log(e k / (\varepsilon \delta)) \ge 1$ valid across the full parameter range $k \ge 1$,
   $\varepsilon, \delta \in (0, 1)$, while `Papers.arxiv_2608_28094.khatriRao_ose_literal_log`
   recovers the literal unshifted $(\log(k / (\varepsilon \delta)))^{d+1}$ factor whenever
   $2 \le k / (\varepsilon \delta)$ (and literal $d^{C' d}$ whenever $2 \le d$).

2. **Mean-zero assumption in restated Vershynin Lemma 3.4.2 (Imported Theorem 1 / `thm: subgaussian moment`, `main.tex:858-866`, `arXiv:2608.28094`)**:
   The statement of Imported Theorem 1 in `main.tex:858-866` quotes Vershynin's Lemma 3.4.2 and
   Proposition 2.6.1 without repeating the mean-zero hypothesis $\mathbb{E}[h_i] = 0$ on the
   independent coordinates. Without mean zero, the constant deterministic vector $h = (1, \dots, 1)$
   has independent sub-Gaussian coordinates of constant $\psi_2$-norm while
   $\|\langle a, h \rangle\|_{L_p} = n$ grows linearly rather than as $\sqrt{n} = \|a\|_2$ for
   $a = (1, \dots, 1)$, as formalized unconditionally under standard Lean axioms in
   `Papers.arxiv_2608_28094.not_subgaussian_moment_without_mean_zero` (`ChaosTail.lean`).
   The formalization provides both `eLpNorm_dotProduct_le_of_iIndepFun_hasSubgaussianMGF` (using
   `HasSubgaussianMGF`, which includes mean zero as in Vershynin Lemma 3.4.2) and
   `eLpNorm_dotProduct_le_of_hasSubgaussianPsi2Vec` (requiring only the vector sub-Gaussian
   $\psi_2$-norm `HasSubgaussianPsi2Vec`, Vershynin Definition 3.4.1, without needing coordinate
   independence or an explicit mean-zero hypothesis; all downstream results `chaos_moment_bound`,
   `proj_norm_sq_tail_bound`, and `khatriRao_ose` build on `HasSubgaussianPsi2Vec`).
