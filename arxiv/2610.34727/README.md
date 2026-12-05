# Formalization of `arXiv:2610.34727`

Lean 4 formalization of Takuma Byakuno, *"An isometric embedding of the space of non-increasing sequences with non-negative terms into the Gromov-Hausdorff space"* (`arXiv:2610.34727`, 2026-10-26).

## Formalization Notes

Notes on mathematical adjustments and clarifications identified in `ell2GHsp_20261026.tex` (`arXiv:2610.34727`, 2026-10-26) during formalization.

### 1. Cauchy Convergence of $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ and Theorem 1.1 on $c_0 \cap \overline{\ell^\infty_+}$

- **Compiled location**: `ell2GHsp_20261026.tex`, Theorem 1.1 (Section 1, lines 77–91) and Section 4 (lines 432–443).
- **Note**: For any sequence $(a_n)_{n \in \mathbb{N}} \in \overline{\ell^\infty_+}$ and $n_0 < n_1$, Section 4 establishes
  $$2\,d_{\mathrm{GH}}\!\left(P_{n_0}(a_k)_{k \in [n_0]}, P_{n_1}(a_k)_{k \in [n_1]}\right) = a_{n_0}.$$
  The argument then infers from the convergence of the bounded non-increasing sequence $(a_n)_{n \in \mathbb{N}}$ that $(P_n(a_k)_{k \in [n]})_{n \in \mathbb{N}}$ is a Cauchy sequence in the Gromov–Hausdorff space $\mathcal{M}$. However, a bounded non-increasing non-negative sequence converges to $L = \inf_{n \in \mathbb{N}} a_n \ge 0$, which need not be $0$; whenever $L > 0$, the step distance $\frac{1}{2} a_{n_0} \ge \frac{1}{2} L$ stays bounded away from $0$, so the Cauchy step fails.
- **Counterexample**: Let $a = (1, 1, 1, \dots) \in \overline{\ell^\infty_+}$. Then $a_n \ge a_m \ge 0$ for all $n < m$, yet for every $n_0 < n_1$,
  $$d_{\mathrm{GH}}\!\left(P_{n_0}(a_k)_{k \in [n_0]}, P_{n_1}(a_k)_{k \in [n_1]}\right) = \frac{1}{2} a_{n_0} = \frac{1}{2},$$
  so $(P_n(a_k)_{k \in [n]})_{n \in \mathbb{N}}$ is not a Cauchy sequence in $\mathcal{M}$ (formalized in `Papers.arxiv_2610_34727.not_cauchySeq_powGHFinClosure_constOne`).
- **Formalization**: Because $2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) = a_{n_0}$ for $n_0 < n_1$, the sequence $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in $\mathcal{M}$ if and only if $\lim_{n \to \infty} a_n = 0$ (`Papers.arxiv_2610_34727.cauchySeq_powGHFinClosure_truncate_iff`). Restricting Theorem 1.1 to the vanishing subspace $c_0 \cap \overline{\ell^\infty_+} = \{a \in \overline{\ell^\infty_+} \mid \lim_{n \to \infty} a_n = 0\}$ (`Papers.arxiv_2610_34727.VanishingNonincreasingNonnegSeq`, which contains all zero-extended finite sequences from $\overline{\mathbb{R}^n_+}$), the limit $P(a) = \lim_{n \to \infty} P_n(a|_{[n]}) \in \mathcal{M}$ exists and $\mathfrak{P}(a) = P(2a)$ is an isometric embedding into $\mathcal{M}$ (`Papers.arxiv_2610_34727.isometry_embedGH`).

### 2. Equal-Cardinality Hypothesis in Theorem 2.1 (Hall's Marriage Theorem)

- **Compiled location**: `ell2GHsp_20261026.tex`, Theorem 2.1 (Section 2, lines 153–166).
- **Note**: The source restatement of Hall's marriage theorem asserts equivalence between the Hall condition $|A| \le |\Phi[A]|$ for all $A \subseteq X$ and the existence of a bijective map $\phi : X \to Y$ contained in $\Phi \subseteq X \times Y$, omitting the necessary hypothesis $|X| = |Y|$.
- **Counterexample**: For $X = \{0\}$, $Y = \{0, 1\}$, and $\Phi = X \times Y$, every subset $A \subseteq X$ satisfies $|A| \le |\Phi[A]|$, yet no bijection $\phi : X \to Y$ exists because $|X| \ne |Y|$.
- **Formalization**: `Papers.arxiv_2610_34727.hall_bijective_of_card_eq` explicitly includes the equal-cardinality hypothesis `hcard : Fintype.card X = Fintype.card Y`. Because the paper only invokes Theorem 2.1 with $X = Y = \mathfrak{P}_n^*$ in Lemma 3.1, this repair does not affect any downstream results.

### 3. Weak vs. Strict Minimum Ordering on $\mathfrak{P}_n^*$

- **Compiled location**: `ell2GHsp_20261026.tex`, Section 3, lines 323–327.
- **Note**: In the proof of the finite-dimensional lower bound, the text selects a bijection $i : \mathfrak{P}_n^* \to [M]$ ($M = |\mathfrak{P}_n^*| = 2^n - 1$) satisfying the strict inequality $\min i^{-1}(m_0) < \min i^{-1}(m_1)$ whenever $m_0 < m_1$.
- **Counterexample**: For $n = 2$, $M = |\mathfrak{P}_2^*| = 3$, whereas $\min x \in [2] = \{0, 1\}$ takes at most two distinct values; by the pigeonhole principle no bijection $i : \mathfrak{P}_2^* \to [3]$ can satisfy strict inequality for all $m_0 < m_1$ (formalized in `Papers.arxiv_2610_34727.not_exists_strict_min_equiv_two`).
- **Formalization**: Ordering $\mathfrak{P}_n^*$ lexicographically by $(\min x, x)$ yields a bijection $i : \mathfrak{P}_n^* \simeq [M]$ satisfying weak monotonicity $m_0 \le m_1 \implies \min i^{-1}(m_0) \le \min i^{-1}(m_1)$ for every $n \in \mathbb{N}$ (`Papers.arxiv_2610_34727.exists_min_monotone_equiv`), which is sufficient for the sequences $c_k = a_{\min i^{-1}(k)}$ and $d_k = b_{\min i^{-1}(k)}$ to belong to $\overline{\mathbb{R}^M_+}$ and satisfy the rearrangement lemma (Lemma 3.3, `Papers.arxiv_2610_34727.sup_abs_sub_le_perm`).

## Source & Attribution

- **Title**: *An isometric embedding of the space of non-increasing sequences with non-negative terms into the Gromov-Hausdorff space*
- **Author(s)**: Takuma Byakuno
- **Copyright**: Copyright © 2026 Takuma Byakuno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34727 (`arXiv:2610.34727v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in this formalization are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on top of Mathlib's `GromovHausdorff.GHSpace`, `lp (fun _ : ℕ ↦ ℝ) ⊤`, and Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`).

- **Finite-dimensional spaces (`Defs.lean`, `Combinatorics.lean`, `FiniteEmbedding.lean`)**: Formalizes $\overline{\ell^\infty_+} \subset \ell^\infty(\mathbb{N}, \mathbb{R})$, the finite cones $\mathbb{R}^n_+$ and $\overline{\mathbb{R}^n_+}$, the pairing $\langle a, x \rangle = \sup_{k \in x} a_k$, the power-set pseudometric and metric spaces $(\mathfrak{P}_n, d_a)$, Gromov–Hausdorff rescaling identities, Hall's marriage theorem for correspondences (Theorem 2.1, with the repaired $|X| = |Y|$ hypothesis), the correspondence bijection lemma (Lemma 3.1), the rearrangement inequalities (Lemmas 3.2 and 3.3), and the exact finite-dimensional distance identity
  $$2\,d_{\mathrm{GH}}(P_n(a), P_n(b)) = \sup_{k \in [n]} |a_k - b_k|$$
  for all $a, b \in \mathbb{R}^n_+$ and, by continuous extension, all $a, b \in \overline{\mathbb{R}^n_+}$.
- **Infinite-dimensional limit and isometric embedding (`Embedding.lean`)**: Proves rank stabilization (Lemma 4.1) under zero-extension $n_0 \le n_1$, establishes the exact truncation step distance $2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) = a_{n_0}$ for $n_0 < n_1$, proves that $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in `GromovHausdorff.GHSpace` if and only if $\lim_{n \to \infty} a_n = 0$ (see `## Formalization Notes` for the counterexample at $a = (1, 1, \dots)$), and constructs the isometric embedding $\mathfrak{P}(a) = P(2a)$ of $c_0 \cap \overline{\ell^\infty_+}$ into `GromovHausdorff.GHSpace` (repaired Theorem 1.1).

## Module Map

- [`Papers/arxiv_2610_34727.lean`](Papers/arxiv_2610_34727/): Top-level import module re-exporting all formalization files.
- [`Papers/arxiv_2610_34727/Defs.lean`](Papers/arxiv_2610_34727/Defs.lean): Sequence subspace $\overline{\ell^\infty_+}$, finite cones $\mathbb{R}^n_+$ and $\overline{\mathbb{R}^n_+}$, pairings $\langle a, x \rangle$, power-set spaces $(\mathfrak{P}_n, d_a)$, Hall's marriage theorem for correspondences (Theorem 2.1, `hall_bijective_of_card_eq`), and Gromov–Hausdorff rescaling identities.
- [`Papers/arxiv_2610_34727/Combinatorics.lean`](Papers/arxiv_2610_34727/Combinatorics.lean): Bijection extraction inside $\Phi^f_g$ (Lemma 3.1, `exists_bijection_subset_inducedCorr`), two-pair antitone swap bound (Lemma 3.2, `max_abs_sub_le_swap`), permutation rearrangement bound (Lemma 3.3, `sup_abs_sub_le_perm`), minimum-monotone enumeration of $\mathfrak{P}_n^*$ (`exists_min_monotone_equiv`), and the $n = 2$ counterexample to strict minimum ordering (`not_exists_strict_min_equiv_two`).
- [`Papers/arxiv_2610_34727/FiniteEmbedding.lean`](Papers/arxiv_2610_34727/FiniteEmbedding.lean): Difference correspondence $\Phi$, distortion lower bound (`sup_abs_sub_le_distortion`), finite-dimensional distance identity (`two_mul_ghDist_powGHFin`), and closure extension to $\overline{\mathbb{R}^n_+}$ (`two_mul_dist_powGHFinClosure`).
- [`Papers/arxiv_2610_34727/Embedding.lean`](Papers/arxiv_2610_34727/Embedding.lean): Rank stabilization (Lemma 4.1, `powGHFinClosure_extendZeroFin_eq`, `powGHFinClosure_extendZeroFin_pos_eq`), truncation step distance (`two_mul_dist_powGHFinClosure_truncate`), constant-one divergence counterexample (`not_cauchySeq_powGHFinClosure_constOne`), sharp Cauchy characterization (`cauchySeq_powGHFinClosure_truncate_iff`), limit map $P$ (`limitGH`), and isometric embedding $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$ (repaired Theorem 1.1, `isometry_embedGH`).
- `## Formalization Notes`: Formalization notes on statement and proof discrepancies in `arXiv:2610.34727`.
