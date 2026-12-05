# Improved lower bounds of the time complexity of shellsort

Lean 4 formalization of Zhenghan Zang, *"Improved lower bounds of the time complexity of shellsort"* (`arXiv:2607.08997`), proving every definition, lemma, theorem, and corollary of the paper unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_08997`.

## Source & Attribution

- **Title**: *Improved lower bounds of the time complexity of shellsort*
- **Author(s)**: Zhenghan Zang
- **Copyright**: Copyright © 2026 Zhenghan Zang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08997 (`arXiv:2607.08997`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The paper introduces a complex-analytic potential function
$$p(N, \sigma, z) = \sum_{i=1}^{N} \sigma(i)\, z^i$$
on permutations $\sigma \in S_N$ and uses it to derive general worst-case lower bounds on the swap count $T(N, \sigma, L)$ of Shellsort with a strictly decreasing gap sequence $L$ ending in $1$.

All four definitions, two lemmas, six theorems, two corollaries, and the application to Tokuda's gap sequence are formalized in `Papers/arxiv_2607_08997/` on canonical `Mathlib` carriers (`Equiv.Perm (Fin N)`, `Equiv.swap`, `Complex.exp`, `Real.log`, `Real.logb`, `Real.rpow`, `Finset`, `Filter.atTop`). Two minor statement discrepancies in the compiled preprint (`Theorem 2` as $d \to 0^+$ and the printed $\log \log N$ denominator in `Theorem 6`) are documented below under **Formalization Notes**, each accompanied by a formal counterexample to the literal phrasing and a proved sharp repair matching the paper's proof.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_08997.Defs` | Concrete executable Shellsort (`Swap`, `applySwaps`, `bubbleStep`, `hSort`, `shellsortTrace`, `shellsortSwaps`, `worstCaseSwaps`), `IsGapSeq`, `IsValidSwapSeq`, `minSwapSortLen`, `permPotential`, `gapCount`, `distToInt`, `IsStepSorted`, `hInversions`, and basic identities. |
| `Papers.arxiv_2607_08997.PotentialBound` | Theorem 1 (`minSwapSortLen_ge_potential_bound`, `theorem_one`), Lemma 1 (`lemma_one`), potential separation (`exists_perm_potential_diff_ge`), and Corollary 1 (`corollary_one`). |
| `Papers.arxiv_2607_08997.GeometricGaps` | Theorem 2 (`theorem_two_literal_counterexample`, `theorem_two_repaired`, `theorem_two_half_repaired`, `theorem_two_of_one_le_d`, `theorem_two_half_of_one_le_d`), Theorem 3 (`theorem_three`), and Tokuda's sequence (`tokudaTerm`, `tokudaSeq`, `tokudaSeq_isGapSeq`, `tokuda_worstCase_lower_bound`). |
| `Papers.arxiv_2607_08997.DiophantineBounds` | Lemma 2 (`lemma_two`), Theorem 4 (`theorem_four`), Corollary 2 (`minGapDenom`, `corollary_two`), and Theorem 5 (`theorem_five`). |
| `Papers.arxiv_2607_08997.PolylogGaps` | Theorem 6 (`theorem_six_repaired`, `theorem_six_literal_counterexample`), Knuth's $h$-sorting invariance (`hSort_preserves_isStepSorted`), truncated 3-smooth Pratt sequences (`smooth3Set`, `truncatedPrattSeq`, `truncatedPrattSeq_worstCase_bigO`), and joint non-vacuity witness (`main_theorems_nonvacuous`). |
| `Papers.arxiv_2607_08997` | Root module re-exporting all five submodules. |

## Main Results

All declarations live in `namespace Papers.arxiv_2607_08997`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Notation `\|\|r\|\|` (`main.tex:31`) | `distToInt` |
| Definition 1: $T(N, \sigma, L)$ (`main.tex:32-34`) | `shellsortTrace`, `shellsortSwaps`, `worstCaseSwaps` |
| Definition 2: $p(N, \sigma, z)$ (`main.tex:36-41`) | `permPotential` |
| Definition 3: swap $S_{i,j}$ & $\mathrm{dist}(S_{i,j})$ (`main.tex:43-45`) | `Swap`, `Swap.dist`, `Swap.apply` |
| Definition 4: $l(x, N)$ (`main.tex:47-49`) | `gapCount` |
| Theorem 1 & stronger $t(N, \sigma, L)$ bound (`main.tex:55-64`) | `minSwapSortLen`, `minSwapSortLen_ge_potential_bound`, `theorem_one` |
| Lemma 1 (`main.tex:118-120`) | `lemma_one` |
| Potential separation (`main.tex:140`) | `exists_perm_potential_diff_ge` |
| Corollary 1 (`main.tex:143-148`) | `corollary_one` |
| Theorem 2 (`main.tex:151-160`) | `theorem_two_repaired`, `theorem_two_half_repaired`, `theorem_two_of_one_le_d`, `theorem_two_half_of_one_le_d`, `theorem_two_literal_counterexample` |
| Theorem 3 (`main.tex:170-175`) | `theorem_three` |
| Application to Tokuda's sequence (`main.tex:19, 26, 181`) | `tokudaTerm`, `tokudaSeq`, `tokudaSeq_isGapSeq`, `tokuda_worstCase_lower_bound` |
| Lemma 2 (`main.tex:196-198`) | `lemma_two` |
| Theorem 4 (`main.tex:185-191`) | `theorem_four` |
| Corollary 2 (`main.tex:228-233`) | `minGapDenom`, `corollary_two` |
| Theorem 5 (`main.tex:237-242`) | `theorem_five` |
| Theorem 6 (`main.tex:246-252`, abstract `main.tex:19`) | `theorem_six_repaired`, `theorem_six_literal_counterexample` |

## Formalization Notes

1. **Theorem 2 (`main.tex:151-160`, `arXiv:2607.08997`) — denominator behavior for small $d$:**
   The literal statement allows any $d \ge 0$ and asserts
   $$T(N, \sigma, L) > \frac{C(\lambda_1, \lambda_2, \mu)}{d}\, N^{1 + \min(\nu, \eta)}.$$
   When $d \to 0^+$ (and at $d = 0$), the factor $1/d$ diverges whereas $T(N, \sigma, L) \le |L| \cdot N^2$ is bounded above. Specifically, for any $\lambda_1 < \lambda_2$, $\mu > 0$, $0 < \nu, \eta < 1$, any candidate constant $C > 0$, and any sufficiently large $N$, taking $r' = \lceil \lambda_1 N^\nu \rceil$ and the two-term gap sequence $L = [r', 1]$ gives $|s - s' r'| = 0 \le d$ for every $s \in L$ with $s \ge \mu N^{1-\eta}$ and every $d > 0$; choosing $d > 0$ sufficiently small violates the literal bound for all $\sigma \in S_N$.
   - **Formal counterexample:** `Papers.arxiv_2607_08997.theorem_two_literal_counterexample` (proved unconditionally under standard Lean axioms).
   - **Sharp repairs:** Substituting $x_0 = \mu N^{1-\eta}$, $r = 1/r'$, and $\alpha = d/r'$ into Corollary 1 yields the denominator $2(\mu N^{1-\eta} + \pi (d/r') N) \le 2(\mu + \pi d / \lambda_1) N^{1 - \min(\nu, \eta)}$, giving the uniform bound with $C / (1 + d)$ for all $d \ge 0$ (`theorem_two_repaired` and `theorem_two_half_repaired`), and recovering the exact $C / d$ form whenever $1 \le d$ (`theorem_two_of_one_le_d` and `theorem_two_half_of_one_le_d`).

2. **Theorem 6 (`main.tex:246-252` and abstract `main.tex:19`, `arXiv:2607.08997`) — printed $(\log \log N)^\mu$ vs. proved $(\log N)^\mu$ denominator:**
   The theorem statement (and abstract) prints $l_{N, s_N} = \Omega(N / (\log \log N)^\mu)$, whereas the proof (`main.tex:251`) actually derives
   $$l_{N, s_N} \ge (D - o(1)) \frac{N}{(\log N)^\mu}.$$
   The literal $(\log \log N)^\mu$ bound does not hold in general: for $\mu = 2$, the truncated 3-smooth (Pratt) gap sequence $L_N = \{2^p 3^q \le \max(1, \lfloor N / \max(2, \lceil \log N \rceil) \rfloor)\}$ sorted in decreasing order is a strictly decreasing gap sequence with terms $< N$ (for $N \ge 2$), achieves worst-case Shellsort swap count $O(N (\log N)^2)$ (`truncatedPrattSeq_worstCase_bigO`, via Knuth's $h$-sorting invariance `hSort_preserves_isStepSorted` and the $2h, 3h$-sorted bound `hInversions_le_of_two_three_sorted`), and has length at least $\lfloor \log_2 B \rfloor + 1 \ge s_N$ for large $N$, yet every term satisfies $l_{N, j} \le N / \log N = o(N / (\log \log N)^2)$.
   - **Formal counterexample:** `Papers.arxiv_2607_08997.theorem_six_literal_counterexample` (proved unconditionally under standard Lean axioms).
   - **Repaired theorem:** `Papers.arxiv_2607_08997.theorem_six_repaired` proves the exact $\Omega(N / (\log N)^\mu)$ bound from `main.tex:251` with an implied constant independent of $\varepsilon$ (and also establishes $1 \le s_N \le |L_N|$ so the index $l_{N, s_N}$ is well-defined).

3. **Clarified edge hypotheses and generalizations:**
   - **Corollary 2 & Theorem 5 (`main.tex:228-242`):** Taking $\min_{1 \le s \le k-1}(l_{s+1} + N^{1 - 1/(2s)})$ requires the index range $1 \le s \le k - 1$ to be nonempty, i.e., $k = |L| \ge 2$ (`hlen : 2 ≤ L.length`). Both statements are formalized with this explicit hypothesis (and `theorem_five` holds for all $N > 4$).
   - **Proofs of Lemma 1 and potential separation (`main.tex:124-140`):** Both statements hold as stated; we give elementary self-contained proofs yielding explicit universal constants $c_0 = 1/12$ (`lemma_one`, via monotone rearrangement of real/imaginary parts) and $C_0 = 3/32$ (`exists_perm_potential_diff_ge`, via a Parseval/geometric-sum calculation for general unit complex numbers $z$ without requiring $z^N = 1$).
   - **Natural generalizations:** `theorem_three` drops the unused coprimality assumption on $a > b > 1$; `lemma_two` allows arbitrary integer tuples $a : \mathrm{Fin}\, m \to \mathbb{Z}$; `theorem_two_repaired` holds for all real $\eta$; and `theorem_six_repaired` holds for all $\mu > 0$.
