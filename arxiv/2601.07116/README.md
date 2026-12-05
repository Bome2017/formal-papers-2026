# The Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of the Continuum

Formalization in Lean 4 of Zidong Gao, Miaomiao Ren, and Mengya Yue, *The Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of the Continuum* (`arXiv:2601.07116`).

## Formalization Notes

In `GRY.tex` (`arXiv:2601.07116`), the main theorems (Theorem 1.1, Theorem 1.2, Theorem 3.3), Corollary 3.4 (for $M(abacdc)$), Proposition 3.5, Corollary 3.6, Lemma 3.1, Lemma 3.2, Lemma 2.1, and Proposition 2.2 hold exactly as stated. Two intermediate proof steps in Proposition 1.3 (`GRY.tex:316-361`) require minor refinements:

1. **Order embedding vs. lattice embedding (`GRY.tex:320, 343-350`)**:
   - *Source text*: Proposition 1.3(a) refers to a lattice embedding $\mathcal{P}(I) \hookrightarrow \mathcal{L}(\mathcal{V})$, and the proof defines $\varphi(M) = \mathsf{V}(\{A_m \mid m \in M\})$ and deduces from $M \subseteq N \iff \varphi(M) \subseteq \varphi(N)$ that $\varphi$ is a lattice embedding.
   - *Formalization note*: An arbitrary order embedding between lattices need not preserve joins or meets. Here, the specific join-generated map `subvarietyMapOfFamily` ($\varphi(M) = \mathsf{V}(\{A_m \mid m \in M\})$) preserves arbitrary joins (`subvarietyMapOfFamily_sSup`), whereas it need not preserve binary meets ($\varphi(M \cap N)$ can be strictly smaller than $\varphi(M) \wedge \varphi(N)$).
   - *Counterexample & repair*: `semantics_varphi_not_meet_preserving` (`Papers/arxiv_2601_07116/Errata.lean`) refutes meet-preservation of the proof's map $\varphi$ by constructing an explicit countably infinite separated family of semigroups ($A_0$ the three-element left-zero-with-zero semigroup on `Option Bool` (`leftZeroZeroSemigroup`), $A_1$ the three-element right-zero-with-zero semigroup on `Option Bool` (`rightZeroZeroSemigroup`), and $A_{n+2} = S(\mathbf{w}_{n+1})$) for which $\varphi(\{0, 2\} \cap \{1, 2\}) < \varphi(\{0, 2\}) \wedge \varphi(\{1, 2\})$, witnessed by the two-element semilattice `Bool` (`semilatticeBoolSemigroup`). `semantics_orderEmbedding_iff` (`Papers/arxiv_2601_07116/SubvarietyLattice.lean`) states the exact order-embedding equivalence $\mathcal{P}(I) \hookrightarrow_o \mathcal{L}(\mathcal{V})$.

2. **Empty-set image $\varphi(\emptyset)$ in subvariety intervals (`GRY.tex:357-360`)**:
   - *Source text*: In the final paragraph of the proof of Proposition 1.3, when $\mathcal{W} \subseteq \mathsf{V}(A_i)$ for all $i \in I$, the authors write that the same map $\varphi(M) = \mathsf{V}(\{A_m \mid m \in M\})$ maps $\mathcal{P}(I)$ into the interval $[\mathcal{W}, \mathcal{V}]$.
   - *Formalization note*: For $M = \emptyset$, $\varphi(\emptyset) = \mathsf{V}(\emptyset)$ is the trivial variety of one-element algebras, so $\mathcal{W} \not\subseteq \varphi(\emptyset)$ whenever $\mathcal{W}$ is nontrivial.
   - *Counterexample & repair*: `semantics_varphi_empty_not_mem_interval` (`Papers/arxiv_2601_07116/Errata.lean`) verifies that for $\mathcal{W} = \mathsf{V}(S_7) \subseteq \mathcal{V} = \mathsf{V}(B_2^1)$ and $A_n = S_7 \times S(\mathbf{w}_n)$ ($n \in \mathbb{N}+$), $\mathcal{W} \subseteq \mathsf{V}(A_n)$ for every $n$ while $\mathcal{W} \not\subseteq \varphi(\emptyset)$. `card_varietyInterval_eq_continuum_of_family` (`Papers/arxiv_2601_07116/SubvarietyLattice.lean`) uses the shifted order embedding $M \mapsto \mathcal{W} \vee \varphi(M) = \mathsf{V}(\mathcal{W} \cup \{A_m \mid m \in M\})$, which lands inside $[\mathcal{W}, \mathcal{V}]$ for every $M \subseteq I$.

## Source & Attribution

- **Title**: *The Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of the Continuum*
- **Author(s)**: Zidong Gao, Miaomiao Ren, Mengya Yue
- **Copyright**: Copyright © 2026 Zidong Gao, Miaomiao Ren, Mengya Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07116 (`arXiv:2601.07116`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, and cited background lemma in the compiled source `GRY.tex` (`arXiv:2601.07116`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All cited literature lemmas (Burris–Sankappanavar, Lemma 11.8; Shao–Ren, Lemma 1.1; Ren et al., Lemma 5.6 and Example 5.7; Sapir, Lemma 3.3.32; and Dolinka–Gusev–Volkov, Lemma 5.3) are proved from first principles.

## Module Architecture

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2601_07116.lean` | Umbrella import re-exporting all 10 modules under `namespace Papers.arxiv_2601_07116` |
| `Papers/arxiv_2601_07116/Defs.lean` | Subvariety lattices, variety intervals, `2^ℵ₀` upper bound, `S_7`, `B_2^1`, embeddings (`S_7 ↪ B_2^1`, `M_2 ↪ B_2^1`, `M_2 ↪ S_7`), minimal words, isoterms, `u`-free words, `SatisfiesAiZero`, `deleteVars`, Zimin words $\mathbf{z}_n$, and test words $\mathbf{w}_n, \mathbf{w}_n'$ |
| `Papers/arxiv_2601_07116/SubvarietyLattice.lean` | Order-embedding characterization (Proposition 1.3), join preservation, continuum cardinality of subvariety intervals, flat word semiring isoterm characterizations (Lemma 2.1 and semigroup counterpart), and word-freeness equivalence (Proposition 2.2) |
| `Papers/arxiv_2601_07116/WWordCombinatorics.lean` | Unique 2-letter subword occurrence in $\mathbf{w}_n$ and $\mathbf{w}_n'$, pairwise freeness of $\{\mathbf{w}_n\}_{n \in \mathbb{N}+}$, satisfaction of $\mathbf{w}_m \approx \mathbf{w}_m'$ in $S_7$, and failure in $S(\mathbf{w}_m)$ |
| `Papers/arxiv_2601_07116/FlatMonoidSemiring.lean` | Flat monoid word semiring $M(W)$ and canonical isomorphisms $M(\varepsilon) \simeq M_2$ and $M(a) \simeq S_7$ |
| `Papers/arxiv_2601_07116/AbacdcSemiring.lean` | The 21-element flat monoid word semiring $M(abacdc)$, embeddings $S_7 \hookrightarrow M(abacdc)$ and $M_2 \hookrightarrow M(abacdc)$, and minimality of words of length $\le 6$ in $M(abacdc)$ |
| `Papers/arxiv_2601_07116/WordIsoterms.lean` | Closure of minimal words and isoterms under subwords, injective variable renamings, and injective ai-semiring homomorphisms, plus variable-deletion absorption lemmas |
| `Papers/arxiv_2601_07116/TestWordCriterion.lean` | The six-letter word $xyxztz$ and proof that if $M_2 \in \mathsf{V}(S)$ and $xyxztz$ is an isoterm for a unital ai-semiring $S$, then every $\mathbf{w}_n$ is an isoterm for $S$ (Proposition 3.5) |
| `Papers/arxiv_2601_07116/ZiminWordsB21.lean` | Minimality of Zimin words $\mathbf{z}_n$ in $B_2^1$, isoterm property of $xyxztz$ in $B_2^1$, and isoterm property of every $\mathbf{w}_n$ in $B_2^1$ (Corollary 3.6) |
| `Papers/arxiv_2601_07116/MainTheorems.lean` | Lemma 3.1, Lemma 3.2, Theorem 3.3, Corollary 3.4, Theorem 1.1, and Theorem 1.2 |
| `Papers/arxiv_2601_07116/Errata.lean` | Compiling genuine-carrier counterexamples for the proof discrepancies in Proposition 1.3 and joint non-vacuity verifications |

## Source Correspondence

| Source Item (`GRY.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Table 1 (Cayley tables of $S_7$) | `S7`, `S7.instAddIdempSemiring` (`Defs.lean`) |
| Figure 1 (Hasse diagram and matrices of $B_2^1$) | `B21`, `B21.instAddIdempSemiring`, `B21.toMatrix` (`Defs.lean`) |
| Theorem 1.1 ($\lvert[\mathsf{V}(S_7), \mathsf{V}(B_2^1)]\rvert = 2^{\aleph_0}$) | `card_varietyInterval_S7_B21_eq_continuum` (`MainTheorems.lean`) |
| Theorem 1.2 ($\lvert[\mathsf{V}_s(S_7), \mathsf{V}_s(B_2^1)]\rvert = 2^{\aleph_0}$) | `card_semigroupVarietyInterval_S7_B21_eq_continuum` (`MainTheorems.lean`) |
| Proposition 1.3 (subvariety lattice embedding & continuum intervals) | `semantics_orderEmbedding_iff`, `subvarietyMapOfFamily_sSup`, `card_subvariety_eq_continuum_of_family`, `card_varietyInterval_eq_continuum_of_family` (`SubvarietyLattice.lean`) |
| Lemma 2.1 ($\mathbf{w}$ isoterm for $S \iff S(\mathbf{w}) \in \mathsf{V}(S)$) | `isIsoterm_iff_flatWordSemiring_mem_variety`, `isIsoterm_iff_ulift_flatWordSemiring_mem_variety` (`SubvarietyLattice.lean`) |
| Proposition 2.2 (pairwise free words and $\mathbf{w}_j \approx 0$ in $S(\mathbf{w}_i)$) | `isWordFree_iff_satisfiesAiZero`, `pairwiseWordFree_satisfiesAiZero_iff` (`SubvarietyLattice.lean`) |
| Lemma 3.1 ($S(\mathbf{w}_n) \models \mathbf{w}_m \approx 0 \iff n \neq m$) | `flatWordSemiring_wWord_satisfiesAiZero_iff` (`MainTheorems.lean`) |
| Lemma 3.2 ($S(\mathbf{w}_n) \models \mathbf{w}_m \approx \mathbf{w}_m' \iff n \neq m$) | `flatWordSemiring_wWord_satisfies_eq_wWord'_iff`, `flatWordSemiring_wWord_satisfies_semigroup_eq_wWord'_iff` (`MainTheorems.lean`) |
| Theorem 3.3 (continuum interval $[\mathsf{V}(S_7), \mathsf{V}(S)]$) | `card_varietyInterval_S7_eq_continuum` (`MainTheorems.lean`) |
| Corollary 3.4 ($\lvert[\mathsf{V}(S_7), \mathsf{V}(M(abacdc))]\rvert = 2^{\aleph_0}$) | `card_varietyInterval_S7_abacdc_eq_continuum` (`MainTheorems.lean`) |
| Proposition 3.5 ($M_2 \in \mathsf{V}(S)$ and $xyxztz$ isoterm $\implies \mathbf{w}_n$ isoterm) | `isIsoterm_wWord_of_xyxztz` (`TestWordCriterion.lean`) |
| Corollary 3.6 (every $\mathbf{w}_n$ is an isoterm for $B_2^1$) | `wWord_isIsoterm_B21` (`ZiminWordsB21.lean`) |
