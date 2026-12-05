# Proof of Fishburn's Latent-Subset Conjecture (`arXiv:2609.35920`)

Lean 4 formalization of **Proof of Fishburn's latent-subset conjecture** by Yuxian Dong and Jianxi Mao (`arXiv:2609.35920v1`).

## Source & Attribution

- **Title**: *Proof of Fishburn's latent-subset conjecture*
- **Author(s)**: Yuxian Dong, Jianxi Mao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.35920 (`arXiv:2609.35920v1`); arXiv math.CO (2026); source file `fishburn_latent_subsets_proof_.tex`
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, and theorem of the source paper is formalized inside `namespace Papers.arxiv_2609_35920`, proving Fishburn's 1987 latent-subset conjecture: for every $n \ge 1$ and every dual intersecting family $\mathcal{F} \subseteq 2^{[n]}$ ($A \cap A' \ne \emptyset$ and $A \cup A' \ne [n]$ for all $A, A' \in \mathcal{F}$), there exists $i \in [n]$ such that

$$|\mathcal{F}^L(i)| \ge |\mathcal{F}(i)|,$$

where $\mathcal{F}^L = \{T \subseteq [n] : T \notin \mathcal{F},\ T \subseteq A \text{ for some } A \in \mathcal{F}\}$ is the family of lower latent subsets of $\mathcal{F}$.

**Axiom basis and conditional scope**:
- Every declaration in this formalization (and in its supporting `PaperLib` modules) uses only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- The proof in Dong and Mao relies on Proposition 5.3 of the unrefereed preprint by F. Chang, H. Liu, and M. Liu, *A proof of Chvátal's conjecture via a sharp correlation inequality* (`arXiv:2609.19123v1`, 2026). That external preprint inequality is defined once in `PaperLib.Combinatorics.SetFamily.FourierWeightedStar` as the explicit `Prop` hypothesis `Finset.ChangLiuLiuWeightedStarHypothesis`.
- For general ground size, `prop_CLL`, `prop_CLL_on`, `prop_CLL_downset`, `lem_normalized`, `lem_normalized_on`, `thm_witness`, `thm_witness_on`, `thm_fishburn`, and `thm_fishburn_on` take `(hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)` as an explicit hypothesis binder.
- For small dimensions (`Fintype.card α ≤ 3`, and `n ≤ 2` in the normalized embedding), `Finset.hasFourierWeightedStarBoundOn_of_card_le_three`, `lem_normalized_of_le_two`, `thm_witness_of_card_le_three`, and `thm_fishburn_of_card_le_three` establish the exact same statements **unconditionally** under standard Lean axioms without `hCLL`.

## Section-to-Module Mapping

| Source Location (`fishburn_latent_subsets_proof_.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2609_35920.*`) |
| :--- | :--- | :--- |
| Section 1 (Introduction & definitions) | `Papers/arxiv_2609_35920/Defs.lean` | `lowerLatent`, `IsDualIntersecting`, `isDualIntersecting_iff_intersecting_and_complFamily`, `star`, `latentStar`, `card_star_add_card_latentStar` |
| Section 2 (Lemma 2.1) | `Papers/arxiv_2609_35920/Defs.lean` | `lem_maximal`, `lem_maximal_on` |
| Section 2 (Eq. (1), Eq. (3)) | `Papers/arxiv_2609_35920/Defs.lean` | `eq_fourier_influence`, `eq_last_coefficient` |
| Section 2 (Proposition 2.2, Eq. (2)) | `Papers/arxiv_2609_35920/Defs.lean` | `prop_CLL_of_bound`, `prop_CLL_on`, `prop_CLL`, `prop_CLL_downset` |
| Section 3 (Lemma 3.1) | `Papers/arxiv_2609_35920/Defs.lean` | `basiclemma` |
| Section 3 (Lemma 3.2, Eq. (4), Eq. (5)) | `Papers/arxiv_2609_35920/NormalizedStar.lean` | `lem_normalized_of_bound`, `lem_normalized`, `lem_normalized_on`, `lem_normalized_of_le_two` |
| Section 3 (Theorem 3.3, Eq. (6), Eq. (11)) | `Papers/arxiv_2609_35920/LatentSubsets.lean` | `thm_witness_of_bound`, `thm_witness`, `thm_witness_on`, `thm_witness_of_card_le_three`, `exists_nonStar_witness_fin_seven` |
| Section 1 & 3 (Theorem 1.1) | `Papers/arxiv_2609_35920/LatentSubsets.lean` | `thm_fishburn`, `thm_fishburn_on`, `thm_fishburn_of_card_le_three`, `exists_fano_dualIntersecting_witness`, `exists_not_dualIntersecting_counterexample` |

## Formalization Notes

- **Conditional scope on external preprint result (`hCLL`)**: The source proof cites Proposition 5.3 of Chang, Liu, and Liu (`arXiv:2609.19123v1`) as Proposition 2.2. Rather than introducing a custom axiom, this formalization parameterizes that external inequality as the explicit `Prop` binder `(hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)` in the general-dimension theorems (`prop_CLL`, `lem_normalized`, `thm_witness`, `thm_fishburn`, and their `_on` / `_downset` variants). For small ground sets (`Fintype.card α ≤ 3`, and `1 ≤ n ≤ 2` for `lem_normalized`), the weighted star bound is proved directly in Lean, yielding unconditional theorems (`lem_normalized_of_le_two`, `thm_witness_of_card_le_three`, `thm_fishburn_of_card_le_three`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Formalizing `Finset.ChangLiuLiuWeightedStarHypothesis` for general `n ≥ 4` would discharge the `hCLL` hypothesis across all general-dimension statements.
- **Explicit nonemptiness hypothesis in Lemma 2.1 (`lem_maximal`)**: In the source paper, Lemma 2.1 states that every maximal intersecting family on `[n]` has cardinality `2^(n - 1)`, leaving the standard convention `n ≥ 1` implicit (for `n = 0`, the unique maximal intersecting family is empty, whereas `2^(0 - 1) = 1` in natural-number subtraction). The Lean statements `lem_maximal` and `lem_maximal_on` make this convention explicit via `(hn : 1 ≤ n)` and `[Nonempty α]`, respectively.

## Verification

To build the paper formalization and inspect its transitive axiom footprint:

```bash
lake build
lake exe axioms --module Papers.arxiv_2609_35920
```
