# Multisymmetric functions on eventually constant cyclic graphs (`arXiv:2604.16255v2`)

Lean 4 formalization of Radford Green, Cornell Holmes, and Mee Seong Im, *"Multisymmetric functions on eventually constant cyclic graphs"* (`arXiv:2604.16255v2`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_16255`.

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, examples, and figure witnesses across Sections 1–5 (`main.tex`, `fig_00001.tex`, `fig_00002.tex`, `fig_00008.tex`, `fig_00015.tex`) are formalized. Five minor typographical and index discrepancies in the source preprint are repaired in the main theorems, with explicit standard-Lean-axioms counterexamples to the literal source expressions documented in [Formalization Notes](#formalization-notes) and proved in `ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Multisymmetric functions on eventually constant cyclic graphs*
- **Author(s)**: Radford Green, Cornell Holmes, Mee Seong Im
- **Copyright**: Copyright © 2026 Radford Green, Cornell Holmes, Mee Seong Im (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16255v2 (`arXiv:2604.16255v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Shared prerequisite developed for the directed matrix-tree step:

- `PaperLib/Combinatorics/MatrixTree/SubsetRooted.lean` — Chaiken–Kleitman subset-rooted directed matrix-tree theorem (`DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_subsetInForestWeightSum`) extending `DirectedForest.lean`.

Paper modules (all declarations inside `namespace Papers.arxiv_2604_16255`):

- [`Papers/arxiv_2604_16255.lean`](Papers/arxiv_2604_16255/) — root export importing all eight paper modules.
- [`Defs.lean`](Papers/arxiv_2604_16255/Defs.lean) — cyclic $k$-tuples (`CyclicTuple`), induced total endomorphism (`toEndo`), first-component composition (`compFirst`), complete cyclic digraph (`cyclicDigraph`), $N$-choice sets (`IsNChoiceSet`, `nChoiceSets`), component elementary symmetric polynomials (`compEsymm`), functional/cyclic/forest graph subfamilies (`cyclicSubgraphsOn`, `functionalWithCyclicOn`, `rootedForestsOn`), and generating polynomials (`ecPoly`, `ecNPoly`, `ecLamPoly`).
- [`MatrixTreeCalc.lean`](Papers/arxiv_2604_16255/MatrixTreeCalc.lean) — outgoing Laplacian entries (`outLaplacianMatrix_cyclicDigraph_apply`, repaired for $k = 1$ self-loops), block matrix determinant evaluation (`det_one_sub_diagonal_mul_shift`), and the rooted forest weight formula (`sum_digraphWeight_rootedForestsOn_of_isNChoiceSet`, plus boundary `∃ j, |X j| = N` in `sum_digraphWeight_rootedForestsOn_of_exists_card_eq`).
- [`FunctionalCyclic.lean`](Papers/arxiv_2604_16255/FunctionalCyclic.lean) — cyclic/forest bijection (`functionalWithCyclicOnSubsetEquiv`), cycle enumeration for cycle type $\lambda$ and $N$-cycles (`card_cyclicLamSubgraphsOn_mul_eq`, `card_cyclicNSubgraphsOn`), disjoint $N$-choice-set decompositions, ratio identities (`plambda_pn_ratio_nsmul`, `card_eventuallyLamCyclic_ratio_mul`), and uniformity across $N$-choice sets (`card_rootedForestsOn_eq_of_isNChoiceSet`).
- [`EventuallyConstant.lean`](Papers/arxiv_2604_16255/EventuallyConstant.lean) — multisymmetric generating polynomial (`ecPoly_eq_multisymm` for $\forall i, 2 \le |X_i|$), boundary reduction for $\exists j, |X_j| = 1$ (`eventuallyConstantSet_eq_univ_of_exists_card_one`, `ecPoly_eq_of_exists_card_one`), cardinality (`card_eventuallyConstantSet`), uniform exact probability and asymptotics (`uniformECProb_eq`, `uniformECProb_isBigO`, `uniformECProb_tendsto_of_one_le`, `uniformECProb_proportional_tendsto`), $k = 2, 3$ specializations, and Figures 1 and 2 witnesses.
- [`EventuallyCyclic.lean`](Papers/arxiv_2604_16255/EventuallyCyclic.lean) — generating polynomial (`ecNPoly_eq_multisymm` for $N > 0$ and $\forall i, N + 1 \le |X_i|$), boundary reductions (`ecNPoly_eq_of_exists_card_eq`, `ecNPoly_eq_zero_of_exists_card_lt`), geometric and algebraic cardinalities (`card_eventuallyNCyclicSet_geometric`, `card_eventuallyNCyclicSet_algebraic`), fixed-$U$ fiber counts, uniform asymptotics and proportional scaling limit (`uniformECNProb_isBigO`, `uniformECNProb_proportional_tendsto`), repaired $k = 2, 3$ specializations, and the Figure 15 witness.
- [`LambdaCyclic.lean`](Papers/arxiv_2604_16255/LambdaCyclic.lean) — centralizer divisibility (`lamDivisor_dvd_factorial`), ratio identities and $\lambda$-cyclic generating function/cardinality (`lambda_cyclic_generating_function`), general cycle-partition classification (`exists_isEventuallyLamCyclic`, `isEventuallyLamCyclic_unique`), the $(m, n, 2)$ combinatorial decomposition (`card_ec_m_n_2`, `card_ec_m_n_2_int`), and Figure 8 witnesses.
- [`RepTheory.lean`](Papers/arxiv_2604_16255/RepTheory.lean) — character bridges to `TauCeti.stdFDRep`, `TauCeti.tensorPowerFDRep`, `TauCeti.extPowerFDRep`, and `FDRep.externalPiTensor`, virtual-character theorems (`ecPoly_eq_repRingCharacter`, `ecPoly_eq_repRingCharacter_of_exists_card_one`, `ecNPoly_eq_repRingCharacter`, `ecNPoly_eq_repRingCharacter_of_exists_card_eq`, `ecLamPoly_eq_repRingCharacter_div`), and $k = 2, 3$ examples.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2604_16255/ErrataCounterexamples.lean) — formal counterexamples for the five source discrepancies (`erratum_laplacian_diag_k1`, `erratum_ecn_geometric_factor_inside_prod`, `erratum_example_k2_swapped_exponents`, `erratum_example_k2_rep_theory`, `erratum_example_k3_rep_theory`, `erratum_example_k3_unshifted_exponents`) plus `joint_standing_hypotheses_witness`.

## Source Coverage & Scope Notes

| Source section / result | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| §1, §2.1–2.2 (`L333–583`) | `Defs.lean`, `FunctionalCyclic.lean` | Core graph decomposition, `functionalWithCyclicOnSubsetEquiv`, `card_cyclicNSubgraphsOn` |
| §2.3 (`L595–725`) | `MatrixTreeCalc.lean` | `sum_digraphWeight_rootedForestsOn_of_isNChoiceSet` (see [Formalization Notes](#formalization-notes) #1 for $k = 1$) |
| §1, §3.1, §3.3–3.4 (`L352–404`, `L732–1043`) | `EventuallyConstant.lean` | `ecPoly_eq_multisymm` ($|X_i| \ge 2$), `ecPoly_eq_of_exists_card_one` ($\exists j, |X_j| = 1$), `card_eventuallyConstantSet`, `uniformECProb_*`, `fig00001_right_witness`, `fig00002_right_witness` |
| §1, §3.2 (`L368–381`, `L828–904`, `L989–997`, `L1021–1036`) | `RepTheory.lean` | `ecPoly_eq_repRingCharacter`, `ecPoly_eq_repRingCharacter_of_exists_card_one`, `ecPoly_k2_rep`, `ecPoly_k3_rep` |
| §1, §4.1, §4.3–4.4 (`L406–461`, `L1046–1455`) | `EventuallyCyclic.lean` | `ecNPoly_eq_multisymm`, `card_eventuallyNCyclicSet_geometric`, `uniformECNProb_*`, repaired `ecNPoly_k2`/`card_ecN_k2`/`ecNPoly_k3`/`card_ecN_k3` ([Formalization Notes](#formalization-notes) #2, #3, #5), `fig00015_right_witness` |
| §1, §4.2, §4.4 (`L423–439`, `L1165–1270`, `L1394–1438`) | `RepTheory.lean` | `ecNPoly_eq_repRingCharacter`, `ecNPoly_eq_repRingCharacter_of_exists_card_eq`, repaired `ecNPoly_k2_rep`/`ecNPoly_k3_rep` ([Formalization Notes](#formalization-notes) #4) |
| §1, §5.1–5.2 (`L463–473`, `L1458–1572`) | `LambdaCyclic.lean`, `RepTheory.lean` | `lambda_cyclic_generating_function`, `ecLamPoly_eq_repRingCharacter_div`, `exists_isEventuallyLamCyclic`, `card_ec_m_n_2`, `fig00008_left_witness`, `fig00008_right_witness` |

## Formalization Notes

All discrepancies below refer to `main.tex` (`arXiv:2604.16255v2`). Each item is a local typographical or indexing slip whose repair preserves all downstream theorems in the paper. Standard-Lean-axioms (`propext`, `Classical.choice`, `Quot.sound`) counterexamples to the literal source expressions (retaining all standing hypotheses $k \ge 1$, $N \ge 1$, and $N + 1 \le |X_i|$) are proved in [`ErrataCounterexamples.lean`](Papers/arxiv_2604_16255/ErrataCounterexamples.lean), and the repaired results are proved in [`MatrixTreeCalc.lean`](Papers/arxiv_2604_16255/MatrixTreeCalc.lean), [`EventuallyCyclic.lean`](Papers/arxiv_2604_16255/EventuallyCyclic.lean), and [`RepTheory.lean`](Papers/arxiv_2604_16255/RepTheory.lean).

### Verified Discrepancies

1. **Diagonal self-loop term in the directed Laplacian at $k = 1$ (`main.tex:597` vs. `main.tex:609`)**:
   - *Source text*: The Laplacian entry equation in Section 2.3 (`main.tex:597–603`) defines the diagonal entry $\ell_{u,u}$ as $e_1(X_{i+1})$ whenever $u \in X_i$, before the off-diagonal branch $-x_v$ ($u \in X_i$, $v \in X_{i+1}$). For $k \ge 2$, $X_i \cap X_{i+1} = \emptyset$ so this matches the outgoing Laplacian, whereas for $k = 1$, $u \in X_0 = X_{0+1}$ has a self-loop $(u, u)$ whose weight $-x_u$ must be subtracted from the diagonal entry ($e_1(X_0) - x_u = e_1(X_0 \setminus \{u\})$) in order for Theorem 2.5 (`main.tex:609–613`) to hold.
   - *Formal verification*: `Papers.arxiv_2604_16255.erratum_laplacian_diag_k1` and `Papers.arxiv_2604_16255.not_matrixTree_literalLaplacianL597` show at $k = 1$, $X_0 = \mathrm{Fin}\,2$, $U = \{0\}$ that the literal unsubtracted matrix `literalLaplacianL597` has diagonal entry and $\{0\}$-minor $x_0 + x_1$ instead of $x_0$.
   - *Resolution*: `MatrixTreeCalc.lean` uses the genuine directed outgoing Laplacian `(cyclicDigraph X).outLaplacianMatrix`, proving `outLaplacianMatrix_cyclicDigraph_apply` (for all $k \ge 1$) and `sum_digraphWeight_rootedForestsOn_eq_det`.

2. **Factor $(N!)^k / N$ placed inside $\prod_{i=1}^k$ (`main.tex:1278–1281` and `main.tex:1445–1446`)**:
   - *Source text*: The first formula of Proposition 4.6 (`main.tex:1278–1281`, and repeated for $k = 3$ at `main.tex:1445–1446`) writes $\prod_{i=1}^k \binom{n_i}{N} \frac{(N!)^k}{N} n_i^{n_{i-1}-(N+1)} \cdots$, placing the scalar factor $\frac{(N!)^k}{N}$ inside the product $\prod_{i=1}^k$ rather than outside (unlike `main.tex:415` and `main.tex:1301`).
   - *Formal verification*: `Papers.arxiv_2604_16255.erratum_ecn_geometric_factor_inside_prod` and `Papers.arxiv_2604_16255.not_card_eventuallyNCyclicSet_geometric_inside_prod` show at $k = 2$, $N = 2$, $n = (3, 3)$ that the literal expression evaluates to $288$ while $\#\mathrm{EC}(2) = 144$.
   - *Resolution*: `EventuallyCyclic.lean` proves `card_eventuallyNCyclicSet_geometric` and `card_ecN_k3` with $\frac{(N!)^k}{N}$ outside $\prod_{i=1}^k$.

3. **Swapped exponents in the $k = 2$ example (`main.tex:1392` and `main.tex:1407`)**:
   - *Source text*: In the $k = 2$ example of Section 4.4 (`main.tex:1392`, `main.tex:1407`), the exponents of $e_1(X_1), e_1(X_2)$ and $n_1, n_2$ are written as $n_1 - (N + 1)$ and $n_2 - (N + 1)$ instead of the cyclic predecessor exponents $n_2 - (N + 1)$ and $n_1 - (N + 1)$ (cf. `main.tex:1123` and `main.tex:1396`).
   - *Formal verification*: `Papers.arxiv_2604_16255.erratum_example_k2_swapped_exponents`, `Papers.arxiv_2604_16255.not_ecNPoly_k2_swapped_exponents`, and `Papers.arxiv_2604_16255.not_card_ecN_k2_swapped_exponents` show at $k = 2$, $N = 1$, $n = (2, 3)$ that the literal expressions evaluate to $72$ while $\#\mathrm{EC}(1) = 48$.
   - *Resolution*: `EventuallyCyclic.lean` (`ecNPoly_k2`, `card_ecN_k2`) and `RepTheory.lean` (`ecNPoly_k2_rep`) use $n_1 - (N + 1)$ on component $0$ and $n_0 - (N + 1)$ on component $1$.

4. **Missing $\Lambda^N V_i$ factors in the $k = 2, 3$ representation-theoretic examples (`main.tex:1394–1400` and `main.tex:1425–1438`)**:
   - *Source text*: While both Section 4.4 representation-theoretic formulas in `main.tex` (`arXiv:2604.16255v2`) already write $(N!)(N-1)!$ and $(N!)^2(N-1)!$ (unlike Corollary 4.5 at `main.tex:1177`, which writes $n$ for the cycle-size parameter $N$), they replace $\bigotimes_{i=1}^k (V_i \otimes \Lambda^N V_i)$ with $\bigotimes_{i=1}^k V_i^{\otimes N}$ (dropping $\Lambda^N V_i$ when $N \ge 2$ and an extra factor of $V_i$ when $N = 1$, since $V_i \otimes \Lambda^1 V_i \cong V_i^{\otimes 2}$).
   - *Formal verification*: `Papers.arxiv_2604_16255.erratum_example_k2_rep_theory`, `Papers.arxiv_2604_16255.not_ecNPoly_k2_rep_theory_literal`, `Papers.arxiv_2604_16255.erratum_example_k3_rep_theory`, and `Papers.arxiv_2604_16255.not_ecNPoly_k3_rep_theory_literal` show at $N = 1$ with $n = (2, 2)$ ($k = 2$) and $n = (2, 2, 2)$ ($k = 3$) evaluated at the identity matrix that the literal character equals $0$ whereas $\#\mathrm{EC}(1) = 12$ and $56$, respectively.
   - *Resolution*: `RepTheory.lean` proves `ecNPoly_k2_rep` and `ecNPoly_k3_rep` with $(N!)^{k-1}(N-1)!$ and $V_i \otimes \Lambda^N V_i$.

5. **Unshifted exponents in the $k = 3$ example (`main.tex:1422` and `main.tex:1446`)**:
   - *Source text*: In the $k = 3$ example of Section 4.4 (`main.tex:1422`, `main.tex:1446`), the factors $e_1(X_i)$ and $n_i$ carry the unshifted exponent $n_i - (N + 1)$ instead of the predecessor exponent $n_{i-1} - (N + 1)$ (cf. `main.tex:1428–1432` and `main.tex:1123`).
   - *Formal verification*: `Papers.arxiv_2604_16255.erratum_example_k3_unshifted_exponents`, `Papers.arxiv_2604_16255.not_ecNPoly_k3_unshifted_exponents`, and `Papers.arxiv_2604_16255.not_card_ecN_k3_unshifted_exponents` show at $k = 3$, $N = 1$, $n = (2, 2, 3)$ that the literal expressions evaluate to $360$ while $\#\mathrm{EC}(1) = 240$.
   - *Resolution*: `EventuallyCyclic.lean` (`ecNPoly_k3`, `card_ecN_k3`) uses the cyclic predecessor exponent `Fintype.card (X (i - 1)) - (N + 1)`.
