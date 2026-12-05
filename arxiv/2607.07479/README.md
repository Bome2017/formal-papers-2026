# Combinatorial Constructions of Schubert Subspace Codes (`arXiv:2607.07479`)

Lean 4 (`v4.36.0`) formalization of **Gianira N. Alfarano, Alessandro Neri, and Beatrice Toesca**, *Combinatorial constructions of Schubert subspace codes* (`arXiv:2607.07479`, July 9, 2026), built in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

Notes on **Gianira N. Alfarano, Alessandro Neri, and Beatrice Toesca**, *Combinatorial constructions of Schubert subspace codes* (`arXiv:2607.07479`, July 9, 2026; compiled source `combinatorial_constructions_Schubert.tex`).

### Note

#### 1. Missing $\ell < u$ Hypothesis in Proposition 3.19 (`\label{prop:clique_upper_cond}`, Section 3.2, lines 1133–1180)

- **Source location**: Section 3.2 (*Necessary conditions*), Proposition 3.19, `combinatorial_constructions_Schubert.tex`, lines 1133–1180 (`arXiv:2607.07479`).
- **Original statement**: Assuming $t = \ell - 1$ and that the direct-sum Schubert subspace code $\mathcal{S}_\varphi$ is an $(\ell, \ell - 1)$-intersecting set, the proposition states that for $q \to \infty$,
  $$u \le \min\left\{n - k, \frac{2\ell + n - k}{2}\right\}.$$
- **Note**: Under the paper's standing assumptions ($k, u \in [n]$, $0 \le \ell \le \min\{k, u\}$ in Section 2, and $1 \le \ell \le k - 1$, $k - \ell \le n - u$ in Section 3), the boundary case $u = \ell$ is permitted. When $u = \ell$:
  1. $J_q(u, \ell)$ consists of a single vertex ($U$ itself), and $U$ contains no $(\ell + 1)$-dimensional subspaces, so the Type (ii) cliques of size $\binom{\ell + 1}{1}_q$ described on lines 1124–1129 do not exist inside $U$.
  2. The Type (i) sunflower bound $2u \le 2\ell + n - k$ (i.e. $u \le (2\ell + n - k)/2$) remains valid (and in fact holds for all $q \ge 2$), whereas $u \le n - k$ need not hold.
- **Explicit counterexample in Lean (`Papers/arxiv_2607_07479/DirectSumNecessary.lean`)**:
  `SubspaceCode.exists_counterexample_prop_clique_upper_cond` constructs a counterexample for **every** finite field $F$ (hence for arbitrarily large $q$) at parameters $(n, k, u, \ell, t) = (4, 3, 2, 2, 1)$ in `Fin 4 → F` (satisfying $k, u \in [n]$, $1 \le \ell \le k - 1$, $t = \ell - 1$, and $k - \ell = 1 \le 2 = n - u$). Taking $U = \mathrm{span}\{e_0, e_1\}$, $V' = \mathrm{span}\{e_2, e_3\}$, $\mathcal{A} = \Gr_q(2, U) = \{U\}$, and $\varphi(U) = \mathrm{span}\{e_2\}$, the resulting code $\mathcal{S}_\varphi$ is an optimal $(2, 1)$-intersecting set of size $1 = m_q(4, 3, 2, 2, 1) = A_q(2, 2, 2)$, yet $u = 2 > 1 = n - k$.
- **Amended statements (`Papers/arxiv_2607_07479/DirectSumNecessary.lean`)**:
  - `SubspaceCode.two_mul_le_two_mul_add_sub_of_isLTIntersectingSet_directSumCode`: proves the unconditional Type (i) sunflower inequality $2u \le 2\ell + n - k$ for all $\ell \le u$ over every finite field $F$ ($|F| \ge 2$).
  - `SubspaceCode.le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode`: adds the minimal hypothesis $\ell < u$ (guaranteeing the existence of Type (ii) cliques in $J_q(U, \ell)$) and proves both $u \le n - k$ and $2u \le 2\ell + n - k$ for every finite field $F$ ($|F| \ge 2$, and hence as $q \to \infty$).
  - `SubspaceCode.parameter_bounds_of_isLTIntersectingSet_directSumCode_of_clique_nonComplete`: verifies that in the non-complete range $k - \ell < \min\{\ell, u - \ell\}$ discussed in the subsequent remark (lines 1182–1202), $\ell < u$ holds automatically, so the amended proposition applies and recovers both parts of `\label{cor:necess_t=l-1}`.

### Formalization Notes

- **Schubert index formula for $\Omega_{U, \ell}$ (Section 2.1, line 269)**: The explicit Schubert condition $d = (u - \ell + 1, \dots, u, n - k + \ell + 1, \dots, n)$ is strictly increasing under $k - \ell \le n - u$ (`SubspaceCode.omegaSubspace_eq_schubertVariety`). In the degenerate regime $n - u < k - \ell$, every $k$-subspace automatically meets $U$ in dimension at least $\ell$, so $\Omega_{U, \ell}$ coincides with the full Grassmannian $\Gr_q(k, n)$ (`SubspaceCode.omegaSubspace_eq_schubertVariety_of_lt`).
- **Threshold $n \ge 11$ vs $n > 11$ in Example 3.21 (Section 3.3, lines 1283–1286)**: Applying `\label{cor:necess_t=l-1}` with $(k, u, \ell, t) = (5, 6, 3, 2)$ directly gives $u \le n - k$, i.e. $n \ge 11$ (`SubspaceCode.example_5_6_3_2_necessary_eleven_le`), corresponding to $6 \le 2(n - 8)$, while strict exponent dominance $6 < 2(n - 8)$ ($n > 11$) guarantees $\chi(J_q(6, 3)^2) \le \binom{n - 6}{2}_q$ (`SubspaceCode.example_5_6_3_2_chromatic_le_qBinom_of_eleven_lt`).
- **Quotient dimension step in `\label{prop:field_reduction_upper_bound}` (Section 4, line 1437)**: The intermediate quantity $(h - 1)k - h$ appearing in the source proof is $-1$ when $h = 1$ or $k = 1$, where natural-number subtraction would truncate to $0$. Our formalization handles the uniform dimension identity $h + (h - 1)(k - 1) = (h - 1)k + 1$ directly on intermediate subspaces $X \le Y \le S$ (`SubspaceCode.ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction`).
- **Range of $h$ in `\label{lem:h_subspace_spans_h}` and `\label{thm:h_scattered_size}` (Section 4, lines 1318, 1358–1384)**: Section 4 introduces $h$-scattered subspaces in $\mathbb{F}_{q^k}^r$ for $1 \le h < r$; both results also remain valid at $h = r$ (`SubspaceCode.isHScattered_finrank_span_eq`, `SubspaceCode.ncard_fieldReductionCode_eq_qBinom_of_isHScattered`).

## Source & Attribution

- **Title**: *Combinatorial constructions of Schubert subspace codes*
- **Authors**: Gianira N. Alfarano, Alessandro Neri, and Beatrice Toesca
- **Source preprint**: [`arXiv:2607.07479`](https://arxiv.org/abs/2607.07479) (`arXiv:2607.07479`, 2026-07-09; LaTeX source `combinatorial_constructions_Schubert.tex`)
- **Copyright**: Copyright © 2026 Gianira N. Alfarano, Alessandro Neri, and Beatrice Toesca (retained under the source license).
- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — [license summary](https://creativecommons.org/licenses/by/4.0/) and [full legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty disclaimer**: Distributed by the original authors under CC BY 4.0 Section 5 strictly "as-is" without warranties or representations of any kind.
- **Modification and adaptation notice**: The Lean 4 formalization modules under `Papers/arxiv_2607_07479/`, the umbrella module `Papers/arxiv_2607_07479.lean`, this `README.md`, and supporting mathematical modules are an AI-generated Lean 4 formalization adapted from the original preprint.
- **Non-endorsement**: No endorsement of this adapted formalization by Gianira N. Alfarano, Alessandro Neri, or Beatrice Toesca is implied.

## Scope

- **Covered scope**: All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, and Example 3.21 across Sections 2–4 of `combinatorial_constructions_Schubert.tex` (`arXiv:2607.07479`, stopping before `\end{document}`; Section 5 consists only of concluding open problems).
- **Canonical carriers**: All objects live directly on Mathlib's `Submodule F V`, `IsCompl`, `SimpleGraph`, `Projectivization`, `LinearEquiv`, Gaussian $q$-binomials `qBinom`, and `Nat.card F` (order $q$ of finite fields).
- **Statement discrepancy & repair**: Proposition 3.19 (`\label{prop:clique_upper_cond}`, Section 3.2) omits the strict inequality $\ell < u$; when $u = \ell$, Type (ii) cliques in $J_q(u, \ell)$ do not exist and $u \le n - k$ can fail over every finite field. See `## Formalization Notes` for the explicit universal-in-$F$ counterexample at $(n, k, u, \ell, t) = (4, 3, 2, 2, 1)$ and the amended statement under $\ell < u$.

## Module Structure & Source Correspondence

### Paper Modules (`Papers/arxiv_2607_07479/`)

| Source Section / Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export (`Sections 2–4`) | [`Papers/arxiv_2607_07479.lean`](Papers/arxiv_2607_07479/) | Re-exports all four paper submodules |
| **Section 2**: Flags, Schubert varieties $\Omega_{U, \ell}$, $(\ell, t)$-intersecting sets, $m_q(n, k, u, \ell, t)$, $q$-Johnson chromatic bounds | [`Preliminaries.lean`](Papers/arxiv_2607_07479/Preliminaries.lean) | `SubspaceCode.IsFlag`, `SubspaceCode.schubertVariety`, `SubspaceCode.IsSchubertCode`, `SubspaceCode.omegaSubspace`, `SubspaceCode.omegaSubspace_eq_schubertVariety`, `SubspaceCode.IsLTIntersectingSet`, `SubspaceCode.isLTIntersectingSet_iff_isMinDistCode`, `SubspaceCode.maxLTIntersectingCard`, `SubspaceCode.maxLTIntersectingCard_le_maxCodeCard`, `SubspaceCode.maxLTIntersectingCard_eq_qBinom_of_eq_of_sub_one`, `SubspaceCode.chromaticNumber_grassmannGraph_le_*` |
| **Section 3.0–3.1**: Direct-sum construction $\mathcal{S}_\varphi$, complete-power & algebraic parameter remarks | [`DirectSumSufficient.lean`](Papers/arxiv_2607_07479/DirectSumSufficient.lean) | `SubspaceCode.directSumCode`, `SubspaceCode.finrank_sup_inf_sup_eq_of_isCompl`, `SubspaceCode.isLTIntersectingSet_directSumCode_iff`, `SubspaceCode.exists_isPartialSpread_beutelspacher_card_eq`, `SubspaceCode.maxLTIntersectingCard_eq_maxCodeCard_of_isPartialSpread`, `SubspaceCode.maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le`, `SubspaceCode.maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one`, `SubspaceCode.exists_maxLTIntersectingCard_eq_maxCodeCard_of_lt` |
| **Section 3.2–3.3** (`\label{sec:necessary_conditions}`, comparison & Example 3.21): `\label{prop:phi_injective}`, Proposition 3.19 (`\label{prop:clique_upper_cond}`, counterexample + repair), Example 3.21 bounds & optimality | [`DirectSumNecessary.lean`](Papers/arxiv_2607_07479/DirectSumNecessary.lean) | `SubspaceCode.finrank_inf_add_le_of_isLTIntersectingSet_directSumCode`, `SubspaceCode.injOn_and_maxCodeCard_le_qBinom_of_isLTIntersectingSet_directSumCode`, `SubspaceCode.isIndepSet_grassmannGraph_graphPower_preimage_directSumCode`, `SubspaceCode.chromaticNumber_induce_graphPower_le_qBinom_of_directSumCode`, `SubspaceCode.parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card`, `SubspaceCode.exists_isPartialSpread_ncard_eq_cliqueNum_of_isLTIntersectingSet_directSumCode`, `SubspaceCode.le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode`, `SubspaceCode.exists_counterexample_prop_clique_upper_cond`, `SubspaceCode.maxLTIntersectingCard_example_5_6_3_2_of_*`, `SubspaceCode.example_5_6_3_2_necessary_eleven_le` |
| **Section 4**: Field reduction of evasive & $h$-scattered subspaces, $\Lambda_{\ell, \mathcal{U}}$, $\mathcal{S}_{\ell, U}$, $h = 1$ specializations | [`FieldReduction.lean`](Papers/arxiv_2607_07479/FieldReduction.lean) | `SubspaceCode.lambdaFamily`, `SubspaceCode.fieldReductionCode`, `SubspaceCode.isLTIntersectingSet_fieldReductionCode`, `SubspaceCode.isHScattered_finrank_span_eq`, `SubspaceCode.lambdaFamilyEquivSubmoduleOfIsHScattered`, `SubspaceCode.ncard_fieldReductionCode_eq_qBinom_of_isHScattered`, `SubspaceCode.ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction`, `SubspaceCode.ncard_le_qBinom_mul_div_of_isLTIntersectingSet_fieldReduction`, `SubspaceCode.ncard_fieldReductionCode_one_eq_qBinom` |

### Supporting Reusable Infrastructure (`PaperLib/`)

- [`PaperLib/InformationTheory/Coding/ConstantDimCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ConstantDimCode.lean): minimum-distance constant-dimension subspace codes `SubspaceCode.IsMinDistCode`, extremal size $A_q(n, k, d)$ (`SubspaceCode.maxCodeCard`), parameter invariance, Grassmannian bound, and $d \le 2$ evaluation.
- [`PaperLib/LinearAlgebra/LinearSet/Evasive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/LinearSet/Evasive.lean): $(a, b)$-evasive subspaces (`Projectivization.IsEvasive`), $h$-scattered subspaces (`Projectivization.IsHScattered`), span rigidity, field-reduction maps (`fieldReductionEquiv`, `fieldReductionSubmodule`), and standard subgeometries (`stdFieldSubspace`).
- [`PaperLib/Combinatorics/SimpleGraph/GrassmannGraph.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/GrassmannGraph.lean): Grassmann / $q$-Johnson graphs $J_q(V, k)$ (`SimpleGraph.grassmannGraph`), geodesic metric, diameter, Brooks' equality theorem, D'haeseleer–Taranchuk (2026) Moore-determinant coloring $\chi(J_q(n, k)) \le \binom{n}{1}_q$, and sunflower/subspace cliques.
- [`PaperLib/Combinatorics/SimpleGraph/GrassmannPower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/GrassmannPower.lean): D'haeseleer, Pavese, Santonastaso, and Taranchuk (2026) distance-power chromatic bounds on $J(n, k)^s$ and $J_q(n, k)^s$ via prime-moment Newton/Vieta colorings and linearized-polynomial MRD quotients, asymptotic bounds (`thm:bound_JozefienVlad2`), $\Theta(q^{s \max(k, n-k)})$ scaling (`eq:asymptotic_chromatic`), and the $10 q^6$ coloring of $J_q(6, 3)^2$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2607_07479'
```
