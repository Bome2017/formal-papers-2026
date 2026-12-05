# Analyzing and Leveraging the $k$-Sensitivity of LZ77 (`arXiv:2602.19649v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Gabriel Bathie, Paul Huber, Guillaume
Lagarde, and Akka Zemmari, *"Analyzing and Leveraging the k-Sensitivity of LZ77"*
(`arXiv:2602.19649v1`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Scope:** Every definition, lemma, claim, proposition, theorem, and corollary in Sections 2–4
(`main.tex:352-1565`) is formalized and proved without `sorry` under standard Lean axioms,
including sharp boundary repairs paired with compiling counterexamples where edge cases of the
literal statements require qualification (see `## Formalization Notes`). In Section 5
(`main.tex:1567-1850`), all four structural pillars (Lemma 15, Corollary 16, Lemma 17, and
Lemma 18) are refuted on concrete binary words under standard Lean axioms (see
`## Refuted Key Results`), while the sound combinatorial components (the pigeonhole residue-class
size bound and the greedy $\lceil 2k/3 \rceil$ interval-covering lemma) are proved in full; the two
downstream algorithmic theorems (Theorem 6 and Theorem 7) that depend on those refuted pillars are
omitted.

## Source & Attribution

- **Title**: *Analyzing and Leveraging the k-Sensitivity of LZ77*
- **Author(s)**: Gabriel Bathie, Paul Huber, Guillaume Lagarde, Akka Zemmari
- **Copyright**: Copyright © 2026 Gabriel Bathie, Paul Huber, Guillaume Lagarde, Akka Zemmari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19649 (`arXiv:2602.19649v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2602_19649` and are re-exported by
`Papers/arxiv_2602_19649.lean`:

- `Papers/arxiv_2602_19649/Defs.lean`: Section 2 preliminaries — subwords, word Hamming distance
  (`wordHammingDist`, bridged to Mathlib's `hammingDist`), non-overlapping LZ77 factorization
  (`lz77Parse`, `lz77Complexity`), greedy optimality, uniqueness, comparison bridges to
  `Cslib.Algorithms.Lean.LempelZiv.LZ77` and `LZ78`, phrase endpoints, and alignment parameters
  $p_2, p_3$.
- `Papers/arxiv_2602_19649/JumpFunction.lean`: Section 3.1 jump-map and jump-depth theory
  (Definition 1, monotonicity remark, sharp Lemma 9, Claims 10–11, and boundary counterexamples).
- `Papers/arxiv_2602_19649/GeneralUpperBound.lean`: Section 3.1 Proposition 8, Theorem 1
  ($C_{\mathrm{LZ77}}(w') \le 3 C_{\mathrm{LZ77}}(w) + 4 k$), and the single-edit factor-$2$ bound.
- `Papers/arxiv_2602_19649/LowerBoundGadgets.lean`: Section 3.2 additive-$k$ gadget $(u, u')$ and
  factor-$3$ gadget $(v, v')$.
- `Papers/arxiv_2602_19649/GeneralLowerBound.lean`: Section 3.2 refutation of literal Proposition 2
  at $k = 1$, sharp Proposition 2 for all $k \ge 2$, and the decoupled additive-$k$ lower bound.
- `Papers/arxiv_2602_19649/PSystems.lean`: Section 4.1 $P_2$- and $P_3$-systems, Claim 14 (with
  stronger pebble-counting constant $1/2$), Propositions 12–13, and joint non-vacuity.
- `Papers/arxiv_2602_19649/RegimeUpperBounds.lean`: Section 4.1 Theorem 3 (using König's theorem
  via `Cslib.Algorithms.Lean.Matroid.exists_maxMatching_separatorCover`), refutation of literal
  Corollary 4, and sharp Corollary 4 (explicit and asymptotic forms).
- `Papers/arxiv_2602_19649/TableGadget.lean`: Section 4.2 disjoint-alphabet repetition combinator
  and two-dimensional table gadget $(u_\ell, u'_\ell)$.
- `Papers/arxiv_2602_19649/RegimeLowerBounds.lean`: Section 4.2 boundary and odd-$k=3$ refutations
  of literal Proposition 5, and sharp Proposition 5 across both regimes.
- `Papers/arxiv_2602_19649/AlgorithmicAnalysis.lean`: Section 5 `k-MODIFS` definitions, sound
  pigeonhole residue bound and greedy $\lceil 2k/3 \rceil$ interval-covering lemma, and binary
  refutations of Lemma 15, Corollary 16, Lemma 17, and Lemma 18.

## Result Coverage

Theorem, lemma, proposition, corollary, and claim numbers follow the compiled `sibling=theorem`
counter in `main.tex`.

| Source label (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2 (`main.tex:352-521`) | `wordHammingDist`, `hammingBall`, `lz77Parse`, `lz77Complexity`, `phraseStart`, `phraseEnd`, `p2`, `p3` | Formalized |
| Definition 1 (`def:jump-function`, `main.tex:552-584`) | `segStart`, `segEnd`, `jumpMap`, `jumpDepth` | Formalized |
| Monotonicity remark (`main.tex:591-599`) | `jumpMap_mono_time`, `jumpMap_mono_idx`, `jumpDepth_anti` | Formalized |
| Proposition 8 (`prop:interval-bound`, `main.tex:603-614`) | `prop_interval_bound` | Formalized |
| Lemma 9 (`lem:jump-gap`, `main.tex:645-656`) | `lemma_jump_gap`, `not_lemma_jump_gap_at_cap` | Sharp form + boundary witness |
| Claim 10 (`cl:lower-bound`, `main.tex:729-731`) | `claim_lower_bound_of_gt`, `claim_lower_bound_of_eq`, `not_claim_lower_bound_literal` | Sharp form + boundary witness |
| Claim 11 (`cl:upper-bound`, `main.tex:754-756`) | `claim_upper_bound` | Formalized |
| Theorem 1 (`thm:upper-general`, `main.tex:157-163`) | `thm_upper_general` | Formalized |
| Proposition 2 (`prop:lower-general`, `main.tex:179-185`) | `prop_lower_general`, `prop_lower_additive_k`, `not_prop_lower_general_k_eq_one` | Sharp form ($k \ge 2$) + $k=1$ witness |
| Definitions 2–4 (`def:p2`, `def:p3`, `main.tex:987-1010`) | `IsP2System`, `IsP3System`, `extent` | Formalized |
| Proposition 12 (`prop:p2`, `main.tex:1013-1017`) | `prop_p2`, `prop_p2_strong` | Formalized |
| Proposition 13 (`prop:p3`, `main.tex:1019-1022`) | `prop_p3`, `prop_p3_nat` | Formalized |
| Claim 14 (`cl:opt_p2`, `main.tex:1219-1224`) | `claim_opt_p2`, `claim_opt_p2_strong` | Formalized |
| Theorem 3 (`thm:upper-regime`, `main.tex:190-199`) | `thm_upper_regime`, `thm_upper_regime_atLeast`, `thm_upper_regime_mul` | Formalized |
| Corollary 4 (`cor:trichotomy`, `main.tex:205-218`) | `cor_trichotomy`, `cor_trichotomy_asymptotic`, `not_cor_trichotomy_literal` | Sharp form + boundary witness |
| Proposition 5 (`prop:trichotomy-lower`, `main.tex:261-278`) | `prop_trichotomy_lower_first`, `prop_trichotomy_lower_second`, `prop_trichotomy_lower_second_even`, `not_prop_trichotomy_lower_first_k_eq_zero`, `not_prop_trichotomy_lower_second_k_le_one`, `not_prop_trichotomy_lower_second_k_eq_three` | Sharp forms + boundary & odd-$k=3$ witnesses |
| Section 5.2 greedy covering (`main.tex:1805-1818`) | `exists_interval_cover_card_le` | Formalized |
| Lemma 15 (`lem:two-struct`, `main.tex:1612-1624`) | `not_lemma_two_struct`, `lemma_two_struct_hypotheses_nonvacuous` | Refuted (see below) |
| Corollary 16 (`corollary:inclusions`, `main.tex:1634-1642`) | `not_corollary_inclusions`, `not_corollary_inclusions_from_triples` | Refuted (see below) |
| Lemma 17 (`lem:hitting`, `main.tex:1673-1676`) | `card_sparsest_residue_le`, `not_lemma_hitting` | Size bound proved; hitting-set claim refuted |
| Lemma 18 (`lem:witness`, `main.tex:1688-1692`) | `not_lemma_witness` | Refuted (see below) |
| Theorem 6 (`theorem:algorithm`, `main.tex:300-307`) | *(omitted)* | Downstream of refuted Section 5 lemmas |
| Theorem 7 (`theorem:algorithm-two-edits`, `main.tex:311-315`) | *(omitted)* | Downstream of refuted Section 5 lemmas |

## Refuted Key Results

All four structural pillars of Section 5 (`main.tex:1567-1850`, `arXiv:2602.19649v1`) are refuted
under standard Lean axioms on concrete binary words (`List Bool`) satisfying all standing and local
hypotheses:

- **Lemma 15** (`lem:two-struct`, `main.tex:1612-1624`, `arXiv:2602.19649v1`): disproved by
  `Papers.arxiv_2602_19649.not_lemma_two_struct` (standing-hypothesis non-vacuity witnessed by
  `Papers.arxiv_2602_19649.lemma_two_struct_hypotheses_nonvacuous`). On the 24-bit words
  $w = \mathtt{000000011001001000001000}$ and $w' = \mathtt{001000001001001000001000}$ (Hamming
  distance $2$, edits at $0$-based indices $2$ and $7$), blocks $3$ and $4$ of $\mathrm{LZ77}(w')$
  are each split into exact $3$ blocks of $\mathrm{LZ77}(w)$, yet $b_1 b_2 = \mathtt{110}$ is not
  even a factor of $b'_1 b'_2 = \mathtt{010000010}$.
- **Corollary 16** (`corollary:inclusions`, `main.tex:1634-1642`, `arXiv:2602.19649v1`): disproved by
  `Papers.arxiv_2602_19649.not_corollary_inclusions` and
  `Papers.arxiv_2602_19649.not_corollary_inclusions_from_triples`. On $w = \mathtt{0001100}$
  with $p = 1/3$ (witnessed by $w' = \mathtt{1101100}$, $C(w') = 3$, one triple-split block), every
  element of $\mathcal{P}(w)$ has length $3$, so no strictly nested chain in $\mathcal{P}(w)$ has
  length $\ge p C(w) = 5/3$. Moreover, on the 24-bit pair above with $p = 2/9$, both
  $p C(w') \le 2$ and $p C(w) \le 2$ hold while no strictly nested chain of length $\ge 2$ exists
  among the triple-split pairs $b_1 b_2$.
- **Lemma 17** (`lem:hitting`, `main.tex:1673-1676`, `arXiv:2602.19649v1`, hitting-set assertion):
  disproved by `Papers.arxiv_2602_19649.not_lemma_hitting`. On $w = \mathtt{0101010}$ with
  $p = 1/2$ and $t = \lceil p C(w) \rceil = 2$, the poset $\mathcal{P} = \{\mathtt{01},
  \mathtt{1010}, \mathtt{01010}\}$ has Hasse distances $1, 2, 3$ from $\varepsilon$, so the unique
  sparsest residue class modulo $2$ is $\mathcal{R} = \{\mathtt{1010}\}$, which misses the
  non-saturated strictly nested chain $[\mathtt{01}, \mathtt{01010}]$ of length $2 \ge t$. (The
  pigeonhole cardinality bound $|\mathcal{R}| \le |\mathcal{P}| / t$ is valid and proved as
  `Papers.arxiv_2602_19649.card_sparsest_residue_le`.)
- **Lemma 18** (`lem:witness`, `main.tex:1688-1692`, `arXiv:2602.19649v1`): disproved by
  `Papers.arxiv_2602_19649.not_lemma_witness`. On $w = \mathtt{000001100100}$ with $p = 1/4$
  (positive $2$-MODIFS instance witnessed by $w' = \mathtt{000001000000}$, $C(w') = 4$, one
  triple-split block), $t = \lceil (1/4)\cdot 6 \rceil = 2$, the unique sparsest residue class is
  $\mathcal{R} = \{\mathtt{00001}\}$, and both Hamming-distance-$2$ occurrences of $\mathtt{00001}$
  in $w$ (offsets $5$ and $7$) yield edited words with $0$ triple-split blocks.

Downstream results not formalized (depend on refuted Lemma 15, Corollary 16, Lemma 17, and
Lemma 18): Theorem 6 (`theorem:algorithm`, `main.tex:300-307`) and Theorem 7
(`theorem:algorithm-two-edits`, `main.tex:311-315`).

## Formalization Notes

During formalization of `arXiv:2602.19649v1`, several minor boundary qualifications in Sections 3–4
and the structural gaps in Section 5 were identified and resolved with explicit standard-Lean-axioms
counterexamples and sharp statements:

1. **Lemma 9 and Claim 10 boundary at the word cap (`lem:jump-gap`, `main.tex:645-656`;
   `cl:lower-bound`, `main.tex:729-731`)**: When $g_j^s(\ell) = |w|$ (reaching the cap at the end of
   the word), the strict inequality $g_{j'}^{t+2}(0) \ge \ell + m$ in Claim 10 and the jump-depth
   bound $d_j(0) - d_{j'}(0) \ge s - 2$ in Lemma 9 can fail by $1$
   (`Papers.arxiv_2602_19649.not_claim_lower_bound_literal`,
   `Papers.arxiv_2602_19649.not_lemma_jump_gap_at_cap`). Requiring $\ell + m < |w|$ (or
   equivalently $g_j^s(\ell) < |w|$) yields the sharp bounds
   `Papers.arxiv_2602_19649.claim_lower_bound_of_gt`,
   `Papers.arxiv_2602_19649.claim_lower_bound_of_eq`, and
   `Papers.arxiv_2602_19649.lemma_jump_gap`, which suffice to prove Proposition 8 and Theorem 1
   unconditionally (`Papers.arxiv_2602_19649.prop_interval_bound`,
   `Papers.arxiv_2602_19649.thm_upper_general`).
2. **Proposition 2 at $k = 1$ (`prop:lower-general`, `main.tex:179-185`)**: A single edit can at
   most double $C_{\mathrm{LZ77}}(w)$ (`Papers.arxiv_2602_19649.lz77Complexity_le_two_mul_of_hammingDist_le_one`),
   so $C(w') \ge (3 - \varepsilon) C(w) + k$ cannot hold at $k = 1$ for small $\varepsilon$
   (`Papers.arxiv_2602_19649.not_prop_lower_general_k_eq_one`). For every $k \ge 2$ and
   $\varepsilon > 0$, the sharp lower bound holds and is proved in
   `Papers.arxiv_2602_19649.prop_lower_general` (along with the additive-$k$ family for all
   $k \ge 0$ in `Papers.arxiv_2602_19649.prop_lower_additive_k`).
3. **Corollary 4 additive term (`cor:trichotomy`, `main.tex:205-218`)**: Dividing Theorem 1 by
   $C(w)$ yields an additive $+ 4k / C(w)$ term that is omitted in the literal finite-$n$ display of
   Corollary 4; the literal ratio upper bound without $+ 4k / C(w)$ fails for small $C(w)$
   (`Papers.arxiv_2602_19649.not_cor_trichotomy_literal`). Retaining $+ 4k / C(w)$ gives the exact
   finite-$n$ trichotomy (`Papers.arxiv_2602_19649.cor_trichotomy`), and as $k / C(w) \to 0$ the
   asymptotic trichotomy (`Papers.arxiv_2602_19649.cor_trichotomy_asymptotic`) holds verbatim.
4. **Proposition 5 boundary cases $k = 0$, $k \le 1$, and odd $k = 3$
   (`prop:trichotomy-lower`, `main.tex:261-278`)**: Part 1 requires $k \ge 1$ (refuted at $k = 0$ by
   `Papers.arxiv_2602_19649.not_prop_trichotomy_lower_first_k_eq_zero`), and Part 2 requires
   $k \ge 2$ (refuted for $k \le 1$ by
   `Papers.arxiv_2602_19649.not_prop_trichotomy_lower_second_k_le_one`). Moreover, at odd $k = 3$,
   the proof in `main.tex:1504` writes $k = 2 k'$ and the literal bound $\sqrt{3n/2}(1 - \eta)$ is
   unattainable over any alphabet: partitioning the 3-edit reference-bracket system proves
   $3(c_3 - 3)^2 \le 4|w|$ (`Papers.arxiv_2602_19649.three_mul_clean_three_sq_le_four_mul_length`),
   forcing $C(w) \le \frac{2}{\sqrt{3}}\sqrt{n} + O(1) < \sqrt{\frac{3}{2}}\sqrt{n}$ whenever
   $C(w')/C(w) \to 3$ (`Papers.arxiv_2602_19649.not_prop_trichotomy_lower_second_k_eq_three`).
   Both sharp forms are proved: Part 1 for all $k \ge 1$
   (`Papers.arxiv_2602_19649.prop_trichotomy_lower_first`), Part 2 for all $k \ge 2$ with
   $\lfloor k/2 \rfloor$ (`Papers.arxiv_2602_19649.prop_trichotomy_lower_second`), and Part 2 with
   exact $\sqrt{kn/2}$ for all even $k \ge 2$
   (`Papers.arxiv_2602_19649.prop_trichotomy_lower_second_even`).
5. **Section 5 algorithmic analysis (`sec:algorithm`, `main.tex:1567-1850`)**: As detailed in
   `## Refuted Key Results`, Lemma 15 (`lem:two-struct`, `main.tex:1612-1624`) fails because a
   triple-split block of $\mathrm{LZ77}(w')$ may itself contain an edit or reference the edited
   region independently of an earlier triple-split block
   (`Papers.arxiv_2602_19649.not_lemma_two_struct`, standing-hypothesis witness
   `Papers.arxiv_2602_19649.lemma_two_struct_hypotheses_nonvacuous`); Corollary 16
   (`corollary:inclusions`, `main.tex:1634-1642`) fails both from the mismatch between $p C(w')$
   and $p C(w)$ and from incomparable triple-split pairs
   (`Papers.arxiv_2602_19649.not_corollary_inclusions`,
   `Papers.arxiv_2602_19649.not_corollary_inclusions_from_triples`); Lemma 17 (`lem:hitting`,
   `main.tex:1673-1676`) fails because a strictly nested chain need not be saturated in the Hasse
   diagram and can jump over the chosen residue class modulo $t$
   (`Papers.arxiv_2602_19649.not_lemma_hitting`, while the pigeonhole size bound is proved in
   `Papers.arxiv_2602_19649.card_sparsest_residue_le`); and Lemma 18 (`lem:witness`,
   `main.tex:1688-1692`) fails because no candidate from the sparsest residue class need recover a
   valid edit pair (`Papers.arxiv_2602_19649.not_lemma_witness`). Consequently, the correctness
   proofs of Theorems 6 and 7 (`main.tex:1716-1720, 1762-1765, 1793`) do not go through as written,
   and those two theorems are omitted.
