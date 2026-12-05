# Maximal Rank of $4\times 4\times 4$ and $k\times 4\times 3$ Tensors over $\mathbb{F}_2$

Lean 4 formalization of the mathematical definitions, canonicalization theory, depth-first search
pruning inequalities, substitution and expansion rank bounds, exact maximal rank theorems, and
explicit high-rank tensor decompositions from `arXiv:2609.05648v1`.

## Formalization Notes

The notes below record two minor typographical range discrepancies in the prose consequences
following Lemma 9 in Jason Yang, *"Maximal rank of $4\times 4\times
4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$"*, `arXiv:2609.05648v1`
(`max_rank_4_x_4_x_4,_k_x_4_x_3_paper.tex`). All numbered lemmas in the paper hold as stated.

---

### 1. Index Range for $\mathcal{R}_{\mathbb{F}_2}(k, 4, 3) = 11$ (Section 4, line 500, `arXiv:2609.05648v1`)

- **Source location**: Section 4, page 7 (`max_rank_4_x_4_x_4,_k_x_4_x_3_paper.tex`, line 500,
  immediately after Lemma 9 `\label{lower-bound-minus-3}`).
- **Source statement**:
  > *"As a consequence, $\mathcal{R}(k, 4, 3) = 11$ for $0 \le k \le 11$, so we only need to run
  > our algorithm on $k \times 4 \times 3$ for $k \le 8$."*
- **Discussion**:
  Specializing Lemma 9 ($\mathcal{R}_{\mathbb{F}_2}(m n - 3, m, n) = m n - 1$) and Lemma 8
  ($\mathcal{R}_{\mathbb{F}_2}(m n - 1, m, n) = m n - 1$) to $(m, n) = (4, 3)$ yields
  $\mathcal{R}_{\mathbb{F}_2}(9, 4, 3) = 11$ and $\mathcal{R}_{\mathbb{F}_2}(11, 4, 3) = 11$, so
  monotonicity in $k$ gives $\mathcal{R}_{\mathbb{F}_2}(k, 4, 3) = 11$ for $9 \le k \le 11$. As the
  second half of the sentence (*"so we only need to run our algorithm on $k \times 4 \times 3$ for
  $k \le 8$"*) and Table 3 (line 624) make clear, the lower bound $0 \le k$ is a typographical slip
  for $9 \le k$: for $k = 1 \in [0, 11]$, a $1 \times 4 \times 3$ tensor has rank equal to the
  matrix rank of its unique $4 \times 3$ slice, so
  $\mathcal{R}_{\mathbb{F}_2}(1, 4, 3) = \min(4, 3) = 3 \ne 11$ (and for $k = 0$,
  $\mathcal{R}_{\mathbb{F}_2}(0, 4, 3) = 0 \ne 11$).
- **Lean counterexample & amended theorem** (`Papers/arxiv_2609_05648/MaxRank.lean`):
  - Counterexample at $k = 1$: `Papers.arxiv_2609_05648.maxRank_zmod2_one_four_three`
    (`maxRank (ZMod 2) 1 4 3 = 3`) and
    `Papers.arxiv_2609_05648.maxRank_zmod2_one_four_three_ne_eleven`
    (`maxRank (ZMod 2) 1 4 3 ≠ 11`).
  - Amended statement ($9 \le k \le 11$):
    `Papers.arxiv_2609_05648.maxRank_zmod2_four_three_eq_eleven`
    (`9 ≤ k → k ≤ 11 → maxRank (ZMod 2) k 4 3 = 11`).

---

### 2. Upper Bound on $k$ for $\mathcal{R}_{\mathbb{F}_2}(k, 3, 3) = 8$ (Section 4, line 501, `arXiv:2609.05648v1`)

- **Source location**: Section 4, page 7 (`max_rank_4_x_4_x_4,_k_x_4_x_3_paper.tex`, line 501,
  immediately after Lemma 9 `\label{lower-bound-minus-3}`).
- **Source statement**:
  > *"Furthermore, $\mathcal{R}(k, 3, 3) = 8$ for all $k \ge 6$, which, combined with prior work,
  > solves max rank for all $k \times 3 \times 3$ shapes."*
- **Discussion**:
  Specializing Lemma 9 and Lemma 8 to $(m, n) = (3, 3)$ gives
  $\mathcal{R}_{\mathbb{F}_2}(6, 3, 3) = 8$ and $\mathcal{R}_{\mathbb{F}_2}(8, 3, 3) = 8$, which by
  monotonicity establishes $\mathcal{R}_{\mathbb{F}_2}(k, 3, 3) = 8$ for $6 \le k \le 8$. For
  $k \ge 9$, however, the nine standard basis matrices $E_{j, l} \in \mathbb{F}_2^{3 \times 3}$ span
  all of $\mathbb{F}_2^{3 \times 3}$ (dimension $9$), so a $k \times 3 \times 3$ tensor whose slices
  include all nine $E_{j, l}$ has axis-$0$ rank $9$ and tensor rank $9$. Consequently,
  $\mathcal{R}_{\mathbb{F}_2}(k, 3, 3) = 9 \ne 8$ for all $k \ge 9$ (consistent with Table 3,
  line 623, which lists $\mathcal{R}(9, 3, 3) = 9$).
- **Lean counterexample & amended theorem** (`Papers/arxiv_2609_05648/MaxRank.lean`):
  - Counterexample at $k = 9$: `Papers.arxiv_2609_05648.maxRank_zmod2_nine_three_three`
    (`maxRank (ZMod 2) 9 3 3 = 9`) and
    `Papers.arxiv_2609_05648.maxRank_zmod2_nine_three_three_ne_eight`
    (`maxRank (ZMod 2) 9 3 3 ≠ 8`).
  - Amended statement ($6 \le k \le 8$):
    `Papers.arxiv_2609_05648.maxRank_zmod2_three_three_eq_eight`
    (`6 ≤ k → k ≤ 8 → maxRank (ZMod 2) k 3 3 = 8`).

## Source & Attribution

- **Title**: *Maximal rank of $4\times 4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$*
- **Author(s)**: Jason Yang
- **Copyright**: Copyright © 2026 Jason Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05648 (`arXiv:2609.05648v1`); arXiv cs.SC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations across `Papers/arxiv_2609_05648/` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms:

1. **Multidimensional Arrays, CP Rank, Mode Products, Conciseness, and Isomorphism (`Defs.lean`)**:
   - General $D$-dimensional tensors `Tensor D n F := ((d : Fin D) → Fin (n d)) → F` and
     $3$-dimensional tensors `Tensor3 k m n F := Fin k → Matrix (Fin m) (Fin n) F`, connected by
     the linear equivalence `tensor3Equiv` (`rank3_eq_tensorRank`).
   - Vector outer products (`outerVec`, `outer3`), factor-matrix canonical polyadic decompositions
     $\left[\!\left[A_0, \dots, A_{D-1}\right]\!\right]$ (`cpd`, `cpd3`),equivalence with sums of
     rank-$1$ outer products (`hasRankAtMost_iff_exists_sum_outerVec`,
     `hasRank3AtMost_iff_exists_sum_outer3`), and tensor rank (`tensorRank`, `rank3`).
   - Tensor outer product (`tensorOuter`), mode-$d$ matrix multiplication $M \times_d T$
     (`modeMatrixProd`, `mulMode0`, `mulMode1`, `mulMode2`), and mode-$d$ vector contraction
     $v \times_d T$ (`modeVecContract`, `contractMode0`, `contractMode1`, `contractMode2`).
   - Axis-$d$ slices, slice spans, axis-$d$ rank (`axisRank`, `axisRank0`, `axisRank1`,
     `axisRank2`), axis-$d$ conciseness and full conciseness (`IsAxisConcise`, `IsConcise`,
     `IsAxis0Concise`, `IsConcise3`), prefix slicing $T_{:p, \dots}$ (`prefixTensor`, `prefix3`),
     and axis-$0$ concatenation $\mathrm{cat}_0(S, M)$ (`cat0`).
   - General linear group isomorphism $T \sim T'$ (`Isomorphic`, `Isomorphic3`, `Isomorphic2`) and
     invariance of tensor rank and axis ranks under isomorphism (`tensorRank_eq_of_isomorphic`,
     `rank3_eq_of_isomorphic3`, `axisRank0_eq_of_isomorphic3`).

2. **Lexical Canonicalization and Non-Isomorphic Enumeration Theory (`Canonicalization.lean`)**:
   - Row-major lexical linear orders on matrices (`matLexLT`, `matLexLE`), $3\mathrm{D}$ tensors
     (`tensor3LexLT`, `tensor3LexLE`), and $D$-dimensional tensors (`tensorLexLT`, `tensorLexLE`),
     together with lexical canonicalization $\mathrm{can}(T)$ (`can2`, `can3`, `can`).
   - **Lemma 1**: Prefix canonicality $T = \mathrm{can}(T) \implies
     T_{:p, \dots} = \mathrm{can}(T_{:p, \dots})$ (`prefix3_can3_eq_self`,
     `prefixTensor_can_eq_self`).
   - **Lemma 2**: Leading-zero slice bound
     $\mathrm{can}(T)_{:n_0 - r, \dots} = 0$ where $r$ is the axis-$0$ rank of $T$
     (`prefix3_can3_sub_axisRank0_eq_zero`, `prefix3_can3_sub_axisRank0_eq_zero_zmod2`,
     `prefixTensor_can_sub_axisRank_eq_zero`).
   - **Lemma 3**: Explicit $2\mathrm{D}$ matrix canonicalization
     $\mathrm{can}(M) = \begin{bmatrix} 0 & 0 \\ 0 & H_r \end{bmatrix}$ where $r = \mathrm{rk}(M)$
     and $H_r$ is the $r\times r$ anti-diagonal reversal matrix (`reversalMatrix`,
     `canonicalMatrix`, `can2_eq_canonicalMatrix`, `can2_eq_canonicalMatrix_zmod2`,
     `isomorphic2_iff_rank_eq`, `matLexLT_can2_iff_rank_lt`).
   - Section 2.1 prefix dominance $T \ge_0 S$ (`GeZero`, `exists_isomorphic3_prefix3_of_geZero`,
     `geZero_of_isomorphic3`, `geZero_trans`), mode-$(1,2)$ isomorphism (`Iso12`), the stabilizer
     subgroup $G_V$ (`stab12`, `orbitStab12`) and orbit characterization
     $\mathrm{iso12}(\mathrm{cat}_0(V, M), \mathrm{cat}_0(V, M')) \iff M' \in G_V \cdot M$
     (`iso12_cat0_iff_mem_orbitStab12`), and axis-$0$ canonicalization $\mathrm{can}_0(T)$ (`Iso0`,
     `can0`, `can3_lexLE_can0`, `can0_can3`).

3. **Concise Rank-Threshold Splitting and DFS Pruning Inequalities (`Pruning.lean`)**:
   - Section 3 factor-matrix splitting for axis-$0$ concise tensors: $\mathrm{rk}(T) \le R$ ($R \ge
     n_0$) holds if and only if $T = \left[\!\left[\dots, [A_d \mid B_d], \dots\right]\!\right]$
     with $A_0 \in \mathrm{GL}(n_0, \mathbb{F})$ (`hasRank3AtMost_iff_exists_invertible_split`,
     `hasRankAtMost_iff_exists_invertible_split`).
   - Axis-$0$ normalization $Q \times_0 T = \left[\!\left[I, A_1, A_2\right]\!\right] +
     \left[\!\left[X, B_1, B_2\right]\!\right]$ (`mulMode0_inv_eq_add_cpd3`), slice isolation
     (`contractMode0_inv_sub_eq_vecMulVec`), the rank-$1$ difference solution set $S$ (`cpdSolSet`),
     the span dimension criterion $\dim\mathrm{span}\{q \mid (q, x) \in S\} = n_0$
     (`hasRank3AtMost_iff_exists_finrank_span_cpdSolSet`), and the equivalence between tensor rank
     $\le 1$ and axis-$d$ rank $\le 1$ for all $d$ (`rank3_le_one_iff_axisRank_le_one`).
   - Section 3.1 DFS pruning functions $f_{T; P_1, P_2}(v)$ (`pruneF`, `pruneFD`) and
     $g_{C_0}(v) = \mathrm{nnz}(v C_0)$ (`vecNNZ`, `vecNZ`, `pruneG`), the fundamental pointwise
     pruning inequality $f_{T; (B_1)_{:,:p}, (B_2)_{:,:p}} \le_{\mathrm{ptwise}} g_{C_0}$ for a full
     row-rank matrix $C_0 \in \mathbb{F}^{n_0 \times (R - p)}$ (`rank_contractMode0_sub_le_pruneG`,
     `exists_fullRowRank_pruneF_le_pruneG`), and the bit-array compression equivalence
     (`forall_pruneF_le_pruneG_iff_compressed`).
   - The four fallback pruning criteria (lines 408–437):
     1. **"rref"** (`finrank_span_le_sub_add_one_eq`, `finrank_span_pruneF_le_sub_add_one_eq`):
        $\dim\mathrm{span}\{v \in \mathbb{F}^{n_0} \mid f(v) \le R' - n_0 + 1\} = n_0$.
     2. **"Laskowski"** (`laskowski_sum_sub_ge`, `laskowski_sum_sub_pruneF_ge`):
        $\sum_{v \in \mathbb{F}^{n_0}} (R' - f(v)) \ge R' |\mathbb{F}|^{n_0 - 1}$.
     3. **$\mathbb{F}_2$ codimension-$1$ bound** (`finrank_span_le_sub_ge_pred_zmod2`,
        `finrank_span_pruneF_le_sub_ge_pred_zmod2`): over $\mathbb{F}_2$ for $R' \ge n_0 + 2$,
        $\dim\mathrm{span}\{v \in \mathbb{F}_2^{n_0} \mid f(v) \le R' - n_0\} \ge n_0 - 1$.
     4. **Degree-$k$ generalized Laskowski bound** (`sum_choose_sub_ge`,
        `sum_choose_sub_pruneF_ge`): for $1 \le k < n_0$,
        $\sum_{v \in \mathbb{F}^{n_0}} \binom{R' - f(v)}{k} \ge \binom{R'}{k} |\mathbb{F}|^{n_0 - k}$.

4. **Maximum Rank Bounds, Substitution Method, and High-Rank Constructions (`MaxRank.lean`)**:
   - Maximum tensor rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ (`maxRank`) with dimension bounds,
     monotonicity, axis-permutation invariance, and base values $\mathcal{R}_{\mathbb{F}}(0, m, n) =
     0$, $\mathcal{R}_{\mathbb{F}}(1, m, n) = \min(m, n)$, and $\mathcal{R}_{\mathbb{F}}(k, m, n) =
     m n$ for $k \ge m n$.
   - **Lemma 4 & Remark 5**: Substitution method along any axis
     (`exists_rank3_sub_one_of_contractMode0_ne_zero`,
     `exists_tensorRank_sub_one_of_modeVecContract_ne_zero`), $1$-hot slice elimination
     (`exists_delete_slice0_rank3_add_one_le`), and the full-row-rank $(n_0 - 1)\times n_0$
     projection matrix reformulation (`exists_fullRowRank_notMem_rowSpan_rank3_le`).
   - **Example 6**: Exact rank $3$ of the $2\times 2\times 2$ tensor `example222 F` over any field
     `F` (`rank3_example222`).
   - **Lemma 7**: Expansion lower bound
     $\mathcal{R}_{\mathbb{F}}(k + p, m', n') \ge \mathcal{R}_{\mathbb{F}}(k, m, n) + p$ for
     $m' \ge m$, $n' \ge n$, and $p \le m' n' - m n$ (`maxRank_add_ge_of_le_sub`).
   - **Lemma 8**: Exact identity
     $\mathcal{R}_{\mathbb{F}}(m n - 1, m, n) = m n - 1$ for $m, n \ge 1$ over any field
     (`maxRank_mul_sub_one`).
   - **Rank-$5$ $3\times 3\times 2$ Witness & Lemma 9**: Proof that
     the $3\times 3\times 2$ tensor `tensor332` has rank $5$ over $\mathbb{F}_2$
     (`rank3_tensor332`, `maxRank_zmod2_three_three_two`), and proof of Lemma 9 that
     $\mathcal{R}_{\mathbb{F}_2}(m n - 3, m, n) = m n - 1$ for all $m \ge 2, n \ge 2$ with
     $(m, n) \ne (2, 2)$ (`maxRank_zmod2_mul_sub_three`), yielding
     $\mathcal{R}_{\mathbb{F}_2}(k, 4, 3) = 11$ for $9 \le k \le 11$
     (`maxRank_zmod2_four_three_eq_eleven`), $\mathcal{R}_{\mathbb{F}_2}(k, 3, 3) = 8$ for
     $6 \le k \le 8$ (`maxRank_zmod2_three_three_eq_eight`), and
     $\mathcal{R}_{\mathbb{F}_2}(k, 4, 4) = 15$ for $13 \le k \le 15$
     (`maxRank_zmod2_four_four_eq_fifteen`).
   - **Section 5 Example Tensors, Remarks 10–11, Optimal Decompositions, and Section 5.1 Bounds**:
     Explicit Table 2 tensors (`tensor244`, `tensor344`, `tensor444`, `tensor243`, `tensor343`,
     `tensor443`, `tensor643`, `tensor843`), exact ranks `rank3_tensor243 = 5`,
     `rank3_tensor343 = 6`, `rank3_tensor244 = 6`, explicit optimal decompositions
     (`rank3_tensor344_le_eight`, `rank3_tensor443_le_eight`, `rank3_tensor444_le_nine`,
     `rank3_tensor643_le_nine`, `rank3_tensor843_le_ten`), Remark 10 Kronecker product factorization
     `tensor444 = kronecker3 tensor222A tensor222B` into the two non-isomorphic rank-$3$
     $2\times 2\times 2$ tensors (`tensor444_eq_kronecker3`, `rank3_tensor222A`, `rank3_tensor222B`,
     `not_isomorphic3_tensor222A_tensor222B`), Remark 11 augmentation lower bounds from `tensor333`
     and `tensor533` (`rank3_tensor333_add_three_le_rank3_tensor643`,
     `rank3_tensor533_add_three_le_rank3_tensor843`), and the Section 5.1 lower bounds for
     $\mathcal{R}_{\mathbb{F}}(k, 4, 4)$ (`maxRank_four_four_le_five_four_four`,
     `maxRank_four_four_ge_four_four_three_add`, `maxRank_four_four_ge_sub_four_add_four`).

The multi-hour C++ exhaustive enumeration counts and computer-search upper bounds in Tables 1–3
($2{,}295{,}780$ canonical $4\times 4\times 4$ tensors and $158{,}071$ canonical $8\times 4\times 3$
tensors) are external computational search outputs and are outside the scope of in-kernel evaluation.

## Module Structure

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_05648/Defs.lean` | Sections 1.1, 2 | $D$-dimensional and $3\mathrm{D}$ tensors, CP decompositions, rank, mode products, contractions, axis ranks, conciseness, prefix/concatenation, and general linear isomorphism |
| `Papers/arxiv_2609_05648/Canonicalization.lean` | Section 2, Section 2.1 | Row-major lexical orders, canonicalization `can`/`can3`/`can2`, Lemmas 1–3, `GeZero`, `Iso12`, stabilizer orbits $G_V$, and `can0` |
| `Papers/arxiv_2609_05648/Pruning.lean` | Section 3, Section 3.1 | Concise invertible factor-matrix splitting, solution set $S$ span rank criterion, rank-$\le 1$ axis-rank equivalence, DFS pruning functions $f$ and $g$, compression equivalence, and the 4 fallback pruning criteria |
| `Papers/arxiv_2609_05648/MaxRank.lean` | Sections 4, 5 | Maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$, Lemma 4, Remark 5, Example 6, Lemmas 7–9, Table 2 tensors, Remarks 10–11, optimal decompositions, and Section 5.1 bounds |
| `Papers/arxiv_2609_05648.lean` | All | Top-level umbrella re-exporting all modules |
| `## Formalization Notes` | Section 4 (lines 500–501) | Notes and counterexamples for the two typographical index-range slips following Lemma 9 |
