# Sensitivity and Size Relationships of the Lempel-Ziv Factorization (`arXiv:2608.03351`)

Lean 4 (`v4.36.0`) formalization of Hiroki Shibata and Yuto Fujie, *"Sensitivity and Size Relationships of the Lempel-Ziv Factorization"* (`arXiv:2608.03351`), proving all 28 compiled claims (1 Property, 1 Observation, 7 Lemmas, 13 Theorems, 6 Corollaries) unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Sensitivity and Size Relationships of the Lempel-Ziv Factorization*
- **Author(s)**: Hiroki Shibata, Yuto Fujie
- **Copyright**: Copyright © 2026 Hiroki Shibata, Yuto Fujie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03351 (`arXiv:2608.03351`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

The formalization directly reuses upstream `Mathlib` and `CslibFrontier` libraries:

- `Cslib.BitString.lowBits`, `Cslib.BitString.binaryValue`, `Cslib.BitString.lsbValue` (from `CslibFrontier.Foundations.Data.BitString.Binary` and `CslibFrontier.Foundations.Data.BitString.List.Binary`) in `BitRev.lean` (`binK`, `binInt`, `bitRev`).
- `List.lcpLen` and `List.le_lcpLen_iff` (from `CslibFrontier.Foundations.Data.List.CommonPrefix`) and `List.Lex` / `List.cons_lex_cons_iff` (from `CslibFrontier.Foundations.Data.List.Lex`) in `LexParseBasic.lean`, `LexParseConstruction.lean`, and `LexParse.lean`.

## Module Structure

All declarations live under `namespace Papers.arxiv_2608_03351` and are re-exported by `Papers/arxiv_2608_03351.lean`:

| Module | Contents |
| :--- | :--- |
| `BitRev.lean` | `binK`, `binInt`, `bitRev` ($\pi_k$), `lsb` ($\mathsf{LSB}$), decomposition identities, and `LSB` counts. |
| `LZFactorization.lean` | `phraseStart`, `HasEarlierOcc`, `IsLZLike`, `lzParse`, `lzSize` ($z(S)$), optimality, and structural inequalities. |
| `LexParseBasic.lean` | `lexLcp`, `lexParse`, `lexParseSize` ($v(S)$), Lemma `lem:lex_parse_boundary`, and padding/monotone-map invariance. |
| `SubstringComplexity.lean` | `distinctSubstringsCount`, `substringComplexity` ($\delta(S)$), Property `prop:delta_concatenation`, $\delta(S) \le z(S)$, and sensitivity / worst-case ratio measures. |
| `Collage.lean` | `CollageRule`, `CollageSystem`, `collageSize` ($c(S)$), $c(S^R) = c(S)$, $\delta(S) \le c(S)$, and $c(S) \le 5 z(S)$. |
| `UpperBounds.lean` | Dyadic-bucket upper bounds $z(S), v(S) \le O(\delta(S) \log |S|)$, Theorem `thm:upper_bounds`, and $O(\log n)$ bounds on $\mathsf{Ratio}_{z,c}(n)$ and $\mathsf{Ratio}_{v,z}(n)$. |
| `Sensitivity.lean` | Alphabet $\Sigma$, blocks $R_x$, strings $S, T$, Observation `obs:equal_substring_offsets`, Theorems `thm:z_ST`, `thm:z_T`, Lemma `lem:T_unique_occs`, Theorem `thm:truncate_sensitivity_lowerbound`, and $\Theta(\log n)$ corollaries for $\mathsf{DPre}_z$, $\mathsf{Rot}_z$, $\mathsf{DSub}_z$. |
| `ReversalCollage.lean` | Theorems `thm:z_T_reverse`, `thm:reversal_sensitivity_lower_bound`, `thm:collage_vs_lz`, and $\Theta(\log n)$ corollaries for $\mathsf{Rev}_z$ and $\mathsf{Ratio}_{z,c}$. |
| `LexParseConstruction.lean` | Alphabet $\Sigma'$, blocks $P_x, Q_x$, strings $U, V$, Theorem `thm:z_UV`, valid pairs $P$, substrings $H_{x,j}$, and Lemma `lem:lex_large_occurrences`. |
| `LexParse.lean` | Theorems `thm:v_UV`, `thm:lex_lz_lowerbound`, and $\Theta(\log n)$ corollary for $\mathsf{Ratio}_{v,z}$. |
| `IncreasingTrees.lean` | `IncreasingTree`, `depth`, `height`, `cost`, `minTreeCost` ($C(n, h)$), Lemmas `lem:recursive_tree_recurrence`, `lem:recursive_tree_bound`, and Theorem `thm:recursive_tree_cost_bound`. |
| `LZLikeEncoding.lean` | `LZLikeEncoding`, `tau` ($\tau_{\mathcal{E}}$), `depth`, `height`, `zHat` ($\hat{z}_h(S)$), and $\hat{z}_{|S|}(S) = z(S)$. |
| `HeightBounded.lean` | Lemma `lem:block_lcs_bound`, `charTree` ($\mathcal{T}_x$), Lemma `lem:cost_4mf`, Theorem `thm:lz_height_phrase_bound`, final asymptotic trade-off theorem for $\hat{z}_{h(n)}(S)$, and concrete non-vacuity witnesses. |

## Formalization Coverage

Every compiled claim in `main.tex` is formalized 1:1 in `namespace Papers.arxiv_2608_03351`:

| Source claim (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Property `prop:delta_concatenation` (L250–252) | `delta_concatenation` | `SubstringComplexity.lean` |
| Theorem `thm:upper_bounds` (L276–279) | `upper_bounds` | `UpperBounds.lean` |
| Observation `obs:equal_substring_offsets` (L353–357) | `equal_substring_offsets` | `Sensitivity.lean` |
| Theorem `thm:z_ST` (L391–393) | `z_ST` | `Sensitivity.lean` |
| Lemma `lem:T_unique_occs` (L415–419) | `T_unique_occs` | `Sensitivity.lean` |
| Theorem `thm:z_T` (L450–452) | `z_T` | `Sensitivity.lean` |
| Theorem `thm:truncate_sensitivity_lowerbound` (L486–488) | `truncate_sensitivity_lowerbound` | `Sensitivity.lean` |
| Corollary: Sensitivity to Prefix Deletion (L512–514) | `dPre_z_isTheta` | `Sensitivity.lean` |
| Corollary: Sensitivity to Cyclic Rotation (L517–519) | `rot_z_isTheta` | `Sensitivity.lean` |
| Corollary: Sensitivity to Substring Deletion (L534–536) | `dSub_z_isTheta` | `Sensitivity.lean` |
| Theorem `thm:z_T_reverse` (L554–556) | `z_T_reverse` | `ReversalCollage.lean` |
| Theorem `thm:reversal_sensitivity_lower_bound` (L588–590) | `reversal_sensitivity_lower_bound` | `ReversalCollage.lean` |
| Corollary: Sensitivity to String Reversal (L616–618) | `rev_z_isTheta` | `ReversalCollage.lean` |
| Theorem `thm:collage_vs_lz` (L628–630) | `collage_vs_lz` | `ReversalCollage.lean` |
| Corollary: $\mathsf{Ratio}_{z,c}(n) \in \Theta(\log n)$ (L642–644) | `ratio_z_c_isTheta` | `ReversalCollage.lean` |
| Theorem `thm:z_UV` (L713–715) | `z_UV` | `LexParseConstruction.lean` |
| Lemma `lem:lex_parse_boundary` (L734–739) | `lex_parse_boundary` | `LexParseBasic.lean` |
| Lemma `lem:lex_large_occurrences` (L786–788) | `lex_large_occurrences` | `LexParseConstruction.lean` |
| Theorem `thm:v_UV` (L827–829) | `v_UV` | `LexParse.lean` |
| Theorem `thm:lex_lz_lowerbound` (L858–860) | `lex_lz_lowerbound` | `LexParse.lean` |
| Corollary: $\mathsf{Ratio}_{v,z}(n) \in \Theta(\log n)$ (L883–885) | `ratio_v_z_isTheta` | `LexParse.lean` |
| Lemma `lem:recursive_tree_recurrence` (L930–935) | `recursive_tree_recurrence` | `IncreasingTrees.lean` |
| Lemma `lem:recursive_tree_bound` (L986–989) | `recursive_tree_bound`, `recursive_tree_bound_int` | `IncreasingTrees.lean` |
| Theorem `thm:recursive_tree_cost_bound` (L1016–1021) | `recursive_tree_cost_bound`, `minTreeCost_cost_bound` | `IncreasingTrees.lean` |
| Lemma `lem:block_lcs_bound` (L1036–1040) | `block_lcs_bound`, `block_lcs_bound_real` | `HeightBounded.lean` |
| Lemma `lem:cost_4mf` (L1080–1083) | `cost_4mf` | `HeightBounded.lean` |
| Theorem `thm:lz_height_phrase_bound` (L1105–1108) | `lz_height_phrase_bound`, `zHat_strS_lower_bound` | `HeightBounded.lean` |
| Theorem: Asymptotic Height-Bounded LZ Bounds (L1137–1144) | `height_bounded_lz_bounds` | `HeightBounded.lean` |

## Verification

Verified with:

- `lake build`
- `lake exe module-system Papers.arxiv_2608_03351`
- `lake exe axioms --module Papers.arxiv_2608_03351`
- `lake exe runLinter --no-build`
