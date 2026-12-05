# Formalization of `arXiv:2609.17732v1`

Lean 4 formalization of Artyom Kuninets, Ekaterina Malygina, and Evgeniy Melnichuk,
*A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes with Arbitrary Divisors*
(`arXiv:2609.17732v1`).

All results across `Papers/arxiv-2609.17732/` and its supporting `PaperLib/` modules are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven statement and
boundary discrepancies identified in the source LaTeX (`Attack.tex`)
are formally disproved under standard Lean axioms and repaired in full in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes with Arbitrary Divisors*
- **Author(s)**: Artyom Kuninets, Ekaterina Malygina, Evgeniy Melnichuk
- **Copyright**: Copyright © 2026 Artyom Kuninets, Ekaterina Malygina, Evgeniy Melnichuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17732 (`arXiv:2609.17732v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv-2609.17732.lean` — root umbrella exporting all submodules of `Papers.arxiv_2609_17732`.
- [Defs.lean](Papers/arxiv_2609_17732/Defs.lean) — elliptic Goppa codes, `[CMP17]` `P`-filtration (`pFiltrationV`, `pFiltrationU`), McEliece key generation (`McElieceEllipticPublicKey`, `systematicGeneratorMatrix`, `McElieceEllipticKey`), Shkuratov system and curve-isomorphism maps, tangent slopes, Taylor expansion sequences, single/double-point Riemann–Roch functions, and `rrInvolution`.
- [RiemannRochSingle.lean](Papers/arxiv_2609_17732/RiemannRochSingle.lean) — characteristic-2 and short-Weierstrass Taylor specializations (`alg:R-R_single_char_2_3`), explicit bases of `L(k P)` (`lem:R-R_single`), and monomial bases of `L(k P_∞)` (`alg:McEliece_keygen` Step 3).
- [RiemannRochBases.lean](Papers/arxiv_2609_17732/RiemannRochBases.lean) — Abel–Jacobi theorem `Pic⁰(E) ≃+ E(F)` (`th:abel-jacobi`), degree-2 involution fibre characterization (`lem:involution`), and arbitrary-divisor Riemann–Roch bases `L(∑ k_i P_i)` (`th:R-R_Arbitrary`).
- [FiltrationAndShkuratov.lean](Papers/arxiv_2609_17732/FiltrationAndShkuratov.lean) — `[CMP17]` Propositions 20 and 23 (`prop:V_i`, `prop:U_i`), base cases `V_0`/`V_{-1}`, shortened dual error-correcting pairs, McEliece generator matrix left/right equivalence (`alg:McEliece_keygen`), Shkuratov algebraic and curve-isomorphism constraints (`alg:a1`, `eq1`), and `shkuratovSystem_nonvacuous`.
- [AttackWithHints.lean](Papers/arxiv_2609_17732/AttackWithHints.lean) — short-Weierstrass quadratic fibre equation, three-hint recovery of `D` (`th:my_attack_D`, `alg:attack`), exact three-case failure probability bound `≤ 66 / ((N - 1)(N - 2))`, and ramification expectation (`rem:ramification`).
- [RecoveryOfG.lean](Papers/arxiv_2609_17732/RecoveryOfG.lean) — support and multiplicity recovery of `G` (`th:my_attack_G`, `alg:attack_G`) and §3.3 degree-extension reductions via dualizing (`deg G ≥ n/2 + 1`) and puncturing/shortening (`deg G = n/2`).
- [AttackNoHints.lean](Papers/arxiv_2609_17732/AttackNoHints.lean) — automorphism and translation/reflection invariance (`lem:translation`), fast `C^(2)` support test (`prop:supp_G_fast`), no-hints equivalent-key recovery (`th:my_attack_no_hints`, `alg:attack_no_hints`), value-set size `2|V| + 2 = N + N₂`, survivor bounds, and Hasse complexity estimates (`rem:expected_complexity`, `rem:number_of_codes`).
- [WitnessesAndRemarks.lean](Papers/arxiv_2609_17732/WitnessesAndRemarks.lean) — logarithmic expected-survivor bound `q² ρ^(n - 1) ≤ 1` (`rem:expected_complexity`) and joint non-vacuity witnesses (`attack_joint_nonvacuous`, `degree_reductions_joint_nonvacuous`) on `y² = x³ + 2 / ZMod 13`.
- [ErrataFiltration.lean](Papers/arxiv_2609_17732/ErrataFiltration.lean) and [ErrataAttack.lean](Papers/arxiv_2609_17732/ErrataAttack.lean) — standard-Lean-axioms counterexamples for the seven source statement discrepancies documented in [Formalization Notes](#formalization-notes).

Supporting reusable `PaperLib` modules formalized under standard Lean axioms:
- `PaperLib/InformationTheory/Coding/SchurProductExt.lean` — Schur product, Schur square, Schur conductor, error-correcting pairs, and `[CMP17]` Proposition 20 / 23 filtration identities for algebraic-geometry Goppa codes.
- `PaperLib/FieldTheory/FunctionField/GoppaFiltration.lean` — star-product filtration recurrences for function-field Goppa evaluation codes.
- `PaperLib/FieldTheory/FunctionField/BasepointFreePencil.lean` and `PaperLib/FieldTheory/FunctionField/MumfordSurjectivity.lean` — basepoint-free pencil theorem and Mumford surjectivity supporting the algebraic-geometry star-product machinery.
- `PaperLib/AlgebraicGeometry/EllipticCurve/TorsionBounds.lean` — torsion-subgroup cardinality bounds `N₂ ∈ {1, 2, 4}` (`N₂ ≤ 4`) and `N₃ ≤ 9` on elliptic curves over finite fields.

## Correspondence with Source Claims (`Attack.tex`)

| Source item (`Attack.tex`) | Primary Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| §2.1 Definition (L239) & §3 (L302) | `ellipticGoppaCode`, `finrank_ellipticGoppaCode_of_degree_lt`, `sub_degree_le_hammingMinDist_ellipticGoppaCode` | Canonical `TauCeti.Divisor.goppaEvalCode` carrier |
| Hasse bound (L299–300) | `card_ellipticPoint_hasse_floor_bounds` | `q + 1 - ⌊2√q⌋ ≤ \|E(F_q)\| ≤ q + 1 + ⌊2√q⌋` |
| `alg:McEliece_keygen` (L310–340) | `McElieceEllipticPublicKey`, `systematicGeneratorMatrix`, `McElieceEllipticKey`, `systematicGeneratorMatrix_eq_mul_of_generatedBy`, `infinityBasis` | Includes `S * G_gen = (I_k \| G_pub)` and right permutation matrix |
| `prop:V_i` (L360–373) | `pFiltrationV_neg_rec`, `mem_pFiltrationV_neg_rec_iff`, `pFiltrationV_pos_rec`, `mem_pFiltrationV_pos_rec_iff` | Sharp `i ≤ deg G - 2g - 1` (repaired; see [Formalization Notes](#formalization-notes)) |
| `prop:U_i` (L375–387) | `pFiltrationU_eq_schurConductor`, `pFiltrationV_eq_schurConductor`, `pFiltration_recover_U2_V2` | Full regime `5 ≤ deg G ≤ n/2 - 1` |
| `V_0`, `V_{-1}`, ECP (L392–404) | `pFiltrationV_zero`, `pFiltrationV_neg_one`, `isErrorCorrectingPair_shortenAt_euclideanDual`, `eq_of_restrict_compl_mem_euclideanDual_ellipticGoppaCode` | Shortened dual `C'` (repaired; see [Formalization Notes](#formalization-notes)) |
| `alg:a1` & `eq1` (L415–491) | `linearIndependent_one_shkuratovG1`, `shkuratov_eq1_iff`, `shkuratovCurveIso_quadratic_vanishing`, `shkuratovSystem_nonvacuous` | Derives `l = 0`, `c₃ = a/c`, `c₂ = -e`, `c₁ = a₂ a - b`, `b = 0` |
| `th:abel-jacobi` (L515–530) | `divisorSum_surjective`, `divisorSum_eq_zero_iff_mem_principal`, `degreeZeroDivisorClassEquivPoint` | `Pic⁰(E) ≃+ E(F)` |
| `lem:involution` (L535–552) | `principal_rrDoublePoleFn`, `rrDoublePolePointEval_linear_eq_iff`, `rrInvolution_eq_tfae` | Degree-2 fibre `{R, τ_P(R)}` and `2`-torsion equivalences |
| `th:my_attack_D`, `alg:attack` (L555–879) | `shortWeierstrass_fibre_identity`, `candidateFibreSet_inter_eq_singleton`, `recoverD_from_three_hints`, `prob_hintsRecoverCondition_false_le` | Repaired `≤ 66 / ((N-1)(N-2))` and general Weierstrass slope |
| `rem:ramification` (L831–845) | `card_ramified_positions_le`, `expected_ramified_positions_eq` | Ramified count `≤ N₂ - 1 ≤ 3` and expectation `m(N₂ - 1)/(N - 1)` |
| `th:my_attack_G`, `alg:attack_G` (L895–952) | `eval_doublePointBasisFn_mem_ellipticGoppaCode_iff`, `eval_singlePointBasisFn_mem_ellipticGoppaCode_iff`, `eq_of_ellipticGoppaCode_eq_of_affine_support` | Repaired rational affine support, `\|supp G\| ≥ 2`, `deg G ≤ n - 3`, all chars |
| §3.3 degree remarks (L959–961) | `high_degree_dual_reduction`, `half_degree_puncture_and_shorten_reduction`, `degree_reductions_joint_nonvacuous` | Dualizing for `deg G ≥ n/2 + 1`, puncturing/shortening for `deg G = n/2` |
| `lem:translation` & Remark (L988–1006) | `ellipticGoppaCode_aut_eq`, `autPointAct_reflection`, `ellipticGoppaCode_translation_eq` | Curve automorphisms, translations `t_R`, reflections `t̄_S` |
| `prop:supp_G_fast` (L1009–1027) | `eval_rrDoublePoleFn_mem_schurSquare_of_mem_supp`, `eval_rrDoublePoleFn_mem_schurSquare_iff`, `eval_genericX_mem_schurSquare_iff` | Sharp `↔` under `2 deg G + 2 < n` (repaired; see [Formalization Notes](#formalization-notes)) |
| `th:my_attack_no_hints`, `alg:attack_no_hints` (L1031–1169) | `card_noHintsValueSet`, `sum_noHintsTests_le`, `recoverEquivalentKey_no_hints`, `recoverEquivalentKey_no_hints_complete`, `attack_joint_nonvacuous` | Repaired existential `σ = t_R` formulation; `2\|V\| + 2 = N + N₂` |
| `rem:expected_complexity`, `rem:number_of_codes` (L1118–1184) | `noHintsValueSet_ratio_le_hasse_bound`, `noHintsValueSet_ratio_lt_two_thirds_of_le`, `expected_survivors_le_one_of_log_bound`, `noHints_expected_survivors_le_one_of_le`, `unusable_noHints_position_fraction_le` | `ρ < 2/3`, `(1 - ρ)⁻¹ ≤ 3` for `q ≥ 64`, `q² ρ^(n-1) ≤ 1`, usable fraction `≥ 1 - 3/(N - 1)` |
| `lem:R-R_single` (L1219–1237) | `ellipticPlace_ord_singlePointBasisFn_self`, `ord_singlePointBasisFn_nonneg_of_ne`, `singlePointBasis` | Repaired pole-order condition at `P_∞` (see [Formalization Notes](#formalization-notes)) |
| `th:R-R_Arbitrary` (L1239–1273) | `doublePointBasisFn_mem_riemannRochSpace`, `linearIndependent_arbitraryBasisFn`, `span_arbitraryBasisFn`, `arbitraryBasis` | Arbitrary effective divisor basis |
| `alg:R-R_single_char_2_3` (L1282–1325) | `tangentSlope_of_char_two`, `taylorExpandSeq_of_char_two`, `tangentSlope_of_shortWeierstrass`, `taylorExpandSeq_of_shortWeierstrass`, `X_sub_C_pow_dvd_singlePointNumeratorPoly_sq_sub` | Explicit Taylor construction in all characteristics |

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source
`Attack.tex` (`arXiv:2609.17732v1`) during formalization in Lean 4.
Each entry includes a formal counterexample theorem verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on genuine Weierstrass elliptic curves, together with
the repaired Lean formalization in `Papers.arxiv_2609_17732`.

### 1. `[CMP17]` Proposition 20 (`prop:V_i`, `Attack.tex:364`)

- **Source statement**: The negative-index recurrence
  $\mathcal{V}_{-i-1} = \{\mathbf{z} \in \mathcal{V}_{-i} \mid \mathbf{z} \star \mathcal{V}_{-i+1} \subseteq \mathcal{V}_{-i}^{(2)}\}$
  is stated for $\deg(G) - \frac{n-4}{2} \leq i \leq \deg(G) - 2g + 1$.
- **Discrepancy**: The upper bound $\deg(G) - 2g + 1$ is off by $2$: at $i = \deg(G) - 2g + 1$,
  $\deg(G - (i-1)P) = 2g$, whereas the standard `[CMP17, Proposition 20]` star-product inclusion
  requires $\deg(G - iP) \geq 2g + 1$, i.e., $i \leq \deg(G) - 2g - 1$.
- **Counterexample (`Papers/arxiv-2609.17732/ErrataFiltration.lean`)**:
  `Papers.arxiv_2609_17732.errata_propVi_false_at_upper_bound` constructs the elliptic curve
  $y^2 = x^3 + 1$ over $\mathbb{F}_7$ with $n = 11$ evaluation points, $G = 4 P_\infty$,
  $P_0 = (3, 0)$, and $i = 3 = \deg(G) - 2g + 1$, where $2(\deg G - i) \leq n - 4$ holds, yet both
  $\mathcal{V}_{-2} : \mathcal{V}_{-3}^{(2)} \neq \mathcal{V}_{-4}$ and
  $\mathcal{V}_{-3} \cap (\mathcal{V}_{-2} : \mathcal{V}_{-3}^{(2)}) \neq \mathcal{V}_{-4}$.
- **Repair (`Papers/arxiv-2609.17732/FiltrationAndShkuratov.lean`)**:
  `Papers.arxiv_2609_17732.pFiltrationV_neg_rec` and
  `Papers.arxiv_2609_17732.mem_pFiltrationV_neg_rec_iff` formalize the sharp bound
  $i \leq \deg(G) - 2g - 1 = \deg(G) - 3$.

### 2. `[CMP17]` Error-Correcting Pair Ambient Space (`Attack.tex:402`)

- **Source statement**: Sets $\mathcal{B} = \mathcal{V}_{-t-g} = \mathcal{C}_\mathscr{L}(D', G - (t+g)P)$
  (code length $n - 1$) and writes $\mathcal{A} = (\mathcal{B} \star \mathcal{C}_\mathscr{L}(D, G)^\perp)^\perp$
  as a $t$-error-correcting pair for $\mathcal{C}_\mathscr{L}(D, G)^\perp$ before decoding the
  shortened vector $\mathbf{y}' = (y_2, \dots, y_n)$.
- **Discrepancy**: $\mathcal{B}$ has length $n - 1$ while $\mathcal{C}_\mathscr{L}(D, G)^\perp$ has
  length $n$, so the componentwise product $\mathcal{B} \star \mathcal{C}_\mathscr{L}(D, G)^\perp$
  must be formed using the *shortened* dual code $\mathcal{C}' = \mathcal{C}_\mathscr{L}(D', G)^\perp$
  (deleting coordinate $P$ and restricting to codewords zero at $P$), not the full code of length
  $n$ and not the punctured dual code. Using the punctured dual yields $\dim \mathcal{A} = t$,
  violating the $t$-ECP requirement $\dim \mathcal{A} > t$.
- **Counterexamples (`Papers/arxiv-2609.17732/ErrataFiltration.lean`)**:
  `Papers.arxiv_2609_17732.errata_ecp_punctureAt_ne_shortenAt`,
  `Papers.arxiv_2609_17732.errata_ecp_punctureAt_not_isErrorCorrectingPair`, and the concrete
  witness `Papers.arxiv_2609_17732.errata_ecp_punctureAt_witness` ($y^2 = x^3 + 1$ over
  $\mathbb{F}_7$, $n = 11$, $G = 4 P_\infty$, $t = 1$).
- **Repair (`Papers/arxiv-2609.17732/FiltrationAndShkuratov.lean`)**:
  `Papers.arxiv_2609_17732.isErrorCorrectingPair_shortenAt_euclideanDual` proves the $t$-ECP
  property for $\mathcal{C}' = \mathrm{shortenAt}(\mathcal{C}_\mathscr{L}(D, G)^\perp, i_0)$ and
  $\mathcal{A} = (\mathcal{B} \star \mathcal{C}')^\perp$, and
  `Papers.arxiv_2609_17732.apply_eq_neg_sum_compl_of_mem_euclideanDual_ellipticGoppaCode` /
  `Papers.arxiv_2609_17732.eq_of_restrict_compl_mem_euclideanDual_ellipticGoppaCode` formalize the
  linear-equation recovery of coordinate $i_0$.

### 3. `th:my_attack_D` Failure Probability Bound and Characteristic-3 Slope (`Attack.tex:820`, `Attack.tex:572`)

- **Source statements**:
  1. At `Attack.tex:820`, the upper bound on $\Pr[D\text{ is not recovered}]$ is written
     $\frac{(N_2 - 1)(N_2 - 2) + 3 N_2(N_2 - 1) + 3(N_3 - 1)}{(N - 1)(N - 2)} \leq 1 - \frac{66}{(N - 1)(N - 2)}$.
  2. At `Attack.tex:572`, for $\operatorname{char}(\mathbb{F}_q) \geq 3$ and $P_1 \notin \mathcal{E}[2]$,
     the tangent slope $\gamma$ is given as $\frac{3\alpha^2 + a_4}{2\beta'}$.
- **Discrepancies**:
  1. Since $(N_2 - 1)(N_2 - 2) + 3 N_2(N_2 - 1) + 3(N_3 - 1) \leq 6 + 36 + 24 = 66$, the fraction is
     bounded above by $\frac{66}{(N - 1)(N - 2)}$ (the $1 -$ prefix belongs to the success
     probability $1 - \frac{66}{(N - 1)(N - 2)}$). For $5 \leq \deg(G) \leq \frac{n}{2} - 1$ we
     must have $12 \leq n \leq N$; at the boundary $N = 12$ on $y^2 = x^3 - x$ over
     $\mathbb{F}_{11}$ ($N_2 = 4$, $N_3 = 3$), the printed inequality fails both for the
     actual middle expression ($\frac{48}{110} \not\leq 1 - \frac{66}{110} = \frac{44}{110}$) and
     after substituting $N_2 \leq 4$, $N_3 \leq 9$ ($\frac{66}{110} \not\leq \frac{44}{110}$).
  2. The formula $\frac{3\alpha^2 + a_4}{2\beta'}$ applies to short Weierstrass curves
     ($a_1 = a_2 = a_3 = 0$), whereas in characteristic $3$ a general Weierstrass curve may have
     $a_2 \neq 0$, requiring the full Weierstrass slope
     $\frac{3\alpha^2 + 2 a_2 \alpha + a_4 - a_1 \beta'}{2\beta' + a_1 \alpha + a_3}$.
- **Counterexamples (`Papers/arxiv-2609.17732/ErrataFiltration.lean`)**:
  `Papers.arxiv_2609_17732.errata_attackD_spurious_one_sub` (on $y^2 = x^3 - x$ over
  $\mathbb{F}_{11}$ with $N = 12, N_2 = 4, N_3 = 3$) and
  `Papers.arxiv_2609_17732.errata_charThree_tangentSlope_ne`
  (on $y^2 = x^3 + x^2 + 1$ over $\mathbb{F}_3$ at $(2, 2)$).
- **Repairs**:
  `Papers.arxiv_2609_17732.prob_hintsRecoverCondition_false_le` in
  `Papers/arxiv-2609.17732/AttackWithHints.lean` proves the sharp failure probability bound
  $\leq \frac{66}{(N - 1)(N - 2)}$, and `Papers.arxiv_2609_17732.tangentSlope` in
  `Papers/arxiv-2609.17732/Defs.lean` uses the full Weierstrass tangent formula in all
  characteristics.

### 4. `th:my_attack_G` and `alg:attack_G` Hypotheses, `OR` Test, and `2`-Torsion Division (`Attack.tex:895–952`)

- **Source statement**: `th:my_attack_G` asserts recovery of $G = \sum_i k_i Q_i$ without
  specifying rational affine support ($Q_i \in \mathcal{E}(\mathbb{F}_q) \setminus \{P_\infty\}$),
  $|\operatorname{supp}(G)| \geq 2$ for pairwise double-point recovery, or $\deg(G) \leq n - 3$
  ($\deg(G) + 2 < n$). Furthermore, `alg:attack_G` line 6 (`Attack.tex:931`) adds $\{Q_i, Q_j\}$ to
  $G_{\operatorname{supp}}$ whenever $\operatorname{ev}_D(g_{i,j}) \in \mathcal{C}$ **or**
  $\operatorname{ev}_D(g'_{i,j}) \in \mathcal{C}$ (where $g'_{i,j} = 1/(x - \alpha_i)$), and
  line 12 (`Attack.tex:940`) divides by $2\beta_i$.
- **Discrepancies**:
  1. For $G = 5 P_\infty$ (empty affine support) or $G = 5 Q_0$ (singleton support), no distinct pair
     $(Q_i, Q_j)$ of affine support points exists in $\operatorname{supp}(G)$.
  2. When $\deg(G) = n - 2$ ($n = 7$, $\deg(G) = 5$), $\operatorname{ev}_D(g_{i,j}) \in \mathcal{C}$
     can hold even when $\{Q_i, Q_j\} \cap \operatorname{supp}(G) = \varnothing$; the uniqueness
     equivalence requires $\deg(G) + 2 < n$.
  3. Whenever $\{Q_i, -Q_i\} \subseteq \operatorname{supp}(G)$ with $Q_i \notin \mathcal{E}[2]$,
     $g'_{i,j} = 1/(x - \alpha_i) \in \mathscr{L}(Q_i + (-Q_i)) \subseteq \mathscr{L}(G)$, so the
     `OR` branch incorrectly adds every $Q_j \neq Q_i$ (with $\alpha_j \neq \alpha_i$) to
     $G_{\operatorname{supp}}$.
  4. Dividing by $2\beta_i$ fails whenever $Q_i \in \mathcal{E}[2]$ ($\beta_i = 0$ on short
     Weierstrass curves) or $\operatorname{char}(\mathbb{F}_q) = 2$.
- **Counterexamples (`Papers/arxiv-2609.17732/ErrataAttack.lean`)**:
  `Papers.arxiv_2609_17732.errata_attackG_empty_affine_support`,
  `Papers.arxiv_2609_17732.errata_attackG_singleton_support_pair_fails`,
  `Papers.arxiv_2609_17732.errata_attackG_deg_eq_sub_two_false_positive`,
  `Papers.arxiv_2609_17732.errata_algAttackG_or_condition_false_positive`, and
  `Papers.arxiv_2609_17732.errata_algAttackG_twoTorsion_and_charTwo`.
- **Repairs (`Papers/arxiv-2609.17732/RecoveryOfG.lean`, `Papers/arxiv-2609.17732/Defs.lean`)**:
  `Papers.arxiv_2609_17732.doublePointBasisFn` handles both $\alpha_i \neq \alpha_j$ and
  $\alpha_i = \alpha_j$ ($1/(x - \alpha_i)$, probing $\{Q_i, -Q_i\}$) uniformly without `OR`
  pollution; `Papers.arxiv_2609_17732.singlePointBasisFn` handles all characteristics and
  $2$-torsion points without dividing by $2\beta_i = 0$; and
  `Papers.arxiv_2609_17732.eval_doublePointBasisFn_mem_ellipticGoppaCode_iff` and
  `Papers.arxiv_2609_17732.eq_of_ellipticGoppaCode_eq_of_affine_support` establish sound
  recovery under $\deg(G) + 2 < n$, rational affine support, and $|\operatorname{supp}(G)| \geq 2$.

### 5. `prop:supp_G_fast` Equality Boundary $2\deg(G) + 2 = n$ (`Attack.tex:1010–1025`)

- **Source statement**: Under $5 \leq \deg(G) \leq \frac{n}{2} - 1$, claims
  $\operatorname{ev}_D(f_2^{(Q)}) \in \mathcal{C}^{(2)} \iff Q \in \operatorname{supp}(G)$ for
  all $Q \in \mathcal{E}(\mathbb{F}_q) \setminus \operatorname{supp}(D)$.
- **Discrepancy**: At the boundary $2\deg(G) + 2 = n$ (for instance $n = 12$, $\deg(G) = 5$),
  $\deg(2G) = n - 2$ is strictly below $n$, so $\operatorname{ev}_D$ is injective on
  $\mathscr{L}(2G)$ and $\mathcal{C}^{(2)} = \mathcal{C}_\mathscr{L}(D, 2G)$ has dimension $n - 2$,
  **not** $n$: $\dim \mathscr{L}(2G + 2Q) = n$ exceeds $\dim \mathcal{C}^{(2)}$ by $2$ while the
  code space has codimension $2$ in $\mathbb{F}_q^n$, allowing $\operatorname{ev}_D(f_2^{(Q)}) \in \mathcal{C}^{(2)}$
  for $Q \notin \operatorname{supp}(G)$ because $\deg(2G) + 2 < n$ fails.
- **Counterexample (`Papers/arxiv-2609.17732/ErrataAttack.lean`)**:
  `Papers.arxiv_2609_17732.errata_propSuppGFast_false_at_equality` constructs
  $y^2 = x^3 + 2$ over $\mathbb{F}_{13}$ with $n = 12$, $G = 5 P_\infty$ ($2\deg(G) + 2 = 12$),
  and $Q = (1, 4) \notin \operatorname{supp}(G)$, proving
  $\operatorname{ev}_D(f_2^{(Q)}) \in \mathcal{C}^{(2)}$.
- **Repair (`Papers/arxiv-2609.17732/AttackNoHints.lean`)**:
  `Papers.arxiv_2609_17732.eval_rrDoublePoleFn_mem_schurSquare_of_mem_supp` proves the forward
  direction for $3 \leq \deg(G)$, while
  `Papers.arxiv_2609_17732.eval_rrDoublePoleFn_mem_schurSquare_iff` and
  `Papers.arxiv_2609_17732.eval_genericX_mem_schurSquare_iff` prove the sharp equivalence
  under $2\deg(G) + 2 < n$.

### 6. `lem:R-R_single` Valuation of $y + A_s(x)$ at $P_\infty$ (`Attack.tex:1227, 1230`)

- **Source statement**: Writes $A_s(x) \in \mathbb{F}_q(\mathcal{E})$ of degree $\leq s - 1$ and
  asserts $v_Q(y + A_s(x)) \geq 0$ for every $Q \neq -P$.
- **Discrepancy**: $A_s(x)$ is a polynomial in $\mathbb{F}_q[x]$ of degree $\leq s - 1$, and for
  every polynomial $A \in \mathbb{F}_q[x]$ we have $v_{P_\infty}(y + A(x)) \leq -3 < 0$ (since
  $v_{P_\infty}(y) = -3$ and $v_{P_\infty}(x^m) = -2m$ is even, preventing cancellation at
  $P_\infty$). The valuation condition $v_Q(f_s) \geq 0$ for $Q \neq P$ holds after dividing by
  $(x - \alpha)^s$, i.e., for $f_s = \frac{y + A_s(x)}{(x - \alpha)^s}$.
- **Counterexamples (`Papers/arxiv-2609.17732/ErrataAttack.lean`)**:
  `Papers.arxiv_2609_17732.errata_lemRRSingle_infinity_pole` and
  `Papers.arxiv_2609_17732.errata_lemRRSingle_singlePointNumeratorPoly_infinity_pole`.
- **Repair (`Papers/arxiv-2609.17732/RiemannRochSingle.lean`)**:
  `Papers.arxiv_2609_17732.ord_singlePointBasisFn_nonneg_of_ne` and
  `Papers.arxiv_2609_17732.singlePointBasisFn_mem_riemannRochSpace` establish regularity away
  from $P$ and membership in $\mathscr{L}(sP)$ for the quotient `singlePointBasisFn`.

### 7. `th:my_attack_no_hints` Automorphism Quantifier (`Attack.tex:1032`)

- **Source statement**: States that given only $(\mathcal{E}, \sigma, \mathbf{G}_{\operatorname{pub}})$
  for an automorphism $\sigma \in \operatorname{Aut}(\mathcal{E}/\mathbb{F}_q)$, the adversary
  recovers $\widehat{D} = \sigma(D)$ and $\widehat{G} = \sigma(G)$ with
  $\mathcal{C}_\mathscr{L}(\widehat{D}, \widehat{G}) = \mathcal{C}$.
- **Discrepancy**: Distinct translation-equivalent keys $(D_1, G_1)$ and
  $(t_R(D_1), t_R(G_1))$ produce identical public keys $(\mathcal{E}, \mathbf{G}_{\operatorname{pub}}, t)$,
  so $(\sigma(D), \sigma(G))$ cannot be uniquely recovered for an arbitrary given $\sigma$ (for
  example $\sigma = \mathrm{id}$). As used in the proof (`Attack.tex:1040`), the attack instead
  exhibits an *existential* translation $\sigma = t_R$ sending a chosen evaluation point $P_{i_1}$ to
  a fixed target affine point $R_0$.
- **Counterexample (`Papers/arxiv-2609.17732/ErrataAttack.lean`)**:
  `Papers.arxiv_2609_17732.errata_attackNoHints_arbitrary_automorphism_unidentifiable` constructs
  two distinct secret keys on $y^2 = x^3 + 2$ over $\mathbb{F}_{13}$ ($n = 13$, $5 \leq \deg G \leq \frac{n}{2} - 1$)
  with identical $(\mathcal{E}, \mathrm{infoSet}, \mathbf{G}_{\operatorname{pub}}, t)$ whose images
  $(\sigma(D_1), \sigma(G_1))$ and $(\sigma(D_2), \sigma(G_2))$ remain distinct for every
  automorphism $\sigma$.
- **Repair (`Papers/arxiv-2609.17732/AttackNoHints.lean`)**:
  `Papers.arxiv_2609_17732.recoverEquivalentKey_no_hints` and
  `Papers.arxiv_2609_17732.recoverEquivalentKey_no_hints_complete` establish recovery of the
  equivalent key $(t_R(D), t_R(G))$ on $\mathcal{E}$ for the translation $t_R$ mapping $P_{i_1}$ to
  the chosen affine point $R_0$.
