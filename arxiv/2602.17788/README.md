# Enumeration of Nilpotent Loops by Orbit Counting (`arXiv:2602.17788v1`)

Lean 4 formalization of *Enumeration of Nilpotent Loops by Orbit Counting* by Fariha Iftikhar and Gábor P. Nagy (`arXiv:2602.17788v1`).

## Source & Attribution

- **Title**: *Enumeration of Nilpotent Loops by Orbit Counting*
- **Author(s)**: Fariha Iftikhar, Gábor P. Nagy
- **Copyright**: Copyright © 2026 Fariha Iftikhar, Gábor P. Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17788 (`arXiv:2602.17788v1`, 2026-02-19); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, structural constructions, lemmas, propositions, theorems, remarks, inclusion-exclusion decompositions, Appendix A linear-algebraic matrix reductions, and exact algebraic strategies in `main.tex` (`arXiv:2602.17788v1`) are formalized on canonical loop (`Loop`, `Loop.center`, `Loop.centerTorsion`, `Loop.upperCentralSeries`, `Loop.IsCentrallyNilpotent`, `Loop.CartesianExt`) and finite-abelian carriers in `PaperLib.Algebra.Loop.*` and `TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank`:
- Section 2 (`Basic.lean`, `PaperLib.Algebra.Loop.Nilpotent`): exact, nonexact, unstretched, and stretched central extensions; quotient characterizations (`isStretchedTowards_iff_of_isPExact`, `nonexact_tfae`); upper central series quotient identity (`Loop.upperCentralSeriesSuccQuotientEquivCenter`); nilpotent decomposition (`nilpotent_decomposition`); and repaired order-20 inclusion-exclusion (`natCard_npl_20`).
- Sections 3–4 (`CocyclesAndAffineGroup.lean`): normalized cocycles `NormCocycle`, coboundaries (`coboundarySubgroup_equiv_quotient`), Cartesian central extensions `CartesianLoop`, `AutStar` affine group and right actions on `F × A` and `C(F, A)`, affine combination invariance, and the orbit bijection `centralExtClassEquivOrbits`.
- Section 5 & Appendix A (`BurnsideAndMatrix.lean`): Burnside orbit-counting and conjugacy-class reductions (`burnside_centralExtClass_eq`, `burnside_conjClasses_rep_eq`), vectorization over $\mathbb{F}_p$, homogeneous block matrix representation `homBlockRep`, rank-nullity fixed-point formula `fintypeCard_fixedBy_eq`, `burnside_conjClasses_matrix_eq`, and concrete verification `benchmark_c3_zmod2`.
- Section 6 (`ExactExtensions.lean`, `PTame.lean`, `SmallOrderAndC4C2.lean`): cocycle equations for `Z(L)` and `Z_p(L)`, restricted cocycle subspaces `restrictedCocycles`, stabilizer `AutStarStab`, restricted orbits `OOrbits`, `p`-tameness criteria (`p_tame_nonexact_of_card_centerTorsion_eq`, `p_tame_stretched_of_card_centerTorsion_eq`, `isPTame_of_elemAbelian`, `isPTame_of_card_sq`), order `< 12` `2`-tameness classification (`remark_L934_not_isPTameNonexact_two`, `remark_L934_isPTameNonexact_two`), and `C_4 × C_2` orbit identities (`lem_C4C2_nonexact`, `lem_C4C2_stretched`).
- Section 7 (`Enumeration.lean`, `TableOneDecompositions.lean`): `TS` / `TSStretched` orbit-counting sums (filtering `\NPL(m)` by `(8)`-tameness `IsPTameNonexact`, since `C_6` at `p = 2, 3` and `C_{10}` at `p = 2` fail `(9)`), general prime-square / semiprime formulas, overlap witnesses, `npl_four_eq`, `nplFinset_four_eq`, and every Table 1 strategy identity for `n = 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22`.
- Section 8 (`LargeCenter24.lean`): exact orbit counts `|\boldQ(C_3, 2)| = 3` and `|\boldQ(C_3, 2^d)| = 4` (`d ≥ 2`), Table 2 row 1–6 identities and exact counts `|\NPL(24, 8)| = 4`, `|\NPL(24, 8) ∩ \NPL(24, 3)| = 1`, `|\NPL(24, 4) ∩ \NPL(24, 3)| = 1`, inclusion-exclusion formula `natCard_npl_24_union_8_4_3`, center-`C_2 × C_3` count `natCard_npl_24_center_card_six`, and repaired characterization `thm_large_center_24_repaired`.
- **GAP computer-algebra computations**: The large integer entries of Table 1 (`n = 8, ..., 22`, up to $1.23 \times 10^{26}$ loops) and the four large GAP-computed integer entries of Table 2 (`641'384'579'065`, `2'318'640'494'101'035'419'767`, `39'800`, and `2'318'640'494'742'419'998'834`, including 4 of the 7 counts in Theorem 8.1) are exact deterministic computer-algebra computations left as unevaluated symbolic orbit-counting sums in Lean (along with the reported GAP/LOOPS wall-clock timings).

## Module Map

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.Algebra.Loop.Nilpotent` | Reusable central nilpotency, torsion centers, and Cartesian center/power API | `Loop.centerGroup`, `Loop.centerTorsion`, `Loop.upperCentralSeriesSuccQuotientEquivCenter`, `Loop.IsCentrallyNilpotent`, `Loop.LeftBolLoop8`, `Loop.CommLoop6` |
| `Papers.arxiv_2602_17788.Basic` | Section 2 extension classes, exactness/stretchedness, nilpotent decomposition, order 20 | `LoopIsoClass`, `QClass`, `QExact`, `QExactStretched`, `QNonexact`, `isStretchedTowards_iff_of_isPExact`, `nonexact_tfae`, `nilpotent_decomposition`, `natCard_npl_20` |
| `Papers.arxiv_2602_17788.CocyclesAndAffineGroup` | Sections 3–4 cocycles, coboundaries, Cartesian loops, `Aut*(F, A)` actions, orbit bijection | `NormCocycle`, `coboundarySubgroup_equiv_quotient`, `CartesianLoop`, `AutStar`, `actCocycle_affineCombination`, `centralExtClassEquivOrbits`, `errata_lemma1_inv_counterexample` |
| `Papers.arxiv_2602_17788.BurnsideAndMatrix` | Section 5 & Appendix A Burnside counting, conjugacy classes, matrix representation | `burnside_centralExtClass_eq`, `burnside_conjClasses_rep_eq`, `cocycleCoordEquiv`, `linMatrix`, `transVec`, `homBlockRep`, `fintypeCard_fixedBy_eq`, `benchmark_c3_zmod2` |
| `Papers.arxiv_2602_17788.ExactExtensions` | Section 6 bridge, Lemma 6.1, restricted cocycles `C(F, p^d, z)`, stabilizer orbits `O(F, p^d, z)` | `qClassEquivCentralExtClass`, `cartesianLoop_mem_center_iff`, `cartesianLoop_mem_centerTorsionSet_iff`, `restrictedCocycles`, `AutStarStab`, `OOrbits`, `qExactStretchedEquivOrbits` |
| `Papers.arxiv_2602_17788.PTame` | `p`-tameness definition and `thm:p-tame-conditions` (i)–(iii) | `IsPTameNonexact`, `IsPTameStretched`, `IsPTame`, `p_tame_nonexact_of_card_centerTorsion_eq`, `p_tame_stretched_of_card_centerTorsion_eq`, `isPTame_of_elemAbelian`, `isPTame_of_card_sq` |
| `Papers.arxiv_2602_17788.SmallOrderAndC4C2` | Small-order `2`-tameness remark, `C_6` counterexample, Lemma `lem:C4C2` | `remark_L934_not_isPTameNonexact_two`, `remark_L934_isPTameNonexact_two`, `errata_p_tame_stretched_c6_counterexample`, `lem_C4C2_nonexact`, `lem_C4C2_stretched` |
| `Papers.arxiv_2602_17788.Enumeration` | `TS` / `TSStretched` reductions (`IsPTameNonexact`) and prime-square / semiprime formulas | `TS`, `TSStretched`, `natCard_nplPrimePow_eq_TS`, `natCard_nplPrimePow_unstretched_eq_TSStretched`, `natCard_npl_prime_sq`, `natCard_npl_prime_mul_prime`, `natCard_npl_two_mul_odd_prime` |
| `Papers.arxiv_2602_17788.TableOneDecompositions` | `nplFinset 4` and all Table 1 algebraic strategy decompositions (`n = 8..22`) | `npl_four_eq`, `nplFinset_four_eq`, `natCard_npl_8`, `natCard_npl_12`, `errata_table1_n12_double_subtraction`, `natCard_npl_12_unstretched`, `natCard_npl_16`, `natCard_npl_18`, `natCard_npl_20_ts`, `natCard_npl_9`, `natCard_npl_10`, `natCard_npl_14`, `natCard_npl_15`, `natCard_npl_21`, `natCard_npl_22` |
| `Papers.arxiv_2602_17788.LargeCenter24` | Section 8 orbit counts, Table 2 rows, and repaired order-24 large-center theorem | `natCard_qClassPrimePow_c3_two_eq_three`, `natCard_qClassPrimePow_c3_two_pow_eq_four`, `natCard_npl_24_8`, `natCard_npl_24_4_eq`, `natCard_npl_24_3_eq`, `natCard_npl_24_center_card_six`, `thm_large_center_24_repaired` |
| `Papers.arxiv_2602_17788.ErrataCounterexamples` | Formal counterexamples for literal statement discrepancies | `errata_upper_central_series_quotient_counterexample`, `errata_lem_stretched_z_eq_one_counterexample`, `errata_lem_stretched_nonexact_counterexample`, `errata_npl_20_inclusion_exclusion_counterexample`, `errata_table1_n16_omits_plus_one`, `errata_lem_C4C2_stretched_p2_counterexample`, `errata_thm_large_center_24_cyclic_c8_counterexample`, `errata_thm_large_center_24_cyclic_c4_counterexample`, `errata_appA_untwisted_b_counterexample`, `errata_ts_isPTame_literal_counterexample` |
| `Papers.arxiv_2602_17788` | Public umbrella exporting all 10 paper modules | — |

## Formalization Notes

Ten minor literal discrepancies appear in `main.tex` (`arXiv:2602.17788v1`). Each is witnessed by a compiling formal counterexample on genuine loop/cocycle carriers under all standing hypotheses together with the corresponding sharp repair proved in full:

1. **Upper central series quotient identity (`main.tex:179`, Section 2.2)**
   - *Literal statement*: The recursive definition writes $L / Z_{(i+1)}(L) = Z(L / Z_{(i)}(L))$ for $i \ge 0$.
   - *Formalization note*: The left-hand side takes $L / Z_{(i+1)}(L)$ rather than $Z_{(i+1)}(L) / Z_{(i)}(L) \cong Z(L / Z_{(i)}(L))$. For the 8-element centrally nilpotent left Bol loop `Loop.LeftBolLoop8` (of nilpotency class $2$) at $i = 1$, $|L / Z_{(2)}(L)| = 1$ whereas $|Z(L / Z_{(1)}(L))| = 4$.
   - *Counterexample & repair*: `Papers.arxiv_2602_17788.errata_upper_central_series_quotient_counterexample` (`ErrataCounterexamples.lean`) and `Loop.upperCentralSeriesSuccQuotientEquivCenter` (`PaperLib/Algebra/Loop/Nilpotent.lean`).

2. **Missing hypotheses in Lemma 2.2 (`main.tex:139–141`, Section 2.1)**
   - *Literal statement*: Fix $[L, A] \in \mathbf{Q}(F, p^d)$ with $F = L/A$ and distinct primes $p, r$. Lemma 2.2 states that "$L$ is $r$-stretched if and only if there exists an element $z \in Z_r(F)$ such that $z$ is contained (as a coset) in $Z(L)$."
   - *Formalization note*: Two conditions from Definition 2.1 and the intended argument are missing from the literal statement:
     1. $z \neq 1$: taking $z = 1 \in Z_r(F)$ makes the coset $1 \cdot A = A \subseteq Z(L)$ hold for every central extension, even when $Z_r(L) = \{1\}$ (e.g. $L = C_4$ extending $F = C_2$ by $A = C_2$ with $p = 2, r = 3$).
     2. Exactness $|Z_p(L)| = p^d$ (`IsPExact L p d`): Definition 2.1(b) requires both $|Z_p(L)| = p^d$ and $|Z_r(L)| > 1$, whereas a nonexact extension $[L, A] \in \mathbf{Q}(F, p^d)$ can contain $z \in Z_r(F) \setminus \{1\}$ with full coset in $Z(L)$ while failing $|Z_p(L)| = p^d$ (e.g. $L = (C_2 \times C_3) \times C_2$ extending $F = C_2 \times C_3$ by $A = C_2$ with $p = 2, d = 1, r = 3$).
   - *Counterexamples & repairs*: `errata_lem_stretched_z_eq_one_counterexample` and `errata_lem_stretched_nonexact_counterexample` (`ErrataCounterexamples.lean`), and repaired theorems `exists_ne_one_centerTorsion_quotient_iff` and `isStretchedTowards_iff_of_isPExact` (`Basic.lean`).

3. **Inclusion-exclusion terms for orders `12`, `16`, and `20` (`main.tex:204`, `main.tex:989, 992–995`, Section 2.2 & Table 1)**
   - *Literal statements*:
     1. Order `20`: `main.tex:204` writes $|\mathbf{NPL}(20)| = |\mathbf{NPL}(20, 2)| + |\mathbf{NPL}(20, 4)| + |\mathbf{NPL}(20, 5)| - 1$ (mentioning only $C_2 \times C_2 \times C_5$), and Table 1 row `n = 20` (`main.tex:995`) writes `TS(10, 2) + TS(4, 5) + |\mathbf{Q}(C_5, 4)|` with no subtraction term.
     2. Order `16` (Table 1 row `n = 16`, `main.tex:992–993`): printed as `TS(2, 8) + TS(4, 4) + TS(8, 2) + |\mathbf{Q}_{\mathrm{exact}}(C_4 \times C_2, 2)|`.
     3. Order `12` (Table 1 row `n = 12`, `main.tex:989`): printed as `TS(4, 3; 2) + TS(6, 2) + |\mathbf{Q}(C_3, 4)| - 2`.
   - *Formalization notes*:
     1. At order `20`, both abelian groups $C_4 \times C_5 \in \mathbf{NPL}(20, 2) \cap \mathbf{NPL}(20, 5)$ and $C_2 \times C_2 \times C_5 \in \mathbf{NPL}(20, 4) \cap \mathbf{NPL}(20, 5)$ belong to two summands, so the inclusion-exclusion adjustment is $-2$ rather than $-1$ or $0$ (matching the paper's tabulated value $|\mathbf{NPL}(20)| = 4\,836\,883\,870\,081\,433\,134\,085\,047$).
     2. At order `16`, the elementary abelian group $[C_2^4] \in \mathbf{NPL}(16, 16)$ is outside the $d \in \{1, 2, 3\}$ summands, requiring $+ 1$.
     3. At order `12`, restricting from $TS(4, 3)$ to $TS(4, 3; 2)$ already removes the two $2$-stretched order-12 extensions ($C_4 \times C_3$ and $C_2^2 \times C_3$, since $TS(4, 3; 2) + 2 = TS(4, 3)$), so appending $- 2$ subtracts those two classes twice.
   - *Witnesses & repairs*: `errata_npl_20_inclusion_exclusion_counterexample` and `errata_table1_n16_omits_plus_one` (`ErrataCounterexamples.lean`), `errata_table1_n12_double_subtraction` (`TableOneDecompositions.lean`), `natCard_npl_20` (`Basic.lean`), and `natCard_npl_20_ts`, `natCard_npl_16`, `natCard_npl_12`, `natCard_npl_12_unstretched` (`TableOneDecompositions.lean`).

4. **Inverse formula in the proof of Lemma 4.6 (`main.tex:604`, Section 4)**
   - *Literal statement*: To show that $f(x, a) = (x^\alpha, a^\beta + \tau(x))$ in Definition 4.2 is bijective, the proof displays the candidate inverse $(x, a) \mapsto (x^{\alpha^{-1}}, a^{\beta^{-1}} - \tau(x))$.
   - *Formalization note*: Because $\tau$ is evaluated at $x$ rather than $x^{\alpha^{-1}}$ and subtraction is not conjugated by $\beta^{-1}$, this map fails to invert $f$ whenever $\alpha$ acts nontrivially on $\tau$ or $\beta$ fails to commute with $\tau$. The true two-sided inverse is $(x, a)^{g^{-1}} = (x^{\alpha^{-1}}, (a - \tau(x^{\alpha^{-1}}))^{\beta^{-1}})$ (`AutStar.actPair g⁻¹`), under which Lemma 4.6 holds in full.
   - *Witness & formalization*: `errata_lemma1_inv_counterexample` and `isoOfAutStar` (`CocyclesAndAffineGroup.lean`).

5. **Centrality conditions `(6)` in Lemma 6.1(ii) (`main.tex:777–780`, Section 6)**
   - *Literal statement*: Lemma 6.1(ii) states that $(z, a) \in Z_p(X(F, p^d, \theta))$ if and only if $z \in Z_p(F)$ and equation `(7)`, $\sum_{k=1}^{p-1} \theta(z^k, z) = 0$, holds.
   - *Formalization note*: Equation `(7)` guarantees $(z, a)^p = 1$ once $(z, a)$ is central, whereas membership in $Z_p(L) \subseteq Z(L)$ also requires the centrality equations `(6)` of Lemma 6.1(i). On $F = C_2 \times C_2$ over $\mathbb{F}_2$ with $z = (1, 0)$ and $\theta((x, y)) = 1$ iff $x = (0, 1), y = (1, 0)$, one has $z \in Z_2(F)$ and $\theta(z, z) = 0$, yet $\theta(z, y) \neq \theta(y, z)$ so $(z, 0) \notin Z(L)$.
   - *Witness & repair*: `errata_lemma6_1_ii_counterexample` and `cartesianLoop_mem_centerTorsionSet_iff` (`ExactExtensions.lean`, including both `RestrictedCentralConds` and `RestrictedOrderCond`).

6. **Coprime $r$-center hypothesis for `(9)` in Theorem 6.5(i) and Remark 6.6 (`main.tex:852, 934`, Section 6)**
   - *Literal statements*: Theorem 6.5(i) states that $|Z_p(F)| = p$ implies $F$ is $p$-tame (both `(8)` and `(9)` for all primes $r \neq p$). Remark 6.6 (`main.tex:934`) correspondingly states that every nilpotent loop of order $< 12$ except $C_2 \times C_4$ is $2$-tame.
   - *Formalization note*: While $|Z_p(F)| = p$ implies `(8)` (`IsPTameNonexact F p`), equation `(9)` equates $|\mathbf{Q}_{\mathrm{exact}}(F, r^d; p\text{-stretched})|$ with $|\mathbf{O}(F, r^d, z)|$ for $z \in Z_p(F) \setminus \{1\}$, which fails when $Z_r(F) \neq \{1\}$ because nonexact cocycles enter `C(F, r^d, z)` (in particular $0 \in C(F, r^d, z)$ corresponds to $F \times C_r^d$). For $F = C_6$ ($|C_6| = 6 < 12$, $|Z_2(C_6)| = 2$, $Z_3(C_6) \neq \{1\}$), equation `(9)` fails at $r = 3, d = 1$.
   - *Witness & repairs*: `errata_p_tame_stretched_c6_counterexample`, `remark_L934_not_isPTameNonexact_two`, and `remark_L934_isPTameNonexact_two` (`SmallOrderAndC4C2.lean`), plus `p_tame_nonexact_of_card_centerTorsion_eq` and `p_tame_stretched_of_card_centerTorsion_eq` with explicit hypothesis $Z_r(F) = \{1\}$ (`PTame.lean`).

7. **Exponent $p^d$ and condition $p \neq 2$ in Lemma 6.7 equation `(11)` (`main.tex:938–945`, Section 6)**
   - *Literal statement*: Lemma 6.7 states that for every prime $p$ and positive integer $d$, equation `(11)` gives $|\mathbf{Q}_{\mathrm{exact}}(F, p; 2\text{-stretched})| = |\mathbf{O}(F, p, z_1)| + |\mathbf{O}(F, p, z_2)| - 1$ for $F = C_4 \times C_2$.
   - *Formalization note*: Equation `(11)` lacks both the exponent $d$ on $p^d$ (though $d$ appears in the hypothesis) and the distinct-prime constraint $p \neq 2$ from Definition 2.1. When $p = 2, d = 1$, $|\mathbf{Q}_{\mathrm{exact}}(C_4 \times C_2, 2; 2\text{-stretched})| \ge 2^{34}$, whereas $|\mathbf{O}(C_4 \times C_2, 2, z_1)| + |\mathbf{O}(C_4 \times C_2, 2, z_2)| - 1 \le 2^{25} - 1$.
   - *Witness & repair*: `errata_lem_C4C2_stretched_p2_counterexample` (`ErrataCounterexamples.lean`) and `lem_C4C2_stretched` (`SmallOrderAndC4C2.lean`) proving $|\mathbf{Q}_{\mathrm{exact}}(C_4 \times C_2, p^d; 2\text{-stretched})| + 1 = |\mathbf{O}(C_4 \times C_2, p^d, z_1)| + |\mathbf{O}(C_4 \times C_2, p^d, z_2)|$ for every prime $p \neq 2$ and $d \in \mathbb{N}$.

8. **Cyclic centers $C_4$ and $C_8$ in Theorem 8.1 and Table 2 (`main.tex:1025–1046`, Section 8)**
   - *Literal statement*: Theorem 8.1 and Table 2 identify $\mathbf{NPL}(24, 8) \cup \mathbf{NPL}(24, 4) \cup \mathbf{NPL}(24, 3)$ as the set of centrally nilpotent loops of order $24$ with $|Z(L)| \ge 3$ (while Remark 3 at `main.tex:1060` notes that the orbit method does not apply to cyclic centers of order $4$ or $8$).
   - *Formalization note*: Centrally nilpotent loops of order $24$ with cyclic center $C_4$ or $C_8$ have $|Z(L)| \ge 3$, $|Z_2(L)| = 2$, and $|Z_3(L)| = 1$, so they lie in $\mathbf{NPL}(24, 2)$ rather than $\mathbf{NPL}(24, 8) \cup \mathbf{NPL}(24, 4) \cup \mathbf{NPL}(24, 3)$.
   - *Witnesses & repairs*: `errata_thm_large_center_24_cyclic_c8_counterexample` and `errata_thm_large_center_24_cyclic_c4_counterexample` (`ErrataCounterexamples.lean`) build explicit extensions $X(C_3, \mathbb{Z}_8, \theta)$ and $X(C_6, \mathbb{Z}_4, \theta)$ with centers $C_8$ and $C_4$, and `npl_24_large_p_center_eq_union`, `npl_24_center_ge_three_not_cyclic2_eq_union`, and `thm_large_center_24_repaired` (`LargeCenter24.lean`) prove exact equality with the set of classes $[L] \in \mathbf{NPL}(24)$ satisfying $|Z(L)| \ge 3$ and $Z(L) \not\cong C_4, C_8$.

9. **Untwisted translation formula $b_{ij} = \partial\tau(x_i, x_j)$ in Appendix A (`main.tex:1118`)**
   - *Literal statement*: Appendix A writes $b_{ij} = \partial\tau(x_i, x_j) = \tau(x_i x_j) - \tau(x_i) - \tau(x_j)$ for the affine action $\mathbf{t}' = \mathbf{t}\mathbf{A} + \mathbf{b}$ of $(\alpha, \beta, \tau) \in \mathrm{Aut}^*(F, A)$.
   - *Formalization note*: By equation `(5)` and the remark at `main.tex:1127` that $\mathbf{b}$ depends on both $\alpha$ and $\tau$, the translation vector is twisted by $\alpha^{-1}$: $(\partial\tau)^\alpha(x_i, x_j) = \partial\tau(x_i^{\alpha^{-1}}, x_j^{\alpha^{-1}})$.
   - *Witness & repair*: `errata_appA_untwisted_b_counterexample` (`ErrataCounterexamples.lean`) and `transVec` / `cocycleCoordEquiv_actCocycle` (`BurnsideAndMatrix.lean`).

10. **Literal `p`-tameness filter in `TS` and `TSStretched` (`main.tex:955–961, 989–995, 1018, 1037`, Sections 7–8)**
    - *Literal statement*: Equations `(12)` and `(13)` (`main.tex:955–961`) define $TS(m, p^d) = \sum |\mathbf{Q}_{\mathrm{exact}}(F, p^d)|$ and $TS(m, p^d; r) = \sum (|\mathbf{Q}_{\mathrm{exact}}(F, p^d)| - |\mathbf{Q}_{\mathrm{exact}}(F, p^d; r\text{-stretched})|)$ over $F \in \mathbf{NPL}(m)$ that are "$p$-tame" (`IsPTame = (8) ∧ (9)` from Definition 6.4), and Table 1 (`n = 12, 18, 20`) plus Theorem 8.1 (`|\mathbf{NPL}(24, 4)| = TS(6, 4)`) apply `TS(6, 2)`, `TS(6, 4)`, `TS(6, 3; 2)`, and `TS(10, 2)`.
    - *Formalization note*: As noted in Item 6, `C_6` fails `(9)` at $p = 2, r = 3$ and at $p = 3, r = 2$, while `C_{10}` fails `(9)` at $p = 2, r = 5$, so filtering by full `IsPTame` drops `[C_6]` and `[C_{10}]` and undercounts `TS(6, 2)`, `TS(6, 3; 2)`, `TS(10, 2)`, and `TS(6, 4)`. Using only the nonexact condition `(8)` (`IsPTameNonexact`) in `(12)` and `(13)` restores all Table 1 (`n = 12, 18, 20`) and Table 2 (`n = 24`) decompositions.
    - *Witnesses & repair*: `errata_ts_isPTame_literal_counterexample` (`ErrataCounterexamples.lean`) and `nplPTameFinset`, `TS`, `TSStretched` (`Enumeration.lean`).
