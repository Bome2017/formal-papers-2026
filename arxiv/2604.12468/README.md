# Multivariable automatic arrays and transcendence (`arXiv:2604.12468v4`)

Lean 4 formalization of Aadrita Paul and Anwesh Ray, *Multivariable automatic arrays and transcendence* (`arXiv:2604.12468v4`).

## Formalization Notes

The items below document two places in `arXiv:2604.12468v4` (`v4.tex`) where a compiled statement or proof step requires refinement as written, together with formalized counterexamples and amended statements in `namespace Papers.arxiv_2604_12468`.

### 1. Irrationality Hypothesis in Dirichlet's Approximation Theorem (Section 3, Subsection 3.1)

- **Source location**: `arXiv:2604.12468v4` (`v4.tex`, lines 535–538, Subsection 3.1).
- **Note**: After stating the finite-$N$ bound $|\alpha - p/q| < 1/(q N)$ for any real $\alpha$, the second sentence states without assuming $\alpha \notin \mathbb{Q}$ that there exist infinitely many rational numbers $p/q$ with $|\alpha - p/q| < 1/q^2$. For rational $\alpha$ (in particular $\alpha = 0$), only finitely many rationals satisfy $|0 - p/q| < 1/q^2$ (namely $0/1$ alone, since $|p/q| \ge 1/q > 1/q^2$ whenever $p \ne 0$ and $q \ge 2$, and $|p/1| \ge 1$ whenever $p \ne 0$).
- **Formalized counterexample**: `Papers.arxiv_2604_12468.erratum_dirichlet_zero_not_infinite` (and `Papers.arxiv_2604_12468.setOf_abs_zero_sub_lt_inv_den_sq`) in `Papers/arxiv_2604_12468/DiophantineTools.lean` proves that `{x : ℚ | |(0 : ℝ) - (x : ℝ)| < 1 / (x.den : ℝ) ^ 2} = {0}`, so it is finite.
- **Formalized statement**: `Papers.arxiv_2604_12468.infinite_rat_abs_sub_lt_inv_sq` in `Papers/arxiv_2604_12468/DiophantineTools.lean` proves the infinite-approximation statement under the standard hypothesis `Irrational α`.

### 2. Single-Orthant Tail Decomposition in the Proof of Theorem A (Section 4)

- **Source location**: `arXiv:2604.12468v4` (`v4.tex`, lines 819–820 and lines 901–908, Section 4, Proof of Theorem A, `\label{main thm}` at lines 256–258).
- **Note**: Because the rational approximation $\alpha_n = \sum_{n' \in \mathbb{N}^r} c'_n(n') / (a_1^{n'_1} \cdots a_r^{n'_r})$ agrees with $c(n')$ on the finite box $\{n' \in \mathbb{N}^r : \forall i,\, n'_i < r_n(i) + \lceil w s_n(i) \rceil\}$, the difference $\alpha - \alpha_n$ is a sum over the complement union
  $$\bigcup_{i=1}^r \{n' \in \mathbb{N}^r : n'_i \ge r_n(i) + \lceil w s_n(i) \rceil\},$$
  consisting of $2^r - 1$ boundary orthants (which include mixed cross-terms where one coordinate $n'_i$ is large while another coordinate $n'_j < r_n(j)$ is small). In `v4.tex` (lines 819–820 and 901–908), $\alpha - \alpha_n$ is written instead as a sum over tuples where **all** coordinates simultaneously satisfy $n'_i \ge r_n(i) + \lceil w s_n(i) \rceil + 1$, leading to the single-orthant bound
  $$L_{\infty, 2^r+1}(x_n) = O\!\left(\prod_{i=1}^r a_i^{-(w-1) s_n(i)}\right)$$
  without mixed terms. When $r \ge 2$, the single-orthant tail sum omits the nonzero mixed-coordinate terms and need not equal $\alpha - \alpha_n$; moreover, the mixed cross-terms decay at rate $O(\sum_{i=1}^r a_i^{-(r_n(i) + \lceil w s_n(i) \rceil)})$ rather than $O(\prod_{i=1}^r a_i^{-w s_n(i)})$, so multiplying by the denominator $O(\prod_{i=1}^r a_i^{r_n(i) + s_n(i)})$ does not decay to $0$ for arbitrary stammering exponents $w > 1$ (e.g., sequences with $w \le 2$) when $r \ge 2$.
- **Formalized counterexample**: `Papers.arxiv_2604_12468.erratum_singleOrthant_tail_ne` in `Papers/arxiv_2604_12468/ErrataCounterexamples.lean` constructs an explicit $(2, 2)$-automatic array on $r = 2$, $a = (2, 3)$ built from the Thue–Morse sequence (`TauCeti.thueMorse`) together with periodic approximations agreeing on $\{n' : n'_0 < 2 \text{ and } n'_1 < 2\}$ where the true difference $\alpha - \alpha_n$ strictly exceeds the simultaneous single-orthant tail sum $\{n' : n'_0 \ge 2 \text{ and } n'_1 \ge 2\}$.
- **Formalized statement**: `Papers.arxiv_2604_12468.abs_multiAutoSeries_sub_le_of_agree` (`Papers/arxiv_2604_12468/ApproxRational.lean`) bounds $|\alpha - \alpha_n|$ over all $2^r - 1$ boundary orthants by $O\!\left(\sum_{i=1}^r a_i^{-(r_n(i) + \lceil w s_n(i) \rceil)}\right)$, `Papers.arxiv_2604_12468.isRational_or_transcendental_one` (`Papers/arxiv_2604_12468/Transcendence.lean`) establishes the unconditional $r = 1$ theorem for all $w > 1$, and `Papers.arxiv_2604_12468.isRational_or_transcendental_of_stammerExponent_gt` (`Papers/arxiv_2604_12468/Transcendence.lean`) establishes the multidimensional $r \ge 1$ theorem under synchronized stammering `SyncStammerData` with exponent
  $$w > \frac{r (C + 1) c_2 \log(\max_i a_i)}{c_1 \log 2}.$$

## Source & Attribution

- **Title**: *Multivariable automatic arrays and transcendence*
- **Author(s)**: Aadrita Paul, Anwesh Ray
- **Copyright**: Copyright © 2026 Aadrita Paul, Anwesh Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12468 (`arXiv:2604.12468v4`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Sections 1.2, 2, 3, and 4 of `arXiv:2604.12468v4` are formalized inside `namespace Papers.arxiv_2604_12468` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with explicit scope on Theorem A:

- **Unconditional `r = 1` case (Adamczewski–Bugeaud)**: `isRational_or_transcendental_one` proves without any extra stammering or approximation hypotheses that for any integer base $a_0 \ge 2$ and any $k_0$-automatic integer sequence ($k_0 \ge 2$), the series $\sum_{n \ge 0} c(n) / a_0^n$ is either rational or transcendental.
- **Multidimensional Theorem A (`r ≥ 1`, repaired conditional version)**: As documented in `## Formalization Notes` §2, the single-orthant tail formula in `v4.tex` (lines 819–820 and 901–908) omits the $2^r - 1$ boundary-orthant cross-terms when $r \ge 2$ (disproved on Thue–Morse sequences in `erratum_singleOrthant_tail_ne`), so the unrestricted `r ≥ 2` claim for arbitrary stammering exponents $w > 1$ (e.g., sequences with $w \le 2$) is not established by that argument. Instead, `isRational_or_transcendental_of_stammerExponent_gt` proves that for multiplicatively independent integer bases $a_1, \dots, a_r \ge 2$ and a $(k_1, \dots, k_r)$-automatic integer array $(c(n))_{n \in \mathbb{N}^r}$ bounded by $M$ with synchronized stammering data $(r_m, s_m)$, period growth $c_1 2^m \le s_m(i) \le c_2 2^m$, and synchronized stammering exponent
  $$w > \frac{r (C + 1) c_2 \log(\max_i a_i)}{c_1 \log 2},$$
  the multidimensional automatic series $\sum_{n \in \mathbb{N}^r} c(n) / (a_1^{n_1} \cdots a_r^{n_r})$ is either rational or transcendental.

## Paper-to-Module Mapping

| Source Section | Lean Module | Key Formalized Declarations |
|---|---|---|
| Section 2 (Automata, kernels, morphisms, stammering, multidimensional arrays) | [`Papers/arxiv_2604_12468/AutomataPrelims.lean`](Papers/arxiv_2604_12468/AutomataPrelims.lean) | `listOmega`, `IsWordMorphism`, `IsUniformWordMorphism`, `IsFiniteStateFun`, `digitsNonempty`, `closedKernel`, `isStammeringAt_iff_one_le`, `exists_one_le_stammering_of_isAutomatic`, `multiDigitsNonemptyRev`, `isMultiAutomatic_fin_of_coord_isAutomatic`, `exists_abs_le_of_int` |
| Section 3 (Diophantine approximation, heights, Schmidt's Subspace Theorem) | [`Papers/arxiv_2604_12468/DiophantineTools.lean`](Papers/arxiv_2604_12468/DiophantineTools.lean) | `exists_int_div_abs_sub_le`, `infinite_rat_abs_sub_lt_inv_sq`, `finite_rat_abs_sub_lt_inv_den_rpow`, `normPlaceAbs`, `finprod_normPlaceAbs_eq_one`, `euclidMulHeight`, `rat_euclidMulHeight_intCast_le_sqrt_sum_sq`, `rat_iSup_abs_le_euclidMulHeight_intCast_of_gcd_eq_one`, `euclidApproxProd`, `subspace_theorem_euclidHeight` |
| Sections 1.2 & 4 (Multivariable automatic series, synchronized stammering, Prop. 4.1) | [`Papers/arxiv_2604_12468/ApproxRational.lean`](Papers/arxiv_2604_12468/ApproxRational.lean) | `baseUnits`, `isMultiplicativelyIndependent_iff_linearIndependent_log`, `multiAutoSeries`, `summable_multiAutoSeries`, `abs_multiAutoSeries_sub_le_of_agree`, `periodicApproxSeq`, `SyncStammerData`, `exists_synchronized_stammering`, `approxDenom`, `slicePoly`, `approxPoly`, `exists_approxPoly_rat_rep` |
| Section 4 (Subspace vectors, linear forms over $\mathbb{Q}(\alpha)$, height bounds) | [`Papers/arxiv_2604_12468/SubspaceSetup.lean`](Papers/arxiv_2604_12468/SubspaceSetup.lean) | `subspaceVecInt`, `subspaceVec`, `sum_subspaceVec_inl`, `transcendenceForms`, `linearIndependent_transcendenceForms`, `primePlacesDivProd`, `euclidApproxProd_subspaceVec_le`, `euclidMulHeight_subspaceVec_le`, `prod_pow_le_euclidMulHeight_subspaceVec` |
| Sections 1.2 & 4 (Hyperplane dichotomy & amended Theorem A) | [`Papers/arxiv_2604_12468/Transcendence.lean`](Papers/arxiv_2604_12468/Transcendence.lean) | `isRational_or_transcendental_of_syncStammer`, `isRational_or_transcendental_one`, `isRational_or_transcendental_of_stammerExponent_gt` |
| Sections 3.1 & 4 (Non-vacuity witnesses & formalization notes counterexamples) | [`Papers/arxiv_2604_12468/ErrataCounterexamples.lean`](Papers/arxiv_2604_12468/ErrataCounterexamples.lean) | Non-vacuity witnesses on $r = 2$, $a = (2, 3)$ (periodic rational series and `AutomaticSequence.highStammerSeq 11` with $w = 10$); `erratum_singleOrthant_tail_ne` |
| Root re-export | [`Papers/arxiv_2604_12468.lean`](Papers/arxiv_2604_12468/) | Re-exports all six modules above |
