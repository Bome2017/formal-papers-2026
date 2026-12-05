module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iana Vranesko, "A counterexample to the
   Gowers $U^k$ uncertainty conjecture for $k\ge 6$", arXiv:2609.06531v1,
   https://arxiv.org/abs/2609.06531v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06531.PrimeMechanism
public import Papers.arxiv_2609_06531.SurvivingCases
public import Papers.arxiv_2609_06531.Z3Counterexample

/-!
# A Counterexample to the Gowers $U^k$ Uncertainty Conjecture for $k \ge 6$

Formalization of Iana Vranesko, *A counterexample to the Gowers $U^k$ uncertainty conjecture for
$k \ge 6$* (`arXiv:2609.06531v1`, `Gowers_Counterexample_k6.tex`).

## Mathematical scope and axiom profile

Every proved theorem, proposition, lemma, and remark identity in `arXiv:2609.06531v1` is formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems and no unformalized sections. Conjectures that remain open in the literature
(such as the orders $3 \le k \le 5$ of the Gowers $U^k$ uncertainty conjecture) are represented as
`Prop` definitions (`ZMod.GowersUncertaintyConjectureAt`,
`Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`,
`Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`) rather than axioms.

## Module overview and section mapping

* `Papers.arxiv_2609_06531.Z3Counterexample` (Sections 1 and 2):
  normalization of the Gowers $U^k$ uniformity norm and cube counts $T_k(A)$ on
  $(\mathbb{Z}/N\mathbb{Z})^d$ (`Fin d → ZMod N`), the subset-sum cube-count decomposition
  (`Papers.arxiv_2609_06531.cubeCount_zmodProd_eq_sum_subsetSums`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_univ_erase_zero`), the exact evaluation
  $T_k(\{1, 2\}) = 2(k + 1)$ on $\mathbb{Z}/3\mathbb{Z}$
  (`Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two`), and the main counterexample for
  $f = \delta_0 - \delta_1 : \mathbb{Z}/3\mathbb{Z} \to \mathbb{C}$
  (`Papers.arxiv_2609_06531.twoPointDiff`, `Papers.arxiv_2609_06531.twoPointDiffProd`), proving
  $|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = \frac{2}{3}(2(k + 1))^{1 / (k + 1)}$, strict
  monotonicity in $k$, convergence to $2 / 3$, the threshold $< 1 \iff k \ge 6$, and refutation of
  the Gowers $U^k$ uncertainty conjecture for every $k \ge 6$
  (`Papers.arxiv_2609_06531.counterexample_zmod_three_main`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjectureAt_of_six_le`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjecture`).
* `Papers.arxiv_2609_06531.PrimeMechanism` (Theorem 1.4 and Section 3):
  iterated Cauchy–Davenport subset-sum bounds
  (`Papers.arxiv_2609_06531.min_card_nonzero_succ_le_tupleSubsetSum`), the polynomial cube-count
  bound $T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}) \le p^p k^{p - 2}$
  (`Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_poly`), the general maximal-coset
  asymptotic mechanism on $(\mathbb{Z}/N\mathbb{Z})^d$
  (`Papers.arxiv_2609_06531.mechanism_cubeCount_ge_maxCosetCard_pow`,
  `Papers.arxiv_2609_06531.mechanism_liminf_ge`,
  `Papers.arxiv_2609_06531.mechanism_tendsto_of_poly_bound`), the prime-order asymptotic limit
  $\lim_{k \to \infty} |E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = 2 / p$ and eventual
  refutation for every prime $p \ge 3$
  (`Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_prime_uncertainty`,
  `Papers.arxiv_2609_06531.exists_prime_counterexample_threshold`), and the prime-family logarithmic
  upper bound on admissible exponents
  (`Papers.arxiv_2609_06531.le_prime_log_bound_of_hasGowersUncertaintyExponent`,
  `Papers.arxiv_2609_06531.tendsto_prime_log_bound_div_asymp`).
* `Papers.arxiv_2609_06531.SurvivingCases` (Section 4):
  the unconditional $k = 2$ additive energy uncertainty theorem and Donoho–Stark rigidity
  (imported from `PaperLib.Combinatorics.Additive.GowersUncertainty`), the signal-free minimum
  Fourier weight reformulation (`ZMod.minFourierWeight`,
  `ZMod.gowersUncertaintyConjectureAt_iff_minFourierWeight`), analysis of the restricted conjecture
  for $2 \le k \le 5$ (`Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`, their equivalence
  `restrictedSignalUncertaintyConjecture_iff_restrictedSetUncertaintyConjecture`,
  and unconditional $k = 2$ proofs `Papers.arxiv_2609_06531.restrictedSetUncertaintyAt_two` and
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_two`), the sharp admissible exponent
  sequence `Papers.arxiv_2609_06531.sharpGowersExponent`
  (`Papers.arxiv_2609_06531.isGreatest_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_two`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_lt_two_pow_div_succ_of_six_le`), and Fourier
  self-duality at $k = 3$ (`ZMod.gowersNorm_three_prodDFT`,
  `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_dual`).

## Main declarations

* `Papers.arxiv_2609_06531.twoPointDiff`, `Papers.arxiv_2609_06531.twoPointDiffProd`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_eq_sum_subsetSums`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_univ_erase_zero`,
  `Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_eq`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_lt_one_iff`,
  `Papers.arxiv_2609_06531.strictAntiOn_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjectureAt_of_six_le`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.counterexample_zmod_three_main`.
* `Papers.arxiv_2609_06531.min_card_nonzero_succ_le_tupleSubsetSum`,
  `Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_poly`,
  `Papers.arxiv_2609_06531.mechanism_cubeCount_ge_maxCosetCard_pow`,
  `Papers.arxiv_2609_06531.mechanism_liminf_ge`,
  `Papers.arxiv_2609_06531.mechanism_tendsto_of_poly_bound`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_prime_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiff_prime_uncertainty`,
  `Papers.arxiv_2609_06531.eventually_twoPointDiffProd_prime_uncertainty_lt_one`,
  `Papers.arxiv_2609_06531.exists_prime_counterexample_threshold`,
  `Papers.arxiv_2609_06531.le_prime_log_bound_of_hasGowersUncertaintyExponent`,
  `Papers.arxiv_2609_06531.tendsto_prime_log_bound_div_asymp`.
* `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.cosetFourierNonExtremalSignal`,
  `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.restrictedSetUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_two`,
  `restrictedSignalUncertaintyConjecture_iff_restrictedSetUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.sharpGowersExponent`,
  `Papers.arxiv_2609_06531.isGreatest_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_two`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_lt_two_pow_div_succ_of_six_le`,
  `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_dual`.

## Source correspondence

`Gowers_Counterexample_k6.tex` (`arXiv:2609.06531v1`):
* `\label{eq:DS}`, `\label{eq:additive}`, `\label{def:gowers}`, `\label{eq:U2}`,
  `\label{conj:main}`, `\label{eq:conj}`: `ZMod.donoho_stark_uncertainty`,
  `ZMod.donoho_stark_eq_iff`, `ZMod.additive_energy_uncertainty`, `ZMod.gowers_u2_uncertainty`,
  `Papers.arxiv_2609_06531.gowersNorm_pow_two_pow_eq_sum_zmodProd`,
  `ZMod.GowersUncertaintyConjectureAt`, `ZMod.GowersUncertaintyConjecture`,
  `ZMod.gowersUncertaintyConjectureAt_two`.
* `\label{thm:main}`, `\label{eq:mainvalue}`:
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_eq`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_lt_one_iff`,
  `Papers.arxiv_2609_06531.strictAntiOn_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjectureAt_of_six_le`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.counterexample_zmod_three_main`.
* `\label{thm:allp}`: `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_prime_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiff_prime_uncertainty`,
  `Papers.arxiv_2609_06531.eventually_twoPointDiffProd_prime_uncertainty_lt_one`,
  `Papers.arxiv_2609_06531.exists_prime_counterexample_threshold`.
* `\label{not:cubes}`, `\label{eq:cubecount}`, `\label{eq:conjcubes}`, `\label{lem:subsetsums}`,
  `\label{lem:Z3count}`: `Finset.cubeCount`,
  `Papers.arxiv_2609_06531.gowersNorm_indicator_pow_two_pow_zmodProd`,
  `Papers.arxiv_2609_06531.gowersNorm_indicator_rpow_div_zmodProd`,
  `ZMod.one_le_mul_gowersNorm_indicator_rpow_iff_cubeCount`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_eq_sum_subsetSums`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_univ_erase_zero`,
  `Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two`.
* `\label{sec:mechanism}`, `\label{eq:polybound}`, `\label{prop:mechanism}`,
  `\label{rem:limitform}`, `\label{rem:exponent}`, `\label{eq:generalexp}`:
  `Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_poly`,
  `Papers.arxiv_2609_06531.mechanism_cubeCount_ge_maxCosetCard_pow`,
  `Papers.arxiv_2609_06531.mechanism_liminf_ge`,
  `Papers.arxiv_2609_06531.mechanism_tendsto_of_poly_bound`,
  `Papers.arxiv_2609_06531.maxCosetCard_prime_erase_zero`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_limiting_coset_lt_card`,
  `ZMod.le_two_pow_div_succ_of_hasGowersUncertaintyExponent`,
  `Papers.arxiv_2609_06531.le_prime_log_bound_of_hasGowersUncertaintyExponent`,
  `Papers.arxiv_2609_06531.tendsto_prime_log_bound_div_asymp`.
* `\label{sec:survives}`, `\label{eq:reform}`, `\label{conj:restricted}`, `\label{q:exponent}`,
  `\label{rem:selfdual}`: `ZMod.minFourierWeight`,
  `ZMod.gowersUncertaintyConjectureAt_iff_minFourierWeight`,
  `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.restrictedSetUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.sharpGowersExponent`, `Papers.arxiv_2609_06531.sharpGowersExponent_two`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_lt_two_pow_div_succ_of_six_le`,
  `ZMod.gowersNorm_three_prodDFT`, `gowersUncertaintyConjectureAt_three_iff_dual`.
-/

@[expose] public section

open ZMod

namespace Papers.arxiv_2609_06531

/-- For every order $k \ge 6$, the sharp Gowers $U^k$ uncertainty exponent $e_k$ on
$(\mathbb{Z}/N\mathbb{Z})^d$ is strictly smaller than the coset bound $2^k / (k + 1)$. -/
theorem sharpGowersExponent_lt_two_pow_div_succ_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    sharpGowersExponent k < (2 : ℝ) ^ k / ((k : ℝ) + 1) :=
  (sharpGowersExponent_lt_two_pow_div_succ_iff (by omega : 1 ≤ k)).mpr
    (not_gowersUncertaintyConjectureAt_of_six_le hk)

/-- For every prime $p \ge 3$ and every order $k \ge 1$, the sharp Gowers $U^k$ uncertainty exponent
$e_k$ satisfies the logarithmic upper bound
$e_k \le \frac{2^k \log 2}{(k + 1) \log p - \log T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})}$. -/
theorem sharpGowersExponent_le_prime_log_bound {p k : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) :
    sharpGowersExponent k ≤
      (2 : ℝ) ^ k * Real.log 2 /
        (((k : ℝ) + 1) * Real.log (p : ℝ) -
          Real.log (((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k : ℝ)) :=
  le_prime_log_bound_of_hasGowersUncertaintyExponent hp hp3 hk (isGreatest_sharpGowersExponent hk).1

end Papers.arxiv_2609_06531
