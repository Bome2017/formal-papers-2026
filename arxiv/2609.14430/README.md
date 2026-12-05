# Weighted Weak-Type $(2, 2)$ Constant for the Dyadic Square Function (`arXiv:2609.14430`)

## Formalization Notes

### 1. Stage-count exponent in Lemma 2.4 (`weak_square_example.tex`, Section 2.2, line 361)

- **Source location**: `arXiv:2609.14430`, `weak_square_example.tex`, Section 2.2, Proof of Lemma 2.4 (line 361); related statements Lemma 2.4 (line 353) and Theorem 1.2 (lines 146 & 380).
- **Note**: In the construction of $(w, \sigma, f)$ on $[0, 1)$, Step 1 (`weak_square_example.tex`, lines 295–302) runs one initial copy of the building-block martingale $(u, v, \varphi)$ ($0$ extensions), and Steps 2–4 (lines 306–316) perform $2^N$ subsequent independent extensions before the terminal modification on $J_{2^N}$. Thus the event $J_{2^N}$ requires $2^N + 1$ independent stages to continue, each with probability $(1 - 4^{-N}) / 3$, so
  $$\mathbb{P}(J_{2^N}) = \left(\frac{1 - 4^{-N}}{3}\right)^{2^N + 1}.$$
  Line 361 of `weak_square_example.tex` writes the exponent as $2^N$ rather than $2^N + 1$. This exponent typo in the proof does **not** force weakening the stated constants of Lemma 2.4 ($\frac{1}{12} e^{-4}$) or Theorem 1.2 ($\frac{e^{-2}}{48}$): asymptotically, since $\mathbb{P}(\eta_N \ge 1/4) \to 1$, $(1 - 4^{-N})^{2^N + 1} \to 1$, and $\bigl(\frac{1 + \alpha}{3\alpha}\bigr)^{2^N} \to e^{-4}$, the $(2^N + 1)$-stage probability still yields $\bigl(\frac{1}{3} - o(1)\bigr) e^{-4} \cdot 2^N > \frac{1}{12} e^{-4} \cdot 2^N$. In the current Lean formalization, however, the proof retains the paper's coarse intermediate bounds ($1/3$, $(1 - 4^{-N})^{2^N + 1} \ge 1/2$, and $e^{-4}/2$), so the extra factor of $1/3$ from the $(2^N + 1)$-st stage yields the slightly weaker leading constants $\frac{1}{36} e^{-4}$ in Lemma 2.4 and $\frac{e^{-2}}{48\sqrt{3}}$ in Theorem 1.2.
- **Lean verification & formalized statements**:
  - `Papers.arxiv_2609_14430.erratum_step4_continuation_prob_ne` (`Papers/arxiv_2609_14430/ExampleLowerBound.lean`) proves on the constructed process that the $(2^N + 1)$-stage continuation probability equals $\bigl((1 - 4^{-N}) / 3\bigr)^{2^N + 1}$ and is distinct from $\bigl((1 - 4^{-N}) / 3\bigr)^{2^N}$ for every $N \ge 2$.
  - `Papers.arxiv_2609_14430.eventually_exampleWeight_squareFun_ge` (`Papers/arxiv_2609_14430/ExampleLowerBound.lean`) establishes Lemma 2.4 with constant $\frac{1}{36} e^{-4} \cdot 2^N$.
  - `Papers.arxiv_2609_14430.exists_weight_dyadicSquareFunction_weakL2_gt` (`Papers/arxiv_2609_14430/MainTheorem.lean`) establishes Theorem 1.2 with constant $\frac{e^{-2}}{48\sqrt{3}}$.

## Source & Attribution

- **Title**: *On the weighted weak-type constant for the dyadic square function*
- **Author(s)**: Adam Osękowski
- **Copyright**: Copyright © 2026 Adam Osękowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14430 (`arXiv:2609.14430`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers the mathematical content of Adam Osękowski's paper (`arXiv:2609.14430`, `weak_square_example.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1.2 (`exists_weight_dyadicSquareFunction_weakL2_gt`)**: For every real $c \ge 1$, there exist a dyadic $A_2^d$ weight $w$ on $[0, 1)$ with $[w]_{A_2^d} \ge c$ and a function $f \in L^2(w)$ such that
  $$\|S(f)\|_{L^{2,\infty}(w)} > \frac{e^{-2}}{48\sqrt{3}} \bigl([w]_{A_2^d} \log(1 + [w]_{A_2^d})\bigr)^{1/2} \|f\|_{L^2(w)},$$
  where $S(f)$ denotes the uncentered dyadic square function on $[0, 1)$. (As detailed in `## Formalization Notes`, the paper's stated constant $\frac{e^{-2}}{48}$ remains asymptotically valid, while the current formalization retains the paper's coarse intermediate bounds alongside all $2^N + 1$ independent stages in Lemma 2.4 and therefore proves $\frac{1}{36} e^{-4}$ in Lemma 2.4 and $\frac{e^{-2}}{48\sqrt{3}}$ in Theorem 1.2.)

All definitions and theorems are stated on canonical dyadic analysis carriers (`unitIntervalIco`, `dyadicSubintervals1D`, `IsWeightOn`, `weightMeasure`, `eFamilyApChar`, `MemWeightedLp`, `weightedLpNorm`, `uncenteredDyadicSquareFunction1D`) and isolated inside `namespace Papers.arxiv_2609_14430`.

## Section-to-Module Mapping

| Source Section (`weak_square_example.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Root export | `Papers/arxiv_2609_14430.lean` | Re-exports all paper modules |
| Section 1, Theorem 1.2 & Section 2.2 | `Papers/arxiv_2609_14430/MainTheorem.lean` | `eWeakL2Norm`, `weakL2Norm`, `exists_weight_dyadicSquareFunction_weakL2_gt`, `nonvacuity_example_two` |
| Section 2.1, Lemma 2.1 | `Papers/arxiv_2609_14430/Params.lean` | `alphaParam`, `betaParam`, `gammaParam`, `seqX`, `seqY`, `two_pow_pred_le_seqY_sub` |
| Section 2.2, distribution $\xi_N$ & characteristic function $\varphi_N$ | `Papers/arxiv_2609_14430/LevyLaw.lean` | `osekowskiXiProb`, `osekowskiXiMeasure`, `osekowskiXiCharFun`, `osekowskiEtaMeasure` |
| Section 2.2, characteristic function expansion | `Papers/arxiv_2609_14430/LevyAsymptotics.lean` | `osekowskiTermI1`, `osekowskiTermI2`, `osekowskiTermI3`, `osekowskiXiCharFun_eq_one_add_remainder_div` |
| Section 2.2, Lemma 2.5 | `Papers/arxiv_2609_14430/LevyConcentration.lean` | `tendsto_osekowskiEtaProbMeasure`, `exists_nat_measureReal_sum_osekowskiXi_ge` |
| Section 2.2, single-stage martingale building block | `Papers/arxiv_2609_14430/BuildingBlock.lean` | `BlockState`, `blockEval`, `blockNext`, `blockStep`, `isDyadicStepMartingale_blockStep`, `xiOfBlockBits_le_block_sq_sum` |
| Section 2.2, continuation probability & stopped energy | `Papers/arxiv_2609_14430/BuildingBlockMoments.lean` | `singleBlock_continue_prob`, `singleBlock_finished_energy_le` |
| Section 2.2, Lemmas 2.2 & 2.3 | `Papers/arxiv_2609_14430/ExampleConstruction.lean` | `exampleWeight`, `exampleFunc`, `exampleWeight_ap2_bounds`, `exampleFunc_weightedLpNorm_le` |
| Section 2.2, Lemma 2.4 | `Papers/arxiv_2609_14430/ExampleLowerBound.lean` | `eventually_exampleWeight_squareFun_ge`, `erratum_step4_continuation_prob_ne` |
