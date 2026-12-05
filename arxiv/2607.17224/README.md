# Temporal Fair Division of Indivisible Goods with Structured Constraints (`arXiv:2607.17224`)

Lean 4 formalization of Kui-Wang Choi and Minming Li, *Temporal Fair Division of Indivisible Goods with Structured Constraints* (`arXiv:2607.17224`). Every definition, example, lemma, proposition, algorithm, theorem, and corollary from the paper is formalized in Lean 4 under `namespace Papers.arxiv_2607_17224` and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Temporal Fair Division of Indivisible Goods with Structured Constraints*
- **Author(s)**: Kui-Wang Choi, Minming Li
- **Copyright**: Copyright © 2026 Kui-Wang Choi, Minming Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17224 (`arXiv:2607.17224`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization directly builds on `Mathlib` and the indivisible fair-division library in `CslibFrontier`:

- `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`: `BundleAllocation`, `MonotoneValuation`, `AdditiveValuation`, `MonotoneValuation.IsEFX`, `MonotoneValuation.IsEF1`, and `AdditiveValuation.bestGood` (reused directly in `IsEFX`, Algorithm 3 `MAX-ECE`, and Algorithm 6).
- `CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle`: `LMMSResult`, `MonotoneValuation.IsUnenvied`, `MonotoneValuation.eliminateCycles`, and `MonotoneValuation.eliminateCycles_spec` (reused directly in Algorithm 3 `MAX-ECE` and its `O(m n²)` cycle-swap bound).

## Module Overview

- [`Papers/arxiv_2607_17224.lean`](Papers/arxiv_2607_17224/): Root export module.
- [`Papers/arxiv_2607_17224/Defs.lean`](Papers/arxiv_2607_17224/Defs.lean): Temporal fair division model (`TemporalInstance`), `IsEFX`, `IsTEFX`, `IsAlphaEFX`, `IsAlphaTEFX`, `maximinShare`, `IsMMSOn`, `IsTMMS`, structured constraints (`IsStrongBinary`, `IsIdenticalDays`, `IsIdenticalValuation`, `IsBiValued`, `IsBiValuedInstance`), **Lemma 1** (`no_pos_const_alpha_tefx`), and **Lemma 2** (`exists_temporal_fair_of_unitRound`).
- [`Papers/arxiv_2607_17224/StrongBinary.lean`](Papers/arxiv_2607_17224/StrongBinary.lean): **Example 1** (`strongBinaryExample`), **Theorem 1** (`thm_tefxbinval`, finite-time lexicographic prefix-potential algorithm `strongBinaryTEFXAlloc`), and **Corollary 1** (`cor_tmms_existence`).
- [`Papers/arxiv_2607_17224/StrongBinaryAlg2.lean`](Papers/arxiv_2607_17224/StrongBinaryAlg2.lean): **Algorithm 1 (`BT`)** and **Algorithm 2**, verified invariants (**Invariant 1**, **Invariant 2**, and transition lemmas), and disproofs of Algorithm 2's TEFX output (`alg2_not_tefx_counterexample`) and termination (`alg2_nontermination_counterexample`).
- [`Papers/arxiv_2607_17224/IdenticalDays.lean`](Papers/arxiv_2607_17224/IdenticalDays.lean): **Proposition 1** (`not_isEFX_of_add_zero_good`), **Theorem 2** (`thm_tefxidenticaldays` + Appendix A.1 lemmas), and **Theorem 4** (`thm_tmmsidenticaldays`).
- [`Papers/arxiv_2607_17224/IdenticalDaysAlg.lean`](Papers/arxiv_2607_17224/IdenticalDaysAlg.lean): **Algorithm 3 (`MAX-ECE`)** (`maxECE`), **Algorithm 4** (`identicalDaysHalfTEFXAlloc`), and **Theorem 3** (`thm_atefxidenticaldays`).
- [`Papers/arxiv_2607_17224/IdenticalValuation.lean`](Papers/arxiv_2607_17224/IdenticalValuation.lean): **Algorithm 5** (`alg5Alloc`), Appendix A.4 lemmas (`alg5Alloc_diff_le_maxWeight`, `alg5Alloc_isEFX_of_exists_zero_val`), positive-only correctness (`alg5Alloc_isAlphaTEFX_of_pos`), zero-valued good refutation (`alg5_not_alphaTEFX_counterexample`), repaired linear-time algorithm (`identicalValAlphaTEFXAlloc`) proving **Theorem 5** (`thm_atefxidenticalvaluation` + tightness), and **Theorem 6** (`thm_tmmsidenticalvaluation`).
- [`Papers/arxiv_2607_17224/BiValued.lean`](Papers/arxiv_2607_17224/BiValued.lean): **Algorithm 6** (`biValuedRoundRobinAlloc`), **Theorem 7** (`thm_atefxbivalued` + tightness), and **Corollary 2** (`cor_tmmsbival`).
- [`Papers/arxiv_2607_17224/Witnesses.lean`](Papers/arxiv_2607_17224/Witnesses.lean): Joint non-degenerate intended-domain witnesses (`n ≥ 2`, `m ≥ 3`, `T ≥ 2`) for every structured constraint, fairness property, and counterexample.

## Statement Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2607_17224.*`) | Status |
| --- | --- | --- | --- |
| Temporal instance & prefix bundles | `main.tex:130-141` | `TemporalInstance`, `roundGoods`, `prefixGoods`, `prefixAlloc` | Proved / Defined |
| Def. EFX, TEFX, `α`-EFX, `α`-TEFX | `main.tex:144-158` | `IsEFX`, `TemporalInstance.IsTEFX`, `IsAlphaEFX`, `TemporalInstance.IsAlphaTEFX` | Defined |
| Def. MMS & TMMS | `main.tex:160-169` | `maximinShare`, `IsMMSOn`, `TemporalInstance.IsTMMS` | Defined |
| Lemma 1 (`thm:atefxconst`) | `main.tex:172-175` | `no_pos_const_alpha_tefx`, `no_algorithm_const_alpha_tefx` | Proved |
| Lemma 2 (unit-round reduction) | `main.tex:186-188` | `toUnitRoundInstance`, `exists_temporal_fair_of_unitRound`, `exists_tefx_of_unitRound`, `exists_alphaTEFX_of_unitRound`, `exists_tmms_of_unitRound` | Proved |
| Def. Strong Binary | `main.tex:195-197` | `TemporalInstance.IsStrongBinary` | Defined |
| Algorithm 1 (`BT`) | `main.tex:204-214` | `alg2BT` | Formalized |
| Example 1 | `main.tex:215-225` | `strongBinaryExample`, `strongBinaryExample_greedy_not_tefx`, `strongBinaryExample_backtracked_isTEFX` | Proved |
| Algorithm 2 (`alg:tefxgenbival`) | `main.tex:227-259` | `alg2Step` | Formalized; see Notes |
| Theorem 1 (`thm:tefxbinval`) | `main.tex:261-263` | `strongBinaryTEFXAlloc`, `isComplete_strongBinaryTEFXAlloc`, `isTEFX_strongBinaryTEFXAlloc`, `thm_tefxbinval` | Proved (repaired algorithm) |
| Invariant 1 (`inv:tefxgenbival-selflarger`) | `main.tex:267-273` | `alg2_inv_selflarger` | Proved |
| Lemma (`lemma:tefxgenbival-cond`) | `main.tex:292-301` | `alg2_lemma_cond` | Proved |
| Invariant 2 (`inv:tefxgenbival-diff`) | `main.tex:329-331` | `alg2_inv_diff` | Proved |
| Lemma (`lemma:tefxgenbival-condviolateefx`) | `main.tex:342-347` | `alg2_lemma_condviolateefx` | Proved |
| Lemma (`lemma:tefxgenbival-efx`) | `main.tex:393-395` | `alg2_not_tefx_counterexample` | Refuted; see Notes |
| Lemma (`lemma:tefxgenbival-term`) | `main.tex:475-477` | `alg2_nontermination_counterexample` | Refuted; see Notes |
| Corollary 1 (`cor:tmms_existence`) | `main.tex:556-558` | `isMMSOn_of_isEFX_of_binary`, `isTMMS_of_isTEFX_of_strongBinary`, `cor_tmms_existence` | Proved |
| Def. Identical Days | `main.tex:568-570` | `TemporalInstance.IsIdenticalDays` | Defined |
| Theorem 2 (`thm:tefxidenticaldays`) | `main.tex:573-576` | `thm_tefxidenticaldays` | Proved |
| Appendix A.1 Lemmas (`lemma:tefxidenticaldaysd1`, `lemma:tefxidenticaldaysd2`, `lemma:tefxidenticaldaysd3`) | `main.tex:647-650`, `682-685`, `725-728` | `lemma_tefxidenticaldays_d1`, `lemma_tefxidenticaldays_d2`, `lemma_tefxidenticaldays_d3` | Proved |
| Proposition (`prop:tefxidenticaldays`) | `main.tex:713-716` | `not_isEFX_of_add_zero_good` | Proved |
| Algorithm 3 (`MAX-ECE`, `alg:MAX-ECE`) | `main.tex:759-779` | `maxECESteps`, `maxECERun`, `maxECE`, `isComplete_maxECE`, `isEF1_maxECE`, `maxECERun_totalCycleSwaps_le`, `isEFX_maxECE_of_identical` | Proved |
| Algorithm 4 (`alg:atefxidenticaldays`) & Theorem 3 (`thm:atefxidenticaldays`) | `main.tex:582-585`, `780-808` | `identicalDaysHalfTEFXAlloc`, `isHalfTEFX_identicalDaysHalfTEFXAlloc`, `thm_atefxidenticaldays` | Proved |
| Theorem 4 (`thm:tmmsidenticaldays`) | `main.tex:589-592`, `839-847` | `tmmsIdenticalDaysInstance`, `thm_tmmsidenticaldays` | Proved |
| Def. Identical Valuation | `main.tex:596-598` | `TemporalInstance.IsIdenticalValuation` | Defined |
| Algorithm 5 (`alg:atefxidenticalvaluation`) | `main.tex:849-870` | `alg5UnitSteps`, `alg5Alloc`, `alg5Alloc_isAlphaTEFX_of_pos`, `alg5_not_alphaTEFX_counterexample` | Positive-only proved; zero-good case refuted |
| Lemma (`lemma:atefxidenticalvaluation1`) | `main.tex:880-883` | `alg5UnitSteps_diff_le`, `alg5Alloc_diff_le_maxWeight` | Proved |
| Lemma (`lemma:atefxidenticalvaluation2`) | `main.tex:900-903` | `alg5Alloc_isEFX_of_exists_zero_val` | Proved |
| Theorem 5 (`thm:atefxidenticalvaluation`) & Tightness | `main.tex:601-604`, `873-875` | `identicalValAlphaTEFXAlloc`, `isAlphaTEFX_identicalValAlphaTEFXAlloc`, `thm_atefxidenticalvaluation`, `thm_atefxidenticalvaluation_all_zero`, `thm_atefxidenticalvaluation_tight` | Proved (repaired linear-time algorithm) |
| Theorem 6 (`thm:tmmsidenticalvaluation`) | `main.tex:610-613`, `913-917` | `tmmsIdenticalValInstance`, `not_exists_tmms_tmmsIdenticalValInstance`, `thm_tmmsidenticalvaluation` | Proved |
| Def. Bi-valued Valuation | `main.tex:617-619` | `TemporalInstance.IsBiValued`, `TemporalInstance.IsBiValuedInstance` | Defined |
| Algorithm 6 (`alg:atefxbivalued`) & Theorem 7 (`thm:atefxbivalued`) & Tightness | `main.tex:624-627`, `919-967` | `biValuedRoundRobinAlloc`, `isComplete_biValuedRoundRobinAlloc`, `isAlphaTEFX_biValuedRoundRobinAlloc`, `thm_atefxbivalued`, `thm_atefxbivalued_tight` | Proved |
| Corollary 2 (`cor:tmmsbival`) | `main.tex:630-632` | `cor_tmmsbival` | Proved |

## Formalization Notes

All seven main theorems (Theorems 1–7), both corollaries (Corollaries 1–2), both preliminary lemmas (Lemmas 1–2), and Proposition 1 of `arXiv:2607.17224` hold unconditionally and are proved in full. During formal verification, we identified two internal algorithmic claims in the source proofs that admit counterexamples, and proved each affected main theorem unconditionally via a sharp algorithmic repair:

1. **Algorithm 2 (`\label{alg:tefxgenbival}`, `main.tex:227-259`) — TEFX correctness (`\label{lemma:tefxgenbival-efx}`, `main.tex:393-395`) and termination (`\label{lemma:tefxgenbival-term}`, `main.tex:475-477`)**:
   - In `StrongBinaryAlg2.lean`, we formalize Algorithm 1 (`alg2BT`) and Algorithm 2 (`alg2Step`) under both the literal line-252 condition (`requireOwnedByI = false`) and the stricter line-507 proof condition (`requireOwnedByI = true`), and verify that Invariants 1–2 (`alg2_inv_selflarger`, `alg2_inv_diff`) and the two transition lemmas (`alg2_lemma_cond`, `alg2_lemma_condviolateefx`) hold.
   - However, when `BT` moves an earlier good `g_r` from agent `i` to agent `j`, increasing `v_k(A_j)` can create an undetected EFX violation for a third agent `k` toward `j`, and the forward-pass potential can revisit states. Under both interpretations (`∀ req : Bool`), `Papers.arxiv_2607_17224.alg2_not_tefx_counterexample` constructs a 3-agent, 4-round strong-binary instance (`((0,1,1), (1,1,0), (1,1,0), (1,0,0))`) on which Algorithm 2 terminates in 5 steps returning a non-TEFX allocation, and `Papers.arxiv_2607_17224.alg2_nontermination_counterexample` constructs a 4-agent, 7-round strong-binary instance on which Algorithm 2 enters an exact 12-step periodic cycle without ever reaching `round = 7`.
   - **Repair for Theorem 1 (`\label{thm:tefxbinval}`, `main.tex:261-263`)**: In `StrongBinary.lean`, `strongBinaryTEFXAlloc` minimizes the prefix squared-utility potential vector `(∑_k |A^r_k|²)_{r < m}` lexicographically over positive-only allocations in finite time. Any EFX violation `u_i(t) < v_i(A^t_j \ {g₀})` forces `u_i(t) + 2 ≤ u_j(t)` and allows transferring the latest item `s ≤ t` in `A^t_j` valued `1` by `i` from `j` to `i`, leaving potentials unchanged before `s`, non-increasing on `[s, t]`, and strictly decreasing at `t`. This proves `thm_tefxbinval` and `cor_tmms_existence` unconditionally.

2. **Algorithm 5 (`\label{alg:atefxidenticalvaluation}`, `main.tex:849-870`) in the presence of zero-valued goods**:
   - In `IdenticalValuation.lean`, we prove both Appendix A.4 lemmas for literal Algorithm 5 (`alg5Alloc_diff_le_maxWeight`, `alg5Alloc_isEFX_of_exists_zero_val`) and prove that Algorithm 5 achieves `(minPosWeight / maxWeight)`-TEFX whenever all goods have strictly positive value (`alg5Alloc_isAlphaTEFX_of_pos`).
   - When zero-valued goods are present, however, removing a zero-valued good `g'` from agent `n`'s bundle does not decrease `v(A_n)`, invalidating the bound at `main.tex:899`. Theorem `Papers.arxiv_2607_17224.alg5_not_alphaTEFX_counterexample` constructs the 2-agent, 4-round identical-valuation instance `[0, 101, 100, 1000]` (`minPosWeight / maxWeight = 100 / 1000`), on which Algorithm 5 assigns `A₀ = {101}` and `A₁ = {0, 100, 1000}`, violating `(100 / 1000)`-EFX upon removing the `0`-valued good (`(100 / 1000) * 1100 = 110 > 101`).
   - **Repair for Theorem 5 (`\label{thm:atefxidenticalvaluation}`, `main.tex:601-604`)**: `identicalValAlphaTEFXAlloc` assigns zero-valued goods to agent `n - 1` and strictly positive goods cyclically (`0, 1, …, n - 1`) in arrival order in linear time, keeping `c_{n-1} ≤ c_i` and `c_j ≤ c_i + 1` on positive-good counts at every round `t`. This proves `thm_atefxidenticalvaluation` unconditionally for all identical-valuation instances (including arbitrary zero-valued goods), together with tightness (`thm_atefxidenticalvaluation_tight`).

3. **Minor notation clarifications**:
   - In Algorithm 4 (`main.tex:794, 800`), the update `$A^1_2 \gets A^{t-1}_2 \cup Q$` is formalized with the intended round index `$A^t_2$`, and the proof in `IdenticalDaysAlg.lean` handles all single-day item counts (including `|O_0| = 0, 1, 2` and `|A^{odd}_2| = 1`) uniformly.
   - In Algorithm 6 (`main.tex:931`), the turn update `i ← i + 1` is formalized as cyclic advancement modulo `n` (`(c + 1) % n`), matching the cardinality-balance proof at `main.tex:944`.
