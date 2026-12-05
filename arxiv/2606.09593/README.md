# Parent-Hash DAG: A Cost Analysis of Constant-Time Append for On-Chain Registries

Lean 4 formalization of the formal complexity analysis and stochastic cost model from Ian C. Moore
and Fernando Paredes García, *"Parent-Hash DAG: A Cost Analysis of Constant-Time Append for
On-Chain Registries"* (`arXiv:2606.09593v1`).

## Source & Attribution

- **Title**: *Parent-Hash DAG: A Cost Analysis of Constant-Time Append for On-Chain Registries*
- **Author(s)**: Ian C. Moore, Fernando Paredes García
- **Copyright**: Copyright © 2026 Ian C. Moore, Fernando Paredes García (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09593 (`arXiv:2606.09593v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical results in Sections 2–4 of the source paper (`main.tex`) — Lemmas 1–3,
Propositions 1–2, Corollary 1, Theorems 1–3, Remarks 1–2, the asymptotic coefficient-of-variation
analysis, the degenerate PHDAG variance model, the closed-form crossover depth, and the analytical
calibrated/sweep numerical identities — are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_09593`. Empirical
Base Sepolia testnet measurements and OLS regressions in Sections 5–6 are experimental observations
outside the scope of deductive proof.

### Modules

- `Papers/arxiv_2606_09593.lean`: public re-export umbrella.
- `Papers/arxiv_2606_09593/EvmModel.lean`: EVM storage footprint $|\mathcal{O}(n)| = 3n + 1$,
  per-transaction access-list operational semantics (both nominal EIP-2929/3529 and exact
  EIP-2200/2929 value-transition schedules), Lemma 1, Lemma 2, and Theorem 1 (including Equation
  (1)), with non-degenerate witness `phdag_nonvacuity_witness`.
- `Papers/arxiv_2606_09593/Reconstruction.lean`: `Appended` event-log model, logical on-chain
  registry transition, single-pass off-chain reconstruction algorithm `reconstructLog`, DAG
  acyclicity (`Relation.Acyclic`), and Proposition 2, with 4-node branching DAG witness
  `reconstruct_nonvacuity_witness`.
- `Papers/arxiv_2606_09593/ImtModel.lean`: binary Hamming weight `popcount` bridged to
  `Cslib.BitString.weight`, executable IMT frontier-update loop `imtFrontierLoop`, loop recurrence
  $x_k = \lfloor i / 2^k \rfloor$, Lemma 3, Corollary 1, level-type gas decomposition,
  Proposition 1, extremal leaf-index identities, and exact sweep small-index means at depths
  $d = 5$ and $d = 6$.
- `Papers/arxiv_2606_09593/StochasticModel.lean`: uniform probability space `uniformLeafMeasure` on
  $\mathrm{Fin}(2^d)$, i.i.d. $\mathrm{Bernoulli}(1/2)$ bit decomposition, $\mathrm{Binomial}(d, 1/2)$
  popcount law, Remark 1, Theorem 2 (Equations (2)–(3)), Theorem 3 (Equations (4)–(5)), Remark 2,
  Section 4.3 asymptotics ($\mathrm{CV}(g) = \Theta(1/\sqrt{d}) \to 0$), Section 4.4 degenerate
  PHDAG zero-variance moments, and Section 4.5 crossover depth $d^*$ (Equation (6)) with calibrated
  bounds.

## Correspondence with Source Paper (`main.tex`)

| Source item (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2606_09593` |
| :--- | :--- |
| Storage footprint $\|\mathcal{O}(n)\| = 3n + 1$ (`L541–555`) | `phdag_footprint_card` |
| **Lemma 1** (`L471–517`) | `phdag_bounded_ops`, `phdag_nonroot_op_counts`, `phdag_root_op_counts` |
| **Lemma 2** (`L525–666`) | `phdag_nominal_storage_gas_nonroot`, `phdag_nominal_storage_gas_root`, `phdag_storage_gas_invariant`, `phdag_storage_gas_deriv_zero`, `phdag_steady_storage_gas_eq`, `phdag_eip2200_storage_gas_nonroot`, `phdag_eip2200_storage_gas_root` |
| **Theorem 1** & Equation (1) (`L668–714`) | `phdag_total_gas_eq_nonroot`, `phdag_total_gas_eq_root`, `phdag_total_gas_le_nonroot_steady`, `phdag_gas_le_const`, `phdag_gas_costIsBigO_one`, `phdag_gas_isBigO_one` |
| **Proposition 1** (`L716–736`) | `imt_gas_level_decomp`, `imt_gas_le_linear`, `imt_gas_costIsBigO_depth`, `imt_gas_isBigO_depth` |
| **Proposition 2** (`L746–822`) | `reconstruct_exact_recovery`, `reconstruct_acyclic`, `reconstruct_card_edges_le`, `reconstruct_time_le`, `reconstruct_space_le`, `reconstruct_time_costIsBigO`, `reconstruct_space_costIsBigO`, `prop_reconstruct` |
| **Lemma 3** (`L843–903`) | `imtActiveIndex_eq_div`, `imtFrontierLoop_levelTrace`, `imtWriteCount_eq_sum_indicator`, `imt_frontier_write_count`, `imt_frontier_write_count_lt_pow` |
| **Corollary 1** (`L905–914`) | `imt_total_warm_sstore_count` |
| **Remark 1** (`L925–954`) | `shifted_epoch_popcount_hasLaw_binomial` |
| **Theorem 2** & Equations (2)–(3) (`L956–1036`) | `leafBit_base2_expansion`, `leafBit_hasLaw_bernoulli`, `leafBit_iIndepFun`, `popcount_hasLaw_binomial`, `expectation_popcount`, `variance_popcount`, `expectation_writeCount`, `variance_writeCount`, `expectation_sstoreCount`, `variance_sstoreCount` |
| **Theorem 3** & Equations (4)–(5) (`L1043–1083`) | `imtGasReal_eq_imtGas`, `imtGasReal_affine`, `expectation_imtGas`, `variance_imtGas`, `stdDev_imtGas` |
| **Remark 2** (`L1102–1113`) | `expectation_naiveSstoreGas`, `naive_sstore_model_bias` |
| Asymptotic behavior (§4.3, `L1115–1140`) | `imtGas_deterministic_of_eq_level_costs`, `expectation_imtGas_isTheta_depth`, `stdDev_imtGas_isTheta_sqrt`, `stdDev_imtGas_strictMono`, `imtGasCV_eq`, `imtGasCV_isEquivalent`, `imtGasCV_isTheta_inv_sqrt`, `imtGasCV_tendsto_zero` |
| PHDAG degenerate case (§4.4, `L1141–1174`) | `phdag_degenerate_sstore_moments`, `phdag_degenerate_gas_moments` |
| Crossover depth (§4.5, Equation (6), `L1175–1221`) | `crossoverDepth_spec`, `phdag_cheaper_iff_gt_crossover`, `imt_cheaper_iff_lt_crossover`, `calibrated_crossover_bounds`, `sweep_mean_writeCount_depth5`, `sweep_mean_writeCount_depth6` |

## Upstream Libraries Reused

- **Mathlib**: `Digraph`, `Asymptotics.IsBigO`, `Asymptotics.IsTheta`, `Asymptotics.IsEquivalent`,
  `deriv_const`, `MeasureTheory`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.bernoulliMeasure`,
  `ProbabilityTheory.binomial`, `ProbabilityTheory.integral_of_hasLaw_binomial`,
  `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.variance`.
- **TauCeti**: `TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli`,
  `TauCeti.Probability.variance_of_hasLaw_binomial`.
- **Cslib**: `Relation.Acyclic`, `Cslib.BitString`, `Cslib.Probability.PMF.uniformOfFintype`,
  `Cslib.Probability.PMF.uniformOfFintype_map_equiv`.
- **CslibFrontier**: `Cslib.CostIsBigO`, `Cslib.BitString.equivFin`,
  `Cslib.BitString.val_equivFin_eq_sum`, `Cslib.BitString.weight`, `Cslib.Probability.PMF.pi`,
  `Cslib.Probability.PMF.iIndepFun_pi`.

## Formalization Notes

1. **Counter-slot initialization at $n = 0$ in Lemma 2 (`main.tex:525–666`)**:
   In the execution trace of Lemma 2 (`main.tex:594–637`), step $t = 2$ invokes EIP-2200's
   zero-to-nonzero rule to price the pre-warmed `registered[arId]` allocation at $\gamma$, and
   step $t = 3$ invokes the zero-to-zero rule for root appends, while step $t = 6$ prices the
   counter write `count += 1` at the warm reset rate $\beta$ (implicitly treating `ctrSlot` as
   already occupied, i.e., steady-state $n \ge 1$). When the same EIP-2200 value-transition rule
   is applied uniformly at $n = 0$ on a zero-initialized counter ($\sigma(k_{\mathrm{ctr}}) = 0$),
   the very first append transitions `count` from `0` to `1` and pays an additional one-time
   `sstoreSet - sstoreReset` surcharge (`17,100` gas under standard EIP-2200/2929 constants),
   matching the one-time first-append initialization cost observed and excluded from steady-state
   statistics in Sections 5–6 (`main.tex:1281–1284`, `1310–1314`). Our formalization proves exact
   storage-gas invariance for all steady-state registries ($\sigma(k_{\mathrm{ctr}}) \neq 0$,
   `phdag_nominal_storage_gas_nonroot`, `phdag_nominal_storage_gas_root`,
   `phdag_storage_gas_invariant`, `phdag_eip2200_storage_gas_nonroot`,
   `phdag_eip2200_storage_gas_root`), establishes the exact $n = 0$ first-append formulas
   (`phdag_nominal_storage_gas_first_append_nonroot`,
   `phdag_nominal_storage_gas_first_append_root`, `phdag_eip2200_storage_gas_first_root`,
   witnessed at `17,100` gas in `phdag_nonvacuity_witness`), and proves Theorem 1's $O(1)$ bound
   (`phdag_gas_le_const`, `phdag_gas_costIsBigO_one`, `phdag_gas_isBigO_one`) unconditionally for
   all $n \ge 0$.
