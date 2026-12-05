# SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in PPVC Module Factories

Lean 4 formalization of the mathematical model, constructive rollout dynamics, admissible
lower-bound theory, feature-normalization and pooling-set invariance theorems, and reactive
rescheduling stability metrics of **`arXiv:2607.11725v1`**.

## Source & Attribution

- **Title**: *SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in PPVC Module Factories* (compiled article title: *Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in PPVC Module Factories*)
- **Author(s)**: Ziheng Zhang, Dhivya Dharshini Kannan, Wei Zhang
- **Copyright**: Copyright © 2026 Ziheng Zhang, Dhivya Dharshini Kannan, Wei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11725 (`arXiv:2607.11725v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructive algorithms, propositions, and analytical arguments in
Sections III, IV, and VI-F of `arXiv:2607.11725v1` (including Figure 1 and Algorithm 1) are
formalized inside `namespace Papers.arxiv_2607_11725` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms and zero
assumed open conjectures. Empirical PPVC benchmark generation presets, CP-SAT runtime statistics,
and multi-seed PPO training tables in Sections V and VI-A through VI-E are experimental evaluations
rather than mathematical theorems and are outside formalization scope.

## Section-to-Module Mapping

| Paper Location (`arXiv:2607.11725v1`) | Mathematical Content | Lean 4 Module & Key Declarations |
|:--- |:--- |:--- |
| Section III-A, Equations (1)–(2) | FJSP-TL formulation (`O_{i,j}`, eligible stations `\mathcal{M}_{i,j}`, finish-start lag precedence `s_{i,j+1} ≥ c_{i,j} + ℓ_{i,j}`, job-blocking machine-free station capacity `[s_{i,j}, c_{i,j})`), reduction to classical FJSP at `ℓ ≡ 0`, and comparison with inflated processing times `p + ℓ` | `Papers/arxiv-2607.11725/Basic.lean`: `FJSPInstance`, `Schedule`, `Schedule.SatisfiesLagPrecedence`, `Schedule.SatisfiesMachineCapacity`, `Schedule.IsFeasible`, `Schedule.IsInflatedFeasible.isFeasible`, `Schedule.isInflatedFeasible_iff_isFeasible_of_lag_zero` |
| Section III-A, Figure 1 (`figures/fig_gantt_semantics.tex`) | Two-module, two-station Gantt separation proving strict station-side (`6 < 9`) and factory-wide (`8 < 9`) makespan inflation under `p + ℓ` versus FJSP-TL | `Papers/arxiv-2607.11725/Basic.lean`: `ganttInstance`, `ganttInflatedSchedule`, `ganttJobBlockingSchedule`, `ganttJobBlockingSchedule_strict_saving` |
| Section IV-A/B & Algorithm 1 (`sections/alg_rollout.tex`), Equation (4) | Lag-aware constructive rollout state (`ρ_i ← c_{i,j} + ℓ_{i,j}`, `free_k ← c_{i,j}`), step-by-step feasibility invariant, and frozen-assignment right-shift repair | `Papers/arxiv-2607.11725/Basic.lean`: `RolloutState`, `RolloutState.step`, `RolloutState.Invariant.step`, `RolloutState.isFeasible_of_complete`, `executeDispatchTrace`, `rightShiftRepair`, `isFeasible_rightShiftRepair` |
| Section III-B, Equation (3) & Proposition 1 | Recursive lag-augmented completion-time lower bound `\hat{c}_{i,j}`, aggregate bound `\hat{C}_{\max}`, admissibility `\hat{C}_{\max} ≤ C_{\max}` on every feasible completion, terminal tightness `\hat{C}_{\max} = C_{\max}`, dominance over the lag-free bound `\hat{C}^{\mathrm{free}}_{\max} ≤ \hat{C}_{\max}`, and strict tightening `5 < 8` on `ganttInstance` | `Papers/arxiv-2607.11725/LowerBound.lean`: `PartialSchedule`, `PartialSchedule.IsCompletionAt`, `PartialSchedule.isCompletionAt_ofRolloutState_trace`, `PartialSchedule.opLowerBound`, `PartialSchedule.makespanLowerBound`, `PartialSchedule.makespanLowerBound_le_makespan`, `PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete`, `PartialSchedule.lagFreeMakespanLowerBound_le_makespanLowerBound`, `ganttInstance_lagFree_strictly_looser` |
| Section IV-A/B | Telescoping dense PPO reward `r_t = \hat{C}_{\max}(s_t) - \hat{C}_{\max}(s_{t+1})` with undiscounted (`γ = 1`) return `\hat{C}_{\max}(s_0) - C_{\max}`, and zero-preserving positive scale equivariance | `Papers/arxiv-2607.11725/LowerBound.lean`: `stepReward`, `sum_stepReward_eq_sub_makespan`, `PartialSchedule.makespanLowerBound_scale` |
| Section IV-C, Equations (5)–(6) | Static (`\eta^{\mathrm{lag}}`) and clipped remaining in-flight (`\eta^{\mathrm{rem}}`) lag channels, per-channel `z`-normalization via `NeuralNetwork.layerNorm`, and exact channel-append invariance | `Papers/arxiv-2607.11725/PoolingInvariance.lean`: `clipLag`, `staticLagChannel`, `remLagChannel`, `remLagChannel_bounds`, `channelZNorm`, `channelZNorm_append_left` |
| Section IV-D & Proposition 2 | Node-liveness gate `\lambda_u = \mathbf{1}[\mathrm{row}_u \neq \mathbf{0}]`, nonzero-averaging pool, pre-attention and post-attention pooling-set invariance across stacks of canonical `NeuralNetwork.MultiHeadAttention` blocks, and failure witness without gating | `Papers/arxiv-2607.11725/PoolingInvariance.lean`: `livenessIndicator`, `nonzeroPoolSet`, `nonzeroPool`, `concatGatedEmbedding`, `nonzeroPoolSet_concatGatedEmbedding`, `LocalAttentionLayer.evalStack_eq_zero_of_isolated`, `pooling_set_invariance_post_attention`, `unmasked_embedding_breaks_pooling_invariance`, `exists_nontrivial_post_attention_pooling_witness` |
| Section VI-F & Table VIII | Schedule nervousness (`IsOperationChanged`, `scheduleNervousness`), stability-aware objective `C_{\max} + w \cdot \mathrm{nervousness}`, and zero machine reassignments under right-shift repair | `Papers/arxiv-2607.11725/PoolingInvariance.lean`: `IsOperationChanged`, `scheduleNervousness`, `machineReassignmentCount`, `stabilityObjective`, `machineReassignmentCount_rightShiftRepair_eq_zero` |

## Formalization Notes

The Lean 4 formalization preserves the mathematical statements and intent of `arXiv:2607.11725v1`
while making explicit two conventions from the informal proofs in the formal signatures:

1. **Proposition 1 — Residual decision-clock convention (`LowerBound.lean`)**:
   In Section III-B (Equation (3)) and Section IV-A, the recursive lower bound is evaluated at a
   decision instant `t ≥ 0` (`PartialSchedule.decisionTime`), at which unscheduled operations
   cannot start earlier than `t`. To make this convention explicit for arbitrary partial states,
   `PartialSchedule.IsCompletionAt` requires `ps.decisionTime ≤ sched.startTime i j` on all
   unscheduled operations (`ps.isScheduled i j = false`), and `PartialSchedule.opLowerBoundAux`
   propagates `max (·) ps.decisionTime` (using `max 0 ps.decisionTime + minProcTime` for the
   0-indexed initial operation, matching the paper's 1-indexed convention `\hat{c}_{i,0} = \ell_{i,0} = 0`).
   Under this explicit convention, both admissibility (`PartialSchedule.makespanLowerBound_le_makespan`)
   and terminal tightness (`PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete`) hold
   unconditionally.

2. **Proposition 2 — Post-attention zero-preservation and live-node non-vanishing (`PoolingInvariance.lean`)**:
   Before attention, liveness-gated pooling-set invariance (`nonzeroPoolSet_concatGatedEmbedding`)
   holds unconditionally for all feature matrices `X` and embedding tables `E`. For the
   post-attention extension (`pooling_set_invariance_post_attention`) across stacks `layersBase` and
   `layersAug` of `LocalAttentionLayer` blocks (combining `NeuralNetwork.MultiHeadAttention`,
   residual connections, and coordinatewise feed-forward MLP layers `Y_u + ff2(act(ff1(Y_u)))`),
   two architectural hypotheses left implicit in the paper's proof sketch are stated explicitly:
   - *Zero-bias and zero-activation preservation (`LocalAttentionLayer.PreservesZero`)*: each
     layer block is assumed to have zero biases on the attention value and output projections
     (`IsLinearValueOutputMHA`: `(attn.heads k).wv.bias = 0` and `attn.wo.bias = 0`, while query
     and key projections `wq` and `wk` may carry arbitrary weights and biases), zero biases on
     `ff1` and `ff2` (`IsZeroBiasAffine`), and a zero-preserving activation (`act 0 = 0`,
     satisfied by ReLU, LeakyReLU, ELU, tanh, etc.). Combined with neighborhood-mask isolation on
     deleted nodes (`IsolatesDeleted deleted allowed`),
     `LocalAttentionLayer.evalStack_eq_zero_of_isolated` ensures that deleted zero rows remain
     identically `0` across arbitrary layer stacks, giving
     `∀ u ∈ deleted, outBase u = 0 ∧ outAug u = 0` as well as
     `Disjoint (nonzeroPoolSet outBase) deleted` and `Disjoint (nonzeroPoolSet outAug) deleted`
     unconditionally. Without `PreservesZero`, nonzero biases or `act 0 ≠ 0` can map an isolated
     deleted zero row to a nonzero post-attention vector.
   - *Live-node post-attention non-vanishing (`∀ u ∉ deleted, outBase u ≠ 0 ∧ outAug u ≠ 0`)*: the
     final clause of `pooling_set_invariance_post_attention` derives exact post-attention pooling-set
     equality (`nonzeroPoolSet outAug = Finset.univ \ deleted`,
     `nonzeroPoolSet outBase = Finset.univ \ deleted`, and
     `nonzeroPoolSet outAug = nonzeroPoolSet outBase`) under the explicit hypothesis that
     non-deleted (live) nodes retain nonzero post-attention activations in both networks, ruling out
     coincidental exact cancellation to `0` on a live node after residual or feed-forward updates.
     Non-vacuity with nontrivial weights and ReLU activation is established constructively in
     `exists_nontrivial_post_attention_pooling_witness`, and the necessity of liveness gating is
     proved in `unmasked_embedding_breaks_pooling_invariance`.
