# The Cross-Domain State Preservation Functor (`arXiv:2604.03844`)

## Source & Attribution

- **Title**: *The Cross-Domain State Preservation Functor: A Mechanized Theory of Regulatory State Synchronization in Isabelle/HOL*
- **Author(s)**: Jinwook Kim
- **Copyright**: Copyright © 2026 Jinwook Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03844 (`arXiv:2604.03844`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms of Jinwook Kim's paper *The Cross-Domain State Preservation Functor: A Mechanized Theory of Regulatory State Synchronization in Isabelle/HOL* (compiled TeX title in `main.tex`: *Safety and Liveness of Cross-Domain State Preservation under Byzantine Faults: A Mechanized Proof in Isabelle/HOL*, `arXiv:2604.03844`).

The formalization mirrors the four-module dependency DAG of Figure 6 (`main.tex:1259-1281`), keeping `PriorityResolution` independent of `RegulatoryInstance` and joining both in `DQuencerInstance`. All declarations live in `namespace Papers.arxiv_2604_03844` and reuse canonical upstream carriers from `Mathlib` (`Set.Finite`, `Set.ncard`, `Finset.exists_max_image`, `Prod.Lex`, `OrderDual`) and `Cslib` (`Cslib.LTS`, `Cslib.LTS.Deterministic`, `Cslib.LTS.MTr`).

## Module Structure

- `Papers/arxiv_2604_03844.lean`: umbrella re-export module (`Papers.arxiv_2604_03844`).
- `Papers/arxiv_2604_03844/StatePreservation.lean`: generic safety locale hierarchy (`StateMachine`, `StatePreservation`, `SymmetricStatePreservation`, `MultiDomainPreservation`), deterministic `Cslib.LTS` bridge, sequential and failure preservation, roundtrip injectivity, cross-domain consistency, per-asset isolation, and non-degenerate witnesses.
- `Papers/arxiv_2604_03844/RegulatoryInstance.lean`: the 5-state, 7-action regulatory state transition model (`RegState`, `RegAction`, `regTransition`), Properties I1/I2, no self-loops, progress from non-terminal states, design exclusions (`SEIZED → FROZEN`, `FROZEN → RESTRICTED`), `GlobalState`, `validState`, atomic `sync`, `regulatory_homomorphism`, `valid_state_preservation`, `regMultiDomainPreservation`, and a 3-chain/2-asset non-vacuity witness.
- `Papers/arxiv_2604_03844/PriorityResolution.lean`: domain-independent liveness locales (`PrioritySystem`, `DeadlockFreeLocking`, `FairLeaderSystem`), unique maximum existence and deterministic selection, bounded lock expiration, starvation bound, eventual completion (both existential and quantitatively bounded), and non-degenerate witnesses.
- `Papers/arxiv_2604_03844/DQuencerInstance.lean`: jurisdictional `AuthorityLevel`, injective `actionSeverity`, lexicographic `PriorityKey` (`ℕ ×ₗ ℕᵒᵈ ×ₗ ℕ ×ₗ ℕᵒᵈ` with order-equivalence to bounded `ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ`), `DQuencerSystem` ($n \ge 3f + 1$), `honest_majority`, `bft_quorum_intersection`, `DQuencerLiveness`, `combined_safety_liveness`, `dquencer_full_guarantee`, and a 20-node/6-Byzantine witness matching Table 3 (`main.tex:1039`).

## Correspondence with Compiled Source (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2604_03844.*`) | Notes |
| :--- | :--- | :--- |
| `global_state`, `asset_state`, `valid_state` (`L197-211`) | `GlobalState`, `AssetState`, `validState` | Universe-polymorphic in chain, asset, and owner types |
| `reg_state`, `reg_action`, `reg_transition` (`L254-347`) | `RegState`, `RegAction`, `regTransition`, `valid_transition_count` | Exact 5×7 matrix (12 valid, 23 `none`) |
| Property I1 `confiscated_terminal` (`L367-375`) | `confiscated_terminal` | Exact match |
| Property I2 `confiscate_universal` (`L377-385`) | `confiscate_universal` | Exact match |
| Property `no_self_loops` (`L387-395`) | `no_self_loops` | Exact match |
| `non_terminal_has_action` (`L397`) | `non_terminal_has_action` | Exact match |
| `state_machine`, `apply_actions`, `terminal_absorbing` (`L444-461`) | `StateMachine`, `StateMachine.applyActions`, `StateMachine.applyActions_terminal_absorbing` | Bridged to `Cslib.LTS` via `StateMachine.toLTS` |
| `state_preservation`, Theorem 4.1 `sequential_preservation` (`L468-498`) | `StatePreservation`, `StatePreservation.sequential_preservation` | Exact match |
| `sequential_preservation_none` (`L431, 500`) | `StatePreservation.sequential_preservation_none` | Exact match |
| `symmetric_state_preservation`, `state_map_injective` (`L507-522`) | `SymmetricStatePreservation`, `SymmetricStatePreservation.stateMap_injective` | Exact match |
| `multi_domain_preservation`, Theorem 4.2 `cross_domain_consistency` (`L529-558`) | `MultiDomainPreservation`, `MultiDomainPreservation.cross_domain_consistency` | Strictly generalizes by discharging redundant `source ∈ domains` (via `syncAll_source_mem`) |
| Theorem 4.3 `sync_isolation` (`L560-571`) | `MultiDomainPreservation.sync_isolation` | Exact match |
| `reg_sm`, `sync` (`L582-609`) | `regStateMachine`, `sync` | Exact lock--validate--update--unlock workflow |
| Theorem 4.4 `regulatory_homomorphism` (`L648-661`) | `regulatory_homomorphism` | Strictly generalizes by discharging redundant `validState gs` and `assetExists gs source aid` |
| Theorem 4.5 `valid_state_preservation` (`L667-680`) | `valid_state_preservation` | Strictly generalizes by discharging hypotheses implied by `sync = some gs'` and unneeded finiteness |
| `reg_multi_domain_instantiation` (`L687-692`) | `regMultiDomainPreservation` | Constructs `MultiDomainPreservation` for any finite domain set and valid state |
| `priority_system`, Theorem 5.1 `highest_priority_exists` (`L772-790`) | `PrioritySystem`, `PrioritySystem.highest_priority_exists` | Exact match |
| `select_highest_deterministic` (`L792, 1248`) | `PrioritySystem.select_highest_deterministic` | Exact match |
| `deadlock_free_locking`, Theorem 5.2 `deadlock_freedom` (`L799-821`) | `DeadlockFreeLocking`, `DeadlockFreeLocking.deadlock_freedom` | Strengthened to record `currentTime < t' ≤ lockTime + timeout` |
| `fair_leader_system`, Theorem 5.3 `starvation_bound` (`L830-862`) | `FairLeaderSystem`, `FairLeaderSystem.starvation_bound` | Exact match |
| Theorem 5.4 `eventual_completion` (`L866-876`) | `FairLeaderSystem.eventual_completion`, `FairLeaderSystem.eventual_completion_bounded` | Exact match plus explicit epoch bound `pending epoch * fairnessBound` |
| `authority_level`, `priority_key`, `priority_key_injectivity` (`L887-898`) | `AuthorityLevel`, `PriorityKey`, `msgPriority`, `priority_key_injectivity` | Uses `ℕ ×ₗ ℕᵒᵈ ×ₗ ℕ ×ₗ ℕᵒᵈ` for global injectivity; `natMsgPriority_lt_iff_msgPriority_lt` bridges to bounded `ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ` |
| `dquencer_system`, `honest_majority`, `dq_locking` (`L902-929`) | `DQuencerSystem`, `DQuencerSystem.honest_majority`, `DQuencerSystem.toDeadlockFreeLocking` | Exact match plus `bft_quorum_intersection` |
| `dquencer_liveness` (`L931`) | `DQuencerLiveness`, `DQuencerLiveness.toFairLeaderSystem` | Instantiates `FairLeaderSystem` for BFT leader schedules |
| `combined_safety_liveness` (`L997-1009`) | `combined_safety_liveness`, `combined_safety_liveness_full`, `DQuencerLiveness.dquencer_full_guarantee` | Strictly generalizes by discharging redundant `assetExists`, `¬ isLocked` (from `validState`), and finiteness |
