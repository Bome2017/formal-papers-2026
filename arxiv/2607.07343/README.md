# Latency-Aware Bid Acceptance under Operational Feasibility (`arXiv:2607.07343v1`)

Lean 4 formalization of the mathematical model, hindsight upper bounds, Lagrangian-per-truck
information relaxation, and parametric surrogate–rollout cascade theory from Aswin Chandrasekaran,
*Latency-Aware Bid Acceptance under Operational Feasibility: A Public Benchmark with Hindsight
Ceilings* (`arXiv:2607.07343v1`). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Latency-Aware Bid Acceptance under Operational Feasibility: A Public Benchmark with Hindsight Ceilings*
- **Author(s)**: Aswin Chandrasekaran
- **Copyright**: Copyright © 2026 Aswin Chandrasekaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07343 (`arXiv:2607.07343v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Formalized mathematical content**:
  - **Closed-loop MDP & operational feasibility (`Section 3`)**: truck state `(ℓ^(k)_t, τ^(k)_t, h^(k)_t, d^(k)_t)`, fleet state `F_t`, candidate load tender `ℓ_t`, deterministic operational feasibility and earliest-availability assignment map `Ψ` with 11/14/10 HOS rest insertions and appointment windows, single-step reward `r_t(s_t, a_t)`, terminal fleet value `Φ(F_T)`, daily price-premium window multiplier `μ(t)`, and closed-loop expected objective `V^π` and `V^⋆`.
  - **Feasibility-blind regret (`Section 4.1`, `Proposition 1`)**: pathwise and expected regret identity `V^{π'} - V^π = ρ · 𝔼_ξ[N(π, ξ)]` comparing a policy `π` to its feasibility-aware variant `π'`.
  - **Relaxed full-horizon upper bound (`Section 5.2`, `Proposition 2` & `Remark 1`)**: positive-profit operating bound, fractional truck-hour knapsack relaxation, terminal upper bound `Φ^{max}`, validity inequality `V^⋆ ≤ 𝔼_ξ[U^R(ξ)]`, and the four-component decomposition of `𝔼_ξ[U^R(ξ)] - V^⋆` into information gain, sequencing loss, integrality loss, and terminal optimism.
  - **Lagrangian-per-truck information relaxation (`Section 5.3`, `Proposition 3`)**: per-truck sub-MDP decomposition `L(λ) = ∑_t λ_t + ∑_k V^k_λ(u^(k)_0)`, weak duality `V^⋆ ≤ inf_{λ ≥ 0} L(λ)`, convexity of `L`, coercivity on `λ ≥ 0`, attainment of the infimum at some `λ⋆ ≥ 0`, subgradient characterization, and dominance over the positive-profit upper bound.
  - **Surrogate & cascade limit behaviour (`Section 6`, `Proposition 4`)**: positive definiteness and global optimality of ridge regression normal equations with unregularized bias, feasibility-guarded linear surrogate `π^S_θ`, parametric boundary/scarcity cascade `π^{β,κ}_θ`, almost-sure equivalence `π^{0,-1}_θ = π^S_θ` under atomlessness at `0` (and non-equivalence at `κ = 0` when origin markets can be empty), high-threshold convergence to `π^R` as `β → ∞` and exact equality for `κ ≥ K`, monotonicity and right/two-sided continuity of the rollout-call share `φ(β, κ)`, and monotonicity of expected decision latency `L(β, κ)`.
- **Excluded non-mathematical content**: empirical benchmark runs, Python CLI scripts, USDA/FAF data calibration tables, and experimental runtime/profit measurements (`Sections 7–8` and `Appendices A–B`).

## Module Map

- `Papers/arxiv_2607_07343.lean`: root umbrella importing all submodules.
- `Papers/arxiv_2607_07343/Formulation.lean`: MDP states, operational feasibility map `Ψ`, rewards (L1/L2/L3), closed-loop objectives, and Proposition 1 (`prop_l1_feasibility_blind_regret`).
- `Papers/arxiv_2607_07343/HindsightBounds.lean`: positive-profit and fractional truck-hour relaxations, Proposition 2 (`prop_bound_relaxed_validity`), and Remark 1 (`looseness_decomposition`).
- `Papers/arxiv_2607_07343/LagrangianRelaxation.lean`: per-truck sub-MDP schedules, Lagrangian dual function, Proposition 3 (`prop_lagrangian_weak_duality`, `prop_lagrangian_convex`, `prop_lagrangian_coercive`, `prop_lagrangian_exists_minimizer`), subgradient step, and tightness bound.
- `Papers/arxiv_2607_07343/SurrogateCascade.lean`: ridge regression normal equations, surrogate policy, cascade policy, and Proposition 4 (`cascade_eq_surrogate_ae_of_no_atom_zero`, `cascade_eventually_eq_rollout`, `rolloutShare_continuousAt_of_no_atom`, `expectedLatency_monotone_beta`, `expectedLatency_monotone_kappa`).
