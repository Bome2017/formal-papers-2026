# Simulation of Adjoints and Petz Recovery Maps for Unknown Quantum Channels (`arXiv:2602.05828`)

## Source & Attribution

- **Title**: *Simulation of Adjoints and Petz Recovery Maps for Unknown Quantum Channels*
- **Author(s)**: Chengkai Zhu, Ziao Tang, Guocheng Zhen, Yinan Li, Ge Bai, Xin Wang
- **Copyright**: Copyright © 2026 Chengkai Zhu, Ziao Tang, Guocheng Zhen, Yinan Li, Ge Bai, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05828v1 (`arXiv:2602.05828v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the results of Chengkai Zhu, Ziao Tang, Guocheng Zhen, Yinan Li, Ge Bai, and Xin Wang, *"Simulation of Adjoints and Petz Recovery Maps for Unknown Quantum Channels"* (`arXiv:2602.05828`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds on canonical matrix, density-matrix, trace-norm, partial-trace, and concentration-inequality foundations from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Papers.arxiv_2602_05828.Defs`**: Choi–Jamiołkowski isomorphism (`choiMatrix`, `ofChoiMatrix`, `choiEquiv`), complete positivity, trace preservation, Kraus representation, and symmetric/antisymmetric subspace projections.
- **`Papers.arxiv_2602_05828.Channels`**: Dual channel maps (`channelConj`, `channelAdjoint`, `channelTranspose`), Werner–Holevo channels (`wernerHolevoPlus`, `wernerHolevoMinus`), and 1-slot quantum/virtual combs (`IsQuantumComb1`, `IsVirtualComb1`, `baseNorm1`).
- **`Papers.arxiv_2602_05828.NoGo`**: Probabilistic teleportation transpose and the no-go theorem for completely positive simulation of complex conjugation and adjoints (**Theorem 1**).
- **`Papers.arxiv_2602_05828.CombDefs`** and **`Papers.arxiv_2602_05828.CombNorms`**: General `n`-slot quantum combs, virtual combs, and quantum testers, SDP strong duality via `geometric_hahn_banach_open`, **Lemma 2** (`‖C̃‖_blacklozenge = ‖C̃‖_Diamond`), attainment, and exact equivalence to the 1-slot base norm.
- **`Papers.arxiv_2602_05828.VirtualConjugation`**: Constructive virtual complex conjugation (**Theorem 3**), optimality of the base norm `d_A d_B - d_A + 1` (**Theorem 4**), and the 3-branch Werner–Holevo quasi-probability sampling protocol with Hoeffding concentration.
- **`Papers.arxiv_2602_05828.PetzRecovery`**: The Petz recovery map `P_{σ, N}`, CPTP and exact recovery properties, virtual-adjoint decomposition, approximate-channel error budget, post-selection probability bounds, multiplicative Chernoff lower tail, and overall query complexity.

## Main Results

| Source Item (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2602_05828.*`) | Summary |
|---|---|---|
| §3.1 Probabilistic transpose (`main.tex:268-272`) | `teleportTransposeOutput_eq`, `teleportTranspose_successProb`, `teleportTranspose_unital_successProb` | Postselected Bell-measurement teleportation realizes `(1 / (d_A d_B)) Nᵀ` (success probability `1 / (d_A d_B)` for unital channels). |
| **Theorem 1** (`thm:channel_conj_CPnogo`, `main.tex:277-279`) | `noGo_complexConjugation`, `noGo_complexConjugation_probabilistic` | For `d_A ≥ 1`, `d_B ≥ 2`, and any `n : ℕ`, no `n`-slot CP supermap implements `N^*` (even probabilistically). |
| §3.1 Adjoint no-go (`main.tex:283`) | `noGo_channelAdjoint`, `noGo_channelAdjoint_probabilistic` | For `d_A ≥ 1`, `d_B ≥ 2`, and any `n : ℕ`, no `n`-slot CP supermap implements `N†` (even probabilistically). |
| **Lemma 2** (App. A **Lemma 5**, `lemma:basenorm=diamondnorm`, `main.tex:322-324, 541-583`) | `combBaseNorm_eq_combDiamondNorm`, `combDiamondNorm_attained`, `baseNorm1_eq_combBaseNorm` | For every `n`-slot virtual comb `C̃`, its base norm equals its comb diamond norm (`‖C̃‖_blacklozenge = ‖C̃‖_Diamond`), attained by an `n`-slot quantum tester. |
| **Theorem 3** (`thm:conj_HPTP`, `main.tex:327-374`) | `exists_virtualComb_complexConjugation`, `virtualConjChoi_eq_wernerHolevo`, `applySupermap1_virtualConjChoi_of_isCPTP` | Explicit 1-slot virtual comb `virtualConjChoi` (decomposed into Werner–Holevo pre- and post-processing combs) implementing `N^*` for every CPTP channel `N`. |
| §3.2 Sampling protocol & Hoeffding bound (`main.tex:385-403`) | `conjEstimator_expectation`, `conjEstimator_hoeffding`, `conjEstimator_sample_complexity` | Unbiased 3-branch Werner–Holevo Monte Carlo estimator with Hoeffding bound `2 exp(-M ε² / (2 γ²))` and sample complexity `M ≥ 2 γ² log(2/δ) / ε²`. |
| **Theorem 4** (App. A **Theorem 6**, `thm:min_basenorm`, `main.tex:406-408, 589-746`) | `min_baseNorm_complexConjugation`, `baseNorm1_virtualConjChoi_eq`, `baseNorm1_ge_conjOverhead` | Minimum base norm over all 1-slot virtual combs universally implementing `N^*` is exactly `d_A d_B - d_A + 1`. |
| §3.3 Petz recovery map (`main.tex:415-431`) | `petzRecoveryMap`, `isCPTP_petzRecoveryMap`, `petzRecoveryMap_self`, `petzRecoveryMap_eq_virtual_transpose` | `P_{σ, N}` is CPTP when `N(σ) > 0`, satisfies `P_{σ, N}(N(σ)) = σ`, and decomposes into the 3 Werner–Holevo branches composed with postselected teleportation. |
| §3.3 Approximate-channel error budget (`main.tex:447-466`) | `petz_approx_error_bound`, `petz_approx_prob_bound` | Triangle + matrix Hölder bound `|Tr[O P(ω)] - ξ̂| ≤ ‖P(ω) - P^{ε/2}(ω)‖₁ + |Tr[O P^{ε/2}(ω)] - ξ̂|` and event-inclusion guarantee. |
| §3.3 Post-selection probabilities (`main.tex:472-488`) | `petzPostSelectProb_plus_plus_ge`, `petzPostSelectProb_minus_ge`, `petzAcceptLowerBound_le`, `petzPostSelectProb_unital` | Exact formulas and universal lower bounds `1 / (d_B (d_B + 1))` and `(1 - ζ_max) / (d_B (d_B - 1))`, specializing to `1 / d_B²` for unital channels. |
| §3.3 Chernoff bound & query complexity (`main.tex:489-503`) | `binomial_chernoff_lower`, `chernoff_quadratic_threshold`, `petz_sample_complexity` | Multiplicative Chernoff lower tail `exp(-β² M η / 2)`, quadratic sample threshold `M η ≥ n + log(2/δ) + √(log(2/δ)² + 2 n log(2/δ))`, and union-bound query complexity. |

## Formalization Notes

During formalization of `arXiv:2602.05828`, two boundary and dimension-index details in the source preprint were refined and accompanied by explicit Lean witnesses:

1. **Output-dimension hypothesis in Theorem 1 (`thm:channel_conj_CPnogo`, `main.tex:277-279`)**: The preprint states Theorem 1 for general finite dimensions without explicitly excluding `d_B = 1`. When `d_B = 1` (`Fin 1`), the unique CPTP channel `X ↦ Tr(X) · 1` is self-conjugate (`N^* = N`), so universal complex conjugation is realized deterministically by an `n`-slot CP supermap for every `n : ℕ`; this boundary case is verified in `Papers.arxiv_2602_05828.complexConjugation_realizable_card_eq_one`. The sharp general statement holds for all `d_A ≥ 1` and `d_B ≥ 2` (`Papers.arxiv_2602_05828.noGo_complexConjugation` and `Papers.arxiv_2602_05828.noGo_channelAdjoint`), matching the `d ≥ 2` hypothesis needed for the underlying state-transposition obstruction (`main.tex:281`).
2. **Post-selection probability denominator in §3.3 (`main.tex:474, 479-481, 487`)**: For branch `(x, y)` with `M_{x,y} = W_{d_B}^y ∘ N ∘ W_{d_A}^x`, unitality of `W_{d_A}^x` yields `M_{x,y}(I_A) = W_{d_B}^y(N(I_A)) = (d_A / (d_B + y)) (I_B + y N(I_A / d_A)ᵀ)`, so the post-selection probability `Tr[(M_{x,y}(I_A))ᵀ K] / (d_A d_B Tr(K))` has denominator `d_B + 1` (for `(+,+)`) and `d_B - 1` (for `(-,-)` and `(+,-)`), without an extra transpose on `N(I_A / d_A)`:
   - `p_suc(+,+) = Re Tr[(1 / (d_B + 1)) (I_B + N(I_A / d_A)) K] / (d_B Re Tr(K)) ≥ 1 / (d_B (d_B + 1))`,
   - `p_suc(x,-) = Re Tr[(1 / (d_B - 1)) (I_B - N(I_A / d_A)) K] / (d_B Re Tr(K)) ≥ (1 - ζ_max) / (d_B (d_B - 1))`.

   The source preprint prints `d_A ± 1` instead of `d_B ± 1` in `main.tex:474, 479-481, 487`. For `d_A = 2, d_B = 4`, the isometric channel `N(X) = V X V†` embedding `ℂ² → ℂ⁴` and the state `K = |2⟩⟨2|` satisfy `p_suc(+,+) = 1 / 20 < 1 / 12 = 1 / (d_B (d_A + 1))`, verified in `Papers.arxiv_2602_05828.petzPostSelectProb_counterexample_dA2_dB4`. When `N` is unital (`main.tex:503`), trace preservation enforces `d_A = d_B`, so both formulas coincide and give `p_suc = 1 / d_B²` identically (`Papers.arxiv_2602_05828.petzPostSelectProb_unital`).
