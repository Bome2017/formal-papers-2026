# Asymptotic Signal Subspace Recovery in Softmax Attention Models (`arXiv:2606.22406v1`)

Lean 4 formalization of Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models* (`arXiv:2606.22406v1`), proving all definitions, lemmas, proposition, equilibrium characterization, convergence theorems, and attention partition filtering results **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with sharp Case-1 statement repairs and verified counterexamples documented in [Formalization Notes](#formalization-notes). All declarations live inside `namespace Papers.arxiv_2606_22406`.

## Source & Attribution

- **Title**: *Asymptotic Signal Subspace Recovery in Softmax Attention Models*
- **Author(s)**: Lan V. Truong
- **Copyright**: Copyright © 2026 Lan V. Truong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22406 (`arXiv:2606.22406v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes Sections 3–5 and Sections 7.1–7.9 of `AttentionLearningv6.tex`:
  - System model, softmax attention pooling, population objective $J_d$, spherical projected SGA iterates $q_k$, and equilibrium set $\Lambda$.
  - Landscape smoothness (Lemma 1, ), rotational reduction (Lemma 2, ), attention weight concentration (Lemma 3, ), and auxiliary derivative bound.
  - Explicit 1D reduced objective $\Psi_d(\rho)$, Gaussian Stein integration by parts, exact derivative decomposition, and sharp repaired monotonicity regimes for Lemma 4.
  - Gradient second-moment bound (Lemma 5, ), spherical Taylor expansion (Lemma 6, ), global Lipschitz drift and sphere-invariant ODE semiflow (Lemma 7, ), martingale convergence (Lemma 8, ), and remainder summability (Lemma 9, ).
  - Asymptotic pseudotrajectory tracking (Proposition 1, ), equilibrium set characterization and global convergence to $\{\xi_d, -\xi_d\}$ (repaired Theorem 1, ), and repaired attention partition filtering (Corollary 1, ) wired end-to-end to Theorem 1, plus a joint `d = 2` non-vacuity witness (`nonvacuous_sga_convergence_d2`).
  - Verified counterexamples for the two source discrepancies in `arXiv:2606.22406v1` (`ErrataCorollary1.lean`, `ErrataLemma4FiniteR.lean`, `ErrataLemma4Asymptotic.lean`).
- **Empirical section**: Section 6 (`AttentionLearningv6.tex:550-589`, Figures 1–3 `SoftmaxAttention1–3.png`) consists solely of numerical simulation plots and contains no mathematical claims.

## Module Map

Root export: [`Papers/arxiv_2606_22406.lean`](Papers/arxiv_2606_22406/).

1. [`Model.lean`](Papers/arxiv_2606_22406/Model.lean) — Token mixture `tokenVec`/`tokenMatrix`, partition indicators `IsPartitionIndicator`/`informativeSet`/`noiseSet`, isotropic Gaussian noise `IsStdGaussianVec`/`IsTokenNoise`, softmax attention weights `attentionWeight`, pooled output `pooledOutput`, population objective `populationObjective`, projected spherical SGA `sgaStep`/`sgaIterate`, equilibrium set `asymptoticEquilibriumSet`, and deterministic smoothness/gradient/isometry APIs.
2. [`Landscape.lean`](Papers/arxiv_2606_22406/Landscape.lean) — Gaussian moment and integrability bounds (`IsStdGaussianVec.integral_norm_pow_six`, `IsStdGaussianVec.hasLaw_inner`, `IsTokenNoise.integrable_maxTokenNorm_pow`) and Lemma 1 (`contDiff_populationObjective`, `hasGradientAt_populationObjective`, `exists_lipschitz_driftField_sphere`).
3. [`RotationalReduction.lean`](Papers/arxiv_2606_22406/RotationalReduction.lean) — Orthogonal invariance (`IsStdGaussianVec.map_linearIsometryEquiv`, `IsTokenNoise.map_linearIsometryEquiv`), Lemma 2 (`exists_smooth_reducedObjective`), and the spherical drift-derivative identity (`tangentProj_gradient_eq_deriv_smul_tangentProj`, `driftField_eq_deriv_reducedObjective_smul_tangentProj`).
4. [`AttentionConcentration.lean`](Papers/arxiv_2606_22406/AttentionConcentration.lean) — Lemma 3 (`attentionNormSq_le_partition_ratio`, `ae_attentionNormSq_isBigO`, `ae_attentionNormSq_isBigO_of_const_temp`, `prob_attentionNormSq_gt_le`, `integral_attentionNormSq_le`) and Auxiliary Lemma (`reducedAttentionNormSqMean`, `hasDerivAt_reducedAttentionNormSqMean`, `abs_deriv_reducedAttentionNormSqMean_le`, `tendsto_deriv_reducedAttentionNormSqMean_zero_of_partition`).
5. [`ReducedObjective.lean`](Papers/arxiv_2606_22406/ReducedObjective.lean) — Explicit 1D Gaussian reduced objective `reducedObjective1D` ($\Psi_d(\rho)$) built from `informativeMass1D` and `noiseWeightedSum1D`, with exact ambient equality `populationObjective_eq_reducedObjective1D`.
6. [`ReducedObjectiveDeriv.lean`](Papers/arxiv_2606_22406/ReducedObjectiveDeriv.lean) — Gaussian Stein integration by parts (`gaussian_stein_ibp`, `stdGaussianPi_stein_ibp`), eliminated representation `reducedObjective1D_eq_stein`, `C^∞` regularity (`contDiff_reducedObjective1D`), exact first derivative `deriv_reducedObjective1D_eq`, and partition remainder bound `deriv_reducedObjective1D_partition_bound`.
7. [`ReducedObjectiveMonotonicity.lean`](Papers/arxiv_2606_22406/ReducedObjectiveMonotonicity.lean) — Tight two-sided `min 1 (R / N)` bounds for `𝔼[α]` (`integral_informativeMass1D_le`, `integral_informativeMass1D_ge`), remainder decay `integral_informativeMass1D_mul_subNormSq_le`, deterministic limit `asymptoticReducedSlope`, and the four repaired regimes of Lemma 4 (`eventually_deriv_reducedObjective1D_pos_of_mul_lt_one`, `eventually_deriv_reducedObjective1D_pos_nonneg`, `eventually_deriv_reducedObjective1D_pos_proportional`, `eventually_deriv_reducedObjective1D_pos_of_ratio_atTop`).
8. [`StochasticBounds.lean`](Papers/arxiv_2606_22406/StochasticBounds.lean) — Lemma 5 (`IsTokenNoise.integral_norm_sq_empiricalGradient_le`), Lemma 6 (`sgaRemainder`, `sgaStep_eq_add_tangentProj_add_sgaRemainder`, `norm_sgaRemainder_le`), and Lemma 7 (`lipschitzWith_driftField_on_sphere`, radial cutoff `sphericalCutoffDrift`, sphere-invariant ODE semiflow `driftFlowSemiflow`, `driftFlowSemiflow_mem_sphere`).
9. [`MartingaleBounds.lean`](Papers/arxiv_2606_22406/MartingaleBounds.lean) — Lemma 8 (`sgaMartingaleDiff`, `isMartingaleDifference_sgaMartingaleDiff`, `memLp_and_integral_norm_sq_sgaMartingaleDiff_le`, `ae_tendsto_sgaMartingaleSum`, `ae_isKushnerClarkNoise_sgaMartingaleDiff`) and Lemma 9 (`ae_summable_norm_sgaRemainder`, `ae_isKushnerClarkNoise_inv_smul_sgaRemainder`).
10. [`ErrataLemma4Helpers.lean`](Papers/arxiv_2606_22406/ErrataLemma4Helpers.lean) — Finite-sample Gaussian exponential moment, Chebyshev, Markov, and `L^2` set-integral helpers supporting the finite-`R` counterexample.
11. [`ErrataLemma4FiniteR.lean`](Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean) — Finite-`R` counterexample `counterexample_lemma4_negative_deriv_at_neg_one` (`d = 1`, `R = 1`, `β = 2`, `θ = 2`, giving `deriv Ψ_1 (-1) < 0` for all sufficiently large `L`).
12. [`ErrataLemma4Asymptotic.lean`](Papers/arxiv_2606_22406/ErrataLemma4Asymptotic.lean) — Asymptotic counterexamples along `balancedPartition` (`R_m = N_m = m + 1`, `β = 2`, `θ = 2`): `counterexample_lemma4_asymptotic_reduced_deriv_neg` (`d ≥ 1`), `counterexample_lemma4_asymptotic_any_reduced_profile` (`d ≥ 2`), and spurious equilibria `counterexample_equilibriumSet_ne_pair` (`d ≥ 2`).
13. [`ErrataCorollary1.lean`](Papers/arxiv_2606_22406/ErrataCorollary1.lean) — Counterexample `counterexample_corollary_attention_partition` showing that at `qStar ∈ {ξ, -ξ}` as `R_m / N_m → ∞`, informative attention mass tends to `1` and noise attention mass tends to `0` (opposite to the swapped labels in Eqs. (47)–(48) of `arXiv:2606.22406v1`).
14. [`TrajectoryTracking.lean`](Papers/arxiv_2606_22406/TrajectoryTracking.lean) — Distributional invariance of the drift field (`driftField_eq_of_isTokenNoise`), Proposition 1 (`ae_isAsymptoticPseudotrajectory_sgaIterate`), adjacent step decay `ae_tendsto_norm_sgaIterate_sub_zero`, and `ω`-limit sphere containment `aptOmegaLimit_subset_sphere_of_norm_eq_one`.
15. [`Convergence.lean`](Papers/arxiv_2606_22406/Convergence.lean) — Equilibrium set characterization `asymptoticEquilibriumSet_eq_pair`, fixed-`L` convergence theorems (`ae_tendsto_infDist_sgaIterate_signalSubspace_of_deriv_pos`, `ae_exists_tendsto_sgaIterate_sign_ambiguous_of_deriv_pos`), and repaired Theorem 1 across the subcritical (`eventually_ae_*_signalSubspace` / `_sign_ambiguous`), proportional (`eventually_ae_*_of_proportional`), and super-proportional (`eventually_ae_*_of_ratio_atTop`) regimes.
16. [`PartitionFiltering.lean`](Papers/arxiv_2606_22406/PartitionFiltering.lean) — Repaired Corollary 1 (`corollary_attention_partition`), end-to-end Theorem 1 → Corollary 1 (`corollary_attention_partition_of_sgaIterate`), and explicit `d = 2` joint non-vacuity witness (`nonvacuous_sga_convergence_d2`).

## Repaired Statements & Discrepancy Summary

Two statement discrepancies in `arXiv:2606.22406v1` are formally documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes):

1. **Lemma 4 and Theorem 1**: Differentiating $\Psi_d(\rho)$ in the proof (`AttentionLearningv6.tex:1032-1062`) omits the derivative of the signal–noise cross-term $2 \theta_d \mathbb{E}[\alpha(q) \sum_i a_i \langle \xi_d, z_i \rangle]$, which contributes a signed term proportional to $\beta \theta_d \rho (1 - \alpha)$ to $\Psi_d'(\rho)$. For $\beta \theta_d$ sufficiently large relative to $R / (L - R)$, $\Psi_d'(-1) < 0$ can occur both at finite $R = 1$ and asymptotically with $R_m = N_m = m + 1 \to \infty$, producing spurious equilibria outside $\{\xi_d, -\xi_d\}$ on $S^{d-1}$ for $d \ge 2$. Repaired Lemma 4 and Theorem 1 hold under any of three sharp conditions: $\beta \theta < 1$, proportional scaling $R_m / N_m \to c$ with $\beta \theta < 1 + c \exp(-\beta \theta)$, or super-proportional scaling $R_m / N_m \to \infty$ (with arbitrary $\beta, \theta > 0$); additionally $\Psi_d'(\rho) > 0$ holds unconditionally on $\rho \in [0, 1]$ for all $\beta, \theta > 0$.
2. **Corollary 1**: Displayed equations (47)–(48) (`AttentionLearningv6.tex:504-510`) swap $\mathcal{I}$ and $\mathcal{N}_o$ relative to the prose and proof (`AttentionLearningv6.tex:522-546`); the formalization proves the intended limits ($\sum_{i \in \mathcal{I}} a_i \to 1$ and $\sum_{j \in \mathcal{N}_o} a_j \to 0$) in `corollary_attention_partition` and `corollary_attention_partition_of_sgaIterate`, which require no $\beta \theta < 1$ cap since $R_m / N_m \to \infty$.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_22406'
lake exe axioms --module 'Papers.arxiv_2606_22406'
```

## Formalization Notes

This note documents two mathematical discrepancies found while formalizing Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models* (`arXiv:2606.22406v1`, `AttentionLearningv6.tex`), together with Lean 4 counterexamples verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharp repaired statements.

---

### 1. Swapped Partition Indices in Corollary 1

- **Source location**: `AttentionLearningv6.tex:502-511` (Corollary 1, , Equations (47)–(48)); proof at `AttentionLearningv6.tex:522-546` ( at line 528 and  at line 537).
- **Statement in source**: Under the scaling $R \to \infty$, $L - R \to \infty$, and $R / (L - R) \to \infty$, Equations (47)–(48) (`AttentionLearningv6.tex:504-510`) state:
  $$\lim_{k \to \infty} \sum_{j \in \mathcal{I}} a_j(q_k, X) = 0 \quad \text{a.s.}, \qquad \lim_{k \to \infty} \sum_{i \in \mathcal{N}_o} a_i(q_k, X) = 1 \quad \text{a.s.}$$
- **Discrepancy**: The index sets $\mathcal{I}$ (informative tokens) and $\mathcal{N}_o$ (background noise tokens) are swapped in the displayed equations relative to both the surrounding prose ("total attention weight allocated to the background noise partition vanishes" / "concentrates within the informative token partition") and the proof (`AttentionLearningv6.tex:522-546`), which evaluates $\sum_{j \in \mathcal{N}_o} a_j(q_k, X) \to 0$ and $\sum_{i \in \mathcal{I}} a_i(q_k, X) \to 1$.
- **Lean 4 counterexample**: `Papers.arxiv_2606_22406.counterexample_corollary_attention_partition` in [`ErrataCorollary1.lean`](Papers/arxiv_2606_22406/ErrataCorollary1.lean) proves under standard Lean axioms that for every $d \in \mathbb{N}$, $\beta, \theta \in \mathbb{R}$, unit vector $\xi$ ($\|\xi\| = 1$), and $q^* \in \{\xi, -\xi\}$:
  1. For any fixed partition and query sequence $q_k \to q^*$, the attention masses converge to `informativeAttentionMass` and `noiseAttentionMass` at $q^*$;
  2. Along any partition sequence with $R_m, N_m \to \infty$ and $R_m / N_m \to \infty$, `informativeAttentionMass` converges in probability to `1` (not `0`) and `noiseAttentionMass` converges in probability to `0` (not `1`);
  3. Along $R_m = (m + 1)^3$, $N_m = (m + 1)^2$, the limits `1` on $\mathcal{I}$ and `0` on $\mathcal{N}_o$ hold almost surely.
- **Repaired formalization**: `Papers.arxiv_2606_22406.corollary_attention_partition` and end-to-end `Papers.arxiv_2606_22406.corollary_attention_partition_of_sgaIterate` in [`PartitionFiltering.lean`](Papers/arxiv_2606_22406/PartitionFiltering.lean) prove the intended limits ($\mathcal{I} \to 1$, $\mathcal{N}_o \to 0$) wired to Theorem 1.

---

### 2. Omitted Signal–Noise Cross-Term and Unrestricted Monotonicity in Lemma 4 and Theorem 1

- **Source locations**:
  - Lemma 4: `AttentionLearningv6.tex:238-240`; proof at `AttentionLearningv6.tex:1025-1075` (especially Equation (135)  at lines 1032–1033, line 1034, and Equations (142)–(143)  at lines 1060–1062).
  - Downstream Theorem 1: `AttentionLearningv6.tex:375-384`; equilibrium characterization at `AttentionLearningv6.tex:421-472` (Equation (44), $\Lambda = \{\xi_d, -\xi_d\}$).
- **Statement in source**: Lemma 4 asserts that as $R \to \infty$, $L - R \to \infty$, $\beta = O(1)$, and $\theta_d = O(1)$, the reduced objective $\Psi_d(\rho) = J_d(\rho \xi_d)$ satisfies $\Psi_d'(\rho) > 0$ for all $\rho \in [-1, 1]$ without restricting the product $\beta \theta_d$ or the relative scaling $R / (L - R)$. Theorem 1 invokes Lemma 4 at `AttentionLearningv6.tex:429-472` to conclude $\Lambda = \{\xi_d, -\xi_d\}$ and almost sure convergence to $\{\xi_d, -\xi_d\}$ for all $\beta = O(1)$, $\theta_d = O(1)$.
- **Origin of discrepancy**: In expanding $\Psi_d(\rho)$ at `AttentionLearningv6.tex:1032-1033`,
  $$\Psi_d(\rho) = \theta_d^2 \mathbb{E}[\alpha(q)^2] + 2 \theta_d \mathbb{E}\!\left[\alpha(q) \sum_{i=1}^L a_i \langle \xi_d, z_i \rangle\right] + \mathbb{E}\!\left[\sum_{i,j=1}^L a_i a_j \langle z_i, z_j \rangle\right],$$
  line 1034 simplifies all cross-terms away and Equations (142)–(143) (, lines 1060–1062) retain only $\frac{\partial}{\partial \rho}(\theta_d^2 \mathbb{E}[\alpha^2] + \mathbb{E}[S_L])$. Because $a_i(q, X)$ depends on the Gaussian projections $G_i = \langle q, z_i \rangle$ (whose correlation with $\langle \xi_d, z_i \rangle$ equals $\rho$), Gaussian Stein integration by parts (`reducedObjective1D_eq_stein` and `deriv_reducedObjective1D_partition_bound` in [`ReducedObjectiveDeriv.lean`](Papers/arxiv_2606_22406/ReducedObjectiveDeriv.lean)) reveals that the exact leading term of $\Psi_d'(\rho)$ is
  $$2 \beta \theta_d \,\mathbb{E}\!\left[\alpha \bigl(1 + \theta_d^2 \alpha (1 - \alpha) + \beta \theta_d \rho (1 - \alpha)\bigr)\right] + O\!\left(\frac{1}{\sqrt{R}} + \frac{1}{\sqrt{L - R}}\right)\min\!\left(1, \frac{R}{L - R}\right).$$
  The term $\beta \theta_d \rho (1 - \alpha)$ arising from the omitted signal–noise cross-term is negative whenever $\rho < 0$ and $\alpha < 1$, and can reverse the sign of $\Psi_d'(\rho)$ near $\rho = -1$ when $\beta \theta_d$ exceeds $1 + (R / (L - R)) \exp(-\beta \theta_d)$.
- **Lean 4 counterexamples (all under standard Lean axioms)**:
  1. **Finite-$R$ counterexample** (`Papers.arxiv_2606_22406.counterexample_lemma4_negative_deriv_at_neg_one` in [`ErrataLemma4FiniteR.lean`](Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean)): For $d = 1$, $R = 1$, $\beta = 2$, $\theta = 2$, and any unit signal $\xi$, for all sufficiently large token counts $L$ we have $\Psi_1'(-1) < 0$ (converging to $-8 < 0$ as $L \to \infty$).
  2. **Asymptotic counterexample with $R_m \to \infty$ and $N_m \to \infty$** (in [`ErrataLemma4Asymptotic.lean`](Papers/arxiv_2606_22406/ErrataLemma4Asymptotic.lean), using `balancedPartition` with $R_m = N_m = m + 1$, $\beta = 2$, $\theta = 2$):
     - `counterexample_lemma4_asymptotic_reduced_deriv_neg`: for every dimension $d \ge 1$ and all sufficiently large $m$, `deriv (reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2) (-1) < 0` (tending to $8 \alpha_* (1 - 4 (1 - \alpha_*)^2) < 0$ with $\alpha_* = e^{-4} / (1 + e^{-4})$).
     - `counterexample_lemma4_asymptotic_any_reduced_profile`: for every $d \ge 2$ and any smooth 1D profile $\Psi$ representing $J_d$ on $[-1, 1]$, for all sufficiently large $m$, `derivWithin Ψ (Set.Icc (-1) 1) (-1) < 0` and $\Psi'$ vanishes at an interior point $\rho_0 \in (-1, 0)$.
     - `counterexample_equilibriumSet_ne_pair`: for every $d \ge 2$ and all sufficiently large $m$, the equilibrium set $\Lambda = \text{asymptoticEquilibriumSet}$ contains a point $q_0 \notin \{\xi, -\xi\}$, showing that Equation (44) (`AttentionLearningv6.tex:471`) requires the additional temperature/scaling hypotheses.
- **Sharp repaired formalization**:
  - **Repaired Lemma 4** in [`ReducedObjectiveMonotonicity.lean`](Papers/arxiv_2606_22406/ReducedObjectiveMonotonicity.lean) proves `0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ` eventually under any of:
    1. *Subcritical coupling* (`eventually_deriv_reducedObjective1D_pos_of_mul_lt_one`): $\beta \theta < 1$, $R_n \to \infty$, $N_n \to \infty$, all $\rho \in [-1, 1]$;
    2. *Nonnegative hemisphere* (`eventually_deriv_reducedObjective1D_pos_nonneg`): arbitrary $\beta, \theta > 0$, $R_n \to \infty$, $N_n \to \infty$, all $\rho \in [0, 1]$;
    3. *Proportional regime* (`eventually_deriv_reducedObjective1D_pos_proportional`): $R_n / N_n \to c > 0$ with sharp threshold $\beta \theta < 1 + c \exp(-\beta \theta)$, all $\rho \in [-1, 1]$;
    4. *Super-proportional regime* (`eventually_deriv_reducedObjective1D_pos_of_ratio_atTop`): arbitrary $\beta, \theta > 0$ when $R_n / N_n \to \infty$, all $\rho \in [-1, 1]$.
  - **Repaired Theorem 1** in [`Convergence.lean`](Papers/arxiv_2606_22406/Convergence.lean) establishes $\Lambda = \{\xi, -\xi\}$ (`asymptoticEquilibriumSet_eq_pair`) and almost sure convergence to $\{\xi, -\xi\}$ whenever $\Psi_d' > 0$ on $[-1, 1]$ (`ae_tendsto_infDist_sgaIterate_signalSubspace_of_deriv_pos`, `ae_exists_tendsto_sgaIterate_sign_ambiguous_of_deriv_pos`), specialized to all three full-$[-1, 1]$ regimes (`eventually_ae_*_signalSubspace`, `eventually_ae_*_of_proportional`, `eventually_ae_*_of_ratio_atTop`). Note that Corollary 1's scaling $R_m / N_m \to \infty$ puts the system in the third regime, where Theorem 1 holds unconditionally for arbitrary fixed $\beta, \theta > 0$ (`PartitionFiltering.lean`).
