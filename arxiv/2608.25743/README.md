# Learning of Deep Neural Network Regression Estimates Using Gradient Descent with Pruning

- **Authors:** Michael Kohler, Adam Krzyżak, Vincent Molinero Römer
- **Source:** `arXiv:2608.25743v1` (August 26, 2026) — [https://arxiv.org/abs/2608.25743](https://arxiv.org/abs/2608.25743)
- **Source file:** `neurogradprun6.tex` (lines 1–5846, `\end{document}` at line 5845)
- **License:** CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/))

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of all mathematical definitions, algorithms, auxiliary lemmas, cited statistical/approximation prerequisites, and main convergence-rate theorems from Kohler, Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`), proved directly under standard Lean axioms without any external megatheorems.

In particular, the formalization proves from first principles:
1. **Randomly pruned deep logistic networks and Algorithm 2:** Feedforward logistic-sigmoid networks (`evalLayerNet`, `evalNet`, bridged to `PaperLib.NumericalAnalysis.NeuralNetwork.ANN` via `toANN`), orthogonal pruning projections (`pruneProj`), empirical $L^2$ risk (`prunedEmpiricalRisk`), Armijo backtracking line search (`innerBacktrack`, `alg2StepSize`, `alg2StopTime`), and truncated estimator (`truncatedEstimate`).
2. **Neural network approximation:** Vandermonde logistic-sigmoid polynomial gadgets (`SigmoidGadgets.lean`), multivariate Taylor approximation on cubes (`SubnetworkApprox.lean`, proving Kohler 2026 Theorem 3 from scratch), sequential coordinate-wise tree probing and measurable weight extraction (`SequentialProbing.lean`, `NodeDataLaw.lean`, `TargetTree.lean`, `TreeProbing.lean`), and random initialization + pruning approximation bounds (`RandomInitApprox.lean`).
3. **Covering numbers and empirical process generalization:** Empirical $L_p$/$L_1$ covering numbers and Pollard pseudo-dimension bounds (`CoveringTheory.lean`, proving Györfi et al. 2002 Theorems 9.4, 9.5, and 11.4 from scratch), piecewise-polynomial Taylor approximation of pruned deep sigmoid networks (`CoveringNumbers.lean`), and covering-number bounds on approximate $d^*$-dimensional Lipschitz manifolds (`le14`, `le15`).
4. **Gradient descent optimization:** Exact pruned gradients (`PrunedDerivatives.lean`), linear Taylor surrogates and variable-stepsize Armijo convergence (`Optimization.lean`), uniform path bounds along Algorithm 2, Step 7 empirical risk bounds, and polynomial step-count bounds (`OptimizationSteps.lean`).
5. **Risk decomposition and main convergence rates (, , `Remark 1`):** Five-term $L^2$ error decomposition (`RiskDecomposition.lean`, `RiskBounds.lean`), symmetrization/concentration bounds (`ExcessRiskConcentration.lean`, `ExcessRiskBounds.lean`), minimax convergence rate $O((\log n)^{4dL+3} n^{-2p/(2p+d)})$ on $[-α, α]^d$ (`th3`), dimension-reduced convergence rate $O((\log n)^{4d^*L+d+3} n^{-2p/(2p+d^*)})$ on approximate $d^*$-dimensional Lipschitz manifolds (`th4`), polynomial width and step-count bounds (`remark1_poly_neurons_and_steps`), and unconditional non-degenerate joint witnesses (`th3_nonDegenerate_witness`, `th4_nonDegenerate_witness` in `MainResults.lean`, `nonDegenerateRegressionWitness` in `RegressionWitnesses.lean`).

## Module Architecture (`namespace Papers.arxiv_2608_25743`)

- `Papers/arxiv_2608_25743.lean`: Root umbrella importing all 26 submodules.
- `Defs.lean`: Core definitions (`trunc`, `IsPSmooth`, `WeightVec`, `evalNet`, `toANN`, `PruneMask`, `pruneProj`, `prunedEmpiricalRisk`, `alg2StepSize`, `gdIterate`, `alg2StopTime`, `truncatedEstimate`, `IsUniformWeightInit`, `IsUniformPruneLaw`, `IsRegressionSetting`, `IsLipschitzManifold`, `deltaNeighborhood`).
- `CoveringTheory.lean`: Empirical $L_p$ covering numbers, Pollard pseudo-dimension (`hasPseudoDimLe_truncClass_submodule`), and Haussler/Pollard $L_1$ covering bound (Györfi et al. 2002 Thms 9.4–9.5).
- `CoveringNumbers.lean`: Higher-order Fréchet bounds for sigmoid networks, piecewise-polynomial approximation (`le4`), manifold partition bound (`le14`), and sparse manifold covering bound (`le15`).
- `CoveringErrata.lean`: Compact 1-manifold `squareBoundary ⊂ ℝ²` and standard-Lean-axioms disproof `le15_unpruned_disproof`.
- `PrunedDerivatives.lean`: Smoothness and exact coordinate gradients of pruned networks (`hasGradientAt_prunedEvalNet`).
- `Optimization.lean`: Linear Taylor surrogate optimization (`le12_norm_sub_le`, `le13_path_length_le`, `le11_optimization_error_le`) and active-weight gradient Lipschitz/norm bounds (`le6`, `le7`, `le9`).
- `SigmoidGadgets.lean`: Vandermonde logistic-sigmoid gadgets (`le3`), 1D partition of unity, and multivariate Taylor remainder bounds.
- `ShallowKernel.lean`, `SigmoidDeconv.lean`, `ShallowApprox1D.lean`, `ShallowApprox2D.lean`: Bandlimited smooth kernels, periodic trapezoidal quadrature, 1D logistic-sigmoid Fourier deconvolution, and shallow (`L = 1`, `q + d = 2`) approximation (`le1_shallow_dim1`, `le1_shallow_dim2`, `le1_shallow_boundary`).
- `SubnetworkApprox.lean`: Deterministic sigmoid subnetwork approximation on cubes with exact `K^d` subnetworks for all `1 ≤ L`, `Nat.clog 2 (smoothOrder p + d) ≤ L` (`le1_sigmoid_subnetwork_approx`, `le1_sigmoid_subnetwork_approx_sparse`).
- `SequentialProbing.lean`, `NodeDataLaw.lean`, `TargetTree.lean`, `TreeProbing.lean`: Finite-trace coordinate probing on product spaces, uniform coordinate laws, and active-parameter sparse binary-tree subnetwork extraction.
- `RandomInitApprox.lean`: Random initialization and pruning subnetwork approximation with exact unamended exponents `4 L r^{L-1} (d+1) + 1` and `4 L r^{L-1} (d+1) + 4` (`le2_approx_and_weight_bound`, `le16_approx_and_weight_bound`).
- `RiskDecomposition.lean`, `RiskBounds.lean`: Conditional-expectation Bayes excess-risk identities, 5-term $L^2$ risk decomposition (`integral_l2Error_eq_sum_riskTerms`), and tail bounds for $T_{1,n}, T_{3,n}, T_{5,n}$ (Bauer–Kohler 2019 Lem 1).
- `ExcessRiskConcentration.lean`, `ExcessRiskBounds.lean`: Symmetrization and Bennett/Bernstein concentration (`excess_risk_tail_bound_of_empL1Cover`, Györfi et al. 2002 Thm 11.4) and Step 6 bounds on $\mathbf{E}[T_{2,n}]$ (`integral_riskTerm2_le_cube`, `integral_riskTerm2_le_manifold`).
- `OptimizationSteps.lean`: Steps 1–2 Armijo acceptance and path bounds (`step2_evalNet_mem_maskedBoundedNetClass`), Step 7 bound (`step7_riskTerm4_le`), and Remark 1 polynomial step bound (`alg2StopTime_poly_bound`).
- `RegressionWitnesses.lean`: Concrete `IsRegressionSetting` probability spaces (`constRegressionWitness`, `nonDegenerateRegressionWitness`) and standard-Lean-axioms disproofs `th3_at_one_disproof`, `th4_at_one_disproof`, and `th4_quantifier_order_disproof`.
- `MainProofHelpers.lean`, `UnifiedConvergenceRate.lean`, `MainResults.lean`: Approximate-manifold regression setting (`IsManifoldRegressionSetting`), Step 7 Fubini/Bayes expectation assembly (`expected_l2Error_le_of_cover`, `expected_l2Error_le_of_cover_uniform`), main theorems `th3` and `th4` (under the unamended width condition `(\ref{th1eq3})`), `remark1_poly_neurons_and_steps`, and unconditional joint witnesses `th3_nonDegenerate_witness` and genuinely off-manifold `th4_nonDegenerate_witness`.

## Source Correspondence Table

| Item / Label | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Logistic squasher | `neurogradprun6.tex:298–301` | `Real.sigmoid`, `evalLayerNet`, `evalNet`, `toANN` | `Defs.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Bridged to `PaperLib` `ANN` via `realizeEuclidScalar_toANN` |
| Pruned DNN & Algorithm 2 | `neurogradprun6.tex:663–695, 906–987` | `pruneProj`, `prunedEmpiricalRisk`, `alg2StepSize`, `gdIterate`, `alg2StopTime`, `truncatedEstimate` | `Defs.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Armijo line search and stopping time verified in `alg2StopTime_spec` |
| Definition (, `(p,C)`-smooth) | `neurogradprun6.tex:995–1036` | `IsPSmooth` | `Defs.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Exact match using `iteratedFDeriv ℝ (smoothOrder p) m` |
| Assumptions `(A1)`–`(A4)` | `neurogradprun6.tex:1043–1058` | `IsRegressionSetting` | `Defs.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Joint probability space for i.i.d. data, init, and pruning |
| Theorem 1 | `neurogradprun6.tex:1064–1101` | `th3`, `th3_at_one_disproof` | `MainResults.lean`, `RegressionWitnesses.lean` | Repaired & Proved | `propext`, `Classical.choice`, `Quot.sound` | Proved for all `2 ≤ n`; `n = 1` disproved (`log 1 = 0`) |
| Definition (, Lipschitz manifold) | `neurogradprun6.tex:1117–1164` | `IsLipschitzManifold` | `Defs.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Bridged to `PaperLib` `BiLipschitzOnWith` |
| Definition (, `δ`-neighborhood) | `neurogradprun6.tex:1170–1186` | `deltaNeighborhood`, `IsManifoldRegressionSetting` | `Defs.lean`, `MainProofHelpers.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Equivalence with `Metric.infDist` proved in `deltaNeighborhood_eq_infDist` |
| Theorem 2 | `neurogradprun6.tex:1191–1219` | `th4`, `th4_at_one_disproof`, `th4_quantifier_order_disproof` | `MainResults.lean`, `RegressionWitnesses.lean` | Repaired & Proved | `propext`, `Classical.choice`, `Quot.sound` | Exact unamended width condition `(\ref{th1eq3})`; uniform over `n ≥ 2` and `M_{δ_n}`-supported distributions with `E[exp(c₂Y²)] ≤ M_exp` |
| Remark 1 (polynomial width & steps) | `neurogradprun6.tex:1222–1227` | `alg2StopTime_poly_bound`, `remark1_poly_neurons_and_steps` | `OptimizationSteps.lean`, `MainResults.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Explicit polynomial upper bounds on `r_n` and `alg2StopTime` |
| Lemma 1 (, Kohler 2026 Thm 3) | `neurogradprun6.tex:1404–1468` | `le1_sigmoid_subnetwork_approx` | `SubnetworkApprox.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Exact `K^d` subnetworks proved from first principles for all `1 ≤ L`, `Nat.clog 2 (q + d) ≤ L` (including `L = 1, q + d = 2`) |
| Lemma 2 | `neurogradprun6.tex:1479–1501` | `le2_approx_and_weight_bound` | `RandomInitApprox.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Euclidean specialization (`dStar = d`) of `le16_approx_and_weight_bound` |
| Lemma 3 | `neurogradprun6.tex:1505–1530` | `le3`, `le3_evalLayerNet` | `SigmoidGadgets.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Sigmoid Vandermonde monomial gadget |
| Lemma 4 | `neurogradprun6.tex:1894–1934` | `le4`, `le4_of_mask` | `CoveringNumbers.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Empirical `L₁` covering bound on `[-α, α]^d` |
| Lemma 5 | `neurogradprun6.tex:2508–2588` | `le11_optimization_error_le` | `Optimization.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Variable-stepsize Armijo empirical risk bound |
| Lemma 6 | `neurogradprun6.tex:2592–2643` | `le12_norm_sub_le` | `Optimization.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Monotone distance bound prior to linear-surrogate crossing |
| Lemma 7 | `neurogradprun6.tex:3210–3231` | `le13_path_length_le` | `Optimization.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Path length bound `‖w^{(s)} - w^{(0)}‖ ≤ 2 β_n` |
| Lemma 8 | `neurogradprun6.tex:3338–3372` | `le6_prunedEvalNet_gradient_lipschitz` | `Optimization.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Active-weight gradient Lipschitz bound |
| Lemma 9 | `neurogradprun6.tex:3649–3680` | `le7_prunedEmpiricalRisk_gradient_norm_le` | `Optimization.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Empirical risk gradient norm bound |
| Lemma 10 | `neurogradprun6.tex:3799–3832` | `le9_prunedEmpiricalRisk_gradient_lipschitz` | `Optimization.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Empirical risk gradient Lipschitz bound |
| Lemma 11 | `neurogradprun6.tex:4696–4799` | `le16_approx_and_weight_bound` | `RandomInitApprox.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Exact unamended exponents `4 L r^{L-1} (d+1) + 1` and `+ 4` proved via sparse active-parameter tree probing |
| Lemma 12 (, KoKrMR25 Lem 11) | `neurogradprun6.tex:4805–4818` | `le14`, `le14_gridCube` | `CoveringNumbers.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Grid cell intersection bound on compact `d*`-manifolds |
| Lemma 13 | `neurogradprun6.tex:4828–4862` | `le15`, `le15_unpruned_disproof` | `CoveringNumbers.lean`, `CoveringErrata.lean` | Repaired & Proved | `propext`, `Classical.choice`, `Quot.sound` | Unpruned statement refuted; proved with `IsActiveBoundedBy mask r` |
| Joint Non-Degenerate Witnesses | — | `nonDegenerateRegressionWitness`, `th3_nonDegenerate_witness`, `th4_nonDegenerate_witness` | `RegressionWitnesses.lean`, `MainResults.lean` | Proved | `propext`, `Classical.choice`, `Quot.sound` | Non-constant design on `squareBoundary ⊂ ℝ²` (`th3`) and strictly off-manifold `δ_n`-shift (`th4`, `(μ.map X0) squareBoundary = 0`) |

## Formalization Notes

During formalization of `neurogradprun6.tex` (`arXiv:2608.25743v1`), three mathematical boundary/quantifier issues in the source statements were identified, refuted by explicit standard-Lean-axioms counterexamples on canonical carriers, and sharply repaired:

1. **Missing hidden-layer sparsity constraint in Lemma 15 (, `neurogradprun6.tex:4828–4862`):**
   - *Observation:* The statement of Lemma 15 bounds the empirical $L_1$ covering number $\mathcal{N}_1(\varepsilon, T_\beta \mathcal{F}_n, x_1^n)$ independently of the layer width $r_n$, omitting the hidden-layer sparsity constraint `(\ref{le4eq4})` ($|\{j : w_{i,j}^{(l)} \neq 0\}| \leq r$), even though its proof applies Lemma 4 (, line 4878) which requires `(\ref{le4eq4})`. Without hidden-layer sparsity, for $d = 2, L = 2, r = 1, d^* = 1$ on the compact $1$-manifold `squareBoundary` $\subset \mathbb{R}^2$ (`isLipschitzManifold_squareBoundary`), as $r_n \to \infty$ the class contains arbitrary width-$r_n$ shallow logistic networks with $\sum |w_k^{(2)}| \leq C$ and $|w_{k,j}^{(0,1)}| \leq A, B$, whose empirical $L_1$ covering numbers grow without bound (`le15_unpruned_disproof` in `CoveringErrata.lean`).
   - *Repair:* Restoring `IsActiveBoundedBy mask r` yields the full manifold covering number bound `le15` (`CoveringNumbers.lean`).

2. **Quantifier order and manifold dependence in Theorem 2 (, `neurogradprun6.tex:1193–1218`):**
   - *Observation:* The literal statement of Theorem 2 chooses $c_3, c_4, c_6$ before quantifying over the distribution $(X, Y)$ and manifold $\mathcal{M}$ (and omits `(A2)` from line 1208). Fixing $c_3, c_4, c_6$ prior to $(X, Y)$ fails even at $n = 2$ on `squareBoundary` for constant regression $m \equiv K$ with $K > \beta_2 + \sqrt{\mathrm{RHS}}$, since $|m_2| \leq \beta_2$ cannot approximate $K$ (`th4_quantifier_order_disproof` in `RegressionWitnesses.lean`), and the bound in Step 6 depends on $\mathcal{M}$'s compactness radius and Lipschitz chart constants $(s, C_{\psi,2})$ as well as $\mathbf{E}[\exp(c_2 Y^2)]$.
   - *Repair:* Quantifying $(c_3, c_4)$ after $(d, d^*, \mathcal{M}, p)$ (using compactness of $\mathcal{M}$ so $\mathcal{M}_{\delta_n}$ is bounded without requiring `(A2)` separately) and $c_6$ after $(L, r, c_5, r_n)$, the $(p, C)$-smooth regression function $m$, and a uniform exponential-moment bound $M_{\exp}$ yields `th4` (`MainResults.lean`) uniformly over all $n \ge 2$ and all approximate-manifold distributions with $\mathrm{supp}(P_X) \subseteq \mathcal{M}_{\delta_n}$ and $\mathbf{E}[\exp(c_2 Y^2)] \leq M_{\exp}$, under the exact unamended width condition `(\ref{th1eq3})`.

3. **Sample size $n = 1$ in Theorems 1 and 2 (, `neurogradprun6.tex:1093`; , `neurogradprun6.tex:1207`):**
   - *Observation:* At $n = 1$, $\log 1 = 0$ forces the truncation threshold $\beta_1 = c_1 \log 1 = 0$ (hence $m_1 \equiv 0$) and makes the upper bound $c_6 (\log 1)^{\cdots} 1^{\cdots} = 0$, whereas for $m \equiv 1$ the expected $L_2$ error equals $1 > 0$ (`th3_at_one_disproof` and `th4_at_one_disproof` in `RegressionWitnesses.lean`).
   - *Repair:* Restricting `n` to `2 ≤ n` in `th3` and `th4` (`MainResults.lean`), absorbing the finite prefix $2 \leq n < N_0$ into $c_6$.

4. **Empirical simulation section (, `neurogradprun6.tex:1230–1389`, Tables `se4tab1` and `se4tab5`):**
   - Section 4 reports numerical experiments in R and TensorFlow on a univariate regression example and contains no formal mathematical theorems.

## Source & Attribution

- **Title:** *Learning of deep neural network regression estimates using gradient descent with pruning*
- **Authors:** Michael Kohler, Adam Krzyżak, Vincent Molinero Römer
- **Original work:** Copyright (c) 2026 the authors, [https://arxiv.org/abs/2608.25743](https://arxiv.org/abs/2608.25743) (`arXiv:2608.25743v1`), distributed under the Creative Commons Attribution 4.0 International License ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty disclaimer:** As stated in Section 5 of CC BY 4.0, the original work and this formalization are provided "as-is" without warranties of any kind.
- **Adaptation notice:** This Lean 4 formalization is an AI-generated translation and formal proof adaptation of the mathematical definitions, lemmas, and theorems of `arXiv:2608.25743v1`. No endorsement by the original authors is implied.
