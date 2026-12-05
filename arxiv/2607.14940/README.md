# Causal Inference for Sequential Settings under Interference and Latent Confounding (`arXiv:2607.14940v1`)

Lean 4 formalization of the mathematical theory in Phevos Paschalidis, Constantinos Daskalakis, and Devavrat Shah, *"Causal Inference for Sequential Settings under Interference and Latent Confounding"* (`arXiv:2607.14940v1`, 2026).

## Formalization Notes

The notes below record five statement discrepancies identified while formalizing Phevos Paschalidis, Constantinos Daskalakis, and Devavrat Shah, *"Causal Inference for Sequential Settings under Interference and Latent Confounding"* (`arXiv:2607.14940v1`, `main_revised.tex`), together with the corresponding counterexamples in `Papers/arxiv-2607.14940/ErrataCounterexamples.lean` (all proved under standard Lean axioms on canonical model carriers satisfying the paper's standing assumptions) and the amended formulations proved in `Papers/arxiv-2607.14940/` and `PaperLib/`.

---

### 1. Interaction Hamiltonian Normalization Factor `1/2` in Equation (1)

- **Compiled location**: Section 2, Equation (1) (`main_revised.tex:217–223`), compared with Appendix B.1, Equation (12) (`main_revised.tex:931–936`).
- **Observation**: Equation (1) writes the single-step Ising density over ordered pairs `i ≠ j` in `[N]` without a `1/2` factor on the quadratic interaction sum,
  `p(x^{(t)} | z^{(t)}, x^{(t-1)}) ∝ exp(∑_{i ≠ j ∈ [N]} ξ γ_{ij} x_i^{(t)} x_j^{(t)} + ∑_{i ∈ [N]} h_i^{(t)} x_i^{(t)})`,
  whereas the pseudo-likelihood score formula in Equation (12) (`tanh(ξ* Γ_i x^{(t)} + h_i^{*(t)})`) and the Dobrushin uniqueness bound `‖ξ* Γ‖_∞ < 1` following Definition 1 (`main_revised.tex:266`, citing Dagan et al. 2019) correspond to the standard symmetric Ising Hamiltonian with `1/2` on the ordered-pair sum (since differentiating `∑_{i ≠ j} ξ γ_{ij} x_i x_j` with respect to `x_i` under symmetric zero-diagonal `Γ` contributes `2 ξ Γ_i x`, giving conditional spin mean `tanh(2 ξ Γ_i x + h_i)` rather than `tanh(ξ Γ_i x + h_i)`).
- **Counterexample**: `Papers.arxiv_2607_14940.erratum_eq1_missing_half_factor` exhibits an explicit `N = 2, T = 2` sequential Ising instance (`k = 1, B = 1, c_exc = 3`, symmetric zero-diagonal `Γ` with `‖Γ‖_∞ = 1`, `ξ* = 1/4`) satisfying Assumptions 1–3 and Dobrushin's uniqueness condition on which the single-site conditional expectation under the unhalved ordered-pair density equals `tanh(2 ξ* Γ_i x + h_i*) ≠ tanh(ξ* Γ_i x + h_i*)`, so the unhalved density assigns strictly nonzero conditional mean to the Equation (12) score vector.
- **Formalized statement**: `ProbabilityTheory.isingHamiltonian` (`PaperLib/Probability/StatisticalMechanics/IsingModel.lean`) includes the standard `- (1 / 2) ∑_{i, j} J_{ij} σ_i σ_j` normalization, under which `ProbabilityTheory.siteCondDist_isingGibbsVec_true` (`PaperLib/Probability/StatisticalMechanics/DobrushinComparison.lean`), `Papers.arxiv_2607_14940.seqMpleStep_eq_sum_log_cosh`, and `Papers.arxiv_2607_14940.condExpect_scoreTerm_eq_zero` hold with exact local field `ξ Γ_i x^{(t)} + h_i^{(t)}`.

---

### 2. Dobrushin Resolvent Orientation in Lemma 19

- **Compiled location**: Appendix D.1, Lemma 19 (`main_revised.tex:1930–1944`), citing Föllmer (1982).
- **Observation**: For `D = ∑_{n ≥ 0} C^n = (I - C)⁻¹` where `C_{ik} = sup d_TV(μ_i(· | x_{-i}), μ_i(· | y_{-i}))` (`x_{-k} = y_{-k}`), Lemma 19 writes the single-site comparison bound with the column-multiplied factor `(b D)_i = ∑_j b_j D_{ji}`, whereas single-site influence propagation from site `j` to observable oscillation `δ_i(f)` acts on the right via `(D b)_i = ∑_j D_{ij} b_j` (`|E_μ[f] - E_ν[f]| ≤ ∑_i δ_i(f) (D b)_i`, matching Föllmer 1982). Because `C` need not be symmetric even for symmetric Gibbs measures, `(b D)_i` and `(D b)_i` do not coincide in general.
- **Counterexample**: `Papers.arxiv_2607_14940.erratum_lemma19_transposed_resolvent_counterexample` constructs two Ising Gibbs probability distributions `μ, ν` on `Fin 2 → Bool` (`{false, true}^2`, both satisfying `dobrushinCoeff < 1`) and a single-coordinate spin observable `f` for which `∑_i (b ᵥ* D)_i δ_i(f) < |E_μ[f] - E_ν[f]|`.
- **Formalized statement**: `ProbabilityTheory.follmer_comparison` (`PaperLib/Probability/StatisticalMechanics/DobrushinComparison.lean`) and `Papers.arxiv_2607_14940.follmer_comparison_stepProb` (`Papers/arxiv-2607.14940/CausalGradient.lean`) state the bound with `(dobrushinResolvent (dobrushinMatrix μ) *ᵥ b) i`.

---

### 3. Multiplicative Tail Prefactor in Lemmas 12 and 13

- **Compiled location**: Appendix C.1, Lemma 12 (`main_revised.tex:1330–1340`) and Lemma 13 (`main_revised.tex:1342–1352`), citing Lemmas 24 and 8 of Dagan et al. (2021).
- **Observation**: Both two-sided concentration statements write `P(|X| ≥ u) ≤ exp(-c min(...))` without a leading multiplicative constant `C > 1` (such as `2`) in front of `exp(...)`. For any finite probability distribution with strictly positive weights (including every Ising Gibbs measure) and any mean-zero observable `X` that is not identically zero, `P(|X| ≥ u)` cannot be bounded above by `1 * exp(-c min(u^2 / A, u / b))` on symmetric `±1` spin laws where `|X|` takes a constant nonzero value `v > 0` with probability `1`, since `P(|X| ≥ v) = 1 > exp(-c min(v^2 / A, v / b))` for every `c > 0`.
- **Counterexamples**: `Papers.arxiv_2607_14940.erratum_lemma12_missing_prefactor` and `Papers.arxiv_2607_14940.erratum_lemma13_missing_prefactor` verify on non-degenerate Ising Gibbs measures satisfying Dobrushin's uniqueness condition that no positive constant `c > 0` can satisfy the `C = 1` tail bound across all `u ≥ 0`.
- **Amended formulations**: `ProbabilityTheory.ising_score_concentration`, `ProbabilityTheory.ising_quadratic_concentration`, `Papers.arxiv_2607_14940.stepProb_score_concentration`, and `Papers.arxiv_2607_14940.stepProb_hessian_concentration` include the standard two-sided prefactor `2 * Real.exp(...)` (and `C * Real.exp(...)` in general).

---

### 4. Variance Floor and Additive Slice Term in Lemma 17

- **Compiled location**: Appendix C.1, Lemma 17 (`main_revised.tex:1413–1425`) and Appendix C.3 (`main_revised.tex:1851–1878`).
- **Observation**: Lemma 17 states that if `0 ≤ √(∑_{t=1}^T A_t) ≤ J` for some `J > 0` and fixed-slice concentration holds with `P(|∑ D_t| ≥ f(u, v), ∑ A_t ≤ v^2) ≤ C exp(-c u^2)`, then `P(|∑ D_t| ≥ f(u, √(∑ A_t))) ≤ C' log J exp(-c' u^2)`. Two boundary regimes require refinement:
  1. When `J = 1` (which satisfies `J > 0`), `log J = 0`, forcing the right-hand side `C' log J exp(-c' u^2)` to vanish identically even when `∑ D_t` is nonzero with positive probability.
  2. Even for arbitrarily large `J > e`, when `f(u, v) = u v` (`b = 0`, allowed by monotonicity and homogeneity `f(c u, v / c) ≤ f(u, v)`) and no positive lower floor `v_0 > 0` (or quadratic floor `b u^2` with `v_0 ≤ b u`) is imposed on `√(∑ A_t)`, dyadic shells `(2^{-k} J, 2^{-k+1} J]` leave an uncovered small-variance region near `0` whose probability mass need not decay as `O(log J exp(-c' u^2))`.
- **Counterexamples**: `Papers.arxiv_2607_14940.erratum_lemma17_peeling_J_le_one` refutes the `C' log J` factor at `J = 1`, and `Papers.arxiv_2607_14940.erratum_lemma17_peeling_zero_floor` constructs for arbitrary `J > e` a trajectory martingale satisfying all slice hypotheses for `f(u, v) = u v` whose self-normalized tail exceeds `C' log J exp(-c' u^2)`.
- **Amended formulations**: `Papers.arxiv_2607_14940.martingale_mgf_peeling_floor`, `martingale_mgf_peeling`, `martingale_mgf_peeling_log`, and `martingale_mgf_peeling_linear` (`Papers/arxiv-2607.14940/MartingalePeeling.lean`) incorporate an explicit variance floor `v_0 ∈ (0, J]` and slice count `⌈log(J / v_0) / log 2⌉ + 1 ≤ log(J / v_0) / log 2 + 2`. In `AuxConcentration.lean` (`martingale_conc_score_add_hessian`), choosing `v_0 ∝ B` and `J ∝ B √(N T)` with `N ≥ 2, T ≥ 1` yields the `C_5 log(N T) exp(-c_5' u_5^2)` bound of Lemma 5 cleanly.

---

### 5. Multi-Step Horizon `T ≥ 2` in Lemma 7 and Theorem 1

- **Compiled location**: Section 2 (`main_revised.tex:218–223`, initial boundary state `x^{(0)}` conditioned in `p(x^{(1)} | z^{(1)}, x^{(0)})`), Section 3, Theorem 1 (`main_revised.tex:341–353`), Appendix B.2, Lemma 7 (`main_revised.tex:1095–1108`), and Appendix C.2 (`main_revised.tex:1581–1590`).
- **Observation**: In the trajectory factorization `∏_{t=1}^T p(x^{(t)} | z^{(t)}, x^{(t-1)})` (`main_revised.tex:218–223`), `x^{(0)}` is the conditioned initial boundary configuration rather than an Ising draw, whereas the proof of Lemma 7 (`main_revised.tex:1581–1584`) applies Ising spin anti-concentration to `x^{(t-1)} | G'_{t-1}` for every `t = 1, ..., T`. At `t = 1`, `x^{(t-1)} = x^{(0)}` is deterministic under the trajectory law. When `T = 1`, if `z^{(1)} = x^{(0)}`, the external field `h_i^{(1)} = α_i^{(1)} + β z_i^{(1)} + η x_i^{(0)}` depends on `(β, η)` only through `β + η`, so `β` and `η` cannot be separated regardless of `N` or `‖Γ‖_F^2`, and `log T = log 1 = 0` in Theorem 1. For `T ≥ 2`, the random Ising steps `t = 2, ..., T` provide `T - 1 ≥ T / 2` genuine conditional variance terms, which suffices to absorb the deterministic `t = 1` boundary step and establish Lemma 7, Lemma 6, Lemma 2, Lemma 3, Theorem 1, and Corollaries 1–2 in full.
- **Counterexample**: `Papers.arxiv_2607_14940.erratum_T_eq_one_unidentifiable` constructs an infinite family of `T = 1` sequential Ising models (`N = 2(m + 1)`, `k = 1`, `B = 1`, `c_exc = 2`, `A* = 1_{N × 1}`, `ξ* = 1/2`, `‖Γ‖_F^2 = N`, balanced `z^{(1)} = x^{(0)}`) satisfying `1 ≤ k` and Assumptions 1–3 on which `θ_1 = (1_{N × 1}, 1/2, 1/2, -1/2)` and `θ* = (1_{N × 1}, 0, 1/2, 0)` induce identical trajectory distributions and `extField (θ_1 - θ*) = 0` while `‖θ_1 - θ*‖_⋆ = 1/2`, every trajectory admits a sequential MPLE `θ̂` (`IsSeqMPLE Γ 1 1`) with `‖θ̂ - θ*‖_⋆ ≥ 1/16`, and neither Lemma 7 nor Theorem 1 can hold for any constants `c_7, C_7 > 0` or `C_B > 0`.
- **Amended formulations**: `Papers.arxiv_2607_14940.extField_identifiability`, `rand_to_det_separation`, `pointwise_deterministic_separation` (`PointwiseSeparation.lean`), and `detDist_mple_bound`, `mple_param_estimation`, `gte_mple_estimation` (`ParamEstimation.lean`) require `2 ≤ T`.

## Source & Attribution

- **Title**: *Causal Inference for Sequential Settings under Interference and Latent Confounding*
- **Author(s)**: Phevos Paschalidis, Constantinos Daskalakis, Devavrat Shah
- **Copyright**: Copyright © 2026 Phevos Paschalidis, Constantinos Daskalakis, Devavrat Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14940 (`arXiv:2607.14940v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical assumption, definition, lemma, proposition, theorem, and corollary in `arXiv:2607.14940v1` (`main_revised.tex`) is formalized inside `namespace Papers.arxiv_2607_14940` and exported via `Papers/arxiv-2607.14940.lean`, reusing upstream Ising Gibbs carriers from `PaperLib/Probability/StatisticalMechanics/{IsingModel,IsingGlauber,DobrushinPoincare}.lean`. Empirical simulation benchmarks and the county-level COVID-19 vaccination case study (Section 4 and Appendices E–F) are empirical evaluations outside theorem scope; the inline causal DAG diagrams in Appendix A (Figures A1–A2) illustrate the Markov transition factorization formalized in `stepProb` and `trajProb`.

- **Standing conventions and source repairs**: In Lemma 3, Theorem 1, and Corollaries 1–2, positive latent factor rank `1 ≤ k` (`U* ∈ ℝ^{N × k}`, `V* ∈ ℝ^{T × k}`) is made explicit so `k (N + T) log T` dominates metric-entropy lower-order terms, and multi-step horizon `2 ≤ T` (together with four local constant/orientation repairs) is documented with self-contained counterexamples in `## Formalization Notes` and `Papers/arxiv-2607.14940/ErrataCounterexamples.lean`.

## Module & Result Map

### Shared `PaperLib` Foundations Added

- `PaperLib/Probability/StatisticalMechanics/DobrushinComparison.lean`: Dobrushin resolvent (`dobrushinResolvent`), Föllmer covariance estimate (`ProbabilityTheory.follmer_covariance_estimate`), Föllmer comparison inequality (`ProbabilityTheory.follmer_comparison`), and Ising single-site conditional / Dobrushin matrix bounds (`dobrushinMatrix_isingGibbsVec_le`).
- `PaperLib/Probability/StatisticalMechanics/IsingAntiConcentration.lean`: single-site conditional variance lower bounds, linear Ising spin anti-concentration (`ising_linear_variance_ge`), and Chatterjee bounded-differences affine concentration (`ising_affine_concentration`).
- `PaperLib/Probability/StatisticalMechanics/DobrushinLogSobolev.lean`: discrete Dirichlet form, entropy functional, modified discrete log-Sobolev pillar (`isingGibbsMeasure_discrete_logSobolev`), Herbst sub-Gaussian concentration for Lipschitz observables, and base/sharpness theorems under standard Lean axioms.
- `PaperLib/Probability/StatisticalMechanics/IsingQuadraticConcentration.lean`: centered bilinear score concentration (`ising_score_concentration`, `ising_score_concentration_zero`) and centered quadratic form Bernstein concentration (`ising_quadratic_concentration`) via discrete log-Sobolev moment bounds.
- `PaperLib/Statistics/HighDimensional/LowRankCovering.lean`: orthogonal rank-`k` matrix factorization (`Matrix.exists_lowRank_orthogonal_factorization`), internal Frobenius `ε`-nets for rank-`k` `N × T` matrices (`Matrix.exists_lowRank_frobenius_net`), and `ℓ¹` cube nets (`Metric.exists_box_l1_finset_net`).

### Paper Modules (`Papers/arxiv-2607.14940/`)

| File | Paper items formalized | Key declarations (`namespace Papers.arxiv_2607_14940`) |
|:--- |:--- |:--- |
| `MartingalePeeling.lean` | Lemmas 15, 16, 17 & Appendix C.3 | `tail_to_mgf_bernstein`, `tail_to_mgf_subgaussian`, `tail_to_mgf_subgaussian_of_nonneg`, `markov_exp_supermartingale_le_one`, `martingale_mgf_bound`, `martingale_bernstein_pre_peeling`, `martingale_subgaussian_bound`, `martingale_mgf_peeling_floor`, `martingale_mgf_peeling_log` |
| `Model.lean` | Section 2 Setup, Eq. (1)–(2), Assumptions 1–3, Definition 1; Section 3 Eq. (3)–(4); Appendix B Eq. (7)–(9), (11)–(14), (17), Lemma 8 | `ModelParam`, `paramSpace`, `HasLowRankLatent`, `hasLowRankLatent_iff_exists_factorization`, `HasBoundedInteraction`, `SatisfiesDobrushinUniqueness`, `HasExcitableInterventions`, `stepProb`, `trajProb`, `seqMpleObj`, `IsSeqMPLE`, `starredNormSq`, `detDist`, `randDist`, `meanOutcome`, `gte`, `seqMpleObj_sub_ge_sum_score_add_hessian`, `lipschitz_seqMpleObj`, `sqrt_detDistPair_triangle`, `exists_nontrivial_model_witness` |
| `AuxConcentration.lean` | Lemmas 4, 5, 11, 12, 13, 14 | `stepProb_linear_variance_ge`, `stepProb_score_concentration`, `stepProb_hessian_concentration`, `stepProb_affine_concentration`, `condExpect_scoreTerm_eq_zero`, `sum_condExpect_score_add_hessian_ge_randDist`, `martingale_conc_score_add_hessian` |
| `PointwiseSeparation.lean` | Lemmas 1, 2, 6, 7 | `pointwise_random_separation`, `extField_identifiability`, `rand_to_det_separation`, `pointwise_deterministic_separation` (plus `_of_model` forms) |
| `CausalGradient.lean` | Lemmas 18–19 & Appendix D.2 score/gradient identities | `follmer_covariance_stepProb`, `follmer_comparison_stepProb`, `follmer_comparison_stepProb_parent`, `condFutureMean`, `hasDerivAt_meanOutcome_line`, `deriv_meanOutcome_beta`, `deriv_meanOutcome_xi`, `deriv_meanOutcome_eta`, `deriv_meanOutcome_latent` |
| `CausalEstimation.lean` | Theorem 2 & Appendix D Theorem 3 | `finSiteOsc_condFutureMean_le`, `abs_deriv_meanOutcome_beta_le`, `abs_deriv_meanOutcome_xi_le`, `abs_deriv_meanOutcome_eta_le`, `abs_deriv_meanOutcome_latent_le`, `meanOutcome_sub_sq_le_starredNormSq_of_margin`, `meanOutcome_sub_sq_le_starredNormSq`, `gte_sub_sq_le_starredNormSq_of_margin`, `gte_sub_sq_le_starredNormSq` |
| `ParamEstimation.lean` | Lemma 3, Theorem 1, Corollary 1, Corollary 2 | `exists_isSeqMPLE`, `detDist_mple_bound`, `mple_param_estimation`, `mple_param_estimation_consistent`, `gte_mple_estimation`, `gte_mple_estimation_of_margin`, `mple_estimation_nontrivial_witness` (plus `_of_model` forms) |
| `ErrataCounterexamples.lean` | Counterexamples accompanying `## Formalization Notes` | `erratum_eq1_missing_half_factor`, `erratum_lemma19_transposed_resolvent_counterexample`, `erratum_lemma12_missing_prefactor`, `erratum_lemma13_missing_prefactor`, `erratum_lemma17_peeling_J_le_one`, `erratum_lemma17_peeling_zero_floor`, `erratum_T_eq_one_unidentifiable` |
