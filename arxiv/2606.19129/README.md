# Giskard: Byzantine Robust and Private Aggregation for Large-Scale Decentralized Learning

Lean 4 (`v4.36.0`) formalization of *Giskard : Byzantine Robust and Private Aggregation for Large-Scale Decentralized Learning* by Ousmane Touat, César Sabater, Mohamed Maouche, and Sonia Ben Mokhtar (`arXiv:2606.19129`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Giskard : Byzantine Robust and Private Aggregation for Large-Scale Decentralized Learning*
- **Author(s)**: Ousmane Touat, César Sabater, Mohamed Maouche, Sonia Ben Mokhtar
- **Copyright**: Copyright © 2026 Ousmane Touat, César Sabater, Mohamed Maouche, Sonia Ben Mokhtar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19129 (`arXiv:2606.19129`); arXiv:2606.19129
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2606_19129.lean` | Public root umbrella importing all 9 submodules. |
| `Papers/arxiv_2606_19129/Robustness.lean` | Definition 1 (`(f, κ)`-Byzantine robustness + unsquared Eq. (2) counterexample), Theorem 1 (smooth DGD convergence + counterexample without `L`), Algorithm 1 binary-search median, Lemma 4 (output boundedness), and Theorem 5 (scalar and coordinate-wise robustness). |
| `Papers/arxiv_2606_19129/TreeConstruction.lean` | Hoeffding sampling-without-replacement inequality, hypergeometric lower-tail concentration, Lemma 1 (committee seed agreement via Dolev–Strong), and Theorem 3 (`BuildTree` committee-honesty union bound). |
| `Papers/arxiv_2606_19129/Primitives.lean` | Linear-combination Shamir joint-distribution coupling, bivariate BGW VSS hiding & binding, Reed–Solomon unique decoding, Theorem 2 (BGW multiplication recall), Protocol 1 bit-domain check, Protocol 2 resharing, and Protocol 3 downward majority-vote broadcast. |
| `Papers/arxiv_2606_19129/Complexity.lean` | Per-party and total network communication costs, Theorem 6 algebraic balance & repaired disjoint-per-level bounds, disjoint-base-committee pigeonhole impossibility of `O(log² n)`, and Table 1 asymptotic separations against A2C and A2A. |
| `Papers/arxiv_2606_19129/UCFramework.lean` | Threshold UC emulation/realization layer over `CslibFrontier.Crypto.Protocols.UC` (composition, transitivity, perfect coupling) and Section 3.3.2 Lemma (`BA` UC realization). |
| `Papers/arxiv_2606_19129/UCSubProtocols.lean` | Section 3.3.2 Lemma (`VSS-Share` and `VSS-Reconst` zero-advantage UC realizations). |
| `Papers/arxiv_2606_19129/UCMulReshare.lean` | Section 3.3.2 Lemma (`VSS-SubShare`, `Multiply`, `Reshare`, and `BroadcastDown` zero-advantage UC realizations + Canetti UC composition). |
| `Papers/arxiv_2606_19129/UCInputShare.lean` | Section 3.3.2 Lemma 2 (`InputShare` zero-advantage UC realization with zero leakage of `σ_d` + Canetti UC composition). |
| `Papers/arxiv_2606_19129/UCSecurity.lean` | Tree partial-count conservation, Section 3.3.2 Theorem (`Giskard` zero-advantage UC realization), end-to-end link to Theorem 5 (`giskard_ideal_output_robust`), and concrete `ZMod 7` non-vacuity witness. |

## Paper-to-Lean Correspondence (`arXiv:2606.19129`, `main.tex`)

| Paper Item (`main.tex` line) | Lean Declaration(s) (`Papers.arxiv_2606_19129.*`) |
| :--- | :--- |
| Definition 1 (`def:robustagg`, `L496–503`) | `IsByzantineRobust`, `IsByzantineRobustUnsquared`, `not_isByzantineRobustUnsquared_median` |
| Theorem 1 (`theorem:robustlearning`, `L507–515`) | `IsSmooth`, `dgdIter`, `dgd_convergence_of_byzantineRobust`, `dgd_convergence_of_byzantineRobust_le_one`, `not_dgd_convergence_without_smoothness` |
| Theorem 2 (`thm:bgw`, `L545–548`) | `bgwMultiply_correct`, `bgwMultiply_private` (recalling `Cslib.Crypto.Protocols.MPC.BGW`) |
| Lemma 1 (`thm:quorumSize`, `L572–585`) | `committeeSeedOutput`, `committee_seed_agreement` (via `Cslib.Distributed.Byzantine.dolevStrong`) |
| Algorithm 1 (`alg:giskard-bgw`, `L781–822`) | `giskardStep`, `honestCount`, `giskardBinarySearch`, `giskardMedian`, `giskardCoordMedian`, `giskardBinarySearch_width`, `giskardBinarySearch_width_le_of_log_le` |
| Theorem 3 (`thm:treeConstruction`, `L855–865`, App. C.3 `L1512–1540`) | `hoeffding_convex_le_with_replacement`, `hypergeometric_ge_quarter_le_exp`, `committeeBlock`, `totalCommittees`, `giskardCommitteeSizeBound`, `buildTree_all_committees_honest_prob`, `buildTree_union_bound_measure` |
| Protocols 1–3 (App. C.2 `L1438–1511`) | `bitDomainCheck`, `validatedBit`, `validatedBit_count_le`, `resharePoly`, `reshare_joint_dist_eq`, `majorityVote`, `broadcastDown_correct`, `treeBroadcastDown_correct` |
| Section 3.3.2 Lemma (`L970–977`, Sub-protocol UC security) | `ba_uc_realizes`, `vssShare_uc_realizes`, `vssReconst_uc_realizes`, `vssSubShare_uc_realizes`, `lagrangeRecomb_uc_realizes`, `multiply_hybrid_uc_realizes`, `reshare_hybrid_uc_realizes`, `broadcastDown_uc_realizes`, `vssSubShare_family_uc_emulates`, `multiply_subprotocol_uc_compose`, `reshare_subprotocol_uc_compose` |
| Section 3.3.2 Lemma 2 (`L981–992`, App. C.4 `L1541–1643`, `InputShare` UC) | `fInputShare`, `piInputShareHybrid`, `simInputShare`, `inputShare_hybrid_uc_realizes`, `inputShare_subprotocol_uc_compose` |
| Section 3.3.2 Theorem (`L996–1006`, `Giskard` UC) | `CommitteeTree`, `TreeAdmissible`, `giskard_tree_count_conservation`, `giskard_root_count_eq_global`, `fGiskard`, `piGiskardHybrid`, `simGiskard`, `giskard_hybrid_uc_realizes`, `giskard_subprotocol_uc_compose`, `giskard_ideal_output_robust` |
| Lemma 4 (`lem:quantile-bracket`, `L1019–1033`) | `honestOrderStat`, `giskard_output_boundedness` |
| Theorem 5 (`thm:scalar-robustness`, `L1035–1047`, App. C.6 `L1644–1682`) | `giskard_quantile_variance_bound`, `giskard_scalar_mse_bound`, `giskard_scalar_robustness`, `giskard_coord_mse_bound`, `giskard_coord_robustness` |
| Theorem 6 (`thm:comm-bgw`, `L1071–1098`, App. C.7 `L1683–1710`) & Table 1 | `disjoint_base_committees_force_cube_cost`, `not_base_cost_isBigO_log_sq_of_disjoint`, `giskard_comm_complexity_algebraic`, `giskard_comm_complexity_isBigO`, `giskard_comm_complexity_disjoint`, `giskard_beats_a2c_asymptotically`, `giskard_beats_a2a_asymptotically` |
| Non-vacuity witnesses | `robustness_nonvacuity_witness`, `treeConstruction_nonvacuity_witness`, `ucSecurity_nonvacuity_witness` |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than duplicating foundational results:

- **`TauCeti`**: `TauCeti.orderStatistic` (and its quantile lemmas `orderStatistic_le_iff`, `orderStatistic_lt_iff`, `orderStatistic_def`) for Lemma 4 and Theorem 5.
- **`Cslib`**: `Cslib.Crypto.Protocols.SecretSharing.Shamir` (`Params`, `Randomness`, `share`, `reconstruct`), `Cslib.Crypto.Protocols.MPC.BGW` (`bgw_mul_correct`, `bgw_mul_private`), `Cslib.Code.ReedSolomon` (`eq_of_hammingDist_le_reedSolomon`), `Cslib.Distributed.Byzantine.DolevStrong` (`dolevStrong`, `dolevStrong_agreement`, `dolevStrong_validity`), and `Cslib.Probability.PMF.Uniform`.
- **`CslibFrontier`**: `CslibFrontier.Crypto.Protocols.UC` (`Protocol`, `IdealFunctionality`, `Adversary`, `HybridProtocol`, `compose`, `composeMulti`, `execMachine`, `corruptRouter`, `Emulates`, `EmulatesDummy`, `Realizes`, `emulates_iff_emulatesDummy`, `emulates_trans`, `emulates_compose`, `emulates_composeMulti`) and `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear` (`uniformOfFintype_map_restrict_share`, `share_linear_comb`).
- **`Mathlib`**: `EuclideanSpace`, `MeasureTheory.Measure.count`, `PMF`, `Polynomial`, `Asymptotics.IsBigO`, `ZMod`, and `Finset` combinatorics.

## Formalization Notes

During formalization of `arXiv:2606.19129` (`main.tex`), four minor statement discrepancies between the informal text and the proofs/intended bounds were identified, witnessed with compiling standard-Lean-axioms counterexamples, and repaired cleanly alongside all downstream results:

1. **Definition 1 (`def:robustagg`, `main.tex:500`)**: The displayed inequality in Eq. (2) writes $\Vert F(x_1, \dots, x_n) - \bar{x}_{\mathcal{H}} \Vert \le \kappa \sigma_{\mathcal{H}}^2$ without squaring the left-hand side. Because scaling inputs by $t \to 0^+$ makes the unsquared LHS scale linearly in $t$ while $\sigma_{\mathcal{H}}^2$ scales quadratically in $t^2$, no non-trivial aggregator such as the exact median satisfies the unsquared inequality for any fixed $\kappa \ge 0$ (`Papers.arxiv_2606_19129.not_isByzantineRobustUnsquared_median`). The formalization adopts the squared LHS `IsByzantineRobust`, matching both Allouah et al. (2023) and the paper's own Appendix C.6 proof (`main.tex:1677`).
2. **Theorem 1 (`theorem:robustlearning`, `main.tex:512`)**: The stated convergence bound omits the smoothness constant $L$ in the optimization term $4(\mathcal{L}(\theta_0) - \mathcal{L}_*)/T$ (and leaves the step size $\eta = 1/L$ and minimum-iterate/average-iterate convention implicit). On the $10$-smooth quadratic $\mathcal{L}(x) = 5x^2$ with $\zeta = 0$ and exact gradient descent $\eta = 1/L$, the unscaled bound $4(\mathcal{L}(\theta_0) - \mathcal{L}_*)/T$ fails for $T = 1$ (`Papers.arxiv_2606_19129.not_dgd_convergence_without_smoothness`). `dgd_convergence_of_byzantineRobust` proves the sharp bound $4L(\mathcal{L}(\theta_0) - \mathcal{L}_*)/T + 6\kappa\zeta^2$ for all $L > 0$, recovering the literal display for $L \le 1$ (`dgd_convergence_of_byzantineRobust_le_one`).
3. **Theorem 6 (`thm:comm-bgw`, `main.tex:1071–1088`, Appendix C.7 `main.tex:1686–1694`)**: Setting the number of base committees $b$ so that all $b$ committees of size $m = \Omega(\log n)$ are pairwise disjoint forces $b \cdot m \le n$, whence by pigeonhole the average leaf load per base committee satisfies $(n/b) \cdot m^2 \ge m^3 = \Omega(\log^3 n)$ (`Papers.arxiv_2606_19129.disjoint_base_committees_force_cube_cost`, `not_base_cost_isBigO_log_sq_of_disjoint`), conflicting with the stated Part (i) bound $\Delta_{\max} = O(\log^2 n)$ at level 1 when $b = \lfloor n / m \rfloor$. Appendix C.7 instead treats $b = \Theta(n)$ algebraically ($n/b = O(1)$), yielding $\Delta_{\max} = O(m^2) = O(\log^2 n)$. We formalize both the Appendix C.7 algebraic balance (`giskard_comm_complexity_algebraic`, `giskard_comm_complexity_isBigO`) and the repaired disjoint-per-level parameterization $L = \lfloor \log_k(n/m) \rfloor + 1$ (`giskard_comm_complexity_disjoint`), which gives per-party cost $O(d N_{\mathrm{iter}} \log^3 n)$ while preserving Parts (ii) and (iii) intact.
4. **Appendix C.4 `F_InputShare` leakage (`main.tex:1604, 1637`) and minor textual conventions**:
   - In Appendix C.4, `F_InputShare` (`main.tex:1604`) passes the intermediate base-committee sum $\sigma_d$ to the simulator $\mathcal{S}_{\textsc{InputShare}}$, which would conflict with the global-count-only leakage specification in Section 3.3.1 (`main.tex:964`); in addition, `main.tex:1637` requires at least one honest leaf to solve for the last corrupt share. Our `fInputShare` and `simInputShare` (`inputShare_hybrid_uc_realizes`) achieve exact zero-advantage UC realization with strictly zero leakage of $\sigma_d$, leaking only the corrupt committee members' aggregate shares and public bit-check openings.
   - Algorithm 1 / Protocol 1 (`main.tex:757, 1455`) use strict comparison $x_{j,d} < p$, whereas Section 3.4 (`main.tex:1015`) writes $x_{j,d} \le p$; both `Robustness.lean` and `UCSecurity.lean` parameterize over `strict : Bool` and prove Lemma 4, Theorem 5, and the UC-to-robustness link identically for both conventions.
   - Section 3.3.2 Lemma (`main.tex:971`) lists $\textsc{VSS-Reconst}$ twice; all seven distinct sub-protocols ($\textsc{BA}$, $\textsc{VSS-Share}$, $\textsc{VSS-Reconst}$, $\textsc{VSS-SubShare}$, $\textsc{Multiply}$, $\textsc{Reshare}$, and $\textsc{BroadcastDown}$) are formalized in `UCFramework.lean`, `UCSubProtocols.lean`, and `UCMulReshare.lean`.
   - Lemma 1 (`thm:quorumSize`, `main.tex:572–585`) cites King–Saia (2006) and Santoni (2024) for bootstrapping the initial seed-generation committee; `committee_seed_agreement` formalizes Byzantine agreement over committee seeds via `Cslib.Distributed.Byzantine.dolevStrong` coupled with the hypergeometric concentration bounds of `TreeConstruction.lean`.
