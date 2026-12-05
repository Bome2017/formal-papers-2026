# Quadratic Sums-of-Powers for Fixed-Parameter Tractable Quantum-Circuit Simulation

Complete Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of `arXiv:2605.29944`, proving every compiled definition, example, algorithm, lemma,
theorem, corollary, and section claim of the source preprint in `namespace Papers.arxiv_2605_29944`.

## Source & Attribution

- **Title**: *Quadratic Sums-of-Powers for Fixed-Parameter Tractable Quantum-Circuit Simulation*
- **Author(s)**: Alexis de Colnet, Floris Geerts, Rihan Hai, Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez
- **Copyright**: Copyright © 2026 Alexis de Colnet, Floris Geerts, Rihan Hai, Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29944 (`arXiv:2605.29944`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2605_29944` and are exported through the
top-level umbrella [Papers/arxiv_2605_29944.lean](Papers/arxiv_2605_29944/).

| Module | Scope |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2605_29944/Defs.lean) | Quadratic SOP instances (`QuadraticSop`), residue counting (`sopCount`, Def. 1), linear rank-width (`linearRankwidth`), and rooted rank-decompositions (`RootedBinTree`, `RootedRankDecomp`). |
| [CircuitDefs.lean](Papers/arxiv_2605_29944/CircuitDefs.lean) | `{H, D_{α,β}, CZ}` quantum circuits (`HDiagCZCircuit`), amplitude semantics, tensor-network graph `N_C`, line graph `L(N_C)`, contraction complexity `cc(N_C)`, segment variables, and SOP variable graph `G_C`. |
| [TensorMinor.lean](Papers/arxiv_2605_29944/TensorMinor.lean) | Lemma 1 (`lem:sop-minor-line`: `G_C ≼ L(N_C)` and `tw(G_C) ≤ cc(N_C)`) and the Section 3.2 bounded-arity line-graph bound `tw(L(N)) ≤ d (tw(N) + 1) - 1`. |
| [CircuitSop.lean](Papers/arxiv_2605_29944/CircuitSop.lean) | Path-sum soundness (`amplitude_eq_pinnedSop_sopValue`), `{H, T, CZ}` / Clifford+T specialization, and Examples 1–4 (`runningExampleCircuit`). |
| [RankDecompBridge.lean](Papers/arxiv_2605_29944/RankDecompBridge.lean) | Equivalence between `RootedRankDecomp` and subcubic `SimpleGraph.IsRankLayout`, yielding `rw(G) ≤ lrw(G)`. |
| [RankDecompDP.lean](Papers/arxiv_2605_29944/RankDecompDP.lean) | Lemma 2 (`lem:chi-well-defined`), Algorithm 1 (`dpTable`, `dpSopCount`), Theorem 1 (`thm:dp-correct`), Theorem 2 (`thm:sop-rw`), and Corollary 1 (`cor:lrw`). |
| [FourierDP.lean](Papers/arxiv_2605_29944/FourierDP.lean) | Per-mode Fourier DP (`fourierDPTable`, `fourierRootMode`), verified `O(r log r)` Bluestein inverse DFT via `Cslib.Query.fftMul`, Theorem 3 (`thm:fourier-speedup`), and Sections 6.1–6.2 FPT simulation. |
| [RealizeGraph.lean](Papers/arxiv_2605_29944/RealizeGraph.lean) | Lemma 3 (`lem:realize-any-graph`), realizing every finite simple graph `Γ` as `G_{C_Γ}` of an `{H, CZ}` circuit of `|W|` qubits and `2 |W| + |E(Γ)|` gates. |
| [Separation.lean](Papers/arxiv_2605_29944/Separation.lean) | Lemma 4 (`lem:blowup-widths`) on `Γ_{h,t} = B_h[K_t]` and Corollary 2 (`cor:separating-family`) constructing the separating circuit family `C_{h,t}`. |
| [ModelCounting.lean](Papers/arxiv_2605_29944/ModelCounting.lean) | Section 6.3 Tseitin WMC encoding on `Cslib.Logic.PL.CNF`, Lemma 5 (`lem:variable-to-incidence`), the `K_n` incidence-graph rank-width blow-up (`n / 6 ≤ rw(I(F_{K_n}))`), and unconditional joint-hypothesis witnesses. |

## Reused Upstream Carriers & Algorithms

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Embedding`, `SimpleGraph.Iso`, `SimpleGraph.lineGraph`,
  `ZMod`, `ZMod.stdAddChar`, `ZMod.dft`, `ZMod.invDFT`, `Matrix`, `Submodule`, `Module.finrank`.
- **PaperLib**: `SimpleGraph.IsMinorModel`, `SimpleGraph.IsMinor`, `SimpleGraph.IsTreeDecomposition`,
  `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`, `SimpleGraph.cutMatrix`,
  `SimpleGraph.cutRank`, `SimpleGraph.IsModule`, `SimpleGraph.IsSubcubicTree`,
  `SimpleGraph.IsRankLayout`, `SimpleGraph.HasRankwidthLe`, `SimpleGraph.rankwidth`,
  `SimpleGraph.BinaryTreeVertex`, `SimpleGraph.completeBinaryTreeGraph`.
- **Cslib / CslibFrontier**: `Cslib.FreeM`, `Cslib.Query.ArithQuery`, `Cslib.Query.fftMul`,
  `Cslib.Query.eval_fftMul`, `Cslib.Query.countQueries_fftMul_le`, `Cslib.Logic.PL.CNF`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 (`sec:preliminaries`, L195): graph parameters (`tw`, `rw`, `lrw`), `rw ≤ lrw` | `linearPrefix`, `linearLayoutWidth`, `HasLinearRankwidthLe`, `linearRankwidth`, `RootedBinTree`, `RootedRankDecomp`, `rankwidth_le_linearRankwidth` |
| §2.2 (`sec:quantum-c`, L252): `{H, T, CZ}` & diagonal gates, `CX = (I ⊗ H) CZ (I ⊗ H)` | `diagPhaseGate`, `tGate`, `sGate`, `zGate`, `czGate`, `cnot_eq_hadamard_cz_hadamard`, `HDiagCZGate`, `HDiagCZCircuit`, `HDiagCZCircuit.amplitude` |
| §2.3 (`sec:tensor-network`, L305): `N_C`, `L(N_C)`, `cc(N_C) = tw(L(N_C))` | `CircuitBond`, `tensorNetworkGraph`, `tensorLineGraph`, `contractionComplexity` |
| Examples 1–4 (`ex:circuit` L300, `ex:nc` L324, `ex:lnc` L439, `ex:gc` L577) | `runningExampleCircuit`, `runningExampleCircuit_isHTCZ`, `runningExampleCircuit_counts`, `runningExampleSopGraphIso`, `runningExampleCircuit_amplitude` |
| §3.1 (`sec:sop`, L452; `eq:sop` L533): path-sum reduction to quadratic SOP | `QuadraticSop`, `QuadraticSop.phasePoly`, `QuadraticSop.sopSum`, `QuadraticSop.sopValue`, `FreeSegmentVar`, `BoundaryCompatible`, `sopVariableGraph`, `pinnedSop`, `amplitude_eq_zero_of_not_boundaryCompatible`, `amplitude_eq_pinnedSop_sopValue` |
| Def. 1 (`def:sopcount`, L544): quadratic `SopCount` & `Z` recovery | `QuadraticSop.sopCount`, `QuadraticSop.sopSum_eq_sum_sopCount`, `QuadraticSop.sopValue_eq_sum_sopCount` |
| Lemma 1 (`lem:sop-minor-line`, L594): `G_C ≼ L(N_C)` and `tw(G_C) ≤ cc(N_C)` | `minorBranchSet`, `isMinorModel_sopVariableGraph_tensorLineGraph`, `isMinor_sopVariableGraph_tensorLineGraph`, `treewidth_sopVariableGraph_le_contractionComplexity` |
| §3.2 (`sec:treewidth`, L582): bounded-arity line-graph bound `tw(L(N)) ≤ d(tw(N)+1)-1` | `multigraphToSimple`, `treewidth_lineGraph_le_maxArity_mul`, `tensorNetworkGraph_arity_le_four` |
| Lemma 2 (`lem:chi-well-defined`, L697): well-defined crossing parity `χ(α, β)` | `boundarySig`, `crossingParity`, `crossingParity_eq_of_boundarySig_eq`, `crossChi`, `crossChi_boundarySig` |
| Algorithm 1 (`alg:rw-dp`, L759) & Theorem 1 (`thm:dp-correct`, L787) | `occurringSigs`, `card_occurringSigs_eq_two_pow_cutRank`, `dpTable`, `dpSopCount`, `dpTable_eq_card`, `dpSopCount_eq_sopCount` |
| Theorem 2 (`thm:sop-rw`, L816): `O(n r² 4^k)` DP time & `O(r 2^k)` / `O(n r 2^k)` space | `dpTableStateBound`, `dpTable_support_card_le`, `dpJoinOps`, `dpTotalSpace`, `dpWorkSpace`, `rankwidth_dp_sopCount`, `rankwidth_dp_sopCount_of_hasRankwidthLe` |
| Corollary 1 (`cor:lrw`, L845): linear rank-width specialization | `linearRankwidth_dp_sopCount` |
| §4.2 (`sec:fourier`, L849; `eq:residue-dft` L855, `eq:inverse-residue-dft` L868, `eq:inverse-dft` L888) | `residueDFT`, `residueDFT_eq_sum_omega`, `residueDFT_one_eq_sopSum`, `residueDFT_one_eq_mul_sopValue`, `sopCount_eq_inverseDFT`, `stdAddChar_mul_edgeCoeff_eq_neg_one_pow`, `fourierDPTable`, `fourierRootMode`, `fourierSopCount` |
| Theorem 3 (`thm:fourier-speedup`, L913): `O(n r 4^k poly(n) + r log r)` Fourier DP + Bluestein inverse DFT | `bluesteinIDFTProgram`, `eval_bluesteinIDFTProgram`, `countQueries_bluesteinIDFTProgram_le`, `fourier_rankwidth_dp_sopCount`, `fourier_rankwidth_dp_sopCount_of_hasRankwidthLe` |
| Lemma 3 (`lem:realize-any-graph`, L959): realizing any `Γ` as `G_{C_Γ}` | `realizeCircuit`, `realizeCircuit_isHCZ`, `realizeCircuit_length`, `realizeCircuit_boundaryCompatible`, `realizeCircuit_sopVariableGraph_iso` |
| Lemma 4 (`lem:blowup-widths`, L993): `rw(Γ_{h,t}) ≤ 1`, `lrw(Γ_{h,t}) ≥ h/3`, `tw(Γ_{h,t}) ≥ t-1` | `blowupBinaryTree`, `rankwidth_blowupBinaryTree_le_one`, `linearRankwidth_completeBinaryTreeGraph_ge`, `linearRankwidth_blowupBinaryTree_ge`, `treewidth_blowupBinaryTree_ge`, `blowupBinaryTree_widths` |
| Corollary 2 (`cor:separating-family`, L1013): separating circuit family `C_{h,t}` | `separatingCircuit`, `separatingCircuit_widths` |
| §6.1–6.2 (`sec:rw-fpt` L1046, `sec:clifford-t` L1050): FPT simulation for `{H, D_{α,β}, CZ}` & Clifford+T | `amplitude_eq_sopValue_of_isHTCZ`, `rankwidth_fpt_circuit_amplitude`, `rankwidth_fpt_htcz_amplitude` |
| §6.3 (`sec:feynmandd`, L1064): Tseitin WMC encoding & equivalence | `TseitinVar`, `edgeTseitinClauses`, `sopToCNF`, `sopToCNF_eval_iff`, `tseitinWeight`, `sopWeightedModelCount`, `sopWeightedModelCount_eq_sopSum`, `amplitude_eq_sopWeightedModelCount` |
| Lemma 5 (`lem:variable-to-incidence`, L1070): `tw(I(F_G)) ≤ max(tw(G), 3)` & Markov–Shi | `IncidenceVertex`, `varOccursInClause`, `varOccursInClause_iff_mem_clause`, `incidenceGraph`, `treewidth_incidenceGraph_le`, `treewidth_incidenceGraph_sopVariableGraph_le_contractionComplexity` |
| §6.3 (L1079): `K_n` rank-width vs. incidence-graph rank-width blow-up | `rankwidth_completeGraph_eq_one`, `rankwidth_incidenceGraph_completeGraph_ge` |
| Joint-hypothesis non-vacuity witnesses | `runningExample_joint_witness`, `separatingCircuit_and_completeGraph_witness` |
