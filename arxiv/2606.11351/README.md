# MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing and Communication

## Formalization Notes

The notes below record four mathematical discrepancies found in the compiled LaTeX source (`Main_V5.tex`) of Bodhibrata Mukhopadhyay, Sajid Ahmed, and Mohamed-Slim Alouini, *MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing and Communication* (`arXiv:2606.11351v1`), together with compiling Lean 4 counterexamples on strictly positive definite matrices and proved amended statements in `Papers.arxiv_2606_11351.WitnessesAndErrata`.

---

### 1. Final Constellation Symbol Assignment in Algorithm 1 (`S_L = R` vs. `S_L = R^{1/2}`)

- **Source location**: `arXiv:2606.11351v1` (`Main_V5.tex`), Section III, line 229 and Algorithm 1, line 5 (source line 332).
- **Note**: For `k = 1, ..., L - 1`, Algorithm 1 assigns the matrix square root `S_k = Z_k^{1/2}` so that the transmitted waveform `X_k = Φ S_k` (with `Φᵀ Φ = I_N`) has covariance `X_kᵀ X_k = Z_k`, unit total transmit power `‖X_k‖_F^2 = tr(Z_k) = tr(R) = 1`, and the same beampattern as `R`. In line 5 of Algorithm 1 (and the accompanying prose in Section III), however, the `L`-th symbol is assigned directly as `S_L = R` rather than `S_L = R^{1/2}`. Whenever `R^2 ≠ R` (for example, any unit-trace matrix on `N ≥ 2` antennas), setting `S_L = R` yields transmitted covariance `(Φ R)ᵀ (Φ R) = R^2 ≠ R`, reduces total transmit power to `tr(R^2) < 1`, and alters the radar beampattern.
- **Lean counterexample (`erratum1_algo1_last_symbol_disproof`)**: For `N = 3`, `R = (1/3) I_3` (`R.PosDef`, `R.trace = 1`), and `Φ = I_3` (`Φᵀ * Φ = 1`), `synthWaveform Φ R` satisfies `(synthWaveform Φ R)ᵀ * synthWaveform Φ R ≠ R`, `‖synthWaveform Φ R‖_F^2 ≠ 1`, and `beampattern (synthWaveform Φ R * synthWaveform Φ R) 0 ≠ beampattern R 0`.
- **Amended statement (`erratum1_algo1_last_symbol_repaired`)**: Defining `mjsacConstellationSymbol` at index `L - 1` as `CFC.sqrt R` (`R^{1/2}`) recovers `(synthWaveform Φ S_L)ᵀ * synthWaveform Φ S_L = R`, `‖synthWaveform Φ S_L‖_F^2 = 1`, and `beampattern (S_L * S_L) θ = beampattern R θ` for every angle `θ`.

---

### 2. McCormick Box Bounds Configured as `α = 1, β = 1` in Section IV

- **Source location**: `arXiv:2606.11351v1` (`Main_V5.tex`), Section IV, source line 399.
- **Note**: Section IV states that `α` and `β` in the McCormick relaxation are both set to `1` (`α = 1, β = 1`) because each entry of `Z_k` is bounded in magnitude by `1` under unit transmit power (`tr(R) = 1`). Setting both the lower bound `α` and upper bound `β` equal to `1` instead of `[α, β] = [-1, 1]` collapses the box `[α, β]` to the singleton `{1}`:
  1. For any `N ≥ 2` unit-trace PSD matrix `R`, diagonal entries satisfy `Z_k(p,p) = R(p,p) ≤ 1` and cannot all equal `1`, rendering the box-constrained McCormick feasible set empty.
  2. Even when the explicit box constraint is omitted so that only the three McCormick inequalities are retained, setting `α = β = 1` forces `w(p,q) = 2 Z_k(p,q) - 1 ≤ Z_k(p,q)^2` everywhere, turning the relaxation from an upper bound into a strict underestimator whenever `Z_k(p,q) ≠ 1`.
- **Lean counterexample (`erratum2_mccormick_unit_box_disproof`)**: For `N = 3` and `R = (1/3) I_3` (`R.PosDef`, `R.trace = 1`), no `p ∈ mjsacMcCormickFeasible R 1 1` satisfies `1 ≤ p.2 i j ≤ 1`, and `mjsacMcCormickObjective 1 R Fin.elim0 (R, W) < mjsacSeqExpandedObjective 1 R Fin.elim0 R` for the unique feasible lift `W = 2 R - 1`.
- **Amended statement (`erratum2_mccormick_unit_box_repaired`)**: Using the symmetric unit-trace bounds `α = -1, β = 1`, every `Z ∈ beampatternSpectrahedron R` satisfies `-1 ≤ Z i j ≤ 1`, `mjsacMcCormickObjective k R prev` attains a global maximum on `mjsacMcCormickFeasible R (-1) 1` at every step `k`, and the optimal McCormick objective upper-bounds `mjsacSeqExpandedObjective k R prev Z` for all feasible `Z`.

---

### 3. Box Constraint Placed on Lifted Variable `w(i)` Instead of Matrix Entry `Z_k(p,q)` in Eq. (10c)

- **Source location**: `arXiv:2606.11351v1` (`Main_V5.tex`), Section III, Eq. (10c) (`\eqref{Eq:relax_oneterm_obj_const_2}`, source line 306) and source line 309.
- **Note**: Eq. (10c) writes the variable box constraint as `α ≤ w(i) ≤ β` on the auxiliary variable `w(i)` approximating `Z_k(p,q)^2`, rather than `α ≤ Z_k(p,q) ≤ β` on the matrix entries, and line 309 states that the three McCormick inequalities already confine `w(i)` to `[α, β]`. In fact:
  1. When `Z_k(p,q) ∈ [α, β]`, its square `Z_k(p,q)^2` ranges over `[0, max(α^2, β^2)]` (if `0 ∈ [α, β]`) or `[min(α^2, β^2), max(α^2, β^2)]` (otherwise), which need not lie inside `[α, β]` whenever `max(α^2, β^2) > β` or `α, β < 0`. Imposing `α ≤ w(i) ≤ β` cuts off the exact lift `w(i) = Z_k(p,q)^2` (and renders the problem infeasible when `β < 0`).
  2. When `α < β`, the three McCormick inequalities in Eq. (10b) automatically imply `α ≤ Z_k(p,q) ≤ β` and confine `w(i)` to `[min(α^2, α β, β^2), max(α^2, β^2)]`, not `[α, β]`.
- **Lean counterexample (`erratum3_mccormick_w_box_disproof`)**: For `N = 2`, `R = diag(2, 1)` (`R.PosDef`), and valid entry bounds `[-2, 2]`, the exact square lift `(R, R^{\circ 2})` belongs to `mjsacMcCormickFeasible R (-2) 2`, yet `W 0 0 = 4` violates `W 0 0 ≤ 2`.
- **Amended statement (`erratum3_mccormick_z_box_repaired`)**: Placing the box constraint `α ≤ Z_k(p,q) ≤ β` (`α < β`) on `Z_k(p,q)` alongside the three McCormick inequalities automatically confines `W p q` to `[min (α ^ 2) (min (α * β) (β ^ 2)), max (α ^ 2) (β ^ 2)]` and preserves feasibility of `(Z, Z^{\circ 2})` for every `Z ∈ beampatternSpectrahedron R` with entries in `[α, β]`.

---

### 4. Per-Symbol Transmitted Waveform Covariance in Section II (`R` vs. `R_i`)

- **Source location**: `arXiv:2606.11351v1` (`Main_V5.tex`), Section II, source line 180.
- **Note**: Section II defines the `i`-th constellation symbol by `S_i = R_i^{1/2}` (where `R_i = Z_i` are distinct covariance matrices sharing the beampattern of `R`) and the transmitted waveform by `Φ S_i` (with `Φᵀ Φ = I_N`), then states that `(Φ S_i)ᵀ Φ S_i = R` for all `i`. Since `S_i` is symmetric positive semidefinite and `Φᵀ Φ = I_N`, the covariance matrix of the `i`-th transmitted waveform is `(Φ S_i)ᵀ (Φ S_i) = S_iᵀ (Φᵀ Φ) S_i = R_i` (with `R_L = R`), which differs across distinct symbols `i ≠ j` while preserving the radar beampattern `a(θ)ᴴ R_i a(θ) = a(θ)ᴴ R a(θ)` at every angle `θ`.
- **Lean counterexample (`erratum4_symbol_covariance_disproof`)**: On the `3 × 3` 3-symbol constellation (`witnessR₀`, `witnessIterate`) with `Φ = I_3`, the transmitted waveform for symbol `0` satisfies `(synthWaveform Φ S₀)ᵀ * synthWaveform Φ S₀ ≠ witnessR₀`.
- **Amended statement (`erratum4_symbol_covariance_repaired`)**: For every column-orthonormal `Φ` (`Φᵀ * Φ = 1`) and every sequential MJSAC iterate family `Z`, the `i`-th transmitted waveform has covariance `(synthWaveform Φ S_i)ᵀ * synthWaveform Φ S_i = R_i` (where `R_i = Z_i` for `i < L - 1` and `R_{L-1} = R`), `R_i ∈ beampatternSpectrahedron R`, and `beampattern R_i θ = beampattern R θ` for every angle `θ`.

## Source & Attribution

- **Title**: *MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing and Communication*
- **Author(s)**: Bodhibrata Mukhopadhyay, Sajid Ahmed, Mohamed-Slim Alouini
- **Copyright**: Copyright © 2026 Bodhibrata Mukhopadhyay, Sajid Ahmed, Mohamed-Slim Alouini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11351 (`arXiv:2606.11351v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Formalization Scope

This formalization covers **arXiv:2606.11351v1** (*MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing and Communication* by Bodhibrata Mukhopadhyay, Sajid Ahmed, and Mohamed-Slim Alouini), placed in `namespace Papers.arxiv_2606_11351` and backed by reusable continuous McCormick envelope and quadratic relaxation theory in `PaperLib.Optimization.McCormick.Envelope` and `PaperLib.Optimization.McCormick.QuadraticProgram`.

### Scope

- **Deductive scope**: All theoretical definitions, optimization problems, convex relaxation inequalities, convergence and boundedness results, angular power conservation identities, worst-case semidefinite programming (SDP) complexity formulas, non-degenerate constellation witnesses, and amended statements from `arXiv:2606.11351v1` are formalized in Lean 4.
- **Explicit non-formalized / contextual scope**:
  - Empirical Monte-Carlo symbol-error-rate (SER) simulations and numerical solver runs in Section IV (Figures 2(a)–(c) and empirical heatmaps in Figures 3(a)–(b)) are numerical experiments outside deductive theorem-proving scope; however, the underlying Frobenius separation upper bound $\|S_i - S_j\|_F \le \sqrt{2}$ governing Figure 3 and the three-lobe directional beampattern target mask and angular power conservation identity governing Figure 1 are proved formally.
  - Section III-A's narrative citation to interior-point convergence on general convex SDPs is cited as standard optimization background; for the sequential MJSAC subproblems themselves, compactness, global attainment, topological frontier attainment, and boundedness/subsequential convergence of iterates are proved directly.

---

## Section-to-Module Mapping

| Source Location (`arXiv:2606.11351v1`) | Mathematical Content | Lean 4 Module(s) |
|:--- |:--- |:--- |
| General McCormick envelope & separable QP theory | Bilinear and univariate square McCormick envelopes, concavity/convexity, compactness, global attainment, overestimation gap, corner exactness, frontier attainment | `PaperLib.Optimization.McCormick.Envelope`, `PaperLib.Optimization.McCormick.QuadraticProgram` |
| Section II (`\eqref{Eq:Signal_model}`–`\eqref{Eq:detector}`) | ULA steering vector `a(θ)`, flat-fading channel `h`, waveform synthesis `Φ * S`, covariance & unit power recovery, ML detection metric, isometry of `Φ`, per-symbol covariance note | `Papers.arxiv_2606_11351.SignalModel`, `WitnessesAndErrata` |
| Section III (`\eqref{Eq:Original_opt_plb}`–`\eqref{Eq:One_Term_opt_plb_V2}`) | Subdiagonal trace matrices `D_m`, radar beampattern cosine expansion & trace invariance, beampattern-invariant spectrahedron, explicit LMI realization, entrywise & Frobenius bounds, `≤ √2` constellation separation, joint and sequential MJSAC objectives | `Papers.arxiv_2606_11351.SignalModel`, `SpectrahedronDesign` |
| Section III (`\eqref{Eq:relax_McCormick}`, Algorithm 1, Section III-A) | McCormick-relaxed subproblem feasibility and linear objective, global & frontier attainment, `N^2 (β - α)^2 / 4` approximation gap, corner exactness, sequential MJSAC iterates, `S_i` symbol generation (`S_L = R^{1/2}`), boundedness & subsequential convergence | `Papers.arxiv_2606_11351.McCormickAlgorithm`, `WitnessesAndErrata` |
| Section IV & Figure 1 | Three-lobe directional mask on `[-70°, -50°] ∪ [-10°, 10°] ∪ [50°, 70°]`, angular power conservation `∫_{-1}^1 P(arcsin u) du = 2 tr(R)`, worst-case SDP complexity `O(4N^6 + 2N^7 + 8N^3)` and independence from `M` and `I_2` | `Papers.arxiv_2606_11351.McCormickAlgorithm` |
| Non-degenerate witness & Formalization notes 1–4 | Explicit `3 × 3` 3-symbol constellation witness on `witnessR₀ > 0` (`tr = 1`) with closed-form PSD square roots and unique ML detection; formal counterexamples and repairs for 4 source discrepancies | `Papers.arxiv_2606_11351.WitnessesAndErrata` |
| Umbrella re-export | Re-exports all paper modules under `Papers.arxiv_2606_11351` | `Papers.arxiv_2606_11351` |

---

## Headline Formalized Results

1. **Beampattern Invariance & Spectrahedron Geometry** (`SignalModel`, `SpectrahedronDesign`):
   - `beampattern_eq_of_trace_subdiagMatrix_eq` and `beampattern_eq_of_mem_beampatternSpectrahedron`: any two real symmetric matrices sharing diagonal entries and `m`-th subdiagonal traces `(subdiagMatrix N m * Z).trace` produce identical radar beampatterns at every angle `θ`.
   - `mem_beampatternSpectrahedron_iff_mem_spectrahedron`, `convex_beampatternSpectrahedron`, and `isCompact_beampatternSpectrahedron`: explicit linear matrix inequality realization, convexity, and compactness of the feasible covariance set.
   - `frobenius_sub_le_sqrt_two_of_mem_beampatternSpectrahedron` and `frobenius_cfcSqrt_sub_le_sqrt_two`: for unit-trace `R ≽ 0`, every pair of feasible covariance matrices and their positive semidefinite square roots `S_i = Z_i^{1/2}` satisfy `‖Z_i - Z_j‖_F ≤ √2` and `‖S_i - S_j‖_F ≤ √2`.
2. **Sequential Quadratic Problem & McCormick Relaxation** (`SpectrahedronDesign`, `McCormickAlgorithm`):
   - `mjsacSeqObjective_eq_expanded`, `strictConvexOn_mjsacSeqObjective`, and `mem_frontier_of_isMaxOn_mjsacSeqObjective`: exact quadratic reformulation, strict convexity of the unrelaxed objective, and extreme-point/topological-frontier attainment.
   - `exists_isMaxOn_mjsacMcCormickObjective_unit_trace` and `mem_frontier_of_isMaxOn_mjsacMcCormickObjective`: global attainment over `[-1, 1]` and topological frontier attainment of McCormick maximizers.
   - `mjsacSeqExpandedObjective_le_of_isMaxOn_mjsacMcCormick`, `mjsacMcCormick_gap_le`, and `isMaxOn_mjsacSeqObjective_of_isMaxOn_mjsacMcCormick_corners`: relaxation dominance, `N^2 (β - α)^2 / 4` approximation bound, and exactness when all entries attain box endpoints `α` or `β`.
3. **Sequential Algorithm, Angular Power Conservation & Complexity** (`McCormickAlgorithm`):
   - `exists_isMJSACIterates_unit_trace`, `transpose_synthWaveform_mjsacConstellationSymbol`, `beampattern_mjsacConstellationSymbol_sq_eq`, and `mjsacIterates_bounded_and_tendsto_subseq`: existence of optimal sequential iterates, exact waveform covariance and unit transmit power recovery, beampattern invariance across all `L` symbols, and boundedness/subsequential convergence.
   - `integral_beampattern_arcsin_eq_two_mul_trace`: exact angular power conservation across spatial sine coordinates `u = sin θ ∈ [-1, 1]`.
   - `sdpComplexity_mjsac_paper_model`, `mjsacExactConeInnerComplexity_le_paper_poly`, and `mjsacComplexity_const_in_M_I₂`: worst-case interior-point iteration cost bounds and independence from frame length `M` and transmission count `I_2`.
4. **Non-Degenerate Intended-Domain Constellation Witness** (`WitnessesAndErrata`):
   - `exists_nondegenerate_mjsacConstellation_fin_three`: constructs an explicit strictly positive definite unit-trace `3 × 3` covariance matrix `witnessR₀`, solves the 2-step sequential McCormick relaxation on `[-1/3, 1/3]` in closed form, exhibits closed-form PSD square roots `witnessSqrtMat` for all 3 symbols, and proves strict pairwise distinctness of all 3 symbol matrices, unit waveform power, identical radar beampatterns, and unique ML detection.

---
