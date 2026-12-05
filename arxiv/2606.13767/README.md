# Beyond LoRA: Is Sparsity-Induced Adaptation Better? (`arXiv:2606.13767v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions,
generalization bounds, optimization descent guarantees, and self-attention perturbation analysis
from Elijah Cadenhead, Cristian McGee, Xin Li, El Houcine Bergou, and Aritra Dutta, *"Beyond LoRA:
Is Sparsity-Induced Adaptation Better?"* (`arXiv:2606.13767v1`).

All definitions, theorems, repairs, and counterexamples live inside
`namespace Papers.arxiv_2606_13767`, compile with zero `sorry`, and depend exclusively on
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Beyond LoRA: Is Sparsity-Induced Adaptation Better?*
- **Author(s)**: Elijah Cadenhead, Cristian McGee, Xin Li, El Houcine Bergou, Aritra Dutta
- **Copyright**: Copyright © 2026 Elijah Cadenhead, Cristian McGee, Xin Li, El Houcine Bergou, Aritra Dutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13767 (`arXiv:2606.13767v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Scope**: Formalizes every mathematical definition, assumption, construction, algorithm step,
  lemma, proposition, theorem, corollary, and Table 1 bound compiled in `arXiv:2606.13767v1`
  (`Sections/2-Background.tex`, `Sections/3-Theoretical_Insights.tex`, and
  `Sections/6-Appendix.tex`), including the three mathematical diagrams (`Images/new_fig.png`,
  `Images/AB_Component_Collapse.png`, `Images/Sparse_Figure_Final.png`). Empirical accuracy
  tables, training hyperparameters, and loss-landscape / cosine-similarity plots
  (`\S 4`–`\S 5`, `\S 6.5`–`\S 6.7`) report numerical experiments rather than mathematical
  theorems and are outside the scope of the Lean formalization.
- **Statement Discrepancies & Repairs**: Three statement discrepancies in the compiled source are
  refuted by explicit counterexamples and proved in sharply repaired form under standard Lean
  axioms; see [Formalization Notes](#formalization-notes) for exact citations and formal witnesses.
- **Domain Hypotheses Made Explicit**:
  - `prop:c3la` (`c3la_covers_all_columns`, `c3la_covers_all_weights`) makes explicit the
    non-degeneracy conditions `1 \le k`, `1 \le r`, and `k \le E` (epochs).
  - `thm:paca_thm` and `thm:cla_paca_thm` (`paca_loss_descent`, `cla_loss_descent`) model one
    gradient-descent step on a fixed mini-batch/objective `f : LayerWeightsL2 L d \to \mathbb{R}`.
  - `thm:attn_head` establishes the spectral perturbation bound for `attnHead` generally and
    proves explicit `1/2`-Lipschitzness of `Matrix.rowSoftmax` and local `LipschitzOnWith`
    regularity on bounded inputs `Metric.closedBall 0 R` (`attnHead_nonvacuous_lipschitzOnWith`,
    requiring `0 < d_k`).
  - `Theorem:Information_Generalization_Error` (`information_generalization_error`) makes
    explicit measurability, integrability of the generalization error, and finiteness of
    `mutualInfoRV W N P`; $c^3$LA DPI preservation (`c3la_mutualInfoRV_eq`) includes `k * r \le m_i`.

## Module Map

| File | Contents & Key Declarations |
| :--- | :--- |
| [`Papers/arxiv-2606.13767.lean`](Papers/arxiv_2606_13767/) | Root module publicly importing all seven formalization leaves. |
| [`Defs.lean`](Papers/arxiv_2606_13767/Defs.lean) | FFN evaluation (`ffnEval`), `empiricalRisk`, `trueRisk`, `generalizationError`, standing assumptions, PEFT parameterizations (`loraLayerUpdate`, `colaLayerUpdate`, `claLayerUpdate`, `c3laLayerUpdate`, `colSelectMatrix`, `gatherVec`, `prefixColumnMask` via `Matrix.rowBlockProj`), repaired and literal recursive terms (`pFactor`, `hFactor`, `fOffsetTerm`, `phiDeltaW`, `phiW0`), and attention components (`qkvLinear`, `attnQKVNonlin` using `Matrix.rowSoftmax`, `attnHead`). |
| [`GeneralizationBounds.lean`](Papers/arxiv_2606_13767/GeneralizationBounds.lean) | Appendix inequalities (`mat_add_mulVec_norm_le`, `mat_mulVec_norm_le_spectralNorm`, `lipschitz_activation_zero_bound`), repaired nonlinear generalization bound (`nonlinearGenBound`, `nonlinearGenBound_nonvacuous`), linear and one-layer cases (`linearGenBound`, `oneLayerLinearGenBound`), zero-perturbation tightness (`generalizationError_eq_of_delta_zero`), and literal counterexamples (`pFactorLiteral_counterexample`, `hFactorLiteral_counterexample`, `phiW0Literal_counterexample`). |
| [`AttentionAndDescent.lean`](Papers/arxiv_2606_13767/AttentionAndDescent.lean) | Circulant column and weight coverage (`c3la_covers_all_columns`, `c3la_covers_all_weights`), Algorithms 1–4 (`claStep`, `rclaStep`, `c3laStep`, `c3laChainMerge`, `rc3laStep`, `rc3laChainMerge`), sparse gather equivalence (`colSelectMatrix_mulVec_eq_gatherVec`, `sparse_forward_equiv`, `cla_forward_eq_gather`), and PaCA/cLA descent (`paca_loss_descent`, `cla_weight_update_eq`, `cla_loss_descent`, `cla_stepsize_equiv`, `paca_cla_nonvacuous_quadratic`) using `Matrix.rowBlockProj`. |
| [`AttentionBounds.lean`](Papers/arxiv_2606_13767/AttentionBounds.lean) | Schur inequality (`spectralNorm_le_sqrt_l1_mul_linfty`), `Matrix.rowSoftmax` operator and spectral-norm bounds (`spectralNorm_rowSoftmax_le`, `rowSoftmax_lipschitzWith_half`), QKV concatenation bound (`spectralNorm_qkvConcat_le`), and attention head bounds (`attn_head_update_bound`, `attn_head_update_bound_blocks`, `attnHead_nonvacuous_lipschitzOnWith`, `attnHead_nonvacuous_witness`). |
| [`PacBayesPosterior.lean`](Papers/arxiv_2606_13767/PacBayesPosterior.lean) | Gaussian weight prior concentration (`gaussianWeightsPrior_spectralNorm_ball_ge`) and shifted-truncated posterior construction, support, and KL identity (`shiftedTruncatedPosterior`, `isProbabilityMeasure_shiftedTruncatedPosterior`, `ae_mem_ball_shiftedTruncatedPosterior`, `klDiv_shiftedTruncatedPosterior_eq`). |
| [`PacBayesBounds.lean`](Papers/arxiv_2606_13767/PacBayesBounds.lean) | Repaired PAC-Bayes and PAC-Extension bounds (`pac_bayes_generalization_bound`, `pac_extension_bound`), counterexamples (`pacBayes_literal_counterexample`, `pacBayes_unbounded_lipschitz_counterexample`), and `L = 2` nonlinear ReLU joint witness (`pac_bayes_nonvacuous`). |
| [`InformationBounds.lean`](Papers/arxiv_2606_13767/InformationBounds.lean) | Matrix rank subadditivity (`rank_finset_sum_le`, `rank_sum_le`), DPI invariance (`mutualInfoRV_map_le`, `mutualInfoRV_leftInverse_eq`, `mutualInfoRV_equiv_eq`), Xu--Raginsky bound (`information_generalization_error`, `information_generalization_error_nonvacuous`), finite-support bound (`mutualInfoRV_le_mul_log_two`, `information_gen_bound_of_card`), Table 1 / Appendix `(a)`–`(f)` bounds for LoRA/LoRA+, Asym-LoRA, cLA, $c^3$LA, CoLA, RAC-LoRA, and PaCA (`lora_generalizationError_bound`, `asymLora_generalizationError_bound`, `cla_generalizationError_bound`, `c3la_generalizationError_bound`, `cola_generalizationError_bound`, `rac_generalizationError_bound`, `paca_generalizationError_bound`), and `paca_missing_sqrt_counterexample`. |
| [Formalization Notes](#formalization-notes) | Statement discrepancies, formal counterexamples, and repaired theorems. |

## Formalization Notes

This file records the mathematical statement discrepancies identified while formalizing
Elijah Cadenhead, Cristian McGee, Xin Li, El Houcine Bergou, and Aritra Dutta, *"Beyond LoRA:
Is Sparsity-Induced Adaptation Better?"* (`arXiv:2606.13767v1`). Each item below is witnessed by
a formal counterexample proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2606_13767`, alongside the corresponding sharp repair.

### 1. Index and Summation Discrepancies in Theorem 1

* **Source locations**: `Sections/3-Theoretical_Insights.tex:89-108` and
  `Sections/6-Appendix.tex:688-707` (Theorem 1, `arXiv:2606.13767v1`).
* **Discrepancies**:
  1. In the definition of `P(i, j)` (`Sections/3-Theoretical_Insights.tex:99-100`,
     `Sections/6-Appendix.tex:698-699`), both parity branches print `2^{L-1}` in the
     floor-division denominator instead of `2^{L-j}` as used in the inductive tree-collapse
     derivation (`Sections/6-Appendix.tex:930-931`).
  2. In the definition of `H(i, j)` (`Sections/3-Theoretical_Insights.tex:104-106`,
     `Sections/6-Appendix.tex:703-705`), the odd and even parity branches are swapped, pairing odd
     parity with `\|\Delta W^{L-j+1}\|_2` rather than `\|W_0^{L-j+1}\|_2`.
  3. In `\Phi_{\mathbf{W}_0}` (`Sections/3-Theoretical_Insights.tex:92`,
     `Sections/6-Appendix.tex:691`), the lower index `i = 3` is omitted from
     `\sum_{i \neq 2^a : a \in [L]}^{2^L - 1} F(i)` (present in `Sections/6-Appendix.tex:1015`).
     Interpreting the lower index from `i = 1` or `i = 2` introduces spurious offset terms `F(1)`
     (where `\psi(1) = 0`) and `F(2)` (where `2 = 2^1`).
* **Formal counterexamples and repair** (`Papers/arxiv-2606.13767/GeneralizationBounds.lean`):
  * `Papers.arxiv_2606_13767.pFactorLiteral_counterexample` refutes the literal `2^{L-1}` formula
    (yielding `-100 < -98` on a 2-layer linear network satisfying all standing assumptions).
  * `Papers.arxiv_2606_13767.hFactorLiteral_counterexample` refutes the literal `H(i, j)` parity
    assignment (yielding `-98 < -80`).
  * `Papers.arxiv_2606_13767.phiW0Literal_counterexample` refutes consistency of the
    unbounded lower index `i \ge 1` in `\Phi_{\mathbf{W}_0}` with the Appendix derivation
    (`Sections/6-Appendix.tex:1015`, starting at `i = 3`) and the zero-baseline tightness
    symmetry (`W_0 = 0 \implies \Phi_{\mathbf{W}_0} = 0` in `Sections/6-Appendix.tex:1115-1135`),
    exhibiting `0 < \Phi_{\mathbf{W}_0}^{\mathrm{lit}}` while `W_0 = 0` and the actual
    generalization difference vanish.
  * `Papers.arxiv_2606_13767.nonlinearGenBound` proves the repaired bound using the exact
    `2^{L-j}` (`pFactor`), parity-aligned `H(i, j)` (`hFactor`), and `i \in [3, 2^L - 1]`
    (`phiW0`) definitions.

### 2. Omitted Hypotheses in Theorem 5

* **Source location**: `Sections/6-Appendix.tex:1321-1325` (Theorem 5,
  `arXiv:2606.13767v1`), adapting Li & Zhang (2021, Theorem 4.1).
* **Discrepancies**: The theorem statement cites Assumptions `ass:bounded feature vector`
  (`C \ge 1`), `assumption:lipchitz_1`, and `assumption:bounded_func`, omitting:
  1. the lower threshold `1 \le C_2` (or `4 L V C_2 \ge 1`), without which
     `\ln(4 L V C_2)` becomes negative and can shrink the radicand arbitrarily close to `0`
     (or negative) so the bound fails even when the radicand stays strictly positive; and
  2. loss nonnegativity (`0 \le \ell \le C_2`), positivity and range conditions
     (`0 < \epsilon`, `0 < \delta < 1/2`, `1 \le |N|`), Frobenius norm bounds
     `\|\Delta W^{(i)}\|_F \le Q_i`, and `1`-Lipschitz zero-preserving activations
     (`L_{\sigma_i} = 1`, `\sigma_i(0) = 0`).
* **Formal counterexamples and repair** (`Papers/arxiv-2606.13767/PacBayesBounds.lean`):
  * `Papers.arxiv_2606_13767.pacBayes_literal_counterexample` refutes the literal inequality
    when `4 L V C_2 < 1` (`C_2 = 1/8`, `L = 1`, `V = 1`, `4 L V C_2 = 1/2`, `\delta = 1/8`,
    `\epsilon = 1/1000`, `Q_0 = 1/1324`), where the radicand remains strictly positive
    (`0 < \mathrm{radicand} < 1/100`) and the RHS is `< 27/2000`, yet `G = 1/16` occurs with
    probability `1/2 > 2\delta = 1/4` (`1 - 2\delta = 3/4`).
  * `Papers.arxiv_2606_13767.pacBayes_unbounded_lipschitz_counterexample` refutes the literal
    inequality even under `1 \le C_2`, `4 L V C_2 \ge 1`, `[0, C_2]`-bounded loss, and
    `\sigma_i(0) = 0`, when `L_{\sigma_i} = 1` is omitted (`L_{\sigma_0} = 10^6`).
  * `Papers.arxiv_2606_13767.pac_bayes_generalization_bound` and
    `Papers.arxiv_2606_13767.pac_extension_bound` prove the repaired bounds under standard Lean
    axioms.

### 3. Omitted Square Root in Appendix PaCA Generalization Bound

* **Source location**: `Sections/6-Appendix.tex:1396` (item `(f)`, `arXiv:2606.13767v1`),
  contrasting with `Sections/3-Theoretical_Insights.tex:19` (Table 1)
  and `Sections/6-Appendix.tex:1372` (Lemma 1).
* **Discrepancy**: Item `(f)` states
  `\mathcal{G}(\mathcal{A}) \le \frac{2 r q \sigma^2 \ln 2 \sum_{i=1}^L n_i}{|N|}`, omitting the
  square root `\sqrt{\cdot}` that appears in Table 1 and in Lemma 1.
* **Formal counterexample and repair** (`Papers/arxiv-2606.13767/InformationBounds.lean`):
  * `Papers.arxiv_2606_13767.paca_missing_sqrt_counterexample` constructs a 1-sample (`|N| = 1`),
    1-layer, rank-1, 1-bit PaCA instance with `\sigma^2 = 1/4` whose expected generalization
    error is `1/2 > \ln(2)/2`.
  * `Papers.arxiv_2606_13767.paca_generalizationError_bound` proves the repaired square-root
    bound `\sqrt{2 r q \sigma^2 \ln 2 (\sum_{i=1}^L n_i) / |N|}` matching Table 1.
