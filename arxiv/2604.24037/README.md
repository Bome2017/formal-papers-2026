# Formalization of *A Limit Theory of Foundation Models* (`arXiv:2604.24037v1`)

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and
corollaries from *A Limit Theory of Foundation Models: A Mathematical Approach to Understanding
Emergent Intelligence and Scaling Laws* (`arXiv:2604.24037v1`), proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2604_24037`.

All formalizable compiled mathematical claims from Sections 3–7 and Appendices A–C of
`LLMlimit.tex` are proved under standard Lean axioms using shared
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Several statements in the source
preprint require sharper hypotheses, corrected constants, or modified exponents; each such
discrepancy is accompanied by a compiled counterexample theorem on genuine carriers and a sharp
amended theorem as documented in `## Formalization Notes`. Sections 8–9 (Tables 2–4 and Figures 2–13) present empirical training benchmarks and layerwise visualizations on The Pile, OpenWebText, SQuAD, GSM8K, DialogSum, and FairTranslate rather than mathematical theorems; architectural schemas from Figure 1 (`(a) GPT-1`, `(b) GPT-2`, and `(c) GPT-3`) are captured via the Post-LN, Pre-LN, and general block-iteration definitions in `Defs.lean` and analyzed in `FunctionalBlocks/Transformers.lean`, `LimitArchitecture/Convergence.lean`, and `ScalingLaws/`.

## Formalization Notes

The notes below record the source discrepancies identified while formalizing Jun Shu, Junxiong Jia,
Deyu Meng, and Zongben Xu, *"A Limit Theory of Foundation Models: A Mathematical Approach to
Understanding Emergent Intelligence and Scaling Laws"* (`arXiv:2604.24037v1`,
`LLMlimit.tex`), together with the compiled counterexamples and sharp
amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2604_24037`.

1. **Proposition 1 (TeX label `prop1`, `LLMlimit.tex`, lines 741–750)**
   - **Note**: Part (i) states `Lip(T) = ρ(T'(x*))` under `Lip(T) < 1` without assuming
     that `D` is bounded, closed, and convex and that the fixed point `x*` lies in `interior D`.
     Part (ii) claims `Lip(T) = sup_{x* ∈ Fix(T)} ρ(T'(x*))` at `Lip(T) ≤ 1`, and Part (iii)
     equates `Lip(T)` with `sup_{x ∈ D} ρ(T'(x))`.
   - **Counterexamples**:
     - Unbounded domain (`D = ℝ`): `Papers.arxiv_2604_24037.counterexample_prop1_unbounded`
       exhibits a `C¹` self-map with `Lip_ℝ(T) = 1/2 < 1` and unique fixed point `0`, yet
       `opSpectralRadius (fderiv ℝ T 0) = 0 < 1/2`.
     - Boundary case `Lip(T) = 1`: `Papers.arxiv_2604_24037.counterexample_prop1_ii_eq_one`
       exhibits a smooth map on the closed unit disk in `ℂ` with `Lip_D(T) = 1` and unique fixed
       point `0`, while `opSpectralRadius (fderiv ℝ T 0) = 1/2 < 1`.
     - Pointwise spectral radius supremum: `Papers.arxiv_2604_24037.counterexample_prop1_iii`
       shows that on `D = [0, 1]`, `T(x) = x² / 2` satisfies `⨆ x : D, ρ(T'(x)) = 1` while
       `lipNumber D T = 0`.
   - **Formalization**: On a bounded closed convex subset `D` with an interior fixed point and
     `lipNumber D T < 1`, `Papers.arxiv_2604_24037.lipNumber_eq_opSpectralRadius_fderiv_of_lt_one`
     establishes `lipNumber D T = opSpectralRadius (fderiv ℝ T x_star)` (with
     `Papers.arxiv_2604_24037.opSpectralRadius_fderiv_fixedPt_le_lipNumber` holding generally at
     interior fixed points); for `lubLip` of `C¹` maps on convex domains with nonempty interior,
     `Papers.arxiv_2604_24037.lubLip_eq_iSup_opNorm_fderiv` gives `L_D(T) = ⨆ x: interior D,
     ‖fderiv ℝ T x‖`.

2. **Appendix B.2 Lipschitz Dual Compactness (TeX label `dual`, `LLMlimit.tex`, lines 2606–2643)**
   - **Note**: While `norm_lipDualOp_eq` (`‖T_L^*‖ = L_D(T)`) and
     `opSpectralRadius_lipDualOp_eq` (`ρ(T_L^*) = Lip_D(T)`, lines 799–801 and 2575–2577) hold,
     Proposition (`LLMlimit.tex`, lines 2606–2608) states that the Lipschitz dual operator `T_L^*`
     is compact on the Lipschitz dual Banach space `D_L^*`. The proof in lines 2610–2640 shows
     relative compactness in the uniform (`C(D, ℝ)`) norm rather than the Lipschitz norm on `D_L^*`.
   - **Counterexample**: `Papers.arxiv_2604_24037.not_isCompactOperator_lipDualOp_id_Icc` proves
     on `D = [-1, 1]` (`Icc (-1) 1`) with basepoint `o = 0` that the identity Lipschitz dual
     operator `lipDualOp o hid` on `LipDualSpace D o` is not compact (via
     `FiniteDimensional.of_isCompactOperator_id` using linearly independent monomials
     `x ↦ x ^ (k + 1)`).
   - **Formalization**: `Papers.arxiv_2604_24037.isCompactOperator_toContinuousMap_comp_lipDualOp`
     proves that post-composing `lipDualOp` with the canonical embedding into `C(D, ℝ)` is a
     compact operator when `D` is compact.

3. **Example 1 (TeX label `ex2`, `LLMlimit.tex`, line 860)**
   - **Note**: Writes `Lip(T) = ρ(W) = √λ_max(Wᵀ W)` for linear maps `T(X) = W X`,
     identifying the spectral radius `ρ(W)` with the spectral norm `‖W‖₂`.
   - **Counterexample**: `Papers.arxiv_2604_24037.counterexample_ex1_nonnormal_lipNumber` takes
     the Jordan block `ex1NilpotentMatrix = !![0, 1; 0, 0]`, giving `lipNumber univ T = ρ(W) = 0`
     while `lubLip univ T = ‖W‖₂ = 1`.
   - **Formalization**: `Papers.arxiv_2604_24037.lipNumber_univ_linearBlock` (`Lip(T) = ρ(W)`),
     `Papers.arxiv_2604_24037.lubLip_univ_linearBlock` (`L(T) = ‖W‖₂`), and
     `Papers.arxiv_2604_24037.lipNumber_univ_linearBlock_of_isSymm` (`Lip(T) = ‖W‖₂` for
     symmetric `W`).

4. **Example 2 (TeX label `ex1`, `LLMlimit.tex`, lines 898–909)**
   - **Note**: Upper-bounds the Lip number of ReLU MLPs by products of spectral radii
     `ρ(W₂) ρ(W₁)` and `∏_k ρ(W_k)`.
   - **Counterexample**: `Papers.arxiv_2604_24037.counterexample_ex2_spectral_radius_product`
     gives `2 × 2` nilpotent matrices with `ρ(W₁) = ρ(W₂) = 0` whose two-layer ReLU MLP satisfies
     `lipNumber univ T = 1 > 0 = ρ(W₂) ρ(W₁)`.
   - **Formalization**: `Papers.arxiv_2604_24037.lubLip_univ_mlpBlock_le`,
     `Papers.arxiv_2604_24037.lipNumber_univ_mlpBlock_le`,
     `Papers.arxiv_2604_24037.lubLip_univ_deepMlpBlock_le`, and
     `Papers.arxiv_2604_24037.lipNumber_univ_deepMlpBlock_le` prove the exact spectral-norm
     product bounds `∏_k ‖W_k‖₂`.

5. **Self-Attention and Example 4 (TeX labels `eq5`, `attention`, `LLMlimit.tex`, lines 920, 944, 2167, 2187)**
   - **Note**: Line 2167 asserts `‖P Z‖_F ≤ ‖Z‖_F` for row-stochastic attention matrices
     `P` on `N × d` token matrices; lines 944 omit the output projection norm `‖W^O‖₂` in Example 4;
     lines 920, 944, and 2187 write `ρ(W)` in place of spectral norms `‖W‖₂`.
   - **Counterexamples**:
     - `Papers.arxiv_2604_24037.counterexample_row_stochastic_frob_le` exhibits a row-stochastic
       `2 × 2` matrix `P` and unit-Frobenius matrix `Z` with `‖P Z‖_F > ‖Z‖_F`.
     - `Papers.arxiv_2604_24037.counterexample_ex4_missing_output_projection_norm` exhibits
       `W^O = 2 I` giving multi-head Lipschitz constant `2 > 1` on bounded balls while the
       single-head bound without `‖W^O‖₂` equals `1`.
   - **Formalization**: `Papers.arxiv_2604_24037.lubLip_singleHeadAttention_closedBall_le_sqrt`
     (with `√N` row-stochastic bound),
     `Papers.arxiv_2604_24037.lubLip_singleHeadAttention_closedBall_le` (`N`-independent bound via
     centering at `P(0) = N⁻¹ 1 1ᵀ`), and
     `Papers.arxiv_2604_24037.lubLip_multiHeadAttention_closedBall_le` (including `‖W^O‖₂` and
     spectral norms).

6. **Lemma 5 (TeX label `ssss`, `LLMlimit.tex`, lines 2337–2364), Example 7 (TeX label `ex8`, line 1001), and Appendix A.2.4 (TeX label `prelayernorm`, lines 2390–2392)**
   - **Note**: Lemma 5 asserts that weak accretivity `m(-F) ≥ 0` implies
     `Lip(I + α F) ≤ 1` for small `α > 0` (claiming `m(-F) = 0 ⟹ L(I + h F) = 1` at line 2361),
     and Appendix A.2.4 applies this to Pre-LN blocks across `N` tokens on all of `TokenMatrix N d`
     without restricting away from constant-row shifts or including the `√N` LayerNorm Frobenius
     scaling (`‖rowLayerNorm X‖_F ≤ √N (‖γ‖_∞ √d + ‖β‖₂)`).
   - **Counterexamples**:
     - `Papers.arxiv_2604_24037.counterexample_lemma_ssss_weak_accretivity` shows for the `90°`
       planar rotation `skewRot2D` that `dahlquistNumber univ (-skewRot2D) = 0`, yet
       `lipNumber univ (I + α • skewRot2D) = √(1 + α²) > 1` for every `α > 0`.
     - `Papers.arxiv_2604_24037.not_dahlquistNumber_pos_univ_msa_ln` and
       `Papers.arxiv_2604_24037.not_dahlquistNumber_pos_univ_mlp_ln` prove that constant-row
       shift invariance of `rowLayerNorm` forces `dahlquistNumber univ (-(p.msa ∘ p.ln₁)) ≤ 0` and
       `dahlquistNumber univ (-(p.mlp ∘ p.ln₂)) ≤ 0` globally for every `0 < N, 0 < d` and weight
       choice `p`.
   - **Formalization**: Strict accretivity `0 < dahlquistNumber D (-F)` yields contractive residual
     steps (`Papers.arxiv_2604_24037.exists_residual_lubLip_lt_one_of_dahlquistNumber_pos`), and
     on a closed nontrivial invariant domain `D` removing constant-row shifts, scaled Pre-LN blocks
     contract (`Papers.arxiv_2604_24037.exists_scaled_preLNTransformerBlock_lipNumber_lt_one`,
     jointly witnessed on `rowSumSlice12 0 (1 / 2)` by
     `Papers.arxiv_2604_24037.strictAccretivePreLNWeights_nonvacuous`), alongside the explicit `√N`
     LayerNorm output bound `Papers.arxiv_2604_24037.norm_rowLayerNorm_le`.

7. **Theorems 3–5, Theorems 15–18, and Corollary 1 (TeX labels `th1a`, `th1b`, `th1c`, `thlip`, `th11`, `operator`, `LLMlimit.tex`, lines 1066–1125, 2657–2891)**
   - **Note**: Theorems 3, 15, and 16 state that `Lip_D(T) ≤ 1` is both necessary and
     sufficient for convergence of `T^[L] f₀`; Theorems 4, 5, 17, and 18 extend this equivalence to
     periodic finite-block compositions (with `α_i ∈ {0, 1}` fixed at `0` or `1`) and countable
     sequences `T_i → T` with summable `‖T_i - T‖`; Corollary 1 relies on global strict accretivity
     without accounting for constant-row shift invariance of `preLNTransformerBlock` on
     `Set.univ`.
   - **Counterexamples**:
     - Reflection at `Lip(T) = 1`: `Papers.arxiv_2604_24037.counterexample_thm1_sufficiency_reflection`,
       `Papers.arxiv_2604_24037.counterexample_thm2_fixedPoints_reflection`, and
       `Papers.arxiv_2604_24037.counterexample_thm3_sufficiency_reflection` (`T(x) = -x` on
       `[-1, 1]`) have `Lip(T) = 1`, fixed point `0`, and diverging iterates `(-1)^L`.
     - Nonlinear necessity and degenerate exponents:
       `Papers.arxiv_2604_24037.counterexample_thm1_necessity_nonlinear` (`x ↦ x²` on `[0, 1]`,
       where `Lip(T) = 2 > 1` yet all orbits converge to `0`),
       `Papers.arxiv_2604_24037.counterexample_thm3_necessity` (`T_0 = 0`, `T_k(x) = (-1)^k x`,
       where `archIterate T_seq L x = 0` for all `L ≥ 1` while `T_k` has no limit), and
       `Papers.arxiv_2604_24037.finiteBlockOp_false` (all binary exponents `false` yield `id`).
     - Global Pre-LN fixed-point non-uniqueness:
       `Papers.arxiv_2604_24037.preLNTransformerBlock_add_constRow` and
       `Papers.arxiv_2604_24037.not_existsUnique_fixedPt_preLN_univ` show that for `0 < N, 0 < d`
       no `preLNTransformerBlock p` can have a unique fixed point on all of `TokenMatrix N d`.
   - **Formalization**: Sufficiency holds under `Lip_D(T) < 1` or `γ`-SQNE (`γ > 0`) on compact /
     finite-dimensional domains (`Papers.arxiv_2604_24037.hasLimitOperator_const_of_sqne_isCompact`,
     `Papers.arxiv_2604_24037.hasLimitOperator_periodic_of_sqne_isCompact`,
     `Papers.arxiv_2604_24037.hasLimitOperator_countable_of_sqne_isCompact`, and GPT-2 Corollary 1
     variants `Papers.arxiv_2604_24037.gpt2_limitArchitecture_of_sqne_countable` and
     domain-restricted `Papers.arxiv_2604_24037.gpt2_limitArchitecture_of_strict_accretive_scaling`,
     jointly witnessed by `Papers.arxiv_2604_24037.gpt2_strictAccretive_nonvacuous`); necessity
     and peripheral-spectrum sufficiency hold for bounded linear operators
     (`Papers.arxiv_2604_24037.hasLimitOperator_linear_of_semisimple_projection`,
     `Papers.arxiv_2604_24037.opSpectralRadius_le_one_of_forall_hasLimitArchitecture`).

8. **Theorem 6 and Corollary 2 (TeX labels `the2`, `coro`, `LLMlimit.tex`, lines 1245–1306)**
   - **Note**: States emergent intelligence of gradient-descent limit architectures under
     right-continuity of `g` (`IsPerformanceLink g`) without assuming `ContinuousAt g E_inf` at the
     limiting excess risk `E_inf`, and relies on `0 < γ_min ≤ γ_k ≤ 1 / G` and explicit
     architecture error decay (`archError → 0`).
   - **Formalization**: `Papers.arxiv_2604_24037.emergent_intelligence_of_gd_limitArchitecture_slln`
     (and its GPT-2 specialization `Papers.arxiv_2604_24037.gpt2_emergent_intelligence_ae` in
     Corollary 2) establishes emergent intelligence using `0 < γ_min ≤ γ_k ≤ 1 / G`, explicit
     architecture error decay, SLLN (`almost_sure_empiricalRisk_tendsto_populationRisk`), and
     continuity `ContinuousAt g E_inf` at the limiting excess risk.

9. **Proposition 19 (TeX label `gd`, `LLMlimit.tex`, lines 3051–3057) and Theorem 7 (TeX label `th7`, lines 1334–1340)**
   - **Note**: States only the upper step-size bound `γ_k ≤ 1 / G` (allowing `γ_k = 0`) and
     assumes the performance link `g` is merely right-continuous (requiring `g` Lipschitz in
     Theorem 7 to transfer suboptimality decay into performance scaling).
   - **Counterexamples**: `Papers.arxiv_2604_24037.counterexample_prop_gd_zero_stepsize` and
     `Papers.arxiv_2604_24037.counterexample_thm5_zero_stepsize` exhibit `γ_k = 0` stalling
     away from `W*`; `Papers.arxiv_2604_24037.counterexample_thm5_discontinuous_link` exhibits a
     step-function right-continuous link `isPerformanceLink_step_lt` failing geometric rate
     transfer.
   - **Formalization**: `Papers.arxiv_2604_24037.gd_suboptimality_le_of_convex_smooth` and
     `Papers.arxiv_2604_24037.training_steps_scaling_law` require `0 < γ_min ≤ γ_k ≤ 1 / G` and
     Lipschitz continuity of `g` on `[0, ∞)`; `Papers.arxiv_2604_24037.training_steps_scaling_law_excessRisk`
     establishes the explicit geometric per-step rate `√(1 - γ_min * μ)` under `0 < γ_min ≤ γ_k ≤ 1 / G`
     and `μ`-strong convexity.

10. **Section 7.2 and Appendix C.1: Theorem 8, Theorem 21, and Theorem 22 (TeX labels `th8`, `aaaaa`, `LLMlimit.tex`, lines 1374, 3326, 3349–3350, 3463–3467)**
   - **Note**:
     - Line 1374 states that an `α`-averaged nonexpansive operator `(1 - α) I + α F` is `γ`-SQNE
       with `γ = α / (1 - α)` instead of `γ = (1 - α) / α`.
     - Lines 3326 and 3349–3350 write `m` in place of the block count `r` and omit `√r` in the
       intermediate bound before restoring it at line 3355.
     - Lines 3463–3467 claim residual monotonicity `‖T_k f_k - f_k‖ ≤ ‖T_{k-1} f_{k-1} - f_{k-1}‖`
       by equating `T_k f_{k-1}` with `f_k = T_{k-1} f_{k-1}`.
   - **Counterexamples**:
     - `Papers.arxiv_2604_24037.counterexample_averaged_sqne_gamma_inversion` shows at
       `α = 2/3` and `F(x) = -x` that `T(x) = -x/3` satisfies `(1/2)`-SQNE (`(1 - α)/α = 1/2`)
       while failing `2`-SQNE (`α/(1 - α) = 2`).
     - `Papers.arxiv_2604_24037.counterexample_countable_block_step_jump` exhibits `1`-SQNE
       contractions `T_seq k = if k < K then id else fun _ ↦ 0` (`K ≥ 1`) on `D = [-1, 1]`
       starting at `f_0 = 1`, where
       `(K + 1) * ‖T_K f_K - f_K‖² = K + 1 > 1 = ‖f_0 - f*‖² / γ`.
   - **Formalization**: `Papers.arxiv_2604_24037.isStronglyQuasiNonexpansiveOn_averaged` proves
     `(1 - α) / α`-SQNE, `Papers.arxiv_2604_24037.model_size_scaling_law_finite_blocks` tracks
     `√r`, `Papers.arxiv_2604_24037.model_size_scaling_law_countable` establishes the `O(P^{-1/2})`
     bound directly from the minimum squared residual along the trajectory without assuming
     stepwise residual antitonicity, and the concrete GPT-2 / overall scaling theorems
     (`Papers.arxiv_2604_24037.gpt2_model_size_scaling_law`,
     `Papers.arxiv_2604_24037.overall_scaling_law_of_gd_sqne_entropy`,
     `Papers.arxiv_2604_24037.gpt2_overall_scaling_law`, with non-constant witnesses
     `gpt2_model_size_scaling_law_nonvacuous`, `overall_scaling_law_nonvacuous`, and
     `gpt2_overall_scaling_law_nonvacuous`) formulate metric subregularity over per-input
     invariant slices `D x` (avoiding single-input `f*` collapse).

11. **Lemma 11 (TeX label `generalizationLemma`, `LLMlimit.tex`, line 3579), Theorem 9 (TeX label `th9`, line 1421), Remark C.1 (TeX label `notZeroRemark`, lines 3622–3624), and `log N` Exponent (lines 3609–3612)**
    - **Note**:
      - A misplaced closing parenthesis in Lemma 11, Theorem 9, and Remark C.1 multiplies the
        McDiarmid confidence term `2 G √(log(1/δ)/(2N))` by `4 c L₀ √(C_ℱ / N)`.
      - Remark C.1 writes `R̂(f) - inf_{f_W} R(f_W)` where agnostic ERM bounds require `R(f_0) -
        inf_{f_W} R(f_W)` (with `R(f_0) > inf R` possible even when `R̂(f_0) = 0` or on
        non-minimizing candidates).
      - Lines 3609–3612 ignore `N`-dependence of `C_ℱ = Θ(log N)`, which gives
        `N^{-1/2} (log N)^{3/2}` rather than `N^{-1/2} log N` before bounding by `N^{-1/4}` or
        `N^{-1/2}`.
    - **Counterexamples**:
      - `Papers.arxiv_2604_24037.counterexample_lemma_c4_parenthesis` exhibits a 2-point
        distribution on `Unit × ℝ` and singleton class (`C_ℱ → 0+`) where `|R(f₀) - R̂(f₀)| = 1/2`
        at `N = 1`, while the parenthesized bound vanishes as `C_ℱ → 0+`.
      - `Papers.arxiv_2604_24037.counterexample_thm7_nonrealizable_interpolator` exhibits a
        2-point Bernoulli distribution where `f₀ ≡ 0 ∈ {0, 1}` has `excessRisk = 1/2`.
    - **Formalization**: `Papers.arxiv_2604_24037.pac_generalization_inv_sq_entropy` separates the
      McDiarmid confidence term cleanly outside the `√(C_ℱ / N)` entropy term,
      `Papers.arxiv_2604_24037.data_size_scaling_law_agnostic` and
      `Papers.arxiv_2604_24037.data_size_scaling_law_realizable_log_entropy` provide exact
      agnostic and `log N` rates, and `Papers.arxiv_2604_24037.inv_sqrt_log_le_const_inv_qtr`
      absorbs logarithmic factors into `O(N^{-1/4})` for `Papers.arxiv_2604_24037.gpt2_overall_scaling_law`.

12. **Appendix C.2.2–C.2.4 Covering Numbers: Theorem 23, Corollary 4, and Corollary 5 (TeX labels `theorem-coveringNumber`, `corollary:mlp-covering-number`, `corollary-transformer-covering`, `LLMlimit.tex`, lines 3694–4189)**
    - **Note**:
      - Lines 3696, 3824, and 3833 omit the outer cube and place mismatched exponents `1/3` /
        `2/3` on `(B_{kb}^Z B_{kb}^W)`, `α_k`, and `M_{2bk}`, whereas the sharp Lagrangian bound
        is `(∑_k α_k^{2/3} ∑_b (B_{kb}^Z B_{kb}^W M_{2bk})^{2/3})³` (`α_k = M_{1k}
        ∏_{j=k+1}^{K-1} M_{3j}`, `finiteDepthComplexity`).
      - Lines 3694 and 3976 formulate the infinite-depth tail product as `∏_{j=k+1}^∞ γ`, which
        vanishes identically for `γ ∈ (0, 1)` rather than matching the finite-depth product
        `∏_{j=k+1}^K γ`.
      - Line 3841 states a uniform bound for the union class `⋃_{K ≥ 1} ℱ_K` without uniform
        output tail convergence across depth `K`.
      - Lines 3909–3915 bound `‖(W_{i1} - Ŵ_{i1})ᵀ‖_{2,∞}` via `I_n` without a `√n` factor.
      - Lines 4034, 4075, and 4150 assume only sublinearity `‖Π_norm(A)‖_* ≤ ‖A‖_*` rather than
        explicit unit-ball boundedness and `1`-Lipschitzness.
    - **Counterexamples**:
      - `Papers.arxiv_2604_24037.counterexample_uncubed_exponent_bound` disproves uncubed
        `R^{1/3} / ε²` covering entropy bounds at `K = 1`.
      - `Papers.arxiv_2604_24037.counterexample_literal_infinite_product_collapses` shows
        `∏_{j=k+1}^∞ γ = 0` while the ReLU MLP union class has positive covering entropy at `ε = γ/3`.
      - `Papers.arxiv_2604_24037.counterexample_union_without_tail_decay_sign_flip` and
        `Papers.arxiv_2604_24037.counterexample_union_without_tail_decay_dyadic` construct
        zero-complexity union classes with unbounded covering numbers when tail decay is omitted.
      - `Papers.arxiv_2604_24037.counterexample_mlp_identity_without_sqrt_n` verifies
        `‖D‖₂ = n > √n = ‖Dᵀ I_nᵀ‖_{2,∞}` for the all-ones matrix at `n ≥ 2`.
      - `Papers.arxiv_2604_24037.counterexample_transformer_id_normOp_unbounded` and
        `Papers.arxiv_2604_24037.counterexample_transformer_discontinuous_normOp` show
        sublinearity alone guarantees neither unit-ball boundedness nor `1`-Lipschitzness.
    - **Formalization**: `Papers.arxiv_2604_24037.lagrangian_optimal_allocation`,
      `Papers.arxiv_2604_24037.foundation_model_finite_depth_covering`,
      `Papers.arxiv_2604_24037.foundation_model_limit_covering`, and
      `Papers.arxiv_2604_24037.foundation_model_union_covering` establish the exact cubed
      Lagrangian bound and uniform tail-truncation union theorem;
      `Papers.arxiv_2604_24037.mlp_param_stability` and
      `Papers.arxiv_2604_24037.mlp_infinite_depth_union_covering` avoid the `√n` factor via a
      `Ŵ₂`-anchored decomposition; and `Papers.arxiv_2604_24037.unitBallRowProj` with
      `Papers.arxiv_2604_24037.transformer_finite_depth_covering`,
      `Papers.arxiv_2604_24037.transformer_exp_decay_covering`,
      `Papers.arxiv_2604_24037.transformerInfiniteDepthUnionClass`,
      `Papers.arxiv_2604_24037.norm_transformer_evalLayers_tail_le`,
      `Papers.arxiv_2604_24037.transformer_infinite_depth_union_covering`,
      `Papers.arxiv_2604_24037.transformer_infinite_depth_inv_sq_covering`,
      `Papers.arxiv_2604_24037.transformer_finite_depth_data_scaling_law`, and
      `Papers.arxiv_2604_24037.transformer_data_scaling_law` formalize `1`-Lipschitz unit-ball
      row projection, finite-depth and infinite-depth union Transformer covering bounds, and PAC
      data-size scaling.

## Source & Attribution

- **Title**: *A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent Intelligence and Scaling Laws*
- **Author(s)**: Jun Shu, Junxiong Jia, Deyu Meng, Zongben Xu
- **Copyright**: Copyright © 2026 Jun Shu, Junxiong Jia, Deyu Meng, Zongben Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24037 (`arXiv:2604.24037v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv-2604.24037.lean`](Papers/arxiv_2604_24037/): Root export module re-exporting all 18 submodules below.
- [`Defs.lean`](Papers/arxiv_2604_24037/Defs.lean): Architecture iteration (`archIterate`, `hetArchIterate`, `liftBlock`,
  `totalParamCount`), statistical risk (`empiricalRisk`, `populationRisk`, `excessRisk`), emergent
  intelligence and scaling law definitions (`HasEmergentIntelligence`, `DisplaysEmergentIntelligence`,
  `IsNeuralScalingLaw`, `error_decomposition`), limit architectures (`HasLimitArchitecture`,
  `HasLimitOperator`), empirical covering numbers (`empiricalCoveringNumber`), and neural functional
  block carriers (`TokenMatrix`, `linearBlock`, `mlpBlock`, `deepMlpBlock`, `softmaxVec`,
  `singleHeadAttention`, `multiHeadAttention`, `layerNorm`, `rowLayerNorm`, `postLNTransformerBlock`,
  `preLNTransformerBlock`, `gpt1Arch`, `gpt2Arch`).
- [`LipschitzNumbers.lean`](Papers/arxiv_2604_24037/LipschitzNumbers.lean): Restricted Lipschitz constants (`lubLip`,
  `glbLip`), Lip number (`lipNumber`), Fekete convergence, invariance under strong metric
  equivalence, contraction renorming (`renormedDist`), Banach contraction under `lipNumber < 1`,
  and Dahlquist numbers (`dahlquistNumber`).
- [`SpectralCalculus.lean`](Papers/arxiv_2604_24037/SpectralCalculus.lean): Operator spectral radius (`opSpectralRadius`),
  Gelfand formula, complexification invariance (`opSpectralRadius_complexify`), Fréchet derivative
  supremum formula (`lubLip_eq_iSup_opNorm_fderiv`), and amended Proposition 1(i)
  (`lipNumber_eq_opSpectralRadius_fderiv_of_lt_one`).
- [`Prop1Counterexamples.lean`](Papers/arxiv_2604_24037/Prop1Counterexamples.lean): Counterexamples to over-general claims
  in Proposition 1 (`counterexample_prop1_unbounded`, `counterexample_prop1_ii_eq_one`,
  `counterexample_prop1_iii`).
- [`LipschitzDual.lean`](Papers/arxiv_2604_24037/LipschitzDual.lean): Lipschitz dual space (`LipDualSpace`), Lipschitz dual
  operator (`lipDualOp`), Proposition 2 (`norm_lipDualOp_eq`, `opSpectralRadius_lipDualOp_eq`),
  Riesz spectral splitting (`rieszProjection_spectral_decomposition`), non-compactness on `D_L^*`
  (`not_isCompactOperator_lipDualOp_id_Icc`), and corrected Arzelà–Ascoli compactness into `C(D, ℝ)`
  (`isCompactOperator_toContinuousMap_comp_lipDualOp`).
- [`FunctionalBlocks/Basic.lean`](Papers/arxiv_2604_24037/FunctionalBlocks/Basic.lean): Lip numbers and sharp spectral-norm
  bounds for linear, ReLU MLP, LayerNorm, and residual blocks (Examples 1, 2, 5; Lemma 5), plus
  nilpotent and skew-rotation counterexamples (`counterexample_ex1_nonnormal_lipNumber`,
  `counterexample_ex2_spectral_radius_product`, `counterexample_lemma_ssss_weak_accretivity`).
- [`FunctionalBlocks/SelfAttention.lean`](Papers/arxiv_2604_24037/FunctionalBlocks/SelfAttention.lean): Euclidean
  `(1/2)`-Lipschitz bound for `softmaxVecLp`, local Frobenius-ball Lipschitz bounds and global
  unboundedness for single-head and multi-head self-attention (Examples 3–4, Appendix A.2.1), plus
  `counterexample_row_stochastic_frob_le` and `counterexample_ex4_missing_output_projection_norm`.
- [`FunctionalBlocks/Transformers.lean`](Papers/arxiv_2604_24037/FunctionalBlocks/Transformers.lean): Global
  non-Lipschitzness of Post-LN Transformers and GPT-1 (Examples 6, 8), global shift-invariance
  obstructions (`not_dahlquistNumber_pos_univ_msa_ln`, `not_dahlquistNumber_pos_univ_mlp_ln`,
  `preLNTransformerBlock_add_constRow`), and global Lipschitzness / Lip-number bounds and
  domain-restricted strict-accretive scaling for Pre-LN Transformers and GPT-2 (Examples 7, 9,
  `exists_scaled_preLNTransformerBlock_lipNumber_lt_one`, `strictAccretivePreLNWeights_nonvacuous`).
- [`LimitArchitecture/FixedPoints.lean`](Papers/arxiv_2604_24037/LimitArchitecture/FixedPoints.lean): Appendix B.1 fixed-point
  theorems (Browder–Göhde–Kirk, Ray converse, Xu demiclosedness, Reich orthogonality, Tan–Xu),
  Section 5.1 / Appendix B.3.1 single-operator convergence via `γ`-SQNE and linear peripheral
  spectrum, and reflection/nonlinear counterexamples (`counterexample_thm1_sufficiency_reflection`,
  `counterexample_thm1_necessity_nonlinear`).
- [`LimitArchitecture/Convergence.lean`](Papers/arxiv_2604_24037/LimitArchitecture/Convergence.lean): Finite-block and
  countable-block limit architecture theorems (Theorems 4–5, Theorems 17–18), Remark 2(iii)
  infinite operator products, global fixed-point non-uniqueness (`not_existsUnique_fixedPt_preLN_univ`),
  GPT-2 Corollary 1 instantiations (`gpt2_limitArchitecture_of_sqne_countable`, domain-restricted
  `gpt2_limitArchitecture_of_strict_accretive_scaling`, `gpt2_strictAccretive_nonvacuous`),
  Theorem 6 / Corollary 2 emergent intelligence proofs
  (`emergent_intelligence_of_gd_limitArchitecture_slln`, `gpt2_emergent_intelligence_ae`),
  Proposition 19 GD convergence, and counterexamples (`counterexample_thm2_fixedPoints_reflection`,
  `counterexample_thm3_necessity`, `counterexample_thm3_sufficiency_reflection`,
  `counterexample_prop_gd_zero_stepsize`).
- [`CoveringNumbers.lean`](Papers/arxiv_2604_24037/CoveringNumbers.lean) and [`CoveringNumbers/Core.lean`](Papers/arxiv_2604_24037/CoveringNumbers/Core.lean),
  [`CoveringNumbers/MLP.lean`](Papers/arxiv_2604_24037/CoveringNumbers/MLP.lean),
  [`CoveringNumbers/Transformer.lean`](Papers/arxiv_2604_24037/CoveringNumbers/Transformer.lean),
  [`CoveringNumbers/Counterexamples.lean`](Papers/arxiv_2604_24037/CoveringNumbers/Counterexamples.lean): Appendix C.2.2–C.2.4
  covering number framework via dual Sudakov minoration and Maurey sparsification, cubed Lagrangian
  radius allocation, finite- and infinite-depth union MLP and Transformer covering classes and theorems
  (`transformerInfiniteDepthUnionClass`, `norm_transformer_evalLayers_tail_le`,
  `transformer_infinite_depth_union_covering`), exponentially decaying weight-bound complexity bounds,
  and 7 counterexamples.
- [`ScalingLaws/OptimizationAndModel.lean`](Papers/arxiv_2604_24037/ScalingLaws/OptimizationAndModel.lean): Section 7.1
  training-steps scaling law (`training_steps_scaling_law`, `training_steps_scaling_law_excessRisk`),
  Section 7.2 / Appendix C.1 `γ`-SQNE composition (`isStronglyQuasiNonexpansiveOn_averaged`,
  `isStronglyQuasiNonexpansiveOn_archIterate`), `O(P^{-1/2})` model-size scaling laws
  (`model_size_scaling_law_single`, `model_size_scaling_law_finite_blocks`,
  `model_size_scaling_law_countable`, `gpt2_model_size_scaling_law`,
  `gpt2_model_size_scaling_law_nonvacuous`), and counterexamples.
- [`ScalingLaws/GeneralizationEntropy.lean`](Papers/arxiv_2604_24037/ScalingLaws/GeneralizationEntropy.lean): Truncated
  Dudley entropy calculus, amended Lemma 11 (`pac_generalization_inv_sq_entropy`), Section 7.3
  Theorem 9 (`data_size_scaling_law_realizable`, `data_size_scaling_law_realizable_log_entropy`,
  `data_size_scaling_law_agnostic`), and counterexamples (`counterexample_lemma_c4_parenthesis`,
  `counterexample_thm7_nonrealizable_interpolator`).
- [`ScalingLaws/DataAndOverall.lean`](Papers/arxiv_2604_24037/ScalingLaws/DataAndOverall.lean): Shared generalization bound
  (`pacGeneralizationBound`), concrete MLP and exponentially decaying Transformer infinite-depth union
  and finite-depth data-size scaling theorems (`mlp_data_scaling_law`,
  `transformer_infinite_depth_inv_sq_covering`, `transformer_finite_depth_data_scaling_law`,
  `transformer_data_scaling_law`), logarithmic absorption (`inv_sqrt_log_le_const_inv_qtr`), and
  Section 7.4 Theorem 10 overall scaling laws (`overall_foundation_model_scaling_law`,
  `overall_scaling_law_of_gd_sqne_entropy`, `gpt2_overall_scaling_law`,
  `overall_scaling_law_nonvacuous`, `gpt2_overall_scaling_law_nonvacuous`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_24037'
lake exe axioms --module 'Papers.arxiv_2604_24037'
```
