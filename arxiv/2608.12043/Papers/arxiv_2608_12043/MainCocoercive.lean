module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_12043.LeaveOneOutStability

import Mathlib.Tactic

/-!
# Main Convergence Rate of S-Dual-OHM Under Cocoercivity in Expectation (`arXiv:2608.12043`)

Formalizes the cross-term bound and main last-iterate convergence rate of Stochastic Dual-OHM
(`eqn:stochastic-Dual-OHM`) under unbiased bounded-variance stochastic oracles (Assumption 3.1)
and cocoercivity in expectation (Assumption 3.2), from Section 4.1 and Appendix A.3 of Yoon and
Loizou (`arXiv:2608.12043`):

- **Lemma 4.4** (`lemma:S-Dual-OHM-cross-term-expectation-bound`,
  `Papers.arxiv_2608_12043.sDualOHM_cross_term_expectation_bound`): uniform $N$-independent
  cross-term bound $\mathbb{E}[\langle e_{j-1}, \mathbb{T}(x_{N-1})\rangle]
  \le \frac{\alpha \sigma^2}{B}$.
- **Theorem 4.1** (`theorem:stochastic-Dual-OHM-cocoercive`,
  `Papers.arxiv_2608_12043.sDualOHM_cocoercive_rate`): last-iterate convergence rate
  $\left(\mathbb{E}[\|\mathbb{F}(x_{N-1})\|]\right)^2
    \le \mathbb{E}[\|\mathbb{F}(x_{N-1})\|^2]
    \le \frac{4\|x_0 - x_\star\|^2}{\alpha^2 N^2} + \frac{6\sigma^2}{B}$,
  the equivalent fixed-point residual bound
  (`Papers.arxiv_2608_12043.sDualOHM_fixedPoint_residual_rate`), and the
  $\mathcal{O}(\epsilon^{-3})$ oracle complexity guarantee
  (`Papers.arxiv_2608_12043.sDualOHM_cocoercive_complexity`).

## Main declarations

- `Papers.arxiv_2608_12043.sDualOHM_cross_term_expectation_bound`
- `Papers.arxiv_2608_12043.sDualOHM_cocoercive_rate`,
  `Papers.arxiv_2608_12043.sDualOHM_fixedPoint_residual_rate`,
  `Papers.arxiv_2608_12043.sDualOHM_cocoercive_complexity`

## Source correspondence

- Lemma 4.4 (`lemma:S-Dual-OHM-cross-term-expectation-bound`, `arxiv.tex`, lines 406–409 &
  953–975): `Papers.arxiv_2608_12043.sDualOHM_cross_term_expectation_bound`.
- Theorem 4.1 (`theorem:stochastic-Dual-OHM-cocoercive`, `arxiv.tex`, lines 350–360 & 411–417):
  `Papers.arxiv_2608_12043.sDualOHM_cocoercive_rate`,
  `Papers.arxiv_2608_12043.sDualOHM_fixedPoint_residual_rate`,
  `Papers.arxiv_2608_12043.sDualOHM_cocoercive_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

section CocoerciveAnalysis

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Lemma 4.4** (`lemma:S-Dual-OHM-cross-term-expectation-bound`, `arxiv.tex`, lines 406–409 &
953–975): under Assumptions 3.1 and 3.2 with $L > 0$, $0 < \alpha \le 2 / L$, $B \ge 1$, and
$1 \le j \le N - 1$,
$$\mathbb{E}[\langle e_{j-1}, \mathbb{T}(x_{N-1}) \rangle] \le \frac{\alpha \sigma^2}{B}.$$ -/
theorem sDualOHM_cross_term_expectation_bound {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat)) (x₀ : E)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N - 1) :
    ∫ ω, ⟪sDualOHMError (N := N) (B := B) α F Fhat x₀ (j - 1) ω,
        nonexpansiveOp α F (sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) ω)⟫_ℝ
      ∂(sDualOHMMeasure N B ν) ≤ α * σ ^ 2 / (B : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hF : IsCocoercive (1 / L) F := hcoc.isCocoercive hL horacle
  let s : Fin (n + 1) := ⟨j - 1, by omega⟩
  have hs : s.val + 1 < n + 1 := by simp [s]; omega
  let μ := sDualOHMMeasure (n + 1) B ν
  let μL := sDualOHMLooMeasure (n + 1) B ν
  let e_s : (Fin (n + 1) → Fin B → Ξ) → E :=
    sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ s.val
  let T_xN : (Fin (n + 1) → Fin B → Ξ) → E :=
    fun ω ↦ nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ n ω)
  let T_xNL : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) → E :=
    fun p ↦ nonexpansiveOp α F (sDualOHMLoo (N := n + 1) (B := B) α F Fhat x₀ s n p)
  have hes_m := sDualOHMError_stronglyMeasurable hB α hL horacle hF hFhat x₀ s.isLt
  have hes_sq := integrable_norm_sDualOHMError_sq hB α hL horacle hF hFhat x₀ s.isLt
  have ⟨hTN_m, hTN_sq⟩ := integrable_norm_T_sDualOHM_sq (α := α) hB hL horacle hF hFhat x₀
    (Nat.lt_succ_self n)
  have hTNL_m : StronglyMeasurable T_xNL := by
    have hLm := sDualOHMLoo_stronglyMeasurable hB α hL horacle hF hFhat x₀ s
      (Nat.lt_succ_self n)
    exact hLm.sub (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hLm).const_smul α)
  have hTNL_sq : Integrable (fun p ↦ ‖T_xNL p‖ ^ 2) μL := by
    have hLm := sDualOHMLoo_stronglyMeasurable hB α hL horacle hF hFhat x₀ s
      (Nat.lt_succ_self n)
    have hLsq := integrable_norm_sDualOHMLoo_sq hB α hL horacle hF hFhat x₀ s
      (Nat.lt_succ_self n)
    have hFsq := integrable_norm_comp_sq_of_isCocoercive hL hF hLm.aestronglyMeasurable hLsq
    refine integrable_norm_sub_sq hLm.aestronglyMeasurable
      (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hLm).const_smul
        α).aestronglyMeasurable hLsq ?_
    have heq : (fun p ↦ ‖α • F (sDualOHMLoo (N := n + 1) (B := B) α F Fhat x₀ s n p)‖ ^ 2) =
        fun p ↦ α ^ 2 * ‖F (sDualOHMLoo (N := n + 1) (B := B) α F Fhat x₀ s n p)‖ ^ 2 := by
      ext p
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]
    exact hFsq.const_mul (α ^ 2)
  have h1_int : Integrable (fun p ↦ ⟪e_s p.1, T_xN p.1⟫_ℝ) μL :=
    (integrable_inner_of_integrable_norm_sq hes_m.aestronglyMeasurable hTN_m.aestronglyMeasurable
      hes_sq hTN_sq).comp_fst (miniBatchMeasure B ν)
  have h2_int : Integrable (fun p ↦ ⟪e_s p.1, T_xNL p⟫_ℝ) μL :=
    integrable_inner_of_integrable_norm_sq
      (hes_m.comp_measurable measurable_fst).aestronglyMeasurable hTNL_m.aestronglyMeasurable
      (hes_sq.comp_fst (miniBatchMeasure B ν)) hTNL_sq
  have hlift : ∫ ω, ⟪e_s ω, T_xN ω⟫_ℝ ∂μ = ∫ p, ⟪e_s p.1, T_xN p.1⟫_ℝ ∂μL := by
    dsimp only [μ, μL]
    rw [sDualOHMLooMeasure_def, integral_prod _ h1_int]
    simp [probReal_univ]
  have hzero : ∫ p, ⟪e_s p.1, T_xNL p⟫_ℝ ∂μL = 0 := by
    have hnonempty : Nonempty (Fin B → Ξ) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact IsProbabilityMeasure.ne_zero (miniBatchMeasure B ν) (Measure.eq_zero_of_isEmpty _)
    obtain ⟨b₀⟩ := hnonempty
    refine integral_loo_inner_eq_zero_of_indep ν s h2_int ?_ ?_ ?_
    · intro ω_rest b' b₁ b₂
      dsimp only [T_xNL]
      rw [sDualOHMLoo_insertNth_indep α F Fhat x₀ s n ω_rest b' b₁ b₂]
    · intro ω_rest b'
      let z : E := sDualOHM α F Fhat x₀ s.val (s.insertNth b₀ ω_rest)
      have heq : (fun b : Fin B → Ξ ↦ e_s (s.insertNth b ω_rest)) =
          fun b ↦ miniBatchOp Fhat z b - F z := by
        ext b
        have hxz := sDualOHM_insertNth_indep α F Fhat x₀ s le_rfl ω_rest b b₀
        dsimp only [e_s]
        rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ s.isLt]
        exact congrArg (fun b1 ↦ miniBatchOp Fhat z b1 - F z)
          (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) s b ω_rest)
      rw [heq]
      exact (integrable_of_integrable_norm_sq (aestronglyMeasurable_miniBatchOp horacle z)
        (integrable_norm_sq_miniBatchOp horacle z)).sub (integrable_const (F z))
    · intro ω_rest b'
      let z : E := sDualOHM α F Fhat x₀ s.val (s.insertNth b₀ ω_rest)
      have heq : (fun b : Fin B → Ξ ↦ e_s (s.insertNth b ω_rest)) =
          fun b ↦ miniBatchOp Fhat z b - F z := by
        ext b
        have hxz := sDualOHM_insertNth_indep α F Fhat x₀ s le_rfl ω_rest b b₀
        dsimp only [e_s]
        rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ s.isLt]
        exact congrArg (fun b1 ↦ miniBatchOp Fhat z b1 - F z)
          (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) s b ω_rest)
      rw [heq]
      have hint := integrable_of_integrable_norm_sq
        (aestronglyMeasurable_miniBatchOp (B := B) horacle z)
        (integrable_norm_sq_miniBatchOp (B := B) horacle z)
      rw [integral_sub hint (integrable_const (F z)), integral_miniBatchOp hB horacle z,
        integral_const, probReal_univ, one_smul, sub_self]
  have hsub_eq : ∫ ω, ⟪e_s ω, T_xN ω⟫_ℝ ∂μ = ∫ p, ⟪e_s p.1, T_xN p.1 - T_xNL p⟫_ℝ ∂μL := by
    rw [hlift, ← sub_zero (∫ p, ⟪e_s p.1, T_xN p.1⟫_ℝ ∂μL), ← hzero, ← integral_sub h1_int h2_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact (inner_sub_right _ _ _).symm
  have hdiff_sq : Integrable (fun p ↦ ‖T_xN p.1 - T_xNL p‖ ^ 2) μL :=
    integrable_norm_sub_sq (hTN_m.comp_measurable measurable_fst).aestronglyMeasurable
      hTNL_m.aestronglyMeasurable (hTN_sq.comp_fst (miniBatchMeasure B ν)) hTNL_sq
  have hinner_diff_int : Integrable (fun p ↦ ⟪e_s p.1, T_xN p.1 - T_xNL p⟫_ℝ) μL :=
    integrable_inner_of_integrable_norm_sq
      (hes_m.comp_measurable measurable_fst).aestronglyMeasurable
      ((hTN_m.comp_measurable measurable_fst).sub hTNL_m).aestronglyMeasurable
      (hes_sq.comp_fst (miniBatchMeasure B ν)) hdiff_sq
  have hcs := integral_inner_le_sqrt_mul hinner_diff_int
    (hes_sq.comp_fst (miniBatchMeasure B ν)) hdiff_sq
  have he_var : ∫ p, ‖e_s p.1‖ ^ 2 ∂μL ≤ σ ^ 2 / (B : ℝ) := by
    have heq : ∫ p, ‖e_s p.1‖ ^ 2 ∂μL = ∫ ω, ‖e_s ω‖ ^ 2 ∂μ := by
      dsimp only [μ, μL]
      rw [sDualOHMLooMeasure_def, integral_prod _ (hes_sq.comp_fst (miniBatchMeasure B ν))]
      simp [probReal_univ, e_s]
    rw [heq]
    exact integral_norm_sDualOHMError_sq_le hB α hL horacle hF hFhat x₀ s.isLt
  have hT_lip : ∫ p, ‖T_xN p.1 - T_xNL p‖ ^ 2 ∂μL ≤ α ^ 2 * σ ^ 2 / (B : ℝ) := by
    have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ (Nat.lt_succ_self n)
    have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ (Nat.lt_succ_self n)
    have hLm := sDualOHMLoo_stronglyMeasurable hB α hL horacle hF hFhat x₀ s
      (Nat.lt_succ_self n)
    have hLsq := integrable_norm_sDualOHMLoo_sq hB α hL horacle hF hFhat x₀ s
      (Nat.lt_succ_self n)
    have hxdiff : Integrable (fun p ↦
        ‖sDualOHM (N := n + 1) (B := B) α F Fhat x₀ n p.1 -
          sDualOHMLoo (N := n + 1) (B := B) α F Fhat x₀ s n p‖ ^ 2) μL :=
      integrable_norm_sub_sq (hxm.comp_measurable measurable_fst).aestronglyMeasurable
        hLm.aestronglyMeasurable (hxsq.comp_fst (miniBatchMeasure B ν)) hLsq
    have hmono := integral_mono hdiff_sq hxdiff fun p ↦
      norm_nonexpansiveOp_sub_sq_le_of_isCocoercive hL hα₀.le hα hF _ _
    have hterm := sDualOHM_loo_stability_terminal hB hL hα₀ hα horacle hcoc hFhat x₀ s hs
    simpa only [Nat.succ_sub_one] using hmono.trans hterm
  have hprod_le : (∫ p, ‖e_s p.1‖ ^ 2 ∂μL) * (∫ p, ‖T_xN p.1 - T_xNL p‖ ^ 2 ∂μL) ≤
      (α * σ ^ 2 / (B : ℝ)) ^ 2 := by
    have hnn1 : 0 ≤ ∫ p, ‖e_s p.1‖ ^ 2 ∂μL := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ p, ‖T_xN p.1 - T_xNL p‖ ^ 2 ∂μL := integral_nonneg fun _ ↦ sq_nonneg _
    have hmul := mul_le_mul he_var hT_lip hnn2 (by positivity : 0 ≤ σ ^ 2 / (B : ℝ))
    have heq : (σ ^ 2 / (B : ℝ)) * (α ^ 2 * σ ^ 2 / (B : ℝ)) = (α * σ ^ 2 / (B : ℝ)) ^ 2 := by
      ring
    rwa [heq] at hmul
  change ∫ ω, ⟪e_s ω, T_xN ω⟫_ℝ ∂μ ≤ α * σ ^ 2 / (B : ℝ)
  rw [hsub_eq]
  calc ∫ p, ⟪e_s p.1, T_xN p.1 - T_xNL p⟫_ℝ ∂μL
      ≤ Real.sqrt ((∫ p, ‖e_s p.1‖ ^ 2 ∂μL) * (∫ p, ‖T_xN p.1 - T_xNL p‖ ^ 2 ∂μL)) := hcs
    _ ≤ Real.sqrt ((α * σ ^ 2 / (B : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = α * σ ^ 2 / (B : ℝ) := Real.sqrt_sq (by positivity)

/-- **Theorem 4.1** (`theorem:stochastic-Dual-OHM-cocoercive`, `arxiv.tex`, lines 350–357 &
411–417): consider the root-finding problem $\mathbb{F}(x) = 0$ with a solution $x_\star$
satisfying Assumptions 3.1 (`horacle`) and 3.2 (`hcoc`) with $L > 0$. Then for
$0 < \alpha \le 2 / L$, $B \ge 1$, and $N \ge 1$, S-Dual-OHM satisfies
$$\left(\mathbb{E}\left[\|\mathbb{F}(x_{N-1})\|\right]\right)^2
  \le \mathbb{E}\left[\|\mathbb{F}(x_{N-1})\|^2\right]
  \le \frac{4 \|x_0 - x_\star\|^2}{\alpha^2 N^2} + \frac{6 \sigma^2}{B}.$$ -/
theorem sDualOHM_cocoercive_rate {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) :
    let μ := sDualOHMMeasure N B ν
    let xN := fun ω ↦ sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) ω
    (∫ ω, ‖F (xN ω)‖ ∂μ) ^ 2 ≤ ∫ ω, ‖F (xN ω)‖ ^ 2 ∂μ ∧
      ∫ ω, ‖F (xN ω)‖ ^ 2 ∂μ ≤ 4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
        6 * σ ^ 2 / (B : ℝ) := by
  intro μ xN
  have hF : IsCocoercive (1 / L) F := hcoc.isCocoercive hL horacle
  have hN1 : N - 1 < N := by omega
  have hxN_m := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hN1
  have hxN_sq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hN1
  have hFN_m : StronglyMeasurable (fun ω ↦ F (xN ω)) :=
    (continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxN_m
  have hFN_sq : Integrable (fun ω ↦ ‖F (xN ω)‖ ^ 2) μ :=
    integrable_norm_comp_sq_of_isCocoercive hL hF hxN_m.aestronglyMeasurable hxN_sq
  have hFN_norm : Integrable (fun ω ↦ ‖F (xN ω)‖) μ :=
    integrable_norm_of_integrable_norm_sq hFN_m.aestronglyMeasurable hFN_sq
  refine ⟨sq_integral_norm_le_integral_norm_sq hFN_norm hFN_sq, ?_⟩
  have hextract := sDualOHM_extract_dependence hN hB hL hα₀ hα horacle hcoc hFhat x₀
  dsimp only at hextract
  have hsum_err :
      ∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            (α * σ ^ 2 / (2 * (B : ℝ)) +
              ∫ ω, ⟪sDualOHMError (N := N) (B := B) α F Fhat x₀ (j - 1) ω,
                nonexpansiveOp α F (xN ω)⟫_ℝ ∂μ) ≤
        3 * ((N : ℝ) - 1) * α ^ 2 * σ ^ 2 / (4 * (B : ℝ)) := by
    have h1 :
        ∑ j ∈ Finset.Icc 1 (N - 1),
            dualOHMLambda N j α *
              (α * σ ^ 2 / (2 * (B : ℝ)) +
                ∫ ω, ⟪sDualOHMError (N := N) (B := B) α F Fhat x₀ (j - 1) ω,
                  nonexpansiveOp α F (xN ω)⟫_ℝ ∂μ) ≤
          ∑ j ∈ Finset.Icc 1 (N - 1),
            dualOHMLambda N j α * (3 * α * σ ^ 2 / (2 * (B : ℝ))) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hlam : 0 ≤ dualOHMLambda N j α := dualOHMLambda_nonneg (by omega) hα₀.le
      have hcross := sDualOHM_cross_term_expectation_bound hB hL hα₀ hα horacle hcoc hFhat x₀
        hj.1 hj.2
      refine mul_le_mul_of_nonneg_left ?_ hlam
      have h32 : α * σ ^ 2 / (2 * (B : ℝ)) + α * σ ^ 2 / (B : ℝ) =
          3 * α * σ ^ 2 / (2 * (B : ℝ)) := by ring
      linarith
    rw [← Finset.sum_mul, sum_dualOHMLambda_eq hN α] at h1
    have heq : α * ((N : ℝ) - 1) / 2 * (3 * α * σ ^ 2 / (2 * (B : ℝ))) =
        3 * ((N : ℝ) - 1) * α ^ 2 * σ ^ 2 / (4 * (B : ℝ)) := by ring
    rwa [heq] at h1
  have hmain_le :
      ∫ ω, (((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (xN ω)‖ ^ 2 +
          (α / 2) * ⟪F (xN ω), xN ω - x₀⟫_ℝ) ∂μ ≤
        3 * ((N : ℝ) - 1) * α ^ 2 * σ ^ 2 / (4 * (B : ℝ)) := by
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt_lb : ∀ ω : Fin N → Fin B → Ξ,
      (N : ℝ) * α ^ 2 / 8 * ‖F (xN ω)‖ ^ 2 - 1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 ≤
        ((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (xN ω)‖ ^ 2 + (α / 2) * ⟪F (xN ω), xN ω - x₀⟫_ℝ := by
    intro ω
    have hsplit : xN ω - x₀ = (xN ω - xStar) + (xStar - x₀) := by abel
    have hinner : ⟪F (xN ω), xN ω - x₀⟫_ℝ =
        ⟪F (xN ω), xN ω - xStar⟫_ℝ + ⟪F (xN ω), xStar - x₀⟫_ℝ := by
      rw [hsplit, inner_add_right]
    have hcoc_star : (α / 2) * ‖F (xN ω)‖ ^ 2 ≤ ⟪F (xN ω), xN ω - xStar⟫_ℝ := by
      have h1 := hF (xN ω) xStar
      rw [hxStar, sub_zero] at h1
      have hα2 : α / 2 ≤ 1 / L := by
        have : α * L ≤ 2 := (le_div_iff₀ hL).mp hα
        rw [div_le_div_iff₀ two_pos hL]
        linarith
      exact (mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)).trans h1
    have hyoung : -((N : ℝ) * α ^ 2 / 8 * ‖F (xN ω)‖ ^ 2 +
        1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2) ≤ (α / 2) * ⟪F (xN ω), xStar - x₀⟫_ℝ := by
      have hcs : -‖F (xN ω)‖ * ‖xStar - x₀‖ ≤ ⟪F (xN ω), xStar - x₀⟫_ℝ := by
        have h := abs_real_inner_le_norm (F (xN ω)) (xStar - x₀)
        linarith [(abs_le.mp h).1]
      rw [norm_sub_rev xStar x₀] at hcs
      have hsq : 0 ≤ (Real.sqrt (N : ℝ) * (α / 2) * ‖F (xN ω)‖ -
          1 / Real.sqrt (N : ℝ) * ‖x₀ - xStar‖) ^ 2 := sq_nonneg _
      have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      have hs2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      have hsq_exp :
          (Real.sqrt (N : ℝ) * (α / 2) * ‖F (xN ω)‖ - 1 / Real.sqrt (N : ℝ) * ‖x₀ - xStar‖) ^ 2 =
          (N : ℝ) * α ^ 2 / 4 * ‖F (xN ω)‖ ^ 2 - α * ‖F (xN ω)‖ * ‖x₀ - xStar‖ +
            1 / (N : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
        calc (Real.sqrt (N : ℝ) * (α / 2) * ‖F (xN ω)‖ -
                1 / Real.sqrt (N : ℝ) * ‖x₀ - xStar‖) ^ 2
            = Real.sqrt (N : ℝ) ^ 2 * (α / 2) ^ 2 * ‖F (xN ω)‖ ^ 2 -
                2 * (Real.sqrt (N : ℝ) * (1 / Real.sqrt (N : ℝ))) * (α / 2) *
                  (‖F (xN ω)‖ * ‖x₀ - xStar‖) +
                (1 / Real.sqrt (N : ℝ)) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
          _ = (N : ℝ) * α ^ 2 / 4 * ‖F (xN ω)‖ ^ 2 - α * ‖F (xN ω)‖ * ‖x₀ - xStar‖ +
                1 / (N : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
              rw [hs2, one_div_pow, hs2, mul_one_div_cancel hsqrtN]
              ring
      have hhalf : 0 ≤ (N : ℝ) * α ^ 2 / 8 * ‖F (xN ω)‖ ^ 2 -
          (α / 2) * (‖F (xN ω)‖ * ‖x₀ - xStar‖) + 1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 := by
        have hdiv2 : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
        rw [hdiv2]
        linarith
      have hmul_cs :
          -(α / 2) * (‖F (xN ω)‖ * ‖x₀ - xStar‖) ≤ (α / 2) * ⟪F (xN ω), xStar - x₀⟫_ℝ := by
        nlinarith
      linarith
    rw [hinner]
    have hcoc' : (α / 2) * ((α / 2) * ‖F (xN ω)‖ ^ 2) ≤ (α / 2) * ⟪F (xN ω), xN ω - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoc_star (by positivity)
    linarith
  have hmain_int : Integrable (fun ω ↦
      ((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (xN ω)‖ ^ 2 + (α / 2) * ⟪F (xN ω), xN ω - x₀⟫_ℝ) μ := by
    refine (hFN_sq.const_mul _).add ?_
    refine (integrable_inner_of_integrable_norm_sq hFN_m.aestronglyMeasurable
      (hxN_m.sub stronglyMeasurable_const).aestronglyMeasurable hFN_sq
      (integrable_norm_sub_sq hxN_m.aestronglyMeasurable aestronglyMeasurable_const
        hxN_sq (integrable_const _))).const_mul (α / 2)
  have hlb_int : Integrable (fun ω ↦
      (N : ℝ) * α ^ 2 / 8 * ‖F (xN ω)‖ ^ 2 - 1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2) μ :=
    (hFN_sq.const_mul _).sub (integrable_const _)
  have hint_lb := integral_mono hlb_int hmain_int hpt_lb
  rw [integral_sub (hFN_sq.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint_lb
  have hcomb : (N : ℝ) * α ^ 2 / 8 * ∫ ω, ‖F (xN ω)‖ ^ 2 ∂μ ≤
      1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
        3 * ((N : ℝ) - 1) * α ^ 2 * σ ^ 2 / (4 * (B : ℝ)) := by
    linarith
  have hden : (0 : ℝ) < (N : ℝ) * α ^ 2 / 8 := by positivity
  have hdiv := (le_div_iff₀' hden).mpr hcomb
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hrhs : (1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
        3 * ((N : ℝ) - 1) * α ^ 2 * σ ^ 2 / (4 * (B : ℝ))) / ((N : ℝ) * α ^ 2 / 8) =
      4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
        6 * ((N : ℝ) - 1) / (N : ℝ) * (σ ^ 2 / (B : ℝ)) := by
    field_simp [hNpos.ne', hα₀.ne', hBpos.ne']
    ring
  rw [hrhs] at hdiv
  have hNratio : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    linarith
  have hnoise : 6 * ((N : ℝ) - 1) / (N : ℝ) * (σ ^ 2 / (B : ℝ)) ≤ 6 * σ ^ 2 / (B : ℝ) := by
    have h1 : 6 * (((N : ℝ) - 1) / (N : ℝ)) * (σ ^ 2 / (B : ℝ)) ≤ 6 * 1 * (σ ^ 2 / (B : ℝ)) := by
      have : 0 ≤ σ ^ 2 / (B : ℝ) := by positivity
      nlinarith
    have heq1 : 6 * ((N : ℝ) - 1) / (N : ℝ) * (σ ^ 2 / (B : ℝ)) =
        6 * (((N : ℝ) - 1) / (N : ℝ)) * (σ ^ 2 / (B : ℝ)) := by ring
    have heq2 : 6 * 1 * (σ ^ 2 / (B : ℝ)) = 6 * σ ^ 2 / (B : ℝ) := by ring
    linarith
  linarith

/-- Fixed-point residual corollary of Theorem 4.1 (`arxiv.tex`, line 360):
$(\mathbb{E}[\|x_{N-1} - \mathbb{T}(x_{N-1})\|])^2
  \le \mathbb{E}[\|x_{N-1} - \mathbb{T}(x_{N-1})\|^2]
  \le \frac{4\|x_0 - x_\star\|^2}{N^2} + \frac{6\alpha^2 \sigma^2}{B}$. -/
theorem sDualOHM_fixedPoint_residual_rate {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) :
    let μ := sDualOHMMeasure N B ν
    let xN := fun ω ↦ sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) ω
    (∫ ω, ‖xN ω - nonexpansiveOp α F (xN ω)‖ ∂μ) ^ 2 ≤
        ∫ ω, ‖xN ω - nonexpansiveOp α F (xN ω)‖ ^ 2 ∂μ ∧
      ∫ ω, ‖xN ω - nonexpansiveOp α F (xN ω)‖ ^ 2 ∂μ ≤
        4 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 + 6 * α ^ 2 * σ ^ 2 / (B : ℝ) := by
  intro μ xN
  have ⟨hj, hrate⟩ := sDualOHM_cocoercive_rate hN hB hL hα₀ hα horacle hcoc hFhat hxStar x₀
  have hres_norm : ∀ ω, ‖xN ω - nonexpansiveOp α F (xN ω)‖ = α * ‖F (xN ω)‖ := fun ω ↦ by
    rw [nonexpansiveOp_apply, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα₀.le]
  have hres_sq : ∀ ω, ‖xN ω - nonexpansiveOp α F (xN ω)‖ ^ 2 = α ^ 2 * ‖F (xN ω)‖ ^ 2 := fun ω ↦ by
    rw [hres_norm ω, mul_pow]
  simp_rw [hres_sq, hres_norm, integral_const_mul]
  constructor
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hj (sq_nonneg α)
  · have hmul := mul_le_mul_of_nonneg_left hrate (sq_nonneg α)
    have hrhs : α ^ 2 * (4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) + 6 * σ ^ 2 / (B : ℝ)) =
        4 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 + 6 * α ^ 2 * σ ^ 2 / (B : ℝ) := by
      have hα2 : α ^ 2 ≠ 0 := (sq_pos_of_pos hα₀).ne'
      field_simp [hα2]
    rwa [hrhs] at hmul

/-- $\mathcal{O}(\epsilon^{-3})$ oracle complexity corollary of Theorem 4.1 (`arxiv.tex`,
line 359): for any target accuracy $\epsilon > 0$, choosing $N \ge 1$ with
$N \ge \frac{2\sqrt{2}\|x_0 - x_\star\|}{\alpha \epsilon}$ and batch size $B \ge 1$ with
$B \ge \frac{12 \sigma^2}{\epsilon^2}$ guarantees
$\mathbb{E}[\|\mathbb{F}(x_{N-1})\|] \le \epsilon$. -/
theorem sDualOHM_cocoercive_complexity {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ ε : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) (hε : 0 < ε)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E)
    (hN_eps : 2 * Real.sqrt 2 * ‖x₀ - xStar‖ / (α * ε) ≤ (N : ℝ))
    (hB_eps : 12 * σ ^ 2 / ε ^ 2 ≤ (B : ℝ)) :
    ∫ ω, ‖F (sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) ω)‖
      ∂(sDualOHMMeasure N B ν) ≤ ε := by
  have ⟨hj, hrate⟩ := sDualOHM_cocoercive_rate hN hB hL hα₀ hα horacle hcoc hFhat hxStar x₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hterm1 : 4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) ≤ ε ^ 2 / 2 := by
    have hmul : 2 * Real.sqrt 2 * ‖x₀ - xStar‖ ≤ α * ε * (N : ℝ) := by
      have := (div_le_iff₀ (mul_pos hα₀ hε)).mp hN_eps
      linarith
    have hsq : (2 * Real.sqrt 2 * ‖x₀ - xStar‖) ^ 2 ≤ (α * ε * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have hlhs : (2 * Real.sqrt 2 * ‖x₀ - xStar‖) ^ 2 = 8 * ‖x₀ - xStar‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hlhs] at hsq
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hterm2 : 6 * σ ^ 2 / (B : ℝ) ≤ ε ^ 2 / 2 := by
    have hmul : 12 * σ ^ 2 ≤ ε ^ 2 * (B : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hB_eps
      linarith
    rw [div_le_div_iff₀ hBpos two_pos]
    linarith
  have hsq_le : (∫ ω, ‖F (sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) ω)‖
      ∂(sDualOHMMeasure N B ν)) ^ 2 ≤ ε ^ 2 := by
    linarith
  have hnn : 0 ≤ ∫ ω, ‖F (sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) ω)‖
      ∂(sDualOHMMeasure N B ν) := integral_nonneg fun _ ↦ norm_nonneg _
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg hnn, abs_of_nonneg hε.le] at habs

end CocoerciveAnalysis

end Papers.arxiv_2608_12043
