module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_12043.BenchmarkOperators
public import Papers.arxiv_2608_12043.Deterministic
public import Papers.arxiv_2608_12043.MainCocoercive

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Faster Convergence of S-Dual-OHM Under Strong Monotonicity and Witnesses (`arXiv:2608.12043`)

Formalizes the sharper $\widetilde{\mathcal{O}}(\epsilon^{-2})$ convergence theory for S-Dual-OHM
under strong monotonicity and cocoercivity (Section 4.2 and Appendix A.4 of Yoon and Loizou,
`arXiv:2608.12043`), together with concrete intended-domain joint-satisfiability instantiations of
Theorems 4.1 and 4.5 on the Section 5 benchmark operators:

- **Lemma 4.6** (`lemma:stochastic-trajectory-deviation-bound`,
  `Papers.arxiv_2608_12043.sDualOHM_trajectory_deviation_bound`): uniform trajectory deviation
  bound $\mathbb{E}[\|x_k - y_k\|^2] \le \frac{\alpha^2 \sigma^2}{B (1 - \gamma^2)}$ between
  S-Dual-OHM and deterministic Dual-OHM for $0 \le k \le N - 1$, using only Assumption 3.1
  (without Assumption 3.2).
- **Theorem 4.5** (`theorem:stochastic-dual-ohm-strongly-monotone`):
  - Tail deviation bound (`Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_tail_bound`,
    eq. (7)):
    $\mathbb{E}[\|x_k - y_{N-1}\|^2]
      \le 2 \left(\frac{1 + \gamma}{1 - \gamma}\right)^2 \gamma^{2k} \|x_0 - x_\star\|^2
      + \frac{2 \alpha^2 \sigma^2}{B (1 - \gamma^2)}$.
  - Squared residual bound at $\alpha = 1 / L$
    (`Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_rate`, eq. (8)):
    $\mathbb{E}[\|\mathbb{F}(x_k)\|^2]
      \le \frac{8 L^2 \|x_0 - x_\star\|^2}{N^2}
      + \frac{64 L^4}{\mu^2} e^{-k \frac{\mu}{L}} \|x_0 - x_\star\|^2
      + \frac{L}{\mu} \frac{4 \sigma^2}{B}$.
  - Early-stopping $\widetilde{\mathcal{O}}(\epsilon^{-2})$ complexity corollary
    (`Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_early_stopping`, `arxiv.tex`, line 502).
- **Intended-domain instantiations**: concrete non-degenerate witnesses verifying joint
  satisfiability of all hypotheses of Theorem 4.1 on the $2$-dimensional Park–Ryu cocoercive
  operator with nonzero Rademacher noise (`Papers.arxiv_2608_12043.parkRyu_sDualOHM_witness`)
  and of Theorem 4.5 on the $4$-dimensional Huber strongly-convex–strongly-concave minimax saddle
  operator with nonzero Rademacher noise
  (`Papers.arxiv_2608_12043.huberSaddle_sDualOHM_witness`).

## Main declarations

- `Papers.arxiv_2608_12043.sDualOHM_trajectory_deviation_bound`
- `Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_tail_bound`,
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_rate`,
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_early_stopping`
- `Papers.arxiv_2608_12043.parkRyu_sDualOHM_witness`,
  `Papers.arxiv_2608_12043.huberSaddle_sDualOHM_witness`

## Source correspondence

- Lemma 4.6 (`lemma:stochastic-trajectory-deviation-bound`, `arxiv.tex`, lines 476–480 &
  977–1020): `Papers.arxiv_2608_12043.sDualOHM_trajectory_deviation_bound`.
- Theorem 4.5 (`theorem:stochastic-dual-ohm-strongly-monotone`, `arxiv.tex`, lines 449–505):
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_tail_bound`,
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_rate`,
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMonotone_early_stopping`.
- Section 5 (`arxiv.tex`, lines 554–623):
  `Papers.arxiv_2608_12043.parkRyu_sDualOHM_witness`,
  `Papers.arxiv_2608_12043.huberSaddle_sDualOHM_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

section StronglyMonotoneAnalysis

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Lemma 4.6** (`lemma:stochastic-trajectory-deviation-bound`, `arxiv.tex`, lines 476–480 &
977–1020): under Assumption 3.1 (`horacle`), $(1 / L)$-cocoercivity (`hF`), and $\mu$-strong
monotonicity (`hmono`) with $L, \mu > 0$, $0 < \alpha < 2 / L$, $B \ge 1$, and $N \ge 1$, let
$\gamma = \sqrt{1 - \alpha \mu (2 - \alpha L)} \in [0, 1)$ and let $y_k$ denote the deterministic
Dual-OHM iterates from $y_0 = x_0$. Then for every $k \in \{0, \dots, N - 1\}$,
$$\mathbb{E}\left[\|x_k - y_k\|^2\right] \le \frac{\alpha^2 \sigma^2}{B (1 - \gamma^2)}.$$ -/
theorem sDualOHM_trajectory_deviation_bound {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L μ α σ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hα : α < 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hmono : IsStronglyMonotoneOperator μ F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat)) (x₀ : E) :
    let γ := contractionFactor α μ L
    ∀ k : ℕ, k < N →
      ∫ ω, ‖sDualOHM (N := N) (B := B) α F Fhat x₀ k ω -
          dualOHMIter N (nonexpansiveOp α F) x₀ k‖ ^ 2 ∂(sDualOHMMeasure N B ν) ≤
        α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2)) := by
  intro γ k hkN
  have hγ₀ : 0 ≤ γ := contractionFactor_nonneg α μ L
  have hγ₁ : γ < 1 := contractionFactor_lt_one hL hμ hα₀ hα
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let μP := sDualOHMMeasure N B ν
  let x := fun t ω ↦ sDualOHM (N := N) (B := B) α F Fhat x₀ t ω
  let y := fun t ↦ dualOHMIter N (nonexpansiveOp α F) x₀ t
  let T := nonexpansiveOp α F
  let eT := fun t ω ↦ sDualOHMStepT (N := N) (B := B) α F Fhat ω t (x t ω) - T (x t ω)
  let M : ℝ := α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2))
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have hzero : ∀ ω, ‖x 0 ω - y 0‖ ^ 2 = 0 := fun _ ↦ by
        simp [x, y]
      change ∫ ω, ‖x 0 ω - y 0‖ ^ 2 ∂μP ≤ M
      simp_rw [hzero, integral_zero]
      exact div_nonneg (by positivity) (mul_nonneg hBpos.le h1γ2.le)
    | succ r =>
      have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
      have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hkN
      have hlhs_int : Integrable (fun ω ↦ ‖x (r + 1) ω - y (r + 1)‖ ^ 2) μP :=
        integrable_norm_sub_sq hxm.aestronglyMeasurable aestronglyMeasurable_const hxsq
          (integrable_const _)
      have hterm_int : ∀ t < r + 1,
          Integrable (fun ω ↦ ‖T (x t ω) - T (y t) + eT t ω‖ ^ 2) μP ∧
          Integrable (fun ω ↦ ‖T (x t ω) - T (y t)‖ ^ 2) μP ∧
          Integrable (fun ω ↦ ⟪T (x t ω) - T (y t), eT t ω⟫_ℝ) μP ∧
          Integrable (fun ω ↦ ‖eT t ω‖ ^ 2) μP := by
        intro t ht
        have htN : t < N := by omega
        have htm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ htN
        have htsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ htN
        have hFm := (continuous_of_isCocoercive hL hF).comp_stronglyMeasurable htm
        have hFsq := integrable_norm_comp_sq_of_isCocoercive hL hF htm.aestronglyMeasurable htsq
        have hTm : StronglyMeasurable (fun ω ↦ T (x t ω) - T (y t)) :=
          (htm.sub (hFm.const_smul α)).sub stronglyMeasurable_const
        have hT0sq : Integrable (fun ω ↦ ‖T (x t ω)‖ ^ 2) μP := by
          refine integrable_norm_sub_sq htm.aestronglyMeasurable
            (hFm.const_smul α).aestronglyMeasurable htsq ?_
          have heq : (fun ω ↦ ‖α • F (x t ω)‖ ^ 2) = fun ω ↦ α ^ 2 * ‖F (x t ω)‖ ^ 2 := by
            ext ω
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [heq]
          exact hFsq.const_mul (α ^ 2)
        have hTsq : Integrable (fun ω ↦ ‖T (x t ω) - T (y t)‖ ^ 2) μP :=
          integrable_norm_sub_sq (htm.sub (hFm.const_smul α)).aestronglyMeasurable
            aestronglyMeasurable_const hT0sq (integrable_const _)
        have heT_rel : ∀ ω, eT t ω = -(α • sDualOHMError (N := N) (B := B) α F Fhat x₀ t ω) :=
          fun ω ↦ by
            simp only [eT, T, sDualOHMStepT_eq, nonexpansiveOp_apply, sDualOHMError_def, smul_sub]
            abel
        have hem := sDualOHMError_stronglyMeasurable hB α hL horacle hF hFhat x₀ htN
        have hesq := integrable_norm_sDualOHMError_sq hB α hL horacle hF hFhat x₀ htN
        have heTm : StronglyMeasurable (eT t) := by
          have : eT t = fun ω ↦ -(α • sDualOHMError (N := N) (B := B) α F Fhat x₀ t ω) :=
            funext heT_rel
          rw [this]
          exact (hem.const_smul α).neg
        have heTsq : Integrable (fun ω ↦ ‖eT t ω‖ ^ 2) μP := by
          have : (fun ω ↦ ‖eT t ω‖ ^ 2) =
              fun ω ↦ α ^ 2 * ‖sDualOHMError (N := N) (B := B) α F Fhat x₀ t ω‖ ^ 2 := by
            ext ω
            rw [heT_rel ω, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [this]
          exact hesq.const_mul (α ^ 2)
        refine ⟨integrable_norm_add_sq hTm.aestronglyMeasurable heTm.aestronglyMeasurable
          hTsq heTsq, hTsq, integrable_inner_of_integrable_norm_sq hTm.aestronglyMeasurable
          heTm.aestronglyMeasurable hTsq heTsq, heTsq⟩
      have hpt : ∀ ω : Fin N → Fin B → Ξ,
          ‖x (r + 1) ω - y (r + 1)‖ ^ 2 ≤
            ∑ t ∈ Finset.range (r + 1),
              dualOHMWeight N (r + 1) t * ‖T (x t ω) - T (y t) + eT t ω‖ ^ 2 := by
        intro ω
        have hx1 := dualOHMSeq_eq_convex_comb (sDualOHMStepT α F Fhat ω) x₀ (by omega) hkN
        have hy1 := dualOHMSeq_eq_convex_comb (fun _ ↦ T) x₀ (by omega) hkN
        have hsub : x (r + 1) ω - y (r + 1) =
            ∑ t ∈ Finset.range (r + 1),
              dualOHMWeight N (r + 1) t • (T (x t ω) - T (y t) + eT t ω) := by
          change dualOHMSeq N (sDualOHMStepT α F Fhat ω) x₀ (r + 1) -
              dualOHMSeq N (fun _ ↦ T) x₀ (r + 1) = _
          rw [hx1, hy1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← smul_sub]
          congr 1
          dsimp only [eT, x, y, T]
          rw [sDualOHM_def, dualOHMIter_def]
          abel
        rw [hsub]
        exact norm_sum_smul_sq_le (Finset.range (r + 1))
          (fun t ht ↦ dualOHMWeight_nonneg hkN (Finset.mem_range.mp ht))
          (sum_dualOHMWeight_le_one (by omega) hkN)
          (fun t ↦ T (x t ω) - T (y t) + eT t ω)
      have hrhs_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range (r + 1),
          dualOHMWeight N (r + 1) t * ‖T (x t ω) - T (y t) + eT t ω‖ ^ 2) μP :=
        integrable_finsetSum _ fun t ht ↦
          (hterm_int t (Finset.mem_range.mp ht)).1.const_mul _
      have hmono_int := integral_mono hlhs_int hrhs_int hpt
      rw [integral_finsetSum _ fun t ht ↦
        (hterm_int t (Finset.mem_range.mp ht)).1.const_mul _] at hmono_int
      simp_rw [integral_const_mul] at hmono_int
      have hterm_le : ∀ t ∈ Finset.range (r + 1),
          ∫ ω, ‖T (x t ω) - T (y t) + eT t ω‖ ^ 2 ∂μP ≤ M := by
        intro t ht
        have ht_lt : t < r + 1 := Finset.mem_range.mp ht
        have htN : t < N := by omega
        have ⟨_, hTsq, hcr, heTsq⟩ := hterm_int t ht_lt
        have hexp : ∀ ω, ‖T (x t ω) - T (y t) + eT t ω‖ ^ 2 =
            ‖T (x t ω) - T (y t)‖ ^ 2 + 2 * ⟪T (x t ω) - T (y t), eT t ω⟫_ℝ + ‖eT t ω‖ ^ 2 :=
          fun ω ↦ norm_add_sq_real _ _
        simp_rw [hexp]
        have h12 : Integrable (fun ω ↦
            ‖T (x t ω) - T (y t)‖ ^ 2 + 2 * ⟪T (x t ω) - T (y t), eT t ω⟫_ℝ) μP :=
          hTsq.add (hcr.const_mul 2)
        rw [integral_add h12 heTsq, integral_add hTsq (hcr.const_mul 2), integral_const_mul]
        have horth : ∫ ω, ⟪T (x t ω) - T (y t), eT t ω⟫_ℝ ∂μP = 0 :=
          integral_inner_T_diff_stepT_error_eq_zero hB α hL horacle hF hFhat x₀ (T (y t)) htN
        have hT_contr : ∫ ω, ‖T (x t ω) - T (y t)‖ ^ 2 ∂μP ≤ γ ^ 2 * M := by
          have htm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ htN
          have htsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ htN
          have hdiff_int : Integrable (fun ω ↦ ‖x t ω - y t‖ ^ 2) μP :=
            integrable_norm_sub_sq htm.aestronglyMeasurable aestronglyMeasurable_const htsq
              (integrable_const _)
          have hpt_c : ∀ ω, ‖T (x t ω) - T (y t)‖ ^ 2 ≤ γ ^ 2 * ‖x t ω - y t‖ ^ 2 := fun ω ↦ by
            have h1 := norm_nonexpansiveOp_sub_le_contractionFactor hL hα₀.le hα.le hF hmono
              (x t ω) (y t)
            calc ‖T (x t ω) - T (y t)‖ ^ 2 ≤ (γ * ‖x t ω - y t‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = γ ^ 2 * ‖x t ω - y t‖ ^ 2 := mul_pow γ _ 2
          have hmc := integral_mono hTsq (hdiff_int.const_mul (γ ^ 2)) hpt_c
          rw [integral_const_mul] at hmc
          exact hmc.trans (mul_le_mul_of_nonneg_left (ih t ht_lt htN) (sq_nonneg γ))
        have heT_var : ∫ ω, ‖eT t ω‖ ^ 2 ∂μP ≤ α ^ 2 * σ ^ 2 / (B : ℝ) := by
          have hrel : ∀ ω, ‖eT t ω‖ ^ 2 =
              α ^ 2 * ‖sDualOHMError (N := N) (B := B) α F Fhat x₀ t ω‖ ^ 2 := fun ω ↦ by
            have hv : eT t ω = -(α • sDualOHMError (N := N) (B := B) α F Fhat x₀ t ω) := by
              simp only [eT, T, sDualOHMStepT_eq, nonexpansiveOp_apply, sDualOHMError_def, smul_sub]
              abel
            rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          simp_rw [hrel, integral_const_mul]
          have hvar := integral_norm_sDualOHMError_sq_le hB α hL horacle hF hFhat x₀ htN
          calc α ^ 2 * ∫ ω, ‖sDualOHMError (N := N) (B := B) α F Fhat x₀ t ω‖ ^ 2 ∂μP
              ≤ α ^ 2 * (σ ^ 2 / (B : ℝ)) := mul_le_mul_of_nonneg_left hvar (sq_nonneg α)
            _ = α ^ 2 * σ ^ 2 / (B : ℝ) := by ring
        have hM_id : γ ^ 2 * M + α ^ 2 * σ ^ 2 / (B : ℝ) = M := by
          dsimp only [M]
          field_simp [hBpos.ne', h1γ2.ne']
          ring
        rw [horth, mul_zero, add_zero]
        linarith
      have hM_nn : 0 ≤ M := div_nonneg (by positivity) (mul_nonneg hBpos.le h1γ2.le)
      calc ∫ ω, ‖x (r + 1) ω - y (r + 1)‖ ^ 2 ∂μP
          ≤ ∑ t ∈ Finset.range (r + 1),
              dualOHMWeight N (r + 1) t * ∫ ω, ‖T (x t ω) - T (y t) + eT t ω‖ ^ 2 ∂μP := hmono_int
        _ ≤ ∑ t ∈ Finset.range (r + 1), dualOHMWeight N (r + 1) t * M := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              exact mul_le_mul_of_nonneg_left (hterm_le t ht)
                (dualOHMWeight_nonneg hkN (Finset.mem_range.mp ht))
        _ = (∑ t ∈ Finset.range (r + 1), dualOHMWeight N (r + 1) t) * M :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right (sum_dualOHMWeight_le_one (by omega) hkN) hM_nn
        _ = M := one_mul M

/-- **Theorem 4.5 (Part 1 — tail difference bound)** (`eqn:tail-difference-bound`, `arxiv.tex`,
lines 449–458 & 489–491): for $(1 / L)$-cocoercive and $\mu$-strongly monotone $F$ with solution
$x_\star$, satisfying Assumption 3.1 (`horacle`), $0 < \alpha < 2 / L$, $B \ge 1$, $N \ge 1$, and
$0 \le k \le N - 1$,
$$\mathbb{E}\left[\|x_k - y_{N-1}\|^2\right]
  \le 2 \left(\frac{1 + \gamma}{1 - \gamma}\right)^2 \gamma^{2k} \|x_0 - x_\star\|^2
    + \frac{2 \alpha^2 \sigma^2}{B (1 - \gamma^2)}.$$ -/
theorem sDualOHM_stronglyMonotone_tail_bound {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L μ α σ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hα : α < 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hmono : IsStronglyMonotoneOperator μ F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) {k : ℕ} (hk : k ≤ N - 1) :
    let γ := contractionFactor α μ L
    let yN := dualOHMIter N (nonexpansiveOp α F) x₀ (N - 1)
    ∫ ω, ‖sDualOHM (N := N) (B := B) α F Fhat x₀ k ω - yN‖ ^ 2 ∂(sDualOHMMeasure N B ν) ≤
      2 * ((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k) * ‖x₀ - xStar‖ ^ 2 +
        2 * α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2)) := by
  intro γ yN
  have hkN : k < N := by omega
  have hγ₀ : 0 ≤ γ := contractionFactor_nonneg α μ L
  have hγ₁ : γ < 1 := contractionFactor_lt_one hL hμ hα₀ hα
  let μP := sDualOHMMeasure N B ν
  let xk := sDualOHM (N := N) (B := B) α F Fhat x₀ k
  let yk := dualOHMIter N (nonexpansiveOp α F) x₀ k
  have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
  have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hkN
  have hlhs_int : Integrable (fun ω ↦ ‖xk ω - yN‖ ^ 2) μP :=
    integrable_norm_sub_sq hxm.aestronglyMeasurable aestronglyMeasurable_const hxsq
      (integrable_const _)
  have h1_int : Integrable (fun ω ↦ ‖xk ω - yk‖ ^ 2) μP :=
    integrable_norm_sub_sq hxm.aestronglyMeasurable aestronglyMeasurable_const hxsq
      (integrable_const _)
  have hpt : ∀ ω, ‖xk ω - yN‖ ^ 2 ≤ 2 * ‖xk ω - yk‖ ^ 2 + 2 * ‖yk - yN‖ ^ 2 := fun ω ↦ by
    have hsplit : xk ω - yN = (xk ω - yk) + (yk - yN) := by abel
    have htri : ‖xk ω - yN‖ ≤ ‖xk ω - yk‖ + ‖yk - yN‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖xk ω - yk‖ - ‖yk - yN‖)]
  have hdom_int : Integrable (fun ω ↦ 2 * ‖xk ω - yk‖ ^ 2 + 2 * ‖yk - yN‖ ^ 2) μP :=
    (h1_int.const_mul 2).add (integrable_const _)
  have hmono_int := integral_mono hlhs_int hdom_int hpt
  rw [integral_add (h1_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono_int
  have hdev := sDualOHM_trajectory_deviation_bound hB hL hμ hα₀ hα horacle hF hmono hFhat x₀ k hkN
  have hfix : xStar ∈ Function.fixedPoints (nonexpansiveOp α F) :=
    (isFixedPt_nonexpansiveOp_iff hα₀.ne').mpr hxStar
  have htail := norm_dualOHMIter_sub_terminal_le hγ₀ hγ₁
    (fun u v ↦ norm_nonexpansiveOp_sub_le_contractionFactor hL hα₀.le hα.le hF hmono u v)
    hfix x₀ hN hk
  have htail_sq : ‖yk - yN‖ ^ 2 ≤ ((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k) * ‖x₀ - xStar‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htail 2
    have hrhs : (((1 + γ) / (1 - γ)) * γ ^ k * ‖x₀ - xStar‖) ^ 2 =
        ((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k) * ‖x₀ - xStar‖ ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]
    rwa [hrhs] at hsq
  have h2dev : 2 * ∫ ω, ‖xk ω - yk‖ ^ 2 ∂μP ≤ 2 * α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2)) := by
    have h1 : 2 * ∫ ω, ‖xk ω - yk‖ ^ 2 ∂μP ≤ 2 * (α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2))) :=
      mul_le_mul_of_nonneg_left hdev zero_le_two
    have heq : 2 * (α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2))) =
        2 * α ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2)) := by ring
    exact h1.trans_eq heq
  linarith

/-- **Theorem 4.5 (Part 2 — residual bound at $\alpha = 1 / L$)**
(`eqn:stochastic-dual-ohm-strongly-monotone-rate`, `arxiv.tex`, lines 459–466 & 492–500):
for $(1 / L)$-cocoercive and $\mu$-strongly monotone $F$ with solution $x_\star$, satisfying
Assumption 3.1 (`horacle`), $\alpha = 1 / L$, $B \ge 1$, $N \ge 1$, and $0 \le k \le N - 1$,
$$\mathbb{E}\left[\|\mathbb{F}(x_k)\|^2\right]
  \le \frac{8 L^2 \|x_0 - x_\star\|^2}{N^2}
    + \frac{64 L^4}{\mu^2} e^{-k \frac{\mu}{L}} \|x_0 - x_\star\|^2
    + \frac{L}{\mu} \frac{4 \sigma^2}{B}.$$ -/
theorem sDualOHM_stronglyMonotone_rate {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L μ σ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hmono : IsStronglyMonotoneOperator μ F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) {k : ℕ} (hk : k ≤ N - 1) :
    ∫ ω, ‖F (sDualOHM (N := N) (B := B) (1 / L) F Fhat x₀ k ω)‖ ^ 2 ∂(sDualOHMMeasure N B ν) ≤
      8 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 +
        64 * L ^ 4 / μ ^ 2 * Real.exp (-(k : ℝ) * (μ / L)) * ‖x₀ - xStar‖ ^ 2 +
        (L / μ) * (4 * σ ^ 2 / (B : ℝ)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ ω, ‖F (sDualOHM (N := N) (B := B) (1 / L) F Fhat x₀ k ω)‖ ^ 2 = 0 := fun ω ↦ by
      rw [Subsingleton.elim (sDualOHM (N := N) (B := B) (1 / L) F Fhat x₀ k ω) xStar, hxStar,
        norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]
    positivity
  · have hμL : μ ≤ L := le_of_isStronglyMonotone_of_isCocoercive hL hmono hF
    have hα₀ : (0 : ℝ) < 1 / L := one_div_pos.mpr hL
    have hα : (1 / L : ℝ) < 2 / L := by
      exact div_lt_div_of_pos_right one_lt_two hL
    have hkN : k < N := by omega
    let μP := sDualOHMMeasure N B ν
    let xk := sDualOHM (N := N) (B := B) (1 / L) F Fhat x₀ k
    let yN := dualOHMIter N (nonexpansiveOp (1 / L) F) x₀ (N - 1)
    let γ := contractionFactor (1 / L) μ L
    have hxm := sDualOHM_stronglyMeasurable hB (1 / L) hL horacle hF hFhat x₀ hkN
    have hxsq := integrable_norm_sDualOHM_sq hB (1 / L) hL horacle hF hFhat x₀ hkN
    have hFxk_sq : Integrable (fun ω ↦ ‖F (xk ω)‖ ^ 2) μP :=
      integrable_norm_comp_sq_of_isCocoercive hL hF hxm.aestronglyMeasurable hxsq
    have hdiff_sq : Integrable (fun ω ↦ ‖xk ω - yN‖ ^ 2) μP :=
      integrable_norm_sub_sq hxm.aestronglyMeasurable aestronglyMeasurable_const hxsq
        (integrable_const _)
    have hLip : ∀ u v : E, ‖F u - F v‖ ≤ L * ‖u - v‖ := fun u v ↦ by
      have h := hF.norm_sub_le (one_div_pos.mpr hL) u v
      rwa [one_div, inv_inv] at h
    have hpt : ∀ ω, ‖F (xk ω)‖ ^ 2 ≤ 2 * ‖F yN‖ ^ 2 + 2 * L ^ 2 * ‖xk ω - yN‖ ^ 2 := fun ω ↦ by
      have hsplit : F (xk ω) = F yN + (F (xk ω) - F yN) := by abel
      have htri : ‖F (xk ω)‖ ≤ ‖F yN‖ + ‖F (xk ω) - F yN‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
      have h1 : ‖F (xk ω)‖ ^ 2 ≤ 2 * ‖F yN‖ ^ 2 + 2 * ‖F (xk ω) - F yN‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖F yN‖ - ‖F (xk ω) - F yN‖)]
      have h2 : ‖F (xk ω) - F yN‖ ^ 2 ≤ L ^ 2 * ‖xk ω - yN‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hLip (xk ω) yN) 2
        linarith [mul_pow L ‖xk ω - yN‖ 2]
      nlinarith
    have hdom_int : Integrable (fun ω ↦ 2 * ‖F yN‖ ^ 2 + 2 * L ^ 2 * ‖xk ω - yN‖ ^ 2) μP :=
      (integrable_const _).add (hdiff_sq.const_mul (2 * L ^ 2))
    have hmono_int := integral_mono hFxk_sq hdom_int hpt
    rw [integral_add (integrable_const _) (hdiff_sq.const_mul (2 * L ^ 2)), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hmono_int
    have hFyN_sq : ‖F yN‖ ^ 2 ≤ 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le hN with rfl | hN2
      · simp only [yN, Nat.sub_self, dualOHMIter_zero, Nat.cast_one, one_pow, div_one]
        have h1 : ‖F x₀‖ ≤ L * ‖x₀ - xStar‖ := by
          simpa only [hxStar, sub_zero] using hLip x₀ xStar
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [mul_pow L ‖x₀ - xStar‖ 2]
      · have hdet := norm_apply_dualOHMIter_sq_le_of_isCocoercive hL hα₀ hα.le hF hxStar x₀ hN2
        have heq : 4 * ‖x₀ - xStar‖ ^ 2 / ((1 / L) ^ 2 * (N : ℝ) ^ 2) =
            4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 := by
          field_simp [hL.ne']
        rwa [heq] at hdet
    have htail := sDualOHM_stronglyMonotone_tail_bound hN hB hL hμ hα₀ hα horacle hF hmono
      hFhat hxStar x₀ hk
    have h1_sub_γ2 : 1 - γ ^ 2 = μ / L := by
      have harg : 0 ≤ 1 - (1 / L) * μ * (2 - (1 / L) * L) :=
        one_sub_mul_nonneg_of_le hL hμL hα₀.le hα.le
      have hsq : γ ^ 2 = 1 - (1 / L) * μ * (2 - (1 / L) * L) := contractionFactor_sq harg
      rw [hsq, contractionFactor_inv_sq_arg hL.ne']
      ring
    have hγ₀ : 0 ≤ γ := contractionFactor_nonneg (1 / L) μ L
    have hγ₁ : γ < 1 := contractionFactor_lt_one hL hμ hα₀ hα
    have hratio : ((1 + γ) / (1 - γ)) ^ 2 ≤ 16 * L ^ 2 / μ ^ 2 := by
      have h1 : 1 - γ > 0 := sub_pos.mpr hγ₁
      have h2 : 1 + γ > 0 := by linarith
      have hprod : (1 - γ) * (1 + γ) = μ / L := by linarith [h1_sub_γ2]
      have hrew : (1 + γ) / (1 - γ) = (1 + γ) ^ 2 / (μ / L) := by
        rw [← hprod]
        field_simp [h1.ne', h2.ne']
      have hnum : (1 + γ) ^ 2 ≤ 4 := by nlinarith
      have hle : (1 + γ) / (1 - γ) ≤ 4 * L / μ := by
        rw [hrew]
        have h3 : (1 + γ) ^ 2 / (μ / L) ≤ 4 / (μ / L) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h4 : 4 / (μ / L) = 4 * L / μ := by field_simp [hL.ne', hμ.ne']
        linarith
      calc ((1 + γ) / (1 - γ)) ^ 2 ≤ (4 * L / μ) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg h2.le h1.le) hle 2
        _ = 16 * L ^ 2 / μ ^ 2 := by ring
    have hexp_bound : γ ^ (2 * k) ≤ Real.exp (-(k : ℝ) * (μ / L)) := by
      have hγ2 : γ ^ 2 = 1 - μ / L := by linarith [h1_sub_γ2]
      have h1 : 1 - μ / L ≤ Real.exp (-(μ / L)) := by
        have h := Real.add_one_le_exp (-(μ / L))
        linarith
      have hnn : 0 ≤ 1 - μ / L := by
        rw [← hγ2]
        exact sq_nonneg γ
      calc γ ^ (2 * k) = (γ ^ 2) ^ k := pow_mul γ 2 k
        _ = (1 - μ / L) ^ k := by rw [hγ2]
        _ ≤ (Real.exp (-(μ / L))) ^ k := pow_le_pow_left₀ hnn h1 k
        _ = Real.exp ((k : ℝ) * (-(μ / L))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(k : ℝ) * (μ / L)) := by ring_nf
    have hnoise_eq : 2 * L ^ 2 * (2 * (1 / L) ^ 2 * σ ^ 2 / ((B : ℝ) * (1 - γ ^ 2))) =
        (L / μ) * (4 * σ ^ 2 / (B : ℝ)) := by
      have hBpos : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
      rw [h1_sub_γ2]
      field_simp [hL.ne', hμ.ne', hBpos]
      ring
    have hterm_exp : 2 * L ^ 2 * (2 * ((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k) * ‖x₀ - xStar‖ ^ 2) ≤
        64 * L ^ 4 / μ ^ 2 * Real.exp (-(k : ℝ) * (μ / L)) * ‖x₀ - xStar‖ ^ 2 := by
      have h1 : ((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k) ≤
          (16 * L ^ 2 / μ ^ 2) * Real.exp (-(k : ℝ) * (μ / L)) :=
        mul_le_mul hratio hexp_bound (pow_nonneg hγ₀ _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2)
      have hl : 2 * L ^ 2 * (2 * ((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k) * ‖x₀ - xStar‖ ^ 2) =
          4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * (((1 + γ) / (1 - γ)) ^ 2 * γ ^ (2 * k)) := by ring
      have hr : 64 * L ^ 4 / μ ^ 2 * Real.exp (-(k : ℝ) * (μ / L)) * ‖x₀ - xStar‖ ^ 2 =
          4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * ((16 * L ^ 2 / μ ^ 2) * Real.exp (-(k : ℝ) * (μ / L))) :=
        by ring
      linarith
    have hmul_tail := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * L ^ 2)
    have hterm1 : 2 * ‖F yN‖ ^ 2 ≤ 8 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hFyN_sq zero_le_two
      have heq : 2 * (4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2) =
          8 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 := by ring
      exact h1.trans_eq heq
    linarith

/-- Early-stopping $\widetilde{\mathcal{O}}(\epsilon^{-2})$ oracle complexity corollary of
Theorem 4.5 (`arxiv.tex`, line 502): for $\epsilon > 0$ and $D = \|x_0 - x_\star\| > 0$, choosing
$N \ge \frac{4 L D}{\epsilon}$, $B \ge \frac{16 L \sigma^2}{\mu \epsilon^2}$, and
$k \le N - 1$ with $k \ge \frac{L}{\mu} \log \frac{256 L^4 D^2}{\mu^2 \epsilon^2}$ guarantees
$\left(\mathbb{E}[\|\mathbb{F}(x_k)\|]\right)^2 \le \mathbb{E}[\|\mathbb{F}(x_k)\|^2]
\le \epsilon^2$ and $\mathbb{E}[\|\mathbb{F}(x_k)\|] \le \epsilon$. -/
theorem sDualOHM_stronglyMonotone_early_stopping {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L μ σ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hε : 0 < ε) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hmono : IsStronglyMonotoneOperator μ F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) (hD : 0 < ‖x₀ - xStar‖)
    {k : ℕ} (hk : k ≤ N - 1)
    (hN_eps : 4 * L * ‖x₀ - xStar‖ / ε ≤ (N : ℝ))
    (hB_eps : 16 * L * σ ^ 2 / (μ * ε ^ 2) ≤ (B : ℝ))
    (hk_eps : (L / μ) * Real.log (256 * L ^ 4 * ‖x₀ - xStar‖ ^ 2 / (μ ^ 2 * ε ^ 2)) ≤ (k : ℝ)) :
    let μP := sDualOHMMeasure N B ν
    let xk := sDualOHM (N := N) (B := B) (1 / L) F Fhat x₀ k
    (∫ ω, ‖F (xk ω)‖ ∂μP) ^ 2 ≤ ε ^ 2 ∧ ∫ ω, ‖F (xk ω)‖ ∂μP ≤ ε := by
  intro μP xk
  have hkN : k < N := by omega
  have hxm := sDualOHM_stronglyMeasurable hB (1 / L) hL horacle hF hFhat x₀ hkN
  have hxsq := integrable_norm_sDualOHM_sq hB (1 / L) hL horacle hF hFhat x₀ hkN
  have hFxk_m : StronglyMeasurable (fun ω ↦ F (xk ω)) :=
    (continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm
  have hFxk_sq : Integrable (fun ω ↦ ‖F (xk ω)‖ ^ 2) μP :=
    integrable_norm_comp_sq_of_isCocoercive hL hF hxm.aestronglyMeasurable hxsq
  have hFxk_norm : Integrable (fun ω ↦ ‖F (xk ω)‖) μP :=
    integrable_norm_of_integrable_norm_sq hFxk_m.aestronglyMeasurable hFxk_sq
  have hj := sq_integral_norm_le_integral_norm_sq hFxk_norm hFxk_sq
  have hrate := sDualOHM_stronglyMonotone_rate hN hB hL hμ horacle hF hmono hFhat hxStar x₀ hk
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have h1 : 8 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 ≤ ε ^ 2 / 2 := by
    have hmul : 4 * L * ‖x₀ - xStar‖ ≤ ε * (N : ℝ) := by
      have := (div_le_iff₀ hε).mp hN_eps
      linarith
    have hsq : (4 * L * ‖x₀ - xStar‖) ^ 2 ≤ (ε * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hNpos) two_pos]
    nlinarith
  have h2 : 64 * L ^ 4 / μ ^ 2 * Real.exp (-(k : ℝ) * (μ / L)) * ‖x₀ - xStar‖ ^ 2 ≤ ε ^ 2 / 4 := by
    set C : ℝ := 256 * L ^ 4 * ‖x₀ - xStar‖ ^ 2 / (μ ^ 2 * ε ^ 2)
    have hCpos : 0 < C := by positivity
    have hmul : Real.log C ≤ (k : ℝ) * (μ / L) := by
      have h := mul_le_mul_of_nonneg_left hk_eps (div_pos hμ hL).le
      have hcancel : (μ / L) * ((L / μ) * Real.log C) = Real.log C := by
        field_simp [hL.ne', hμ.ne']
      linarith
    have hexp_le : Real.exp (-(k : ℝ) * (μ / L)) ≤ C⁻¹ := by
      rw [show -(k : ℝ) * (μ / L) = -((k : ℝ) * (μ / L)) by ring, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) hCpos, ← Real.exp_log hCpos]
      exact Real.exp_le_exp.mpr hmul
    have hmul2 := mul_le_mul_of_nonneg_left hexp_le
      (by positivity : 0 ≤ 64 * L ^ 4 / μ ^ 2 * ‖x₀ - xStar‖ ^ 2)
    have hsimp : 64 * L ^ 4 / μ ^ 2 * ‖x₀ - xStar‖ ^ 2 * C⁻¹ = ε ^ 2 / 4 := by
      dsimp only [C]
      field_simp [hL.ne', hμ.ne', hε.ne', hD.ne']
      ring
    linarith
  have h3 : (L / μ) * (4 * σ ^ 2 / (B : ℝ)) ≤ ε ^ 2 / 4 := by
    have hmul : 16 * L * σ ^ 2 ≤ μ * ε ^ 2 * (B : ℝ) := by
      have := (div_le_iff₀ (mul_pos hμ (sq_pos_of_pos hε))).mp hB_eps
      linarith
    have heq : (L / μ) * (4 * σ ^ 2 / (B : ℝ)) = 4 * L * σ ^ 2 / (μ * (B : ℝ)) := by ring
    rw [heq, div_le_div_iff₀ (mul_pos hμ hBpos) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hsq_le : (∫ ω, ‖F (xk ω)‖ ∂μP) ^ 2 ≤ ε ^ 2 := by linarith
  have hnn : 0 ≤ ∫ ω, ‖F (xk ω)‖ ∂μP := integral_nonneg fun _ ↦ norm_nonneg _
  have habs := sq_le_sq.mp hsq_le
  rw [abs_of_nonneg hnn, abs_of_nonneg hε.le] at habs
  exact ⟨hsq_le, habs⟩

end StronglyMonotoneAnalysis

/-! ### Intended-Domain Joint-Satisfiability Witnesses (Section 5) -/

section ConcreteWitnesses

/-- Fair coin probability measure $\frac{1}{2} \delta_{\mathrm{true}} +
\frac{1}{2} \delta_{\mathrm{false}}$ on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [← two_mul, one_div]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_fairCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [fairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- **Intended-domain witness for Theorem 4.1**: on the $2$-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 2)` with the Park–Ryu cocoercive operator `parkRyuOp` ($L = 2$) from
Experiment 1 (`arxiv.tex`, line 555) and nonzero additive Rademacher noise ($\sigma = 1$), all
hypotheses of `sDualOHM_cocoercive_rate` hold jointly and yield the explicit rate bound. -/
theorem parkRyu_sDualOHM_witness (N B : ℕ) (hN : 1 ≤ N) (hB : 0 < B) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Fhat : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      IsStochasticOracle F Fhat fairCoinMeasure 1 ∧
      IsCocoerciveInExpectation 2 F Fhat fairCoinMeasure ∧
      StronglyMeasurable (Function.uncurry Fhat) ∧
      F xStar = 0 ∧
      xStar ≠ 0 ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2),
        ∫ ω, ‖F (sDualOHM (N := N) (B := B) 1 F Fhat x₀ (N - 1) ω)‖ ^ 2
          ∂(sDualOHMMeasure N B fairCoinMeasure) ≤
          4 * ‖x₀ - xStar‖ ^ 2 / ((1 : ℝ) ^ 2 * (N : ℝ) ^ 2) + 6 * (1 : ℝ) ^ 2 / (B : ℝ)) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := parkRyuOp (by omega : 0 < 2) 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ζ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then e₀ else -e₀
  let Fhat : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun x b ↦ F x + ζ b
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hFcoc : IsCocoercive (1 / 2 : ℝ) F := isCocoercive_half_parkRyuOp (by omega : 0 < 2) 0
  have horacle : IsStochasticOracle F Fhat fairCoinMeasure 1 := by
    refine ⟨fun x ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable,
      fun x ↦ Integrable.of_finite, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [integral_fairCoin]
      simp only [Fhat, ζ, ↓reduceIte, Bool.false_eq_true]
      module
    · rw [integral_fairCoin]
      simp only [Fhat, ζ, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, norm_neg,
        he₀_norm, one_pow, smul_eq_mul, mul_one]
      norm_num
  have hcoc : IsCocoerciveInExpectation 2 F Fhat fairCoinMeasure :=
    isCocoerciveInExpectation_additiveNoise hFcoc ζ
  have hFhat_m : StronglyMeasurable (Function.uncurry Fhat) :=
    stronglyMeasurable_uncurry_additiveNoise (continuous_of_isCocoercive two_pos hFcoc)
      StronglyMeasurable.of_discrete
  have hroot : F xStar = 0 := by
    ext i
    fin_cases i
    · change (parkRyuOp (by omega : 0 < 2) 0 xStar) 0 = 0
      simp only [parkRyuOp_apply, sub_zero, PiLp.add_apply, parkRyuH_def, Fin.val_zero, ↓reduceIte,
        Nat.cast_ofNat]
      change (1 / Real.sqrt 2 : ℝ) - 2 / Real.sqrt 2 + 1 / Real.sqrt 2 = 0
      ring
    · change (parkRyuOp (by omega : 0 < 2) 0 xStar) 1 = 0
      simp only [parkRyuOp_apply, sub_zero, PiLp.add_apply, parkRyuH_def, Fin.val_one, one_ne_zero,
        ↓reduceIte]
      change -(1 / Real.sqrt 2 : ℝ) + 1 / Real.sqrt 2 = 0
      ring
  have hne : xStar ≠ 0 := by
    intro h0
    have hcoord := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [xStar, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply, one_div,
      inv_eq_zero] at hcoord
    exact (Real.sqrt_pos.mpr two_pos).ne' hcoord
  refine ⟨F, Fhat, xStar, horacle, hcoc, hFhat_m, hroot, hne, fun x₀ ↦ ?_⟩
  exact (sDualOHM_cocoercive_rate hN hB two_pos one_pos (by norm_num) horacle hcoc hFhat_m
    hroot x₀).2

/-- **Intended-domain witness for Theorem 4.5**: on the $4$-dimensional $L^2$ minimax product space
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))` with the Huber SCSC saddle
operator `huberSaddleOp (1/2) 1 1` ($\mu = 1, M = 2, L = 4$) from Experiment 3 (`arxiv.tex`,
lines 614–619) and nonzero additive Rademacher noise ($\sigma = 1$), all hypotheses of
`sDualOHM_stronglyMonotone_rate` hold jointly and yield the explicit linear-plus-variance bound. -/
theorem huberSaddle_sDualOHM_witness (N B : ℕ) (hN : 1 ≤ N) (hB : 0 < B) :
    let Space := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    ∃ (F : Space → Space) (Fhat : Space → Bool → Space) (xStar : Space),
      IsStochasticOracle F Fhat fairCoinMeasure 1 ∧
      IsCocoercive (1 / 4 : ℝ) F ∧
      IsStronglyMonotoneOperator 1 F ∧
      StronglyMeasurable (Function.uncurry Fhat) ∧
      F xStar = 0 ∧
      (∀ (x₀ : Space) (k : ℕ), k ≤ N - 1 →
        ∫ ω, ‖F (sDualOHM (N := N) (B := B) (1 / 4) F Fhat x₀ k ω)‖ ^ 2
          ∂(sDualOHMMeasure N B fairCoinMeasure) ≤
          8 * (4 : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (N : ℝ) ^ 2 +
            64 * (4 : ℝ) ^ 4 / (1 : ℝ) ^ 2 * Real.exp (-(k : ℝ) * (1 / 4)) * ‖x₀ - xStar‖ ^ 2 +
            (4 / 1 : ℝ) * (4 * (1 : ℝ) ^ 2 / (B : ℝ))) := by
  intro Space
  let F : Space → Space := huberSaddleOp (d := 2) (1 / 2) 1 1
  let e₀ : Space := WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], 0)
  let ζ : Bool → Space := fun b ↦ if b then e₀ else -e₀
  let Fhat : Space → Bool → Space := fun z b ↦ F z + ζ b
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp only [e₀, inner_zero_right, add_zero, real_inner_self_eq_norm_sq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hFcoc : IsCocoercive (1 / 4 : ℝ) F := by
    have h := isCocoercive_huberSaddleOp (d := 2) (δ := 1 / 2) (ν := 1) (μ := 1)
      (by norm_num) (by norm_num) one_pos
    have heq : (1 : ℝ) / (1 + 1) ^ 2 = 1 / 4 := by norm_num
    rwa [heq] at h
  have hmono : IsStronglyMonotoneOperator 1 F :=
    isStronglyMonotoneOperator_huberSaddleOp (d := 2) (δ := 1 / 2) (ν := 1) (μ := 1) (by norm_num)
  have horacle : IsStochasticOracle F Fhat fairCoinMeasure 1 := by
    refine ⟨fun z ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable,
      fun z ↦ Integrable.of_finite, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [integral_fairCoin]
      simp only [Fhat, ζ, ↓reduceIte, Bool.false_eq_true]
      module
    · rw [integral_fairCoin]
      simp only [Fhat, ζ, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, norm_neg,
        he₀_norm, one_pow, smul_eq_mul, mul_one]
      norm_num
  have hFhat_m : StronglyMeasurable (Function.uncurry Fhat) :=
    stronglyMeasurable_uncurry_additiveNoise (continuous_of_isCocoercive (by norm_num) hFcoc)
      StronglyMeasurable.of_discrete
  have hroot : F 0 = 0 := by
    apply WithLp.ofLp_injective
    have hclip0 : huberClip (d := 2) 1 0 = 0 := by
      apply WithLp.ofLp_injective
      ext i
      simp [huberClip_def]
    ext i <;> simp [F, huberSaddleOp_apply, hclip0]
  refine ⟨F, Fhat, 0, horacle, hFcoc, hmono, hFhat_m, hroot, fun x₀ k hk ↦ ?_⟩
  exact sDualOHM_stronglyMonotone_rate hN hB (by norm_num : (0 : ℝ) < 4) one_pos horacle hFcoc
    hmono hFhat_m hroot x₀ hk

end ConcreteWitnesses

end Papers.arxiv_2608_12043
