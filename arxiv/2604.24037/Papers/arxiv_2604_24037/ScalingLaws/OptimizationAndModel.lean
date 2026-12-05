module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DescentRecurrence
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2604_24037.Defs
public import Papers.arxiv_2604_24037.FunctionalBlocks.Transformers
public import Papers.arxiv_2604_24037.LimitArchitecture.FixedPoints
public import Papers.arxiv_2604_24037.LipschitzNumbers

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Optimization and Model-Size Scaling Laws for Foundation Models

Formalizes Section 7.1, Section 7.2, and Appendix C.1 of `arXiv:2604.24037v1` under standard Lean
axioms:
1. **Training-steps scaling law (`\label{th7}`)**: Polyak–Łojasiewicz inequality, smooth gradient
   descent step decrease, linear function-value and iterate-norm convergence of `gdIterates`,
   exponential performance scaling laws, and compiled counterexamples for zero step sizes
   (`counterexample_thm5_zero_stepsize`) and discontinuous links
   (`counterexample_thm5_discontinuous_link`).
2. **Subset-scoped strongly quasi-nonexpansive operators (`\label{aaaaa}`)**:
   additional API for `IsStronglyQuasiNonexpansiveOn` (from
   `Papers.«arxiv-2604.24037».LimitArchitecture.FixedPoints`), bridges from
   `MonotoneOperator.IsStronglyQuasiNonexpansive` and $\alpha$-averaged operators, and
   $(\gamma / r)$-SQNE block composition.
3. **Model-size scaling laws (`\label{th8}`, `\label{aaaaa}`, `\label{corco}`)**: $O(P^{-1/2})$
   bounds for single, periodic finite-block, countable-block, and GPT-2 Pre-LN architectures,
   contractive product rates, and `counterexample_countable_block_step_jump`.

## Main declarations

- `Papers.«arxiv-2604.24037».gd_sub_le_pow`, `Papers.«arxiv-2604.24037».gd_const_step_sub_le_pow`,
  `Papers.«arxiv-2604.24037».gd_norm_sub_sq_le_pow`,
  `Papers.«arxiv-2604.24037».training_steps_scaling_law`,
  `Papers.«arxiv-2604.24037».training_steps_scaling_law_hasGradientAt`,
  `Papers.«arxiv-2604.24037».training_steps_scaling_law_excessRisk`
- `Papers.«arxiv-2604.24037».counterexample_thm5_zero_stepsize`,
  `Papers.«arxiv-2604.24037».counterexample_thm5_discontinuous_link`
- `Papers.«arxiv-2604.24037».IsStronglyQuasiNonexpansiveOn.mono`,
  `Papers.«arxiv-2604.24037».isStronglyQuasiNonexpansiveOn_averaged`,
  `Papers.«arxiv-2604.24037».isStronglyQuasiNonexpansiveOn_of_contraction`,
  `Papers.«arxiv-2604.24037».norm_sub_le_inv_one_sub_mul_of_contraction`,
  `Papers.«arxiv-2604.24037».counterexample_averaged_sqne_gamma_inversion`,
  `Papers.«arxiv-2604.24037».norm_archIterate_sub_sq_add_div_le`,
  `Papers.«arxiv-2604.24037».isStronglyQuasiNonexpansiveOn_archIterate`
- `Papers.«arxiv-2604.24037».model_size_scaling_law_single`,
  `Papers.«arxiv-2604.24037».model_size_scaling_law_finite_blocks`,
  `Papers.«arxiv-2604.24037».exists_min_residual_le_countable`,
  `Papers.«arxiv-2604.24037».norm_residual_countable_le_add_drift`,
  `Papers.«arxiv-2604.24037».model_size_scaling_law_countable`,
  `Papers.«arxiv-2604.24037».gpt2_model_size_scaling_law`,
  `Papers.«arxiv-2604.24037».gpt2_model_size_scaling_law_nonvacuous`,
  `Papers.«arxiv-2604.24037».model_size_scaling_law_contractive`,
  `Papers.«arxiv-2604.24037».counterexample_countable_block_step_jump`

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- `\label{th7}` (lines 1334–1340): `gd_sub_le_pow`, `gd_const_step_sub_le_pow`,
  `gd_norm_sub_sq_le_pow`, `training_steps_scaling_law`,
  `training_steps_scaling_law_hasGradientAt`, `training_steps_scaling_law_excessRisk`.
- `\label{th8}`, `\label{modelsize}`, `\label{aaaaa}`, `\label{corco}` (lines 1350–1390 and
  3115–3495): `norm_archIterate_sub_sq_add_div_le`,
  `isStronglyQuasiNonexpansiveOn_archIterate`, `model_size_scaling_law_single`,
  `model_size_scaling_law_finite_blocks`, `exists_min_residual_le_countable`,
  `model_size_scaling_law_countable`, `gpt2_model_size_scaling_law`,
  `model_size_scaling_law_contractive`.

## Formalization notes

1. `\label{th7}` (`LLMlimit.tex`, lines 1334–1340) states $\gamma_k \le 1 / G$ without a positive
   lower bound $\gamma_k \ge \gamma_{\min} > 0$ and leaves $g$ merely right-continuous rather than
   Lipschitz on $[0, \infty)$; see `counterexample_thm5_zero_stepsize` and
   `counterexample_thm5_discontinuous_link`.
2. Section 7.2 (`LLMlimit.tex`, line 1374) writes $\gamma = \alpha / (1 - \alpha)$ for an
   $\alpha$-averaged operator $(1 - \alpha) I + \alpha F$, inverting the sharp constant
   $(1 - \alpha) / \alpha$; see `isStronglyQuasiNonexpansiveOn_averaged` and
   `counterexample_averaged_sqne_gamma_inversion`.
3. Appendix C.1 (`LLMlimit.tex`, lines 3463–3467) treats $f_k = T_{k-1} f_{k-1}$ as $T_k f_{k-1}$
   when claiming residual antitonicity; see `counterexample_countable_block_step_jump` and the
   direct subregularity proof in `model_size_scaling_law_countable`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Section 7.1 — Training-Steps Scaling Law (`\label{th7}`) and Counterexamples -/

section TrainingStepsScaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (K : ℕ) :
    Real.sqrt (a ^ K) = (Real.sqrt a) ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha K), ih, pow_succ]

/-- Quadratic lower bound and Polyak–Łojasiewicz inequality from first-order $\mu$-strong
convexity at a stationary point `gradF W_star = 0`. -/
theorem norm_grad_sq_ge_two_mul_sub_of_strongConvex {μ : ℝ} (hμ : 0 < μ) {F : H → ℝ}
    {gradF : H → H}
    (hsc : ∀ x y : H, F x + ⟪gradF x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y)
    {W_star : H} (hstar : gradF W_star = 0) (w : H) :
    (μ / 2) * ‖w - W_star‖ ^ 2 ≤ F w - F W_star ∧
      2 * μ * (F w - F W_star) ≤ ‖gradF w‖ ^ 2 := by
  have hlow : F W_star + (μ / 2) * ‖w - W_star‖ ^ 2 ≤ F w := by
    have h := hsc W_star w; rwa [hstar, inner_zero_left, add_zero] at h
  refine ⟨by linarith, ?_⟩
  have h1 := hsc w W_star
  rw [show W_star - w = -(w - W_star) by abel, inner_neg_right, norm_neg] at h1
  have hcs : ⟪gradF w, w - W_star⟫_ℝ ≤ ‖gradF w‖ * ‖w - W_star‖ := real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖gradF w‖ - μ * ‖w - W_star‖)]

/-- One-step function-value decrease $F(w - \gamma \nabla F(w)) \le F(w) - \frac{\gamma}{2}
\|\nabla F(w)\|^2$ for a $G$-smooth objective with $0 \le \gamma \le 1 / G$. -/
theorem smooth_gd_step_le {G : ℝ} (hG : 0 < G) {F : H → ℝ} {gradF : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad G F gradF) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγG : γ ≤ 1 / G)
    (w : H) : F (w - γ • gradF w) ≤ F w - (γ / 2) * ‖gradF w‖ ^ 2 := by
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq w (w - γ • gradF w)
  have hsub : w - γ • gradF w - w = -(γ • gradF w) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg hγ0] at hup
  have hγG' : G * γ ≤ 1 := (le_div_iff₀' hG).mp hγG
  have hquad : G / 2 * (γ * ‖gradF w‖) ^ 2 ≤ (γ / 2) * ‖gradF w‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right (show G * γ ^ 2 ≤ γ by nlinarith) (sq_nonneg ‖gradF w‖)
    linarith
  linarith

/-- Function-value linear convergence of `gdIterates` on a $\mu$-strongly convex, $G$-smooth
objective for variable step sizes $\gamma_k \in [\gamma_{\min}, 1 / G]$. -/
theorem gd_sub_le_pow {μ G γ_min : ℝ} (hμ : 0 < μ) (hG : 0 < G) {F : H → ℝ} {gradF : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad G F gradF)
    (hsc : ∀ x y : H, F x + ⟪gradF x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y)
    {W_star : H} (hstar : gradF W_star = 0) {γ : ℕ → ℝ} (hγ_min : 0 ≤ γ_min)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ 1 / G) (W₀ : H) (K : ℕ) :
    F (gdIterates gradF γ W₀ K) - F W_star ≤ (1 - γ_min * μ) ^ K * (F W₀ - F W_star) := by
  let Δ : ℕ → ℝ := fun k ↦ F (gdIterates gradF γ W₀ k) - F W_star
  have hΔ_nn : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ by
    have hlow := (norm_grad_sq_ge_two_mul_sub_of_strongConvex hμ hsc hstar
      (gdIterates gradF γ W₀ j)).1
    dsimp only [Δ]; linarith [show 0 ≤ (μ / 2) * ‖gdIterates gradF γ W₀ j - W_star‖ ^ 2 by
      positivity]
  have hstep : ∀ j ≥ 0, (γ_min * μ) * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    set w := gdIterates gradF γ W₀ j
    have hgd := smooth_gd_step_le hG hsmooth (hγ_min.trans (hγ j).1) (hγ j).2 w
    have hpl := (norm_grad_sq_ge_two_mul_sub_of_strongConvex hμ hsc hstar w).2
    have h1 : (γ_min / 2) * ‖gradF w‖ ^ 2 ≤ (γ j / 2) * ‖gradF w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [(hγ j).1]) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hpl (div_nonneg hγ_min zero_le_two)
    change (γ_min * μ) * (F w - F W_star) ≤
      (F w - F W_star) - (F (gdIterates gradF γ W₀ (j + 1)) - F W_star)
    rw [gdIterates_succ]; linarith
  simpa [Δ] using Optimization.linear_descent_le_pow hΔ_nn hstep (Nat.zero_le K)

/-- Constant-step specialization $\gamma_k = 1 / G$ yielding the exact rate $(1 - \mu / G)^K$. -/
theorem gd_const_step_sub_le_pow {μ G : ℝ} (hμ : 0 < μ) (hG : 0 < G) {F : H → ℝ}
    {gradF : H → H} (hsmooth : TauCeti.HasLipschitzGrad G F gradF)
    (hsc : ∀ x y : H, F x + ⟪gradF x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y)
    {W_star : H} (hstar : gradF W_star = 0) (W₀ : H) (K : ℕ) :
    F (gdIterates gradF (fun _ ↦ 1 / G) W₀ K) - F W_star ≤
      (1 - μ / G) ^ K * (F W₀ - F W_star) := by
  have h := gd_sub_le_pow hμ hG hsmooth hsc hstar (one_div_nonneg.mpr hG.le)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) W₀ K
  rwa [one_div_mul_eq_div] at h

/-- Iterate-norm linear convergence $\|W_K - W^*\|^2 \le (1 - \gamma_{\min} \mu)^K \|W_0 - W^*\|^2$
of `gdIterates` for $\mu$-strongly convex, $G$-smooth objectives. -/
theorem gd_norm_sub_sq_le_pow {μ G γ_min : ℝ} (hμ : 0 < μ) (hG : 0 < G) {F : H → ℝ}
    {gradF : H → H} (hsmooth : TauCeti.HasLipschitzGrad G F gradF)
    (hsc : ∀ x y : H, F x + ⟪gradF x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y)
    {W_star : H} (hstar : gradF W_star = 0) {γ : ℕ → ℝ} (hγ_min : 0 ≤ γ_min)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ 1 / G) (W₀ : H) (K : ℕ) :
    ‖gdIterates gradF γ W₀ K - W_star‖ ^ 2 ≤ (1 - γ_min * μ) ^ K * ‖W₀ - W_star‖ ^ 2 := by
  have hmin : IsMinOn F univ W_star := fun w _ ↦ by
    change F W_star ≤ F w
    have hlow := (norm_grad_sq_ge_two_mul_sub_of_strongConvex hμ hsc hstar w).1
    linarith [show 0 ≤ (μ / 2) * ‖w - W_star‖ ^ 2 by positivity]
  let Δ : ℕ → ℝ := fun k ↦ ‖gdIterates gradF γ W₀ k - W_star‖ ^ 2
  have hΔ_nn : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ sq_nonneg _
  have hstep : ∀ j ≥ 0, (γ_min * μ) * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    set w := gdIterates gradF γ W₀ j
    have hγ0 : 0 ≤ γ j := hγ_min.trans (hγ j).1
    have hγG : γ j * G ≤ 1 := (le_div_iff₀ hG).mp (hγ j).2
    have hsub : w - γ j • gradF w - W_star = (w - W_star) - γ j • gradF w := sub_right_comm ..
    have hexp : ‖(w - W_star) - γ j • gradF w‖ ^ 2 =
        ‖w - W_star‖ ^ 2 - 2 * γ j * ⟪gradF w, w - W_star⟫_ℝ + γ j ^ 2 * ‖gradF w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ0, inner_smul_right, real_inner_comm]
      ring
    have hcoerc : (F w - F W_star) + (μ / 2) * ‖w - W_star‖ ^ 2 ≤ ⟪gradF w, w - W_star⟫_ℝ := by
      have h := hsc w W_star
      rw [show W_star - w = -(w - W_star) by abel, inner_neg_right, norm_neg] at h; linarith
    have hself := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin w
    have hF_nn : 0 ≤ F w - F W_star := sub_nonneg.mpr (hmin (mem_univ w))
    have hrem : γ j ^ 2 * ‖gradF w‖ ^ 2 ≤ 2 * γ j * (F w - F W_star) := by
      have h1 := mul_le_mul_of_nonneg_left hself (sq_nonneg (γ j))
      have h3 : γ j * (γ j * G) ≤ γ j * 1 := mul_le_mul_of_nonneg_left hγG hγ0
      nlinarith
    have h1 : 2 * γ j * ((F w - F W_star) + (μ / 2) * ‖w - W_star‖ ^ 2) ≤
        2 * γ j * ⟪gradF w, w - W_star⟫_ℝ := mul_le_mul_of_nonneg_left hcoerc (by positivity)
    have h2 : (γ_min * μ) * ‖w - W_star‖ ^ 2 ≤ (γ j * μ) * ‖w - W_star‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hγ j).1 hμ.le) (sq_nonneg _)
    change (γ_min * μ) * ‖w - W_star‖ ^ 2 ≤
      ‖w - W_star‖ ^ 2 - ‖gdIterates gradF γ W₀ (j + 1) - W_star‖ ^ 2
    rw [gdIterates_succ, hsub, hexp]; linarith
  simpa [Δ] using Optimization.linear_descent_le_pow hΔ_nn hstep (Nat.zero_le K)

/-- **Training-Steps Scaling Law (`\label{th7}`, `StrongConvexOn` formulation)**: for a
$\mu$-strongly convex, $G$-smooth objective $F$ with global minimizer $W^*$, step sizes
$\gamma_k \in [\gamma_{\min}, 1 / G]$ ($\gamma_{\min} > 0$), and an $L_g$-Lipschitz performance
link $g$ on $[0, \infty)$, the performance gap decays exponentially at rate
$\beta = 1 - \gamma_{\min} \mu \in [0, 1)$. -/
theorem training_steps_scaling_law {μ G γ_min : ℝ} {L_g : ℝ≥0} (hμ : 0 < μ) (hμG : μ ≤ G)
    {F : H → ℝ} {gradF : H → H} (hsmooth : TauCeti.HasLipschitzGrad G F gradF)
    (hsc : StrongConvexOn univ μ F) {W_star : H} (hstar : gradF W_star = 0)
    {γ : ℕ → ℝ} (hγ_min : 0 < γ_min)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ 1 / G) {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    (W₀ : H) :
    (1 - γ_min * μ) ∈ Ico (0 : ℝ) 1 ∧
      ∀ K : ℕ, |g (F (gdIterates gradF γ W₀ K) - F W_star) - g 0| ≤
        ((L_g : ℝ) * (F W₀ - F W_star)) * (1 - γ_min * μ) ^ K := by
  have hG : 0 < G := hμ.trans_le hμG
  have hsc' : ∀ x y : H, F x + ⟪gradF x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y := fun x y ↦
    hsc.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
  have hβ_lt : 1 - γ_min * μ < 1 := by linarith [mul_pos hγ_min hμ]
  have hβ_nn : 0 ≤ 1 - γ_min * μ := by
    have hmul : γ_min * μ ≤ (1 / G) * G :=
      mul_le_mul ((hγ 0).1.trans (hγ 0).2) hμG hμ.le (one_div_nonneg.mpr hG.le)
    rw [one_div_mul_cancel hG.ne'] at hmul; linarith
  refine ⟨⟨hβ_nn, hβ_lt⟩, fun K ↦ ?_⟩
  have hlow := (norm_grad_sq_ge_two_mul_sub_of_strongConvex hμ hsc' hstar
    (gdIterates gradF γ W₀ K)).1
  have hFK_ge : F W_star ≤ F (gdIterates gradF γ W₀ K) := by
    linarith [show 0 ≤ (μ / 2) * ‖gdIterates gradF γ W₀ K - W_star‖ ^ 2 by positivity]
  have hlip := hg.dist_le_mul _ (mem_Ici.mpr (sub_nonneg.mpr hFK_ge)) 0 (mem_Ici.mpr le_rfl)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hFK_ge)] at hlip
  have hpow := gd_sub_le_pow hμ hG hsmooth hsc' hstar hγ_min.le hγ W₀ K
  calc |g (F (gdIterates gradF γ W₀ K) - F W_star) - g 0|
      ≤ (L_g : ℝ) * (F (gdIterates gradF γ W₀ K) - F W_star) := hlip
    _ ≤ (L_g : ℝ) * ((1 - γ_min * μ) ^ K * (F W₀ - F W_star)) :=
        mul_le_mul_of_nonneg_left hpow L_g.coe_nonneg
    _ = ((L_g : ℝ) * (F W₀ - F W_star)) * (1 - γ_min * μ) ^ K := by ring

/-- Hilbert-space `HasGradientAt` specialization of `training_steps_scaling_law` with constant step
size $\gamma_k = 1 / G$ and exact rate $\beta = 1 - \mu / G$. -/
theorem training_steps_scaling_law_hasGradientAt [CompleteSpace H] {μ : ℝ} {G L_g : ℝ≥0}
    (hμ : 0 < μ) (hμG : μ ≤ (G : ℝ)) {F : H → ℝ} {gradF : H → H}
    (hgrad : ∀ x, HasGradientAt F (gradF x) x) (hlip_grad : LipschitzWith G gradF)
    (hsc : StrongConvexOn univ μ F) {W_star : H} (hstar : gradF W_star = 0)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0)) (W₀ : H) :
    (1 - μ / (G : ℝ)) ∈ Ico (0 : ℝ) 1 ∧
      ∀ K : ℕ,
        |g (F (gdIterates gradF (fun _ ↦ 1 / (G : ℝ)) W₀ K) - F W_star) - g 0| ≤
          ((L_g : ℝ) * (F W₀ - F W_star)) * (1 - μ / (G : ℝ)) ^ K := by
  have hG_pos : 0 < (G : ℝ) := hμ.trans_le hμG
  have hsmooth : TauCeti.HasLipschitzGrad (G : ℝ) F gradF :=
    ⟨G.coe_nonneg, fun x ↦ by
      have hf := (hgrad x).hasFDerivAt
      have heq : InnerProductSpace.toDual ℝ H (gradF x) = innerSL ℝ (gradF x) :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rwa [heq] at hf,
     fun x y ↦ by simpa [dist_eq_norm] using hlip_grad.dist_le_mul x y⟩
  have hres := training_steps_scaling_law hμ hμG hsmooth hsc hstar (one_div_pos.mpr hG_pos)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) hg W₀
  rwa [one_div_mul_eq_div] at hres

omit [InnerProductSpace ℝ H] in
/-- Population-risk Lipschitz stability under uniform parameter-to-prediction Lipschitzness. -/
theorem abs_populationRisk_sub_le_of_lipschitz {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [PseudoMetricSpace Ŷ] (P_data : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_data]
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ : ℝ≥0} (hℓ : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {model : H → 𝒳 → Ŷ} {L_m : ℝ}
    (hmodel : ∀ w₁ w₂ x, dist (model w₁ x) (model w₂ x) ≤ L_m * ‖w₁ - w₂‖)
    {w₁ w₂ : H} (hint₁ : Integrable (fun z ↦ ℓ (model w₁ z.1) z.2) P_data)
    (hint₂ : Integrable (fun z ↦ ℓ (model w₂ z.1) z.2) P_data) :
    |populationRisk P_data ℓ (model w₁) - populationRisk P_data ℓ (model w₂)| ≤
      (L₀ : ℝ) * L_m * ‖w₁ - w₂‖ := by
  rw [populationRisk_def, populationRisk_def, ← integral_sub hint₁ hint₂]
  have hpt : ∀ z : 𝒳 × 𝒴,
      |ℓ (model w₁ z.1) z.2 - ℓ (model w₂ z.1) z.2| ≤ (L₀ : ℝ) * L_m * ‖w₁ - w₂‖ := fun z ↦ by
    have h1 := (hℓ z.2).dist_le_mul (model w₁ z.1) (model w₂ z.1)
    rw [Real.dist_eq] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (hmodel w₁ w₂ z.1) L₀.coe_nonneg).trans_eq
      (mul_assoc ..).symm)
  have hni := norm_integral_le_integral_norm
    (μ := P_data) (fun z : 𝒳 × 𝒴 ↦ ℓ (model w₁ z.1) z.2 - ℓ (model w₂ z.1) z.2)
  simp only [Real.norm_eq_abs] at hni
  exact hni.trans ((integral_mono (hint₁.sub hint₂).abs (integrable_const _) hpt).trans_eq
    (by simp))

/-- **Parametric Excess-Risk Training-Steps Scaling Law (`\label{th7}`)**: when `gdIterates`
minimizes a $\mu$-strongly convex, $G$-smooth training objective $F : H \to \mathbb{R}$ and the
model predictions are $L_m$-Lipschitz in the parameter vector, the evaluated performance gap on
population `excessRisk` decays exponentially at rate $\sqrt{1 - \gamma_{\min} \mu} \in [0, 1)$. -/
theorem training_steps_scaling_law_excessRisk {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [PseudoMetricSpace Ŷ] (P_data : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_data]
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ L_g : ℝ≥0} (hℓ : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {model : H → 𝒳 → Ŷ} {ℱ : Set (𝒳 → Ŷ)} (hmem : ∀ w, model w ∈ ℱ)
    (hbdd : BddBelow (populationRisk P_data ℓ '' ℱ))
    (hint : ∀ w, Integrable (fun z ↦ ℓ (model w z.1) z.2) P_data)
    {L_m : ℝ} (hLm : 0 ≤ L_m)
    (hmodel : ∀ w₁ w₂ x, dist (model w₁ x) (model w₂ x) ≤ L_m * ‖w₁ - w₂‖)
    {μ G γ_min : ℝ} (hμ : 0 < μ) (hμG : μ ≤ G) {F : H → ℝ} {gradF : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad G F gradF) (hsc : StrongConvexOn univ μ F)
    {W_star : H} (hstar : gradF W_star = 0) {γ : ℕ → ℝ} (hγ_min : 0 < γ_min)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ 1 / G) {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    (W₀ : H) :
    Real.sqrt (1 - γ_min * μ) ∈ Ico (0 : ℝ) 1 ∧
      ∀ K : ℕ,
        |g (excessRisk P_data ℓ ℱ (model (gdIterates gradF γ W₀ K))) -
          g (excessRisk P_data ℓ ℱ (model W_star))| ≤
          ((L_g : ℝ) * (L₀ : ℝ) * L_m * ‖W₀ - W_star‖) *
            (Real.sqrt (1 - γ_min * μ)) ^ K := by
  have hG : 0 < G := hμ.trans_le hμG
  have hsc' : ∀ x y : H, F x + ⟪gradF x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y := fun x y ↦
    hsc.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
  have hβ_lt : 1 - γ_min * μ < 1 := by linarith [mul_pos hγ_min hμ]
  have hβ_nn : 0 ≤ 1 - γ_min * μ := by
    have hmul : γ_min * μ ≤ (1 / G) * G :=
      mul_le_mul ((hγ 0).1.trans (hγ 0).2) hμG hμ.le (one_div_nonneg.mpr hG.le)
    rw [one_div_mul_cancel hG.ne'] at hmul; linarith
  have hsqrt_lt : Real.sqrt (1 - γ_min * μ) < 1 :=
    (Real.sqrt_lt_sqrt hβ_nn hβ_lt).trans_eq Real.sqrt_one
  refine ⟨⟨Real.sqrt_nonneg _, hsqrt_lt⟩, fun K ↦ ?_⟩
  set wK := gdIterates gradF γ W₀ K
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr (excessRisk_nonneg (hmem wK) hbdd))
    _ (mem_Ici.mpr (excessRisk_nonneg (hmem W_star) hbdd))
  rw [Real.dist_eq, Real.dist_eq, excessRisk_sub_excessRisk] at hglip
  have hpop := abs_populationRisk_sub_le_of_lipschitz P_data hℓ hmodel (hint wK) (hint W_star)
  have hsq := gd_norm_sub_sq_le_pow hμ hG hsmooth hsc' hstar hγ_min.le hγ W₀ K
  have hnorm : ‖wK - W_star‖ ≤ (Real.sqrt (1 - γ_min * μ)) ^ K * ‖W₀ - W_star‖ := by
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (pow_nonneg hβ_nn K),
      sqrt_pow_eq hβ_nn K, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  calc |g (excessRisk P_data ℓ ℱ (model wK)) - g (excessRisk P_data ℓ ℱ (model W_star))|
      ≤ (L_g : ℝ) * |populationRisk P_data ℓ (model wK) -
          populationRisk P_data ℓ (model W_star)| := hglip
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * L_m * ‖wK - W_star‖) :=
        mul_le_mul_of_nonneg_left hpop L_g.coe_nonneg
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * L_m * ((Real.sqrt (1 - γ_min * μ)) ^ K * ‖W₀ - W_star‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm (mul_nonneg L₀.coe_nonneg hLm)) L_g.coe_nonneg
    _ = ((L_g : ℝ) * (L₀ : ℝ) * L_m * ‖W₀ - W_star‖) * (Real.sqrt (1 - γ_min * μ)) ^ K := by
        ring

end TrainingStepsScaling

section TrainingStepsCounterexamples

private lemma strongConvexOn_half_sq : StrongConvexOn univ 1 (fun w : ℝ ↦ w ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid : (a * x + b * y) ^ 2 / 2 =
      a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (1 : ℝ) / 2 * a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  linarith

private lemma hasLipschitzGrad_half_sq :
    TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ w ^ 2 / 2) (id : ℝ → ℝ) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) x x := by
    simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
  exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [mul_comm])

/-- **Counterexample to `\label{th7}` without a positive step-size lower bound**: for
$F(w) = w^2 / 2$ ($\mu = G = 1$, $W^* = 0$, $W_0 = 1$) and $\gamma_k = 0 \le 1 / G$, every literal
hypothesis of `\label{th7}` holds with $g = \mathrm{id}$, yet $|F(W_K) - F(W^*)| = 1 / 2$ for all
$K$ and cannot be bounded by $C \beta^K$ for any $\beta \in [0, 1)$. -/
theorem counterexample_thm5_zero_stepsize :
    let F : ℝ → ℝ := fun w ↦ w ^ 2 / 2
    let γ : ℕ → ℝ := fun _ ↦ 0
    StrongConvexOn univ 1 F ∧
      TauCeti.HasLipschitzGrad 1 F id ∧
      IsPerformanceLink id ∧
      (∀ k, 0 ≤ γ k ∧ γ k ≤ 1 / (1 : ℝ)) ∧
      (∀ K : ℕ, |F (gdIterates id γ 1 K) - F 0| = 1 / 2) ∧
      ¬ ∃ (C : ℝ) (β : ℝ), β ∈ Ico (0 : ℝ) 1 ∧
        ∀ K : ℕ, |F (gdIterates id γ 1 K) - F 0| ≤ C * β ^ K := by
  have hiter : ∀ K : ℕ, gdIterates (id : ℝ → ℝ) (fun _ ↦ 0) 1 K = 1 := fun K ↦ by
    induction K with
    | zero => rfl
    | succ K ih => simp [gdIterates_succ, ih]
  refine ⟨strongConvexOn_half_sq, hasLipschitzGrad_half_sq, isPerformanceLink_id,
    fun _ ↦ ⟨le_rfl, by norm_num⟩, fun K ↦ by rw [hiter K]; norm_num, ?_⟩
  rintro ⟨C, β, ⟨hβ0, hβ1⟩, hbd⟩
  have hlim : Tendsto (fun K : ℕ ↦ C * β ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul C
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hle := hbd K; rw [hiter K] at hle; norm_num at hle
  linarith [show C * β ^ K < 1 / 4 from hK]

/-- **Counterexample to `\label{th7}` for discontinuous `IsPerformanceLink` functions**: on
$P = \delta_{((), 1)}$, sample $D_1 = ((), 0)$, squared loss $\ell(\hat{y}, y) = (\hat{y} - y)^2 /
2$, empirical objective $F(w) = w^2 / 2$ ($\mu = G = 1$, $W^* = 0$), step size $\gamma_k = 1 / 2$,
and step link $g(x) = \mathbf{1}_{x < 1 / 2}$, population excess risk approaches $1 / 2$ strictly
from below along $W_K = 2^{-K}$, so $|g(E_K) - g(E_\infty)| = 1$ for every $K \in \mathbb{N}$. -/
theorem counterexample_thm5_discontinuous_link :
    let P_data : Measure (Unit × ℝ) := Measure.dirac ((), (1 : ℝ))
    let ℓ : ℝ → ℝ → ℝ := fun yhat y ↦ (yhat - y) ^ 2 / 2
    let model : ℝ → Unit → ℝ := fun w _ ↦ w
    let D : Fin 1 → Unit × ℝ := fun _ ↦ ((), 0)
    let F : ℝ → ℝ := fun w ↦ empiricalRisk ℓ (model w) D
    let g : ℝ → ℝ := fun x ↦ if x < 1 / 2 then (1 : ℝ) else 0
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    IsProbabilityMeasure P_data ∧
      StrongConvexOn univ 1 F ∧
      TauCeti.HasLipschitzGrad 1 F id ∧
      IsPerformanceLink g ∧
      (∀ k, 1 / 2 ≤ γ k ∧ γ k ≤ 1 / (1 : ℝ)) ∧
      (∀ K : ℕ, |g (excessRisk P_data ℓ univ (model (gdIterates id γ 1 K))) -
        g (excessRisk P_data ℓ univ (model 0))| = 1) ∧
      ¬ Tendsto (fun K : ℕ ↦ g (excessRisk P_data ℓ univ (model (gdIterates id γ 1 K))))
        atTop (𝓝 (g (excessRisk P_data ℓ univ (model 0)))) := by
  intro P_data ℓ model D F g γ
  have hF_eq : F = fun w : ℝ ↦ w ^ 2 / 2 := by ext w; simp [F, empiricalRisk_def, ℓ, model, D]
  have hpop : ∀ w : ℝ, populationRisk P_data ℓ (model w) = (w - 1) ^ 2 / 2 := fun w ↦ by
    simp [populationRisk_def, P_data, ℓ, model]
  have hℓ_nn : ∀ a b, 0 ≤ ℓ a b := fun a b ↦ by dsimp [ℓ]; positivity
  have hinf : sInf (populationRisk P_data ℓ '' (univ : Set (Unit → ℝ))) = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg ?_)
    · refine csInf_le ⟨0, ?_⟩ ⟨model 1, mem_univ _, by simp [hpop]⟩
      rintro _ ⟨f, _, rfl⟩; exact populationRisk_nonneg P_data hℓ_nn f
    · rintro _ ⟨f, _, rfl⟩; exact populationRisk_nonneg P_data hℓ_nn f
  have hex : ∀ w : ℝ, excessRisk P_data ℓ univ (model w) = (w - 1) ^ 2 / 2 := fun w ↦ by
    rw [excessRisk_def, hpop w, hinf, sub_zero]
  have hiter : ∀ K : ℕ, gdIterates (id : ℝ → ℝ) γ 1 K = (1 / 2 : ℝ) ^ K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [gdIterates_succ, ih]; dsimp [γ]; ring
  have hgK : ∀ K : ℕ, g (excessRisk P_data ℓ univ (model (gdIterates id γ 1 K))) = 1 := fun K ↦ by
    rw [hiter K, hex]
    have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := pow_pos (by norm_num) K
    have hp_le : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlt : ((1 / 2 : ℝ) ^ K - 1) ^ 2 / 2 < 1 / 2 := by nlinarith
    exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
  have hg0 : g (excessRisk P_data ℓ univ (model 0)) = 0 := by rw [hex]; norm_num [g]
  refine ⟨inferInstance, hF_eq ▸ strongConvexOn_half_sq, hF_eq ▸ hasLipschitzGrad_half_sq,
    isPerformanceLink_step_lt (1 / 2), fun _ ↦ ⟨le_rfl, by norm_num⟩,
    fun K ↦ by rw [hgK K, hg0]; norm_num, fun htend ↦ ?_⟩
  simp [hgK, hg0] at htend

end TrainingStepsCounterexamples

/-! ### 2. Subset-Scoped Strongly Quasi-Nonexpansive Operators and Block Composition -/

section StronglyQuasiNonexpansiveOn

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Antitonicity of `IsStronglyQuasiNonexpansiveOn` in $\gamma$ and subset inclusion. -/
theorem IsStronglyQuasiNonexpansiveOn.mono {D₁ D₂ : Set H} {γ₁ γ₂ : ℝ} {T : H → H}
    (hT : IsStronglyQuasiNonexpansiveOn γ₂ D₂ T) (hD : D₁ ⊆ D₂) (hγ : γ₁ ≤ γ₂) :
    IsStronglyQuasiNonexpansiveOn γ₁ D₁ T := fun x hx z hz hfix ↦ by
  linarith [hT x (hD hx) z (hD hz) hfix, mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖x - T x‖)]

/-- The identity operator is $\gamma$-strongly quasi-nonexpansive on every set for every
$\gamma \in \mathbb{R}$. -/
theorem isStronglyQuasiNonexpansiveOn_id (D : Set H) (γ : ℝ) :
    IsStronglyQuasiNonexpansiveOn γ D (id : H → H) := fun _ _ _ _ _ ↦ by simp

/-- Global `MonotoneOperator.IsStronglyQuasiNonexpansive` implies `IsStronglyQuasiNonexpansiveOn`
on every subset `D`. -/
theorem isStronglyQuasiNonexpansiveOn_of_global {γ : ℝ} {T : H → H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive γ T) (D : Set H) :
    IsStronglyQuasiNonexpansiveOn γ D T := fun x _ z _ hfix ↦ hT x z hfix

/-- Equivalence between `IsStronglyQuasiNonexpansiveOn univ` and
`MonotoneOperator.IsStronglyQuasiNonexpansive`. -/
theorem isStronglyQuasiNonexpansiveOn_univ_iff {γ : ℝ} {T : H → H} :
    IsStronglyQuasiNonexpansiveOn γ (univ : Set H) T ↔
      MonotoneOperator.IsStronglyQuasiNonexpansive γ T := by
  simp only [isStronglyQuasiNonexpansiveOn_iff, MonotoneOperator.isStronglyQuasiNonexpansive_iff,
    mem_univ, Function.mem_fixedPoints_iff, true_imp_iff]

/-- Every $\alpha$-averaged operator $(1 - \alpha) I + \alpha F$ ($\alpha \in (0, 1)$) of a
$1$-Lipschitz map $F$ on a subset $D$ of a real inner product space is
$\frac{1 - \alpha}{\alpha}$-strongly quasi-nonexpansive on $D$. -/
theorem isStronglyQuasiNonexpansiveOn_averaged {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {F : E → E}
    (hF : LipschitzOnWith 1 F D) :
    IsStronglyQuasiNonexpansiveOn ((1 - α) / α) D (fun x ↦ (1 - α) • x + α • F x) := by
  intro x hx z hz hfix
  have hFz : F z = z := by
    have h1 : α • (F z - z) = 0 := by
      have : (1 - α) • z + α • F z - z = 0 := sub_eq_zero.mpr hfix
      have heq : (1 - α) • z + α • F z - z = α • (F z - z) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hα0.ne')
  have hsub : (1 - α) • x + α • F x - z = (1 - α) • (x - z) + α • (F x - F z) := by
    calc (1 - α) • x + α • F x - z
        = x - α • x + α • F x - (z - α • z + α • z) := by rw [sub_smul, one_smul, sub_add_cancel]
      _ = (x - z) - α • (x - z) + α • (F x - F z) := by rw [hFz, smul_sub, smul_sub]; abel
      _ = (1 - α) • (x - z) + α • (F x - F z) := by rw [sub_smul, one_smul]
  have hres : x - ((1 - α) • x + α • F x) = α • (x - F x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hdiff : (x - z) - (F x - F z) = x - F x := by rw [hFz]; abel
  have hlip : ‖F x - F z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have hd := hF.dist_le_mul x hx z hz
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff, hres, norm_smul,
    Real.norm_of_nonneg hα0.le, mul_pow]
  have hcancel : (1 - α) / α * (α ^ 2 * ‖x - F x‖ ^ 2) = α * (1 - α) * ‖x - F x‖ ^ 2 := by
    field_simp [hα0.ne']
  rw [hcancel]; nlinarith

/-- **Counterexample to the inverted $\gamma = \alpha / (1 - \alpha)$ parameter in Section 7.2
(`LLMlimit.tex`, line 1374)**: for $\alpha = 2 / 3$ and $F(x) = -x$ on $\mathbb{R}$,
$T(x) = (1 - \alpha) x + \alpha F(x) = -x / 3$ is $(1/2)$-SQNE (with $(1 - \alpha)/\alpha = 1/2$),
yet fails $(\alpha / (1 - \alpha))$-SQNE ($\gamma = 2$) at $x = 1, z = 0$. -/
theorem counterexample_averaged_sqne_gamma_inversion :
    let α : ℝ := 2 / 3
    let F : ℝ → ℝ := fun x ↦ -x
    let T : ℝ → ℝ := fun x ↦ (1 - α) • x + α • F x
    LipschitzOnWith 1 F univ ∧ T 0 = 0 ∧
      IsStronglyQuasiNonexpansiveOn ((1 - α) / α) univ T ∧
      ¬ IsStronglyQuasiNonexpansiveOn (α / (1 - α)) univ T := by
  intro α F T
  have hF : LipschitzOnWith 1 F univ :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simp [F, Real.dist_eq]).lipschitzOnWith
  refine ⟨hF, by simp [T, F], isStronglyQuasiNonexpansiveOn_averaged (by norm_num) (by norm_num) hF,
    fun h ↦ ?_⟩
  have h0 := h 1 (mem_univ _) 0 (mem_univ _) (by simp [T, F])
  dsimp [T, F, α] at h0; norm_num at h0

/-- **Lemma C.2 (`LLMlimit.tex`, lines 3221–3314)**: if $T_0, \dots, T_{r-1}$ ($r \ge 1$) map $D$
into $D$ and are $\gamma$-strongly quasi-nonexpansive ($\gamma \ge 0$) on $D$ at a common fixed
point $z \in D$, then for any binary exponents $\alpha : \mathbb{N} \to \mathrm{Bool}$, the
composite block $U$ of length $r$ satisfies $\|U x - z\|^2 + \frac{\gamma}{r} \|x - U x\|^2 \le
\|x - z\|^2$ for every $x \in D$. -/
theorem norm_archIterate_sub_sq_add_div_le {D : Set H} {γ : ℝ} (hγ : 0 ≤ γ) {r : ℕ} (hr : 0 < r)
    {T : ℕ → H → H} (hmaps : ∀ i < r, MapsTo (T i) D D)
    (hsqne : ∀ i < r, IsStronglyQuasiNonexpansiveOn γ D (T i))
    (α : ℕ → Bool) {x z : H} (hx : x ∈ D) (hz : z ∈ D) (hfix : ∀ i < r, T i z = z) :
    let S : ℕ → H → H := fun i ↦ if α i then T i else id
    ‖archIterate S r x - z‖ ^ 2 + (γ / (r : ℝ)) * ‖x - archIterate S r x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  intro S
  have hS_maps : ∀ j ≤ r, archIterate S j x ∈ D := fun j hj ↦ by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [archIterate_succ]; dsimp only [S]
      cases α j <;> [exact ih (Nat.le_of_succ_le hj);
        exact hmaps j (Nat.lt_of_succ_le hj) (ih (Nat.le_of_succ_le hj))]
  have hstep : ∀ j ∈ Finset.range r,
      γ * ‖archIterate S j x - archIterate S (j + 1) x‖ ^ 2 ≤
        ‖archIterate S j x - z‖ ^ 2 - ‖archIterate S (j + 1) x - z‖ ^ 2 := fun j hj ↦ by
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hxj : archIterate S j x ∈ D := hS_maps j hj_lt.le
    rw [archIterate_succ]; dsimp only [S]
    cases α j
    · simp
    · simp only [↓reduceIte]; linarith [hsqne j hj_lt _ hxj z hz (hfix j hj_lt)]
  have hsum_tele : γ * ∑ j ∈ Finset.range r,
      ‖archIterate S j x - archIterate S (j + 1) x‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - ‖archIterate S r x - z‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range r, γ * ‖archIterate S j x - archIterate S (j + 1) x‖ ^ 2
        ≤ ∑ j ∈ Finset.range r,
            (‖archIterate S j x - z‖ ^ 2 - ‖archIterate S (j + 1) x - z‖ ^ 2) :=
          Finset.sum_le_sum hstep
      _ = ‖archIterate S 0 x - z‖ ^ 2 - ‖archIterate S r x - z‖ ^ 2 :=
          Finset.sum_range_sub' (fun j ↦ ‖archIterate S j x - z‖ ^ 2) r
      _ = ‖x - z‖ ^ 2 - ‖archIterate S r x - z‖ ^ 2 := by simp
  have hdiff_eq : x - archIterate S r x =
      ∑ j ∈ Finset.range r, (archIterate S j x - archIterate S (j + 1) x) := by
    simpa using (Finset.sum_range_sub' (fun j ↦ archIterate S j x) r).symm
  have hcs : ‖x - archIterate S r x‖ ^ 2 ≤
      (r : ℝ) * ∑ j ∈ Finset.range r, ‖archIterate S j x - archIterate S (j + 1) x‖ ^ 2 := by
    rw [hdiff_eq]
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le (Finset.range r) fun j ↦ archIterate S j x - archIterate S (j + 1) x) 2
    have hcheb := sq_sum_le_card_mul_sum_sq (s := Finset.range r)
      (f := fun j ↦ ‖archIterate S j x - archIterate S (j + 1) x‖)
    rw [Finset.card_range] at hcheb; exact htri.trans hcheb
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm := mul_le_mul_of_nonneg_left hcs (div_nonneg hγ hr_pos.le)
  have hcancel : (γ / (r : ℝ)) *
      ((r : ℝ) * ∑ j ∈ Finset.range r, ‖archIterate S j x - archIterate S (j + 1) x‖ ^ 2) =
      γ * ∑ j ∈ Finset.range r, ‖archIterate S j x - archIterate S (j + 1) x‖ ^ 2 := by
    field_simp [hr_pos.ne']
  rw [hcancel] at hm; linarith

/-- Full `IsStronglyQuasiNonexpansiveOn (γ / r) D` closure for composite blocks `U` on a normed
group when $\gamma > 0$ and the blocks admit at least one common fixed point in $D$. -/
theorem isStronglyQuasiNonexpansiveOn_archIterate {E : Type*} [NormedAddCommGroup E] {D : Set E}
    {γ : ℝ} (hγ : 0 < γ) {r : ℕ} (hr : 0 < r) {T : ℕ → E → E}
    (hmaps : ∀ i < r, MapsTo (T i) D D)
    (hsqne : ∀ i < r, IsStronglyQuasiNonexpansiveOn γ D (T i))
    (hcommon : ∃ z₀ ∈ D, ∀ i < r, T i z₀ = z₀) (α : ℕ → Bool) :
    IsStronglyQuasiNonexpansiveOn (γ / (r : ℝ)) D
      (archIterate (fun i ↦ if α i then T i else id) r) := by
  let S : ℕ → E → E := fun i ↦ if α i then T i else id
  obtain ⟨z₀, hz₀D, hz₀_fix⟩ := hcommon
  have hS_maps : ∀ j ≤ r, ∀ w ∈ D, archIterate S j w ∈ D := fun j hj w hw ↦ by
    induction j with
    | zero => exact hw
    | succ j ih =>
      rw [archIterate_succ]; dsimp only [S]
      cases α j <;> [exact ih (Nat.le_of_succ_le hj);
        exact hmaps j (Nat.lt_of_succ_le hj) (ih (Nat.le_of_succ_le hj))]
  intro x hx z hz hUz
  change archIterate S r z = z at hUz
  have hstep_z : ∀ j ∈ Finset.range r,
      γ * ‖archIterate S j z - archIterate S (j + 1) z‖ ^ 2 ≤
        ‖archIterate S j z - z₀‖ ^ 2 - ‖archIterate S (j + 1) z - z₀‖ ^ 2 := fun j hj ↦ by
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hzj : archIterate S j z ∈ D := hS_maps j hj_lt.le z hz
    rw [archIterate_succ]; dsimp only [S]
    cases α j
    · simp
    · simp only [↓reduceIte]; linarith [hsqne j hj_lt _ hzj z₀ hz₀D (hz₀_fix j hj_lt)]
  have hsum_zero : ∑ j ∈ Finset.range r, ‖archIterate S j z - archIterate S (j + 1) z‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul :
        γ * ∑ j ∈ Finset.range r, ‖archIterate S j z - archIterate S (j + 1) z‖ ^ 2 ≤ 0 := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range r, γ * ‖archIterate S j z - archIterate S (j + 1) z‖ ^ 2
          ≤ ∑ j ∈ Finset.range r,
              (‖archIterate S j z - z₀‖ ^ 2 - ‖archIterate S (j + 1) z - z₀‖ ^ 2) :=
            Finset.sum_le_sum hstep_z
        _ = ‖archIterate S 0 z - z₀‖ ^ 2 - ‖archIterate S r z - z₀‖ ^ 2 :=
            Finset.sum_range_sub' (fun j ↦ ‖archIterate S j z - z₀‖ ^ 2) r
        _ = 0 := by simp [hUz]
    exact nonpos_of_mul_nonpos_right hmul hγ
  have hzero_each : ∀ j < r, archIterate S (j + 1) z = archIterate S j z := fun j hj ↦ by
    have hsq0 : ‖archIterate S j z - archIterate S (j + 1) z‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero j
        (Finset.mem_range.mpr hj)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  have hall_eq_z : ∀ j ≤ r, archIterate S j z = z := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [hzero_each j (Nat.lt_of_succ_le hj), ih (Nat.le_of_succ_le hj)]
  have hS_fix : ∀ j < r, S j z = z := fun j hj ↦ by
    have h1 := hzero_each j hj; rwa [archIterate_succ, hall_eq_z j hj.le] at h1
  let T_eff : ℕ → E → E := fun j ↦ if α j then T j else id
  have hTeff_maps : ∀ i < r, MapsTo (T_eff i) D D := fun i hi ↦ by
    dsimp [T_eff]; cases α i <;> [exact mapsTo_id D; exact hmaps i hi]
  have hTeff_sqne : ∀ i < r, IsStronglyQuasiNonexpansiveOn γ D (T_eff i) := fun i hi ↦ by
    dsimp [T_eff]; cases α i <;> [exact isStronglyQuasiNonexpansiveOn_id D γ; exact hsqne i hi]
  have hcongr : archIterate S r = archIterate (fun i ↦ if α i then T_eff i else id) r := by
    ext w; refine archIterate_congr (fun i _ ↦ ?_) w; dsimp [S, T_eff]; cases α i <;> rfl
  change ‖archIterate S r x - z‖ ^ 2 + (γ / (r : ℝ)) * ‖x - archIterate S r x‖ ^ 2 ≤ ‖x - z‖ ^ 2
  rw [hcongr]
  exact norm_archIterate_sub_sq_add_div_le hγ.le hr hTeff_maps hTeff_sqne α hx hz hS_fix

end StronglyQuasiNonexpansiveOn

/-! ### 3. Section 7.2 & Appendix C.1 — Model-Size Scaling Laws (`\label{th8}`, `\label{corco}`) -/

section ModelSizeScaling

variable {H : Type*} [SeminormedAddCommGroup H]

private lemma inv_sqrt_eq_rpow_param {d_param K : ℕ} (hd : 1 ≤ d_param) (hK : 1 ≤ K) :
    (Real.sqrt (K : ℝ))⁻¹ =
      Real.sqrt (d_param : ℝ) *
        (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [totalParamCount_const]
  have hd_pos : (0 : ℝ) < d_param := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hP_pos : (0 : ℝ) < ((K * d_param : ℕ) : ℝ) := by positivity
  rw [Real.rpow_neg hP_pos.le, ← Real.sqrt_eq_rpow, Nat.cast_mul, Real.sqrt_mul hK_pos.le]
  have h1 : Real.sqrt (d_param : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have h2 : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
  field_simp [h1, h2]

private lemma inv_sqrt_add_one_le_rpow_param {d_param K : ℕ} (hd : 1 ≤ d_param) (hK : 1 ≤ K) :
    (Real.sqrt ((K : ℝ) + 1))⁻¹ ≤
      Real.sqrt (d_param : ℝ) *
        (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [← inv_sqrt_eq_rpow_param hd hK]
  exact inv_anti₀ (Real.sqrt_pos.mpr hK_pos) (Real.sqrt_le_sqrt (by linarith))

/-- Antitonicity of fixed-point residuals $k \mapsto \|T(T^k f_0) - T^k f_0\|$ for a $1$-Lipschitz
self-map $T$ on $D$. -/
theorem norm_apply_iterate_sub_antitone {D : Set H} {T : H → H} (hmaps : MapsTo T D D)
    (hlip : LipschitzOnWith 1 T D) {f₀ : H} (hf₀ : f₀ ∈ D) :
    Antitone (fun k : ℕ ↦ ‖T (T^[k] f₀) - T^[k] f₀‖) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hkD : T^[k] f₀ ∈ D := hmaps.iterate k hf₀
  rw [Function.iterate_succ_apply']
  simpa [dist_eq_norm] using hlip.dist_le_mul (T (T^[k] f₀)) (hmaps hkD) (T^[k] f₀) hkD

/-- Finite-horizon residual sum and $O((K + 1)^{-1/2})$ last-iterate residual decay for a
$1$-Lipschitz, $\gamma$-SQNE self-map $T$ on $D$. -/
theorem norm_apply_iterate_sub_le_of_sqne {D : Set H} {γ : ℝ} (hγ : 0 < γ) {T : H → H}
    (hmaps : MapsTo T D D) (hlip : LipschitzOnWith 1 T D)
    (hsqne : IsStronglyQuasiNonexpansiveOn γ D T) {f₀ f_star : H} (hf₀ : f₀ ∈ D)
    (hf_star : f_star ∈ D) (hfix : T f_star = f_star) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2 ≤ ‖f₀ - f_star‖ ^ 2 / γ ∧
      ‖T (T^[K] f₀) - T^[K] f₀‖ ≤ ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) := by
  have hsum : γ * ∑ k ∈ Finset.range (K + 1), ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2 ≤
      ‖f₀ - f_star‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (K + 1),
        γ * ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2 ≤
          ‖T^[k] f₀ - f_star‖ ^ 2 - ‖T^[k + 1] f₀ - f_star‖ ^ 2 := fun k _ ↦ by
      have h := hsqne (T^[k] f₀) (hmaps.iterate k hf₀) f_star hf_star hfix
      rw [Function.iterate_succ_apply', norm_sub_rev (T (T^[k] f₀)) (T^[k] f₀)]; linarith
    calc ∑ k ∈ Finset.range (K + 1), γ * ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2
        ≤ ∑ k ∈ Finset.range (K + 1),
            (‖T^[k] f₀ - f_star‖ ^ 2 - ‖T^[k + 1] f₀ - f_star‖ ^ 2) := Finset.sum_le_sum hstep
      _ = ‖T^[0] f₀ - f_star‖ ^ 2 - ‖T^[K + 1] f₀ - f_star‖ ^ 2 :=
          Finset.sum_range_sub' (fun k ↦ ‖T^[k] f₀ - f_star‖ ^ 2) (K + 1)
      _ ≤ ‖f₀ - f_star‖ ^ 2 := by simp
  refine ⟨(le_div_iff₀' hγ).mpr hsum, ?_⟩
  have hanti := norm_apply_iterate_sub_antitone hmaps hlip hf₀
  have hlow : ((K : ℝ) + 1) * ‖T (T^[K] f₀) - T^[K] f₀‖ ^ 2 ≤
      ∑ k ∈ Finset.range (K + 1), ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2 := by
    have h1 : ∀ k ∈ Finset.range (K + 1),
        ‖T (T^[K] f₀) - T^[K] f₀‖ ^ 2 ≤ ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2 := fun k hk ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h1
  have hsq_le : ‖T (T^[K] f₀) - T^[K] f₀‖ ^ 2 ≤ ‖f₀ - f_star‖ ^ 2 / (γ * ((K : ℝ) + 1)) := by
    rw [le_div_iff₀' (by positivity : 0 < γ * ((K : ℝ) + 1))]
    calc γ * ((K : ℝ) + 1) * ‖T (T^[K] f₀) - T^[K] f₀‖ ^ 2
        = γ * (((K : ℝ) + 1) * ‖T (T^[K] f₀) - T^[K] f₀‖ ^ 2) := by ring
      _ ≤ γ * ∑ k ∈ Finset.range (K + 1), ‖T (T^[k] f₀) - T^[k] f₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlow hγ.le
      _ ≤ ‖f₀ - f_star‖ ^ 2 := hsum
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **Single-Operator Model-Size Scaling Law (`\label{modelsize}`, `LLMlimit.tex`, lines
3123–3189)**: $O(P^{-1/2})$ architecture-error bound for repeated iteration $f_K = T^K f_0$ of a
$1$-Lipschitz, $\gamma$-SQNE self-map $T$ satisfying $\|f - f^*\| \le C_{\mathrm{err}} \|f - T f\|$.
-/
theorem model_size_scaling_law_single {D : Set H} {γ C_err R_inf : ℝ} {L₀ L_g : ℝ≥0}
    (hγ : 0 < γ) (hC : 0 ≤ C_err) {T : H → H} (hmaps : MapsTo T D D)
    (hlip : LipschitzOnWith 1 T D) (hsqne : IsStronglyQuasiNonexpansiveOn γ D T)
    {f₀ f_star : H} (hf₀ : f₀ ∈ D) (hf_star : f_star ∈ D) (hfix : T f_star = f_star)
    (herr : ∀ f ∈ D, ‖f - f_star‖ ≤ C_err * ‖f - T f‖)
    {R : H → ℝ} (hR : LipschitzOnWith L₀ R D) (hR_inf : ∀ f ∈ D, R_inf ≤ R f)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {d_param K : ℕ} (hd : 1 ≤ d_param) (hK : 1 ≤ K) :
    ‖T^[K] f₀ - f_star‖ ≤ C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) ∧
      |g (R (T^[K] f₀) - R_inf) - g (R f_star - R_inf)| ≤
        ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ * Real.sqrt (d_param : ℝ) /
          Real.sqrt γ) * (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hres := (norm_apply_iterate_sub_le_of_sqne hγ hmaps hlip hsqne hf₀ hf_star hfix K).2
  have hKD : T^[K] f₀ ∈ D := hmaps.iterate K hf₀
  have hdist : ‖T^[K] f₀ - f_star‖ ≤ C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) := by
    calc ‖T^[K] f₀ - f_star‖
        ≤ C_err * ‖T^[K] f₀ - T (T^[K] f₀)‖ := herr (T^[K] f₀) hKD
      _ = C_err * ‖T (T^[K] f₀) - T^[K] f₀‖ := by rw [norm_sub_rev]
      _ ≤ C_err * (‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hres hC
      _ = C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) := (mul_div_assoc ..).symm
  refine ⟨hdist, ?_⟩
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr (sub_nonneg.mpr (hR_inf _ hKD)))
    _ (mem_Ici.mpr (sub_nonneg.mpr (hR_inf _ hf_star)))
  have hRlip := hR.dist_le_mul _ hKD _ hf_star
  rw [Real.dist_eq, Real.dist_eq, show (R (T^[K] f₀) - R_inf) - (R f_star - R_inf) =
      R (T^[K] f₀) - R f_star by ring] at hglip
  rw [Real.dist_eq, dist_eq_norm] at hRlip
  have hparam := inv_sqrt_add_one_le_rpow_param hd hK
  have hsplit : C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) =
      (C_err * ‖f₀ - f_star‖ / Real.sqrt γ) * (Real.sqrt ((K : ℝ) + 1))⁻¹ := by
    rw [Real.sqrt_mul hγ.le, div_mul_eq_div_div, div_eq_mul_inv]
  calc |g (R (T^[K] f₀) - R_inf) - g (R f_star - R_inf)|
      ≤ (L_g : ℝ) * |R (T^[K] f₀) - R f_star| := hglip
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * ‖T^[K] f₀ - f_star‖) :=
        mul_le_mul_of_nonneg_left hRlip L_g.coe_nonneg
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * (C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist L₀.coe_nonneg) L_g.coe_nonneg
    _ = ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ / Real.sqrt γ) *
          (Real.sqrt ((K : ℝ) + 1))⁻¹ := by rw [hsplit]; ring
    _ ≤ ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ / Real.sqrt γ) *
          (Real.sqrt (d_param : ℝ) *
            (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hparam (by positivity)
    _ = ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ * Real.sqrt (d_param : ℝ) / Real.sqrt γ) *
          (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Finite-Block Model-Size Scaling Law (`\label{aaaaa}`, `LLMlimit.tex`, lines 3195–3358)**:
combining the $(\gamma / r)$-SQNE block lemma with `model_size_scaling_law_single` yields the
explicit $\sqrt{r} \, O(P^{-1/2})$ scaling bound for periodic composite blocks $U$. -/
theorem model_size_scaling_law_finite_blocks {E : Type*} [NormedAddCommGroup E] {D : Set E}
    {γ C_err R_inf : ℝ} {L₀ L_g : ℝ≥0} (hγ : 0 < γ) (hC : 0 ≤ C_err) {r : ℕ} (hr : 0 < r)
    {T : ℕ → E → E} (hmaps : ∀ i < r, MapsTo (T i) D D)
    (hlip : ∀ i < r, LipschitzOnWith 1 (T i) D)
    (hsqne : ∀ i < r, IsStronglyQuasiNonexpansiveOn γ D (T i)) (α : ℕ → Bool)
    {f₀ f_star : E} (hf₀ : f₀ ∈ D) (hf_star : f_star ∈ D) (hfix : ∀ i < r, T i f_star = f_star)
    (herr : ∀ f ∈ D, ‖f - f_star‖ ≤
      C_err * ‖f - archIterate (fun i ↦ if α i then T i else id) r f‖)
    {R : E → ℝ} (hR : LipschitzOnWith L₀ R D) (hR_inf : ∀ f ∈ D, R_inf ≤ R f)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {d_param K : ℕ} (hd : 1 ≤ d_param) (hK : 1 ≤ K) :
    let U := archIterate (fun i ↦ if α i then T i else id) r
    ‖U^[K] f₀ - f_star‖ ≤
        Real.sqrt (r : ℝ) * C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) ∧
      |g (R (U^[K] f₀) - R_inf) - g (R f_star - R_inf)| ≤
        (Real.sqrt (r : ℝ) * (L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ *
          Real.sqrt (d_param : ℝ) / Real.sqrt γ) *
            (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro U
  let S : ℕ → E → E := fun i ↦ if α i then T i else id
  have hS_maps : ∀ i, MapsTo (if i < r then S i else id) D D := fun i ↦ by
    split_ifs with hi
    · dsimp [S]; cases α i <;> [exact mapsTo_id D; exact hmaps i hi]
    · exact mapsTo_id D
  have hU_eq : U = archIterate (fun i ↦ if i < r then S i else id) r := by
    ext x; exact archIterate_congr (fun i hi ↦ by dsimp [S]; simp [hi]) x
  have hU_maps : MapsTo U D D := fun x hx ↦ by
    rw [hU_eq]; exact archIterate_mem_of_mapsTo hS_maps hx r
  have hU_lip : LipschitzOnWith 1 U D := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hU_eq]
    have hbd := dist_archIterate_le_prod hS_maps (K := fun _ ↦ (1 : ℝ)) (L := r)
      (fun _ ↦ zero_le_one) (fun i hi u hu v hv ↦ by
        have hif : (if i < r then S i else id) = S i := by split_ifs; rfl
        rw [hif]; dsimp [S]; cases α i
        · simp
        · simpa using (hlip i hi).dist_le_mul u hu v hv) hx hy
    simpa using hbd
  have hS_fix : ∀ i, (if i < r then S i else id) f_star = f_star := fun i ↦ by
    split_ifs with hi
    · dsimp [S]; cases α i <;> [rfl; exact hfix i hi]
    · rfl
  have hU_fix : U f_star = f_star := by
    rw [hU_eq]; exact archIterate_eq_self_of_forall_fixed hS_fix r
  have hU_sqne : IsStronglyQuasiNonexpansiveOn (γ / (r : ℝ)) D U :=
    isStronglyQuasiNonexpansiveOn_archIterate hγ hr hmaps hsqne ⟨f_star, hf_star, hfix⟩ α
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsingle := model_size_scaling_law_single (div_pos hγ hr_pos) hC hU_maps hU_lip hU_sqne
    hf₀ hf_star hU_fix herr hR hR_inf hg hd hK
  have h1 : C_err * ‖f₀ - f_star‖ / Real.sqrt (γ / (r : ℝ) * ((K : ℝ) + 1)) =
      Real.sqrt (r : ℝ) * C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) := by
    rw [show γ / (r : ℝ) * ((K : ℝ) + 1) = (γ * ((K : ℝ) + 1)) / (r : ℝ) by ring,
      Real.sqrt_div (by positivity), div_div_eq_mul_div]; ring
  have h2 : ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ * Real.sqrt (d_param : ℝ) /
      Real.sqrt (γ / (r : ℝ))) =
      Real.sqrt (r : ℝ) * (L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ *
        Real.sqrt (d_param : ℝ) / Real.sqrt γ := by
    rw [Real.sqrt_div hγ.le, div_div_eq_mul_div]; ring
  exact ⟨hsingle.1.trans_eq h1, hsingle.2.trans_eq (congrArg (· * _) h2)⟩

/-- Best-iterate $O((K + 1)^{-1/2})$ residual bound for any countable sequence of $\gamma$-SQNE
self-maps $T_k$ on $D$ sharing a fixed point $f^* \in D$. -/
theorem exists_min_residual_le_countable {D : Set H} {γ : ℝ} (hγ : 0 < γ) {T_seq : ℕ → H → H}
    (hmaps : ∀ k, MapsTo (T_seq k) D D)
    (hsqne : ∀ k, IsStronglyQuasiNonexpansiveOn γ D (T_seq k))
    {f₀ f_star : H} (hf₀ : f₀ ∈ D) (hf_star : f_star ∈ D) (hfix : ∀ k, T_seq k f_star = f_star)
    (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2 ≤
      ‖f₀ - f_star‖ ^ 2 / γ ∧
    ∃ k ≤ K, ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ≤
      ‖f₀ - f_star‖ / Real.sqrt (γ * ((K : ℝ) + 1)) := by
  have hsum : γ * ∑ k ∈ Finset.range (K + 1),
      ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2 ≤ ‖f₀ - f_star‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (K + 1),
        γ * ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2 ≤
          ‖archIterate T_seq k f₀ - f_star‖ ^ 2 -
            ‖archIterate T_seq (k + 1) f₀ - f_star‖ ^ 2 := fun k _ ↦ by
      have h := hsqne k _ (archIterate_mem_of_mapsTo hmaps hf₀ k) f_star hf_star (hfix k)
      rw [archIterate_succ, norm_sub_rev (T_seq k _) _]; linarith
    calc ∑ k ∈ Finset.range (K + 1),
            γ * ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2
        ≤ ∑ k ∈ Finset.range (K + 1),
            (‖archIterate T_seq k f₀ - f_star‖ ^ 2 -
              ‖archIterate T_seq (k + 1) f₀ - f_star‖ ^ 2) := Finset.sum_le_sum hstep
      _ = ‖archIterate T_seq 0 f₀ - f_star‖ ^ 2 -
            ‖archIterate T_seq (K + 1) f₀ - f_star‖ ^ 2 :=
          Finset.sum_range_sub' (fun k ↦ ‖archIterate T_seq k f₀ - f_star‖ ^ 2) (K + 1)
      _ ≤ ‖f₀ - f_star‖ ^ 2 := by simp
  refine ⟨(le_div_iff₀' hγ).mpr hsum, ?_⟩
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range (K + 1))
    (fun j ↦ ‖T_seq j (archIterate T_seq j f₀) - archIterate T_seq j f₀‖)
    Finset.nonempty_range_add_one
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem), ?_⟩
  have hlow : ((K : ℝ) + 1) *
      ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2 ≤
      ∑ j ∈ Finset.range (K + 1),
        ‖T_seq j (archIterate T_seq j f₀) - archIterate T_seq j f₀‖ ^ 2 := by
    have h1 : ∀ j ∈ Finset.range (K + 1),
        ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2 ≤
          ‖T_seq j (archIterate T_seq j f₀) - archIterate T_seq j f₀‖ ^ 2 := fun j hj ↦
      pow_le_pow_left₀ (norm_nonneg _) (hk_min j hj) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h1
  have hsq_le : ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2 ≤
      ‖f₀ - f_star‖ ^ 2 / (γ * ((K : ℝ) + 1)) := by
    rw [le_div_iff₀' (by positivity : 0 < γ * ((K : ℝ) + 1))]
    calc γ * ((K : ℝ) + 1) * ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2
        = γ * (((K : ℝ) + 1) *
            ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ ^ 2) := by ring
      _ ≤ γ * ∑ j ∈ Finset.range (K + 1),
            ‖T_seq j (archIterate T_seq j f₀) - archIterate T_seq j f₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlow hγ.le
      _ ≤ ‖f₀ - f_star‖ ^ 2 := hsum
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Repaired one-step residual inequality $\|T_{k+1} f_{k+1} - f_{k+1}\| \le \|T_k f_k - f_k\| +
\delta_k$ when $T_{k+1}$ is $1$-Lipschitz on $D$ and $\sup_{x \in D} \|T_{k+1} x - T_k x\| \le
\delta_k$. -/
theorem norm_residual_countable_le_add_drift {D : Set H} {T_seq : ℕ → H → H}
    (hmaps : ∀ k, MapsTo (T_seq k) D D) {k : ℕ} (hlip : LipschitzOnWith 1 (T_seq (k + 1)) D)
    {δ : ℝ} (hdrift : ∀ x ∈ D, ‖T_seq (k + 1) x - T_seq k x‖ ≤ δ)
    {f₀ : H} (hf₀ : f₀ ∈ D) :
    ‖T_seq (k + 1) (archIterate T_seq (k + 1) f₀) - archIterate T_seq (k + 1) f₀‖ ≤
      ‖T_seq k (archIterate T_seq k f₀) - archIterate T_seq k f₀‖ + δ := by
  set fk := archIterate T_seq k f₀
  have hfk : fk ∈ D := archIterate_mem_of_mapsTo hmaps hf₀ k
  rw [archIterate_succ, show T_seq (k + 1) (T_seq k fk) - T_seq k fk =
    (T_seq (k + 1) (T_seq k fk) - T_seq (k + 1) fk) + (T_seq (k + 1) fk - T_seq k fk) by abel]
  have h1 := hlip.dist_le_mul (T_seq k fk) (hmaps k hfk) fk hfk
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  exact (norm_add_le ..).trans (add_le_add h1 (hdrift fk hfk))

/-- **Countable-Block Model-Size Scaling Law (`\label{th8}`, `LLMlimit.tex`, lines 1361–1367 and
3405–3495)**: under $\gamma$-SQNE descent and metric subregularity
$\|f - f^*\| \le C_{\mathrm{err}} \|f - T_k f\|$, `archIterate T_seq K f₀` enjoys both Q-linear
contraction at rate $\sqrt{1 - \gamma / C_{\mathrm{err}}^2}$ and the explicit $O(P^{-1/2})$
architecture-error scaling law. -/
theorem model_size_scaling_law_countable {D : Set H} {γ C_err R_inf : ℝ} {L₀ L_g : ℝ≥0}
    (hγ : 0 < γ) (hC : 0 < C_err) {T_seq : ℕ → H → H} (hmaps : ∀ k, MapsTo (T_seq k) D D)
    (hsqne : ∀ k, IsStronglyQuasiNonexpansiveOn γ D (T_seq k))
    {f₀ f_star : H} (hf₀ : f₀ ∈ D) (hf_star : f_star ∈ D) (hfix : ∀ k, T_seq k f_star = f_star)
    (herr : ∀ k, ∀ f ∈ D, ‖f - f_star‖ ≤ C_err * ‖f - T_seq k f‖)
    {R : H → ℝ} (hR : LipschitzOnWith L₀ R D) (hR_inf : ∀ f ∈ D, R_inf ≤ R f)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {d_param K : ℕ} (hd : 1 ≤ d_param) (hK : 1 ≤ K) :
    ‖archIterate T_seq K f₀ - f_star‖ ^ 2 ≤
        (1 - γ / C_err ^ 2) ^ K * ‖f₀ - f_star‖ ^ 2 ∧
      ‖archIterate T_seq K f₀ - f_star‖ ≤
        C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * (K : ℝ)) ∧
      |g (R (archIterate T_seq K f₀) - R_inf) - g (R f_star - R_inf)| ≤
        ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ * Real.sqrt (d_param : ℝ) /
          Real.sqrt γ) * (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let Δ : ℕ → ℝ := fun k ↦ ‖archIterate T_seq k f₀ - f_star‖ ^ 2
  have hΔ_nn : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ sq_nonneg _
  have hstep : ∀ j ≥ 0, (γ / C_err ^ 2) * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    set fj := archIterate T_seq j f₀
    have hfj : fj ∈ D := archIterate_mem_of_mapsTo hmaps hf₀ j
    have he := (div_le_iff₀' hC).mpr (herr j fj hfj)
    have he_sq : ‖fj - f_star‖ ^ 2 / C_err ^ 2 ≤ ‖fj - T_seq j fj‖ ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hC.le) he 2
    have hmul := mul_le_mul_of_nonneg_left he_sq hγ.le
    have hsq := hsqne j fj hfj f_star hf_star (hfix j)
    dsimp only [Δ]; rw [archIterate_succ]
    linarith [show γ * (‖fj - f_star‖ ^ 2 / C_err ^ 2) = (γ / C_err ^ 2) * ‖fj - f_star‖ ^ 2 by
      ring]
  have hlin := Optimization.linear_descent_le_pow hΔ_nn hstep (Nat.zero_le K)
  simp only [Nat.sub_zero, Δ, archIterate_zero] at hlin
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdist : ‖archIterate T_seq K f₀ - f_star‖ ≤
      C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * (K : ℝ)) := by
    rcases eq_or_lt_of_le (hΔ_nn 0 le_rfl) with h0 | hpos
    · have h0' : ‖archIterate T_seq K f₀ - f_star‖ ^ 2 ≤ 0 := by
        dsimp only [Δ, archIterate_zero] at h0; rw [← h0, mul_zero] at hlin; exact hlin
      have hz : ‖archIterate T_seq K f₀ - f_star‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm h0' (sq_nonneg _))
      rw [hz]; positivity
    · have hq_le1 : γ / C_err ^ 2 ≤ 1 := Optimization.le_one_of_linear_descent hΔ_nn hstep hpos
      have h1mq_nn : 0 ≤ 1 - γ / C_err ^ 2 := by linarith
      have hbern : 1 + (K : ℝ) * (γ / C_err ^ 2) ≤ (1 + γ / C_err ^ 2) ^ K :=
        one_add_mul_le_pow (by linarith [div_pos hγ (sq_pos_of_pos hC)]) K
      have hpow_prod : (1 - γ / C_err ^ 2) ^ K * (1 + γ / C_err ^ 2) ^ K ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg h1mq_nn (by positivity))
          (by nlinarith [sq_nonneg (γ / C_err ^ 2)])
      have hpow_le : (1 - γ / C_err ^ 2) ^ K ≤ 1 / ((K : ℝ) * (γ / C_err ^ 2)) := by
        rw [le_div_iff₀ (by positivity : 0 < (K : ℝ) * (γ / C_err ^ 2))]
        nlinarith [mul_le_mul_of_nonneg_left hbern (pow_nonneg h1mq_nn K), pow_nonneg h1mq_nn K]
      have hsq_le : ‖archIterate T_seq K f₀ - f_star‖ ^ 2 ≤
          (C_err * ‖f₀ - f_star‖) ^ 2 / (γ * (K : ℝ)) :=
        (hlin.trans (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _))).trans_eq
          (by field_simp [hC.ne', hγ.ne', hK_pos.ne'])
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (by positivity)] at hsqrt
  refine ⟨hlin, hdist, ?_⟩
  have hKD : archIterate T_seq K f₀ ∈ D := archIterate_mem_of_mapsTo hmaps hf₀ K
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr (sub_nonneg.mpr (hR_inf _ hKD)))
    _ (mem_Ici.mpr (sub_nonneg.mpr (hR_inf _ hf_star)))
  have hRlip := hR.dist_le_mul _ hKD _ hf_star
  rw [Real.dist_eq, Real.dist_eq, show (R (archIterate T_seq K f₀) - R_inf) -
      (R f_star - R_inf) = R (archIterate T_seq K f₀) - R f_star by ring] at hglip
  rw [Real.dist_eq, dist_eq_norm] at hRlip
  have hsplit : C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * (K : ℝ)) =
      (C_err * ‖f₀ - f_star‖ / Real.sqrt γ) * (Real.sqrt (K : ℝ))⁻¹ := by
    rw [Real.sqrt_mul hγ.le, div_mul_eq_div_div, div_eq_mul_inv]
  calc |g (R (archIterate T_seq K f₀) - R_inf) - g (R f_star - R_inf)|
      ≤ (L_g : ℝ) * |R (archIterate T_seq K f₀) - R f_star| := hglip
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * ‖archIterate T_seq K f₀ - f_star‖) :=
        mul_le_mul_of_nonneg_left hRlip L_g.coe_nonneg
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * (C_err * ‖f₀ - f_star‖ / Real.sqrt (γ * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist L₀.coe_nonneg) L_g.coe_nonneg
    _ = ((L_g : ℝ) * (L₀ : ℝ) * C_err * ‖f₀ - f_star‖ * Real.sqrt (d_param : ℝ) / Real.sqrt γ) *
          (totalParamCount (fun _ ↦ d_param) K : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hsplit, inv_sqrt_eq_rpow_param hd hK]; ring

/-- Every `q`-contraction (`0 ≤ q < 1`) on `D` is `((1 - q) / (1 + q))`-SQNE on `D`. -/
theorem isStronglyQuasiNonexpansiveOn_of_contraction {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {T : E → E} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontr : ∀ X ∈ D, ∀ Y ∈ D, ‖T X - T Y‖ ≤ q * ‖X - Y‖) :
    IsStronglyQuasiNonexpansiveOn ((1 - q) / (1 + q)) D T := fun X hX Z hZ hTZ ↦ by
  have hTZ_le : ‖T X - Z‖ ≤ q * ‖X - Z‖ := by simpa only [hTZ] using hcontr X hX Z hZ
  have htri : ‖X - T X‖ ≤ (1 + q) * ‖X - Z‖ := by
    have hsub : ‖X - T X‖ ≤ ‖X - Z‖ + ‖T X - Z‖ := by
      simpa only [norm_sub_rev (T X) Z] using norm_sub_le_norm_sub_add_norm_sub X Z (T X)
    linarith
  have h1q : (1 - q) / (1 + q) * ‖X - T X‖ ^ 2 ≤ (1 - q ^ 2) * ‖X - Z‖ ^ 2 := by
    have hsq : ‖X - T X‖ ^ 2 ≤ (1 + q) ^ 2 * ‖X - Z‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiv : (1 - q) / (1 + q) * ((1 + q) ^ 2 * ‖X - Z‖ ^ 2) = (1 - q ^ 2) * ‖X - Z‖ ^ 2 := by
      have hpos : (1 + q) ≠ 0 := by linarith
      field_simp; ring
    exact (mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith) (by linarith))).trans_eq hdiv
  have hsq_le : ‖T X - Z‖ ^ 2 ≤ q ^ 2 * ‖X - Z‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hTZ_le 2
  linarith

/-- Every `q`-contraction (`q < 1`) on `D` fixing `Z_star ∈ D` satisfies `(1 - q)⁻¹`-metric
subregularity `‖X - Z_star‖ ≤ (1 - q)⁻¹ * ‖X - T X‖` on `D`. -/
theorem norm_sub_le_inv_one_sub_mul_of_contraction {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {T : E → E} {q : ℝ} (hq1 : q < 1)
    (hcontr : ∀ X ∈ D, ∀ Y ∈ D, ‖T X - T Y‖ ≤ q * ‖X - Y‖)
    {Z_star : E} (hZ_mem : Z_star ∈ D) (hfix : T Z_star = Z_star) {X : E} (hX : X ∈ D) :
    ‖X - Z_star‖ ≤ (1 - q)⁻¹ * ‖X - T X‖ := by
  have hTZ_le : ‖T X - Z_star‖ ≤ q * ‖X - Z_star‖ := by
    simpa only [hfix] using hcontr X hX Z_star hZ_mem
  have htri : ‖X - Z_star‖ ≤ ‖X - T X‖ + ‖T X - Z_star‖ :=
    norm_sub_le_norm_sub_add_norm_sub X (T X) Z_star
  exact (le_inv_mul_iff₀ (sub_pos.mpr hq1)).mpr (by linarith)

/-- **Corollary 3 (`\label{corco}`, `LLMlimit.tex`, lines 1380–1388) — GPT-2 Model-Size Scaling
Law**: for concrete `gpt2Arch` Pre-LayerNorm architectures on `TokenMatrix s d` whose layers are
$\gamma$-SQNE self-maps on per-input invariant slices `D x` satisfying metric subregularity toward
a limit embedding $f^*(x)$, the population `excessRisk` performance gap obeys the explicit
$O(P^{-1/2})$ scaling law. -/
theorem gpt2_model_size_scaling_law {𝒳 𝒴 : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    (P_data : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_data]
    {s d K_head d_K d_V d_ff d_out : ℕ} {D : 𝒳 → Set (TokenMatrix s d)}
    {γ C_err B₀ : ℝ} {K_pred L₀ L_g : ℝ≥0} (hγ : 0 < γ) (hC : 0 < C_err)
    {f₀ f_star : 𝒳 → TokenMatrix s d} (hf₀ : ∀ x, f₀ x ∈ D x) (hf_star : ∀ x, f_star x ∈ D x)
    (hbdd₀ : ∀ x, ‖f₀ x - f_star x‖ ≤ B₀)
    {layers : ℕ → TransformerWeights d K_head d_K d_V d_ff}
    (hmaps : ∀ i x, MapsTo (preLNTransformerBlock (N := s) (layers i)) (D x) (D x))
    (hsqne : ∀ i x,
      IsStronglyQuasiNonexpansiveOn γ (D x) (preLNTransformerBlock (N := s) (layers i)))
    (hfix : ∀ i x, preLNTransformerBlock (N := s) (layers i) (f_star x) = f_star x)
    (herr : ∀ i x, ∀ Z ∈ D x, ‖Z - f_star x‖ ≤
      C_err * ‖Z - preLNTransformerBlock (N := s) (layers i) Z‖)
    {W_pred : Matrix (Fin d_out) (Fin d) ℝ}
    (hpred : LipschitzWith K_pred (linearBlock W_pred))
    {ℓ : TokenMatrix s d_out → 𝒴 → ℝ}
    (hℓ : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {ℱ : Set (𝒳 → TokenMatrix s d_out)}
    (hmem_L : ∀ L ≥ 1, gpt2Arch f₀ layers W_pred L ∈ ℱ)
    (hmem_star : (fun x ↦ rowLinear W_pred (f_star x)) ∈ ℱ)
    (hbdd_ℱ : BddBelow (populationRisk P_data ℓ '' ℱ))
    (hint_L : ∀ L ≥ 1, Integrable (fun z ↦ ℓ (gpt2Arch f₀ layers W_pred L z.1) z.2) P_data)
    (hint_star : Integrable (fun z ↦ ℓ (rowLinear W_pred (f_star z.1)) z.2) P_data)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {d_param L : ℕ} (hd : 1 ≤ d_param) (hL : 1 ≤ L) :
    |g (excessRisk P_data ℓ ℱ (gpt2Arch f₀ layers W_pred L)) -
      g (excessRisk P_data ℓ ℱ (fun x ↦ rowLinear W_pred (f_star x)))| ≤
      ((L_g : ℝ) * (L₀ : ℝ) * (K_pred : ℝ) * C_err * B₀ * Real.sqrt (d_param : ℝ) /
        Real.sqrt γ) * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let T_seq : ℕ → TokenMatrix s d → TokenMatrix s d :=
    fun i ↦ preLNTransformerBlock (N := s) (layers i)
  have hpt_x : ∀ x : 𝒳,
      ‖gpt2Arch f₀ layers W_pred L x - rowLinear W_pred (f_star x)‖ ≤
        (K_pred : ℝ) * (C_err * B₀ / Real.sqrt (γ * (L : ℝ))) := fun x ↦ by
    have hrow := (lipschitzWith_rowMap (N := s) hpred).dist_le_mul
      (archIterate T_seq L (f₀ x)) (f_star x)
    simp only [dist_eq_norm] at hrow
    have hcnt := (model_size_scaling_law_countable hγ hC (fun i ↦ hmaps i x) (fun i ↦ hsqne i x)
      (hf₀ x) (hf_star x) (fun i ↦ hfix i x) (fun i Z hZ ↦ herr i x Z hZ)
      (R := fun _ ↦ 0) (R_inf := 0) (L₀ := 0) (L_g := 0)
      (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      (g := fun _ ↦ 0) (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp) hd hL).2.1
    have hleB : C_err * ‖f₀ x - f_star x‖ / Real.sqrt (γ * (L : ℝ)) ≤
        C_err * B₀ / Real.sqrt (γ * (L : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbdd₀ x) hC.le) (Real.sqrt_nonneg _)
    exact hrow.trans (mul_le_mul_of_nonneg_left (hcnt.trans hleB) K_pred.coe_nonneg)
  have hpop : |populationRisk P_data ℓ (gpt2Arch f₀ layers W_pred L) -
      populationRisk P_data ℓ (fun x ↦ rowLinear W_pred (f_star x))| ≤
      (L₀ : ℝ) * ((K_pred : ℝ) * (C_err * B₀ / Real.sqrt (γ * (L : ℝ)))) := by
    rw [populationRisk_def, populationRisk_def, ← integral_sub (hint_L L hL) hint_star]
    have hpt_z : ∀ z : 𝒳 × 𝒴,
        |ℓ (gpt2Arch f₀ layers W_pred L z.1) z.2 - ℓ (rowLinear W_pred (f_star z.1)) z.2| ≤
          (L₀ : ℝ) * ((K_pred : ℝ) * (C_err * B₀ / Real.sqrt (γ * (L : ℝ)))) := fun z ↦ by
      have h1 := (hℓ z.2).dist_le_mul (gpt2Arch f₀ layers W_pred L z.1)
        (rowLinear W_pred (f_star z.1))
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hpt_x z.1) L₀.coe_nonneg)
    have hni := norm_integral_le_integral_norm (μ := P_data)
      (fun z : 𝒳 × 𝒴 ↦ ℓ (gpt2Arch f₀ layers W_pred L z.1) z.2 -
        ℓ (rowLinear W_pred (f_star z.1)) z.2)
    simp only [Real.norm_eq_abs] at hni
    exact hni.trans ((integral_mono ((hint_L L hL).sub hint_star).abs
      (integrable_const _) hpt_z).trans_eq (by simp))
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr (excessRisk_nonneg (hmem_L L hL) hbdd_ℱ))
    _ (mem_Ici.mpr (excessRisk_nonneg hmem_star hbdd_ℱ))
  rw [Real.dist_eq, Real.dist_eq, excessRisk_sub_excessRisk] at hglip
  have hsplit : C_err * B₀ / Real.sqrt (γ * (L : ℝ)) =
      (C_err * B₀ / Real.sqrt γ) * (Real.sqrt (L : ℝ))⁻¹ := by
    rw [Real.sqrt_mul hγ.le, div_mul_eq_div_div, div_eq_mul_inv]
  calc |g (excessRisk P_data ℓ ℱ (gpt2Arch f₀ layers W_pred L)) -
        g (excessRisk P_data ℓ ℱ (fun x ↦ rowLinear W_pred (f_star x)))|
      ≤ (L_g : ℝ) * |populationRisk P_data ℓ (gpt2Arch f₀ layers W_pred L) -
          populationRisk P_data ℓ (fun x ↦ rowLinear W_pred (f_star x))| := hglip
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * ((K_pred : ℝ) * (C_err * B₀ / Real.sqrt (γ * (L : ℝ))))) :=
        mul_le_mul_of_nonneg_left hpop L_g.coe_nonneg
    _ = ((L_g : ℝ) * (L₀ : ℝ) * (K_pred : ℝ) * C_err * B₀ * Real.sqrt (d_param : ℝ) /
          Real.sqrt γ) * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hsplit, inv_sqrt_eq_rpow_param hd hL]; ring

/-- **Joint non-vacuity witness for `gpt2_model_size_scaling_law`**: all hypotheses hold jointly on
`Bool × Fin 2` with non-constant target `f_star`, per-input slices `rowSumSlice12 (c x) (1 / 2)`,
and `(1 / 2, 1 / 2)`-scaled `strictAccretivePreLNWeights` blocks (`L_g = 1`, `d_param = 1`). -/
theorem gpt2_model_size_scaling_law_nonvacuous :
    let P_data : Measure (Bool × Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (false, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 1)
    let D : Bool → Set (TokenMatrix 1 2) := fun x ↦ rowSumSlice12 (if x then 2 else 0) (1 / 2)
    let f_star : Bool → TokenMatrix 1 2 := fun x ↦ constToken12 (if x then 2 else 0)
    let f₀ : Bool → TokenMatrix 1 2 := fun x ↦ f_star x + (1 / 4 : ℝ) • antiToken12
    let layers : ℕ → TransformerWeights 2 1 1 2 2 :=
      fun _ ↦ scalePreLNWeights strictAccretivePreLNWeights (1 / 2) (1 / 2)
    let W_pred : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ℓ : TokenMatrix 1 2 → Fin 2 → ℝ :=
      fun yhat y ↦ min 1 ‖yhat - constToken12 (if y = 0 then 0 else 2)‖
    IsProbabilityMeasure P_data ∧ f_star false ≠ f_star true ∧
      (fun x ↦ rowLinear W_pred (f_star x)) false ≠ (fun x ↦ rowLinear W_pred (f_star x)) true ∧
      (∀ x, f₀ x ∈ D x) ∧ (∀ x, f_star x ∈ D x) ∧
      (∀ i x, MapsTo (preLNTransformerBlock (N := 1) (layers i)) (D x) (D x)) ∧
      ∀ L ≥ 1,
        |excessRisk P_data ℓ univ (gpt2Arch f₀ layers W_pred L) -
          excessRisk P_data ℓ univ (fun x ↦ rowLinear W_pred (f_star x))| ≤
          ((matrixSpectralNorm W_pred * ((1 - (289 / 625 : ℝ))⁻¹) * (1 / 2) * 1) /
            Real.sqrt ((1 - (289 / 625 : ℝ)) / (1 + (289 / 625 : ℝ)))) *
            (totalParamCount (fun _ ↦ 1) L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro P_data D f_star f₀ layers W_pred ℓ
  have hP_prob : IsProbabilityMeasure P_data := ⟨by
    simp [P_data, ENNReal.inv_two_add_inv_two]⟩
  let q : ℝ := 289 / 625
  let γ : ℝ := (1 - q) / (1 + q)
  let C_err : ℝ := (1 - q)⁻¹
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hγ : 0 < γ := div_pos (by linarith) (by linarith)
  have hC : 0 < C_err := inv_pos.mpr (by linarith)
  have hf_star : ∀ x, f_star x ∈ D x := fun x ↦ (rowSumSlice12_strictAccretive_props _).1
  have hanti_norm : ‖(1 / 4 : ℝ) • antiToken12‖ ≤ 1 / 2 := by
    have hsq : ‖(1 / 4 : ℝ) • antiToken12‖ ^ 2 = 1 / 8 := by
      rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_two]
      simp [antiToken12_ofLp]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsq]; norm_num)
  have hf₀ : ∀ x, f₀ x ∈ D x := fun x ↦ by
    refine ⟨?_, ?_⟩
    · simp only [f₀, f_star, constToken12_ofLp, antiToken12_ofLp, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simpa [f₀, f_star, add_sub_cancel_left] using hanti_norm
  have hbdd₀ : ∀ x, ‖f₀ x - f_star x‖ ≤ 1 / 2 := fun x ↦ by
    simpa [f₀, f_star, add_sub_cancel_left] using hanti_norm
  have hmaps : ∀ i x, MapsTo (preLNTransformerBlock (N := 1) (layers i)) (D x) (D x) :=
    fun _ x ↦ (rowSumSlice12_preLN_half_props (if x then 2 else 0)).1
  have hsqne : ∀ i x, IsStronglyQuasiNonexpansiveOn γ (D x)
      (preLNTransformerBlock (N := 1) (layers i)) := fun _ x ↦
    isStronglyQuasiNonexpansiveOn_of_contraction hq0 hq1
      (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.1
  have hfix : ∀ i x, preLNTransformerBlock (N := 1) (layers i) (f_star x) = f_star x :=
    fun _ x ↦ (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.2.1
  have herr : ∀ i x, ∀ Z ∈ D x, ‖Z - f_star x‖ ≤
      C_err * ‖Z - preLNTransformerBlock (N := 1) (layers i) Z‖ := fun _ x Z hZ ↦
    norm_sub_le_inv_one_sub_mul_of_contraction hq1
      (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.1 (hf_star x) (hfix 0 x) hZ
  have hℓ : ∀ y, LipschitzWith 1 (fun yhat ↦ ℓ yhat y) := fun y ↦
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      set w := constToken12 (if y = 0 then 0 else 2)
      have hmin : |min 1 ‖u - w‖ - min 1 ‖v - w‖| ≤ |‖u - w‖ - ‖v - w‖| := by
        rw [abs_le]
        rcases le_total 1 ‖u - w‖ with hu | hu <;> rcases le_total 1 ‖v - w‖ with hv | hv <;>
          simp only [min_eq_left, min_eq_right, hu, hv] <;>
          constructor <;> linarith [le_abs_self (‖u - w‖ - ‖v - w‖),
            neg_le_abs (‖u - w‖ - ‖v - w‖)]
      have htri : |‖u - w‖ - ‖v - w‖| ≤ ‖u - v‖ := by
        simpa [show (u - w) - (v - w) = u - v by abel] using abs_norm_sub_norm_le (u - w) (v - w)
      exact hmin.trans htri
  have hbdd_ℱ : BddBelow (populationRisk P_data ℓ '' (univ : Set (Bool → TokenMatrix 1 2))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, _, rfl⟩
    exact populationRisk_nonneg P_data (ℓ := ℓ) (fun _ _ ↦ le_min zero_le_one (norm_nonneg _)) f
  have hint_fn : ∀ f : Bool → TokenMatrix 1 2,
      Integrable (fun z : Bool × Fin 2 ↦ ℓ (f z.1) z.2) P_data := fun _ ↦
    Integrable.of_finite
  have hne_star : f_star false ≠ f_star true := fun h ↦ by
    have h0 := congrArg (fun Z : TokenMatrix 1 2 ↦ Z.ofLp 0 0) h
    simp only [f_star, constToken12_ofLp] at h0; norm_num at h0
  have hrow1 : ∀ Z : TokenMatrix 1 2, rowLinear W_pred Z = Z := fun Z ↦ by
    ext i j
    change (linearBlock W_pred (Z.ofLp i)).ofLp j = Z.ofLp i j
    simp [linearBlock_def, W_pred]
  have hne_pred : (fun x ↦ rowLinear W_pred (f_star x)) false ≠
      (fun x ↦ rowLinear W_pred (f_star x)) true := by
    simpa [hrow1] using hne_star
  refine ⟨hP_prob, hne_star, hne_pred, hf₀, hf_star, hmaps, fun L hL ↦ ?_⟩
  have hmain := gpt2_model_size_scaling_law P_data hγ hC hf₀ hf_star hbdd₀ hmaps hsqne hfix herr
    (lipschitzWith_linearBlock W_pred) hℓ (fun _ _ ↦ mem_univ _) (mem_univ _) hbdd_ℱ
    (fun L _ ↦ hint_fn (gpt2Arch f₀ layers W_pred L))
    (hint_fn (fun x ↦ rowLinear W_pred (f_star x))) (g := id)
    (LipschitzWith.id.lipschitzOnWith (s := Ici 0)) (d_param := 1) le_rfl hL
  dsimp only [id] at hmain
  refine hmain.trans_eq ?_
  have hcoe1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have hcoe2 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [hcoe1, hcoe2, Real.sqrt_one, Real.coe_toNNReal _ (matrixSpectralNorm_nonneg W_pred)]
  dsimp only [C_err, γ, q]
  ring

/-- **Contractive Product Model-Size Scaling Law (`LLMlimit.tex`, line 1373)**: when each block
$T_k$ is $q_k$-Lipschitz on $D$ with common fixed point $f^* \in D$, the architecture error is
bounded by the product $\prod_{k=0}^{K-1} q_k$. -/
theorem model_size_scaling_law_contractive {D : Set H} {R_inf : ℝ} {L₀ L_g : ℝ≥0}
    {T_seq : ℕ → H → H} (hmaps : ∀ k, MapsTo (T_seq k) D D)
    {q : ℕ → ℝ≥0} (hlip : ∀ k, LipschitzOnWith (q k) (T_seq k) D)
    {f₀ f_star : H} (hf₀ : f₀ ∈ D) (hf_star : f_star ∈ D) (hfix : ∀ k, T_seq k f_star = f_star)
    {R : H → ℝ} (hR : LipschitzOnWith L₀ R D) (hR_inf : ∀ f ∈ D, R_inf ≤ R f)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0)) (K : ℕ) :
    ‖archIterate T_seq K f₀ - f_star‖ ≤
        (∏ k ∈ Finset.range K, (q k : ℝ)) * ‖f₀ - f_star‖ ∧
      |g (R (archIterate T_seq K f₀) - R_inf) - g (R f_star - R_inf)| ≤
        (L_g : ℝ) * (L₀ : ℝ) * ‖f₀ - f_star‖ * ∏ k ∈ Finset.range K, (q k : ℝ) := by
  have hprod := dist_archIterate_le_prod hmaps (K := fun k ↦ (q k : ℝ)) (fun k ↦ (q k).coe_nonneg)
    (fun i _ x hx y hy ↦ (hlip i).dist_le_mul x hx y hy) hf₀ hf_star (L := K)
  rw [archIterate_eq_self_of_forall_fixed hfix K, dist_eq_norm, dist_eq_norm] at hprod
  have hKD : archIterate T_seq K f₀ ∈ D := archIterate_mem_of_mapsTo hmaps hf₀ K
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr (sub_nonneg.mpr (hR_inf _ hKD)))
    _ (mem_Ici.mpr (sub_nonneg.mpr (hR_inf _ hf_star)))
  have hRlip := hR.dist_le_mul _ hKD _ hf_star
  rw [Real.dist_eq, Real.dist_eq, show (R (archIterate T_seq K f₀) - R_inf) -
      (R f_star - R_inf) = R (archIterate T_seq K f₀) - R f_star by ring] at hglip
  rw [Real.dist_eq, dist_eq_norm] at hRlip
  refine ⟨hprod, ?_⟩
  calc |g (R (archIterate T_seq K f₀) - R_inf) - g (R f_star - R_inf)|
      ≤ (L_g : ℝ) * |R (archIterate T_seq K f₀) - R f_star| := hglip
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * ‖archIterate T_seq K f₀ - f_star‖) :=
        mul_le_mul_of_nonneg_left hRlip L_g.coe_nonneg
    _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * ((∏ k ∈ Finset.range K, (q k : ℝ)) * ‖f₀ - f_star‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod L₀.coe_nonneg) L_g.coe_nonneg
    _ = (L_g : ℝ) * (L₀ : ℝ) * ‖f₀ - f_star‖ * ∏ k ∈ Finset.range K, (q k : ℝ) := by ring

/-- **Counterexample to the Appendix C.1 countable-block residual-antitonicity step
(`LLMlimit.tex`, lines 3463–3467)**: on $D = [-1, 1]$, let $T_k = \mathrm{id}$ for $k < K$ and
$T_k = 0$ for $k \ge K$ ($K \ge 1$). Every $T_k$ is a $1$-Lipschitz, $1$-SQNE self-map of $D$
sharing fixed point $f^* = 0$ and converging to $T = 0$ with $\sum_k \varepsilon_k = K < \infty$,
yet starting at $f_0 = 1$, $(K + 1) \|T_K f_K - f_K\|^2 = K + 1 > 1 = \|f_0 - f^*\|^2 / \gamma$. -/
theorem counterexample_countable_block_step_jump {K : ℕ} (hK : 1 ≤ K) :
    let D : Set ℝ := Icc (-1 : ℝ) 1
    let T_seq : ℕ → ℝ → ℝ := fun k ↦ if k < K then id else fun _ ↦ 0
    let ε : ℕ → ℝ := fun k ↦ if k < K then 1 else 0
    (∀ k, MapsTo (T_seq k) D D) ∧
      (∀ k, LipschitzOnWith 1 (T_seq k) D) ∧
      (∀ k, IsStronglyQuasiNonexpansiveOn 1 D (T_seq k)) ∧
      (∀ k, T_seq k 0 = 0) ∧
      Summable ε ∧
      (∀ k, ∀ x ∈ D, ‖T_seq k x - (0 : ℝ)‖ ≤ ε k) ∧
      ‖T_seq K (archIterate T_seq K 1) - archIterate T_seq K 1‖ = 1 ∧
      ‖(1 : ℝ) - 0‖ ^ 2 / (1 : ℝ) <
        ((K : ℝ) + 1) * ‖T_seq K (archIterate T_seq K 1) - archIterate T_seq K 1‖ ^ 2 := by
  intro D T_seq ε
  have hmaps : ∀ k, MapsTo (T_seq k) D D := fun k x hx ↦ by
    dsimp [T_seq]; split_ifs <;> [exact hx; exact ⟨by norm_num, by norm_num⟩]
  have hlip : ∀ k, LipschitzOnWith 1 (T_seq k) D := fun k ↦ by
    dsimp [T_seq]; split_ifs
    · exact LipschitzWith.id.lipschitzOnWith
    · exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
  have hsqne : ∀ k, IsStronglyQuasiNonexpansiveOn 1 D (T_seq k) := fun k x _ z _ hfix ↦ by
    dsimp [T_seq] at hfix ⊢
    rcases lt_or_ge k K with hk | hk
    · simp [hk]
    · have hz0 : z = 0 := by simpa [not_lt.mpr hk] using hfix.symm
      subst hz0; simp [not_lt.mpr hk]
  have hiter : ∀ j ≤ K, archIterate T_seq j 1 = 1 := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [archIterate_succ, ih (Nat.le_of_succ_le hj)]
      have hj_lt : j < K := Nat.lt_of_succ_le hj
      simp [T_seq, hj_lt]
  have hres1 : ‖T_seq K (archIterate T_seq K 1) - archIterate T_seq K 1‖ = 1 := by
    rw [hiter K le_rfl]; simp [T_seq]
  refine ⟨hmaps, hlip, hsqne, fun k ↦ by dsimp [T_seq]; split_ifs <;> rfl,
    summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ by
      have hge : ¬ k < K := fun h ↦ hk (Finset.mem_range.mpr h)
      simp [ε, hge],
    fun k x hx ↦ by
      dsimp [T_seq, ε]; split_ifs
      · simpa [Real.norm_eq_abs] using abs_le.mpr hx
      · simp,
    hres1, ?_⟩
  rw [hres1]
  have hK_pos : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  norm_num; linarith

end ModelSizeScaling

end Papers.arxiv_2604_24037
