module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Papers.arxiv_2605_26547.Assumptions
public import Papers.arxiv_2605_26547.Defs
public import Papers.arxiv_2605_26547.HarmonicSums
public import Papers.arxiv_2605_26547.ProductLinear

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_26547.StochasticAlgorithm
import Papers.arxiv_2605_26547.TrajectoryEvents

/-!
# High-Probability Last-Iterate Rate and Oracle Complexity for Algorithm 1

Headline Section 3 convergence guarantees for Algorithm 1 (`\label{alg:SA_1}`,
`arXiv:2605.26547v2`):

1. `Papers.arxiv_2605_26547.zoAbsConst`: explicit universal numerical constant `C_{abs} ≥ 1`
   in `\eqref{eq:cC}`.
2. `Papers.arxiv_2605_26547.zoEventDelta`,
   `Papers.arxiv_2605_26547.zoGoodEvent_subset_forall_zoEventDelta`,
   `Papers.arxiv_2605_26547.zoMainOrderConst`,
   `Papers.arxiv_2605_26547.measureReal_zoStochIter_main_rate`:
   Theorem 1 (`\label{thm:main_1}`, `\eqref{eq:cC}`, `\eqref{eq:cE_Delta}`,
   `\eqref{eq:improved_rate_weighted}`).
3. `Papers.arxiv_2605_26547.zoSimplifiedConst`,
   `Papers.arxiv_2605_26547.measureReal_zoStochIter_simplified_rate`:
   Corollary 2 (`\label{cor:main_1}`, `\eqref{eq:simplified_rate}`).
4. `Papers.arxiv_2605_26547.measureReal_zoStochIter_oracle_complexity`:
   Corollary 3.

## Main declarations

* `Papers.arxiv_2605_26547.zoAbsConst`, `Papers.arxiv_2605_26547.one_le_zoAbsConst`.
* `Papers.arxiv_2605_26547.zoEventDelta`,
  `Papers.arxiv_2605_26547.zoGoodEvent_subset_forall_zoEventDelta`.
* `Papers.arxiv_2605_26547.zoMainOrderConst`,
  `Papers.arxiv_2605_26547.measureReal_zoStochIter_main_rate`.
* `Papers.arxiv_2605_26547.zoSimplifiedConst`,
  `Papers.arxiv_2605_26547.measureReal_zoStochIter_simplified_rate`.
* `Papers.arxiv_2605_26547.measureReal_zoStochIter_oracle_complexity`.

## Source correspondence

* `\label{thm:main_1}`, `\eqref{eq:cC}`, `\eqref{eq:cE_Delta}`, `\eqref{eq:improved_rate_weighted}`
  (`zo_hp_stochastic_subgaussian_arxiv.tex:L788-854`, `L1712-2071`):
  `Papers.arxiv_2605_26547.zoAbsConst`, `Papers.arxiv_2605_26547.zoEventDelta`,
  `Papers.arxiv_2605_26547.zoGoodEvent_subset_forall_zoEventDelta`,
  `Papers.arxiv_2605_26547.zoMainOrderConst`,
  `Papers.arxiv_2605_26547.measureReal_zoStochIter_main_rate`.
* `\label{cor:main_1}`, `\eqref{eq:simplified_rate}` (`L858-884`, `L2074-2095`):
  `Papers.arxiv_2605_26547.zoSimplifiedConst`,
  `Papers.arxiv_2605_26547.measureReal_zoStochIter_simplified_rate`.
* `\label{cor:oracle_complexity}` (`L886-920`):
  `Papers.arxiv_2605_26547.measureReal_zoStochIter_oracle_complexity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace

/-! ### 1. Universal Constants and Trajectory Event `\cE_{\Delta_K}` -/

section ConstantsAndEvents

/-- Explicit universal numerical constant `C_{abs} ≥ 1` in Theorem 1 (`\eqref{eq:cC}`). -/
def zoAbsConst : ℝ :=
  let C_Y := zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst zoTimeScanConst)))
  max 1
    (max (1024 * C_Y ^ 2 * zoEnvConst)
      (max (1024 * Real.exp 1) (128 * zoChiConst * Real.exp 1)))

/-- Defining formula for `Papers.arxiv_2605_26547.zoAbsConst`. -/
theorem zoAbsConst_def :
    zoAbsConst =
      let C_Y := zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst zoTimeScanConst)))
      max 1
        (max (1024 * C_Y ^ 2 * zoEnvConst)
          (max (1024 * Real.exp 1) (128 * zoChiConst * Real.exp 1))) := by
  rfl

/-- Universal lower bound `1 ≤ zoAbsConst`. -/
theorem one_le_zoAbsConst : 1 ≤ zoAbsConst := by
  rw [zoAbsConst_def]
  exact le_max_left _ _

/-- Trajectory convergence event `\cE_{\Delta_K}` (`\eqref{eq:cE_Delta}`):
`f (x_k ω) - f xStar ≤ 𝒞 * d * Θ_T / T_k` for all `k ≤ K`. -/
def zoEventDelta {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (T : ℕ) (L μ α T₀ Δ₀ σ Γ : ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) (K : ℕ) : Set Ω :=
  {ω | ∀ k ≤ K,
    f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤
      zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
        zoTk k T₀}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventDelta`. -/
@[grind =]
theorem mem_zoEventDelta_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {T : ℕ} {L μ α T₀ Δ₀ σ Γ : ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventDelta f F T L μ α T₀ Δ₀ σ Γ x₀ xStar u ξ K ↔
      ∀ k ≤ K,
        f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤
          zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
            zoTk k T₀ := by
  rfl

/-- Explicit problem-dependent leading constant in `\eqref{eq:improved_rate_weighted}`,
depending only on `(L, μ, σ)` and universal numerical constants. -/
def zoMainOrderConst (L μ σ : ℝ) : ℝ :=
  max 8
    (max (zoAbsConst * L * σ ^ 2 / μ ^ 2)
      (2 * zoAbsConst * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)))

/-- Defining formula for `Papers.arxiv_2605_26547.zoMainOrderConst`. -/
theorem zoMainOrderConst_def (L μ σ : ℝ) :
    zoMainOrderConst L μ σ =
      max 8
        (max (zoAbsConst * L * σ ^ 2 / μ ^ 2)
          (2 * zoAbsConst * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2))) := by
  rfl

/-- Positivity `0 < zoMainOrderConst L μ σ`. -/
theorem zoMainOrderConst_pos (L μ σ : ℝ) : 0 < zoMainOrderConst L μ σ := by
  rw [zoMainOrderConst_def]
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Explicit simplified constant in Corollary 2 (`\label{cor:main_1}`,
`\eqref{eq:simplified_rate}`), depending only on `(L, μ, σ, κ)` and universal constants. -/
def zoSimplifiedConst (L μ σ κ : ℝ) : ℝ :=
  zoMainOrderConst L μ σ * (2 * Real.exp (2 * zoTimeScanConst * κ)) ^ 2

/-- Defining formula for `Papers.arxiv_2605_26547.zoSimplifiedConst`. -/
theorem zoSimplifiedConst_def (L μ σ κ : ℝ) :
    zoSimplifiedConst L μ σ κ =
      zoMainOrderConst L μ σ * (2 * Real.exp (2 * zoTimeScanConst * κ)) ^ 2 := by
  rfl

/-- Positivity `0 < zoSimplifiedConst L μ σ κ`. -/
theorem zoSimplifiedConst_pos (L μ σ κ : ℝ) : 0 < zoSimplifiedConst L μ σ κ := by
  rw [zoSimplifiedConst_def]
  exact mul_pos (zoMainOrderConst_pos L μ σ) (by positivity)

end ConstantsAndEvents

/-! ### 2. Deterministic Induction Helpers on `zoGoodEvent` -/

section DeterministicInduction

private lemma two_le_of_dim_cond {d T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ)) :
    2 ≤ d := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have harg : (2 : ℝ) ≤ 6 * (T : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hd_ge : (8 : ℝ) ≤ (d : ℝ) := by
    have hlog := Real.log_le_log (by norm_num) harg
    linarith
  by_contra! hd1
  have : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
  linarith

private lemma zoAbsConst_linear_le :
    1024 *
        zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst zoTimeScanConst))) ^ 2 *
          zoEnvConst ≤
      zoAbsConst := by
  rw [zoAbsConst_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)

private lemma zoAbsConst_quad_le : 1024 * Real.exp 1 ≤ zoAbsConst := by
  rw [zoAbsConst_def]; exact le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma zoAbsConst_alpha_le : 128 * zoChiConst * Real.exp 1 ≤ zoAbsConst := by
  rw [zoAbsConst_def]; exact le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma zoLambda_ge_one {T : ℕ} {T₀ : ℝ} (hT₀ : 64 ≤ T₀) : 1 ≤ zoLambda T T₀ := by
  rw [zoLambda_def]
  have hexp1 : Real.exp 1 ≤ (T : ℝ) + T₀ := by
    linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) T]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1

private lemma zoCalC_pos_of_params {C_abs C : ℝ} {T d : ℕ} {T₀ Δ₀ L μ σ Γ : ℝ}
    (hCabs : 0 < C_abs) (hL : 0 < L) (hμ : 0 < μ) (hlam : 0 < zoLambda T T₀) (hΓ : 0 < Γ) :
    0 < zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ := by
  have hcρ := zoCRho_pos C T₀ Γ
  have hcδ : 0 ≤ zoCDelta T T₀ Γ := by rw [zoCDelta_def]; positivity
  have hterm5 :
      0 < C_abs * zoCRho C T₀ Γ * (1 + zoCDelta T T₀ Γ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2) := by
    positivity
  rw [zoCalC_def]
  exact hterm5.trans_le
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma sum_range_inv_zoTk_le (T : ℕ) {T₀ : ℝ} (hT₀ : 64 ≤ T₀) :
    ∑ k ∈ Finset.range T, 1 / zoTk k T₀ ≤ 2 * zoLambda T T₀ := by
  have hT₀_ge_1 : 1 ≤ T₀ := by linarith
  have h1 := sum_Ico_inv_add_le_one_add_log_div (Nat.zero_le T) hT₀_ge_1
  have h2 := one_add_log_div_le_one_add_log 0 T hT₀_ge_1
  rw [Nat.Ico_zero_eq_range] at h1
  simp only [zoTk_def, Nat.cast_zero, zero_add] at h1 h2 ⊢
  have hlam : 1 ≤ zoLambda T T₀ := zoLambda_ge_one (T := T) hT₀
  rw [zoLambda_def] at hlam ⊢
  linarith

private lemma init_term_le {C : ℝ} {T d K : ℕ} {T₀ Δ₀ L μ σ Γ : ℝ}
    (hd : (0 : ℝ) < d) (hT₀ : 0 < T₀) (hΘ : 0 < zoTheta T T₀ Γ) (hΔ₀ : 0 ≤ Δ₀) :
    zoRho C T₀ Γ K * Δ₀ ≤
      (zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ / 8) * (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
  have hrho := zoRho_le C hT₀ Γ K
  have hTk := zoTk_pos K hT₀
  have hmul : zoRho C T₀ Γ K * Δ₀ ≤ (zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ)) *
      ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
    calc zoRho C T₀ Γ K * Δ₀
        ≤ (zoCRho C T₀ Γ * T₀ / zoTk K T₀) * Δ₀ := mul_le_mul_of_nonneg_right hrho hΔ₀
      _ = (zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ)) *
            ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
          field_simp [hd.ne', hΘ.ne', hTk.ne']
  have hcal : 8 * zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ) ≤
      zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ := by
    rw [zoCalC_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hdiv : zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ) ≤
      zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ / 8 := by
    linarith [show 8 * (zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ)) =
      8 * zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ) by ring]
  calc zoRho C T₀ Γ K * Δ₀
      ≤ (zoCRho C T₀ Γ * T₀ * Δ₀ / ((d : ℝ) * zoTheta T T₀ Γ)) *
          ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := hmul
    _ ≤ (zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ / 8) *
          ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = _ := by ring

private lemma zoActualProd_bounds {Ω Ξ : Type*} {d K : ℕ}
    {μ T₀ α C Γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hT₀_ge : 32 * (d : ℝ) ≤ T₀) (hT₀_pos : 0 < T₀) (he₀ : ‖e₀‖ = 1)
    (hEρ_suf : ∀ k < K, ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C Γ K k)
    {k : ℕ} (hk : k < K) :
    0 ≤ zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ∧
      zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ≤ zoRhoSuffix C T₀ Γ K k := by
  have hfac (t : ℕ) :
      0 ≤ 1 - 2 * (d : ℝ) / zoTk t T₀ *
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ ∧
        1 - 2 * (d : ℝ) / zoTk t T₀ *
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ ≤
          Real.exp (-(2 * (d : ℝ) / zoTk t T₀ *
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)) := by
    have hζ_nn := zoDirProj_nonneg f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀
    have hζ_le := zoDirProj_le_one f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) he₀
    have hTk_pos : 0 < zoTk t T₀ := zoTk_pos t hT₀_pos
    have hTk_ge : 32 * (d : ℝ) ≤ zoTk t T₀ := by
      rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have _hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hcoef : 2 * (d : ℝ) / zoTk t T₀ ≤ 1 := by rw [div_le_one hTk_pos]; linarith
    have _hcoef_nn : 0 ≤ 2 * (d : ℝ) / zoTk t T₀ := by positivity
    refine ⟨by nlinarith, ?_⟩
    linarith [Real.add_one_le_exp (-(2 * (d : ℝ) / zoTk t T₀ *
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀))]
  rw [zoActualProd_def]
  refine ⟨Finset.prod_nonneg fun t _ ↦ (hfac t).1, ?_⟩
  have hprod :
      ∏ t ∈ Finset.Ico (k + 1) K,
          (1 - 2 * (d : ℝ) / zoTk t T₀ *
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) ≤
        ∏ t ∈ Finset.Ico (k + 1) K,
          Real.exp (-(2 * (d : ℝ) / zoTk t T₀ *
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)) :=
    Finset.prod_le_prod₀ (fun t _ ↦ (hfac t).1) fun t _ ↦ (hfac t).2
  refine hprod.trans ?_
  rw [← Real.exp_sum]
  have hsum :
      ∑ t ∈ Finset.Ico (k + 1) K,
          -(2 * (d : ℝ) / zoTk t T₀ *
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) =
        -2 * (d : ℝ) * ∑ t ∈ Finset.Ico (k + 1) K,
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum]
  exact (mem_zoEventRhoSuffix_iff).mp (hEρ_suf k hk)

private lemma zoScale_facts {d T K : ℕ} {T₀ Γ : ℝ}
    (hd : 1 ≤ d) (hT₀_ge_64 : 64 ≤ T₀) (hΓ : 1 ≤ Γ) :
    0 < T₀ ∧ 1 ≤ T₀ ∧ (0 : ℝ) < d ∧ 1 ≤ zoLambda T T₀ ∧ 0 < zoLambda T T₀ ∧ 0 < Γ ∧
      0 < zoTheta T T₀ Γ ∧ 0 < zoCRho zoTimeScanConst T₀ Γ ∧ 0 ≤ zoCDelta T T₀ Γ ∧
      0 < zoTk K T₀ ∧ 0 < zoTk T T₀ := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hlam : 1 ≤ zoLambda T T₀ := zoLambda_ge_one (T := T) hT₀_ge_64
  refine ⟨hT₀_pos, by linarith, Nat.cast_pos.mpr hd, hlam, by linarith, by linarith, ?_,
    zoCRho_pos _ _ _, ?_, zoTk_pos K hT₀_pos, zoTk_pos T hT₀_pos⟩
  · rw [zoTheta_def]; positivity
  · rw [zoCDelta_def]; positivity

private lemma zoAPi_le_VHat_sum {Ω Ξ : Type*} {d T K : ℕ} (hKT : K ≤ T)
    (hd : 1 ≤ d) {L μ α T₀ Δ₀ σ Γ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hT₀ : T₀ = zoStochT0 d L μ) (hT₀_ge_64 : 64 ≤ T₀) (hΓ : 1 ≤ Γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)}
    (hxStar : IsMinOn f Set.univ xStar) (he₀ : ‖e₀‖ = 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hEρ_suf : ∀ k < K, ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ zoTimeScanConst Γ K k)
    (hEU : ω ∈ zoEventU T d u)
    (hIH : ∀ k < K, f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤
      zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) *
        zoTheta T T₀ Γ / zoTk k T₀) :
    let C := zoTimeScanConst
    let Δbar : ℕ → ℝ :=
      fun k ↦ zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ / zoTk k T₀
    let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ T k ^ 2 / zoTk k T₀ ^ 2 * Δbar k
    zoAPi μ T₀ f u ξ F α x₀ e₀ K ω ≤
      4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
        ∑ k ∈ Finset.range T,
          w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 := by
  obtain ⟨hT₀_pos, hT₀_ge_1, _, _, hlam_pos, hΓ_pos, hΘ_pos, _, _, _, _⟩ :=
    zoScale_facts (T := T) (K := K) hd hT₀_ge_64 hΓ
  let C := zoTimeScanConst
  let 𝒞 := zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ
  let Δbar : ℕ → ℝ := fun k ↦ 𝒞 * (d : ℝ) * zoTheta T T₀ Γ / zoTk k T₀
  have h𝒞_pos : 0 < 𝒞 := zoCalC_pos_of_params
    (lt_of_lt_of_le zero_lt_one one_le_zoAbsConst) hL hμ hlam_pos hΓ_pos
  have hT₀_ge_32d : 32 * (d : ℝ) ≤ T₀ := by
    rw [hT₀, zoStochT0_def, mul_div_assoc]
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    nlinarith
  let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ T k ^ 2 / zoTk k T₀ ^ 2 * Δbar k
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) :
      zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ^ 2 / zoTk k T₀ ^ 2 *
          (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) ≤
        4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
          (w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2) := by
    have hkK : k < K := Finset.mem_range.mp hk
    have hkT : k < T := lt_of_lt_of_le hkK hKT
    let xk := zoStochIter F μ T₀ α x₀ u ξ k ω
    have hprod := zoActualProd_bounds hT₀_ge_32d hT₀_pos he₀ hEρ_suf hkK
    have hprod_sq : zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ^ 2 ≤
        zoRhoSuffix C T₀ Γ K k ^ 2 := pow_le_pow_left₀ hprod.1 hprod.2 2
    have hsuf_cmp : zoRhoSuffix C T₀ Γ K k ^ 2 ≤
        Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 * zoRhoSuffix C T₀ Γ T k ^ 2 := by
      have hsuf := zoRhoSuffix_le_exp_one_mul_zoRhoSuffix C hT₀_ge_1 Γ hkK hKT
      exact (pow_le_pow_left₀ (zoRhoSuffix_pos C T₀ Γ K k).le hsuf 2).trans_eq (by ring)
    have hu_sq : (d : ℝ) / 2 ≤ ‖u k ω‖ ^ 2 := (mem_zoEventU_iff.mp hEU) k hkT
    have hu_sq_pos : 0 < ‖u k ω‖ ^ 2 := by linarith
    have hinv_u : 1 / ‖u k ω‖ ^ 2 ≤ 2 / (d : ℝ) :=
      (one_div_le_one_div_of_le (by positivity) hu_sq).trans_eq (by ring)
    have hgrad_Δ : ‖gradient f xk‖ ^ 2 ≤ 2 * L * Δbar k :=
      ((hf.hasLipschitzGrad hL.le).norm_grad_sq_le_two_mul_sub_of_isMin hxStar xk).trans
        (mul_le_mul_of_nonneg_left (hIH k hkK) (by positivity))
    have hTk_pos : 0 < zoTk k T₀ := zoTk_pos k hT₀_pos
    have _hΔ0 : 0 ≤ Δbar k := by dsimp [Δbar]; positivity
    have hinner_sq : ⟪gradient f xk, u k ω⟫_ℝ ^ 2 ≤
        2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2 := by
      by_cases hg : gradient f xk = 0
      · simp only [hg, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · have hunit : zoUnitDir f xk e₀ = ‖gradient f xk‖⁻¹ • gradient f xk := by
          rw [zoUnitDir_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hg))]
        have hid : ⟪gradient f xk, u k ω⟫_ℝ ^ 2 =
            ‖gradient f xk‖ ^ 2 * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2 := by
          rw [hunit, real_inner_smul_right, real_inner_comm (u k ω), mul_pow]
          field_simp [norm_ne_zero_iff.mpr hg]
        rw [hid]; exact mul_le_mul_of_nonneg_right hgrad_Δ (sq_nonneg _)
    have hdiv_u : ⟪gradient f xk, u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2 ≤
        (2 / (d : ℝ)) * (2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2) := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul hinner_sq hinv_u (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    have hmul1 : zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ^ 2 / zoTk k T₀ ^ 2 *
          (⟪gradient f xk, u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) ≤
        (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2) *
          ((2 / (d : ℝ)) * (2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2)) :=
      mul_le_mul (div_le_div_of_nonneg_right hprod_sq (sq_nonneg _)) hdiv_u (by positivity)
        (by positivity)
    have hmul2 : (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2) *
          ((2 / (d : ℝ)) * (2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2)) ≤
        ((Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 * zoRhoSuffix C T₀ Γ T k ^ 2) /
            zoTk k T₀ ^ 2) *
          ((2 / (d : ℝ)) * (2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsuf_cmp (sq_nonneg _))
        (by positivity)
    exact hmul1.trans (hmul2.trans_eq (by dsimp [w]; ring))
  have hpart : ∑ k ∈ Finset.range K,
        w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 ≤
      ∑ k ∈ Finset.range T,
        w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKT) fun k _ _ ↦ by
      have := zoTk_pos k hT₀_pos; dsimp [w, Δbar]; rw [zoTheta_def]; positivity
  rw [zoAPi_def]
  calc ∑ k ∈ Finset.range K,
          zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ^ 2 / zoTk k T₀ ^ 2 *
            (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)
      ≤ ∑ k ∈ Finset.range K,
          4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
            (w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2) :=
        Finset.sum_le_sum hterm
    _ = 4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
          ∑ k ∈ Finset.range K,
            w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpart (by positivity)

private lemma zoVHat_rhs_le_zoABar {d T K : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d)
    {L μ T₀ Δ₀ σ Γ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hT₀_ge_64 : 64 ≤ T₀) (hΓ : 1 ≤ Γ) :
    let C := zoTimeScanConst
    let 𝒞 := zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ
    let Θ := zoTheta T T₀ Γ
    let w : ℕ → ℝ :=
      fun k ↦ zoRhoSuffix C T₀ Γ T k ^ 2 / zoTk k T₀ ^ 2 * (𝒞 * (d : ℝ) * Θ / zoTk k T₀)
    4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
        (zoVarConst / 2 * (∑ k ∈ Finset.range T, w k +
          Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Γ) +
          (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ)) ≤
      zoABar zoEnvConst zoAbsConst C T d T₀ Δ₀ L μ σ Γ K := by
  obtain ⟨hT₀_pos, hT₀_ge_1, hd_pos, hlam_ge, hlam_pos, hΓ_pos, hΘ_pos, hcρ_pos, _, hTK_pos,
    hTT_pos⟩ := zoScale_facts (T := T) (K := K) hd hT₀_ge_64 hΓ
  let C := zoTimeScanConst
  let 𝒞 := zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ
  let Θ := zoTheta T T₀ Γ
  let Λ := zoLambda T T₀
  let cρ := zoCRho C T₀ Γ
  let cδ := zoCDelta T T₀ Γ
  let w : ℕ → ℝ :=
    fun k ↦ zoRhoSuffix C T₀ Γ T k ^ 2 / zoTk k T₀ ^ 2 * (𝒞 * (d : ℝ) * Θ / zoTk k T₀)
  have h𝒞_pos : 0 < 𝒞 := zoCalC_pos_of_params
    (lt_of_lt_of_le zero_lt_one one_le_zoAbsConst) hL hμ hlam_pos hΓ_pos
  let M_w : ℝ := cρ ^ 2 * 𝒞 * (d : ℝ) * Θ / zoTk T T₀ ^ 2
  have hMw_nn : 0 ≤ M_w := by positivity
  have hw_le (k : ℕ) (hkT : k < T) : w k ≤ M_w / zoTk k T₀ := by
    have hsuf := zoRhoSuffix_le C hT₀_ge_1 Γ hkT
    have hsq := pow_le_pow_left₀ (zoRhoSuffix_pos C T₀ Γ T k).le hsuf 2
    have hTk_pos : 0 < zoTk k T₀ := zoTk_pos k hT₀_pos
    calc w k
        ≤ ((cρ * zoTk k T₀ / zoTk T T₀) ^ 2 / zoTk k T₀ ^ 2) * (𝒞 * (d : ℝ) * Θ / zoTk k T₀) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (sq_nonneg _)) (by positivity)
      _ = M_w / zoTk k T₀ := by dsimp [M_w]; field_simp [hTk_pos.ne', hTT_pos.ne']
  have hw_nn (k : ℕ) : 0 ≤ w k := by have := zoTk_pos k hT₀_pos; dsimp [w]; positivity
  have hW_sum : ∑ k ∈ Finset.range T, w k ≤ 2 * M_w * Λ := by
    calc ∑ k ∈ Finset.range T, w k
        ≤ ∑ k ∈ Finset.range T, M_w * (1 / zoTk k T₀) :=
          Finset.sum_le_sum fun k hk ↦ (hw_le k (Finset.mem_range.mp hk)).trans_eq (by ring)
      _ = M_w * ∑ k ∈ Finset.range T, 1 / zoTk k T₀ := by rw [← Finset.mul_sum]
      _ ≤ M_w * (2 * Λ) := mul_le_mul_of_nonneg_left (sum_range_inv_zoTk_le T hT₀_ge_64) hMw_nn
      _ = 2 * M_w * Λ := by ring
  have hΓ_eq : Γ = cδ * Λ := by dsimp [cδ]; rw [zoCDelta_def, div_mul_cancel₀ _ hlam_pos.ne']
  have hQ_sqrt : Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Γ) ≤ M_w * Λ * (1 + cδ / T₀) := by
    have hsq_sum : ∑ k ∈ Finset.range T, w k ^ 2 ≤ M_w ^ 2 * (2 / T₀) := by
      have hsum_inv2 : ∑ k ∈ Finset.range T, 1 / zoTk k T₀ ^ 2 ≤ 2 / T₀ := by
        simpa [zoTk_def] using sum_Ico_inv_add_sq_le_two_div (Nat.zero_le T) hT₀_ge_1
      calc ∑ k ∈ Finset.range T, w k ^ 2
          ≤ ∑ k ∈ Finset.range T, M_w ^ 2 * (1 / zoTk k T₀ ^ 2) :=
            Finset.sum_le_sum fun k hk ↦
              (pow_le_pow_left₀ (hw_nn k) (hw_le k (Finset.mem_range.mp hk)) 2).trans_eq (by ring)
        _ = M_w ^ 2 * ∑ k ∈ Finset.range T, 1 / zoTk k T₀ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ M_w ^ 2 * (2 / T₀) := mul_le_mul_of_nonneg_left hsum_inv2 (sq_nonneg _)
    have h2c : 2 * Λ * (cδ / T₀) ≤ (Λ * (1 + cδ / T₀)) ^ 2 := by
      have _hcδ0 : 0 ≤ cδ / T₀ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
      have h1 : Λ ≤ Λ ^ 2 := by nlinarith
      have h2 : 2 * (cδ / T₀) ≤ (1 + cδ / T₀) ^ 2 := by nlinarith [sq_nonneg (cδ / T₀)]
      nlinarith
    have hrad : (∑ k ∈ Finset.range T, w k ^ 2) * Γ ≤ (M_w * Λ * (1 + cδ / T₀)) ^ 2 := by
      calc (∑ k ∈ Finset.range T, w k ^ 2) * Γ
          ≤ (M_w ^ 2 * (2 / T₀)) * Γ := mul_le_mul_of_nonneg_right hsq_sum hΓ_pos.le
        _ = M_w ^ 2 * (2 * Λ * (cδ / T₀)) := by rw [hΓ_eq]; ring
        _ ≤ M_w ^ 2 * (Λ * (1 + cδ / T₀)) ^ 2 := mul_le_mul_of_nonneg_left h2c (sq_nonneg _)
        _ = (M_w * Λ * (1 + cδ / T₀)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hrad).trans_eq
      (Real.sqrt_sq (by dsimp [cδ]; rw [zoCDelta_def]; positivity))
  have hM_sup :
      (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ ≤
        M_w * Λ * (cδ / T₀) := by
    have hsup_le :
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w ≤ M_w / T₀ := by
      refine Finset.sup'_le _ w fun k hk ↦ ?_
      have hTk_ge : T₀ ≤ zoTk k T₀ := by rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (hw_le k (Finset.mem_range.mp hk)).trans
        (div_le_div_of_nonneg_left hMw_nn hT₀_pos hTk_ge)
    calc (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ
        ≤ (M_w / T₀) * (cδ * Λ) := by
          rw [← hΓ_eq]; exact mul_le_mul_of_nonneg_right hsup_le hΓ_pos.le
      _ = M_w * Λ * (cδ / T₀) := by ring
  have hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
  have hsum_all :
      ∑ k ∈ Finset.range T, w k + Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Γ) +
          (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ ≤
        3 * M_w * Λ * (1 + cδ / T₀) := by
    have h1 : 0 ≤ M_w * Λ * (cδ / T₀) := by positivity
    linarith
  have hexp_sq : Real.exp 1 ^ 2 ≤ 9 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos 1]
  have hstep1 : 4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 ≤
      4 * L / (d : ℝ) * 9 * (zoTk T T₀ / zoTk K T₀) ^ 2 := by
    have h4L : 0 ≤ 4 * L / (d : ℝ) := by positivity
    have hsq : 0 ≤ (zoTk T T₀ / zoTk K T₀) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_sq h4L) hsq
  have hstep2 :
      zoVarConst / 2 * (∑ k ∈ Finset.range T, w k +
          Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Γ) +
          (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ) ≤
        4 / 2 * (3 * M_w * Λ * (1 + cδ / T₀)) := by
    rw [zoVarConst_def]
    exact mul_le_mul_of_nonneg_left hsum_all (by norm_num)
  have hsup_nn : 0 ≤ (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w :=
    (hw_nn 0).trans (Finset.le_sup' w (Finset.mem_range.mpr hT))
  have hvar_nn : 0 ≤ zoVarConst := by rw [zoVarConst_def]; norm_num
  calc 4 * L / (d : ℝ) * Real.exp 1 ^ 2 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
          (zoVarConst / 2 * (∑ k ∈ Finset.range T, w k +
            Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Γ) +
            (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ))
      ≤ 4 * L / (d : ℝ) * 9 * (zoTk T T₀ / zoTk K T₀) ^ 2 *
          (4 / 2 * (3 * M_w * Λ * (1 + cδ / T₀))) :=
        mul_le_mul hstep1 hstep2
          (mul_nonneg (div_nonneg hvar_nn (by norm_num))
            (add_nonneg (add_nonneg (Finset.sum_nonneg fun k _ ↦ hw_nn k) (Real.sqrt_nonneg _))
              (mul_nonneg hsup_nn hΓ_pos.le))) (by positivity)
    _ = 216 * (L * 𝒞 * cρ ^ 2 * Θ * Λ / zoTk K T₀ ^ 2) * (1 + cδ / T₀) := by
        dsimp [M_w]; field_simp [hd_pos.ne', hTK_pos.ne', hTT_pos.ne']; ring
    _ ≤ zoABar zoEnvConst zoAbsConst C T d T₀ Δ₀ L μ σ Γ K := by
        rw [zoABar_def, zoEnvConst_def]
        have hmul_pos : 0 ≤ (L * 𝒞 * cρ ^ 2 * Θ * Λ / zoTk K T₀ ^ 2) * (1 + cδ / T₀) := by
          positivity
        nlinarith

private lemma linear_term_le {Ω Ξ : Type*} {d T K : ℕ} (hT : 1 ≤ T) (hKT : K ≤ T)
    (hd : 1 ≤ d) {L μ α T₀ Δ₀ σ Γ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hT₀ : T₀ = zoStochT0 d L μ) (hT₀_ge_64 : 64 ≤ T₀) (hΓ : 1 ≤ Γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)}
    (hxStar : IsMinOn f Set.univ xStar) (he₀ : ‖e₀‖ = 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hEρ_suf : ∀ k < K, ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ zoTimeScanConst Γ K k)
    (hEU : ω ∈ zoEventU T d u)
    (hEV : ω ∈ zoEventVHat f F μ T₀ α x₀ u ξ e₀ zoTimeScanConst Γ
      (fun k ↦ zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) *
        zoTheta T T₀ Γ / zoTk k T₀)
      (Real.exp (-Γ)) T)
    (hEL : ω ∈ zoEventL μ T₀ f F α x₀ u ξ e₀
      (zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst zoTimeScanConst)))) σ
      (zoABar zoEnvConst zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ) Γ K)
    (hIH : ∀ k < K, f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤
      zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) *
        zoTheta T T₀ Γ / zoTk k T₀) :
    ∑ k ∈ Finset.range K,
        (4 * (d : ℝ) / μ) * zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω ≤
      (zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ / 8) *
        (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
  obtain ⟨_hT₀_pos, _, _, _, hlam_pos, hΓ_pos, hΘ_pos, hcρ_pos, hcδ_nn, hTK_pos, hTT_pos⟩ :=
    zoScale_facts (T := T) (K := K) hd hT₀_ge_64 hΓ
  let C_Y := zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst zoTimeScanConst)))
  let 𝒞 := zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ
  let Θ := zoTheta T T₀ Γ
  let Λ := zoLambda T T₀
  let cρ := zoCRho zoTimeScanConst T₀ Γ
  let cδ := zoCDelta T T₀ Γ
  have hA : zoAPi μ T₀ f u ξ F α x₀ e₀ K ω ≤
      zoABar zoEnvConst zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ K := by
    let w : ℕ → ℝ := fun k ↦
      zoRhoSuffix zoTimeScanConst T₀ Γ T k ^ 2 / zoTk k T₀ ^ 2 * (𝒞 * (d : ℝ) * Θ / zoTk k T₀)
    have h1 := zoAPi_le_VHat_sum hKT hd hL hμ hμL hT₀ hT₀_ge_64 hΓ hf hxStar he₀ hEρ_suf hEU hIH
    have h2 := zoVHat_rhs_le_zoABar (K := K) (Δ₀ := Δ₀) (σ := σ) hT hd hL hμ hT₀_ge_64 hΓ
    have hEV' : ∑ k ∈ Finset.range T,
          w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 ≤
        zoVarConst / 2 * (∑ k ∈ Finset.range T, w k +
          Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Γ) +
          (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w * Γ) := by
      have hV := (mem_zoEventVHat_iff).mp hEV
      simp only [hT, ↓reduceDIte] at hV
      have hlog : Real.log (1 / Real.exp (-Γ)) = Γ := by
        rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
      simpa [w, hlog] using hV
    exact h1.trans ((mul_le_mul_of_nonneg_left hEV' (by positivity)).trans h2)
  have hY : ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω ≤
      C_Y * σ * Real.sqrt
        (zoABar zoEnvConst zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ K * Γ) := by
    rcases (mem_zoEventL_iff).mp hEL with hEY | hgt
    · exact (mem_zoEventY_iff).mp hEY
    · exact False.elim (not_le.mpr hgt hA)
  have h𝒞_pos : 0 < 𝒞 := zoCalC_pos_of_params
    (lt_of_lt_of_le zero_lt_one one_le_zoAbsConst) hL hμ hlam_pos hΓ_pos
  have _hCY_pos : 0 < C_Y := zoLinearConst_pos (zoStitchedConst_pos _)
  have hEA_nn : 0 ≤ zoEnvConst := zoEnvConst_pos.le
  have _h1c_nn : 0 ≤ 1 + cδ / T₀ := by positivity
  have hAbar_eq : zoABar zoEnvConst zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ K * Γ =
      (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀)) * (Θ / zoTk K T₀) ^ 2 := by
    rw [zoABar_def]
    have hΘ_eq : Θ = Λ * Γ := zoTheta_def T T₀ Γ
    dsimp [Θ, Λ, cρ, cδ, 𝒞] at hΘ_eq ⊢
    rw [hΘ_eq]; ring
  have hsqrt_eq :
      Real.sqrt (zoABar zoEnvConst zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ K * Γ) =
        Real.sqrt (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀)) * (Θ / zoTk K T₀) := by
    rw [hAbar_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hcal3 : zoAbsConst * L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀) ≤ 𝒞 := by
    dsimp [𝒞]; rw [zoCalC_def]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsq_bound :
      (4 * (d : ℝ) / μ * C_Y * σ *
          Real.sqrt (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀))) ^ 2 ≤
        (𝒞 / 8 * (d : ℝ)) ^ 2 := by
    have h1024 := zoAbsConst_linear_le
    calc (4 * (d : ℝ) / μ * C_Y * σ *
            Real.sqrt (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀))) ^ 2
        = 16 * (d : ℝ) ^ 2 * C_Y ^ 2 * σ ^ 2 / μ ^ 2 *
            (Real.sqrt (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀))) ^ 2 := by ring
      _ = 16 * (d : ℝ) ^ 2 * C_Y ^ 2 * σ ^ 2 / μ ^ 2 *
            (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀)) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = ((1024 * C_Y ^ 2 * zoEnvConst) *
            (L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀))) * (𝒞 * (d : ℝ) ^ 2 / 64) := by ring
      _ ≤ (zoAbsConst * (L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀))) *
            (𝒞 * (d : ℝ) ^ 2 / 64) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h1024 (by positivity)
      _ ≤ 𝒞 * (𝒞 * (d : ℝ) ^ 2 / 64) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact hcal3.trans_eq' (by ring)
      _ = (𝒞 / 8 * (d : ℝ)) ^ 2 := by ring
  have hlin_coef :
      4 * (d : ℝ) / μ * C_Y * σ *
          Real.sqrt (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀)) ≤
        𝒞 / 8 * (d : ℝ) :=
    le_of_sq_le_sq hsq_bound (by positivity)
  calc ∑ k ∈ Finset.range K, (4 * (d : ℝ) / μ) * zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω
      = (4 * (d : ℝ) / μ) * ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω := by
        rw [← Finset.mul_sum]
    _ ≤ (4 * (d : ℝ) / μ) *
          (C_Y * σ * Real.sqrt
            (zoABar zoEnvConst zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ K * Γ)) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = (4 * (d : ℝ) / μ * C_Y * σ *
          Real.sqrt (zoEnvConst * L * 𝒞 * cρ ^ 2 * (1 + cδ / T₀))) * (Θ / zoTk K T₀) := by
        rw [hsqrt_eq]; ring
    _ ≤ (𝒞 / 8 * (d : ℝ)) * (Θ / zoTk K T₀) :=
        mul_le_mul_of_nonneg_right hlin_coef (by positivity)
    _ = 𝒞 / 8 * (d : ℝ) * Θ / zoTk K T₀ := by ring

private lemma quad_term_le {Ω Ξ : Type*} {d T K : ℕ} (hT : 1 ≤ T) (hKT : K ≤ T)
    (hd : 1 ≤ d) {L μ α T₀ Δ₀ σ Γ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hT₀_ge_64 : 64 ≤ T₀) (hΓ : 1 ≤ Γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hEQ : ω ∈ zoEventQ f F μ T₀ α x₀ u ξ σ zoTimeScanConst Γ (Real.exp (-Γ)) T) :
    ∑ k ∈ Finset.range K, zoRhoSuffix zoTimeScanConst T₀ Γ K k *
        (32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) *
          (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
            ‖u k ω‖ ^ 2)) ≤
      (zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ / 8) *
        (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
  obtain ⟨hT₀_pos, hT₀_ge_1, hd_pos, hlam_ge, hlam_pos, hΓ_pos, _, hcρ_pos, _, hTK_pos, hTT_pos⟩ :=
    zoScale_facts (T := T) (K := K) hd hT₀_ge_64 hΓ
  let C := zoTimeScanConst
  let 𝒞 := zoCalC zoAbsConst C T d T₀ Δ₀ L μ σ Γ
  let Λ := zoLambda T T₀
  let cρ := zoCRho C T₀ Γ
  let cδ := zoCDelta T T₀ Γ
  have hQ_raw := sum_quadratic_noise_le_of_zoEventQ hT hEQ
  have hlog : Real.log (1 / Real.exp (-Γ)) = Γ := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog] at hQ_raw
  have hcomp_sum :
      ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
          (32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) *
            (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
              ‖u k ω‖ ^ 2)) ≤
        Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * (32 * L * (d : ℝ) ^ 2 / μ ^ 2) *
          ∑ k ∈ Finset.range T,
            (zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) *
              (|⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ| ^ 2 /
                ‖u k ω‖ ^ 2) := by
    have hK_le :
        ∑ k ∈ Finset.range K,
            (zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) *
              (|⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ| ^ 2 /
                ‖u k ω‖ ^ 2) ≤
          ∑ k ∈ Finset.range T,
            (zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) *
              (|⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ| ^ 2 /
                ‖u k ω‖ ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKT) fun k _ _ ↦ by
        have := zoRhoSuffix_pos C T₀ Γ T k; have := zoTk_pos k hT₀_pos; positivity
    calc ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
            (32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) *
              (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
                ‖u k ω‖ ^ 2))
        ≤ ∑ k ∈ Finset.range K,
            Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * (32 * L * (d : ℝ) ^ 2 / μ ^ 2) *
              ((zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) *
                (|⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ| ^ 2 /
                  ‖u k ω‖ ^ 2)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hsuf := zoRhoSuffix_le_exp_one_mul_zoRhoSuffix C hT₀_ge_1 Γ
            (Finset.mem_range.mp hk) hKT
          rw [sq_abs]
          have hnonneg :
              0 ≤ 32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) *
                (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
                  ‖u k ω‖ ^ 2) := by
            have := zoTk_pos k hT₀_pos; positivity
          exact (mul_le_mul_of_nonneg_right hsuf hnonneg).trans_eq (by ring)
      _ = Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * (32 * L * (d : ℝ) ^ 2 / μ ^ 2) *
            ∑ k ∈ Finset.range K,
              (zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) *
                (|⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ| ^ 2 /
                  ‖u k ω‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK_le (by positivity)
  have hsum_w :
      ∑ k ∈ Finset.range T, zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2 ≤
        2 * cρ * Λ / zoTk T T₀ := by
    calc ∑ k ∈ Finset.range T, zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2
        ≤ ∑ k ∈ Finset.range T, (cρ / zoTk T T₀) * (1 / zoTk k T₀) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hsuf := zoRhoSuffix_le C hT₀_ge_1 Γ (Finset.mem_range.mp hk)
            have hTk := zoTk_pos k hT₀_pos
            calc zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2
                ≤ (cρ * zoTk k T₀ / zoTk T T₀) / zoTk k T₀ ^ 2 :=
                  div_le_div_of_nonneg_right hsuf (sq_nonneg _)
              _ = (cρ / zoTk T T₀) * (1 / zoTk k T₀) := by field_simp [hTk.ne', hTT_pos.ne']
      _ = (cρ / zoTk T T₀) * ∑ k ∈ Finset.range T, 1 / zoTk k T₀ := by rw [← Finset.mul_sum]
      _ ≤ (cρ / zoTk T T₀) * (2 * Λ) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_zoTk_le T hT₀_ge_64) (by positivity)
      _ = 2 * cρ * Λ / zoTk T T₀ := by ring
  have hsup_w :
      (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) ≤
        cρ / (zoTk T T₀ * T₀) := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hsuf := zoRhoSuffix_le C hT₀_ge_1 Γ (Finset.mem_range.mp hk)
    have hTk := zoTk_pos k hT₀_pos
    have hTk_ge : T₀ ≤ zoTk k T₀ := by rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2
        ≤ (cρ * zoTk k T₀ / zoTk T T₀) / zoTk k T₀ ^ 2 :=
          div_le_div_of_nonneg_right hsuf (sq_nonneg _)
      _ = cρ / (zoTk T T₀ * zoTk k T₀) := by field_simp [hTk.ne', hTT_pos.ne']
      _ ≤ cρ / (zoTk T T₀ * T₀) :=
          div_le_div_of_nonneg_left hcρ_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hTk_ge hTT_pos.le)
  have hQ_rhs :
      2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range T, zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2 +
          2 * σ ^ 2 * Γ *
            (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega))
              (fun k ↦ zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) ≤
        (4 * σ ^ 2 * cρ * Λ / ((d : ℝ) * zoTk T T₀)) * (1 + (d : ℝ) * cδ / T₀) := by
    have h1 : 2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range T, zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2 ≤
        2 * σ ^ 2 / (d : ℝ) * (2 * cρ * Λ / zoTk T T₀) :=
      mul_le_mul_of_nonneg_left hsum_w (by positivity)
    have h2 : 2 * σ ^ 2 * Γ *
          (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2) ≤
        2 * σ ^ 2 * (cδ * Λ) * (cρ / (zoTk T T₀ * T₀)) := by
      have hΓ_eq : Γ = cδ * Λ := by
        dsimp [cδ]; rw [zoCDelta_def, div_mul_cancel₀ _ hlam_pos.ne']
      rw [← hΓ_eq]
      exact mul_le_mul_of_nonneg_left hsup_w (by positivity)
    calc 2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range T, zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2 +
            2 * σ ^ 2 * Γ *
              (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega))
                (fun k ↦ zoRhoSuffix C T₀ Γ T k / zoTk k T₀ ^ 2)
        ≤ 2 * σ ^ 2 / (d : ℝ) * (2 * cρ * Λ / zoTk T T₀) +
            2 * σ ^ 2 * (cδ * Λ) * (cρ / (zoTk T T₀ * T₀)) := add_le_add h1 h2
      _ = (4 * σ ^ 2 * cρ * Λ / ((d : ℝ) * zoTk T T₀)) * (1 + (d : ℝ) * cδ / (2 * T₀)) := by
          field_simp [hd_pos.ne', hTT_pos.ne', hT₀_pos.ne']; ring
      _ ≤ (4 * σ ^ 2 * cρ * Λ / ((d : ℝ) * zoTk T T₀)) * (1 + (d : ℝ) * cδ / T₀) := by
          have _hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
          have hhalf : (d : ℝ) * cδ / (2 * T₀) ≤ (d : ℝ) * cδ / T₀ :=
            div_le_div_of_nonneg_left (by positivity) hT₀_pos (by linarith)
          gcongr
  have hcal4 : zoAbsConst * L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀) ≤ 𝒞 := by
    dsimp [𝒞]; rw [zoCalC_def]
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h1024 := zoAbsConst_quad_le
  calc ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
          (32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) *
            (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
              ‖u k ω‖ ^ 2))
      ≤ Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * (32 * L * (d : ℝ) ^ 2 / μ ^ 2) *
          ((4 * σ ^ 2 * cρ * Λ / ((d : ℝ) * zoTk T T₀)) * (1 + (d : ℝ) * cδ / T₀)) :=
        hcomp_sum.trans (mul_le_mul_of_nonneg_left (hQ_raw.trans hQ_rhs) (by positivity))
    _ = ((1024 * Real.exp 1) * (L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀))) / 8 *
          ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
        rw [zoTheta_def]
        field_simp [hd_pos.ne', hμ.ne', hTT_pos.ne', hTK_pos.ne', hΓ_pos.ne']; ring
    _ ≤ (zoAbsConst * (L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀))) / 8 *
          ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
        have _hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
        have _hmul_nn : 0 ≤ L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀) := by
          positivity
        have _hΘ_nn : 0 ≤ (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
          rw [zoTheta_def]; positivity
        gcongr
    _ ≤ (𝒞 / 8) * ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
        have hΘ_nn : 0 ≤ (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
          rw [zoTheta_def]; positivity
        have hdiv : zoAbsConst * (L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀)) / 8 ≤
            𝒞 / 8 :=
          div_le_div_of_nonneg_right (hcal4.trans_eq' (by ring)) (by norm_num)
        exact mul_le_mul_of_nonneg_right hdiv hΘ_nn
    _ = 𝒞 / 8 * (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by ring

private lemma alpha_term_le {Ω : Type*} {d T K : ℕ} (hT : 1 ≤ T) (hKT : K ≤ T)
    (hd : 1 ≤ d) {L μ α T₀ Δ₀ σ Γ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hT₀ : T₀ = zoStochT0 d L μ) (hT₀_ge_64 : 64 ≤ T₀) (hα : α = zoStochAlpha d T T₀)
    (hΓ : 1 ≤ Γ) {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hEA : ω ∈ zoEventAlpha L μ T₀ zoTimeScanConst Γ (Real.exp (-Γ)) T u) :
    ∑ k ∈ Finset.range K, zoRhoSuffix zoTimeScanConst T₀ Γ K k *
        ((d : ℝ) * L ^ 2 * α ^ 2 * ‖u k ω‖ ^ 2 / (2 * μ * zoTk k T₀) +
          4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u k ω‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2)) ≤
      (zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ / 8) *
        (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
  obtain ⟨hT₀_pos, hT₀_ge_1, hd_pos, hlam_ge, hlam_pos, hΓ_pos, _, hcρ_pos, _, hTK_pos, hTT_pos⟩ :=
    zoScale_facts (T := T) (K := K) hd hT₀_ge_64 hΓ
  let c₁ : ℝ := (d : ℝ) * L ^ 2 / (2 * μ)
  let c₂ : ℝ := 4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2
  let 𝒞 := zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ
  let Λ := zoLambda T T₀
  let cρ := zoCRho zoTimeScanConst T₀ Γ
  let cδ := zoCDelta T T₀ Γ
  let w : ℕ → ℝ := fun k ↦
    zoRhoSuffix zoTimeScanConst T₀ Γ T k * (c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2)
  have hw_nn (k : ℕ) : 0 ≤ w k := by
    have := zoRhoSuffix_pos zoTimeScanConst T₀ Γ T k
    have := zoTk_pos k hT₀_pos; dsimp [w, c₁, c₂]; positivity
  have hEA' : ∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2 ≤
      zoChiConst * (d : ℝ) * (∑ k ∈ Finset.range T, w k +
        Real.sqrt (Γ * ∑ k ∈ Finset.range T, w k ^ 2) +
        Γ * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w) := by
    have hA := (mem_zoEventAlpha_iff).mp hEA
    simp only [hT, ↓reduceDIte] at hA
    have hlog : Real.log (1 / Real.exp (-Γ)) = Γ := by
      rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    simpa [w, c₁, c₂, hlog] using hA
  have hcomp_sum :
      ∑ k ∈ Finset.range K, zoRhoSuffix zoTimeScanConst T₀ Γ K k *
          ((d : ℝ) * L ^ 2 * α ^ 2 * ‖u k ω‖ ^ 2 / (2 * μ * zoTk k T₀) +
            4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u k ω‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2)) ≤
        α ^ 2 * Real.exp 1 * (zoTk T T₀ / zoTk K T₀) *
          ∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2 := by
    have hK_le : ∑ k ∈ Finset.range K, w k * ‖u k ω‖ ^ 2 ≤
        ∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKT) fun k _ _ ↦
        mul_nonneg (hw_nn k) (sq_nonneg _)
    calc ∑ k ∈ Finset.range K, zoRhoSuffix zoTimeScanConst T₀ Γ K k *
            ((d : ℝ) * L ^ 2 * α ^ 2 * ‖u k ω‖ ^ 2 / (2 * μ * zoTk k T₀) +
              4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u k ω‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2))
        = ∑ k ∈ Finset.range K, α ^ 2 *
            (zoRhoSuffix zoTimeScanConst T₀ Γ K k *
              (c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2) * ‖u k ω‖ ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp [c₁, c₂]; ring
      _ ≤ ∑ k ∈ Finset.range K, α ^ 2 * Real.exp 1 * (zoTk T T₀ / zoTk K T₀) *
            (w k * ‖u k ω‖ ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hsuf := zoRhoSuffix_le_exp_one_mul_zoRhoSuffix zoTimeScanConst hT₀_ge_1 Γ
            (Finset.mem_range.mp hk) hKT
          have hnonneg : 0 ≤ α ^ 2 * ((c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2) * ‖u k ω‖ ^ 2) := by
            have := zoTk_pos k hT₀_pos; dsimp [c₁, c₂]; positivity
          calc α ^ 2 * (zoRhoSuffix zoTimeScanConst T₀ Γ K k *
                (c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2) * ‖u k ω‖ ^ 2)
              = zoRhoSuffix zoTimeScanConst T₀ Γ K k *
                  (α ^ 2 * ((c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2) * ‖u k ω‖ ^ 2)) := by ring
            _ ≤ (Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * zoRhoSuffix zoTimeScanConst T₀ Γ T k) *
                  (α ^ 2 * ((c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2) * ‖u k ω‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right hsuf hnonneg
            _ = α ^ 2 * Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * (w k * ‖u k ω‖ ^ 2) := by
                dsimp [w]; ring
      _ = α ^ 2 * Real.exp 1 * (zoTk T T₀ / zoTk K T₀) *
            ∑ k ∈ Finset.range K, w k * ‖u k ω‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK_le (by positivity)
  have hc2_div : c₂ / T₀ = (d : ℝ) * L ^ 2 / (8 * μ) := by
    dsimp [c₂]; rw [hT₀, zoStochT0_def]; field_simp [hd_pos.ne', hL.ne', hμ.ne']; ring
  have hw_le1 (k : ℕ) (hkT : k < T) : w k ≤ (cρ / zoTk T T₀) * (c₁ + c₂ / zoTk k T₀) := by
    have hsuf := zoRhoSuffix_le zoTimeScanConst hT₀_ge_1 Γ hkT
    have hTk := zoTk_pos k hT₀_pos
    calc w k ≤ (cρ * zoTk k T₀ / zoTk T T₀) * (c₁ / zoTk k T₀ + c₂ / zoTk k T₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hsuf (by dsimp [c₁, c₂]; positivity)
      _ = (cρ / zoTk T T₀) * (c₁ + c₂ / zoTk k T₀) := by field_simp [hTk.ne', hTT_pos.ne']
  have hw_le_cst (k : ℕ) (hkT : k < T) :
      w k ≤ (cρ / zoTk T T₀) * (5 / 8 * ((d : ℝ) * L ^ 2 / μ)) := by
    have hTk_ge : T₀ ≤ zoTk k T₀ := by rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc2_le : c₂ / zoTk k T₀ ≤ c₂ / T₀ :=
      div_le_div_of_nonneg_left (by dsimp [c₂]; positivity) hT₀_pos hTk_ge
    have hc12 : c₁ + c₂ / T₀ = 5 / 8 * ((d : ℝ) * L ^ 2 / μ) := by rw [hc2_div]; dsimp [c₁]; ring
    exact (hw_le1 k hkT).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hAT : ∑ k ∈ Finset.range T, w k ≤ cρ * Λ * ((d : ℝ) * L ^ 2 / μ) := by
    have hT_le : (T : ℝ) / zoTk T T₀ ≤ 1 := by rw [div_le_one hTT_pos, zoTk_def]; linarith
    have hT0_le : 1 / zoTk T T₀ ≤ 1 / T₀ := by
      refine one_div_le_one_div_of_le hT₀_pos ?_
      rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) T]
    have hc2_sum : ∑ k ∈ Finset.range T, c₂ / zoTk k T₀ =
      c₂ * ∑ k ∈ Finset.range T, 1 / zoTk k T₀ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc ∑ k ∈ Finset.range T, w k
        ≤ ∑ k ∈ Finset.range T, (cρ / zoTk T T₀) * (c₁ + c₂ / zoTk k T₀) :=
          Finset.sum_le_sum fun k hk ↦ hw_le1 k (Finset.mem_range.mp hk)
      _ = (cρ / zoTk T T₀) * ((T : ℝ) * c₁ + c₂ * ∑ k ∈ Finset.range T, 1 / zoTk k T₀) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, hc2_sum]
      _ ≤ (cρ / zoTk T T₀) * ((T : ℝ) * c₁ + c₂ * (2 * Λ)) := by
          have := sum_range_inv_zoTk_le T hT₀_ge_64
          have _hc2_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
          gcongr
      _ = cρ * ((T : ℝ) / zoTk T T₀ * c₁ + 2 * Λ * (1 / zoTk T T₀) * c₂) := by ring
      _ ≤ cρ * (1 * c₁ + 2 * Λ * (1 / T₀) * c₂) := by
          have _hc1_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
          have _hc2_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
          gcongr
      _ = cρ * (c₁ + 2 * Λ * (c₂ / T₀)) := by ring
      _ ≤ cρ * (Λ * c₁ + 2 * Λ * (c₂ / T₀)) := by
          have hc1_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
          gcongr; exact le_mul_of_one_le_left hc1_nn hlam_ge
      _ = cρ * Λ * (3 / 4 * ((d : ℝ) * L ^ 2 / μ)) := by rw [hc2_div]; dsimp [c₁]; ring
      _ ≤ cρ * Λ * ((d : ℝ) * L ^ 2 / μ) := by
          have hnn : 0 ≤ cρ * Λ * ((d : ℝ) * L ^ 2 / μ) := by positivity
          linarith
  have hBT : Real.sqrt (Γ * ∑ k ∈ Finset.range T, w k ^ 2) ≤
      5 / 8 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ) := by
    have hT_le : (T : ℝ) / zoTk T T₀ ≤ 1 := by rw [div_le_one hTT_pos, zoTk_def]; linarith
    have hTT_ge : T₀ ≤ zoTk T T₀ := by rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) T]
    have hsum_sq : ∑ k ∈ Finset.range T, w k ^ 2 ≤
        cρ ^ 2 / T₀ * (5 / 8 * ((d : ℝ) * L ^ 2 / μ)) ^ 2 := by
      calc ∑ k ∈ Finset.range T, w k ^ 2
          ≤ ∑ _k ∈ Finset.range T, ((cρ / zoTk T T₀) * (5 / 8 * ((d : ℝ) * L ^ 2 / μ))) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (hw_nn k)
              (hw_le_cst k (Finset.mem_range.mp hk)) 2
        _ = (T : ℝ) / zoTk T T₀ * (1 / zoTk T T₀) *
              cρ ^ 2 * (5 / 8 * ((d : ℝ) * L ^ 2 / μ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 1 * (1 / T₀) * cρ ^ 2 * (5 / 8 * ((d : ℝ) * L ^ 2 / μ)) ^ 2 := by gcongr
        _ = _ := by ring
    have hΓ_eq : Γ = cδ * Λ := by
      dsimp [cδ]; rw [zoCDelta_def, div_mul_cancel₀ _ hlam_pos.ne']
    have _hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
    have hlam2 : Λ ≤ Λ ^ 2 := by nlinarith
    have hcδ2 : cδ ≤ (1 + cδ) ^ 2 := by nlinarith [sq_nonneg cδ]
    have hΓ_sq : Γ / T₀ ≤ (Λ * (1 + cδ)) ^ 2 := by
      calc Γ / T₀ ≤ Γ := div_le_self hΓ_pos.le hT₀_ge_1
        _ = cδ * Λ := hΓ_eq
        _ ≤ (1 + cδ) ^ 2 * Λ ^ 2 := mul_le_mul hcδ2 hlam2 hlam_pos.le (by positivity)
        _ = (Λ * (1 + cδ)) ^ 2 := by ring
    have hrad : Γ * ∑ k ∈ Finset.range T, w k ^ 2 ≤
        (5 / 8 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ)) ^ 2 := by
      calc Γ * ∑ k ∈ Finset.range T, w k ^ 2
          ≤ Γ * (cρ ^ 2 / T₀ * (5 / 8 * ((d : ℝ) * L ^ 2 / μ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq hΓ_pos.le
        _ = (Γ / T₀) * (5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ)) ^ 2 := by ring
        _ ≤ (Λ * (1 + cδ)) ^ 2 * (5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hΓ_sq (sq_nonneg _)
        _ = (5 / 8 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  have hMT :
      Γ * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w ≤
        5 / 8 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ) := by
    have hTT_ge1 : 1 ≤ zoTk T T₀ := by rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) T]
    have h1 : 1 / zoTk T T₀ ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hTT_ge1
    have hsup_le : (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w ≤
        5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ) := by
      refine Finset.sup'_le _ w fun k hk ↦ ?_
      calc w k ≤ (cρ / zoTk T T₀) * (5 / 8 * ((d : ℝ) * L ^ 2 / μ)) :=
            hw_le_cst k (Finset.mem_range.mp hk)
        _ = (1 / zoTk T T₀) * (5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ)) := by ring
        _ ≤ 1 * (5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have hΓ_eq : Γ = cδ * Λ := by
      dsimp [cδ]; rw [zoCDelta_def, div_mul_cancel₀ _ hlam_pos.ne']
    have _hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
    have hle : cδ ≤ 1 + cδ := by linarith
    calc Γ * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w
        ≤ (cδ * Λ) * (5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ)) := by
          rw [← hΓ_eq]; exact mul_le_mul_of_nonneg_left hsup_le hΓ_pos.le
      _ ≤ ((1 + cδ) * Λ) * (5 / 8 * cρ * ((d : ℝ) * L ^ 2 / μ)) := by gcongr
      _ = _ := by ring
  have hsum_3 :
      ∑ k ∈ Finset.range T, w k + Real.sqrt (Γ * ∑ k ∈ Finset.range T, w k ^ 2) +
          Γ * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w ≤
        3 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ) := by
    have _hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
    let X : ℝ := cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ)
    have hX_nn : 0 ≤ X := by positivity
    have hAT' : ∑ k ∈ Finset.range T, w k ≤ X := by
      refine hAT.trans ?_
      have hnn : 0 ≤ cρ * Λ * ((d : ℝ) * L ^ 2 / μ) := by positivity
      calc cρ * Λ * ((d : ℝ) * L ^ 2 / μ)
          ≤ cρ * Λ * ((d : ℝ) * L ^ 2 / μ) * (1 + cδ) := le_mul_of_one_le_right hnn (by linarith)
        _ = X := by dsimp [X]; ring
    have hBT' : Real.sqrt (Γ * ∑ k ∈ Finset.range T, w k ^ 2) ≤ 5 / 8 * X :=
      hBT.trans_eq (by dsimp [X]; ring)
    have hMT' : Γ * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w ≤
        5 / 8 * X :=
      hMT.trans_eq (by dsimp [X]; ring)
    calc ∑ k ∈ Finset.range T, w k + Real.sqrt (Γ * ∑ k ∈ Finset.range T, w k ^ 2) +
          Γ * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w
        ≤ X + 5 / 8 * X + 5 / 8 * X := add_le_add (add_le_add hAT' hBT') hMT'
      _ ≤ 3 * X := by linarith
      _ = 3 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ) := by dsimp [X]; ring
  have hα_sq : α ^ 2 = 1 / ((d : ℝ) * zoTk T T₀) := by
    rw [hα, zoStochAlpha_def, div_pow, one_pow, Real.sq_sqrt (by positivity), zoTk_def]
  have hcal5 : zoAbsConst * cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2) ≤ 𝒞 := by
    dsimp [𝒞]; rw [zoCalC_def]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hL_le : L ^ 2 / μ ≤ 1 + L ^ 2 / μ + L ^ 3 / μ ^ 2 := by
    have : 0 ≤ L ^ 3 / μ ^ 2 := by positivity
    linarith
  have h128 := zoAbsConst_alpha_le
  have hchi_nn : 0 ≤ zoChiConst := by rw [zoChiConst_def]; norm_num
  have hCabs_nn : 0 ≤ zoAbsConst := zero_le_one.trans one_le_zoAbsConst
  calc ∑ k ∈ Finset.range K, zoRhoSuffix zoTimeScanConst T₀ Γ K k *
          ((d : ℝ) * L ^ 2 * α ^ 2 * ‖u k ω‖ ^ 2 / (2 * μ * zoTk k T₀) +
            4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u k ω‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2))
      ≤ α ^ 2 * Real.exp 1 * (zoTk T T₀ / zoTk K T₀) *
          (zoChiConst * (d : ℝ) * (3 * cρ * Λ * (1 + cδ) * ((d : ℝ) * L ^ 2 / μ))) :=
        hcomp_sum.trans (mul_le_mul_of_nonneg_left
          (hEA'.trans (mul_le_mul_of_nonneg_left hsum_3 (by positivity))) (by positivity))
    _ = ((3 * zoChiConst * Real.exp 1) * (cρ * (1 + cδ) / Γ * (L ^ 2 / μ))) *
          ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
        rw [hα_sq, zoTheta_def]
        field_simp [hd_pos.ne', hTT_pos.ne', hTK_pos.ne', hμ.ne', hΓ_pos.ne']; ring
    _ ≤ ((zoAbsConst / 8) * (cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2))) *
          ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
        have h3_le : 3 * zoChiConst * Real.exp 1 ≤ zoAbsConst / 8 := by
          have : 3 * zoChiConst * Real.exp 1 ≤ 16 * zoChiConst * Real.exp 1 := by
            have := Real.exp_pos 1; nlinarith
          linarith
        have _hcδ_nn : 0 ≤ cδ := by dsimp [cδ]; rw [zoCDelta_def]; positivity
        have hnn1 : 0 ≤ cρ * (1 + cδ) / Γ * (L ^ 2 / μ) := by positivity
        have hnn2 : 0 ≤ cρ * (1 + cδ) / Γ := by positivity
        have hnn3 : 0 ≤ (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by rw [zoTheta_def]; positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h3_le (mul_le_mul_of_nonneg_left hL_le hnn2) hnn1 (by positivity)) hnn3
    _ ≤ (𝒞 / 8) * ((d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀) := by
        have hΘ_nn : 0 ≤ (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by rw [zoTheta_def]; positivity
        have hleft : zoAbsConst / 8 * (cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)) ≤
            𝒞 / 8 := by
          linarith [show zoAbsConst / 8 * (cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)) =
            (zoAbsConst * cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)) / 8 by ring]
        exact mul_le_mul_of_nonneg_right hleft hΘ_nn
    _ = 𝒞 / 8 * (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by ring

end DeterministicInduction

/-! ### 3. Main Theorem and Corollaries -/

section MainTheoremAndCorollaries

private lemma zoT0_facts {d T : ℕ} {L μ T₀ δ Δ₀ σ : ℝ} (hd : 2 ≤ d)
    (hμ : 0 < μ) (hμL : μ ≤ L) (hT₀ : T₀ = zoStochT0 d L μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΔ₀ : 0 ≤ Δ₀) :
    0 < L ∧ 0 < T₀ ∧ 64 ≤ T₀ ∧ 1 ≤ zoGamma T T₀ d Δ₀ L μ σ δ := by
  have hd1 : 1 ≤ d := by omega
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos hd1 hL hμ
  have hT₀_ge_64 : 64 ≤ T₀ := by
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    rw [hT₀, zoStochT0_def, mul_div_assoc]; nlinarith
  exact ⟨hL, hT₀_pos, hT₀_ge_64,
    one_le_zoGamma (T := T) hT₀_pos d hΔ₀ hL.le hμ.le hδ0 hδ1.le⟩

/-- Deterministic implication on `zoGoodEvent` (`L1726-2065`): for every `ω ∈ zoGoodEvent ...`,
the optimality-gap event `zoEventDelta ... K` holds simultaneously for all `K ≤ T`. -/
theorem zoGoodEvent_subset_forall_zoEventDelta
    {Ω Ξ : Type*} {d T : ℕ} (hT : 1 ≤ T)
    {L μ α T₀ δ Δ₀ σ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hT₀ : T₀ = zoStochT0 d L μ) (hα : α = zoStochAlpha d T T₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    (he₀ : ‖e₀‖ = 1) (hΔ₀ : Δ₀ = f x₀ - f xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hGood : ω ∈ zoGoodEvent T L μ α T₀ δ Δ₀ σ zoAbsConst f F x₀ e₀ u ξ) :
    ∀ K ≤ T,
      ω ∈ zoEventDelta f F T L μ α T₀ Δ₀ σ (zoGamma T T₀ d Δ₀ L μ σ δ) x₀ xStar u ξ K := by
  have hd2 : 2 ≤ d := two_le_of_dim_cond hT hδ0 hδ1 hdim
  have hd1 : 1 ≤ d := by omega
  have hΔ₀_nn : 0 ≤ Δ₀ := hΔ₀ ▸ sub_nonneg.mpr (hxStar (Set.mem_univ x₀))
  obtain ⟨hL, hT₀_pos, hT₀_ge_64, hΓ_ge_1⟩ :=
    zoT0_facts (T := T) (σ := σ) hd2 hμ hμL hT₀ hδ0 hδ1 hΔ₀_nn
  let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
  have hΓ_pos : 0 < Γ := by linarith
  have hlam_pos : 0 < zoLambda T T₀ := by linarith [zoLambda_ge_one (T := T) hT₀_ge_64]
  have hΘ_pos : 0 < zoTheta T T₀ Γ := by rw [zoTheta_def]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hα_pos : 0 < α := hα ▸ zoStochAlpha_pos hd1 hT₀_pos
  have h𝒞_pos : 0 < zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ :=
    zoCalC_pos_of_params (lt_of_lt_of_le zero_lt_one one_le_zoAbsConst) hL hμ hlam_pos hΓ_pos
  rw [mem_zoGoodEvent_iff] at hGood
  rcases hGood with ⟨hRho, _, hU, hV, hL_ev, hQ, hA, _, hFξ⟩
  have hpoint : ∀ K ≤ T,
      f (zoStochIter F μ T₀ α x₀ u ξ K ω) - f xStar ≤
        zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
          zoTk K T₀ := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro hKT
      rcases Nat.eq_zero_or_pos K with rfl | hK1
      · rw [zoStochIter_zero, ← hΔ₀]
        have hcal1 : Δ₀ * T₀ / ((d : ℝ) * zoTheta T T₀ Γ) ≤
            zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ := by
          rw [zoCalC_def]; exact le_max_left _ _
        have hTk0 : zoTk 0 T₀ = T₀ := by rw [zoTk_def, Nat.cast_zero, zero_add]
        rw [hTk0, le_div_iff₀ hT₀_pos]
        have hmul := mul_le_mul_of_nonneg_right hcal1 (mul_pos hd_pos hΘ_pos).le
        rw [div_mul_cancel₀ _ (mul_pos hd_pos hΘ_pos).ne'] at hmul
        exact hmul.trans_eq (by ring)
      · have hIH : ∀ k < K, f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤
            zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
              zoTk k T₀ := fun k hk ↦ ih k hk (lt_of_lt_of_le hk hKT).le
        have hu_ne : ∀ t < K, u t ω ≠ 0 := fun t ht ↦ by
          have hnorm := (mem_zoEventU_iff.mp hU) t (lt_of_lt_of_le ht hKT)
          intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm; linarith
        have hFξ_K : ∀ t < K, HasLipschitzGradient L (fun y ↦ F y (ξ t ω)) := fun t ht ↦
          hFξ t (lt_of_lt_of_le ht hKT)
        have hRhoK := hRho K hK1 hKT
        have hdec := apply_zoStochIter_le_dec_2 hd1 hμ hμL hα_pos hT₀ hf hsc hxStar he₀ hu_ne
          hFξ_K hRhoK.1 hRhoK.2
        have h1 : zoRho zoTimeScanConst T₀ Γ K * (f x₀ - f xStar) ≤
            (zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ / 8) *
              (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀ := by
          rw [← hΔ₀]; exact init_term_le hd_pos hT₀_pos hΘ_pos hΔ₀_nn
        have h2 := linear_term_le hT hKT hd1 hL hμ hμL hT₀ hT₀_ge_64 hΓ_ge_1 hf hxStar
          he₀ hRhoK.2 hU hV (hL_ev K hK1 hKT) hIH
        have h3 := quad_term_le hT hKT hd1 (Δ₀ := Δ₀) hL hμ hT₀_ge_64 hΓ_ge_1 hQ
        have h4 := alpha_term_le hT hKT hd1 (Δ₀ := Δ₀) (σ := σ) hL hμ hT₀ hT₀_ge_64 hα hΓ_ge_1 hA
        let S : ℝ := zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ *
            (d : ℝ) * zoTheta T T₀ Γ / zoTk K T₀
        have hS_nn : 0 ≤ S :=
          div_nonneg (mul_nonneg (mul_nonneg h𝒞_pos.le hd_pos.le) hΘ_pos.le) (zoTk_pos K hT₀_pos).le
        have hdec_le :
            f (zoStochIter F μ T₀ α x₀ u ξ K ω) - f xStar ≤ S / 8 + S / 8 + S / 8 + S / 8 :=
          hdec.trans (add_le_add (add_le_add (add_le_add (h1.trans_eq (by dsimp [S]; ring))
            (h2.trans_eq (by dsimp [S]; ring))) (h3.trans_eq (by dsimp [S]; ring)))
            (h4.trans_eq (by dsimp [S]; ring)))
        linarith
  intro K hKT
  rw [mem_zoEventDelta_iff]
  intro k hkK
  exact hpoint k (hkK.trans hKT)

private lemma main_rate_expansion {d T : ℕ} (hd : 1 ≤ d) {T₀ Δ₀ L μ σ Γ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hT₀ : T₀ = zoStochT0 d L μ)
    (hT₀_ge_64 : 64 ≤ T₀) (hΓ : 1 ≤ Γ) (hΔ₀ : 0 ≤ Δ₀) :
    let Λ := zoLambda T T₀
    let cρ := zoCRho zoTimeScanConst T₀ Γ
    zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
        ((T : ℝ) + T₀) ≤
      zoMainOrderConst L μ σ *
        (cρ * T₀ * Δ₀ / ((T : ℝ) + T₀) +
          cρ ^ 2 * ((d : ℝ) * Λ * Γ / ((T : ℝ) + T₀)) * (1 + Γ / T₀)) := by
  intro Λ cρ
  let cδ := zoCDelta T T₀ Γ
  let Θ := zoTheta T T₀ Γ
  obtain ⟨hT₀_pos, _, hd_pos, hlam_ge, hlam_pos, hΓ_pos, hΘ_pos, _, _hcδ_nn, _, _⟩ :=
    zoScale_facts (T := T) (K := 0) hd hT₀_ge_64 hΓ
  have _hTT_pos : 0 < (T : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hcρ_ge_2 : 2 ≤ cρ := by
    dsimp [cρ]; rw [zoCRho_def]
    have h1 : 1 ≤ Real.exp (2 * zoTimeScanConst / T₀ * Γ) := by
      rw [Real.one_le_exp_iff]; have := zoTimeScanConst_pos; positivity
    linarith
  have hcρ_ge_1 : 1 ≤ cρ := by linarith
  let A : ℝ := cρ * T₀ * Δ₀ / ((T : ℝ) + T₀)
  let B : ℝ := cρ ^ 2 * ((d : ℝ) * Λ * Γ / ((T : ℝ) + T₀)) * (1 + Γ / T₀)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  let M := zoMainOrderConst L μ σ
  have hM_nn : 0 ≤ M := (zoMainOrderConst_pos L μ σ).le
  have hM1 : 8 ≤ M := by dsimp [M]; rw [zoMainOrderConst_def]; exact le_max_left _ _
  have hM2 : zoAbsConst * L * σ ^ 2 / μ ^ 2 ≤ M := by
    dsimp [M]; rw [zoMainOrderConst_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : 2 * zoAbsConst * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2) ≤ M := by
    dsimp [M]; rw [zoMainOrderConst_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : (Δ₀ * T₀ / ((d : ℝ) * Θ)) * ((d : ℝ) * Θ / ((T : ℝ) + T₀)) ≤ M * (A + B) := by
    have hval : (Δ₀ * T₀ / ((d : ℝ) * Θ)) * ((d : ℝ) * Θ / ((T : ℝ) + T₀)) =
        T₀ * Δ₀ / ((T : ℝ) + T₀) := by dsimp [Θ]; field_simp [hd_pos.ne', hΘ_pos.ne']
    rw [hval]
    have hleA : T₀ * Δ₀ / ((T : ℝ) + T₀) ≤ A := by
      dsimp [A]
      rw [show cρ * T₀ * Δ₀ / ((T : ℝ) + T₀) = cρ * (T₀ * Δ₀ / ((T : ℝ) + T₀)) by ring]
      exact le_mul_of_one_le_left (by positivity) hcρ_ge_1
    have h8A : A ≤ M * A := le_mul_of_one_le_left hA_nn (by linarith)
    exact hleA.trans (h8A.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) hM_nn))
  have h2 : (8 * cρ * T₀ * Δ₀ / ((d : ℝ) * Θ)) * ((d : ℝ) * Θ / ((T : ℝ) + T₀)) ≤
      M * (A + B) := by
    have hval : (8 * cρ * T₀ * Δ₀ / ((d : ℝ) * Θ)) * ((d : ℝ) * Θ / ((T : ℝ) + T₀)) = 8 * A := by
      dsimp [A, Θ]; field_simp [hd_pos.ne', hΘ_pos.ne']
    rw [hval]
    exact (mul_le_mul_of_nonneg_right hM1 hA_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) hM_nn)
  have h3 : (zoAbsConst * L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀)) *
      ((d : ℝ) * Θ / ((T : ℝ) + T₀)) ≤ M * (A + B) := by
    have hval : (zoAbsConst * L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀)) *
          ((d : ℝ) * Θ / ((T : ℝ) + T₀)) =
        (zoAbsConst * L * σ ^ 2 / μ ^ 2) *
          (cρ ^ 2 * ((d : ℝ) * Λ * Γ / ((T : ℝ) + T₀)) * (1 + Γ / (Λ * T₀))) := by
      dsimp [Θ, cδ, Λ]; rw [zoTheta_def, zoCDelta_def]
      field_simp [hμ.ne', hlam_pos.ne', hT₀_pos.ne']
    rw [hval]
    have hdiv_lam : Γ / (Λ * T₀) ≤ Γ / T₀ :=
      div_le_div_of_nonneg_left hΓ_pos.le hT₀_pos (le_mul_of_one_le_left hT₀_pos.le hlam_ge)
    have hB_le : cρ ^ 2 * ((d : ℝ) * Λ * Γ / ((T : ℝ) + T₀)) * (1 + Γ / (Λ * T₀)) ≤ B := by
      dsimp [B]; gcongr
    exact (mul_le_mul hM2 hB_le (by positivity) hM_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hM_nn)
  have h4 : (zoAbsConst * L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀)) *
      ((d : ℝ) * Θ / ((T : ℝ) + T₀)) ≤ M * (A + B) := by
    have hval : (zoAbsConst * L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀)) *
          ((d : ℝ) * Θ / ((T : ℝ) + T₀)) =
        (zoAbsConst * L * σ ^ 2 / μ ^ 2) *
          (cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * (1 + (d : ℝ) / T₀ * (Γ / Λ))) := by
      dsimp [Θ, cδ, Λ]; rw [zoTheta_def, zoCDelta_def]
      field_simp [hμ.ne', hΓ_pos.ne', hlam_pos.ne', hT₀_pos.ne']
    rw [hval]
    have hd_T0 : (d : ℝ) / T₀ ≤ 1 := by
      rw [hT₀, zoStochT0_def]
      have hdiv : (d : ℝ) / (32 * (d : ℝ) * L / μ) = μ / (32 * L) := by
        field_simp [hd_pos.ne', hL.ne', hμ.ne']
      rw [hdiv, div_le_one (by positivity)]; linarith
    have hlam_inv : Γ / Λ ≤ Γ := div_le_self hΓ_pos.le hlam_ge
    have hfac1 : 1 + (d : ℝ) / T₀ * (Γ / Λ) ≤ cρ * Γ * (1 + Γ / T₀) := by
      have hprod : (d : ℝ) / T₀ * (Γ / Λ) ≤ 1 * Γ :=
        mul_le_mul hd_T0 hlam_inv (by positivity) zero_le_one
      have h2Γ : 1 + (d : ℝ) / T₀ * (Γ / Λ) ≤ 2 * Γ := by linarith
      have hcΓ : 2 * Γ ≤ cρ * Γ := mul_le_mul_of_nonneg_right hcρ_ge_2 hΓ_pos.le
      exact (h2Γ.trans hcΓ).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [div_nonneg hΓ_pos.le hT₀_pos.le]))
    have hB_le : cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * (1 + (d : ℝ) / T₀ * (Γ / Λ)) ≤ B := by
      dsimp [B]
      calc cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * (1 + (d : ℝ) / T₀ * (Γ / Λ))
          ≤ cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * (cρ * Γ * (1 + Γ / T₀)) :=
            mul_le_mul_of_nonneg_left hfac1 (by positivity)
        _ = cρ ^ 2 * ((d : ℝ) * Λ * Γ / ((T : ℝ) + T₀)) * (1 + Γ / T₀) := by ring
    exact (mul_le_mul hM2 hB_le (by positivity) hM_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hM_nn)
  have h5 : (zoAbsConst * cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)) *
      ((d : ℝ) * Θ / ((T : ℝ) + T₀)) ≤ M * (A + B) := by
    have hval : (zoAbsConst * cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)) *
          ((d : ℝ) * Θ / ((T : ℝ) + T₀)) =
        (2 * zoAbsConst * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)) *
          (cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * ((1 + Γ / Λ) / 2)) := by
      dsimp [Θ, cδ, Λ]; rw [zoTheta_def, zoCDelta_def]
      field_simp [hΓ_pos.ne', hlam_pos.ne']
    rw [hval]
    have hcρ_le_sq : cρ ≤ cρ ^ 2 := by nlinarith
    have hfac : (1 + Γ / Λ) / 2 ≤ Γ * (1 + Γ / T₀) := by
      have hlam_inv : Γ / Λ ≤ Γ := div_le_self hΓ_pos.le hlam_ge
      have h2Γ : (1 + Γ / Λ) / 2 ≤ Γ := by linarith
      exact h2Γ.trans
        (le_mul_of_one_le_right hΓ_pos.le (by linarith [div_nonneg hΓ_pos.le hT₀_pos.le]))
    have hB_le : cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * ((1 + Γ / Λ) / 2) ≤ B := by
      dsimp [B]
      calc cρ * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * ((1 + Γ / Λ) / 2)
          ≤ cρ ^ 2 * ((d : ℝ) * Λ / ((T : ℝ) + T₀)) * (Γ * (1 + Γ / T₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcρ_le_sq (by positivity)) hfac
              (by positivity) (by positivity)
        _ = _ := by ring
    exact (mul_le_mul hM3 hB_le (by positivity) hM_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hM_nn)
  have hr_nn : 0 ≤ (d : ℝ) * Θ / ((T : ℝ) + T₀) := by positivity
  rw [show zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * Θ / ((T : ℝ) + T₀) =
    zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * ((d : ℝ) * Θ / ((T : ℝ) + T₀)) by ring]
  rw [zoCalC_def]
  simp only [max_mul_of_nonneg _ _ hr_nn]
  exact max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))

/-- **Theorem 1** (`\label{thm:main_1}`, `\eqref{eq:cC}`, `\eqref{eq:cE_Delta}`,
`\eqref{eq:improved_rate_weighted}`): high-probability simultaneous optimality-gap bound
`\cE_{\Delta_K}` for all `K ≤ T`, terminal rate at `K = T`, and weighted expansion with
leading constant `zoMainOrderConst L μ σ` depending only on `(L, μ, σ)` and universal
numerical constants. -/
theorem measureReal_zoStochIter_main_rate
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d T : ℕ} (hT : 1 ≤ T)
    {L μ α T₀ δ Δ₀ σ : ℝ}
    (hμ : 0 < μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hF_meas : Measurable (Function.uncurry F))
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar) (hx₀ : x₀ ≠ xStar)
    (hT₀ : T₀ = zoStochT0 d L μ) (hα : α = zoStochAlpha d T T₀) (hΔ₀ : Δ₀ = f x₀ - f xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
    1 - δ ≤ P.real
      {ω |
        (∀ K ≤ T, ∀ k ≤ K,
          f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤
            zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
              zoTk k T₀) ∧
        f (zoStochIter F μ T₀ α x₀ u ξ T ω) - f xStar ≤
          zoCalC zoAbsConst zoTimeScanConst T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ /
            ((T : ℝ) + T₀) ∧
        f (zoStochIter F μ T₀ α x₀ u ξ T ω) - f xStar ≤
          zoMainOrderConst L μ σ *
            (zoCRho zoTimeScanConst T₀ Γ * T₀ * Δ₀ / ((T : ℝ) + T₀) +
              zoCRho zoTimeScanConst T₀ Γ ^ 2 * ((d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀)) *
                (1 + Γ / T₀))} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hd2 : 2 ≤ d := two_le_of_dim_cond hT hδ0 hδ1 hdim
  have hd1 : 1 ≤ d := by omega
  have hμL : μ ≤ L := le_of_strongConvexOn_of_hasLipschitzGradient hd1 hsc hf
  have hΔ₀_nn : 0 ≤ Δ₀ := hΔ₀ ▸ sub_nonneg.mpr (hxStar (Set.mem_univ x₀))
  obtain ⟨hL, hT₀_pos, hT₀_ge_64, hΓ_ge_1⟩ :=
    zoT0_facts (T := T) (σ := σ) hd2 hμ hμL hT₀ hδ0 hδ1 hΔ₀_nn
  have hα_pos : 0 < α := hα ▸ zoStochAlpha_pos hd1 hT₀_pos
  have hCabs_pos : 0 < zoAbsConst := lt_of_lt_of_le zero_lt_one one_le_zoAbsConst
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgood := measureReal_zoGoodEvent_ge_one_sub (C_abs := zoAbsConst) (e₀ := e₀) hT hμ hμL
    hα_pos hT₀ hδ0 hδ1 hCabs_pos hdim hf hsc hF_smooth hF_unbiased hF_subg hF_meas hxStar hx₀
    he₀ hΔ₀ hu_meas hξ_meas hu_law hξ_law hindep
  refine hgood.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  have hall := zoGoodEvent_subset_forall_zoEventDelta hT hμ hμL hT₀ hα hδ0 hδ1
    hdim hf hsc hxStar he₀ hΔ₀ hω
  have hT_ev := (mem_zoEventDelta_iff).mp (hall T le_rfl) T le_rfl
  rw [zoTk_def] at hT_ev
  have hexp := main_rate_expansion (T := T) (σ := σ) hd1 hL hμ hμL hT₀ hT₀_ge_64 hΓ_ge_1 hΔ₀_nn
  refine ⟨fun K hKT ↦ (mem_zoEventDelta_iff).mp (hall K hKT), hT_ev, hT_ev.trans hexp⟩

/-- **Corollary 2** (`\label{cor:main_1}`, `\eqref{eq:simplified_rate}`):
when `Γ_T(δ) ≤ κ * T₀` (`0 < κ`), the suffix factor `c_ρ` is bounded by
`2 * exp (2 * zoTimeScanConst * κ)`, yielding the simplified fixed-horizon high-probability rate
with constant `zoSimplifiedConst L μ σ κ`. -/
theorem measureReal_zoStochIter_simplified_rate
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d T : ℕ} (hT : 1 ≤ T)
    {L μ α T₀ δ Δ₀ σ κ : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hF_meas : Measurable (Function.uncurry F))
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar) (hx₀ : x₀ ≠ xStar)
    (hT₀ : T₀ = zoStochT0 d L μ) (hα : α = zoStochAlpha d T T₀) (hΔ₀ : Δ₀ = f x₀ - f xStar)
    (hΓ_le : zoGamma T T₀ d Δ₀ L μ σ δ ≤ κ * T₀)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
    1 - δ ≤ P.real
      {ω | f (zoStochIter F μ T₀ α x₀ u ξ T ω) - f xStar ≤
        zoSimplifiedConst L μ σ κ *
          (T₀ * Δ₀ / ((T : ℝ) + T₀) +
            (d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀))} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hd2 : 2 ≤ d := two_le_of_dim_cond hT hδ0 hδ1 hdim
  have hd1 : 1 ≤ d := by omega
  have hμL : μ ≤ L := le_of_strongConvexOn_of_hasLipschitzGradient hd1 hsc hf
  have hΔ₀_nn : 0 ≤ Δ₀ := hΔ₀ ▸ sub_nonneg.mpr (hxStar (Set.mem_univ x₀))
  obtain ⟨_, hT₀_pos, hT₀_ge_64, hΓ_ge_1⟩ :=
    zoT0_facts (T := T) (σ := σ) hd2 hμ hμL hT₀ hδ0 hδ1 hΔ₀_nn
  have hmain := measureReal_zoStochIter_main_rate hT hμ hδ0 hδ1 hdim hf hsc hF_smooth hF_unbiased
    hF_subg hF_meas hxStar hx₀ hT₀ hα hΔ₀ hu_meas hξ_meas hu_law hξ_law hindep
  refine hmain.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  set Γ := zoGamma T T₀ d Δ₀ L μ σ δ
  let Kρ : ℝ := 2 * Real.exp (2 * zoTimeScanConst * κ)
  have hcρ_le : zoCRho zoTimeScanConst T₀ Γ ≤ Kρ := by
    rw [zoCRho_def]
    have hdiv : Γ / T₀ ≤ κ := (div_le_iff₀ hT₀_pos).mpr hΓ_le
    have harg : 2 * zoTimeScanConst / T₀ * Γ ≤ 2 * zoTimeScanConst * κ := by
      have := zoTimeScanConst_pos
      calc 2 * zoTimeScanConst / T₀ * Γ = (2 * zoTimeScanConst) * (Γ / T₀) := by ring
        _ ≤ (2 * zoTimeScanConst) * κ := mul_le_mul_of_nonneg_left hdiv (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
  have hKρ_ge_1 : 1 ≤ Kρ := by
    have h1 : 1 ≤ Real.exp (2 * zoTimeScanConst * κ) := by
      rw [Real.one_le_exp_iff]; have := zoTimeScanConst_pos; positivity
    dsimp [Kρ]; linarith
  have hcρ_le_sq : zoCRho zoTimeScanConst T₀ Γ ≤ Kρ ^ 2 := hcρ_le.trans (by nlinarith)
  have hcρ_sq_le : zoCRho zoTimeScanConst T₀ Γ ^ 2 ≤ Kρ ^ 2 :=
    pow_le_pow_left₀ (zoCRho_pos _ _ _).le hcρ_le 2
  have _hΓ_nn : 0 ≤ Γ := zero_le_one.trans hΓ_ge_1
  have hlam_nn : 0 ≤ zoLambda T T₀ := by linarith [zoLambda_ge_one (T := T) hT₀_ge_64]
  have hA_nn : 0 ≤ T₀ * Δ₀ / ((T : ℝ) + T₀) := by positivity
  have hB_nn : 0 ≤ (d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀) := by positivity
  have h1 : zoCRho zoTimeScanConst T₀ Γ * T₀ * Δ₀ / ((T : ℝ) + T₀) ≤
      Kρ ^ 2 * (T₀ * Δ₀ / ((T : ℝ) + T₀)) :=
    (mul_le_mul_of_nonneg_right hcρ_le_sq hA_nn).trans_eq' (by ring)
  have h2 : zoCRho zoTimeScanConst T₀ Γ ^ 2 *
        ((d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀)) * (1 + Γ / T₀) ≤
      Kρ ^ 2 * ((d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀)) :=
    (mul_le_mul_of_nonneg_right hcρ_sq_le hB_nn).trans_eq' (by ring)
  have hM_nn : 0 ≤ zoMainOrderConst L μ σ := (zoMainOrderConst_pos L μ σ).le
  calc f (zoStochIter F μ T₀ α x₀ u ξ T ω) - f xStar
      ≤ zoMainOrderConst L μ σ * (zoCRho zoTimeScanConst T₀ Γ * T₀ * Δ₀ / ((T : ℝ) + T₀) +
          zoCRho zoTimeScanConst T₀ Γ ^ 2 * ((d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀)) *
            (1 + Γ / T₀)) := hω.2.2
    _ ≤ zoMainOrderConst L μ σ * (Kρ ^ 2 * (T₀ * Δ₀ / ((T : ℝ) + T₀) +
          (d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀))) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nn
    _ = zoSimplifiedConst L μ σ κ * (T₀ * Δ₀ / ((T : ℝ) + T₀) +
          (d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀)) := by
        rw [zoSimplifiedConst_def]; dsimp [Kρ]; ring

/-- **Corollary 3**:
for any target accuracy `0 < ε` and any admissible horizon `T ≥ 1` satisfying both the
high-dimensional compatibility condition `16 * log (6 * T / δ) ≤ d` and the sample-complexity
threshold `T + T₀ ≥ (zoSimplifiedConst L μ σ κ / ε) * (T₀ * Δ₀ + d * Λ * Γ * (1 + Γ / T₀))`,
the last iterate achieves `f (x_T) - f xStar ≤ ε` with probability at least `1 - δ`. -/
theorem measureReal_zoStochIter_oracle_complexity
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d T : ℕ} (hT : 1 ≤ T) {L μ α T₀ δ Δ₀ σ κ ε : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hF_meas : Measurable (Function.uncurry F))
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar) (hx₀ : x₀ ≠ xStar)
    (hT₀ : T₀ = zoStochT0 d L μ) (hα : α = zoStochAlpha d T T₀) (hΔ₀ : Δ₀ = f x₀ - f xStar)
    (hΓ_le : zoGamma T T₀ d Δ₀ L μ σ δ ≤ κ * T₀)
    (hhorizon :
      let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
      zoSimplifiedConst L μ σ κ / ε *
          (T₀ * Δ₀ + (d : ℝ) * zoLambda T T₀ * Γ * (1 + Γ / T₀)) ≤
        (T : ℝ) + T₀)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    1 - δ ≤ P.real {ω | f (zoStochIter F μ T₀ α x₀ u ξ T ω) - f xStar ≤ ε} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hd1 : 1 ≤ d := by have := two_le_of_dim_cond hT hδ0 hδ1 hdim; omega
  have hμL : μ ≤ L := le_of_strongConvexOn_of_hasLipschitzGradient hd1 hsc hf
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos hd1 (lt_of_lt_of_le hμ hμL) hμ
  have hTT_pos : 0 < (T : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hsimp := measureReal_zoStochIter_simplified_rate hT hμ hκ hδ0 hδ1 hdim hf hsc hF_smooth
    hF_unbiased hF_subg hF_meas hxStar hx₀ hT₀ hα hΔ₀ hΓ_le hu_meas hξ_meas hu_law hξ_law hindep
  refine hsimp.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  set Γ := zoGamma T T₀ d Δ₀ L μ σ δ
  have hrhs : zoSimplifiedConst L μ σ κ * (T₀ * Δ₀ / ((T : ℝ) + T₀) +
      (d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀)) ≤ ε := by
    rw [show zoSimplifiedConst L μ σ κ * (T₀ * Δ₀ / ((T : ℝ) + T₀) +
        (d : ℝ) * zoLambda T T₀ * Γ / ((T : ℝ) + T₀) * (1 + Γ / T₀)) =
      (zoSimplifiedConst L μ σ κ *
        (T₀ * Δ₀ + (d : ℝ) * zoLambda T T₀ * Γ * (1 + Γ / T₀))) / ((T : ℝ) + T₀) by ring,
      div_le_iff₀ hTT_pos]
    have hmul := mul_le_mul_of_nonneg_right hhorizon hε.le
    have hlhs : zoSimplifiedConst L μ σ κ / ε *
        (T₀ * Δ₀ + (d : ℝ) * zoLambda T T₀ * Γ * (1 + Γ / T₀)) * ε =
      zoSimplifiedConst L μ σ κ *
        (T₀ * Δ₀ + (d : ℝ) * zoLambda T T₀ * Γ * (1 + Γ / T₀)) := by field_simp [hε.ne']
    linarith
  exact hω.trans hrhs

end MainTheoremAndCorollaries

end Papers.arxiv_2605_26547

end
