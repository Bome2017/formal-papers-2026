module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, "Polyak-Type Extragradient
   Methods for Monotone Root-Finding Problems", arXiv:2609.26581,
   https://arxiv.org/abs/2609.26581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_26581.StochasticBasic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.MetricSpace.Bounded

/-!
# DecPolyakSEG: Convergence, Line-Search, and Explicit Residual Rates

This module formalizes the monotone convergence analysis of `DecPolyakSEG`, the backtracking
line-search method `DecPolyakSEG-LS`, and explicit $\mathcal{O}(1/\sqrt{K+1})$ expected
squared-residual bounds for arXiv:2609.26581 (Section 4.2).

## Main declarations

- **Pathwise analysis**: `weighted_telescoping_bound`, `sum_inv_sqrt_le`, `decPolyakSEGExtrapAvg`,
  `decPolyakSEGExtrapAvg_def`, `decPolyakSEGExtrapAvg_zero`, `decPolyakSEGExtrapAvg_mem_convex`,
  `decPolyakSEG_one_step_comparison`, `decPolyakSEG_uK_dist_le`, `decPolyakSEG_residual_summed`,
  `decPolyakSEG_monotone_lower_bound`.
- **Finite-range integrability**: `memLp_of_stronglyMeasurable_miniBatchFiltration`,
  `integrable_of_stronglyMeasurable_miniBatchFiltration`.
- **Convergence**: `decPolyakSEG_monotone_residual_bound`.
- **`DecPolyakSEG-LS` line-search**: `decPolyakSEGSqrtSeq`, `decPolyakSEGLSBacktracks`,
  `decPolyakSEGLSStepGamma`, `decPolyakSEGLSBacktracks_spec`, `decPolyakSEGLSStepGamma_ge_min`,
  `decPolyakSEGLSRec`, `decPolyakSEGLSIter`, `decPolyakSEGLSAlpha`, `decPolyakSEGLSGamma`,
  `decPolyakSEGLSIter_eq_decPolyakSEGIter`, `decPolyakSEGLSAlpha_eq_decPolyakSEGAlpha`,
  `decPolyakSEGLSGamma_admissible`, `decPolyakSEGLSGamma_lower_envelope`,
  `decPolyakSEGLSGamma_eq_of_lipschitzWith_zero`, `stronglyMeasurable_decPolyakSEGLSGamma`.
- **Explicit rates**: `decPolyakSEG_explicit_residual_rate`,
  `decPolyakSEG_explicit_residual_rate_known_lipschitz`,
  `decPolyakSEG_explicit_residual_rate_linesearch`.

## Source correspondence

Anchored to `arxiv_final.tex`:
- `\label{assumption:bounded-iterates}`,
  `\label{eq:DecPolyakSEG-residual-summed}` (lines 1514–2117).
- `\label{alg:decPolyakSEG_linesearch1}` (lines 2127–2147).
- `\label{corollary:DecPolyakSEG-explicit-residual-rate}`,
  `\label{eq:DecPolyakSEG-direct-residual-rate}` (lines 2150–2220).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2609_26581

/-! ### 1. Pathwise Comparison, Weighted Telescoping, and Summed Residual Bounds -/

section ElementaryBounds

private lemma weighted_telescoping_aux {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : ℕ → ℝ} {u : E} {R : ℝ} :
    ∀ K : ℕ, (∀ k ≤ K, 0 < α k) → Antitone α → (∀ k ≤ K, ‖x k - u‖ ≤ R) →
      ∑ k ∈ Finset.range (K + 1), (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / (2 * α k) ≤
        R ^ 2 / (2 * α K) - ‖x (K + 1) - u‖ ^ 2 / (2 * α K)
  | 0, hα_pos, _, hR => by
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, sub_div]
      exact sub_le_sub_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hR 0 le_rfl) 2) (by linarith [hα_pos 0 le_rfl])) _
  | K + 1, hα_pos, hα_anti, hR => by
      rw [Finset.sum_range_succ]
      have ih := weighted_telescoping_aux K (fun k hk ↦ hα_pos k (Nat.le_succ_of_le hk))
        hα_anti (fun k hk ↦ hR k (Nat.le_succ_of_le hk))
      have hdiff : 0 ≤ (2 * α (K + 1))⁻¹ - (2 * α K)⁻¹ := sub_nonneg.mpr
        (inv_anti₀ (by linarith [hα_pos (K + 1) le_rfl]) (by linarith [hα_anti (Nat.le_succ K)]))
      have hmul := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hR (K + 1) le_rfl) 2) hdiff
      linarith [show (‖x (K + 1) - u‖ ^ 2 - ‖x (K + 2) - u‖ ^ 2) / (2 * α (K + 1)) -
          ‖x (K + 1) - u‖ ^ 2 / (2 * α K) =
          ((2 * α (K + 1))⁻¹ - (2 * α K)⁻¹) * ‖x (K + 1) - u‖ ^ 2 -
            ‖x (K + 2) - u‖ ^ 2 / (2 * α (K + 1)) by ring,
        show R ^ 2 / (2 * α K) + ((2 * α (K + 1))⁻¹ - (2 * α K)⁻¹) * R ^ 2 =
          R ^ 2 / (2 * α (K + 1)) by ring]

/-- Weighted telescoping bound for an antitone positive step-size sequence `α`:
if `‖x k - u‖ ≤ R` for all `k ≤ K`, then
`∑ k ∈ Finset.range (K + 1), (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / (2 * α k) ≤ R ^ 2 / (2 * α K)`.
-/
theorem weighted_telescoping_bound {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : ℕ → ℝ} {u : E} {R : ℝ} {K : ℕ}
    (hα_pos : ∀ k ≤ K, 0 < α k) (hα_anti : Antitone α) (hR : ∀ k ≤ K, ‖x k - u‖ ≤ R) :
    ∑ k ∈ Finset.range (K + 1), (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / (2 * α k) ≤
      R ^ 2 / (2 * α K) := by
  have haux := weighted_telescoping_aux K hα_pos hα_anti hR
  linarith [div_nonneg (sq_nonneg ‖x (K + 1) - u‖) (show 0 ≤ 2 * α K by linarith [hα_pos K le_rfl])]

/-- Elementary harmonic square-root sum bound:
`∑ k ∈ Finset.range (K + 1), 1 / Real.sqrt (k + 1) ≤ 2 * Real.sqrt (K + 1)`. -/
theorem sum_inv_sqrt_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / Real.sqrt (k + 1 : ℝ) ≤ 2 * Real.sqrt (K + 1 : ℝ) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]; push_cast
      have h1 : (0 : ℝ) < Real.sqrt (K + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h2 : (0 : ℝ) < Real.sqrt ((K : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq1 : Real.sqrt (K + 1 : ℝ) ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt ((K : ℝ) + 1 + 1) ^ 2 = (K : ℝ) + 2 := by
        rw [Real.sq_sqrt (by positivity)]; ring
      have hstep : 1 / Real.sqrt ((K : ℝ) + 1 + 1) ≤
          2 * Real.sqrt ((K : ℝ) + 1 + 1) - 2 * Real.sqrt (K + 1 : ℝ) := by
        rw [div_le_iff₀ h2]
        have hprod : (2 * Real.sqrt (K + 1 : ℝ) * Real.sqrt ((K : ℝ) + 1 + 1)) ^ 2 ≤
            (2 * (K : ℝ) + 3) ^ 2 := by rw [mul_pow, mul_pow, hsq1, hsq2]; nlinarith
        nlinarith [hsq2]
      linarith

end ElementaryBounds

section PathwiseAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ergodic average $\overline{x}_K = \frac{1}{K+1} \sum_{k=0}^K \widehat{x}_k$ of the
`DecPolyakSEG` extrapolated points $\widehat{x}_k = x_k - \gamma_k G_k(x_k)$. -/
noncomputable def decPolyakSEGExtrapAvg (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (K : ℕ) : E :=
  ((K + 1 : ℝ)⁻¹) •
    ∑ k ∈ Finset.range (K + 1),
      (decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k))

theorem decPolyakSEGExtrapAvg_def (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (K : ℕ) :
    decPolyakSEGExtrapAvg G γ x₀ K =
      ((K + 1 : ℝ)⁻¹) •
        ∑ k ∈ Finset.range (K + 1),
          (decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k)) := rfl

@[simp, grind =]
theorem decPolyakSEGExtrapAvg_zero (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) :
    decPolyakSEGExtrapAvg G γ x₀ 0 = x₀ - γ 0 • G 0 x₀ := by simp [decPolyakSEGExtrapAvg]

/-- If `C` is convex and every extrapolated point `x̂_k` (`k ≤ K`) lies in `C`, then their ergodic
average `decPolyakSEGExtrapAvg G γ x₀ K` also lies in `C`. -/
theorem decPolyakSEGExtrapAvg_mem_convex {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ : E} {C : Set E}
    (hC : Convex ℝ C) {K : ℕ}
    (hhat : ∀ k ≤ K, decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k) ∈ C) :
    decPolyakSEGExtrapAvg G γ x₀ K ∈ C := by
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  rw [decPolyakSEGExtrapAvg_def, Finset.smul_sum]
  exact hC.sum_mem (fun _ _ ↦ inv_nonneg.mpr hKpos.le) (by simp [hKpos.ne']) fun k hk ↦
    hhat k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Pathwise one-step comparison inequality for `DecPolyakSEG` at an arbitrary reference point `u`:
when `F` and `G k` are `L`-Lipschitz, `0 ≤ A < 1`, `0 ≤ γ k`, `0 < α_k`, and the stochastic
critical condition holds at step `k`, the monotone pairing `⟪F x̂_k, x̂_k - u⟫_ℝ` is bounded by a
weighted distance drop, two noise inner products, and a `γ_k / (1 - A)` quadratic error term. -/
theorem decPolyakSEG_one_step_comparison {F : E → E} {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ u : E}
    {L : ℝ≥0} {A : ℝ} {k : ℕ} (hF_lip : LipschitzWith L F) (hG_lip : LipschitzWith L (G k))
    (hA0 : 0 ≤ A) (hA1 : A < 1) (hγk : 0 ≤ γ k) (hαk : 0 < decPolyakSEGAlpha G γ x₀ k)
    (hcrit : SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k)) :
    let x := decPolyakSEGIter G γ x₀
    let xhat := x k - γ k • G k (x k)
    ⟪F xhat, xhat - u⟫_ℝ ≤
      (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / (2 * decPolyakSEGAlpha G γ x₀ k) +
        ⟪G k (x k) - F (x k), u - x₀⟫_ℝ + ⟪G k (x k) - F (x k), x₀ - x k⟫_ℝ +
        (γ k / (1 - A)) * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * ‖u - xhat‖ ^ 2) := by
  intro x xhat
  set α := decPolyakSEGAlpha G γ x₀ k
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hdiff : x k - xhat = γ k • G k (x k) := sub_sub_cancel (x k) (γ k • G k (x k))
  have hnorm_diff : ‖x k - xhat‖ = γ k * ‖G k (x k)‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hγk]
  have hexp : ‖x (k + 1) - u‖ ^ 2 =
      ‖x k - u‖ ^ 2 - 2 * α * ⟪G k xhat, x k - u⟫_ℝ + α ^ 2 * ‖G k xhat‖ ^ 2 := by
    have hsub : x (k + 1) - u = (x k - u) - α • G k xhat := by
      simp only [x, α, decPolyakSEGIter_succ]; abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x k - u),
      norm_smul, Real.norm_of_nonneg hαk.le]; ring
  have hrearr : ⟪G k xhat, x k - u⟫_ℝ =
      (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / (2 * α) + α / 2 * ‖G k xhat‖ ^ 2 := by
    field_simp [hαk.ne']; linarith
  have hsampled : ⟪G k xhat, xhat - u⟫_ℝ ≤
      (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / (2 * α) - γ k / 2 * ⟪G k xhat, G k (x k)⟫_ℝ := by
    have h1 : ⟪G k xhat, xhat - u⟫_ℝ = ⟪G k xhat, x k - u⟫_ℝ - ⟪G k xhat, x k - xhat⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have h2 : ⟪G k xhat, x k - xhat⟫_ℝ = γ k * ⟪G k xhat, G k (x k)⟫_ℝ := by
      rw [hdiff, real_inner_smul_right]
    linarith [decPolyakSEGAlpha_mul_norm_sq_le_inner G γ x₀ k]
  have hsplitF : ⟪F xhat, xhat - u⟫_ℝ =
      ⟪G k xhat, xhat - u⟫_ℝ + ⟪G k xhat - F xhat, u - xhat⟫_ℝ := by
    rw [show u - xhat = -(xhat - u) by abel, inner_neg_right, inner_sub_left]; ring
  have hnoise : ⟪G k xhat - F xhat, u - xhat⟫_ℝ ≤
      ⟪G k (x k) - F (x k), u - x₀⟫_ℝ + ⟪G k (x k) - F (x k), x₀ - x k⟫_ℝ +
        γ k * (2 * (L : ℝ) * ‖G k (x k)‖ * ‖u - xhat‖ + ‖G k (x k) - F (x k)‖ * ‖G k (x k)‖) := by
    have hid1 : ⟪G k xhat - F xhat, u - xhat⟫_ℝ =
        ⟪G k xhat - G k (x k), u - xhat⟫_ℝ + ⟪F (x k) - F xhat, u - xhat⟫_ℝ +
          ⟪G k (x k) - F (x k), u - xhat⟫_ℝ := by
      rw [← inner_add_left, ← inner_add_left]; congr 1; abel
    have hid2 : ⟪G k (x k) - F (x k), u - xhat⟫_ℝ =
        ⟪G k (x k) - F (x k), u - x₀⟫_ℝ + ⟪G k (x k) - F (x k), x₀ - x k⟫_ℝ +
          ⟪G k (x k) - F (x k), x k - xhat⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right]; congr 1; abel
    have hG_bd : ‖G k xhat - G k (x k)‖ ≤ (L : ℝ) * ‖x k - xhat‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (x k)] using hG_lip.dist_le_mul xhat (x k)
    have hF_bd : ‖F (x k) - F xhat‖ ≤ (L : ℝ) * ‖x k - xhat‖ := by
      simpa only [dist_eq_norm] using hF_lip.dist_le_mul (x k) xhat
    have hcs1 := (real_inner_le_norm (G k xhat - G k (x k)) (u - xhat)).trans
      (mul_le_mul_of_nonneg_right hG_bd (norm_nonneg _))
    have hcs2 := (real_inner_le_norm (F (x k) - F xhat) (u - xhat)).trans
      (mul_le_mul_of_nonneg_right hF_bd (norm_nonneg _))
    have hcs3 := real_inner_le_norm (G k (x k) - F (x k)) (x k - xhat)
    have hrw : 2 * (L : ℝ) * ‖x k - xhat‖ * ‖u - xhat‖ + ‖G k (x k) - F (x k)‖ * ‖x k - xhat‖ =
        γ k * (2 * (L : ℝ) * ‖G k (x k)‖ * ‖u - xhat‖ + ‖G k (x k) - F (x k)‖ * ‖G k (x k)‖) := by
      rw [hnorm_diff]; ring
    linarith
  have hyoung : ∀ a b : ℝ, a * b ≤ (1 - A) / 4 * a ^ 2 + 1 / (1 - A) * b ^ 2 := fun a b ↦ by
    rw [show (1 - A) / 4 * a ^ 2 + 1 / (1 - A) * b ^ 2 =
        ((1 - A) ^ 2 * a ^ 2 + 4 * b ^ 2) / (4 * (1 - A)) by field_simp [h1mA.ne'],
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((1 - A) * a - 2 * b)]
  have h1 := hyoung ‖G k (x k)‖ (2 * (L : ℝ) * ‖u - xhat‖)
  have h2 := hyoung ‖G k (x k)‖ ‖G k (x k) - F (x k)‖
  have hinner_ge : (1 - A) * ‖G k (x k)‖ ^ 2 ≤ ⟪G k xhat, G k (x k)⟫_ℝ :=
    (le_max_left _ _).trans (inner_extrap_ge_max_of_criticalCond hA0 hA1.le hcrit)
  have hcomb1 := mul_le_mul_of_nonneg_left (show 2 * (L : ℝ) * ‖G k (x k)‖ * ‖u - xhat‖ +
      ‖G k (x k) - F (x k)‖ * ‖G k (x k)‖ ≤
      (1 - A) / 2 * ‖G k (x k)‖ ^ 2 + 1 / (1 - A) *
        (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * ‖u - xhat‖ ^ 2) by nlinarith) hγk
  have hcomb2 := mul_le_mul_of_nonneg_left hinner_ge (show 0 ≤ γ k / 2 by positivity)
  linarith [show γ k * (1 / (1 - A) *
        (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * ‖u - xhat‖ ^ 2)) =
      γ k / (1 - A) * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * ‖u - xhat‖ ^ 2) by ring]

/-- Distance bound for the test point `u_K = xBar_K - (1 / (2 * L)) • F xBar_K` relative to any
point `z ∈ C`, when `C` is convex with pairwise diameter bound `D`, contains a zero `xStar` of the
`L`-Lipschitz operator `F`, and contains all extrapolated points `x̂_k` for `k ≤ K`. -/
theorem decPolyakSEG_uK_dist_le {F : E → E} {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {C : Set E} {L : ℝ≥0} {D : ℝ} {K : ℕ} (hF_lip : LipschitzWith L F) (hL : 0 < (L : ℝ))
    (hC_conv : Convex ℝ C) (hxStar_mem : xStar ∈ C) (hxStar : F xStar = 0)
    (hD : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ D)
    (hhat : ∀ k ≤ K, decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k) ∈ C)
    {z : E} (hz : z ∈ C) :
    let xBar := decPolyakSEGExtrapAvg G γ x₀ K
    let uK := xBar - (1 / (2 * (L : ℝ))) • F xBar
    ‖uK - z‖ ≤ (3 / 2 : ℝ) * D := by
  intro xBar uK
  have hxBar_mem : xBar ∈ C := decPolyakSEGExtrapAvg_mem_convex hC_conv hhat
  have hFxBar : ‖F xBar‖ ≤ (L : ℝ) * D := by
    have h1 : ‖F xBar - F xStar‖ ≤ (L : ℝ) * ‖xBar - xStar‖ := by
      simpa only [dist_eq_norm] using hF_lip.dist_le_mul xBar xStar
    rw [hxStar, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hD xBar hxBar_mem xStar hxStar_mem) L.coe_nonneg)
  have hu_bar : ‖uK - xBar‖ ≤ D / 2 := by
    rw [show uK - xBar = -((1 / (2 * (L : ℝ))) • F xBar) by simp only [uK]; abel, norm_neg,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hFxBar (show 0 ≤ 1 / (2 * (L : ℝ)) by positivity)
    linarith [show 1 / (2 * (L : ℝ)) * ((L : ℝ) * D) = D / 2 by field_simp [hL.ne']]
  linarith [show ‖uK - z‖ ≤ ‖uK - xBar‖ + ‖xBar - z‖ by
    simpa [sub_add_sub_cancel] using norm_add_le (uK - xBar) (xBar - z), hD xBar hxBar_mem z hz]

/-- Summed pathwise comparison bound for `DecPolyakSEG` evaluated at the test point
`u_K = xBar_K - (1 / (2 * L)) • F xBar_K` with radius `R = (3 / 2) * D`. -/
theorem decPolyakSEG_residual_summed {F : E → E} {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {C : Set E} {L : ℝ≥0} {A D : ℝ} {K : ℕ} (hF_lip : LipschitzWith L F)
    (hG_lip : ∀ k ≤ K, LipschitzWith L (G k)) (hL : 0 < (L : ℝ)) (hC_conv : Convex ℝ C)
    (hxStar_mem : xStar ∈ C) (hxStar : F xStar = 0) (hD : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ D)
    (hA0 : 0 ≤ A) (hA1 : A < 1) (hγ_nonneg : ∀ k ≤ K, 0 ≤ γ k)
    (hα_pos : ∀ k ≤ K, 0 < decPolyakSEGAlpha G γ x₀ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k))
    (hmem : ∀ k ≤ K, decPolyakSEGIter G γ x₀ k ∈ C ∧
      decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k) ∈ C) :
    let x := decPolyakSEGIter G γ x₀
    let xBar := decPolyakSEGExtrapAvg G γ x₀ K
    let uK := xBar - (1 / (2 * (L : ℝ))) • F xBar
    let R := (3 / 2 : ℝ) * D
    ∑ k ∈ Finset.range (K + 1),
        ⟪F (x k - γ k • G k (x k)), (x k - γ k • G k (x k)) - uK⟫_ℝ ≤
      R ^ 2 / (2 * decPolyakSEGAlpha G γ x₀ K) +
        ⟪∑ k ∈ Finset.range (K + 1), (G k (x k) - F (x k)), uK - x₀⟫_ℝ +
        ∑ k ∈ Finset.range (K + 1), ⟪G k (x k) - F (x k), x₀ - x k⟫_ℝ +
        (1 / (1 - A)) * ∑ k ∈ Finset.range (K + 1),
          γ k * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2) := by
  intro x xBar uK R
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hu_dist : ∀ z ∈ C, ‖uK - z‖ ≤ R := fun z hz ↦
    decPolyakSEG_uK_dist_le hF_lip hL hC_conv hxStar_mem hxStar hD (fun k hk ↦ (hmem k hk).2) hz
  have hstep : ∀ k ∈ Finset.range (K + 1),
      ⟪F (x k - γ k • G k (x k)), (x k - γ k • G k (x k)) - uK⟫_ℝ ≤
        (‖x k - uK‖ ^ 2 - ‖x (k + 1) - uK‖ ^ 2) / (2 * decPolyakSEGAlpha G γ x₀ k) +
          ⟪G k (x k) - F (x k), uK - x₀⟫_ℝ + ⟪G k (x k) - F (x k), x₀ - x k⟫_ℝ +
          (1 / (1 - A)) * (γ k * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2)) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := decPolyakSEG_one_step_comparison (u := uK) hF_lip (hG_lip k hkK) hA0 hA1
      (hγ_nonneg k hkK) (hα_pos k hkK) (hcrit k hkK)
    have hhat_bd : ‖uK - (x k - γ k • G k (x k))‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hu_dist _ (hmem k hkK).2) 2
    have hγA : 0 ≤ γ k / (1 - A) := div_nonneg (hγ_nonneg k hkK) h1mA.le
    have h2 : (γ k / (1 - A)) *
        (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * ‖uK - (x k - γ k • G k (x k))‖ ^ 2) ≤
        (1 / (1 - A)) * (γ k * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2)) := by
      rw [show (1 / (1 - A)) * (γ k * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2)) =
          (γ k / (1 - A)) * (‖G k (x k) - F (x k)‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2) by ring]
      gcongr
    linarith
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner] at hsum
  have htel := weighted_telescoping_bound (x := x) (u := uK) hα_pos
    (antitone_decPolyakSEGAlpha G γ x₀) fun k hk ↦ by
      rw [norm_sub_rev]; exact hu_dist _ (hmem k hk).1
  linarith

/-- Pathwise monotone lower bound relating the summed pairing `∑ ⟪F x̂_k, x̂_k - u_K⟫_ℝ` at
`u_K = xBar_K - (1 / (2 * L)) • F xBar_K` to the squared residual norm `‖F xBar_K‖ ^ 2`. -/
theorem decPolyakSEG_monotone_lower_bound {F : E → E} {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ : E}
    {L : ℝ≥0} {K : ℕ} (hMono : IsMonotoneOperator F) (hF_lip : LipschitzWith L F)
    (hL : 0 < (L : ℝ)) :
    let x := decPolyakSEGIter G γ x₀
    let xBar := decPolyakSEGExtrapAvg G γ x₀ K
    let uK := xBar - (1 / (2 * (L : ℝ))) • F xBar
    ((K + 1 : ℝ) / (4 * (L : ℝ))) * ‖F xBar‖ ^ 2 ≤
      ∑ k ∈ Finset.range (K + 1),
        ⟪F (x k - γ k • G k (x k)), (x k - γ k • G k (x k)) - uK⟫_ℝ := by
  intro x xBar uK
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  have hmono_sum : ∑ k ∈ Finset.range (K + 1), ⟪F uK, (x k - γ k • G k (x k)) - uK⟫_ℝ ≤
      ∑ k ∈ Finset.range (K + 1),
        ⟪F (x k - γ k • G k (x k)), (x k - γ k • G k (x k)) - uK⟫_ℝ :=
    Finset.sum_le_sum fun k _ ↦ by
      have hm := isMonotoneOperator_iff.mp hMono (x k - γ k • G k (x k)) uK
      rw [inner_sub_left] at hm; linarith
  have hsum_eq : ∑ k ∈ Finset.range (K + 1), ⟪F uK, (x k - γ k • G k (x k)) - uK⟫_ℝ =
      (K + 1 : ℝ) * ⟪F uK, xBar - uK⟫_ℝ := by
    rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hbar : ∑ k ∈ Finset.range (K + 1), (x k - γ k • G k (x k)) = (K + 1 : ℝ) • xBar := by
      simp only [xBar, x, decPolyakSEGExtrapAvg_def, smul_smul, mul_inv_cancel₀ hKpos.ne', one_smul]
    rw [hbar, show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring, ← smul_sub,
      real_inner_smul_right]
  have hpair : ‖F xBar‖ ^ 2 / (4 * (L : ℝ)) ≤ ⟪F uK, xBar - uK⟫_ℝ := by
    have hdiff : xBar - uK = (1 / (2 * (L : ℝ))) • F xBar := sub_sub_cancel xBar _
    rw [hdiff, real_inner_smul_right]
    have hid : ⟪F uK, F xBar⟫_ℝ = ‖F xBar‖ ^ 2 + ⟪F uK - F xBar, F xBar⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hlip : ‖F uK - F xBar‖ ≤ (L : ℝ) * (‖F xBar‖ / (2 * (L : ℝ))) := by
      have h1 : ‖F uK - F xBar‖ ≤ (L : ℝ) * ‖uK - xBar‖ := by
        simpa only [dist_eq_norm] using hF_lip.dist_le_mul uK xBar
      rwa [norm_sub_rev uK xBar, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
        ← div_eq_inv_mul] at h1
    have h1 := real_inner_le_norm (-(F uK - F xBar)) (F xBar)
    rw [inner_neg_left, norm_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right hlip (norm_nonneg (F xBar))
    have hcs : (1 / 2 : ℝ) * ‖F xBar‖ ^ 2 ≤ ⟪F uK, F xBar⟫_ℝ := by
      linarith [show (L : ℝ) * (‖F xBar‖ / (2 * (L : ℝ))) * ‖F xBar‖ =
        (1 / 2 : ℝ) * ‖F xBar‖ ^ 2 by field_simp [hL.ne']]
    linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 1 / (2 * (L : ℝ)) by positivity),
      show 1 / (2 * (L : ℝ)) * ((1 / 2 : ℝ) * ‖F xBar‖ ^ 2) = ‖F xBar‖ ^ 2 / (4 * (L : ℝ)) by ring]
  linarith [mul_le_mul_of_nonneg_left hpair hKpos.le,
    show (K + 1 : ℝ) * (‖F xBar‖ ^ 2 / (4 * (L : ℝ))) =
      ((K + 1 : ℝ) / (4 * (L : ℝ))) * ‖F xBar‖ ^ 2 by ring]

end PathwiseAnalysis

/-! ### 2. Finite-Range `MemLp` and Integrability on `miniBatchFiltration` -/

section FiniteRangeIntegrability

private lemma stronglyMeasurable_eval_finite_cont {Ω E ι : Type*} [NormedAddCommGroup E]
    {m : MeasurableSpace Ω} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : Ω → ι} (hS : Measurable[m] S) {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ g (S ω) (X ω)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hEq : (fun ω ↦ g (S ω) (X ω)) =
      ∑ s : ι, (S ⁻¹' ({s} : Set ι)).indicator (fun ω ↦ g s (X ω)) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (S ω)]
    · simp
    · intro s _ hs
      simp [Set.indicator_of_notMem (show ω ∉ S ⁻¹' ({s} : Set ι) by simp [Ne.symm hs])]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hEq]
  exact Finset.stronglyMeasurable_sum _ fun s _ ↦
    ((hg s).comp_stronglyMeasurable hX).indicator (hS (MeasurableSet.singleton s))

private lemma miniBatchFiltration_le_comap_prefix (n B k : ℕ) :
    miniBatchFiltration n B k ≤
      MeasurableSpace.comap (fun (ω : MiniBatchPath n B) (j : Fin k) ↦ ω j.1) ⊤ := by
  rw [miniBatchFiltration_def]
  refine iSup_le fun j ↦ ?_
  have hcomp : (fun ω : MiniBatchPath n B ↦ ω j.1) =
      (fun g : Fin k → Fin B → Fin n ↦ g ⟨j.1, j.2⟩) ∘
        (fun (ω : MiniBatchPath n B) (i : Fin k) ↦ ω i.1) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

private lemma eq_of_stronglyMeasurable_miniBatchFiltration {V : Type*} [NormedAddCommGroup V]
    {n B k : ℕ} {f : MiniBatchPath n B → V}
    (hf : StronglyMeasurable[miniBatchFiltration n B k] f)
    {ω₁ ω₂ : MiniBatchPath n B} (hpre : ∀ j : Fin k, ω₁ j.1 = ω₂ j.1) : f ω₁ = f ω₂ := by
  let π : MiniBatchPath n B → (Fin k → Fin B → Fin n) := fun ω j ↦ ω j.1
  have hf' : StronglyMeasurable[MeasurableSpace.comap π ⊤] f :=
    hf.mono (miniBatchFiltration_le_comap_prefix n B k)
  have hπ : π ω₁ = π ω₂ := funext hpre
  have happrox : ∀ m, hf'.approx m ω₁ = hf'.approx m ω₂ := fun m ↦ by
    obtain ⟨t, _, ht⟩ := @SimpleFunc.measurableSet_fiber _ _ (MeasurableSpace.comap π ⊤)
      (hf'.approx m) (hf'.approx m ω₁)
    have hmem1 : ω₁ ∈ π ⁻¹' t := by rw [ht]; rfl
    have hmem2 : ω₂ ∈ π ⁻¹' t := by change π ω₂ ∈ t; rw [← hπ]; exact hmem1
    rw [ht] at hmem2; exact hmem2.symm
  have ht2 := hf'.tendsto_approx ω₂
  simp_rw [← happrox] at ht2
  exact tendsto_nhds_unique (hf'.tendsto_approx ω₁) ht2

/-- Every function strongly measurable with respect to `miniBatchFiltration n B k` depends only on
the finite prefix `ω 0, ..., ω (k - 1)`, hence is bounded and lies in `L^p(miniBatchMeasure n B)`
for every `p : ℝ≥0∞`. -/
theorem memLp_of_stronglyMeasurable_miniBatchFiltration {V : Type*} [NormedAddCommGroup V]
    {n B k : ℕ} [NeZero n] (p : ℝ≥0∞) {f : MiniBatchPath n B → V}
    (hf : StronglyMeasurable[miniBatchFiltration n B k] f) :
    MemLp f p (miniBatchMeasure n B) := by
  classical
  let π : MiniBatchPath n B → (Fin k → Fin B → Fin n) := fun ω j ↦ ω j.1
  let φ : (Fin k → Fin B → Fin n) → V := fun y ↦ if h : ∃ ω, π ω = y then f h.choose else 0
  have hfactor : ∀ ω, f ω = φ (π ω) := fun ω ↦ by
    have hex : ∃ ω', π ω' = π ω := ⟨ω, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    exact eq_of_stronglyMeasurable_miniBatchFiltration hf
      (fun j ↦ (congrFun hex.choose_spec j).symm)
  exact MemLp.of_bound (hf.mono ((miniBatchFiltration n B).le k)).aestronglyMeasurable
    (∑ y : Fin k → Fin B → Fin n, ‖φ y‖) (Eventually.of_forall fun ω ↦ by
      rw [hfactor ω]
      exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (φ y)) (Finset.mem_univ (π ω)))

/-- Every function strongly measurable with respect to `miniBatchFiltration n B k` is integrable
with respect to `miniBatchMeasure n B`. -/
theorem integrable_of_stronglyMeasurable_miniBatchFiltration {V : Type*} [NormedAddCommGroup V]
    {n B k : ℕ} [NeZero n] {f : MiniBatchPath n B → V}
    (hf : StronglyMeasurable[miniBatchFiltration n B k] f) :
    Integrable f (miniBatchMeasure n B) :=
  memLp_one_iff_integrable.mp (memLp_of_stronglyMeasurable_miniBatchFiltration 1 hf)

end FiniteRangeIntegrability

/-! ### 3. Expected Residual Convergence of `DecPolyakSEG` -/

section DecPolyakSEGConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma antitone_and_le_div_sqrt_of_step {γ : ℕ → ℝ} {γInit : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_zero : γ 0 ≤ γInit)
    (hγ_step : ∀ k, γ (k + 1) ≤ (Real.sqrt (k + 1 : ℝ) / Real.sqrt (k + 2 : ℝ)) * γ k) :
    Antitone γ ∧ ∀ k, γ k ≤ γInit / Real.sqrt (k + 1 : ℝ) := by
  refine ⟨antitone_nat_of_succ_le fun k ↦ ?_, fun k ↦ ?_⟩
  · have hratio : Real.sqrt (k + 1 : ℝ) / Real.sqrt (k + 2 : ℝ) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt (by linarith))
    exact (hγ_step k).trans (by nlinarith [hγ_pos k])
  · induction k with
    | zero => simpa using hγ_zero
    | succ k ih =>
        have h1 : (0 : ℝ) < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have h2 : (0 : ℝ) < Real.sqrt (k + 2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hsimp : (Real.sqrt (k + 1 : ℝ) / Real.sqrt (k + 2 : ℝ)) *
            (γInit / Real.sqrt (k + 1 : ℝ)) = γInit / Real.sqrt (k + 2 : ℝ) := by
          field_simp [h1.ne', h2.ne']
        rw [show ((k + 1 : ℕ) + 1 : ℝ) = (k : ℝ) + 2 by push_cast; ring]
        exact (hγ_step k).trans (hsimp ▸ mul_le_mul_of_nonneg_left ih (div_nonneg h1.le h2.le))

private lemma stronglyMeasurable_sum_range_filt {Ω V : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup V] (ℱ : Filtration ℕ m₀) {f : ℕ → Ω → V} {K : ℕ}
    (hf : ∀ k, StronglyMeasurable[ℱ (k + 1)] (f k)) :
    StronglyMeasurable[ℱ (K + 1)] (fun ω ↦ ∑ k ∈ Finset.range (K + 1), f k ω) := by
  have hsum : (fun ω ↦ ∑ k ∈ Finset.range (K + 1), f k ω) = ∑ k ∈ Finset.range (K + 1), f k :=
    funext fun ω ↦ by simp [Finset.sum_apply]
  rw [hsum]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hf k).mono (ℱ.mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))

private lemma miniBatch_noise_variance_le {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {L : ℝ≥0} (hLip : ∀ i, LipschitzWith L (F i))
    {xStar y : E} {D : ℝ} (hy : ‖y - xStar‖ ≤ D) :
    ∫ s, ‖miniBatchOp F s y - finiteSumOp F y‖ ^ 2 ∂(miniBatchLaw n B) ≤
      2 * (L : ℝ) ^ 2 * D ^ 2 + 2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B) := by
  let μ := miniBatchLaw n B
  have hmean : ∫ s, ⟪miniBatchOp F s y, finiteSumOp F y⟫_ℝ ∂μ = ‖finiteSumOp F y‖ ^ 2 := by
    have h1 : ∫ s, ⟪miniBatchOp F s y, finiteSumOp F y⟫_ℝ ∂μ =
        ∑ s : Fin B → Fin n, μ.real {s} • ⟪miniBatchOp F s y, finiteSumOp F y⟫_ℝ :=
      integral_fintype Integrable.of_finite
    have h2 : ∫ s, miniBatchOp F s y ∂μ =
        ∑ s : Fin B → Fin n, μ.real {s} • miniBatchOp F s y :=
      integral_fintype Integrable.of_finite
    rw [h1]; simp_rw [smul_eq_mul, ← real_inner_smul_left, ← sum_inner]
    rw [← h2, integral_miniBatchOp_miniBatchLaw, real_inner_self_eq_norm_sq]
  have hvar : ∫ s, ‖miniBatchOp F s y - finiteSumOp F y‖ ^ 2 ∂μ =
      (∫ s, ‖miniBatchOp F s y‖ ^ 2 ∂μ) - ‖finiteSumOp F y‖ ^ 2 := by
    have hexp : (fun s : Fin B → Fin n ↦ ‖miniBatchOp F s y - finiteSumOp F y‖ ^ 2) =
        fun s ↦ (‖miniBatchOp F s y‖ ^ 2 - 2 * ⟪miniBatchOp F s y, finiteSumOp F y⟫_ℝ) +
          ‖finiteSumOp F y‖ ^ 2 := funext fun s ↦ by rw [norm_sub_sq_real]
    rw [hexp, integral_add (Integrable.of_finite (μ := μ)) (integrable_const _),
      integral_sub (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)),
      integral_const_mul, hmean, integral_const]
    simp only [probReal_univ, one_smul]; ring
  have hpoint : ∀ s : Fin B → Fin n,
      ‖miniBatchOp F s y‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * D ^ 2 + 2 * ‖miniBatchOp F s xStar‖ ^ 2 := by
    intro s
    have htri : ‖miniBatchOp F s y‖ ≤
        ‖miniBatchOp F s y - miniBatchOp F s xStar‖ + ‖miniBatchOp F s xStar‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (miniBatchOp F s y - miniBatchOp F s xStar) (miniBatchOp F s xStar)
    have hlip : ‖miniBatchOp F s y - miniBatchOp F s xStar‖ ≤ (L : ℝ) * D :=
      (by simpa only [dist_eq_norm] using (lipschitzWith_miniBatchOp s hLip).dist_le_mul y xStar :
        ‖miniBatchOp F s y - miniBatchOp F s xStar‖ ≤ (L : ℝ) * ‖y - xStar‖).trans
        (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
    have hsq : ‖miniBatchOp F s y‖ ^ 2 ≤ ((L : ℝ) * D + ‖miniBatchOp F s xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    nlinarith [sq_nonneg ((L : ℝ) * D - ‖miniBatchOp F s xStar‖)]
  have hint := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)) hpoint
  rw [integral_add (integrable_const _) (Integrable.of_finite (μ := μ)), integral_const,
    integral_const_mul] at hint
  simp only [probReal_univ, one_smul] at hint
  linarith [sq_nonneg ‖finiteSumOp F y‖]

private lemma condExp_miniBatch_noise_eq_zero {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} (hF : ∀ i, Continuous (F i)) {X : MiniBatchPath n B → E} {k : ℕ}
    (hX : StronglyMeasurable[miniBatchFiltration n B k] X) :
    (miniBatchMeasure n B)[fun ω ↦ miniBatchOp F (ω k) (X ω) - finiteSumOp F (X ω) |
      miniBatchFiltration n B k] =ᵐ[miniBatchMeasure n B] 0 := by
  have hg_meas : ∀ s : Fin B → Fin n, StronglyMeasurable[miniBatchFiltration n B k]
      (fun ω ↦ miniBatchOp F s (X ω) - finiteSumOp F (X ω)) := fun s ↦
    ((continuous_miniBatchOp s hF).sub (continuous_finiteSumOp hF)).comp_stronglyMeasurable hX
  have hce := condExp_comp_indep_finite
    (g := fun (s : Fin B → Fin n) (y : E) ↦ miniBatchOp F s y - finiteSumOp F y) (X := X)
    ((miniBatchFiltration n B).le k) (measurable_pi_apply k)
    (indep_eval_miniBatchFiltration n B k) hg_meas
    (fun s ↦ integrable_of_stronglyMeasurable_miniBatchFiltration (hg_meas s))
  rw [map_eval_miniBatchMeasure] at hce
  filter_upwards [hce] with ω hω
  rw [hω, integral_sub Integrable.of_finite (integrable_const _),
    integral_miniBatchOp_miniBatchLaw, integral_const]
  simp [probReal_univ]

private lemma integral_miniBatch_noise_sq_le {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {L : ℝ≥0} (hLip : ∀ i, LipschitzWith L (F i))
    {xStar : E} {D : ℝ} {X : MiniBatchPath n B → E} {k : ℕ}
    (hX : StronglyMeasurable[miniBatchFiltration n B k] X)
    (hX_bd : ∀ᵐ ω ∂(miniBatchMeasure n B), ‖X ω - xStar‖ ≤ D) :
    ∫ ω, ‖miniBatchOp F (ω k) (X ω) - finiteSumOp F (X ω)‖ ^ 2 ∂(miniBatchMeasure n B) ≤
      2 * (L : ℝ) ^ 2 * D ^ 2 + 2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B) := by
  have hF_cont : ∀ i, Continuous (F i) := fun i ↦ (hLip i).continuous
  have hg_meas : ∀ s : Fin B → Fin n, StronglyMeasurable[miniBatchFiltration n B k]
      (fun ω ↦ ‖miniBatchOp F s (X ω) - finiteSumOp F (X ω)‖ ^ 2) := fun s ↦
    (((continuous_miniBatchOp s hF_cont).sub
      (continuous_finiteSumOp hF_cont)).comp_stronglyMeasurable hX).norm.pow 2
  have hce := condExp_comp_indep_finite
    (g := fun (s : Fin B → Fin n) (y : E) ↦ ‖miniBatchOp F s y - finiteSumOp F y‖ ^ 2) (X := X)
    ((miniBatchFiltration n B).le k) (measurable_pi_apply k)
    (indep_eval_miniBatchFiltration n B k) hg_meas
    (fun s ↦ integrable_of_stronglyMeasurable_miniBatchFiltration (hg_meas s))
  rw [map_eval_miniBatchMeasure] at hce
  have hint := integral_mono_ae integrable_condExp (integrable_const _) (by
    filter_upwards [hce, hX_bd] with ω hω hbd; rw [hω]; exact miniBatch_noise_variance_le hLip hbd)
  rw [integral_condExp ((miniBatchFiltration n B).le k), integral_const] at hint
  simpa [probReal_univ] using hint

private lemma decPolyakSEG_expectation_terms {n B : ℕ} [NeZero n]
    {x Z : ℕ → MiniBatchPath n B → E} {uK : MiniBatchPath n B → E}
    {γ : ℕ → MiniBatchPath n B → ℝ} {x₀ : E} {σ R γInit : ℝ} (Lval : ℝ) {K : ℕ}
    (hσ_nonneg : 0 ≤ σ) (hR_nonneg : 0 ≤ R) (hγInit : 0 < γInit)
    (hx_meas : ∀ k, StronglyMeasurable[miniBatchFiltration n B k] (x k))
    (hZ_meas : ∀ k, StronglyMeasurable[miniBatchFiltration n B (k + 1)] (Z k))
    (huK_meas : StronglyMeasurable[miniBatchFiltration n B (K + 1)] uK)
    (hγ_meas : ∀ k, StronglyMeasurable[miniBatchFiltration n B (k + 1)] (γ k))
    (hZ_ce : ∀ k,
      (miniBatchMeasure n B)[Z k | miniBatchFiltration n B k] =ᵐ[miniBatchMeasure n B] 0)
    (hZ_var : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂(miniBatchMeasure n B) ≤ σ ^ 2)
    (hu0_ae : ∀ᵐ ω ∂(miniBatchMeasure n B), ‖uK ω - x₀‖ ≤ R)
    (hγ_le_ae : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k, γ k ω ≤ γInit / Real.sqrt (k + 1 : ℝ)) :
    (∫ ω, ⟪∑ k ∈ Finset.range (K + 1), Z k ω, uK ω - x₀⟫_ℝ ∂(miniBatchMeasure n B) ≤
      σ * R * Real.sqrt (K + 1 : ℝ)) ∧
    (∫ ω, ∑ k ∈ Finset.range (K + 1), ⟪Z k ω, x₀ - x k ω⟫_ℝ ∂(miniBatchMeasure n B) = 0) ∧
    (∫ ω, ∑ k ∈ Finset.range (K + 1),
        γ k ω * (‖Z k ω‖ ^ 2 + 4 * Lval ^ 2 * R ^ 2) ∂(miniBatchMeasure n B) ≤
      2 * γInit * (σ ^ 2 + 4 * Lval ^ 2 * R ^ 2) * Real.sqrt (K + 1 : ℝ)) := by
  let P := miniBatchMeasure n B
  let ℱ := miniBatchFiltration n B
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  have hsumZ_meas := stronglyMeasurable_sum_range_filt ℱ (K := K) hZ_meas
  have hZsq_int : ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P := fun k ↦
    integrable_of_stronglyMeasurable_miniBatchFiltration
      (show StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ‖Z k ω‖ ^ 2) from (hZ_meas k).norm.pow 2)
  refine ⟨?_, ?_, ?_⟩
  · have hpyth : ∫ ω, ‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2 ∂P ≤ (K + 1 : ℝ) * σ ^ 2 := by
      rw [integral_norm_sum_sq_eq_sum ℱ Z K (fun k _ ↦ hZ_meas k)
        (fun k _ ↦ memLp_of_stronglyMeasurable_miniBatchFiltration 2 (hZ_meas k))
        (fun k _ ↦ hZ_ce k)]
      exact (Finset.sum_le_sum fun k _ ↦ hZ_var k).trans (by simp)
    have hint_ip : Integrable (fun ω ↦ ⟪∑ k ∈ Finset.range (K + 1), Z k ω, uK ω - x₀⟫_ℝ) P :=
      integrable_of_stronglyMeasurable_miniBatchFiltration
        (hsumZ_meas.inner (huK_meas.sub (stronglyMeasurable_const (b := x₀))))
    have h1 := integral_mono_ae hint_ip
      ((integrable_of_stronglyMeasurable_miniBatchFiltration hsumZ_meas.norm).const_mul R)
      (hu0_ae.mono fun ω hu0 ↦ by
        have hcs := real_inner_le_norm (∑ k ∈ Finset.range (K + 1), Z k ω) (uK ω - x₀)
        linarith [mul_le_mul_of_nonneg_left hu0 (norm_nonneg (∑ k ∈ Finset.range (K + 1), Z k ω))])
    rw [integral_const_mul] at h1
    have h2 := integral_norm_le_sqrt_integral_norm_sq
      (memLp_of_stronglyMeasurable_miniBatchFiltration 2 hsumZ_meas)
    have h3 : Real.sqrt (∫ ω, ‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2 ∂P) ≤
        σ * Real.sqrt (K + 1 : ℝ) := by
      calc Real.sqrt (∫ ω, ‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2 ∂P)
          ≤ Real.sqrt ((K + 1 : ℝ) * σ ^ 2) := Real.sqrt_le_sqrt hpyth
        _ = σ * Real.sqrt (K + 1 : ℝ) := by
            rw [Real.sqrt_mul hKpos.le, Real.sqrt_sq hσ_nonneg]; ring
    linarith [mul_le_mul_of_nonneg_left (h2.trans h3) hR_nonneg]
  · rw [integral_finsetSum _ fun k _ ↦ integrable_of_stronglyMeasurable_miniBatchFiltration
      ((hZ_meas k).inner
        (stronglyMeasurable_const.sub ((hx_meas k).mono (ℱ.mono (Nat.le_succ k)))))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show (fun ω ↦ ⟪Z k ω, x₀ - x k ω⟫_ℝ) = fun ω ↦ ⟪x₀ - x k ω, Z k ω⟫_ℝ from
      funext fun ω ↦ real_inner_comm _ _]
    exact integral_inner_eq_zero_of_condExp_zero (ℱ.le k) (stronglyMeasurable_const.sub (hx_meas k))
      (memLp_of_stronglyMeasurable_miniBatchFiltration 2 (stronglyMeasurable_const.sub (hx_meas k)))
      (memLp_of_stronglyMeasurable_miniBatchFiltration 2 (hZ_meas k)) (hZ_ce k)
  · have hL_int : ∀ k : ℕ, Integrable
        (fun ω ↦ γ k ω * (‖Z k ω‖ ^ 2 + 4 * Lval ^ 2 * R ^ 2)) P := fun k ↦
      integrable_of_stronglyMeasurable_miniBatchFiltration
        (show StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ γ k ω * (‖Z k ω‖ ^ 2 + 4 * Lval ^ 2 * R ^ 2))
          from (hγ_meas k).mul (((hZ_meas k).norm.pow 2).add stronglyMeasurable_const))
    have hR_int : ∀ k : ℕ, Integrable
        (fun ω ↦ (γInit / Real.sqrt (k + 1 : ℝ)) * (‖Z k ω‖ ^ 2 + 4 * Lval ^ 2 * R ^ 2)) P :=
      fun k ↦ ((hZsq_int k).add (integrable_const _)).const_mul _
    have h1 := integral_mono_ae (integrable_finsetSum (Finset.range (K + 1)) fun k _ ↦ hL_int k)
      (integrable_finsetSum (Finset.range (K + 1)) fun k _ ↦ hR_int k) (hγ_le_ae.mono fun ω hγ_le ↦
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hγ_le k) (by positivity))
    rw [integral_finsetSum (Finset.range (K + 1)) fun k _ ↦ hR_int k] at h1
    have hterm : ∀ k ∈ Finset.range (K + 1),
        ∫ ω, (γInit / Real.sqrt (k + 1 : ℝ)) * (‖Z k ω‖ ^ 2 + 4 * Lval ^ 2 * R ^ 2) ∂P ≤
          (γInit * (σ ^ 2 + 4 * Lval ^ 2 * R ^ 2)) * (1 / Real.sqrt (k + 1 : ℝ)) := fun k _ ↦ by
      rw [integral_const_mul, integral_add (hZsq_int k) (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul]
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_left (hZ_var k) (4 * Lval ^ 2 * R ^ 2))
        (div_nonneg hγInit.le (Real.sqrt_nonneg (k + 1 : ℝ)))
      linarith [show (γInit / Real.sqrt (k + 1 : ℝ)) * (σ ^ 2 + 4 * Lval ^ 2 * R ^ 2) =
        γInit * (σ ^ 2 + 4 * Lval ^ 2 * R ^ 2) * (1 / Real.sqrt (k + 1 : ℝ)) by ring]
    have h2 : ∑ k ∈ Finset.range (K + 1),
        ∫ ω, (γInit / Real.sqrt (k + 1 : ℝ)) * (‖Z k ω‖ ^ 2 + 4 * Lval ^ 2 * R ^ 2) ∂P ≤
        (γInit * (σ ^ 2 + 4 * Lval ^ 2 * R ^ 2)) * (2 * Real.sqrt (K + 1 : ℝ)) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le K) (by positivity)
    linarith

/-- Expected squared-residual convergence bound for `DecPolyakSEG` on monotone finite-sum
root-finding problems under compact convex localization, componentwise $L$-Lipschitzness,
decreasing extrapolation step-sizes $\gamma_k \le \frac{\sqrt{k}}{\sqrt{k+1}} \gamma_{k-1}$ with
$\gamma_0 \le \gamma_{-1}$, and the stochastic critical condition with $A \in (0, 1)$. -/
theorem decPolyakSEG_monotone_residual_bound {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {L : ℝ≥0} (hLip : ∀ i, LipschitzWith L (F i))
    (hMono : IsMonotoneOperator (finiteSumOp F))
    {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {xStar x₀ : E} (hxStar_mem : xStar ∈ C) (hxStar : finiteSumOp F xStar = 0)
    {A γInit : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hγInit : 0 < γInit)
    {γ : ℕ → MiniBatchPath n B → ℝ}
    (hγ_meas : ∀ k, StronglyMeasurable[miniBatchFiltration n B (k + 1)] (γ k))
    (hγ_pos : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k, 0 < γ k ω)
    (hγ_zero : ∀ᵐ ω ∂(miniBatchMeasure n B), γ 0 ω ≤ γInit)
    (hγ_step : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      γ (k + 1) ω ≤ (Real.sqrt (k + 1 : ℝ) / Real.sqrt (k + 2 : ℝ)) * γ k ω)
    (hcrit : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      SatisfiesCriticalCond (miniBatchOp F (ω k)) A (γ k ω)
        (decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k))
    (hbounded : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      let x := decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k
      x ∈ C ∧ x - γ k ω • miniBatchOp F (ω k) x ∈ C)
    (K : ℕ) :
    let D := Metric.diam C
    let σ := Real.sqrt (2 * (L : ℝ) ^ 2 * D ^ 2 +
      2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B))
    ∫ ω, ‖finiteSumOp F
        (decPolyakSEGExtrapAvg (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K)‖ ^ 2
      ∂(miniBatchMeasure n B) ≤
      4 * (L : ℝ) *
        ((1 / (K + 1 : ℝ)) *
            ∫ ω, 9 * D ^ 2 /
              (8 * decPolyakSEGAlpha (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K)
              ∂(miniBatchMeasure n B) +
          3 * σ * D / (2 * Real.sqrt (K + 1 : ℝ)) +
          (2 * γInit / ((1 - A) * Real.sqrt (K + 1 : ℝ))) *
            (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) := by
  intro D σ
  by_cases hL0 : L = 0
  · subst hL0
    have hFzero : ∀ y : E, finiteSumOp F y = 0 := fun y ↦ by
      have h1 := (lipschitzWith_finiteSumOp hLip).dist_le_mul y xStar
      rw [NNReal.coe_zero, zero_mul, dist_le_zero] at h1; rw [h1, hxStar]
    simp_rw [hFzero]; simp
  have hL : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  have hsqrtK : (0 : ℝ) < Real.sqrt (K + 1 : ℝ) := Real.sqrt_pos.mpr hKpos
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hF_cont : ∀ i, Continuous (F i) := fun i ↦ (hLip i).continuous
  have hF_lip : LipschitzWith L (finiteSumOp F) := lipschitzWith_finiteSumOp hLip
  have hD_bd : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ D := fun y hy z hz ↦ by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hC_comp.isBounded hy hz
  let P := miniBatchMeasure n B
  let ℱ := miniBatchFiltration n B
  let x (k : ℕ) (ω : MiniBatchPath n B) : E :=
    decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k
  let xhat (k : ℕ) (ω : MiniBatchPath n B) : E := x k ω - γ k ω • miniBatchOp F (ω k) (x k ω)
  let α (k : ℕ) (ω : MiniBatchPath n B) : ℝ :=
    decPolyakSEGAlpha (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k
  let xBar (ω : MiniBatchPath n B) : E :=
    decPolyakSEGExtrapAvg (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K
  let uK (ω : MiniBatchPath n B) : E := xBar ω - (1 / (2 * (L : ℝ))) • finiteSumOp F (xBar ω)
  let Z (k : ℕ) (ω : MiniBatchPath n B) : E := miniBatchOp F (ω k) (x k ω) - finiteSumOp F (x k ω)
  let R : ℝ := (3 / 2 : ℝ) * D
  have hσ_sq : σ ^ 2 = 2 * (L : ℝ) ^ 2 * D ^ 2 +
      2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B) :=
    Real.sq_sqrt (add_nonneg (by positivity)
      (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k) := fun k ↦
    stronglyMeasurable_decPolyakSEGIter ℱ (fun s ↦ continuous_miniBatchOp s hF_cont)
      (measurable_eval_miniBatchFiltration_succ n B) hγ_meas x₀ k
  have hα_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (α k) := fun k ↦
    stronglyMeasurable_decPolyakSEGAlpha ℱ (fun s ↦ continuous_miniBatchOp s hF_cont)
      (measurable_eval_miniBatchFiltration_succ n B) hγ_meas x₀ k
  have hZ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k) := fun k ↦
    (stronglyMeasurable_eval_finite_cont (fun s ↦ continuous_miniBatchOp s hF_cont)
        (measurable_eval_miniBatchFiltration_succ n B k)
        ((hx_meas k).mono (ℱ.mono (Nat.le_succ k)))).sub
      ((continuous_finiteSumOp hF_cont).comp_stronglyMeasurable
        ((hx_meas k).mono (ℱ.mono (Nat.le_succ k))))
  have hxBar_meas : StronglyMeasurable[ℱ (K + 1)] xBar := by
    rw [show xBar = fun ω ↦ ((K + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (K + 1), xhat k ω from
      funext fun ω ↦ decPolyakSEGExtrapAvg_def _ _ _ _]
    exact stronglyMeasurable_const.smul (stronglyMeasurable_sum_range_filt ℱ fun k ↦
      ((hx_meas k).mono (ℱ.mono (Nat.le_succ k))).sub ((hγ_meas k).smul
        (stronglyMeasurable_eval_finite_cont (fun s ↦ continuous_miniBatchOp s hF_cont)
          (measurable_eval_miniBatchFiltration_succ n B k)
          ((hx_meas k).mono (ℱ.mono (Nat.le_succ k))))))
  have huK_meas : StronglyMeasurable[ℱ (K + 1)] uK :=
    hxBar_meas.sub (stronglyMeasurable_const.smul
      ((continuous_finiteSumOp hF_cont).comp_stronglyMeasurable hxBar_meas))
  obtain ⟨hmart, hcross, hnoise_sum⟩ := decPolyakSEG_expectation_terms (L : ℝ)
    (Real.sqrt_nonneg _) (mul_nonneg (by positivity) Metric.diam_nonneg) hγInit
    hx_meas hZ_meas huK_meas hγ_meas
    (fun k ↦ condExp_miniBatch_noise_eq_zero hF_cont (hx_meas k))
    (fun k ↦ by
      rw [hσ_sq]
      exact integral_miniBatch_noise_sq_le hLip (hx_meas k)
        (hbounded.mono fun ω hω ↦ hD_bd _ (hω k).1 xStar hxStar_mem))
    (hbounded.mono fun ω hω ↦ decPolyakSEG_uK_dist_le hF_lip hL hC_conv hxStar_mem hxStar hD_bd
      (fun k _ ↦ (hω k).2) (by simpa [x] using (hω 0).1))
    (by
      filter_upwards [hγ_pos, hγ_zero, hγ_step] with ω hpos hzero hstep
      exact (antitone_and_le_div_sqrt_of_step hpos hzero hstep).2)
  let t1 (ω : MiniBatchPath n B) : ℝ := R ^ 2 / (2 * α K ω)
  let t2 (ω : MiniBatchPath n B) : ℝ := ⟪∑ k ∈ Finset.range (K + 1), Z k ω, uK ω - x₀⟫_ℝ
  let t3 (ω : MiniBatchPath n B) : ℝ := ∑ k ∈ Finset.range (K + 1), ⟪Z k ω, x₀ - x k ω⟫_ℝ
  let t4 (ω : MiniBatchPath n B) : ℝ :=
    (1 / (1 - A)) * ∑ k ∈ Finset.range (K + 1), γ k ω * (‖Z k ω‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2)
  have hpath_ae : (fun ω ↦ ((K + 1 : ℝ) / (4 * (L : ℝ))) * ‖finiteSumOp F (xBar ω)‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ t1 ω + t2 ω + t3 ω + t4 ω := by
    filter_upwards [hγ_pos, hγ_zero, hγ_step, hcrit, hbounded] with ω hpos hzero hstep hcr hbd
    have hanti := (antitone_and_le_div_sqrt_of_step hpos hzero hstep).1
    have hα_pos : ∀ k ≤ K, 0 < α k ω := fun k _ ↦
      lt_of_lt_of_le (div_pos (hpos k) (by linarith))
        (decPolyakSEGAlpha_bounds_of_criticalCond hA0.le hA1 (fun j ↦ (hpos j).le) hanti
          (k := k) (fun j _ ↦ hcr j)).1
    exact (decPolyakSEG_monotone_lower_bound (G := fun j ↦ miniBatchOp F (ω j))
      (γ := fun j ↦ γ j ω) (x₀ := x₀) (K := K) hMono hF_lip hL).trans
      (decPolyakSEG_residual_summed hF_lip (fun k _ ↦ lipschitzWith_miniBatchOp (ω k) hLip) hL
        hC_conv hxStar_mem hxStar hD_bd hA0.le hA1 (fun k _ ↦ (hpos k).le) hα_pos
        (fun k _ ↦ hcr k) (fun k _ ↦ hbd k))
  have hint_lhs : Integrable (fun ω ↦ ((K + 1 : ℝ) / (4 * (L : ℝ))) *
      ‖finiteSumOp F (xBar ω)‖ ^ 2) P :=
    (integrable_of_stronglyMeasurable_miniBatchFiltration
      (((continuous_finiteSumOp hF_cont).comp_stronglyMeasurable hxBar_meas).norm.pow 2)).const_mul
      _
  have hint_t1 : Integrable t1 P := integrable_of_stronglyMeasurable_miniBatchFiltration
    (stronglyMeasurable_const.div (stronglyMeasurable_const.mul (hα_meas K)))
  have hint_t2 : Integrable t2 P := integrable_of_stronglyMeasurable_miniBatchFiltration
    ((stronglyMeasurable_sum_range_filt ℱ (K := K) hZ_meas).inner
      (huK_meas.sub stronglyMeasurable_const))
  have hint_t3 : Integrable t3 P := integrable_finsetSum _ fun k _ ↦
    integrable_of_stronglyMeasurable_miniBatchFiltration
      ((hZ_meas k).inner (stronglyMeasurable_const.sub ((hx_meas k).mono (ℱ.mono (Nat.le_succ k)))))
  have hint_t4 : Integrable t4 P := (integrable_finsetSum _ fun k _ ↦
    integrable_of_stronglyMeasurable_miniBatchFiltration
      ((hγ_meas k).mul (((hZ_meas k).norm.pow 2).add stronglyMeasurable_const))).const_mul _
  have hint_12 : Integrable (fun ω ↦ t1 ω + t2 ω) P := hint_t1.add hint_t2
  have hint_123 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω) P := hint_12.add hint_t3
  have hint_1234 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω + t4 ω) P := hint_123.add hint_t4
  have hmain := integral_mono_ae hint_lhs hint_1234 hpath_ae
  rw [integral_const_mul, integral_add hint_123 hint_t4, integral_add hint_12 hint_t3,
    integral_add hint_t1 hint_t2] at hmain
  have ht4_eq : ∫ ω, t4 ω ∂P = (1 / (1 - A)) * ∫ ω, ∑ k ∈ Finset.range (K + 1),
      γ k ω * (‖Z k ω‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2) ∂P := integral_const_mul _ _
  rw [ht4_eq, hcross, add_zero] at hmain
  have hmain2 : ((K + 1 : ℝ) / (4 * (L : ℝ))) * ∫ ω, ‖finiteSumOp F (xBar ω)‖ ^ 2 ∂P ≤
      (∫ ω, R ^ 2 / (2 * α K ω) ∂P) + σ * R * Real.sqrt (K + 1 : ℝ) +
        (1 / (1 - A)) * (2 * γInit * (σ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2) * Real.sqrt (K + 1 : ℝ)) :=
    hmain.trans (add_le_add (add_le_add_right hmart _)
      (mul_le_mul_of_nonneg_left hnoise_sum (by positivity)))
  have hscale := mul_le_mul_of_nonneg_left hmain2 (show 0 ≤ 4 * (L : ℝ) / (K + 1 : ℝ) by positivity)
  have hlhs_eq : 4 * (L : ℝ) / (K + 1 : ℝ) *
      (((K + 1 : ℝ) / (4 * (L : ℝ))) * ∫ ω, ‖finiteSumOp F (xBar ω)‖ ^ 2 ∂P) =
      ∫ ω, ‖finiteSumOp F (xBar ω)‖ ^ 2 ∂P := by field_simp [hL.ne', hKpos.ne']
  have hα_eq : (fun ω ↦ R ^ 2 / (2 * α K ω)) = fun ω ↦ 9 * D ^ 2 / (8 * α K ω) :=
    funext fun ω ↦ by simp only [R]; ring
  have hrhs_eq : 4 * (L : ℝ) / (K + 1 : ℝ) *
      ((∫ ω, 9 * D ^ 2 / (8 * α K ω) ∂P) + σ * R * Real.sqrt (K + 1 : ℝ) +
        (1 / (1 - A)) * (2 * γInit * (σ ^ 2 + 4 * (L : ℝ) ^ 2 * R ^ 2) * Real.sqrt (K + 1 : ℝ))) =
      4 * (L : ℝ) *
        ((1 / (K + 1 : ℝ)) * (∫ ω, 9 * D ^ 2 / (8 * α K ω) ∂P) +
          3 * σ * D / (2 * Real.sqrt (K + 1 : ℝ)) +
          (2 * γInit / ((1 - A) * Real.sqrt (K + 1 : ℝ))) *
            (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) := by
    set sK := Real.sqrt (K + 1 : ℝ)
    have hK_sq : (K + 1 : ℝ) = sK ^ 2 := (Real.sq_sqrt hKpos.le).symm
    simp only [R]; rw [hK_sq]; field_simp [hsqrtK.ne', h1mA.ne']; ring
  rw [hlhs_eq, hα_eq, hrhs_eq] at hscale
  exact hscale

end DecPolyakSEGConvergence

/-! ### 4. `DecPolyakSEG-LS` Backtracking Line-Search -/

section DecPolyakSEGLS

/-- The shifted square-root normalization sequence `c 0 = 1`, `c (k + 1) = √(k + 1)` encoding
$c_{-1} = 1$ and $c_k = \sqrt{k+1}$ ($k \ge 0$) in `DecPolyakSEG-LS`. -/
noncomputable def decPolyakSEGSqrtSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.sqrt (k + 1 : ℝ)

@[simp, grind =]
theorem decPolyakSEGSqrtSeq_zero : decPolyakSEGSqrtSeq 0 = 1 := rfl

@[simp, grind =]
theorem decPolyakSEGSqrtSeq_succ (k : ℕ) : decPolyakSEGSqrtSeq (k + 1) = Real.sqrt (k + 1 : ℝ) :=
  rfl

/-- Every entry of `decPolyakSEGSqrtSeq` is strictly positive. -/
theorem decPolyakSEGSqrtSeq_pos (k : ℕ) : 0 < decPolyakSEGSqrtSeq k := by
  cases k with
  | zero => norm_num [decPolyakSEGSqrtSeq]
  | succ k => exact Real.sqrt_pos.mpr (by positivity)

section LineSearchDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `L`-Lipschitz operator `G` satisfies the stochastic critical condition
`SatisfiesCriticalCond G A γ x` whenever `0 ≤ γ` and `(L : ℝ) * γ ≤ A`. -/
private lemma satisfiesCriticalCond_of_lipschitzWith {G : E → E} {L : ℝ≥0} {A γ : ℝ} {x : E}
    (hLip : LipschitzWith L G) (hγ : 0 ≤ γ) (hLγ : (L : ℝ) * γ ≤ A) :
    SatisfiesCriticalCond G A γ x := by
  rw [satisfiesCriticalCond_iff]
  have h1 : ‖G (x - γ • G x) - G x‖ ≤ (L : ℝ) * ‖(x - γ • G x) - x‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul (x - γ • G x) x
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ, ← mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hLγ (norm_nonneg _))

/-- Number of geometric backtracking reductions `m : ℕ` performed by `DecPolyakSEG-LS` starting
from trial step-size `γTilde` with shrinkage factor `β`, returning `0` if non-terminating. -/
noncomputable def decPolyakSEGLSBacktracks (G : E → E) (A β γTilde : ℝ) (x : E) : ℕ :=
  have := Classical.propDecidable (∃ m : ℕ, SatisfiesCriticalCond G A (γTilde / β ^ m) x)
  if h : ∃ m : ℕ, SatisfiesCriticalCond G A (γTilde / β ^ m) x then
    have := fun m ↦ Classical.propDecidable (SatisfiesCriticalCond G A (γTilde / β ^ m) x)
    Nat.find h
  else 0

theorem decPolyakSEGLSBacktracks_def (G : E → E) (A β γTilde : ℝ) (x : E) :
    decPolyakSEGLSBacktracks G A β γTilde x =
      have := Classical.propDecidable (∃ m : ℕ, SatisfiesCriticalCond G A (γTilde / β ^ m) x)
      if h : ∃ m : ℕ, SatisfiesCriticalCond G A (γTilde / β ^ m) x then
        have := fun m ↦ Classical.propDecidable (SatisfiesCriticalCond G A (γTilde / β ^ m) x)
        Nat.find h
      else 0 := rfl

/-- Single backtracking line-search step-size `γTilde / β ^ m` returned by `DecPolyakSEG-LS`. -/
noncomputable def decPolyakSEGLSStepGamma (G : E → E) (A β γTilde : ℝ) (x : E) : ℝ :=
  γTilde / β ^ decPolyakSEGLSBacktracks G A β γTilde x

theorem decPolyakSEGLSStepGamma_def (G : E → E) (A β γTilde : ℝ) (x : E) :
    decPolyakSEGLSStepGamma G A β γTilde x =
      γTilde / β ^ decPolyakSEGLSBacktracks G A β γTilde x := rfl

/-- Termination and minimality of `decPolyakSEGLSBacktracks` for an `L`-Lipschitz operator `G`
when `0 < A`, `1 < β`, and `0 < γTilde`. -/
theorem decPolyakSEGLSBacktracks_spec {G : E → E} {L : ℝ≥0} {A β γTilde : ℝ} (x : E)
    (hLip : LipschitzWith L G) (hA0 : 0 < A) (hβ : 1 < β) (hγTilde : 0 < γTilde) :
    let m := decPolyakSEGLSBacktracks G A β γTilde x
    SatisfiesCriticalCond G A (γTilde / β ^ m) x ∧
      ∀ j < m, ¬ SatisfiesCriticalCond G A (γTilde / β ^ j) x := by
  classical
  have hex : ∃ m : ℕ, SatisfiesCriticalCond G A (γTilde / β ^ m) x := by
    by_cases hL0 : L = 0
    · exact ⟨0, satisfiesCriticalCond_of_lipschitzWith hLip (by simp [hγTilde.le])
        (by simp [hL0, hA0.le])⟩
    · have hL : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
      obtain ⟨m, hm⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ)
        ((L : ℝ) * γTilde / A)).exists
      have hβm : 0 < β ^ m := pow_pos (by linarith) m
      refine ⟨m, satisfiesCriticalCond_of_lipschitzWith hLip (div_nonneg hγTilde.le hβm.le) ?_⟩
      rw [mul_div_assoc', div_le_iff₀ hβm]
      have hmul := mul_le_mul_of_nonneg_left hm hA0.le
      rw [mul_div_cancel₀ _ hA0.ne'] at hmul; linarith
  have hm_eq : decPolyakSEGLSBacktracks G A β γTilde x = Nat.find hex := by
    simp only [decPolyakSEGLSBacktracks, hex, ↓reduceDIte]
  exact ⟨hm_eq ▸ Nat.find_spec hex, fun j hj ↦ Nat.find_min hex (hm_eq ▸ hj)⟩

/-- Single-step lower bound for `decPolyakSEGLSStepGamma` under `L`-Lipschitzness (`0 < L`):
`min γTilde (A / (β * L)) ≤ decPolyakSEGLSStepGamma G A β γTilde x`. -/
theorem decPolyakSEGLSStepGamma_ge_min {G : E → E} {L : ℝ≥0} {A β γTilde : ℝ} (x : E)
    (hLip : LipschitzWith L G) (hL : 0 < (L : ℝ)) (hA0 : 0 < A) (hβ : 1 < β)
    (hγTilde : 0 < γTilde) :
    min γTilde (A / (β * (L : ℝ))) ≤ decPolyakSEGLSStepGamma G A β γTilde x := by
  have hspec := decPolyakSEGLSBacktracks_spec x hLip hA0 hβ hγTilde
  cases hm : decPolyakSEGLSBacktracks G A β γTilde x with
  | zero => rw [decPolyakSEGLSStepGamma, hm, pow_zero, div_one]; exact min_le_left _ _
  | succ m =>
      have hgt : A < (L : ℝ) * (γTilde / β ^ m) := by
        by_contra hle; push Not at hle
        exact hspec.2 m (hm ▸ Nat.lt_succ_self m) (satisfiesCriticalCond_of_lipschitzWith hLip
          (div_nonneg hγTilde.le (pow_nonneg (by linarith) m)) hle)
      have hβpos : 0 < β := by linarith
      have hge : A / (β * (L : ℝ)) ≤ γTilde / β ^ (m + 1) := by
        rw [pow_succ, div_mul_eq_div_div γTilde, div_le_div_iff₀ (mul_pos hβpos hL) hβpos]
        linarith [mul_le_mul_of_nonneg_left hgt.le hβpos.le]
      rw [decPolyakSEGLSStepGamma, hm]; exact (min_le_right _ _).trans hge

/-- Joint recursion `(x_k, α_k, γ_k)` of `DecPolyakSEG-LS` with normalization sequence `c`
(`c 0 = c_{-1}`, `c (k + 1) = c_k`), tolerance `A`, shrinkage factor `β`, initial step-size
`γInit`, and initial point `x₀`. -/
noncomputable def decPolyakSEGLSRec (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ)
    (x₀ : E) : ℕ → E × ℝ × ℝ
  | 0 =>
      let γ₀ := decPolyakSEGLSStepGamma (G 0) A β ((c 0 / c 1) * γInit) x₀
      (x₀, polyakSEGStepSize (G 0) γ₀ x₀, γ₀)
  | k + 1 =>
      let st := decPolyakSEGLSRec G c A β γInit x₀ k
      let xNext := st.1 - st.2.1 • G k (st.1 - st.2.2 • G k st.1)
      let γNext := decPolyakSEGLSStepGamma (G (k + 1)) A β ((c (k + 1) / c (k + 2)) * st.2.2) xNext
      (xNext, min (polyakSEGStepSize (G (k + 1)) γNext xNext) st.2.1, γNext)

/-- Iterate sequence `x_k` generated by `DecPolyakSEG-LS`. -/
noncomputable def decPolyakSEGLSIter (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E)
    (k : ℕ) : E := (decPolyakSEGLSRec G c A β γInit x₀ k).1

/-- Decreasing update step-size sequence `α_k` generated by `DecPolyakSEG-LS`. -/
noncomputable def decPolyakSEGLSAlpha (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E)
    (k : ℕ) : ℝ := (decPolyakSEGLSRec G c A β γInit x₀ k).2.1

/-- Backtracking extrapolation step-size sequence `γ_k` generated by `DecPolyakSEG-LS`. -/
noncomputable def decPolyakSEGLSGamma (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E)
    (k : ℕ) : ℝ := (decPolyakSEGLSRec G c A β γInit x₀ k).2.2

@[simp, grind =]
theorem decPolyakSEGLSIter_zero (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) :
    decPolyakSEGLSIter G c A β γInit x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem decPolyakSEGLSGamma_zero (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) :
    decPolyakSEGLSGamma G c A β γInit x₀ 0 =
      decPolyakSEGLSStepGamma (G 0) A β ((c 0 / c 1) * γInit) x₀ := rfl

@[simp, grind =]
theorem decPolyakSEGLSAlpha_zero (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) :
    decPolyakSEGLSAlpha G c A β γInit x₀ 0 =
      polyakSEGStepSize (G 0) (decPolyakSEGLSGamma G c A β γInit x₀ 0) x₀ := rfl

@[simp, grind =]
theorem decPolyakSEGLSIter_succ (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGLSIter G c A β γInit x₀ (k + 1) =
      decPolyakSEGLSIter G c A β γInit x₀ k - decPolyakSEGLSAlpha G c A β γInit x₀ k •
        G k (decPolyakSEGLSIter G c A β γInit x₀ k - decPolyakSEGLSGamma G c A β γInit x₀ k •
          G k (decPolyakSEGLSIter G c A β γInit x₀ k)) := rfl

@[simp, grind =]
theorem decPolyakSEGLSGamma_succ (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGLSGamma G c A β γInit x₀ (k + 1) =
      decPolyakSEGLSStepGamma (G (k + 1)) A β
        ((c (k + 1) / c (k + 2)) * decPolyakSEGLSGamma G c A β γInit x₀ k)
        (decPolyakSEGLSIter G c A β γInit x₀ (k + 1)) := rfl

@[simp, grind =]
theorem decPolyakSEGLSAlpha_succ (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGLSAlpha G c A β γInit x₀ (k + 1) =
      min (polyakSEGStepSize (G (k + 1)) (decPolyakSEGLSGamma G c A β γInit x₀ (k + 1))
            (decPolyakSEGLSIter G c A β γInit x₀ (k + 1)))
        (decPolyakSEGLSAlpha G c A β γInit x₀ k) := rfl

private lemma decPolyakSEGLS_eq_decPolyakSEG (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) :
    ∀ k, decPolyakSEGLSIter G c A β γInit x₀ k =
        decPolyakSEGIter G (decPolyakSEGLSGamma G c A β γInit x₀) x₀ k ∧
      decPolyakSEGLSAlpha G c A β γInit x₀ k =
        decPolyakSEGAlpha G (decPolyakSEGLSGamma G c A β γInit x₀) x₀ k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      obtain ⟨hx, hα⟩ := decPolyakSEGLS_eq_decPolyakSEG G c A β γInit x₀ k
      have hx' : decPolyakSEGLSIter G c A β γInit x₀ (k + 1) =
          decPolyakSEGIter G (decPolyakSEGLSGamma G c A β γInit x₀) x₀ (k + 1) := by
        simp only [decPolyakSEGLSIter_succ, decPolyakSEGIter_succ, hx, hα]
      exact ⟨hx', by simp only [decPolyakSEGLSAlpha_succ, decPolyakSEGAlpha_succ, hx', hα]⟩

/-- The `DecPolyakSEG-LS` iterates coincide with `decPolyakSEGIter` driven by
`decPolyakSEGLSGamma`. -/
theorem decPolyakSEGLSIter_eq_decPolyakSEGIter (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ)
    (x₀ : E) (k : ℕ) :
    decPolyakSEGLSIter G c A β γInit x₀ k =
      decPolyakSEGIter G (decPolyakSEGLSGamma G c A β γInit x₀) x₀ k :=
  (decPolyakSEGLS_eq_decPolyakSEG G c A β γInit x₀ k).1

/-- The `DecPolyakSEG-LS` update step-sizes coincide with `decPolyakSEGAlpha` driven by
`decPolyakSEGLSGamma`. -/
theorem decPolyakSEGLSAlpha_eq_decPolyakSEGAlpha (G : ℕ → E → E) (c : ℕ → ℝ) (A β γInit : ℝ)
    (x₀ : E) (k : ℕ) :
    decPolyakSEGLSAlpha G c A β γInit x₀ k =
      decPolyakSEGAlpha G (decPolyakSEGLSGamma G c A β γInit x₀) x₀ k :=
  (decPolyakSEGLS_eq_decPolyakSEG G c A β γInit x₀ k).2

/-- Admissibility of `DecPolyakSEG-LS`: when every `G k` is `L`-Lipschitz, `0 < A`, `1 < β`,
`0 < γInit`, and `∀ k, 0 < c k`, the generated step-sizes are strictly positive, satisfy
`γ_0 ≤ (c 0 / c 1) * γInit` and `γ_{k+1} ≤ (c (k + 1) / c (k + 2)) * γ_k`, and satisfy the
stochastic critical condition at every step. -/
theorem decPolyakSEGLSGamma_admissible {G : ℕ → E → E} {c : ℕ → ℝ} {L : ℝ≥0} {A β γInit : ℝ}
    (x₀ : E) (hLip : ∀ k, LipschitzWith L (G k)) (hA0 : 0 < A) (hβ : 1 < β) (hγInit : 0 < γInit)
    (hc : ∀ k, 0 < c k) :
    let γ := decPolyakSEGLSGamma G c A β γInit x₀
    (∀ k, 0 < γ k) ∧ γ 0 ≤ (c 0 / c 1) * γInit ∧
      (∀ k, γ (k + 1) ≤ (c (k + 1) / c (k + 2)) * γ k) ∧
      (∀ k, SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k)) := by
  intro γ
  have hpos : ∀ k, 0 < γ k := fun k ↦ by
    induction k with
    | zero => exact div_pos (mul_pos (div_pos (hc 0) (hc 1)) hγInit) (pow_pos (by linarith) _)
    | succ k ih =>
        exact div_pos (mul_pos (div_pos (hc (k + 1)) (hc (k + 2))) ih) (pow_pos (by linarith) _)
  refine ⟨hpos, div_le_self (mul_pos (div_pos (hc 0) (hc 1)) hγInit).le (one_le_pow₀ hβ.le),
    fun k ↦ div_le_self (mul_pos (div_pos (hc (k + 1)) (hc (k + 2))) (hpos k)).le
      (one_le_pow₀ hβ.le), fun k ↦ ?_⟩
  rw [← decPolyakSEGLSIter_eq_decPolyakSEGIter G c A β γInit x₀ k]
  cases k with
  | zero =>
      exact (decPolyakSEGLSBacktracks_spec x₀ (hLip 0) hA0 hβ
        (mul_pos (div_pos (hc 0) (hc 1)) hγInit)).1
  | succ k =>
      exact (decPolyakSEGLSBacktracks_spec _ (hLip (k + 1)) hA0 hβ
        (mul_pos (div_pos (hc (k + 1)) (hc (k + 2))) (hpos k))).1

/-- Exact lower envelope for `DecPolyakSEG-LS` with the square-root schedule `decPolyakSEGSqrtSeq`
when every `G k` is `L`-Lipschitz (`0 < L`), `0 < A`, `1 < β`, and `0 < γInit`:
`min γInit (A / (β * L)) / √(k + 1) ≤ γ_k` for all `k`. -/
theorem decPolyakSEGLSGamma_lower_envelope {G : ℕ → E → E} {L : ℝ≥0} {A β γInit : ℝ} {x₀ : E}
    (hLip : ∀ k, LipschitzWith L (G k)) (hL : 0 < (L : ℝ)) (hA0 : 0 < A) (hβ : 1 < β)
    (hγInit : 0 < γInit) (k : ℕ) :
    min γInit (A / (β * (L : ℝ))) / Real.sqrt (k + 1 : ℝ) ≤
      decPolyakSEGLSGamma G decPolyakSEGSqrtSeq A β γInit x₀ k := by
  have hpos := (decPolyakSEGLSGamma_admissible x₀ hLip hA0 hβ hγInit decPolyakSEGSqrtSeq_pos).1
  induction k with
  | zero =>
      rw [decPolyakSEGLSGamma_zero,
        show (decPolyakSEGSqrtSeq 0 / decPolyakSEGSqrtSeq 1) * γInit = γInit by
          simp [decPolyakSEGSqrtSeq]]
      simpa using decPolyakSEGLSStepGamma_ge_min x₀ (hLip 0) hL hA0 hβ hγInit
  | succ k ih =>
      rw [decPolyakSEGLSGamma_succ]
      have htrial_pos : 0 < (decPolyakSEGSqrtSeq (k + 1) / decPolyakSEGSqrtSeq (k + 2)) *
          decPolyakSEGLSGamma G decPolyakSEGSqrtSeq A β γInit x₀ k :=
        mul_pos (div_pos (decPolyakSEGSqrtSeq_pos (k + 1)) (decPolyakSEGSqrtSeq_pos (k + 2)))
          (hpos k)
      refine le_trans ?_ (decPolyakSEGLSStepGamma_ge_min _ (hLip (k + 1)) hL hA0 hβ htrial_pos)
      have hsqrt1 : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt2 : 0 < Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h1_le : 1 ≤ Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine le_min ?_ ((div_le_self (le_min hγInit.le
        (div_nonneg hA0.le (mul_nonneg (by linarith) hL.le))) h1_le).trans (min_le_right _ _))
      have hmul := mul_le_mul_of_nonneg_left ih
        (div_nonneg (decPolyakSEGSqrtSeq_pos (k + 1)).le (decPolyakSEGSqrtSeq_pos (k + 2)).le)
      have hsimp : (decPolyakSEGSqrtSeq (k + 1) / decPolyakSEGSqrtSeq (k + 2)) *
          (min γInit (A / (β * (L : ℝ))) / Real.sqrt (k + 1 : ℝ)) =
          min γInit (A / (β * (L : ℝ))) / Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := by
        simp only [decPolyakSEGSqrtSeq_succ, show ((k + 1 : ℕ) + 1 : ℝ) = (k + 1 : ℝ) + 1 by
          push_cast; ring]; field_simp [hsqrt1.ne', hsqrt2.ne']
      exact hsimp ▸ hmul

/-- When `L = 0`, `DecPolyakSEG-LS` with `decPolyakSEGSqrtSeq` never backtracks and yields
`γ_k = γInit / √(k + 1)`. -/
theorem decPolyakSEGLSGamma_eq_of_lipschitzWith_zero {G : ℕ → E → E} {A β γInit : ℝ} {x₀ : E}
    (hLip : ∀ k, LipschitzWith 0 (G k)) (hA0 : 0 < A) (hβ : 1 < β) (hγInit : 0 < γInit) (k : ℕ) :
    decPolyakSEGLSGamma G decPolyakSEGSqrtSeq A β γInit x₀ k = γInit / Real.sqrt (k + 1 : ℝ) := by
  have hstep0 : ∀ (H : E → E) (x : E) (t : ℝ), LipschitzWith 0 H → 0 < t →
      decPolyakSEGLSStepGamma H A β t x = t := fun H x t hH ht ↦ by
    have hspec := decPolyakSEGLSBacktracks_spec x hH hA0 hβ ht
    have hm0 : decPolyakSEGLSBacktracks H A β t x = 0 := by
      by_contra hne
      exact hspec.2 0 (Nat.pos_of_ne_zero hne)
        (satisfiesCriticalCond_of_lipschitzWith hH (by simp [ht.le]) (by simp [hA0.le]))
    simp [decPolyakSEGLSStepGamma, hm0]
  induction k with
  | zero =>
      rw [decPolyakSEGLSGamma_zero,
        show (decPolyakSEGSqrtSeq 0 / decPolyakSEGSqrtSeq 1) * γInit = γInit by
          simp [decPolyakSEGSqrtSeq], hstep0 _ _ _ (hLip 0) hγInit]
      simp
  | succ k ih =>
      have hsqrt1 : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt2 : 0 < Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have htrial_pos : 0 < (decPolyakSEGSqrtSeq (k + 1) / decPolyakSEGSqrtSeq (k + 2)) *
          decPolyakSEGLSGamma G decPolyakSEGSqrtSeq A β γInit x₀ k := by
        rw [ih]
        exact mul_pos (div_pos (decPolyakSEGSqrtSeq_pos (k + 1)) (decPolyakSEGSqrtSeq_pos (k + 2)))
          (div_pos hγInit hsqrt1)
      rw [decPolyakSEGLSGamma_succ, hstep0 _ _ _ (hLip (k + 1)) htrial_pos, ih]
      simp only [decPolyakSEGSqrtSeq_succ]; push_cast; field_simp [hsqrt1.ne', hsqrt2.ne']

end LineSearchDefs

section LineSearchMeasurability

variable {Ω E ι : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

private lemma stronglyMeasurable_stepGamma {m : MeasurableSpace Ω}
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : Ω → ι} (hS : Measurable[m] S) {γTilde : Ω → ℝ} (hγ : StronglyMeasurable[m] γTilde)
    {X : Ω → E} (hX : StronglyMeasurable[m] X) (A β : ℝ) :
    StronglyMeasurable[m] (fun ω ↦ decPolyakSEGLSStepGamma (g (S ω)) A β (γTilde ω) (X ω)) := by
  classical
  let ev (j : ℕ) : Set Ω := {ω | SatisfiesCriticalCond (g (S ω)) A (γTilde ω / β ^ j) (X ω)}
  have hev : ∀ j : ℕ, MeasurableSet[m] (ev j) := fun j ↦ by
    have hGX := stronglyMeasurable_eval_finite_cont hg hS hX
    have hγj : StronglyMeasurable[m] (fun ω ↦ γTilde ω / β ^ j) :=
      hγ.div (stronglyMeasurable_const (b := β ^ j))
    have hGhat := stronglyMeasurable_eval_finite_cont hg hS (hX.sub (hγj.smul hGX))
    have hdiff := (hGhat.sub hGX).norm.sub ((stronglyMeasurable_const (b := A)).mul hGX.norm)
    have hEq : ev j = (fun ω ↦
        ‖g (S ω) (X ω - (γTilde ω / β ^ j) • g (S ω) (X ω)) - g (S ω) (X ω)‖ -
          A * ‖g (S ω) (X ω)‖) ⁻¹' Set.Iic 0 := by ext ω; simp [ev, satisfiesCriticalCond_iff]
    exact hEq ▸ hdiff.measurable measurableSet_Iic
  have hbt_fiber : ∀ n : ℕ, MeasurableSet[m]
      ((fun ω ↦ decPolyakSEGLSBacktracks (g (S ω)) A β (γTilde ω) (X ω)) ⁻¹' {n}) := by
    intro n; cases n with
    | zero =>
        have hEq : (fun ω ↦ decPolyakSEGLSBacktracks (g (S ω)) A β (γTilde ω) (X ω)) ⁻¹' {0} =
            ev 0 ∪ ⋂ j : ℕ, (ev j)ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
            Set.mem_compl_iff, decPolyakSEGLSBacktracks, ev]
          by_cases h : ∃ j, SatisfiesCriticalCond (g (S ω)) A (γTilde ω / β ^ j) (X ω)
          · simp only [h, ↓reduceDIte, Nat.find_eq_zero]
            exact ⟨Or.inl, fun h0 ↦ h0.elim id fun hnone ↦ by
              obtain ⟨j, hj⟩ := h; exact absurd hj (hnone j)⟩
          · simp only [h, ↓reduceDIte, true_iff]; exact Or.inr fun j hj ↦ h ⟨j, hj⟩
        rw [hEq]; exact (hev 0).union (MeasurableSet.iInter fun j ↦ (hev j).compl)
    | succ n =>
        have hEq : (fun ω ↦ decPolyakSEGLSBacktracks (g (S ω)) A β (γTilde ω) (X ω)) ⁻¹' {n + 1} =
            ev (n + 1) ∩ ⋂ j : Fin (n + 1), (ev j.1)ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_compl_iff, decPolyakSEGLSBacktracks, ev]
          by_cases h : ∃ j, SatisfiesCriticalCond (g (S ω)) A (γTilde ω / β ^ j) (X ω)
          · simp only [h, ↓reduceDIte, Nat.find_eq_iff]
            exact ⟨fun ⟨hn, hmin⟩ ↦ ⟨hn, fun j ↦ hmin j.1 j.2⟩,
              fun ⟨hn, hmin⟩ ↦ ⟨hn, fun j hj ↦ hmin ⟨j, hj⟩⟩⟩
          · simp only [h, ↓reduceDIte, Nat.zero_ne_add_one, false_iff]
            exact fun ⟨hn, _⟩ ↦ h ⟨n + 1, hn⟩
        rw [hEq]; exact (hev (n + 1)).inter (MeasurableSet.iInter fun j ↦ (hev j.1).compl)
  have hbt : Measurable[m]
      (fun ω ↦ decPolyakSEGLSBacktracks (g (S ω)) A β (γTilde ω) (X ω)) := fun s _ ↦ by
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ hbt_fiber n
  exact hγ.div
    (((measurable_from_top : Measurable (fun n : ℕ ↦ β ^ n)).comp hbt).stronglyMeasurable)

private lemma stronglyMeasurable_stepAlpha {m : MeasurableSpace Ω}
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : Ω → ι} (hS : Measurable[m] S) {γ : Ω → ℝ} (hγ : StronglyMeasurable[m] γ)
    {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ g (S ω) (X ω - γ ω • g (S ω) (X ω))) ∧
      StronglyMeasurable[m] (fun ω ↦ polyakSEGStepSize (g (S ω)) (γ ω) (X ω)) := by
  classical
  have hGX := stronglyMeasurable_eval_finite_cont hg hS hX
  have hGhat := stronglyMeasurable_eval_finite_cont hg hS (hX.sub (hγ.smul hGX))
  refine ⟨hGhat, ?_⟩
  have hset : MeasurableSet[m] {ω | g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0} := by
    have hEq : {ω | g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0} =
        (fun ω ↦ ‖g (S ω) (X ω - γ ω • g (S ω) (X ω))‖) ⁻¹' ({0} : Set ℝ) := by ext ω; simp
    exact hEq ▸ hGhat.norm.measurable (MeasurableSet.singleton 0)
  have hquot := (hGhat.inner (hX.sub (hX.sub (hγ.smul hGX)))).div (hGhat.norm.pow 2)
  have heq : (fun ω ↦ polyakSEGStepSize (g (S ω)) (γ ω) (X ω)) =
      fun ω ↦ if ω ∈ {ω | g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0} then γ ω
        else ⟪g (S ω) (X ω - γ ω • g (S ω) (X ω)), X ω - (X ω - γ ω • g (S ω) (X ω))⟫_ℝ /
          ‖g (S ω) (X ω - γ ω • g (S ω) (X ω))‖ ^ 2 := funext fun ω ↦ by
    by_cases h0 : g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0
    · simp [h0]
    · simp [polyakSEGStepSize_def, h0]
  exact heq ▸ StronglyMeasurable.ite hset hγ hquot

private lemma stronglyMeasurable_decPolyakSEGLS_triple (ℱ : Filtration ℕ m₀)
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : ℕ → Ω → ι} (hS : ∀ k, Measurable[ℱ (k + 1)] (S k))
    (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable[ℱ k]
        (fun ω ↦ decPolyakSEGLSIter (fun j ↦ g (S j ω)) c A β γInit x₀ k) ∧
      StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ decPolyakSEGLSAlpha (fun j ↦ g (S j ω)) c A β γInit x₀ k) ∧
      StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ decPolyakSEGLSGamma (fun j ↦ g (S j ω)) c A β γInit x₀ k) := by
  induction k with
  | zero =>
      have hγ0 := stronglyMeasurable_stepGamma hg (hS 0)
        (stronglyMeasurable_const (b := (c 0 / c 1) * γInit))
        (stronglyMeasurable_const (b := x₀)) A β
      exact ⟨stronglyMeasurable_const,
        (stronglyMeasurable_stepAlpha hg (hS 0) hγ0 (stronglyMeasurable_const (b := x₀))).2, hγ0⟩
  | succ k ih =>
      obtain ⟨hXk, hαk, hγk⟩ := ih
      have hXk1 := hXk.mono (ℱ.mono (Nat.le_succ k))
      have hXsucc := hXk1.sub (hαk.smul (stronglyMeasurable_stepAlpha hg (hS k) hγk hXk1).1)
      have hXsucc2 := hXsucc.mono (ℱ.mono (Nat.le_succ (k + 1)))
      have hγsucc := stronglyMeasurable_stepGamma hg (hS (k + 1))
        ((stronglyMeasurable_const (b := c (k + 1) / c (k + 2))).mul
          (hγk.mono (ℱ.mono (Nat.le_succ (k + 1))))) hXsucc2 A β
      have hraw := (stronglyMeasurable_stepAlpha hg (hS (k + 1)) hγsucc hXsucc2).2
      exact ⟨hXsucc, continuous_min.comp_stronglyMeasurable
        (hraw.prodMk (hαk.mono (ℱ.mono (Nat.le_succ (k + 1))))), hγsucc⟩

/-- Strong `ℱ (k + 1)`-measurability of the `k`-th `DecPolyakSEG-LS` backtracking step-size `γ_k`
for any finite family of continuous step operators sampled along an adapted process `S`. -/
theorem stronglyMeasurable_decPolyakSEGLSGamma (ℱ : Filtration ℕ m₀)
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : ℕ → Ω → ι} (hS : ∀ k, Measurable[ℱ (k + 1)] (S k))
    (c : ℕ → ℝ) (A β γInit : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ decPolyakSEGLSGamma (fun j ↦ g (S j ω)) c A β γInit x₀ k) :=
  (stronglyMeasurable_decPolyakSEGLS_triple ℱ hg hS c A β γInit x₀ k).2.2

end LineSearchMeasurability

end DecPolyakSEGLS

/-! ### 5. Explicit $\mathcal{O}(1 / \sqrt{K + 1})$ Residual Rates -/

section ExplicitResidualRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit $\mathcal{O}(1 / \sqrt{K + 1})$ expected squared-residual rate for `DecPolyakSEG`
under the assumptions of the general monotone residual bound together with an almost-sure lower
envelope $\gamma_k \ge \underline{\gamma} / \sqrt{k + 1}$ ($\underline{\gamma} > 0$). -/
theorem decPolyakSEG_explicit_residual_rate {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {L : ℝ≥0} (hLip : ∀ i, LipschitzWith L (F i))
    (hMono : IsMonotoneOperator (finiteSumOp F))
    {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {xStar x₀ : E} (hxStar_mem : xStar ∈ C) (hxStar : finiteSumOp F xStar = 0)
    {A γInit γLower : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hγInit : 0 < γInit)
    (hγLower_pos : 0 < γLower)
    {γ : ℕ → MiniBatchPath n B → ℝ}
    (hγ_meas : ∀ k, StronglyMeasurable[miniBatchFiltration n B (k + 1)] (γ k))
    (hγ_pos : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k, 0 < γ k ω)
    (hγ_zero : ∀ᵐ ω ∂(miniBatchMeasure n B), γ 0 ω ≤ γInit)
    (hγ_step : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      γ (k + 1) ω ≤ (Real.sqrt (k + 1 : ℝ) / Real.sqrt (k + 2 : ℝ)) * γ k ω)
    (hcrit : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      SatisfiesCriticalCond (miniBatchOp F (ω k)) A (γ k ω)
        (decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k))
    (hbounded : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      let x := decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k
      x ∈ C ∧ x - γ k ω • miniBatchOp F (ω k) x ∈ C)
    (hγ_lower : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k : ℕ, γLower / Real.sqrt (k + 1 : ℝ) ≤ γ k ω)
    (K : ℕ) :
    let D := Metric.diam C
    let σ := Real.sqrt (2 * (L : ℝ) ^ 2 * D ^ 2 +
      2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B))
    ∫ ω, ‖finiteSumOp F
        (decPolyakSEGExtrapAvg (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K)‖ ^ 2
      ∂(miniBatchMeasure n B) ≤
      (4 * (L : ℝ) / Real.sqrt (K + 1 : ℝ)) *
        (9 * (1 + A) * D ^ 2 / (8 * γLower) +
          3 * σ * D / 2 +
          (2 * γInit / (1 - A)) * (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) := by
  intro D σ
  have hbase := decPolyakSEG_monotone_residual_bound hLip hMono hC_comp hC_conv hxStar_mem hxStar
    hA0 hA1 hγInit hγ_meas hγ_pos hγ_zero hγ_step hcrit hbounded K
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  have hsqrtK : (0 : ℝ) < Real.sqrt (K + 1 : ℝ) := Real.sqrt_pos.mpr hKpos
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hα_meas := stronglyMeasurable_decPolyakSEGAlpha (miniBatchFiltration n B)
    (fun s ↦ continuous_miniBatchOp s fun i ↦ (hLip i).continuous)
    (measurable_eval_miniBatchFiltration_succ n B) hγ_meas x₀ K
  have hα_ae : (fun ω ↦ 9 * D ^ 2 /
        (8 * decPolyakSEGAlpha (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K))
      ≤ᵐ[miniBatchMeasure n B]
      fun _ ↦ 9 * (1 + A) * D ^ 2 * Real.sqrt (K + 1 : ℝ) / (8 * γLower) := by
    filter_upwards [hγ_pos, hγ_zero, hγ_step, hcrit, hγ_lower] with ω hpos hzero hstep hcr hlo
    have hanti := (antitone_and_le_div_sqrt_of_step hpos hzero hstep).1
    have hα_ge : γLower / ((1 + A) * Real.sqrt (K + 1 : ℝ)) ≤
        decPolyakSEGAlpha (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K := by
      have h1 := (decPolyakSEGAlpha_bounds_of_criticalCond hA0.le hA1 (fun j ↦ (hpos j).le) hanti
        (k := K) (fun j _ ↦ hcr j)).1
      have h2 := div_le_div_of_nonneg_right (hlo K) h1A.le
      rw [div_div, mul_comm (Real.sqrt (K + 1 : ℝ))] at h2; exact h2.trans h1
    have hinv := div_le_div_of_nonneg_left (show 0 ≤ 9 * D ^ 2 by positivity)
      (by positivity : 0 < 8 * (γLower / ((1 + A) * Real.sqrt (K + 1 : ℝ))))
      (mul_le_mul_of_nonneg_left hα_ge (by positivity))
    exact (show 9 * D ^ 2 / (8 * (γLower / ((1 + A) * Real.sqrt (K + 1 : ℝ)))) =
      9 * (1 + A) * D ^ 2 * Real.sqrt (K + 1 : ℝ) / (8 * γLower) by
      field_simp [h1A.ne', hsqrtK.ne', hγLower_pos.ne']) ▸ hinv
  have hint_α := integral_mono_ae (integrable_of_stronglyMeasurable_miniBatchFiltration
    (stronglyMeasurable_const.div (stronglyMeasurable_const.mul hα_meas)))
    (integrable_const _) hα_ae
  dsimp only [Pi.div_apply, Pi.mul_apply] at hint_α
  rw [integral_const] at hint_α; simp only [probReal_univ, one_smul] at hint_α
  have hterm1 : (1 / (K + 1 : ℝ)) * ∫ ω, 9 * D ^ 2 /
        (8 * decPolyakSEGAlpha (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ K)
        ∂(miniBatchMeasure n B) ≤
      9 * (1 + A) * D ^ 2 / (8 * γLower * Real.sqrt (K + 1 : ℝ)) := by
    have hsimp : (1 / (K + 1 : ℝ)) * (9 * (1 + A) * D ^ 2 * Real.sqrt (K + 1 : ℝ) / (8 * γLower)) =
        9 * (1 + A) * D ^ 2 / (8 * γLower * Real.sqrt (K + 1 : ℝ)) := by
      set sK := Real.sqrt (K + 1 : ℝ)
      have hK_sq : (K + 1 : ℝ) = sK ^ 2 := (Real.sq_sqrt hKpos.le).symm
      rw [hK_sq]; field_simp [hsqrtK.ne', hγLower_pos.ne']
    exact hsimp ▸ mul_le_mul_of_nonneg_left hint_α (show 0 ≤ 1 / (K + 1 : ℝ) by positivity)
  have hrhs : 4 * (L : ℝ) * (9 * (1 + A) * D ^ 2 / (8 * γLower * Real.sqrt (K + 1 : ℝ)) +
        3 * σ * D / (2 * Real.sqrt (K + 1 : ℝ)) +
        (2 * γInit / ((1 - A) * Real.sqrt (K + 1 : ℝ))) * (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) =
      (4 * (L : ℝ) / Real.sqrt (K + 1 : ℝ)) * (9 * (1 + A) * D ^ 2 / (8 * γLower) +
        3 * σ * D / 2 + (2 * γInit / (1 - A)) * (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) := by
    field_simp [hsqrtK.ne', hγLower_pos.ne', h1mA.ne']
  exact hbase.trans (hrhs ▸ mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left hterm1 _) _) (by positivity))

/-- Explicit $\mathcal{O}(1 / \sqrt{K + 1})$ expected squared-residual rate for `DecPolyakSEG`
with the deterministic known-Lipschitz schedule $\gamma_k = A / (L \sqrt{k + 1})$ ($L > 0$). -/
theorem decPolyakSEG_explicit_residual_rate_known_lipschitz {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {L : ℝ≥0} (hLip : ∀ i, LipschitzWith L (F i)) (hL : 0 < (L : ℝ))
    (hMono : IsMonotoneOperator (finiteSumOp F))
    {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {xStar x₀ : E} (hxStar_mem : xStar ∈ C) (hxStar : finiteSumOp F xStar = 0)
    {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (hbounded : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      let γ : ℕ → ℝ := fun j ↦ A / ((L : ℝ) * Real.sqrt (j + 1 : ℝ))
      let x := decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) γ x₀ k
      x ∈ C ∧ x - γ k • miniBatchOp F (ω k) x ∈ C)
    (K : ℕ) :
    let D := Metric.diam C
    let σ := Real.sqrt (2 * (L : ℝ) ^ 2 * D ^ 2 +
      2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B))
    ∫ ω, ‖finiteSumOp F
        (decPolyakSEGExtrapAvg (fun j ↦ miniBatchOp F (ω j))
          (fun j ↦ A / ((L : ℝ) * Real.sqrt (j + 1 : ℝ))) x₀ K)‖ ^ 2
      ∂(miniBatchMeasure n B) ≤
      (4 * (L : ℝ) / Real.sqrt (K + 1 : ℝ)) *
        (9 * (1 + A) * D ^ 2 / (8 * (A / (L : ℝ))) + 3 * σ * D / 2 +
          (2 * (A / (L : ℝ)) / (1 - A)) * (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) := by
  let γ : ℕ → MiniBatchPath n B → ℝ := fun k _ ↦ A / ((L : ℝ) * Real.sqrt (k + 1 : ℝ))
  refine decPolyakSEG_explicit_residual_rate hLip hMono hC_comp hC_conv hxStar_mem hxStar
    hA0 hA1 (div_pos hA0 hL) (div_pos hA0 hL) (fun _ ↦ stronglyMeasurable_const)
    (Eventually.of_forall fun _ k ↦ div_pos hA0 (mul_pos hL (Real.sqrt_pos.mpr (by positivity))))
    (Eventually.of_forall fun _ ↦ by simp)
    (Eventually.of_forall fun _ k ↦ by
      have h1 : (0 : ℝ) < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h2 : (0 : ℝ) < Real.sqrt (k + 2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [show ((k + 1 : ℕ) + 1 : ℝ) = (k : ℝ) + 2 by push_cast; ring]
      exact le_of_eq (by field_simp [hL.ne', h1.ne', h2.ne']))
    (Eventually.of_forall fun ω k ↦ by
      have hsqrt1 : 1 ≤ Real.sqrt (k + 1 : ℝ) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hLγ : (L : ℝ) * γ k ω ≤ A := by
        dsimp only [γ]; rw [mul_div_assoc', mul_div_mul_left _ _ hL.ne']
        exact div_le_self hA0.le hsqrt1
      exact satisfiesCriticalCond_of_lipschitzWith (lipschitzWith_miniBatchOp (ω k) hLip)
        (div_nonneg hA0.le (mul_nonneg hL.le (Real.sqrt_nonneg _))) hLγ)
    hbounded (Eventually.of_forall fun _ k ↦ le_of_eq (by rw [div_div])) K

/-- Explicit $\mathcal{O}(1 / \sqrt{K + 1})$ expected squared-residual rate for `DecPolyakSEG-LS`
with the square-root schedule $c_{-1} = 1$, $c_k = \sqrt{k + 1}$, shrinkage factor $\beta > 1$,
and lower-envelope constant $\underline{\gamma} = \min\{\gamma_{-1}, A / (\beta L)\}$ ($L > 0$). -/
theorem decPolyakSEG_explicit_residual_rate_linesearch {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {L : ℝ≥0} (hLip : ∀ i, LipschitzWith L (F i)) (hL : 0 < (L : ℝ))
    (hMono : IsMonotoneOperator (finiteSumOp F))
    {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {xStar x₀ : E} (hxStar_mem : xStar ∈ C) (hxStar : finiteSumOp F xStar = 0)
    {A β γInit : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hβ : 1 < β) (hγInit : 0 < γInit)
    (hbounded : ∀ᵐ ω ∂(miniBatchMeasure n B), ∀ k,
      let G := fun j ↦ miniBatchOp F (ω j)
      let x := decPolyakSEGLSIter G decPolyakSEGSqrtSeq A β γInit x₀ k
      let g := decPolyakSEGLSGamma G decPolyakSEGSqrtSeq A β γInit x₀ k
      x ∈ C ∧ x - g • G k x ∈ C)
    (K : ℕ) :
    let D := Metric.diam C
    let σ := Real.sqrt (2 * (L : ℝ) ^ 2 * D ^ 2 +
      2 * ∫ s, ‖miniBatchOp F s xStar‖ ^ 2 ∂(miniBatchLaw n B))
    let γLower := min γInit (A / (β * (L : ℝ)))
    ∫ ω, ‖finiteSumOp F
        (decPolyakSEGExtrapAvg (fun j ↦ miniBatchOp F (ω j))
          (decPolyakSEGLSGamma (fun j ↦ miniBatchOp F (ω j))
            decPolyakSEGSqrtSeq A β γInit x₀) x₀ K)‖ ^ 2
      ∂(miniBatchMeasure n B) ≤
      (4 * (L : ℝ) / Real.sqrt (K + 1 : ℝ)) *
        (9 * (1 + A) * D ^ 2 / (8 * γLower) + 3 * σ * D / 2 +
          (2 * γInit / (1 - A)) * (σ ^ 2 + 9 * (L : ℝ) ^ 2 * D ^ 2)) := by
  let γ : ℕ → MiniBatchPath n B → ℝ := fun k ω ↦
    decPolyakSEGLSGamma (fun j ↦ miniBatchOp F (ω j)) decPolyakSEGSqrtSeq A β γInit x₀ k
  have hadm : ∀ ω, (∀ k, 0 < γ k ω) ∧ γ 0 ω ≤ γInit ∧
      (∀ k, γ (k + 1) ω ≤ (Real.sqrt (k + 1 : ℝ) / Real.sqrt (k + 2 : ℝ)) * γ k ω) ∧
      (∀ k, SatisfiesCriticalCond (miniBatchOp F (ω k)) A (γ k ω)
        (decPolyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k)) := fun ω ↦ by
    have h := decPolyakSEGLSGamma_admissible x₀ (c := decPolyakSEGSqrtSeq)
      (fun j ↦ lipschitzWith_miniBatchOp (ω j) hLip) hA0 hβ hγInit decPolyakSEGSqrtSeq_pos
    refine ⟨h.1, ?_, fun k ↦ ?_, h.2.2.2⟩
    · have h0 := h.2.1
      simp only [decPolyakSEGSqrtSeq_zero, decPolyakSEGSqrtSeq_succ, Nat.cast_zero, zero_add,
        Real.sqrt_one, div_one, one_mul] at h0; exact h0
    · have hk := h.2.2.1 k
      simp only [decPolyakSEGSqrtSeq_succ] at hk
      rwa [show ((k + 1 : ℕ) + 1 : ℝ) = (k : ℝ) + 2 by push_cast; ring] at hk
  refine decPolyakSEG_explicit_residual_rate (γ := γ) hLip hMono hC_comp hC_conv hxStar_mem hxStar
    hA0 hA1 hγInit (lt_min hγInit (div_pos hA0 (mul_pos (by linarith) hL)))
    (fun k ↦ stronglyMeasurable_decPolyakSEGLSGamma (miniBatchFiltration n B)
      (fun s ↦ continuous_miniBatchOp s fun i ↦ (hLip i).continuous)
      (measurable_eval_miniBatchFiltration_succ n B) decPolyakSEGSqrtSeq A β γInit x₀ k)
    (Eventually.of_forall fun ω ↦ (hadm ω).1) (Eventually.of_forall fun ω ↦ (hadm ω).2.1)
    (Eventually.of_forall fun ω ↦ (hadm ω).2.2.1) (Eventually.of_forall fun ω ↦ (hadm ω).2.2.2)
    (hbounded.mono fun ω hω k ↦ by
      simpa only [γ, decPolyakSEGLSIter_eq_decPolyakSEGIter] using hω k)
    (Eventually.of_forall fun ω k ↦ decPolyakSEGLSGamma_lower_envelope
      (fun j ↦ lipschitzWith_miniBatchOp (ω j) hLip) hL hA0 hβ hγInit k) K

end ExplicitResidualRates

end Papers.arxiv_2609_26581
