/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "Stationarity
   Floors and Vanishing Perturbations in Sharpness-Aware Minimization", arXiv:2608.06692,
   https://arxiv.org/abs/2608.06692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06692.Basic

/-!
# Clipped Perturbation with Exact Stationarity (`SAM^clip_α`)

Section 4 of Samir Adly and Ba Khiet Le, *Stationarity Floors and Vanishing Perturbations in
Sharpness-Aware Minimization* (`arXiv:2608.06692`, 2026-08-07), formalized on real Hilbert spaces
(`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) using the public API of
`Papers.arxiv_2608_06692.Basic` and `TauCeti.HasLipschitzGrad`.

All theorems in Sections 4 (relative error, descent, $O(T^{-1/2})$ stationarity rate,
summability, vanishing gradient, and robust increase on the clipped scale) together with Remark 10
(`L ≤ Lhat`) hold for every real exponent `α : ℝ` (strictly generalizing `0 ≤ α ≤ 1`), while the
two-regime threshold characterization holds for every `0 < α`.

## Main declarations

All declarations live in `Papers.arxiv_2608_06692`:

* Relative gradient-error bound: `norm_gradient_clippedSamPerturb_sub_le_of_le`,
  `norm_gradient_clippedSamPerturb_sub_le`.
* Two-regime threshold characterization: `clippedSam_fixed_region_iff`,
  `clippedSam_clipped_region_iff`, `clippedSamPerturb_eq_samAlphaPerturb_of_ge_threshold`,
  `clippedSamStep_eq_samAlphaStep_of_ge_threshold`,
  `clippedSamPerturb_sub_self_of_le_threshold`, `clippedSamPerturb_eq_add_smul_of_le_threshold`.
* Clipped descent, rate, summability, and convergence: `clippedSam_descent_step_of_le`,
  `clippedSam_descent_step`, `clippedSam_descent_seq_of_le`, `clippedSam_descent_seq`,
  `clippedSam_minGradNorm_le_of_le`, `clippedSam_minGradNorm_le`,
  `clippedSam_summable_sq_of_le`, `clippedSam_summable_sq`,
  `clippedSam_tsum_sq_le_of_le`, `clippedSam_tsum_sq_le`,
  `clippedSam_tendsto_gradient_zero_of_le`, `clippedSam_tendsto_gradient_zero`,
  `clippedSam_convergence_of_le`, `clippedSam_convergence`.
* Robust increase on the clipped scale: `clippedSam_robustIncrease_le_of_le`,
  `clippedSam_robustIncrease_le`, `clippedSam_robustIncrease_tendsto_zero_of_le`,
  `clippedSam_robustIncrease_tendsto_zero`, `clippedSam_robust_sharpness_of_le`,
  `clippedSam_robust_sharpness`.

## Source correspondence

From `Adly_Le_2026.tex` (`arXiv:2608.06692`, 2026-08-07):

* Section , :
  `norm_gradient_clippedSamPerturb_sub_le`.
* : `clippedSam_fixed_region_iff`,
  `clippedSamPerturb_eq_samAlphaPerturb_of_ge_threshold`,
  `clippedSamStep_eq_samAlphaStep_of_ge_threshold`,
  `clippedSamPerturb_sub_self_of_le_threshold`.
* : `clippedSam_descent_step`, `clippedSam_descent_seq`,
  `clippedSam_minGradNorm_le`, `clippedSam_summable_sq`, `clippedSam_tsum_sq_le`,
  `clippedSam_tendsto_gradient_zero`, `clippedSam_convergence`.
* :
  `clippedSam_robustIncrease_le`, `clippedSam_robustIncrease_tendsto_zero`,
  `clippedSam_robust_sharpness`.
* Section 4 remark on upper Lipschitz bounds `\widehat L ≥ L`:
  all `*_of_le` generalizations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter TauCeti Topology

namespace Papers.arxiv_2608_06692

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Relative gradient-error bound -/

/-- **Relative gradient-error bound under an upper Lipschitz estimate `L ≤ Lhat`.**
For any `0 < L ≤ Lhat`, `L`-smooth `f`, `0 ≤ ρ`, and `0 ≤ θ`, the clipped perturbation satisfies
`‖∇f(y) - ∇f(x)‖ ≤ θ ‖∇f(x)‖`. -/
theorem norm_gradient_clippedSamPerturb_sub_le_of_le {f : H → ℝ} {L Lhat ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (x : H) :
    ‖gradient f (clippedSamPerturb f Lhat ρ α θ x) - gradient f x‖ ≤ θ * ‖gradient f x‖ := by
  have hLhat : 0 < Lhat := hL.trans_le hLLhat
  have hpert : ‖clippedSamPerturb f Lhat ρ α θ x - x‖ ≤ θ / Lhat * ‖gradient f x‖ :=
    norm_clippedSamPerturb_sub_le hLhat.le hρ hθ x
  have hlip :
      ‖gradient f (clippedSamPerturb f Lhat ρ α θ x) - gradient f x‖ ≤
        L * ‖clippedSamPerturb f Lhat ρ α θ x - x‖ :=
    hsmooth.lipschitz _ _
  have hdiv : L / Lhat ≤ 1 := (div_le_one hLhat).2 hLLhat
  calc ‖gradient f (clippedSamPerturb f Lhat ρ α θ x) - gradient f x‖
      ≤ L * ‖clippedSamPerturb f Lhat ρ α θ x - x‖ := hlip
    _ ≤ L * (θ / Lhat * ‖gradient f x‖) := mul_le_mul_of_nonneg_left hpert hL.le
    _ = L / Lhat * (θ * ‖gradient f x‖) := by ring
    _ ≤ 1 * (θ * ‖gradient f x‖) :=
      mul_le_mul_of_nonneg_right hdiv (mul_nonneg hθ (norm_nonneg _))
    _ = θ * ‖gradient f x‖ := one_mul _

/-- **Relative gradient-error bound.**
Specialization of `norm_gradient_clippedSamPerturb_sub_le_of_le` to `Lhat = L`. -/
theorem norm_gradient_clippedSamPerturb_sub_le {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (x : H) :
    ‖gradient f (clippedSamPerturb f L ρ α θ x) - gradient f x‖ ≤ θ * ‖gradient f x‖ :=
  norm_gradient_clippedSamPerturb_sub_le_of_le hL le_rfl hsmooth hρ hθ x

/-! ### Two-regime threshold characterization (`α > 0`) -/

/-- **Unclipped-regime equivalence.**
For `0 < L`, `0 ≤ ρ`, `0 < α`, and `0 < θ`, the unclipped branch condition
`ρ ≤ θ / L * ‖∇f(x)‖ ^ α` holds iff `‖∇f(x)‖ ≥ (L * ρ / θ) ^ (1 / α)`. -/
theorem clippedSam_fixed_region_iff {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hα : 0 < α) (hθ : 0 < θ) (x : H) :
    ρ ≤ θ / L * ‖gradient f x‖ ^ α ↔ (L * ρ / θ) ^ (1 / α) ≤ ‖gradient f x‖ := by
  have hc : 0 ≤ L * ρ / θ := div_nonneg (mul_nonneg hL.le hρ) hθ.le
  have hstep : ρ ≤ θ / L * ‖gradient f x‖ ^ α ↔ L * ρ / θ ≤ ‖gradient f x‖ ^ α := by
    have hpos : 0 < L / θ := div_pos hL hθ
    rw [← mul_le_mul_iff_left₀ hpos]
    have hl : ρ * (L / θ) = L * ρ / θ := by ring
    have hr : θ / L * ‖gradient f x‖ ^ α * (L / θ) = ‖gradient f x‖ ^ α := by
      field_simp [hL.ne', hθ.ne']
    rw [hl, hr]
  have hpow : L * ρ / θ = ((L * ρ / θ) ^ (1 / α)) ^ α := by
    rw [one_div, Real.rpow_inv_rpow hc hα.ne']
  rw [hstep]
  conv_lhs => rw [hpow]
  exact Real.rpow_le_rpow_iff (Real.rpow_nonneg hc _) (norm_nonneg _) hα

/-- **Clipped-regime equivalence.**
For `0 < L`, `0 ≤ ρ`, `0 < α`, and `0 < θ`, the clipped branch condition
`θ / L * ‖∇f(x)‖ ^ α ≤ ρ` holds iff `‖∇f(x)‖ ≤ (L * ρ / θ) ^ (1 / α)`. -/
theorem clippedSam_clipped_region_iff {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hα : 0 < α) (hθ : 0 < θ) (x : H) :
    θ / L * ‖gradient f x‖ ^ α ≤ ρ ↔ ‖gradient f x‖ ≤ (L * ρ / θ) ^ (1 / α) := by
  have hc : 0 ≤ L * ρ / θ := div_nonneg (mul_nonneg hL.le hρ) hθ.le
  have hstep : θ / L * ‖gradient f x‖ ^ α ≤ ρ ↔ ‖gradient f x‖ ^ α ≤ L * ρ / θ := by
    have hpos : 0 < L / θ := div_pos hL hθ
    rw [← mul_le_mul_iff_left₀ hpos]
    have hl : θ / L * ‖gradient f x‖ ^ α * (L / θ) = ‖gradient f x‖ ^ α := by
      field_simp [hL.ne', hθ.ne']
    have hr : ρ * (L / θ) = L * ρ / θ := by ring
    rw [hl, hr]
  have hpow : L * ρ / θ = ((L * ρ / θ) ^ (1 / α)) ^ α := by
    rw [one_div, Real.rpow_inv_rpow hc hα.ne']
  rw [hstep]
  conv_lhs => rw [hpow]
  exact Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg hc _) hα

/-- Above the threshold `(L * ρ / θ) ^ (1 / α) ≤ ‖∇f(x)‖`, `clippedSamPerturb` coincides with
constant-`ρ` `samAlphaPerturb`. -/
theorem clippedSamPerturb_eq_samAlphaPerturb_of_ge_threshold {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hα : 0 < α) (hθ : 0 < θ) {x : H}
    (hle : (L * ρ / θ) ^ (1 / α) ≤ ‖gradient f x‖) :
    clippedSamPerturb f L ρ α θ x = samAlphaPerturb f ρ α x :=
  clippedSamPerturb_eq_samAlphaPerturb_of_le ((clippedSam_fixed_region_iff hL hρ hα hθ x).2 hle)

/-- Above the threshold `(L * ρ / θ) ^ (1 / α) ≤ ‖∇f(x)‖`, `clippedSamStep` coincides with
constant-`ρ` `samAlphaStep`. -/
theorem clippedSamStep_eq_samAlphaStep_of_ge_threshold {f : H → ℝ} (h : ℝ) {L ρ α θ : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hα : 0 < α) (hθ : 0 < θ) {x : H}
    (hle : (L * ρ / θ) ^ (1 / α) ≤ ‖gradient f x‖) :
    clippedSamStep f L h ρ α θ x = samAlphaStep f h ρ α x :=
  clippedSamStep_eq_samAlphaStep_of_le h ((clippedSam_fixed_region_iff hL hρ hα hθ x).2 hle)

/-- Below the threshold `‖∇f(x)‖ ≤ (L * ρ / θ) ^ (1 / α)`, the clipped perturbation becomes
`x + (θ / L) • ∇f(x)`. -/
theorem clippedSamPerturb_eq_add_smul_of_le_threshold {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hα : 0 < α) (hθ : 0 < θ) {x : H}
    (hle : ‖gradient f x‖ ≤ (L * ρ / θ) ^ (1 / α)) :
    clippedSamPerturb f L ρ α θ x = x + (θ / L) • gradient f x :=
  clippedSamPerturb_eq_add_smul_of_le ((clippedSam_clipped_region_iff hL hρ hα hθ x).2 hle)

/-- Below the threshold `‖∇f(x)‖ ≤ (L * ρ / θ) ^ (1 / α)`, the clipped displacement is
`clippedSamPerturb f L ρ α θ x - x = (θ / L) • ∇f(x)`. -/
theorem clippedSamPerturb_sub_self_of_le_threshold {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hα : 0 < α) (hθ : 0 < θ) {x : H}
    (hle : ‖gradient f x‖ ≤ (L * ρ / θ) ^ (1 / α)) :
    clippedSamPerturb f L ρ α θ x - x = (θ / L) • gradient f x := by
  rw [clippedSamPerturb_eq_add_smul_of_le_threshold hL hρ hα hθ hle, add_sub_cancel_left]

/-! ### Clipped descent, rate, summability, and convergence (Theorem 8 & Remark 10) -/

/-- **One-step clipped descent (`L ≤ Lhat`).** -/
theorem clippedSam_descent_step_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x : H) :
    f (clippedSamStep f Lhat h ρ α θ x) ≤
      f x - h / 2 * (1 - θ ^ 2) * ‖gradient f x‖ ^ 2 := by
  rw [clippedSamStep_eq_sub]
  have hdesc := perturbed_descent hL hsmooth hh0 hhL x (clippedSamPerturb f Lhat ρ α θ x)
  have herr := norm_gradient_clippedSamPerturb_sub_le_of_le (α := α) hL hLLhat hsmooth hρ hθ x
  have hsq :
      ‖gradient f (clippedSamPerturb f Lhat ρ α θ x) - gradient f x‖ ^ 2 ≤
        θ ^ 2 * ‖gradient f x‖ ^ 2 := by
    have hnn : 0 ≤ ‖gradient f (clippedSamPerturb f Lhat ρ α θ x) - gradient f x‖ := norm_nonneg _
    nlinarith
  have hmul :
      h / 2 * ‖gradient f (clippedSamPerturb f Lhat ρ α θ x) - gradient f x‖ ^ 2 ≤
        h / 2 * (θ ^ 2 * ‖gradient f x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (div_nonneg hh0.le zero_le_two)
  linarith

/-- **One-step clipped descent.** -/
theorem clippedSam_descent_step {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x : H) :
    f (clippedSamStep f L h ρ α θ x) ≤
      f x - h / 2 * (1 - θ ^ 2) * ‖gradient f x‖ ^ 2 :=
  clippedSam_descent_step_of_le hL le_rfl hsmooth hρ hθ hh0 hhL x

/-- **Sequence descent along clipped iterates (`L ≤ Lhat`).** -/
theorem clippedSam_descent_seq_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) (k : ℕ) :
    f (clippedSamIter f Lhat h ρ α θ x₀ (k + 1)) ≤
      f (clippedSamIter f Lhat h ρ α θ x₀ k) -
        h / 2 * (1 - θ ^ 2) * ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2 := by
  rw [clippedSamIter_succ]
  exact clippedSam_descent_step_of_le hL hLLhat hsmooth hρ hθ hh0 hhL _

/-- **Sequence descent along clipped iterates.** -/
theorem clippedSam_descent_seq {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) (k : ℕ) :
    f (clippedSamIter f L h ρ α θ x₀ (k + 1)) ≤
      f (clippedSamIter f L h ρ α θ x₀ k) -
        h / 2 * (1 - θ ^ 2) * ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2 :=
  clippedSam_descent_seq_of_le hL le_rfl hsmooth hρ hθ hh0 hhL x₀ k

private lemma sum_range_norm_grad_sq_le_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) (T : ℕ) :
    ∑ k ∈ Finset.range T, ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2)) := by
  let x := clippedSamIter f Lhat h ρ α θ x₀
  have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
  have hc : 0 < h / 2 * (1 - θ ^ 2) := mul_pos (half_pos hh0) h1θ
  have htel :
      ∑ k ∈ Finset.range T, (h / 2 * (1 - θ ^ 2) * ‖gradient f (x k)‖ ^ 2) ≤
        f x₀ - f (x T) := by
    calc ∑ k ∈ Finset.range T, (h / 2 * (1 - θ ^ 2) * ‖gradient f (x k)‖ ^ 2)
        ≤ ∑ k ∈ Finset.range T, (f (x k) - f (x (k + 1))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk :=
            clippedSam_descent_seq_of_le (α := α) hL hLLhat hsmooth hρ hθ0.le hh0 hhL x₀ k
          linarith
      _ = f (x 0) - f (x T) := Finset.sum_range_sub' (fun k ↦ f (x k)) T
      _ = f x₀ - f (x T) := by dsimp only [x]; rw [clippedSamIter_zero]
  have hinf : sInf (Set.range f) ≤ f (x T) := csInf_le hbdd ⟨x T, rfl⟩
  have hmul :
      h / 2 * (1 - θ ^ 2) * ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2 ≤
        f x₀ - sInf (Set.range f) := by
    rw [Finset.mul_sum]
    linarith
  calc ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2
      ≤ (f x₀ - sInf (Set.range f)) / (h / 2 * (1 - θ ^ 2)) := (le_div_iff₀' hc).2 hmul
    _ = 2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2)) := by
      field_simp [hh0.ne', h1θ.ne']

/-- **$O(T^{-1/2})$ best-iterate stationarity rate (`L ≤ Lhat`).** -/
theorem clippedSam_minGradNorm_le_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) {T : ℕ} (hT : 0 < T) :
    minGradNorm f (clippedSamIter f Lhat h ρ α θ x₀) T ≤
      Real.sqrt (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2) * (T : ℝ))) := by
  let x := clippedSamIter f Lhat h ρ α θ x₀
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsum :=
    sum_range_norm_grad_sq_le_of_le (α := α) hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀ T
  have hmul :
      (T : ℝ) * (minGradNorm f x T) ^ 2 ≤
        2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2)) := by
    have hle :
        ∑ _k ∈ Finset.range T, (minGradNorm f x T) ^ 2 ≤
          ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hmin := minGradNorm_le (f := f) (x := x) (Finset.mem_range.1 hk)
      have hnn := minGradNorm_nonneg f x T
      nlinarith
    have hconst : ∑ _k ∈ Finset.range T, (minGradNorm f x T) ^ 2 =
        (T : ℝ) * (minGradNorm f x T) ^ 2 := by
      simp
    linarith
  have hsq :
      (minGradNorm f x T) ^ 2 ≤
        2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2) * (T : ℝ)) := by
    calc (minGradNorm f x T) ^ 2
        ≤ (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2))) / (T : ℝ) :=
          (le_div_iff₀' hTpos).2 hmul
      _ = 2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2) * (T : ℝ)) := by rw [div_div]
  exact Real.le_sqrt_of_sq_le hsq

/-- **$O(T^{-1/2})$ best-iterate stationarity rate.** -/
theorem clippedSam_minGradNorm_le {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) {T : ℕ} (hT : 0 < T) :
    minGradNorm f (clippedSamIter f L h ρ α θ x₀) T ≤
      Real.sqrt (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2) * (T : ℝ))) :=
  clippedSam_minGradNorm_le_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀ hT

/-- **Square-summability of gradient norms (`L ≤ Lhat`).** -/
theorem clippedSam_summable_sq_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Summable (fun k ↦ ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sum_range_norm_grad_sq_le_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀)

/-- **Square-summability of gradient norms.** -/
theorem clippedSam_summable_sq {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Summable (fun k ↦ ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2) :=
  clippedSam_summable_sq_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀

/-- **Series bound on squared gradient norms (`L ≤ Lhat`).** -/
theorem clippedSam_tsum_sq_le_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    ∑' k, ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2)) :=
  (clippedSam_summable_sq_of_le (α := α)
    hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀).tsum_le_of_sum_range_le
    (sum_range_norm_grad_sq_le_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀)

/-- **Series bound on squared gradient norms.** -/
theorem clippedSam_tsum_sq_le {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    ∑' k, ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2)) :=
  clippedSam_tsum_sq_le_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀

/-- **Gradient norm convergence to zero (`L ≤ Lhat`).** -/
theorem clippedSam_tendsto_gradient_zero_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Tendsto (fun k ↦ ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖) atTop (𝓝 0) := by
  have hsq :
      Tendsto (fun k ↦ ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2) atTop (𝓝 0) :=
    (clippedSam_summable_sq_of_le (α := α)
      hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀).tendsto_atTop_zero
  have hsqrt :
      Tendsto (fun k ↦ Real.sqrt (‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Gradient norm convergence to zero.** -/
theorem clippedSam_tendsto_gradient_zero {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Tendsto (fun k ↦ ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖) atTop (𝓝 0) :=
  clippedSam_tendsto_gradient_zero_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀

/-- **Convergence of clipped SAM (`L ≤ Lhat`, Theorem 8 + Remark 10).** -/
theorem clippedSam_convergence_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    (∀ k, f (clippedSamIter f Lhat h ρ α θ x₀ (k + 1)) ≤
      f (clippedSamIter f Lhat h ρ α θ x₀ k) -
        h / 2 * (1 - θ ^ 2) * ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2) ∧
    (∀ T, 0 < T → minGradNorm f (clippedSamIter f Lhat h ρ α θ x₀) T ≤
      Real.sqrt (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2) * (T : ℝ)))) ∧
    (Summable (fun k ↦ ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2) ∧
      ∑' k, ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2 ≤
        2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2))) ∧
    Tendsto (fun k ↦ ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖) atTop (𝓝 0) :=
  ⟨fun k ↦ clippedSam_descent_seq_of_le hL hLLhat hsmooth hρ hθ0.le hh0 hhL x₀ k,
   fun _ hT ↦ clippedSam_minGradNorm_le_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀ hT,
   ⟨clippedSam_summable_sq_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀,
    clippedSam_tsum_sq_le_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀⟩,
   clippedSam_tendsto_gradient_zero_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀⟩

/-- **Convergence of clipped SAM.** -/
theorem clippedSam_convergence {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    (∀ k, f (clippedSamIter f L h ρ α θ x₀ (k + 1)) ≤
      f (clippedSamIter f L h ρ α θ x₀ k) -
        h / 2 * (1 - θ ^ 2) * ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2) ∧
    (∀ T, 0 < T → minGradNorm f (clippedSamIter f L h ρ α θ x₀) T ≤
      Real.sqrt (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2) * (T : ℝ)))) ∧
    (Summable (fun k ↦ ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2) ∧
      ∑' k, ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2 ≤
        2 * (f x₀ - sInf (Set.range f)) / (h * (1 - θ ^ 2))) ∧
    Tendsto (fun k ↦ ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖) atTop (𝓝 0) :=
  clippedSam_convergence_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀

/-! ### Robust increase on the clipped scale (Corollary 9) -/

/-- **Pointwise robust increase bound on the clipped scale (`L ≤ Lhat`).** -/
theorem clippedSam_robustIncrease_le_of_le {f : H → ℝ} {L Lhat ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (x : H) :
    localRobustIncrease f ‖clippedSamPerturb f Lhat ρ α θ x - x‖ x ≤
      (θ + θ ^ 2 / 2) / L * ‖gradient f x‖ ^ 2 := by
  have hLhat : 0 < Lhat := hL.trans_le hLLhat
  have hr_le : ‖clippedSamPerturb f Lhat ρ α θ x - x‖ ≤ θ / L * ‖gradient f x‖ := by
    calc ‖clippedSamPerturb f Lhat ρ α θ x - x‖
        ≤ θ / Lhat * ‖gradient f x‖ := norm_clippedSamPerturb_sub_le hLhat.le hρ hθ x
      _ ≤ θ / L * ‖gradient f x‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hθ hL hLLhat) (norm_nonneg _)
  have hrob :=
    (localRobustIncrease_le hsmooth (norm_nonneg (clippedSamPerturb f Lhat ρ α θ x - x)) x).2
  have hlin :
      ‖clippedSamPerturb f Lhat ρ α θ x - x‖ * ‖gradient f x‖ ≤
        (θ / L * ‖gradient f x‖) * ‖gradient f x‖ :=
    mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
  have hquad :
      L / 2 * ‖clippedSamPerturb f Lhat ρ α θ x - x‖ ^ 2 ≤
        L / 2 * (θ / L * ‖gradient f x‖) ^ 2 := by
    have hsq :
        ‖clippedSamPerturb f Lhat ρ α θ x - x‖ ^ 2 ≤ (θ / L * ‖gradient f x‖) ^ 2 := by
      have hnn : 0 ≤ ‖clippedSamPerturb f Lhat ρ α θ x - x‖ := norm_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq (div_nonneg hL.le zero_le_two)
  calc localRobustIncrease f ‖clippedSamPerturb f Lhat ρ α θ x - x‖ x
      ≤ ‖clippedSamPerturb f Lhat ρ α θ x - x‖ * ‖gradient f x‖ +
          L / 2 * ‖clippedSamPerturb f Lhat ρ α θ x - x‖ ^ 2 := hrob
    _ ≤ (θ / L * ‖gradient f x‖) * ‖gradient f x‖ + L / 2 * (θ / L * ‖gradient f x‖) ^ 2 :=
      add_le_add hlin hquad
    _ = (θ + θ ^ 2 / 2) / L * ‖gradient f x‖ ^ 2 := by
      field_simp [hL.ne']

/-- **Pointwise robust increase bound on the clipped scale.** -/
theorem clippedSam_robustIncrease_le {f : H → ℝ} {L ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (x : H) :
    localRobustIncrease f ‖clippedSamPerturb f L ρ α θ x - x‖ x ≤
      (θ + θ ^ 2 / 2) / L * ‖gradient f x‖ ^ 2 :=
  clippedSam_robustIncrease_le_of_le hL le_rfl hsmooth hρ hθ x

/-- **Vanishing robust increase along clipped iterates (`L ≤ Lhat`).** -/
theorem clippedSam_robustIncrease_tendsto_zero_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Tendsto (fun k ↦
      localRobustIncrease f
        ‖clippedSamPerturb f Lhat ρ α θ (clippedSamIter f Lhat h ρ α θ x₀ k) -
          clippedSamIter f Lhat h ρ α θ x₀ k‖
        (clippedSamIter f Lhat h ρ α θ x₀ k))
      atTop (𝓝 0) := by
  have hsq :
      Tendsto (fun k ↦ ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2) atTop (𝓝 0) :=
    (clippedSam_summable_sq_of_le (α := α)
      hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀).tendsto_atTop_zero
  have hrhs :
      Tendsto (fun k ↦
        (θ + θ ^ 2 / 2) / L * ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2)
        atTop (𝓝 0) := by
    simpa using hsq.const_mul ((θ + θ ^ 2 / 2) / L)
  exact squeeze_zero
    (fun _ ↦ localRobustIncrease_nonneg (norm_nonneg _) f _)
    (fun _ ↦ clippedSam_robustIncrease_le_of_le hL hLLhat hsmooth hρ hθ0.le _)
    hrhs

/-- **Vanishing robust increase along clipped iterates.** -/
theorem clippedSam_robustIncrease_tendsto_zero {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Tendsto (fun k ↦
      localRobustIncrease f
        ‖clippedSamPerturb f L ρ α θ (clippedSamIter f L h ρ α θ x₀ k) -
          clippedSamIter f L h ρ α θ x₀ k‖
        (clippedSamIter f L h ρ α θ x₀ k))
      atTop (𝓝 0) :=
  clippedSam_robustIncrease_tendsto_zero_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀

/-- **Robust increase bound and limit on the clipped scale (`L ≤ Lhat`).** -/
theorem clippedSam_robust_sharpness_of_le {f : H → ℝ} {L Lhat h ρ α θ : ℝ}
    (hL : 0 < L) (hLLhat : L ≤ Lhat) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    (∀ k,
      localRobustIncrease f
        ‖clippedSamPerturb f Lhat ρ α θ (clippedSamIter f Lhat h ρ α θ x₀ k) -
          clippedSamIter f Lhat h ρ α θ x₀ k‖
        (clippedSamIter f Lhat h ρ α θ x₀ k) ≤
        (θ + θ ^ 2 / 2) / L * ‖gradient f (clippedSamIter f Lhat h ρ α θ x₀ k)‖ ^ 2) ∧
    Tendsto (fun k ↦
      localRobustIncrease f
        ‖clippedSamPerturb f Lhat ρ α θ (clippedSamIter f Lhat h ρ α θ x₀ k) -
          clippedSamIter f Lhat h ρ α θ x₀ k‖
        (clippedSamIter f Lhat h ρ α θ x₀ k))
      atTop (𝓝 0) :=
  ⟨fun _ ↦ clippedSam_robustIncrease_le_of_le hL hLLhat hsmooth hρ hθ0.le _,
   clippedSam_robustIncrease_tendsto_zero_of_le hL hLLhat hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀⟩

/-- **Robust increase bound and limit on the clipped scale.** -/
theorem clippedSam_robust_sharpness {f : H → ℝ} {L h ρ α θ : ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    (∀ k,
      localRobustIncrease f
        ‖clippedSamPerturb f L ρ α θ (clippedSamIter f L h ρ α θ x₀ k) -
          clippedSamIter f L h ρ α θ x₀ k‖
        (clippedSamIter f L h ρ α θ x₀ k) ≤
        (θ + θ ^ 2 / 2) / L * ‖gradient f (clippedSamIter f L h ρ α θ x₀ k)‖ ^ 2) ∧
    Tendsto (fun k ↦
      localRobustIncrease f
        ‖clippedSamPerturb f L ρ α θ (clippedSamIter f L h ρ α θ x₀ k) -
          clippedSamIter f L h ρ α θ x₀ k‖
        (clippedSamIter f L h ρ α θ x₀ k))
      atTop (𝓝 0) :=
  clippedSam_robust_sharpness_of_le hL le_rfl hsmooth hbdd hρ hθ0 hθ1 hh0 hhL x₀

end

end Papers.arxiv_2608_06692

end
