module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2606_01827.DeterministicStepsize

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Deterministic Convergence Guarantees for USAM

Formalization of Section 3.1 and the deterministic convergence
proofs of Appendix D.1 of *Adaptive Sharpness-Aware
Minimization with a Polyak-type Step size* (`arXiv:2606.01827`), including linear convergence
under strong convexity, $\mathcal{O}(1 / T)$ Cesàro convergence in
the convex regime, monotonicity of the convergence bounds in the
sharpness radius $\rho$, and summable optimality gaps and vanishing gradients under decreasing
sharpness radii.

## Main declarations

- Section 3.1 convergence theorems:
  `Papers.arxiv_2606_01827.usamDetPolyak_stronglyConvex_rate`,
  `Papers.arxiv_2606_01827.usamDetPolyak_convex_rate`,
  `Papers.arxiv_2606_01827.usamDetPolyak_convex_bound_mono_rho`,
  `Papers.arxiv_2606_01827.usamDetPolyak_convex_bound_strictMono_rho`,
  `Papers.arxiv_2606_01827.usamDetPolyak_stronglyConvex_factor_mono_rho`,
  `Papers.arxiv_2606_01827.usamDetPolyak_stronglyConvex_factor_strictMono_rho`,
  `Papers.arxiv_2606_01827.usamDetPolyak_summable_of_tendsto_zero`,
  `Papers.arxiv_2606_01827.usamDetPolyak_tendsto_min_of_tendsto_zero`,
  `Papers.arxiv_2606_01827.usamDetPolyak_tendsto_grad_zero_of_tendsto_zero`.

## Source correspondence

Formalizes Section 3.1 (`\label{sec:convergence-det}`, Remark 3.3 on the effect of the sharpness
radius)
and Appendix D.1 of `main.tex`
(`arXiv:2606.01827`).

## Formalization Notes

In `\label{thm:det-convex}`, the paper writes `\rho \le 1 / L` while dividing by
`(1 - L * \rho)^2` in the convergence bound (whereas the remark on the effect of the sharpness
radius in Section `\label{sec:convergence-det}` notes `\rho \in [0, 1 / L)`). Theorem
`Papers.arxiv_2606_01827.usamDetPolyak_convex_rate` requires `ρ < 1 / L`, and `Counterexamples`
provides a compiling counterexample at the endpoint `ρ = 1 / L`.
-/

public section

open Filter Finset Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_01827

section DeterministicConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Deterministic linear convergence for strongly convex objectives**: if `f` is
`μ`-strongly convex (`0 < μ`) and `L`-smooth (`0 < L`), `xStar` minimizes `f`, and
`0 ≤ ρ ≤ 1 / L`, then for all `t : ℕ`:
`‖x^t - xStar‖ ^ 2 ≤ (1 - μ * (1 - L * ρ) ^ 2 / (4 * L)) ^ t * ‖x₀ - xStar‖ ^ 2`. -/
theorem usamDetPolyak_stronglyConvex_rate {μ L ρ : ℝ} {f : E → ℝ} (x₀ : E)
    (hμ : 0 < μ) (hL : 0 < L) (hf_sc : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L) (t : ℕ) :
    ‖usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ t - xStar‖ ^ 2 ≤
      (1 - μ * (1 - L * ρ) ^ 2 / (4 * L)) ^ t * ‖x₀ - xStar‖ ^ 2 := by
  by_cases hsub : Subsingleton E
  · have hsub1 : usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ t - xStar = 0 :=
      sub_eq_zero.mpr (Subsingleton.elim _ _)
    have hsub0 : x₀ - xStar = 0 := sub_eq_zero.mpr (Subsingleton.elim _ _)
    simp [hsub1, hsub0]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf_sc.mono hμ.le)
    have hμL : μ ≤ L := hf_sc.le_of_hasLipschitzGrad hsmooth
    have hLρ : L * ρ ≤ 1 := (le_div_iff₀' hL).mp hρL
    have h1_nn : 0 ≤ 1 - L * ρ := sub_nonneg.mpr hLρ
    have h1_le : 1 - L * ρ ≤ 1 := by linarith [mul_nonneg hL.le hρ0]
    have hsq_le : (1 - L * ρ) ^ 2 ≤ 1 := by nlinarith
    have hfac_nn : 0 ≤ 1 - μ * (1 - L * ρ) ^ 2 / (4 * L) := by
      have hle : μ * (1 - L * ρ) ^ 2 ≤ L * 1 :=
        mul_le_mul hμL hsq_le (sq_nonneg _) hL.le
      have hdiv : μ * (1 - L * ρ) ^ 2 / (4 * L) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hL) (by norm_num)]
        linarith
      linarith
    have hone : ∀ k : ℕ,
        ‖usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ (k + 1) - xStar‖ ^ 2 ≤
          (1 - μ * (1 - L * ρ) ^ 2 / (4 * L)) *
            ‖usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ k - xStar‖ ^ 2 := fun k ↦ by
      have hdesc := usamDetPolyakIter_descent x₀ hL hf_conv hsmooth hmin
        (fun _ ↦ hρ0) (fun _ ↦ hρL) k
      have hqg := strongConvex_quadratic_growth hf_sc hmin
        (usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ k)
      have hmul := mul_le_mul_of_nonneg_left hqg
        (div_nonneg (sq_nonneg (1 - L * ρ)) (mul_pos two_pos hL).le)
      have hident : (1 - L * ρ) ^ 2 / (2 * L) *
          (μ / 2 * ‖usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ k - xStar‖ ^ 2) =
          μ * (1 - L * ρ) ^ 2 / (4 * L) *
            ‖usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀ k - xStar‖ ^ 2 := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring
      linarith
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' _ k, mul_assoc]
      exact (hone k).trans (mul_le_mul_of_nonneg_left ih hfac_nn)

/-- **Deterministic $\mathcal{O}(1 / T)$ convergence for convex objectives**: if `f` is convex
and `L`-smooth (`0 < L`), `xStar` minimizes `f`, `0 ≤ ρ < 1 / L`, and `1 ≤ T`, then
`f (cesaroAvg (usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀) T) - f xStar ≤`
`2 * L * ‖x₀ - xStar‖ ^ 2 / (T * (1 - L * ρ) ^ 2)`. -/
theorem usamDetPolyak_convex_rate {L ρ : ℝ} {f : E → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L)
    {T : ℕ} (hT : 1 ≤ T) :
    f (cesaroAvg (usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀) T) - f xStar ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / (T * (1 - L * ρ) ^ 2) := by
  set x := usamDetPolyakIter f (f xStar) (fun _ ↦ ρ) x₀
  have h1_pos : 0 < 1 - L * ρ := sub_pos.mpr ((lt_div_iff₀' hL).mp hρL)
  have hcoeff_pos : 0 < (1 - L * ρ) ^ 2 / (2 * L) :=
    div_pos (sq_pos_of_pos h1_pos) (mul_pos two_pos hL)
  have hsum_step : ∑ t ∈ Finset.range T,
      ((1 - L * ρ) ^ 2 / (2 * L) * (f (x t) - f xStar)) ≤
      ∑ t ∈ Finset.range T, (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hdesc := usamDetPolyakIter_descent x₀ hL hf_conv hsmooth hmin
      (fun _ ↦ hρ0) (fun _ ↦ hρL.le) t
    linarith
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ ‖x t - xStar‖ ^ 2) T] at hsum_step
  have hsum_le : (1 - L * ρ) ^ 2 / (2 * L) * ∑ t ∈ Finset.range T, (f (x t) - f xStar) ≤
      ‖x₀ - xStar‖ ^ 2 := by
    have hzero : x 0 = x₀ := usamDetPolyakIter_zero f (f xStar) (fun _ ↦ ρ) x₀
    rw [hzero] at hsum_step
    linarith [sq_nonneg ‖x T - xStar‖]
  have hj := convexOn_apply_cesaroAvg_le hf_conv x hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have havg_sub : f (cesaroAvg x T) - f xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t) - f xStar) := by
    have hconst : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, f xStar = f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hconst]
    exact sub_le_sub_right hj (f xStar)
  have hsum_gap : ∑ t ∈ Finset.range T, (f (x t) - f xStar) ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / (1 - L * ρ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_pos two_pos hL).le
    have hlhs : 2 * L * ((1 - L * ρ) ^ 2 / (2 * L) *
        ∑ t ∈ Finset.range T, (f (x t) - f xStar)) =
        (∑ t ∈ Finset.range T, (f (x t) - f xStar)) * (1 - L * ρ) ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
    linarith
  calc f (cesaroAvg x T) - f xStar
      ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t) - f xStar) := havg_sub
    _ ≤ (T : ℝ)⁻¹ * (2 * L * ‖x₀ - xStar‖ ^ 2 / (1 - L * ρ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_gap (inv_nonneg.mpr hT_pos.le)
    _ = 2 * L * ‖x₀ - xStar‖ ^ 2 / (T * (1 - L * ρ) ^ 2) := by
        rw [inv_mul_eq_div, div_div, mul_comm ((1 - L * ρ) ^ 2) (T : ℝ)]

/-- For fixed `0 < L`, `1 ≤ T`, and `0 ≤ C`, the convex convergence bound
`2 * L * C / (T * (1 - L * ρ) ^ 2)` is nondecreasing in `ρ` for `ρ₁ ≤ ρ₂ < 1 / L`. -/
theorem usamDetPolyak_convex_bound_mono_rho {L C : ℝ} {T : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hT : 1 ≤ T) {ρ₁ ρ₂ : ℝ}
    (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1 / L) :
    2 * L * C / (T * (1 - L * ρ₁) ^ 2) ≤ 2 * L * C / (T * (1 - L * ρ₂) ^ 2) := by
  have h1_pos₂ : 0 < 1 - L * ρ₂ := sub_pos.mpr ((lt_div_iff₀' hL).mp hρ₂)
  have hle_1 : 1 - L * ρ₂ ≤ 1 - L * ρ₁ := by
    have : L * ρ₁ ≤ L * ρ₂ := mul_le_mul_of_nonneg_left hρ₁₂ hL.le
    linarith
  have hsq : (1 - L * ρ₂) ^ 2 ≤ (1 - L * ρ₁) ^ 2 := pow_le_pow_left₀ h1_pos₂.le hle_1 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (T : ℝ) * (1 - L * ρ₂) ^ 2 := mul_pos hT_pos (sq_pos_of_pos h1_pos₂)
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_pos two_pos hL).le hC) hden_pos
    (mul_le_mul_of_nonneg_left hsq hT_pos.le)

/-- For fixed `0 < L`, `1 ≤ T`, and `0 < C`, the convex convergence bound
`2 * L * C / (T * (1 - L * ρ) ^ 2)` is strictly increasing in `ρ` for `ρ₁ < ρ₂ < 1 / L`. -/
theorem usamDetPolyak_convex_bound_strictMono_rho {L C : ℝ} {T : ℕ}
    (hL : 0 < L) (hC : 0 < C) (hT : 1 ≤ T) {ρ₁ ρ₂ : ℝ}
    (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1 / L) :
    2 * L * C / (T * (1 - L * ρ₁) ^ 2) < 2 * L * C / (T * (1 - L * ρ₂) ^ 2) := by
  have h1_pos₂ : 0 < 1 - L * ρ₂ := sub_pos.mpr ((lt_div_iff₀' hL).mp hρ₂)
  have hlt_1 : 1 - L * ρ₂ < 1 - L * ρ₁ := by
    have : L * ρ₁ < L * ρ₂ := mul_lt_mul_of_pos_left hρ₁₂ hL
    linarith
  have hsq : (1 - L * ρ₂) ^ 2 < (1 - L * ρ₁) ^ 2 := pow_lt_pow_left₀ hlt_1 h1_pos₂.le two_ne_zero
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (T : ℝ) * (1 - L * ρ₂) ^ 2 := mul_pos hT_pos (sq_pos_of_pos h1_pos₂)
  exact div_lt_div_of_pos_left (mul_pos (mul_pos two_pos hL) hC) hden_pos
    (mul_lt_mul_of_pos_left hsq hT_pos)

/-- For `0 ≤ μ` and `0 < L`, the strongly convex contraction factor
`1 - μ * (1 - L * ρ) ^ 2 / (4 * L)` is nondecreasing in `ρ` for `ρ₁ ≤ ρ₂ ≤ 1 / L`. -/
theorem usamDetPolyak_stronglyConvex_factor_mono_rho {μ L : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) {ρ₁ ρ₂ : ℝ}
    (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1 / L) :
    1 - μ * (1 - L * ρ₁) ^ 2 / (4 * L) ≤ 1 - μ * (1 - L * ρ₂) ^ 2 / (4 * L) := by
  have h1_nn₂ : 0 ≤ 1 - L * ρ₂ := sub_nonneg.mpr ((le_div_iff₀' hL).mp hρ₂)
  have hle_1 : 1 - L * ρ₂ ≤ 1 - L * ρ₁ := by
    have : L * ρ₁ ≤ L * ρ₂ := mul_le_mul_of_nonneg_left hρ₁₂ hL.le
    linarith
  have hsq : (1 - L * ρ₂) ^ 2 ≤ (1 - L * ρ₁) ^ 2 := pow_le_pow_left₀ h1_nn₂ hle_1 2
  have hdiv : μ * (1 - L * ρ₂) ^ 2 / (4 * L) ≤ μ * (1 - L * ρ₁) ^ 2 / (4 * L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hμ) (mul_pos (by norm_num) hL).le
  linarith

/-- For `0 < μ` and `0 < L`, the strongly convex contraction factor
`1 - μ * (1 - L * ρ) ^ 2 / (4 * L)` is strictly increasing in `ρ` for `ρ₁ < ρ₂ ≤ 1 / L`. -/
theorem usamDetPolyak_stronglyConvex_factor_strictMono_rho {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) {ρ₁ ρ₂ : ℝ}
    (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ ≤ 1 / L) :
    1 - μ * (1 - L * ρ₁) ^ 2 / (4 * L) < 1 - μ * (1 - L * ρ₂) ^ 2 / (4 * L) := by
  have h1_nn₂ : 0 ≤ 1 - L * ρ₂ := sub_nonneg.mpr ((le_div_iff₀' hL).mp hρ₂)
  have hlt_1 : 1 - L * ρ₂ < 1 - L * ρ₁ := by
    have : L * ρ₁ < L * ρ₂ := mul_lt_mul_of_pos_left hρ₁₂ hL
    linarith
  have hsq : (1 - L * ρ₂) ^ 2 < (1 - L * ρ₁) ^ 2 := pow_lt_pow_left₀ hlt_1 h1_nn₂ two_ne_zero
  have hdiv : μ * (1 - L * ρ₂) ^ 2 / (4 * L) < μ * (1 - L * ρ₁) ^ 2 / (4 * L) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq hμ) (mul_pos (by norm_num) hL)
  linarith

/-- **Decreasing radius implies summable optimality gaps**: if `f` is convex and `L`-smooth
(`0 < L`), `xStar` minimizes `f`, and `ρ : ℕ → ℝ` satisfies `0 ≤ ρ t`, `Antitone ρ`, and
`Tendsto ρ atTop (𝓝 0)`, then
`Summable (fun t ↦ f (usamDetPolyakIter f (f xStar) ρ x₀ t) - f xStar)`. -/
theorem usamDetPolyak_summable_of_tendsto_zero {L : ℝ} {f : E → ℝ} {ρ : ℕ → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρ_anti : Antitone ρ) (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    Summable (fun t ↦ f (usamDetPolyakIter f (f xStar) ρ x₀ t) - f xStar) := by
  set x := usamDetPolyakIter f (f xStar) ρ x₀
  have hpos : 0 < 1 / (2 * L) := div_pos one_pos (mul_pos two_pos hL)
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp hρ_lim) (1 / (2 * L)) hpos
  have ht₀_le : ρ t₀ ≤ 1 / (2 * L) := by
    have hdist := ht₀ t₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 t₀)] at hdist
    exact hdist.le
  have hρ_tail : ∀ t ≥ t₀, ρ t ≤ 1 / (2 * L) := fun t ht ↦ (hρ_anti ht).trans ht₀_le
  have hρ_le_L : ∀ t ≥ t₀, ρ t ≤ 1 / L := fun t ht ↦ by
    have h1 : ρ t ≤ 1 / (2 * L) := hρ_tail t ht
    have h2 : 1 / (2 * L) ≤ 1 / L := by
      rw [one_div, one_div]
      exact inv_anti₀ hL (by linarith)
    exact h1.trans h2
  have hcoeff_ge : ∀ t ≥ t₀, 1 / (8 * L) ≤ (1 - L * ρ t) ^ 2 / (2 * L) := fun t ht ↦ by
    have hLρ : L * ρ t ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hρ_tail t ht) hL.le
      have hcancel : L * (1 / (2 * L)) = 1 / 2 := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
      linarith
    have h1_ge : (1 / 2 : ℝ) ≤ 1 - L * ρ t := by linarith
    have hsq_ge : (1 / 4 : ℝ) ≤ (1 - L * ρ t) ^ 2 := by nlinarith
    calc 1 / (8 * L) = (1 / 4 : ℝ) / (2 * L) := by
          have hL0 : L ≠ 0 := hL.ne'
          field_simp
          norm_num
      _ ≤ (1 - L * ρ t) ^ 2 / (2 * L) :=
          div_le_div_of_nonneg_right hsq_ge (mul_pos two_pos hL).le
  have htail_sum : Summable (fun k ↦ f (x (t₀ + k)) - f xStar) := by
    refine summable_of_sum_range_le (c := 8 * L * ‖x t₀ - xStar‖ ^ 2)
      (fun k ↦ sub_nonneg.mpr (hmin (mem_univ _))) fun N ↦ ?_
    have hstep_t : ∀ k : ℕ, 1 / (8 * L) * (f (x (t₀ + k)) - f xStar) ≤
        ‖x (t₀ + k) - xStar‖ ^ 2 - ‖x (t₀ + (k + 1)) - xStar‖ ^ 2 := fun k ↦ by
      have hkt : t₀ ≤ t₀ + k := Nat.le_add_right t₀ k
      have hdesc := usamDetPolyakStep_descent hL hf_conv hsmooth hmin
        (hρ0 (t₀ + k)) (hρ_le_L (t₀ + k) hkt) (x (t₀ + k))
      have hx_succ : usamDetPolyakStep f (f xStar) (ρ (t₀ + k)) (x (t₀ + k)) =
          x (t₀ + (k + 1)) := by
        rw [← Nat.add_assoc]
        exact (usamDetPolyakIter_succ f (f xStar) ρ x₀ (t₀ + k)).symm
      rw [hx_succ] at hdesc
      have hgap_nn : 0 ≤ f (x (t₀ + k)) - f xStar := sub_nonneg.mpr (hmin (mem_univ _))
      have hmul := mul_le_mul_of_nonneg_right (hcoeff_ge (t₀ + k) hkt) hgap_nn
      linarith
    have hsum_le : ∑ k ∈ Finset.range N, (1 / (8 * L) * (f (x (t₀ + k)) - f xStar)) ≤
        ∑ k ∈ Finset.range N,
          (‖x (t₀ + k) - xStar‖ ^ 2 - ‖x (t₀ + (k + 1)) - xStar‖ ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ hstep_t k
    rw [← Finset.mul_sum,
      Finset.sum_range_sub' (fun k ↦ ‖x (t₀ + k) - xStar‖ ^ 2) N, Nat.add_zero] at hsum_le
    have hmul8 : 1 / (8 * L) * ∑ k ∈ Finset.range N, (f (x (t₀ + k)) - f xStar) ≤
        ‖x t₀ - xStar‖ ^ 2 := by
      linarith [sq_nonneg ‖x (t₀ + N) - xStar‖]
    have hmul' := mul_le_mul_of_nonneg_left hmul8 (by positivity : (0 : ℝ) ≤ 8 * L)
    have hL0 : L ≠ 0 := hL.ne'
    have hlhs : 8 * L * (1 / (8 * L) * ∑ k ∈ Finset.range N, (f (x (t₀ + k)) - f xStar)) =
        ∑ k ∈ Finset.range N, (f (x (t₀ + k)) - f xStar) := by
      field_simp
    linarith
  exact (summable_nat_add_iff t₀).mp (htail_sum.congr fun k ↦ by rw [Nat.add_comm k t₀])

/-- **Decreasing radius implies convergence of function values to `f xStar`**: under the
assumptions of `usamDetPolyak_summable_of_tendsto_zero`, the function values along the
deterministic USAM trajectory converge to `f xStar`. -/
theorem usamDetPolyak_tendsto_min_of_tendsto_zero {L : ℝ} {f : E → ℝ} {ρ : ℕ → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρ_anti : Antitone ρ) (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun t ↦ f (usamDetPolyakIter f (f xStar) ρ x₀ t)) atTop (𝓝 (f xStar)) := by
  have hgap := (usamDetPolyak_summable_of_tendsto_zero x₀ hL hf_conv hsmooth hmin hρ0 hρ_anti
    hρ_lim).tendsto_atTop_zero
  simpa using hgap.add_const (f xStar)

/-- **Decreasing radius implies vanishing gradients**: along the deterministic USAM trajectory
with `ρ t → 0`, `Summable (fun t ↦ ‖∇ f (x^t)‖ ^ 2)` and
`Tendsto (fun t ↦ ‖∇ f (x^t)‖) atTop (𝓝 0)`. -/
theorem usamDetPolyak_tendsto_grad_zero_of_tendsto_zero {L : ℝ} {f : E → ℝ} {ρ : ℕ → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρ_anti : Antitone ρ) (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    Summable (fun t ↦ ‖∇ f (usamDetPolyakIter f (f xStar) ρ x₀ t)‖ ^ 2) ∧
      Tendsto (fun t ↦ ‖∇ f (usamDetPolyakIter f (f xStar) ρ x₀ t)‖) atTop (𝓝 0) := by
  set x := usamDetPolyakIter f (f xStar) ρ x₀
  have hsum_gap := usamDetPolyak_summable_of_tendsto_zero x₀ hL hf_conv hsmooth hmin hρ0 hρ_anti
    hρ_lim
  have hle : ∀ t, ‖∇ f (x t)‖ ^ 2 ≤ 2 * L * (f (x t) - f xStar) := fun t ↦ by
    have hself := smooth_grad_self_bound hL hsmooth hmin (x t)
    have h2L : 0 < 2 * L := mul_pos two_pos hL
    rw [one_div, inv_mul_le_iff₀ h2L] at hself
    linarith
  have hsum_grad : Summable (fun t ↦ ‖∇ f (x t)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hsum_gap.mul_left (2 * L))
  have hsq_lim : Tendsto (fun t ↦ ‖∇ f (x t)‖ ^ 2) atTop (𝓝 0) := hsum_grad.tendsto_atTop_zero
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖∇ f (x t)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  refine ⟨hsum_grad, ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end DeterministicConvergence

end Papers.arxiv_2606_01827
