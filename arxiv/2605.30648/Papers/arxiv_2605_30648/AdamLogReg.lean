module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.ExamplesBinaryBandit
public import Papers.arxiv_2605_30648.RMSProp
public import Papers.arxiv_2605_30648.GeneralNUS
public import Papers.arxiv_2605_30648.Adam

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear Convergence of Adam on Separable Logistic Regression

Formalizes `thm:adam-logreg` (`Appendix/Adam-Proofs.tex:106-217`, referenced in
`Sections/RMS-Adam.tex:149`) of `arXiv:2605.30648v1` under standard Lean axioms.

## Main declarations

- `adam_logreg_convergence`: linear convergence of constant step-size Adam (`m₀ = g₁`, `δ = 0`,
  `0 ≤ β₁ ≤ β₂ < 1`) from `θ₁ = 0` on linearly separable binary logistic regression using a
  single constant step size `η = Θ(γ_∞ / H₁)`, proved via `(0, H₁ / γ_∞)`-GNUS
  (`logisticLoss_isGNUS`, `gnus_rms_ratio_bound`, `adam_descent_gnus`, `adam_mom_bound_gnus`)
  with total complexity `O((H₁ / γ_∞²) (n² + ln(ln 2 / (n ε))))`.
- `binaryMargin_one_le_top`, `adam_logreg_convergence_l1_margin`: comparison `γ₁ ≤ γ_∞` and
  corresponding corollary in terms of `γ₁ = binaryMargin 1 x y`.
- `adam_logreg_assumptions_jointly_satisfiable`: non-vacuity witness showing separable labels,
  positive `ℓ_∞` and `ℓ₁` margins, `0 ≤ β₁ ≤ β₂ < 1`, and an `IsAdamTrajectory` starting at `0`
  are jointly satisfiable on a non-trivial dataset.
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### 1. Margin Bounds and Stepwise Gradient Descent via GNUS -/

section Helpers

variable {n : ℕ} {ι : Type*} [Fintype ι]

private lemma binaryMargin_le_sqrt_H₁ [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep : 0 < binaryMargin p x y) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
    0 < H₁ ∧ binaryMargin p x y ≤ Real.sqrt H₁ := by
  intro H₁
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hH₁_nn : 0 ≤ H₁ :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  have hS_ub : ∀ b ∈ ((fun u : EuclideanSpace ℝ ι ↦
      (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
        {u | lpNorm p u ≤ 1}), b ≤ Real.sqrt H₁ := by
    rintro _ ⟨u, hu, rfl⟩
    refine (Finset.inf'_le _ (mem_univ (0 : Fin n))).trans ?_
    have hy0 : |y 0| = 1 := by rcases hy 0 with h | h <;> simp [h]
    calc y 0 * ⟪x 0, u⟫ ≤ |y 0 * ⟪x 0, u⟫| := le_abs_self _
      _ = |⟪u, x 0⟫| := by rw [abs_mul, hy0, one_mul, real_inner_comm]
      _ ≤ lpNorm p u * lpNorm q (x 0) := abs_inner_le_lpNorm_mul_lpNorm hpq u (x 0)
      _ ≤ 1 * lpNorm q (x 0) := mul_le_mul_of_nonneg_right hu (lpNorm_nonneg hq1 _)
      _ ≤ Real.sqrt H₁ := by
          rw [one_mul, ← Real.sqrt_sq (lpNorm_nonneg hq1 (x 0))]
          exact Real.sqrt_le_sqrt (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  have hS_ne : ((fun u : EuclideanSpace ℝ ι ↦
      (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
        {u | lpNorm p u ≤ 1}).Nonempty :=
    ⟨_, ⟨0, by simp [lpNorm_zero p hp1], rfl⟩⟩
  have hle : binaryMargin p x y ≤ Real.sqrt H₁ := by
    rw [binaryMargin_def]; exact csSup_le hS_ne hS_ub
  have hsqrt_pos : 0 < Real.sqrt H₁ := hsep.trans_le hle
  have hH₁_pos : 0 < H₁ := by
    rcases eq_or_lt_of_le hH₁_nn with h0 | hpos
    · rw [← h0, Real.sqrt_zero] at hsqrt_pos; exact absurd hsqrt_pos (lt_irrefl 0)
    · exact hpos
  exact ⟨hH₁_pos, hle⟩

private lemma sum_Icc_rev_logreg (φ : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, φ (t - s) = ∑ j ∈ Finset.range t, φ j := by
  refine Finset.sum_bij (fun s _ ↦ t - s) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hs; omega
  · intro s₁ h₁ s₂ h₂ h
    have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
  · intro j hj; refine ⟨t - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
    · rw [Finset.mem_range] at hj; omega
  · intro _ _; rfl

private lemma geom_sum_range_le_inv_logreg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq, one_div, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1mr.le

private lemma exists_adam_exp_slack_logreg {β₁ β₂ : ℝ} (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    ∃ a > 0, Real.sqrt β₂ * Real.exp a < 1 ∧ Real.sqrt β₁ * Real.exp a ≤ 1 := by
  let b : ℝ := max (Real.sqrt β₂) (1 / 2)
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb_lt1 : b < 1 :=
    max_lt (by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hβ₂) (by norm_num)
  let a : ℝ := Real.log (1 / Real.sqrt b)
  have hsqb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsqb_lt1 : Real.sqrt b < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hb_lt1
  have h2_lt : Real.sqrt β₂ * Real.exp a < 1 := by
    rw [Real.exp_log (div_pos zero_lt_one hsqb_pos)]
    calc Real.sqrt β₂ * (1 / Real.sqrt b) ≤ b * (1 / Real.sqrt b) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hsqb_pos.le)
      _ = Real.sqrt b := by
          rw [mul_one_div, div_eq_iff hsqb_pos.ne', Real.mul_self_sqrt hb_pos.le]
      _ < 1 := hsqb_lt1
  exact ⟨a, Real.log_pos ((one_lt_div hsqb_pos).mpr hsqb_lt1), h2_lt,
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hβ₁₂) (Real.exp_nonneg a)).trans h2_lt.le⟩

private lemma adam_logreg_step_grad_descent [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep : 0 < binaryMargin ∞ x y)
    {β₁ β₂ a η : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hβ₂a : Real.sqrt β₂ * Real.exp a < 1) (hβ₁a : Real.sqrt β₁ * Real.exp a ≤ 1)
    (hη_pos : 0 < η) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm 1 (x i)) ^ 2
    let γ : ℝ := binaryMargin ∞ x y
    let L₁ : ℝ := H₁ / γ
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
    let C₂ : ℝ := (1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂)
    L₁ * (η * B) ≤ 1 → L₁ * (η * B) ≤ a → L₁ * η * (B ^ 2 + C₁) ≤ C₂ / 2 →
      ∀ {θ : ℕ → EuclideanSpace ℝ ι},
        IsAdamTrajectory (logisticLoss x y) β₁ β₂ 0 (fun _ ↦ η) θ →
        ∀ t : ℕ, 1 ≤ t →
          logisticLoss x y (θ (t + 1)) ≤
            logisticLoss x y (θ t) - (η * C₂ / 2) * lpNorm 1 (gradient (logisticLoss x y) (θ t)) :=
  by
  intro H₁ γ L₁ B C₁ C₂ hη_small hη_a hη_quad θ htraj t ht
  obtain ⟨hH₁_pos, _⟩ := binaryMargin_le_sqrt_H₁ ENNReal.HolderConjugate.top_one x y hy hsep
  have hL₁_pos : 0 < L₁ := div_pos hH₁_pos hsep
  have hfc2 := logisticLoss_isNonnegC2 x y
  have hgnus := logisticLoss_isGNUS ENNReal.HolderConjugate.top_one x y hy hsep
  have hsq2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂)
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hB_pos : 0 < B := div_pos zero_lt_one hsq2_pos
  have hC₂_pos : 0 < C₂ := div_pos (sub_pos.mpr hβ₂a) hsq2_pos
  have hη_exp : Real.exp (L₁ * (η * B)) * Real.sqrt β₁ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hη_a) (Real.sqrt_nonneg β₁)).trans
      (by linarith [mul_comm (Real.exp a) (Real.sqrt β₁)])
  let g : ℕ → EuclideanSpace ℝ ι := fun k ↦ gradient (logisticLoss x y) (θ k)
  have hstep := isAdamTrajectory_iff.mp htraj
  have hdesc := (adam_descent_gnus hfc2 hgnus hβ₁ hβ₁₂ hβ₂ ht hη_pos.le hη_small (hstep t ht)).2
  have hinner_split :
      -⟪g t, adamDir β₁ β₂ 0 g t⟫ ≤
        (∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
          Real.sqrt (adamSecondMoment β₂ g t i)) - ⟪g t, rmsDir β₂ 0 g t⟫ := by
    have hinner : ⟪g t, adamDir β₁ β₂ 0 g t⟫ =
        (∑ i : ι, (g t).ofLp i * (adamFirstMoment β₁ g t i - (g t).ofLp i) /
          Real.sqrt (adamSecondMoment β₂ g t i)) + ⟪g t, rmsDir β₂ 0 g t⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, adamDir_ofLp, rmsDir_ofLp, add_zero]
      have hv_eq : adamSecondMoment β₂ g t i = rmsSecondMoment β₂ g t i := rfl
      rw [hv_eq]; ring
    rw [hinner, neg_add, sub_eq_add_neg, add_le_add_iff_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans_eq (abs_mul _ _)) (Real.sqrt_nonneg _)
  have hmom := adam_mom_bound_gnus hfc2 hgnus hβ₁ hβ₁₂ hβ₂ ht
    (fun s hs _ ↦ hstep s hs) (fun _ _ _ ↦ hη_pos.le) (fun _ _ _ ↦ hη_small) (fun _ _ _ ↦ hη_exp)
  have hgeom_mom : ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η ≤
      η / (1 - Real.sqrt β₁) := by
    rw [← Finset.sum_mul, sum_Icc_rev_logreg (fun j ↦ (Real.sqrt β₁) ^ j) (t - 1), div_eq_mul_inv,
      ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (geom_sum_range_le_inv_logreg (Real.sqrt_nonneg β₁) hsq1_lt (t - 1)) hη_pos.le
  have hLbar_nn : 0 ≤ 0 + L₁ * lpNorm 1 (g t) := by
    rw [zero_add]; exact mul_nonneg hL₁_pos.le (lpNorm_nonneg le_rfl _)
  have hterm1 : ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
      Real.sqrt (adamSecondMoment β₂ g t i) ≤ η * C₁ * (0 + L₁ * lpNorm 1 (g t)) := by
    refine hmom.trans (mul_le_mul_of_nonneg_right ?_ hLbar_nn)
    have hcoeff_nn : 0 ≤ β₁ * Real.exp 1 * B :=
      mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le
    calc (β₁ * Real.exp 1 * B *
            ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η) /
            Real.sqrt (1 - β₂)
        ≤ (β₁ * Real.exp 1 * B * (η / (1 - Real.sqrt β₁))) / Real.sqrt (1 - β₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_mom hcoeff_nn) hsq2_pos.le
      _ = η * C₁ := by dsimp [C₁]; field_simp [hsq2_pos.ne', sub_ne_zero.mpr hsq1_lt.ne']
  have hpre := rms_precond_bound ⟨hβ₁.trans hβ₁₂, hβ₂⟩ g ht
  have hterm2 : C₂ * lpNorm 1 (g t) ≤ ⟪g t, rmsDir β₂ 0 g t⟫ := by
    rcases eq_or_lt_of_le (lpNorm_nonneg (le_rfl : (1 : ℝ≥0∞) ≤ 1) (g t)) with hg0 | hg_pos
    · have hpre0 : 0 ≤ ⟪g t, rmsDir β₂ 0 g t⟫ := by simpa [← hg0] using hpre
      simpa [← hg0] using hpre0
    · have hstep_dist : ∀ s : ℕ, 1 ≤ s → s < t → lpNorm ∞ (θ s - θ (s + 1)) ≤ a / L₁ := by
        intro s hs _
        have hdiff : θ s - θ (s + 1) = η • adamDir β₁ β₂ 0 g s := by
          rw [hstep s hs]; abel
        rw [hdiff, lpNorm_smul le_top, abs_of_nonneg hη_pos.le]
        exact (mul_le_mul_of_nonneg_left (lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ g hs) hη_pos.le).trans
          ((le_div_iff₀ hL₁_pos).mpr (by linarith))
      have hrat := gnus_rms_ratio_bound hfc2 hgnus hL₁_pos ⟨hβ₁.trans hβ₁₂, hβ₂⟩ hβ₂a ht hstep_dist
      rw [zero_div, add_zero, div_self hg_pos.ne', one_mul] at hrat
      calc C₂ * lpNorm 1 (g t) = lpNorm 1 (g t) * C₂ := mul_comm _ _
        _ ≤ lpNorm 1 (g t) * (lpNorm 1 (g t) / (Real.sqrt (1 - β₂) *
              ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (g (t - j)))) :=
            mul_le_mul_of_nonneg_left hrat hg_pos.le
        _ = (lpNorm 1 (g t)) ^ 2 / (Real.sqrt (1 - β₂) *
              ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (g (t - j))) := by ring
        _ ≤ ⟪g t, rmsDir β₂ 0 g t⟫ := hpre
  have hcomb := mul_le_mul_of_nonneg_left (hinner_split.trans (sub_le_sub hterm1 hterm2)) hη_pos.le
  have hquad_le : (0 + L₁ * lpNorm 1 (g t)) * η ^ 2 * B ^ 2 +
      η * (η * C₁ * (0 + L₁ * lpNorm 1 (g t))) ≤ (η * C₂ / 2) * lpNorm 1 (g t) := by
    have heq : (0 + L₁ * lpNorm 1 (g t)) * η ^ 2 * B ^ 2 +
        η * (η * C₁ * (0 + L₁ * lpNorm 1 (g t))) =
        η * (L₁ * η * (B ^ 2 + C₁)) * lpNorm 1 (g t) := by ring
    rw [heq]
    calc η * (L₁ * η * (B ^ 2 + C₁)) * lpNorm 1 (g t)
        ≤ η * (C₂ / 2) * lpNorm 1 (g t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_quad hη_pos.le)
            (lpNorm_nonneg le_rfl _)
      _ = (η * C₂ / 2) * lpNorm 1 (g t) := by ring
  dsimp only [g, B, C₁, C₂, L₁, H₁, γ] at hdesc hcomb hquad_le ⊢
  linarith only [hdesc, hcomb, hquad_le]

end Helpers

/-! ### 2. Adam Convergence on Separable Logistic Regression (`thm:adam-logreg`) -/

section MainTheorem

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Linear convergence of constant-step-size Adam (`m₀ = g₁`, `δ = 0`, `0 ≤ β₁ ≤ β₂ < 1`) from
`θ₁ = 0` on linearly separable binary logistic regression (`\label{thm:adam-logreg}`,
`Appendix/Adam-Proofs.tex:106-217`), with total iteration complexity
`O((H₁ / γ_∞²) (n² + ln(ln 2 / (n ε))))` using a single constant step size `η = Θ(γ_∞ / H₁)`. -/
theorem adam_logreg_convergence [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep : 0 < binaryMargin ∞ x y)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm 1 (x i)) ^ 2
    let γ : ℝ := binaryMargin ∞ x y
    ∃ η > 0, ∃ C > 0,
      ∀ ε > 0, ∃ T : ℕ,
        (T : ℝ) ≤ C * (H₁ / γ ^ 2) *
          ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) + 2 ∧
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = 0 →
          IsAdamTrajectory (logisticLoss x y) β₁ β₂ 0 (fun _ ↦ η) θ →
            ∀ t : ℕ, T ≤ t → logisticLoss x y (θ (t + 1)) ≤ ε := by
  intro H₁ γ
  obtain ⟨hH₁_pos, hγ_le⟩ := binaryMargin_le_sqrt_H₁ ENNReal.HolderConjugate.top_one x y hy hsep
  have hsq2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂)
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  obtain ⟨a, ha_pos, hβ₂a, hβ₁a⟩ := exists_adam_exp_slack_logreg hβ₁₂ hβ₂
  let B : ℝ := 1 / Real.sqrt (1 - β₂); have hB_pos : 0 < B := div_pos zero_lt_one hsq2_pos
  let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le)
    (mul_nonneg hsq2_pos.le (sub_nonneg.mpr hsq1_lt.le))
  let Kq : ℝ := B ^ 2 + C₁
  have hKq_pos : 0 < Kq := add_pos_of_pos_of_nonneg (pow_pos hB_pos 2) hC₁_nn
  let C₂ : ℝ := (1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂)
  have hC₂_pos : 0 < C₂ := div_pos (sub_pos.mpr hβ₂a) hsq2_pos
  let cη : ℝ := min (min (1 / B) (a / B)) (C₂ / (2 * Kq))
  have hcη_pos : 0 < cη := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let η : ℝ := cη * (γ / H₁)
  have hη_pos : 0 < η := mul_pos hcη_pos (div_pos hsep hH₁_pos)
  let L₁ : ℝ := H₁ / γ; have hL₁_pos : 0 < L₁ := div_pos hH₁_pos hsep
  have hL₁_η : L₁ * η = cη := by
    rw [show L₁ * η = cη * ((H₁ * γ) / (H₁ * γ)) by dsimp [L₁, η]; ring,
      div_self (mul_ne_zero hH₁_pos.ne' hsep.ne'), mul_one]
  have hη_small : L₁ * (η * B) ≤ 1 := by
    rw [← mul_assoc, hL₁_η]
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      hB_pos.le).trans_eq (one_div_mul_cancel hB_pos.ne')
  have hη_a : L₁ * (η * B) ≤ a := by
    rw [← mul_assoc, hL₁_η]
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      hB_pos.le).trans_eq (div_mul_cancel₀ a hB_pos.ne')
  have hη_quad : L₁ * η * Kq ≤ C₂ / 2 := by
    rw [hL₁_η]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hKq_pos.le).trans_eq
      (by field_simp [hKq_pos.ne'])
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  let Δ : ℝ := η * C₂ * γ / (6 * n); have hΔ_pos : 0 < Δ := by positivity
  let T₁ : ℕ := Nat.ceil (Real.log 2 / Δ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Cconst : ℝ := max (6 * Real.log 2 / (cη * C₂)) (4 / (cη * C₂))
  have hCconst_pos : 0 < Cconst := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hT₁_le : (T₁ : ℝ) ≤ Cconst * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 + 1 := by
    have hceil := (Nat.ceil_lt_add_one (div_nonneg hlog2_pos.le hΔ_pos.le)).le
    have hΔ_eq : Real.log 2 / Δ = (6 * Real.log 2 / (cη * C₂)) * (H₁ / γ ^ 2) * (n : ℝ) := by
      dsimp [Δ, η]; field_simp [hsep.ne', hH₁_pos.ne', hn_pos.ne', hcη_pos.ne', hC₂_pos.ne']
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hdiv_le : Real.log 2 / Δ ≤ Cconst * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 := by
      rw [hΔ_eq]
      calc (6 * Real.log 2 / (cη * C₂)) * (H₁ / γ ^ 2) * (n : ℝ)
          ≤ Cconst * (H₁ / γ ^ 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hn_pos.le
        _ ≤ Cconst * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn_sq (by positivity)
    linarith
  refine ⟨η, hη_pos, Cconst, hCconst_pos, fun ε hε ↦ ?_⟩
  let A₂ : ℝ := η * C₂ * γ / 4; have hA₂_pos : 0 < A₂ := by positivity
  let T₂ : ℕ := if Real.log 2 / n ≤ ε then 0 else
    Nat.ceil ((1 / A₂) * Real.log ((Real.log 2 / n) / ε))
  refine ⟨T₁ + T₂, ?_, fun θ hθ1 htraj t htT ↦ ?_⟩
  · push_cast
    have hT₂_le : (T₂ : ℝ) ≤
        Cconst * (H₁ / γ ^ 2) * max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) + 1 := by
      dsimp [T₂]; split_ifs with hle
      · have hmax : 0 ≤ max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) := le_max_left 0 _
        simp only [Nat.cast_zero]; positivity
      · push Not at hle
        have hdiv_pos : 1 < Real.log 2 / ((n : ℝ) * ε) := by
          rw [one_lt_div (mul_pos hn_pos hε)]; rwa [lt_div_iff₀ hn_pos, mul_comm] at hle
        have hlog_pos : 0 < Real.log (Real.log 2 / ((n : ℝ) * ε)) := Real.log_pos hdiv_pos
        have hratio_eq : (Real.log 2 / n) / ε = Real.log 2 / ((n : ℝ) * ε) := by
          field_simp [hn_pos.ne', hε.ne']
        rw [hratio_eq]
        have hceil := (Nat.ceil_lt_add_one
          (mul_nonneg (one_div_nonneg.mpr hA₂_pos.le) hlog_pos.le)).le
        have hinv_le : 1 / A₂ ≤ Cconst * (H₁ / γ ^ 2) := by
          have heq : 1 / A₂ = (4 / (cη * C₂)) * (H₁ / γ ^ 2) := by
            dsimp [A₂, η]; field_simp [hsep.ne', hH₁_pos.ne', hcη_pos.ne', hC₂_pos.ne']
          rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hinv_le hlog_pos.le
        have hmax_eq : max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) =
            Real.log (Real.log 2 / ((n : ℝ) * ε)) := max_eq_right hlog_pos.le
        rw [hmax_eq]; linarith
    have hsum_eq : Cconst * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 +
        Cconst * (H₁ / γ ^ 2) * max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) =
        Cconst * (H₁ / γ ^ 2) *
          ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) := by ring
    linarith
  · have hstep_grad : ∀ m : ℕ, 1 ≤ m →
        logisticLoss x y (θ (m + 1)) ≤
          logisticLoss x y (θ m) - (η * C₂ / 2) * lpNorm 1 (gradient (logisticLoss x y) (θ m)) :=
      fun m hm ↦ adam_logreg_step_grad_descent x y hy hsep hβ₁ hβ₁₂ hβ₂ hβ₂a hβ₁a hη_pos
        hη_small hη_a hη_quad htraj m hm
    have hmono : ∀ m : ℕ, 1 ≤ m → logisticLoss x y (θ (m + 1)) ≤ logisticLoss x y (θ m) := by
      intro m hm
      have hst := hstep_grad m hm
      have hgnn := lpNorm_nonneg (le_rfl : (1 : ℝ≥0∞) ≤ 1) (gradient (logisticLoss x y) (θ m))
      have hdec_nn : 0 ≤ (η * C₂ / 2) * lpNorm 1 (gradient (logisticLoss x y) (θ m)) :=
        mul_nonneg (by positivity) hgnn
      linarith
    have hstep_mono : ∀ k m : ℕ, k ≤ m →
        logisticLoss x y (θ (m + 1)) ≤ logisticLoss x y (θ (k + 1)) := fun k m hkm ↦ by
      induction m, hkm using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (hmono (j + 1) (Nat.le_add_left 1 j)).trans ih
    have hf_0 : logisticLoss x y (θ 1) = Real.log 2 := by
      rw [hθ1, logisticLoss_def]
      simp only [inner_zero_right, mul_zero, neg_zero, Real.exp_zero, one_add_one_eq_two,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hn_pos.ne' (Real.log 2)
    have hT₁_hit : logisticLoss x y (θ (T₁ + 1)) ≤ Real.log 2 / n := by
      by_contra! hgt
      have hgt_all : ∀ k : ℕ, k ≤ T₁ → Real.log 2 / n < logisticLoss x y (θ (k + 1)) := fun k hk ↦
        hgt.trans_le (hstep_mono k T₁ hk)
      have hlin : ∀ m : ℕ, m ≤ T₁ → logisticLoss x y (θ (m + 1)) ≤ Real.log 2 - (m : ℝ) * Δ := by
        intro m hm; induction m with
        | zero => simpa using hf_0.le
        | succ k ih =>
          have hlg := logisticLoss_grad_lower_large ENNReal.HolderConjugate.top_one x y hsep
            (hgt_all k (Nat.le_of_succ_le hm))
          have hst := hstep_grad (k + 1) (Nat.le_add_left 1 k)
          have hmul := mul_le_mul_of_nonneg_left hlg (div_pos (mul_pos hη_pos hC₂_pos) two_pos).le
          have hΔ_eq : Δ = (η * C₂ / 2) * (γ / (3 * n)) := by dsimp [Δ, γ]; ring
          have hdec : logisticLoss x y (θ (k + 2)) ≤ logisticLoss x y (θ (k + 1)) - Δ := by
            dsimp [γ] at hΔ_eq; linarith
          have ih' := ih (Nat.le_of_succ_le hm)
          push_cast; linarith
      have hT₁_ge : Real.log 2 / Δ ≤ (T₁ : ℝ) := Nat.le_ceil _
      have hT₁_Δ : Real.log 2 ≤ (T₁ : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp hT₁_ge
      have hnonpos : logisticLoss x y (θ (T₁ + 1)) ≤ 0 := by linarith [hlin T₁ le_rfl]
      linarith [div_pos hlog2_pos hn_pos, hgt]
    have hafter_T₁ : ∀ m : ℕ, T₁ ≤ m → logisticLoss x y (θ (m + 1)) ≤ Real.log 2 / n :=
      fun m hm ↦ (hstep_mono T₁ m hm).trans hT₁_hit
    dsimp [T₂] at htT; split_ifs at htT with hle
    · exact (hafter_T₁ t htT).trans hle
    · push Not at hle
      have hA₂_lt1 : A₂ < 1 := by
        have hC₂_sq : C₂ ^ 2 ≤ Kq := by
          have hle1 : 1 - Real.sqrt β₂ * Real.exp a ≤ 1 := by
            linarith [mul_nonneg (Real.sqrt_nonneg β₂) (Real.exp_pos a).le]
          have hsq1 : (1 - Real.sqrt β₂ * Real.exp a) ^ 2 ≤ 1 := by
            rw [sq]
            exact (mul_le_mul hle1 hle1 (sub_pos.mpr hβ₂a).le zero_le_one).trans_eq (one_mul 1)
          have hB2 : C₂ ^ 2 ≤ B ^ 2 := by
            dsimp [C₂, B]; rw [div_pow, div_pow, one_pow]
            exact div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
          exact hB2.trans (by linarith)
        have hcηC₂ : cη * C₂ ≤ 1 / 2 := by
          calc cη * C₂ ≤ (C₂ / (2 * Kq)) * C₂ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hC₂_pos.le
            _ = C₂ ^ 2 / (2 * Kq) := by ring
            _ ≤ Kq / (2 * Kq) := div_le_div_of_nonneg_right hC₂_sq (by positivity)
            _ = 1 / 2 := by field_simp [hKq_pos.ne']
        have hγ_sq : γ ^ 2 ≤ H₁ := by
          have := pow_le_pow_left₀ hsep.le hγ_le 2
          rwa [Real.sq_sqrt hH₁_pos.le] at this
        calc A₂ = (cη * C₂) * (γ ^ 2 / H₁) / 4 := by dsimp [A₂, η]; ring
          _ ≤ (1 / 2) * 1 / 4 := by gcongr; rwa [div_le_one hH₁_pos]
          _ < 1 := by norm_num
      have hfac_nn : 0 ≤ 1 - A₂ := by linarith
      have hdecay : ∀ m : ℕ,
          logisticLoss x y (θ (T₁ + m + 1)) ≤
            (1 - A₂) ^ m * logisticLoss x y (θ (T₁ + 1)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih =>
          have hsmall := hafter_T₁ (T₁ + k) (Nat.le_add_right T₁ k)
          have hlg := logisticLoss_grad_lower_small ENNReal.HolderConjugate.top_one x y hsep hsmall
          rw [logisticLoss_optVal_eq_zero (le_top : (1 : ℝ≥0∞) ≤ ∞) x y hsep, sub_zero] at hlg
          have hst := hstep_grad (T₁ + k + 1) (by omega)
          have h1 : logisticLoss x y (θ (T₁ + (k + 1) + 1)) ≤
              (1 - A₂) * logisticLoss x y (θ (T₁ + k + 1)) := by
            have hmul := mul_le_mul_of_nonneg_left hlg
              (div_pos (mul_pos hη_pos hC₂_pos) two_pos).le
            have heq : T₁ + (k + 1) + 1 = T₁ + k + 1 + 1 := by omega
            rw [heq]; dsimp [A₂, γ]; linarith
          calc logisticLoss x y (θ (T₁ + (k + 1) + 1))
              ≤ (1 - A₂) * logisticLoss x y (θ (T₁ + k + 1)) := h1
            _ ≤ (1 - A₂) * ((1 - A₂) ^ k * logisticLoss x y (θ (T₁ + 1))) :=
                mul_le_mul_of_nonneg_left ih hfac_nn
            _ = (1 - A₂) ^ (k + 1) * logisticLoss x y (θ (T₁ + 1)) := by rw [pow_succ']; ring
      let K₂ := Nat.ceil ((1 / A₂) * Real.log ((Real.log 2 / n) / ε))
      have hexp_le : (1 - A₂) ^ K₂ ≤ Real.exp (-(K₂ : ℝ) * A₂) := by
        calc (1 - A₂) ^ K₂ ≤ (Real.exp (-A₂)) ^ K₂ :=
              pow_le_pow_left₀ hfac_nn (by linarith [Real.add_one_le_exp (-A₂)]) K₂
          _ = Real.exp (-(K₂ : ℝ) * A₂) := by rw [← Real.exp_nat_mul]; ring_nf
      have hK₂_ge : Real.log ((Real.log 2 / n) / ε) ≤ (K₂ : ℝ) * A₂ := by
        have h1 : (1 / A₂) * Real.log ((Real.log 2 / n) / ε) ≤ (K₂ : ℝ) := Nat.le_ceil _
        calc Real.log ((Real.log 2 / n) / ε) =
              A₂ * ((1 / A₂) * Real.log ((Real.log 2 / n) / ε)) := by field_simp [hA₂_pos.ne']
          _ ≤ A₂ * (K₂ : ℝ) := mul_le_mul_of_nonneg_left h1 hA₂_pos.le
          _ = (K₂ : ℝ) * A₂ := mul_comm _ _
      have hK₂_hit : logisticLoss x y (θ (T₁ + K₂ + 1)) ≤ ε := by
        calc logisticLoss x y (θ (T₁ + K₂ + 1))
            ≤ (1 - A₂) ^ K₂ * logisticLoss x y (θ (T₁ + 1)) := hdecay K₂
          _ ≤ Real.exp (-(K₂ : ℝ) * A₂) * (Real.log 2 / n) :=
              mul_le_mul hexp_le hT₁_hit ((logisticLoss_isNonnegC2 x y).nonneg _)
                (Real.exp_nonneg _)
          _ ≤ Real.exp (-Real.log ((Real.log 2 / n) / ε)) * (Real.log 2 / n) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ = ((Real.log 2 / n) / ε)⁻¹ * (Real.log 2 / n) := by
              rw [Real.exp_neg, Real.exp_log (div_pos (div_pos hlog2_pos hn_pos) hε)]
          _ = ε := by field_simp [hlog2_pos.ne', hn_pos.ne', hε.ne']
      have hidx : T₁ + K₂ ≤ t := by omega
      exact (hstep_mono (T₁ + K₂) t hidx).trans hK₂_hit

/-- Monotonicity of binary margins: `γ₁ ≤ γ_∞` since `‖u‖_∞ ≤ ‖u‖₁`. -/
theorem binaryMargin_one_le_top [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    binaryMargin 1 x y ≤ binaryMargin ∞ x y := by
  let g : EuclideanSpace ℝ ι → ℝ := fun u ↦
    (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫
  rw [binaryMargin_def, binaryMargin_def]
  have hsub : {u : EuclideanSpace ℝ ι | lpNorm 1 u ≤ 1} ⊆ {u | lpNorm ∞ u ≤ 1} := by
    intro u hu
    refine (lpNorm_top_le_iff zero_le_one).mpr fun i ↦ ?_
    exact (abs_coord_le_lpNorm le_rfl u i).trans hu
  refine csSup_le_csSup ?_ ⟨g 0, ⟨0, by simp [lpNorm_zero 1 le_rfl], rfl⟩⟩ (image_mono hsub)
  refine ⟨|y 0| * lpNorm 1 (x 0), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine (Finset.inf'_le _ (mem_univ (0 : Fin n))).trans ?_
  calc y 0 * ⟪x 0, u⟫ ≤ |y 0 * ⟪x 0, u⟫| := le_abs_self _
    _ = |y 0| * |⟪u, x 0⟫| := by rw [abs_mul, real_inner_comm]
    _ ≤ |y 0| * (lpNorm ∞ u * lpNorm 1 (x 0)) :=
        mul_le_mul_of_nonneg_left
          (abs_inner_le_lpNorm_mul_lpNorm ENNReal.HolderConjugate.top_one u (x 0))
          (abs_nonneg _)
    _ ≤ |y 0| * (1 * lpNorm 1 (x 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (lpNorm_nonneg le_rfl _))
          (abs_nonneg _)
    _ = |y 0| * lpNorm 1 (x 0) := by ring

/-- `ℓ₁`-margin formulation of `thm:adam-logreg`, matching the `1 / γ₁²` rate notation in
`Appendix/Adam-Proofs.tex:111` via `γ₁ ≤ γ_∞` (`binaryMargin_one_le_top`). -/
theorem adam_logreg_convergence_l1_margin [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep₁ : 0 < binaryMargin 1 x y)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm 1 (x i)) ^ 2
    let γ₁ : ℝ := binaryMargin 1 x y
    ∃ η > 0, ∃ C > 0,
      ∀ ε > 0, ∃ T : ℕ,
        (T : ℝ) ≤ C * (H₁ / γ₁ ^ 2) *
          ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) + 2 ∧
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = 0 →
          IsAdamTrajectory (logisticLoss x y) β₁ β₂ 0 (fun _ ↦ η) θ →
            ∀ t : ℕ, T ≤ t → logisticLoss x y (θ (t + 1)) ≤ ε := by
  intro H₁ γ₁
  have hγ_le : γ₁ ≤ binaryMargin ∞ x y := binaryMargin_one_le_top x y
  have hsep_inf : 0 < binaryMargin ∞ x y := hsep₁.trans_le hγ_le
  obtain ⟨η, hη, C, hC, hconv⟩ := adam_logreg_convergence x y hy hsep_inf hβ₁ hβ₁₂ hβ₂
  have hH₁_nn : 0 ≤ H₁ :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm 1 (x i)) ^ 2) (mem_univ 0))
  have hratio_le : H₁ / (binaryMargin ∞ x y) ^ 2 ≤ H₁ / γ₁ ^ 2 :=
    div_le_div_of_nonneg_left hH₁_nn (sq_pos_of_pos hsep₁)
      (pow_le_pow_left₀ hsep₁.le hγ_le 2)
  refine ⟨η, hη, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT_bd, hT_conv⟩ := hconv ε hε
  refine ⟨T, hT_bd.trans ?_, hT_conv⟩
  have hlog_nn : 0 ≤ (n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) :=
    add_nonneg (sq_nonneg _) (le_max_left 0 _)
  nlinarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio_le hC.le) hlog_nn]

private noncomputable def adamIterZero (f : EuclideanSpace ℝ ι → ℝ)
    (β₁ β₂ δ η : ℝ) : ℕ → EuclideanSpace ℝ ι
  | 0 => 0
  | 1 => 0
  | k + 2 =>
      let g : ℕ → EuclideanSpace ℝ ι := fun s ↦
        if _h : s ≤ k + 1 then gradient f (adamIterZero f β₁ β₂ δ η s) else 0
      adamIterZero f β₁ β₂ δ η (k + 1) - η • adamDir β₁ β₂ δ g (k + 1)
termination_by k => k
decreasing_by all_goals (simp only [Nat.succ_eq_add_one]; omega)

private lemma adamFirstMoment_congr {ι : Type*} {β₁ : ℝ} {g₁ g₂ : ℕ → EuclideanSpace ℝ ι}
    {m : ℕ} (h : ∀ s : ℕ, 1 ≤ s → s ≤ max 1 m → g₁ s = g₂ s) (i : ι) :
    adamFirstMoment β₁ g₁ m i = adamFirstMoment β₁ g₂ m i := by
  induction m with
  | zero => simp [adamFirstMoment_zero, h 1 le_rfl le_rfl]
  | succ k ih =>
    rw [adamFirstMoment_succ, adamFirstMoment_succ,
      ih (fun s hs1 hsk ↦ h s hs1 (hsk.trans (by omega))),
      h (k + 1) (Nat.le_add_left 1 k) (le_max_right 1 (k + 1))]

private lemma rmsSecondMoment_congr {ι : Type*} {β₂ : ℝ} {g₁ g₂ : ℕ → EuclideanSpace ℝ ι}
    {m : ℕ} (h : ∀ s : ℕ, 1 ≤ s → s ≤ m → g₁ s = g₂ s) (i : ι) :
    rmsSecondMoment β₂ g₁ m i = rmsSecondMoment β₂ g₂ m i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [rmsSecondMoment_succ, rmsSecondMoment_succ,
      ih (fun s hs1 hsk ↦ h s hs1 (hsk.trans (Nat.le_succ k))),
      h (k + 1) (Nat.le_add_left 1 k) le_rfl]

private lemma adamIterZero_isTrajectory (f : EuclideanSpace ℝ ι → ℝ) (β₁ β₂ δ η : ℝ) :
    adamIterZero f β₁ β₂ δ η 1 = 0 ∧
      IsAdamTrajectory f β₁ β₂ δ (fun _ ↦ η) (adamIterZero f β₁ β₂ δ η) := by
  refine ⟨by simp [adamIterZero], isAdamTrajectory_iff.mpr fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show k + 1 + 1 = k + 2 by omega]
  have hstep : adamIterZero f β₁ β₂ δ η (k + 2) =
      adamIterZero f β₁ β₂ δ η (k + 1) - η • adamDir β₁ β₂ δ
        (fun s ↦ if _ : s ≤ k + 1 then gradient f (adamIterZero f β₁ β₂ δ η s) else 0)
        (k + 1) := by rw [adamIterZero]
  rw [hstep]
  congr 2; ext i; simp only [adamDir_ofLp]
  have hf1 : adamFirstMoment β₁
      (fun s ↦ if _ : s ≤ k + 1 then gradient f (adamIterZero f β₁ β₂ δ η s) else 0) (k + 1) i =
      adamFirstMoment β₁ (fun s ↦ gradient f (adamIterZero f β₁ β₂ δ η s)) (k + 1) i :=
    adamFirstMoment_congr (fun s _ hsm ↦ by
      have hs : s ≤ k + 1 := by omega
      simp [hs]) i
  have hf2 : adamSecondMoment β₂
      (fun s ↦ if _ : s ≤ k + 1 then gradient f (adamIterZero f β₁ β₂ δ η s) else 0) (k + 1) i =
      adamSecondMoment β₂ (fun s ↦ gradient f (adamIterZero f β₁ β₂ δ η s)) (k + 1) i :=
    rmsSecondMoment_congr (fun s _ hsm ↦ by simp [hsm]) i
  rw [hf1, hf2]

/-- Joint non-vacuity witness for `adam_logreg_convergence` and
`adam_logreg_convergence_l1_margin`: on a concrete 2-point dataset in `ℝ²` with both labels `±1`,
strictly positive `ℓ₁` and `ℓ_∞` margins, and `(β₁, β₂) = (1/4, 1/2)`, all hypotheses hold
jointly and there exists a valid Adam trajectory starting from `θ₁ = 0`. -/
theorem adam_logreg_assumptions_jointly_satisfiable :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) (β₁ β₂ η : ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, y i = 1 ∨ y i = -1) ∧
      0 < binaryMargin 1 x y ∧ 0 < binaryMargin ∞ x y ∧
      0 ≤ β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < η ∧
      θ 1 = 0 ∧ IsAdamTrajectory (logisticLoss x y) β₁ β₂ 0 (fun _ ↦ η) θ := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1]]
  let y : Fin 2 → ℝ := ![1, -1]
  have hy : ∀ i : Fin 2, y i = 1 ∨ y i = -1 := fun i ↦ by fin_cases i <;> simp [y]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
  have hu₁_norm : lpNorm 1 u₁ ≤ 1 := by
    rw [lpNorm_one, Fin.sum_univ_two]; norm_num [u₁]
  have hmargin₁ : 1 / 2 ≤ binaryMargin 1 x y := by
    rw [binaryMargin_def]
    have hmem : ((univ : Finset (Fin 2)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u₁⟫) ∈
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (univ : Finset (Fin 2)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
            {u | lpNorm 1 u ≤ 1} := ⟨u₁, hu₁_norm, rfl⟩
    have hbdd : BddAbove ((fun u : EuclideanSpace ℝ (Fin 2) ↦
        (univ : Finset (Fin 2)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
          {u | lpNorm 1 u ≤ 1}) := by
      refine ⟨|y 0| * lpNorm 1 (x 0), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      refine (Finset.inf'_le _ (mem_univ (0 : Fin 2))).trans ?_
      calc y 0 * ⟪x 0, u⟫ ≤ |y 0 * ⟪x 0, u⟫| := le_abs_self _
        _ = |y 0| * |⟪u, x 0⟫| := by rw [abs_mul, real_inner_comm]
        _ ≤ |y 0| * (lpNorm 1 u * lpNorm ∞ (x 0)) :=
            mul_le_mul_of_nonneg_left
              (abs_inner_le_lpNorm_mul_lpNorm ENNReal.HolderConjugate.one_top u (x 0))
              (abs_nonneg _)
        _ ≤ |y 0| * (1 * lpNorm 1 (x 0)) := by
            have htop : lpNorm ∞ (x 0) ≤ lpNorm 1 (x 0) :=
              (lpNorm_top_le_iff (lpNorm_nonneg le_rfl _)).mpr
                fun k ↦ abs_coord_le_lpNorm le_rfl (x 0) k
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hu htop (lpNorm_nonneg le_top _) zero_le_one) (abs_nonneg _)
        _ = |y 0| * lpNorm 1 (x 0) := by ring
    refine le_trans ?_ (le_csSup hbdd hmem)
    refine Finset.le_inf' univ_nonempty _ fun i _ ↦ ?_
    fin_cases i <;> simp [x, y, u₁, PiLp.inner_apply]; norm_num
  have hsep₁ : 0 < binaryMargin 1 x y := lt_of_lt_of_le (by norm_num) hmargin₁
  have hsep_inf : 0 < binaryMargin ∞ x y := hsep₁.trans_le (binaryMargin_one_le_top x y)
  obtain ⟨η, hη, _, _, _⟩ := adam_logreg_convergence x y hy hsep_inf
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨hθ1, htraj⟩ := adamIterZero_isTrajectory (logisticLoss x y) (1 / 4) (1 / 2) 0 η
  exact ⟨x, y, 1 / 4, 1 / 2, η, adamIterZero (logisticLoss x y) (1 / 4) (1 / 2) 0 η,
    hy, hsep₁, hsep_inf, by norm_num, by norm_num, by norm_num, hη, hθ1, htraj⟩

end MainTheorem

end Papers.arxiv_2605_30648
