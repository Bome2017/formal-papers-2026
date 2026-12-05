module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadok Jerad, "Fast Adaptive Tensor Methods
   Under Local Smoothness", arXiv:2606.30225 (v1), https://arxiv.org/abs/2606.30225v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30225.Basic
public import Papers.arxiv_2606_30225.LocalSmoothness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Nonconvex Complexity Analysis for `ARp-LS`

Rejection-test guarantees, uniform regularization parameter upper bound
$\sigma_k \le \sigma_{\max}$, gradient-halving vs. step-decrease cardinality estimates, and
overall worst-case evaluation complexity for `ARp-LS` in the general nonconvex regime, proved
strictly under standard Lean axioms.

## Main declarations

- `min_half_div_two_mul_eq`, `add_mul_norm_le`, `f_succ_le_of_isARpLSStepAt`,
  `f_antitone_of_isARpLSRunUpTo`: shared algebraic and objective-monotonicity helpers.
- `not_arpLSRejectStep_of_le_sigma`, `not_arpLSRejectGrad_of_le_sigma`: sufficient thresholds on
  `σ k` bypassing the first two acceptance tests.
- `one_sub_acceptanceRatio_le`, `sigma_le_sigmaMax`: local acceptance-ratio residual bound and
  uniform upper bound `σ k ≤ sigmaMax ...`.
- `card_succGradDecrFinset_le`: bound on `|S_k^{g↘}|` in terms of `|S_k^{decr}|`.
- `sub_add_ge_of_mem_succStepDecrFinset`, `card_succStepDecrFinset_le`: per-step decrease on
  `S_k^{decr}` and cardinality bound.
- `card_succFinset_le`, `iter_le_of_isARpLSRunUpTo`, `log_div_le_log_mul_abs_log`,
  `card_succFinset_le_of_le_exp_neg_two`, `iter_le_of_le_exp_neg_two`: nonconvex iteration
  complexity bounds, both unconditionally for `ε ∈ (0, 1]` and under `ε ≤ Real.exp (-2)`.
- `iter_le_two`, `iter_le_two_of_le_exp_neg_two`: `p = 2` specializations with `kappaStarTwo`.

## Source correspondence

`document.tex` (`arXiv:2606.30225v1`, Section 3.1):
- `\label{firsttest}`, `\label{sigmakfirstcond}`: `not_arpLSRejectStep_of_le_sigma`.
- `\label{sectest}`, `\label{sigmaksecondcond}`: `not_arpLSRejectGrad_of_le_sigma`.
- `\label{sigmakbound}`, `\label{rhokbound}`:
  `one_sub_acceptanceRatio_le`, `sigma_le_sigmaMax`.
- `\label{Skgbound}`, `\label{gkplusovergk}`:
  `card_succGradDecrFinset_le`.
- `\label{complexs}`, `\label{toreuse}`:
  `sub_add_ge_of_mem_succStepDecrFinset`, `card_succStepDecrFinset_le`, `card_succFinset_le`,
  `iter_le_of_isARpLSRunUpTo`, `card_succFinset_le_of_le_exp_neg_two`, `iter_le_of_le_exp_neg_two`.
- `\label{kapstardef2}` (Corollary 3.1): `iter_le_two`, `iter_le_two_of_le_exp_neg_two`.

## Formalization Notes

In `\label{complexs}` (and its `p = 2` corollary), substituting `\label{Skgboundexpr}` replaces
`log (κ_up / ε) = log κ_up + |log ε|` by the product `log κ_up * |log ε|`, which is smaller when
`ε ∈ (e^{-2}, 1]` (e.g. `0` at `ε = 1`). `card_succFinset_le`, `iter_le_of_isARpLSRunUpTo`, and
`iter_le_two` preserve `log (κ_up / ε)` unconditionally for all `ε ∈ (0, 1]`, while
`card_succFinset_le_of_le_exp_neg_two`, `iter_le_of_le_exp_neg_two`, and
`iter_le_two_of_le_exp_neg_two` recover the product form for `ε ≤ e^{-2}` via `κ_up ≥ 8`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_30225

section AlgebraicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Algebraic identity `min (1 / 2) (g / (2 * ς)) = g / (2 * max ς g)` for `0 < ς`, `0 ≤ g`. -/
theorem min_half_div_two_mul_eq {ς g : ℝ} (hς : 0 < ς) (hg : 0 ≤ g) :
    min (1 / 2) (g / (2 * ς)) = g / (2 * max ς g) := by
  have hmax_nonneg : 0 ≤ max ς g := le_trans hg (le_max_right ς g)
  rcases le_total ς g with h | h
  · rw [max_eq_right h, min_eq_left]
    · have hg_ne : g ≠ 0 := (lt_of_lt_of_le hς h).ne'
      field_simp [hg_ne]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  · rw [max_eq_left h, min_eq_right]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hmax_nonneg]

/-- Gradient-norm upper bound `L₀ + L₁ * g ≤ (L₀ / ς + L₁) * max ς g`. -/
theorem add_mul_norm_le {L₀ L₁ ς g : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hς : 0 < ς)
    (hg : 0 ≤ g) :
    L₀ + L₁ * g ≤ (L₀ / ς + L₁) * max ς g := by
  have hmax_nonneg : 0 ≤ max ς g := le_trans hg (le_max_right ς g)
  have h1 : L₀ ≤ (L₀ / ς) * max ς g := by
    calc L₀ = (L₀ / ς) * ς := by field_simp [hς.ne']
      _ ≤ (L₀ / ς) * max ς g := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h2 : L₁ * g ≤ L₁ * max ς g :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hL₁
  have h3 : (L₀ / ς + L₁) * max ς g = (L₀ / ς) * max ς g + L₁ * max ς g := by ring
  linarith [hmax_nonneg]

/-- Logarithmic tightening `log (κ / ε) ≤ log κ * |log ε|` for `κ ≥ 8` and `0 < ε ≤ exp (-2)`. -/
theorem log_div_le_log_mul_abs_log {κ ε : ℝ} (hκ : 8 ≤ κ) (hε0 : 0 < ε)
    (hε1 : ε ≤ Real.exp (-2)) :
    Real.log (κ / ε) ≤ Real.log κ * |Real.log ε| := by
  have hexp2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlogκ : 2 < Real.log κ :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp2.trans_le hκ)
  have hlogε : Real.log ε ≤ -2 := by
    calc Real.log ε ≤ Real.log (Real.exp (-2)) := Real.log_le_log hε0 hε1
      _ = -2 := Real.log_exp (-2)
  have habs : |Real.log ε| = -Real.log ε := abs_of_nonpos (by linarith)
  have hdiv : Real.log (κ / ε) = Real.log κ + |Real.log ε| := by
    rw [Real.log_div (by linarith) hε0.ne', habs]
    ring
  rw [hdiv]
  nlinarith

/-- Strict positivity of `f (x k) - taylorModel f p (x k) (s k)` at an active `ARp-LS` step. -/
theorem sub_taylorModel_pos_of_isARpLSStepAt {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hσk : 0 < σ k)
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) :
    0 < f (x k) - taylorModel f p (x k) (s k) := by
  have hsn : 0 < ‖s k‖ := norm_pos_iff.mpr hstep.step_ne_zero
  have hmk : 0 < max ς ‖gradient f (x k)‖ := lt_of_lt_of_le hparam.ς_pos (le_max_left _ _)
  exact lt_of_lt_of_le (by positivity) (sub_taylorModel_ge hstep)

/-- Objective monotonicity across a single `ARp-LS` step: `f (x (k + 1)) ≤ f (x k)`. -/
theorem f_succ_le_of_isARpLSStepAt {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hσk : 0 < σ k)
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) :
    f (x (k + 1)) ≤ f (x k) := by
  classical
  have hup := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2.2
  by_cases hrej : ARpLSReject f p ϑ ς κθ θ₁ η₁ (x k) (s k) (σ k)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrej h] at hup
    rw [hup.1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrej] at hup
    have hρ : η₁ ≤ acceptanceRatio f p (x k) (s k) := by
      by_contra hlt
      push Not at hlt
      exact hrej ((arpLSReject_iff _ _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inr hlt)))
    have hpos := sub_taylorModel_pos_of_isARpLSStepAt hparam hσk hstep
    rw [acceptanceRatio_def, le_div_iff₀ hpos] at hρ
    have hnonneg : 0 ≤ η₁ * (f (x k) - taylorModel f p (x k) (s k)) :=
      mul_nonneg hparam.η₁_pos.le hpos.le
    rw [hup.1]
    linarith

/-- Non-increasing objective along an `ARp-LS` run up to step `K`. -/
theorem f_antitone_of_isARpLSRunUpTo {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {K : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K) :
    ∀ i j, i ≤ j → j ≤ K → f (x j) ≤ f (x i) := by
  intro i j hij hjK
  revert hjK
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m _ ih =>
    intro hm1K
    have hmK : m < K := hm1K
    have hstep := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 m hmK
    have hσm := hrun.sigma_pos hparam m hmK.le
    exact (f_succ_le_of_isARpLSStepAt hparam hσm hstep).trans (ih hmK.le)

end AlgebraicHelpers

section RejectionTestsAndSigmaBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sufficient threshold on `σ k` bypassing the first rejection test. -/
theorem not_arpLSRejectStep_of_le_sigma
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hσk : 0 < σ k)
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k)
    (hs : ‖s k‖ ≤ δ) (hσ_ge : (L₀ / ς + L₁) / κθ ≤ σ k) :
    ¬ ARpLSRejectStep f p ς κθ θ₁ (x k) (s k) (σ k) := by
  rw [arpLSRejectStep_iff]
  rintro ⟨hgrad_gt, hstep_lt⟩
  have hgrad_le := norm_gradient_add_le hparam hf hsmooth hσk hstep hs
  have hς : 0 < ς := hparam.ς_pos
  have hκθ : 0 < κθ := by linarith [hparam.κθ_ge_one]
  have hmk_pos : 0 < max ς ‖gradient f (x k)‖ := lt_of_lt_of_le hς (le_max_left _ _)
  have hnum := add_mul_norm_le hsmooth.L₀_nonneg hsmooth.L₁_nonneg hς
    (norm_nonneg (gradient f (x k)))
  have hLσ : L₀ / ς + L₁ ≤ κθ * σ k := by
    have h := (div_le_iff₀ hκθ).mp hσ_ge
    linarith
  have hdiv :
      (L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) ≤ κθ := by
    rw [div_le_iff₀ (mul_pos hσk hmk_pos)]
    calc L₀ + L₁ * ‖gradient f (x k)‖
        ≤ (L₀ / ς + L₁) * max ς ‖gradient f (x k)‖ := hnum
      _ ≤ (κθ * σ k) * max ς ‖gradient f (x k)‖ :=
          mul_le_mul_of_nonneg_right hLσ hmk_pos.le
      _ = κθ * (σ k * max ς ‖gradient f (x k)‖) := by ring
  have hpre_nonneg :
      0 ≤ max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ) := by
    positivity
  have hcomb :
      ‖gradient f (x k)‖ / 2 < max ς ‖gradient f (x k)‖ * (kappaSup p κθ θ₁ * σ k * ‖s k‖ ^ p) := by
    calc ‖gradient f (x k)‖ / 2
        < ‖gradient f (x k + s k)‖ := hgrad_gt
      _ ≤ (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) *
            ((L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) + θ₁) :=
          hgrad_le
      _ ≤ (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) * (κθ + θ₁) := by
          gcongr
      _ = max ς ‖gradient f (x k)‖ * (kappaSup p κθ θ₁ * σ k * ‖s k‖ ^ p) := by
          rw [kappaSup_def]; ring
  have hmin_le : min (1 / 2) (‖gradient f (x k)‖ / (2 * ς)) <
      kappaSup p κθ θ₁ * σ k * ‖s k‖ ^ p := by
    rw [min_half_div_two_mul_eq hς (norm_nonneg _), div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Sufficient threshold on `σ k` bypassing the second rejection test. -/
theorem not_arpLSRejectGrad_of_le_sigma
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hσk : 0 < σ k)
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k)
    (hs : ‖s k‖ ≤ δ) (hσ_ge : (L₀ / ς + L₁) / ϑ ≤ σ k) :
    ¬ ARpLSRejectGrad f p ς ϑ θ₁ (x k) (s k) (σ k) := by
  rw [arpLSRejectGrad_iff, not_lt]
  have hgrad_le := norm_gradient_add_le hparam hf hsmooth hσk hstep hs
  have hς : 0 < ς := hparam.ς_pos
  have hϑ : 0 < ϑ := by linarith [hparam.ϑ_ge_one]
  have hmk_pos : 0 < max ς ‖gradient f (x k)‖ := lt_of_lt_of_le hς (le_max_left _ _)
  have hnum := add_mul_norm_le hsmooth.L₀_nonneg hsmooth.L₁_nonneg hς
    (norm_nonneg (gradient f (x k)))
  have hLσ : L₀ / ς + L₁ ≤ ϑ * σ k := by
    have h := (div_le_iff₀ hϑ).mp hσ_ge
    linarith
  have hdiv :
      (L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) ≤ ϑ := by
    rw [div_le_iff₀ (mul_pos hσk hmk_pos)]
    calc L₀ + L₁ * ‖gradient f (x k)‖
        ≤ (L₀ / ς + L₁) * max ς ‖gradient f (x k)‖ := hnum
      _ ≤ (ϑ * σ k) * max ς ‖gradient f (x k)‖ :=
          mul_le_mul_of_nonneg_right hLσ hmk_pos.le
      _ = ϑ * (σ k * max ς ‖gradient f (x k)‖) := by ring
  have hpre_nonneg :
      0 ≤ max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ) := by
    positivity
  calc ‖gradient f (x k + s k)‖
      ≤ (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) *
          ((L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) + θ₁) :=
        hgrad_le
    _ ≤ (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) * (ϑ + θ₁) := by
        gcongr
    _ = kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p := by
        rw [kappaUpgrad_def]; ring

/-- Local upper bound `1 - ρ_k ≤ (L₀ / ς + L₁) / σ k` whenever `‖s k‖ ≤ δ`. -/
theorem one_sub_acceptanceRatio_le
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hσk : 0 < σ k)
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k)
    (hs : ‖s k‖ ≤ δ) :
    1 - acceptanceRatio f p (x k) (s k) ≤ (L₀ / ς + L₁) / σ k := by
  have hpos := sub_taylorModel_pos_of_isARpLSStepAt hparam hσk hstep
  have hden := sub_taylorModel_ge hstep
  have hrem := abs_sub_taylorModel_le hparam.p_ge_one hf hsmooth (x k) (s k) hs
  have hnum := add_mul_norm_le hsmooth.L₀_nonneg hsmooth.L₁_nonneg hparam.ς_pos
    (norm_nonneg (gradient f (x k)))
  have hsn : 0 < ‖s k‖ := norm_pos_iff.mpr hstep.step_ne_zero
  have hmk : 0 < max ς ‖gradient f (x k)‖ := lt_of_lt_of_le hparam.ς_pos (le_max_left _ _)
  have hL₀ := hsmooth.L₀_nonneg
  have hL₁ := hsmooth.L₁_nonneg
  have hden_pos :
      0 < (σ k * max ς ‖gradient f (x k)‖ * ‖s k‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) := by
    positivity
  have h1 : 1 - acceptanceRatio f p (x k) (s k) =
      (f (x k + s k) - taylorModel f p (x k) (s k)) /
        (f (x k) - taylorModel f p (x k) (s k)) := by
    rw [acceptanceRatio_def]
    field_simp [hpos.ne']
    ring
  rw [h1]
  calc (f (x k + s k) - taylorModel f p (x k) (s k)) /
        (f (x k) - taylorModel f p (x k) (s k))
      ≤ |f (x k + s k) - taylorModel f p (x k) (s k)| /
          (f (x k) - taylorModel f p (x k) (s k)) :=
        div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    _ ≤ (((L₀ + L₁ * ‖gradient f (x k)‖) / ((p + 1).factorial : ℝ)) * ‖s k‖ ^ (p + 1)) /
          ((σ k * max ς ‖gradient f (x k)‖ * ‖s k‖ ^ (p + 1)) /
            ((p + 1).factorial : ℝ)) :=
        div_le_div₀ (by positivity) hrem hden_pos hden
    _ = (L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) := by
        have hfac : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac, hσk.ne', hmk.ne', hsn.ne']
    _ ≤ ((L₀ / ς + L₁) * max ς ‖gradient f (x k)‖) /
          (σ k * max ς ‖gradient f (x k)‖) := by
        gcongr
    _ = (L₀ / ς + L₁) / σ k := by
        field_simp [hσk.ne', hmk.ne']

/-- Uniform upper bound `σ k ≤ sigmaMax ...` along an active `ARp-LS` run. -/
theorem sigma_le_sigmaMax
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {K : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K) :
    ∀ k ≤ K, σ k ≤ sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ := by
  classical
  rw [sigmaMax_def]
  let B : ℝ := max ((L₀ / ς + L₁) / ϑ) (max ((L₀ / ς + L₁) / κθ)
    (max (muConst p σMin ς M₀ M₁ ^ p / δ ^ p) ((L₀ / ς + L₁) / (1 - η₂))))
  let M : ℝ := max (σ 0) B
  have hγ₃_ge : 1 ≤ γ₃ := le_of_lt (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃)
  have hγ₃_pos : 0 < γ₃ := by linarith
  have hσ0_pos : 0 < σ 0 := hrun.sigma_pos hparam 0 (Nat.zero_le K)
  have hM_nonneg : 0 ≤ M := le_trans hσ0_pos.le (le_max_left _ _)
  have hB_le_M : B ≤ M := le_max_right _ _
  intro k hk
  induction k with
  | zero =>
    calc σ 0 ≤ M := le_max_left _ _
      _ = 1 * M := (one_mul _).symm
      _ ≤ γ₃ * M := mul_le_mul_of_nonneg_right hγ₃_ge hM_nonneg
  | succ j ih =>
    have hjK : j < K := hk
    have hσj_le := ih hjK.le
    have hσj_pos := hrun.sigma_pos hparam j hjK.le
    have hstep := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 j hjK
    have hup := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2.2
    by_cases hB : B ≤ σ j
    · have hB_ϑ : (L₀ / ς + L₁) / ϑ ≤ σ j :=
        (le_max_left _ _).trans hB
      have hB_κθ : (L₀ / ς + L₁) / κθ ≤ σ j :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hB
      have hB_μ : muConst p σMin ς M₀ M₁ ^ p / δ ^ p ≤ σ j :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB
      have hB_η : (L₀ / ς + L₁) / (1 - η₂) ≤ σ j :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB
      have hs_le_δ : ‖s j‖ ≤ δ := by
        have hstep_bound := norm_step_le_muConst_div hparam hf htens hσ0 hrun hjK
        have hδ : 0 < δ := hsmooth.δ_pos
        have hμ : 0 < muConst p σMin ς M₀ M₁ := muConst_pos p σMin ς M₀ M₁
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
        have hpow : (muConst p σMin ς M₀ M₁ / δ) ^ (p : ℝ) ≤ σ j := by
          rw [Real.rpow_natCast, div_pow]
          exact hB_μ
        have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ))
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
        have hdiv : muConst p σMin ς M₀ M₁ / (σ j) ^ ((1 : ℝ) / (p : ℝ)) ≤ δ := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hσj_pos _)]
          exact ((div_le_iff₀ hδ).mp hrpow).trans_eq (mul_comm _ _)
        exact hstep_bound.trans hdiv
      have hnot_step :=
        not_arpLSRejectStep_of_le_sigma hparam hf hsmooth hσj_pos hstep hs_le_δ hB_κθ
      have hnot_grad :=
        not_arpLSRejectGrad_of_le_sigma hparam hf hsmooth hσj_pos hstep hs_le_δ hB_ϑ
      have h1_sub_η₂ : 0 < 1 - η₂ := sub_pos.mpr hparam.η₂_lt_one
      have hLσ_le : (L₀ / ς + L₁) / σ j ≤ 1 - η₂ := by
        have h1 := (div_le_iff₀ h1_sub_η₂).mp hB_η
        rw [div_le_iff₀ hσj_pos]
        linarith
      have hρ_ge_η₂ : η₂ ≤ acceptanceRatio f p (x j) (s j) := by
        have hratio := one_sub_acceptanceRatio_le hparam hf hsmooth hσj_pos hstep hs_le_δ
        linarith
      have hnot_η₁ : ¬ acceptanceRatio f p (x j) (s j) < η₁ := by
        linarith [hparam.η₁_le_η₂]
      have hnot_rej : ¬ ARpLSReject f p ϑ ς κθ θ₁ η₁ (x j) (s j) (σ j) := by
        rw [arpLSReject_iff]
        rintro (h | h | h)
        · exact hnot_step h
        · exact hnot_grad h
        · exact hnot_η₁ h
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_rej] at hup
      exact (hup.2.1 hρ_ge_η₂).2.trans hσj_le
    · push Not at hB
      have hσ_succ_le : σ (j + 1) ≤ γ₃ * σ j := by
        split_ifs at hup
        · exact hup.2.2
        · by_cases hη₂ : η₂ ≤ acceptanceRatio f p (x j) (s j)
          · calc σ (j + 1) ≤ σ j := (hup.2.1 hη₂).2
              _ = 1 * σ j := (one_mul _).symm
              _ ≤ γ₃ * σ j := mul_le_mul_of_nonneg_right hγ₃_ge hσj_pos.le
          · push Not at hη₂
            calc σ (j + 1) ≤ γ₂ * σ j := (hup.2.2 hη₂).2
              _ ≤ γ₃ * σ j := mul_le_mul_of_nonneg_right hparam.γ₂_le_γ₃ hσj_pos.le
      calc σ (j + 1) ≤ γ₃ * σ j := hσ_succ_le
        _ ≤ γ₃ * B := mul_le_mul_of_nonneg_left hB.le hγ₃_pos.le
        _ ≤ γ₃ * M := mul_le_mul_of_nonneg_left hB_le_M hγ₃_pos.le

end RejectionTestsAndSigmaBound

section NonconvexComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Upper bound on `|S_k^{g↘}|` in terms of `|S_k^{decr}|` prior to reaching `ε`-stationarity. -/
theorem card_succGradDecrFinset_le
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {M₀ M₁ : ℕ → ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖) :
    ((succGradDecrFinset f x s k).card : ℝ) ≤
      Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) *
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
        (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  classical
  let G' : Finset ℕ := (succGradDecrFinset f x s k).erase k
  let D' : Finset ℕ := (succStepDecrFinset f p ς κθ θ₁ x s σ k).erase k
  have hG'_sub : G' ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiG⟩
    have hi_le := ((mem_succFinset x s k i).mp ((mem_succGradDecrFinset f x s k i).mp hiG).1).1
    exact Finset.mem_range.mpr (lt_of_le_of_ne hi_le hne)
  have hD'_sub : D' ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiD⟩
    have hi_le := ((mem_succFinset x s k i).mp ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp
      hiD).1).1
    exact Finset.mem_range.mpr (lt_of_le_of_ne hi_le hne)
  have hdisj : Disjoint G' D' :=
    (disjoint_succGradDecr_succStepDecr f p ς κθ θ₁ x s σ k).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  let κup : ℝ := kappaUp p σMin ϑ ς θ₁ M₀ M₁
  have hκup_ge : 8 ≤ κup :=
    eight_le_kappaUp hparam.p_ge_one σMin ς hparam.ϑ_ge_one hparam.θ₁_ge_one M₀ M₁
  have hε_pos : 0 < ε := hparam.ε_pos
  have hε_le : ε ≤ 1 := hparam.ε_le_one
  have hκup_div_ge : 1 ≤ κup / ε := (one_le_div hε_pos).mpr (by linarith)
  have hstep_bound : ∀ i ∈ Finset.range k,
      ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ ≤
        (if i ∈ G' then (1 / 2 : ℝ) else 1) * (if i ∈ D' then κup / ε else 1) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hstep_i := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 i
      (Nat.lt_succ_of_lt hik)
    have hgi_pos : 0 < ‖gradient f (x i)‖ := lt_of_lt_of_le hε_pos (hg_ge i hik.le)
    by_cases hx : x (i + 1) = x i + s i
    · have hiS : i ∈ succFinset x s k := (mem_succFinset x s k i).mpr ⟨hik.le, hx⟩
      have hiU : i ∈ succGradDecrFinset f x s k ∪ succStepDecrFinset f p ς κθ θ₁ x s σ k := by
        rwa [← succFinset_eq_union hrun]
      rcases Finset.mem_union.mp hiU with hiG | hiD
      · have hiG' : i ∈ G' := Finset.mem_erase.mpr ⟨hik.ne, hiG⟩
        have hi_not_D' : i ∉ D' := Finset.disjoint_left.mp hdisj hiG'
        rw [ite_eq_left hiG', ite_eq_right hi_not_D', mul_one, hx]
        have hle := ((mem_succGradDecrFinset f x s k i).mp hiG).2
        rw [div_le_iff₀ hgi_pos]
        linarith
      · have hiD' : i ∈ D' := Finset.mem_erase.mpr ⟨hik.ne, hiD⟩
        have hi_not_G' : i ∉ G' := Finset.disjoint_right.mp hdisj hiD'
        rw [ite_eq_right hi_not_G', ite_eq_left hiD', one_mul, hx]
        have hnot_rej : ¬ ARpLSReject f p ϑ ς κθ θ₁ η₁ (x i) (s i) (σ i) :=
          hstep_i.x_succ_eq_add_iff_not_reject.mp hx
        have hnot_grad : ¬ ARpLSRejectGrad f p ς ϑ θ₁ (x i) (s i) (σ i) := fun h ↦
          hnot_rej ((arpLSReject_iff _ _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inl h)))
        rw [arpLSRejectGrad_iff, not_lt] at hnot_grad
        have hs_le := norm_step_le_muConst_div hparam hf htens hσ0 hrun (Nat.lt_succ_of_lt hik)
        have hσi_pos : 0 < σ i := hrun.sigma_pos hparam i (Nat.le_succ_of_le hik.le)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
        have hσs_le : σ i * ‖s i‖ ^ p ≤ muConst p σMin ς M₀ M₁ ^ p := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hs_le p
          rw [div_pow, ← Real.rpow_natCast ((σ i) ^ ((1 : ℝ) / (p : ℝ))) p,
            ← Real.rpow_mul hσi_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
          exact ((le_div_iff₀ hσi_pos).mp hpow).trans_eq' (mul_comm _ _)
        have hmax_le : max ς ‖gradient f (x i)‖ ≤ (1 / ε) * ‖gradient f (x i)‖ := by
          refine max_le ?_ ?_
          · calc ς ≤ 1 := hparam.ς_le_one
              _ = (1 / ε) * ε := by field_simp [hε_pos.ne']
              _ ≤ (1 / ε) * ‖gradient f (x i)‖ :=
                  mul_le_mul_of_nonneg_left (hg_ge i hik.le) (by positivity)
          · calc ‖gradient f (x i)‖ = 1 * ‖gradient f (x i)‖ := (one_mul _).symm
              _ ≤ (1 / ε) * ‖gradient f (x i)‖ :=
                  mul_le_mul_of_nonneg_right ((one_le_div hε_pos).mpr hε_le) (norm_nonneg _)
        have hkup_pos : 0 < kappaUpgrad p ϑ θ₁ :=
          kappaUpgrad_pos p hparam.ϑ_ge_one hparam.θ₁_ge_one
        have hbound_mul :
            ‖gradient f (x i + s i)‖ ≤ (κup / ε) * ‖gradient f (x i)‖ := by
          calc ‖gradient f (x i + s i)‖
              ≤ kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x i)‖ * (σ i * ‖s i‖ ^ p) := by
                linarith [show kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x i)‖ * σ i * ‖s i‖ ^ p =
                  kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x i)‖ * (σ i * ‖s i‖ ^ p) by ring]
            _ ≤ kappaUpgrad p ϑ θ₁ * ((1 / ε) * ‖gradient f (x i)‖) *
                  muConst p σMin ς M₀ M₁ ^ p :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax_le hkup_pos.le) hσs_le
                  (by positivity) (by positivity)
            _ = (κup / ε) * ‖gradient f (x i)‖ := by
                dsimp [κup]; rw [kappaUp_def]; ring
        exact (div_le_iff₀ hgi_pos).mpr hbound_mul
    · have hrej : ARpLSReject f p ϑ ς κθ θ₁ η₁ (x i) (s i) (σ i) := by
        by_contra hnot
        exact hx (hstep_i.x_succ_eq_add_iff_not_reject.mpr hnot)
      have hup := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep_i).2.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrej h] at hup
      have hi_not_S : i ∉ succFinset x s k := fun h ↦ hx ((mem_succFinset x s k i).mp h).2
      have hi_not_G' : i ∉ G' := fun h ↦
        hi_not_S ((mem_succGradDecrFinset f x s k i).mp (Finset.mem_erase.mp h).2).1
      have hi_not_D' : i ∉ D' := fun h ↦
        hi_not_S ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp (Finset.mem_erase.mp h).2).1
      rw [ite_eq_right hi_not_G', ite_eq_right hi_not_D', mul_one, hup.1, div_self hgi_pos.ne']
  have hprod_le :
      ∏ i ∈ Finset.range k, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ ≤
        (1 / 2 : ℝ) ^ G'.card * (κup / ε) ^ D'.card := by
    calc ∏ i ∈ Finset.range k, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖
        ≤ ∏ i ∈ Finset.range k,
            (if i ∈ G' then (1 / 2 : ℝ) else 1) * (if i ∈ D' then κup / ε else 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by positivity) hstep_bound
      _ = (∏ i ∈ Finset.range k, if i ∈ G' then (1 / 2 : ℝ) else 1) *
            (∏ i ∈ Finset.range k, if i ∈ D' then κup / ε else 1) :=
          Finset.prod_mul_distrib
      _ = (∏ _ ∈ Finset.range k ∩ G', (1 / 2 : ℝ)) *
            (∏ _ ∈ Finset.range k ∩ D', κup / ε) := by
          rw [Finset.prod_ite_mem, Finset.prod_ite_mem]
      _ = (1 / 2 : ℝ) ^ G'.card * (κup / ε) ^ D'.card := by
          rw [Finset.inter_eq_right.mpr hG'_sub, Finset.inter_eq_right.mpr hD'_sub,
            Finset.prod_const, Finset.prod_const]
  have htelescope : ∀ n ≤ k,
      ∏ i ∈ Finset.range n, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ =
        ‖gradient f (x n)‖ / ‖gradient f (x 0)‖ := by
    intro n hn
    induction n with
    | zero =>
      have hg0_pos : 0 < ‖gradient f (x 0)‖ := lt_of_lt_of_le hε_pos (hg_ge 0 (Nat.zero_le k))
      simp [div_self hg0_pos.ne']
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hn
      have hgm_pos : 0 < ‖gradient f (x m)‖ := lt_of_lt_of_le hε_pos (hg_ge m hm_le)
      have hg0_pos : 0 < ‖gradient f (x 0)‖ := lt_of_lt_of_le hε_pos (hg_ge 0 (Nat.zero_le k))
      rw [Finset.prod_range_succ, ih hm_le]
      field_simp [hgm_pos.ne', hg0_pos.ne']
  have hg0_pos : 0 < ‖gradient f (x 0)‖ := lt_of_lt_of_le hε_pos (hg_ge 0 (Nat.zero_le k))
  have hD'_pow : (κup / ε) ^ D'.card ≤ (κup / ε) ^ (succStepDecrFinset f p ς κθ θ₁ x s σ k).card :=
    pow_le_pow_right₀ hκup_div_ge (Finset.card_erase_le)
  have hchain :
      ε / ‖gradient f (x 0)‖ ≤
        (1 / 2 : ℝ) ^ G'.card * (κup / ε) ^ (succStepDecrFinset f p ς κθ θ₁ x s σ k).card := by
    calc ε / ‖gradient f (x 0)‖
        ≤ ‖gradient f (x k)‖ / ‖gradient f (x 0)‖ :=
          div_le_div_of_nonneg_right (hg_ge k le_rfl) hg0_pos.le
      _ = ∏ i ∈ Finset.range k, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ :=
          (htelescope k le_rfl).symm
      _ ≤ (1 / 2 : ℝ) ^ G'.card * (κup / ε) ^ D'.card := hprod_le
      _ ≤ (1 / 2 : ℝ) ^ G'.card * (κup / ε) ^ (succStepDecrFinset f p ς κθ θ₁ x s σ k).card :=
          mul_le_mul_of_nonneg_left hD'_pow (by positivity)
  have hlog := Real.log_le_log (by positivity) hchain
  rw [Real.log_div hε_pos.ne' hg0_pos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  have habs_ε : -Real.log ε = |Real.log ε| := (abs_of_nonpos (Real.log_nonpos hε_pos.le hε_le)).symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG'_mul : (G'.card : ℝ) * Real.log 2 ≤
      Real.log (κup / ε) * ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) +
        (|Real.log ε| + Real.log ‖gradient f (x 0)‖) := by
    linarith
  have hG'_div : (G'.card : ℝ) ≤
      Real.log (κup / ε) * ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
        (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 := by
    have hd := (div_le_div_iff_of_pos_right hlog2_pos).mpr hG'_mul
    rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div] at hd
    exact hd
  have hcard_le : ((succGradDecrFinset f x s k).card : ℝ) ≤ (G'.card : ℝ) + 1 := by
    have hnat : (succGradDecrFinset f x s k).card ≤ G'.card + 1 := by
      have hpred := Finset.pred_card_le_card_erase (s := succGradDecrFinset f x s k) (a := k)
      change (succGradDecrFinset f x s k).card - 1 ≤ G'.card at hpred
      omega
    exact_mod_cast hnat
  linarith

/-- Lower bound on objective decrease at each index `i ∈ S_k^{decr}`. -/
theorem sub_add_ge_of_mem_succStepDecrFinset
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k i : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hi : i ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k) :
    η₁ * ς * (min (1 / 2) (‖gradient f (x i)‖ / (2 * ς))) ^ (((p : ℝ) + 1) / (p : ℝ)) /
        (((p + 1).factorial : ℝ) * (σ i) ^ ((1 : ℝ) / (p : ℝ)) *
          (kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ))) ≤
      f (x i) - f (x (i + 1)) := by
  rw [mem_succStepDecrFinset, mem_succFinset] at hi
  rcases hi with ⟨⟨hik, hx⟩, _, hmin_le⟩
  have hstep := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 i
    (Nat.lt_succ_of_le hik)
  have hσi : 0 < σ i := hrun.sigma_pos hparam i (Nat.le_succ_of_le hik)
  have hnotrej : ¬ ARpLSReject f p ϑ ς κθ θ₁ η₁ (x i) (s i) (σ i) :=
    hstep.x_succ_eq_add_iff_not_reject.mp hx
  have hρ : η₁ ≤ acceptanceRatio f p (x i) (s i) := by
    by_contra hlt
    push Not at hlt
    exact hnotrej ((arpLSReject_iff _ _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inr hlt)))
  have hpos := sub_taylorModel_pos_of_isARpLSStepAt hparam hσi hstep
  rw [acceptanceRatio_def, le_div_iff₀ hpos] at hρ
  have hf_sub :
      η₁ * (σ i * ς * ‖s i‖ ^ (p + 1) / ((p + 1).factorial : ℝ)) ≤
        f (x i) - f (x (i + 1)) := by
    have hlow := sub_taylorModel_ge hstep
    have hς_max : ς ≤ max ς ‖gradient f (x i)‖ := le_max_left _ _
    have h1 : σ i * ς * ‖s i‖ ^ (p + 1) / ((p + 1).factorial : ℝ) ≤
        f (x i) - taylorModel f p (x i) (s i) := by
      refine le_trans ?_ hlow
      gcongr
    calc η₁ * (σ i * ς * ‖s i‖ ^ (p + 1) / ((p + 1).factorial : ℝ))
        ≤ η₁ * (f (x i) - taylorModel f p (x i) (s i)) :=
          mul_le_mul_of_nonneg_left h1 hparam.η₁_pos.le
      _ ≤ f (x i) - f (x i + s i) := hρ
      _ = f (x i) - f (x (i + 1)) := by rw [hx]
  let m : ℝ := min (1 / 2) (‖gradient f (x i)‖ / (2 * ς))
  let ks : ℝ := kappaSup p κθ θ₁
  let e : ℝ := ((p : ℝ) + 1) / (p : ℝ)
  have hks : 0 < ks := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hm_nonneg : 0 ≤ m :=
    le_min (by norm_num) (div_nonneg (norm_nonneg _) (by positivity [hparam.ς_pos]))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
  have he_nonneg : 0 ≤ e := by dsimp [e]; positivity
  have hdiv_le : m / (ks * σ i) ≤ ‖s i‖ ^ p := by
    rw [div_le_iff₀ (mul_pos hks hσi)]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le he_nonneg
  have hrpow_rhs : (‖s i‖ ^ p) ^ e = ‖s i‖ ^ (p + 1) := by
    dsimp [e]
    rw [← Real.rpow_natCast ‖s i‖ p, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ hp_pos.ne', show (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hrpow_lhs : (m / (ks * σ i)) ^ e =
      m ^ e / (ks ^ e * (σ i * (σ i) ^ ((1 : ℝ) / (p : ℝ)))) := by
    rw [Real.div_rpow hm_nonneg (by positivity), Real.mul_rpow hks.le hσi.le]
    congr 2
    dsimp [e]
    rw [show ((p : ℝ) + 1) / (p : ℝ) = 1 + (1 : ℝ) / (p : ℝ) by field_simp [hp_pos.ne'],
      Real.rpow_add hσi, Real.rpow_one]
  have hσ_mul : m ^ e / ((σ i) ^ ((1 : ℝ) / (p : ℝ)) * ks ^ e) ≤ σ i * ‖s i‖ ^ (p + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (hrpow.trans_eq hrpow_rhs) hσi.le
    rw [hrpow_lhs] at h1
    refine le_trans ?_ h1
    have hks_pos : 0 < ks ^ e := Real.rpow_pos_of_pos hks _
    have hσp_pos : 0 < (σ i) ^ ((1 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos hσi _
    field_simp [hσi.ne', hks_pos.ne', hσp_pos.ne']
    exact le_rfl
  have hς_pos : 0 < ς := hparam.ς_pos
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  calc η₁ * ς * m ^ e / (((p + 1).factorial : ℝ) * (σ i) ^ ((1 : ℝ) / (p : ℝ)) * ks ^ e)
      = (η₁ * ς / ((p + 1).factorial : ℝ)) * (m ^ e / ((σ i) ^ ((1 : ℝ) / (p : ℝ)) * ks ^ e)) := by
        ring
    _ ≤ (η₁ * ς / ((p + 1).factorial : ℝ)) * (σ i * ‖s i‖ ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left hσ_mul (by positivity)
    _ = η₁ * (σ i * ς * ‖s i‖ ^ (p + 1) / ((p + 1).factorial : ℝ)) := by ring
    _ ≤ f (x i) - f (x (i + 1)) := hf_sub

/-- Upper bound on `|S_k^{decr}|` in terms of `kappaStar` prior to reaching `ε`-stationarity. -/
theorem card_succStepDecrFinset_le
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow σMaxVal : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hf_low : ∀ z : E, fLow ≤ f z)
    (hσ_le : ∀ i ≤ k, σ i ≤ σMaxVal)
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖) :
    ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) ≤
      kappaStar p κθ θ₁ η₁ ς σMaxVal (f (x 0)) fLow * ε ^ (-(((p : ℝ) + 1) / (p : ℝ))) := by
  have hσ0_pos : 0 < σ 0 := hrun.sigma_pos hparam 0 (Nat.zero_le _)
  have hσMax_pos : 0 < σMaxVal := lt_of_lt_of_le hσ0_pos (hσ_le 0 (Nat.zero_le k))
  have hks : 0 < kappaSup p κθ θ₁ := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hε_pos : 0 < ε := hparam.ε_pos
  have hς_pos : 0 < ς := hparam.ς_pos
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
  let e : ℝ := ((p : ℝ) + 1) / (p : ℝ)
  let c : ℝ := η₁ * ς * ε ^ e /
    (((p + 1).factorial : ℝ) * (2 * kappaSup p κθ θ₁) ^ e * σMaxVal ^ ((1 : ℝ) / (p : ℝ)))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hterm : ∀ i ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k,
      c ≤ f (x i) - f (x (i + 1)) := by
    intro i hi
    have hi_le : i ≤ k :=
      ((mem_succFinset x s k i).mp ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp hi).1).1
    have hmin_ge : ε / 2 ≤ min (1 / 2) (‖gradient f (x i)‖ / (2 * ς)) := by
      refine le_min (by linarith [hparam.ε_le_one]) ?_
      calc ε / 2 ≤ ε / (2 * ς) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [hparam.ς_le_one]
        _ ≤ ‖gradient f (x i)‖ / (2 * ς) :=
            div_le_div_of_nonneg_right (hg_ge i hi_le) (by positivity)
    have hpow_min : ε ^ e / (2 : ℝ) ^ e ≤
        (min (1 / 2) (‖gradient f (x i)‖ / (2 * ς))) ^ e := by
      rw [← Real.div_rpow hε_pos.le (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hmin_ge (by dsimp [e]; positivity)
    have hσ_rpow : (σ i) ^ ((1 : ℝ) / (p : ℝ)) ≤ σMaxVal ^ ((1 : ℝ) / (p : ℝ)) :=
      Real.rpow_le_rpow (hrun.sigma_pos hparam i (Nat.le_succ_of_le hi_le)).le
        (hσ_le i hi_le) (by positivity)
    have hc_le_sub :
        c ≤ η₁ * ς * (min (1 / 2) (‖gradient f (x i)‖ / (2 * ς))) ^ e /
          (((p + 1).factorial : ℝ) * (σ i) ^ ((1 : ℝ) / (p : ℝ)) *
            (kappaSup p κθ θ₁) ^ e) := by
      have h2k : (2 * kappaSup p κθ θ₁) ^ e = (2 : ℝ) ^ e * (kappaSup p κθ θ₁) ^ e :=
        Real.mul_rpow (by norm_num) hks.le
      have hden_pos :
          0 < ((p + 1).factorial : ℝ) * (σ i) ^ ((1 : ℝ) / (p : ℝ)) *
            (kappaSup p κθ θ₁) ^ e := by
        have hσi_pos := hrun.sigma_pos hparam i (Nat.le_succ_of_le hi_le)
        positivity
      have hleft :
          c = η₁ * ς * (ε ^ e / (2 : ℝ) ^ e) /
            (((p + 1).factorial : ℝ) * σMaxVal ^ ((1 : ℝ) / (p : ℝ)) *
              (kappaSup p κθ θ₁) ^ e) := by
        dsimp [c]
        rw [h2k]
        ring
      rw [hleft]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_min (by positivity))
        hden_pos (by gcongr)
    exact hc_le_sub.trans (sub_add_ge_of_mem_succStepDecrFinset hparam hrun hi)
  have hsub_range : succStepDecrFinset f p ς κθ θ₁ x s σ k ⊆ Finset.range (k + 1) := by
    intro i hi
    have hi_le :=
      ((mem_succFinset x s k i).mp ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp hi).1).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
  have hnonneg_range : ∀ i ∈ Finset.range (k + 1), 0 ≤ f (x i) - f (x (i + 1)) := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    have hstep := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 i hik
    have hσi := hrun.sigma_pos hparam i hik.le
    exact sub_nonneg.mpr (f_succ_le_of_isARpLSStepAt hparam hσi hstep)
  have hsum_le :
      ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) * c ≤ f (x 0) - fLow := by
    calc ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) * c
        = ∑ _ ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k, c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k, (f (x i) - f (x (i + 1))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range (k + 1), (f (x i) - f (x (i + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun i hi _ ↦ hnonneg_range i hi
      _ = f (x 0) - f (x (k + 1)) := Finset.sum_range_sub' (fun i ↦ f (x i)) (k + 1)
      _ ≤ f (x 0) - fLow := sub_le_sub_left (hf_low (x (k + 1))) (f (x 0))
  refine ((le_div_iff₀ hc_pos).mpr hsum_le).trans_eq ?_
  rw [kappaStar_def, Real.rpow_neg hε_pos.le]
  dsimp [c, e]
  have hfac_ne : (((p + 1).factorial : ℝ)) ≠ 0 := by positivity
  have h2k_ne : ((2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ))) ≠ 0 := by positivity
  have hσM_ne : (σMaxVal ^ ((1 : ℝ) / (p : ℝ))) ≠ 0 := by positivity
  have hεe_ne : (ε ^ (((p : ℝ) + 1) / (p : ℝ))) ≠ 0 := by positivity
  field_simp [hη₁_pos.ne', hς_pos.ne', hfac_ne, h2k_ne, hσM_ne, hεe_ne]

/-- Unconditional nonconvex successful-iteration bound prior to reaching `ε`-stationarity, using
`Real.log (kappaUp / ε) / Real.log 2` for all `ε ∈ (0, 1]`. -/
theorem card_succFinset_le
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hf_low : ∀ z : E, fLow ≤ f z)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖) :
    ((succFinset x s k).card : ℝ) ≤
      (1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          kappaStar p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
          ε ^ (-(((p : ℝ) + 1) / (p : ℝ))) +
        (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  have hcard_eq : ((succFinset x s k).card : ℝ) =
      ((succGradDecrFinset f x s k).card : ℝ) +
        ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := by
    exact_mod_cast card_succFinset_eq_add hrun
  have hgrad := card_succGradDecrFinset_le hparam hf htens hσ0 hrun hg_ge
  have hσ_le : ∀ i ≤ k, σ i ≤ sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    fun i hi ↦ sigma_le_sigmaMax hparam hf hsmooth htens hσ0 hrun i (Nat.le_succ_of_le hi)
  have hstep := card_succStepDecrFinset_le hparam hrun hf_low hσ_le hg_ge
  have hκup_ge : 8 ≤ kappaUp p σMin ϑ ς θ₁ M₀ M₁ :=
    eight_le_kappaUp hparam.p_ge_one σMin ς hparam.ϑ_ge_one hparam.θ₁_ge_one M₀ M₁
  have hlog_ge : 1 ≤ kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε :=
    (one_le_div hparam.ε_pos).mpr (by linarith [hparam.ε_le_one])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 ≤ 1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2 :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hlog_ge) hlog2_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hstep hcoeff
  calc ((succFinset x s k).card : ℝ)
      = ((succGradDecrFinset f x s k).card : ℝ) +
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := hcard_eq
    _ ≤ (Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) *
            ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
          (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := by linarith [hgrad]
    _ = (1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) +
          (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by ring
    _ ≤ (1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          (kappaStar p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
            ε ^ (-(((p : ℝ) + 1) / (p : ℝ)))) +
          (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by linarith
    _ = _ := by ring

/-- Unconditional nonconvex total-iteration bound prior to reaching `ε`-stationarity, valid for
all `ε ∈ (0, 1]`. -/
theorem iter_le_of_isARpLSRunUpTo
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hf_low : ∀ z : E, fLow ≤ f z)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
              kappaStar p κθ θ₁ η₁ ς
                (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
              ε ^ (-(((p : ℝ) + 1) / (p : ℝ))) +
            (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have hσMax_pos : 0 < sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    sigmaMax_pos p (hrun.sigma_pos hparam 0 (Nat.zero_le _))
      (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃) M₀ M₁
  have hσk := sigma_le_sigmaMax hparam hf hsmooth htens hσ0 hrun k (Nat.le_succ k)
  have hiter := le_card_succFinset_mul_add_log hparam (hrun.mono (Nat.le_succ k)) hσMax_pos hσk
  have hsucc := card_succFinset_le hparam hf hsmooth hf_low htens hσ0 hrun hg_ge
  have hlogγ₂ : 0 < Real.log γ₂ := Real.log_pos hparam.γ₂_gt_one
  have hcoeff : 0 ≤ 1 + |Real.log γ₁| / Real.log γ₂ := by positivity
  rw [mul_comm ((succFinset x s k).card : ℝ)] at hiter
  exact hiter.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsucc hcoeff) _)

/-- Nonconvex successful-iteration bound with product logarithmic factor
`Real.log (kappaUp ...) * |Real.log ε|` under `ε ≤ Real.exp (-2)`. -/
theorem card_succFinset_le_of_le_exp_neg_two
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hf_low : ∀ z : E, fLow ≤ f z)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖)
    (hε : ε ≤ Real.exp (-2)) :
    ((succFinset x s k).card : ℝ) ≤
      (1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
          kappaStar p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
          ε ^ (-(((p : ℝ) + 1) / (p : ℝ))) +
        (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  have hsucc := card_succFinset_le hparam hf hsmooth hf_low htens hσ0 hrun hg_ge
  have hκup_ge : 8 ≤ kappaUp p σMin ϑ ς θ₁ M₀ M₁ :=
    eight_le_kappaUp hparam.p_ge_one σMin ς hparam.ϑ_ge_one hparam.θ₁_ge_one M₀ M₁
  have hlog_le := log_div_le_log_mul_abs_log hκup_ge hparam.ε_pos hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hσMax_pos : 0 < sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    sigmaMax_pos p (hrun.sigma_pos hparam 0 (Nat.zero_le _))
      (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃) M₀ M₁
  have hks_pos : 0 < kappaSup p κθ θ₁ := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hf_diff : 0 ≤ f (x 0) - fLow := sub_nonneg.mpr (hf_low (x 0))
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  have hς_pos : 0 < ς := hparam.ς_pos
  have hκstar_nonneg : 0 ≤ kappaStar p κθ θ₁ η₁ ς
      (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow := by
    rw [kappaStar_def]
    positivity
  have hε_pow_nonneg : 0 ≤ ε ^ (-(((p : ℝ) + 1) / (p : ℝ))) :=
    Real.rpow_nonneg hparam.ε_pos.le _
  refine hsucc.trans ?_
  gcongr

/-- Nonconvex total-iteration bound with product logarithmic factor
`Real.log (kappaUp ...) * |Real.log ε|` under `ε ≤ Real.exp (-2)`. -/
theorem iter_le_of_le_exp_neg_two
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hf_low : ∀ z : E, fLow ≤ f z)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖)
    (hε : ε ≤ Real.exp (-2)) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (kappaUp p σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
              kappaStar p κθ θ₁ η₁ ς
                (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
              ε ^ (-(((p : ℝ) + 1) / (p : ℝ))) +
            (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have hσMax_pos : 0 < sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    sigmaMax_pos p (hrun.sigma_pos hparam 0 (Nat.zero_le _))
      (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃) M₀ M₁
  have hσk := sigma_le_sigmaMax hparam hf hsmooth htens hσ0 hrun k (Nat.le_succ k)
  have hiter := le_card_succFinset_mul_add_log hparam (hrun.mono (Nat.le_succ k)) hσMax_pos hσk
  have hsucc := card_succFinset_le_of_le_exp_neg_two hparam hf hsmooth hf_low htens hσ0 hrun
    hg_ge hε
  have hlogγ₂ : 0 < Real.log γ₂ := Real.log_pos hparam.γ₂_gt_one
  have hcoeff : 0 ≤ 1 + |Real.log γ₁| / Real.log γ₂ := by positivity
  rw [mul_comm ((succFinset x s k).card : ℝ)] at hiter
  exact hiter.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsucc hcoeff) _)

/-- Second-order (`p = 2`) specialization of the unconditional nonconvex total-iteration bound
using `kappaStarTwo`. -/
theorem iter_le_two
    {f : E → ℝ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ 2 f) (hsmooth : HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ)
    (hf_low : ∀ z : E, fLow ≤ f z)
    (htens : HasLowerBoundedDirectionalTensors f 2 M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (kappaUp 2 σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
              kappaStarTwo κθ θ₁ η₁ ς
                (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
              ε ^ (-((3 : ℝ) / 2)) +
            (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have h := iter_le_of_isARpLSRunUpTo hparam hf hsmooth hf_low htens hσ0 hrun hg_ge
  rw [kappaStar_two_eq _ _ _ _ _ _ _ hparam.κθ_ge_one hparam.θ₁_ge_one,
    show (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num] at h
  exact h

/-- Second-order (`p = 2`) specialization of the nonconvex total-iteration bound with product
logarithmic factor under `ε ≤ Real.exp (-2)`. -/
theorem iter_le_two_of_le_exp_neg_two
    {f : E → ℝ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ 2 f) (hsmooth : HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ)
    (hf_low : ∀ z : E, fLow ≤ f z)
    (htens : HasLowerBoundedDirectionalTensors f 2 M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hg_ge : ∀ i ≤ k, ε ≤ ‖gradient f (x i)‖)
    (hε : ε ≤ Real.exp (-2)) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (kappaUp 2 σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
              kappaStarTwo κθ θ₁ η₁ ς
                (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
              ε ^ (-((3 : ℝ) / 2)) +
            (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have h := iter_le_of_le_exp_neg_two hparam hf hsmooth hf_low htens hσ0 hrun hg_ge hε
  rw [kappaStar_two_eq _ _ _ _ _ _ _ hparam.κθ_ge_one hparam.θ₁_ge_one,
    show (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num] at h
  exact h

end NonconvexComplexity

end Papers.arxiv_2606_30225
