module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.BinomialApprox

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Saddle-Point Weight Window for Annealed First Moments

Establishes the remainder Lipschitz bound on `w^α Γ(1 - α) - n q_w`, constructs the exact
saddle-point weight `saddleWeight` solving `n q_{w_*} = k`, defines the central Pareto weight
window `[windowLower, windowUpper]` around `z_* = w_*^α Γ(1 - α)`, and proves its rescaled
limits and uniform remainder oscillation decay across all `α ∈ (0, 1)`.

## Main declarations

* `mul_successProb_sub_bound`, `abs_mul_successProb_rem_sub_le`: remainder bounds and increment
  estimate for `w^α Γ(1 - α) - n q_w` (equations (S15)–(S16)).
* `saddleWeight`, `mul_successProb_saddleWeight`: exact saddle-point weight `w_*(n, k)` satisfying
  `n q_{w_*} = k` for `0 < k < n`.
* `windowCenterZ`, `windowLower`, `windowUpper`, `tendsto_windowCenterZ_div_k`,
  `tendsto_windowLower_rescaled`, `tendsto_windowUpper_rescaled`,
  `tendsto_window_rem_osc_div_k_rpow`: rescaled limits and uniform remainder oscillation decay
  on the central Pareto window (equations (S22)–(S26)).

## Source correspondence

* Supplementary Information Section I (`app:firstMoments`), equations (S15)–(S16) and (S22)–(S26)
  in `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped Topology
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### Remainder Bounds and Lipschitz Increment Estimate -/

/-- Sharp remainder bound for the conditional neighbor connection probability
(equations (S15)–(S16)):
`0 ≤ w^α Γ(1 - α) - n q_w ≤ (α / (1 - α)) * w * n^{-1/(2α)} * n^{(2α - 1)/(2α)}`. -/
lemma mul_successProb_sub_bound {n : ℕ} {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < n) (hw : 0 ≤ w) :
    0 ≤ w ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w ∧
      w ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w ≤
        (α / (1 - α)) * (w * (n : ℝ) ^ (-(1 / (2 * α)))) * (n : ℝ) ^ ((2 * α - 1) / (2 * α)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsb := successProb_sub_bound (n := n) (w := w) hα0 hα1 hn hw
  have hid : (n : ℝ) * (w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w) =
      w ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w := by
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hnR.ne']
  refine ⟨?_, ?_⟩
  · rw [← hid]
    exact mul_nonneg hnR.le hsb.1
  · rw [← hid]
    calc (n : ℝ) * (w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w)
        ≤ (n : ℝ) * ((α / (1 - α)) * w * msmScale n α) :=
          mul_le_mul_of_nonneg_left hsb.2 hnR.le
      _ = (α / (1 - α)) * w * ((n : ℝ) * msmScale n α) := by ring
      _ = (α / (1 - α)) * (w * (n : ℝ) ^ (-(1 / (2 * α)))) *
            (n : ℝ) ^ ((2 * α - 1) / (2 * α)) := by
          have hexp : (n : ℝ) * msmScale n α =
              (n : ℝ) ^ (-(1 / (2 * α))) * (n : ℝ) ^ ((2 * α - 1) / (2 * α)) := by
            rw [msmScale_def]
            nth_rw 1 [← rpow_one (n : ℝ)]
            rw [← rpow_add hnR, ← rpow_add hnR]
            congr 1
            field_simp [hα0.ne']
            ring
          rw [hexp]
          ring

/-- Exact remainder representation multiplied by `n`:
`w^α Γ(1 - α) - n q_w = n * ∫_{s ∈ (0, 1]} (1 - exp(-w s δ_n)) α s^{-(α + 1)} ds`. -/
lemma mul_successProb_rem_eq_integral_Ioc_one {n : ℕ} {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < n) (hw : 0 ≤ w) :
    w ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w =
      (n : ℝ) * ∫ s in Ioc (0 : ℝ) 1,
        (1 - Real.exp (-(w * s * msmScale n α))) * (α * s ^ (-(α + 1))) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp [zero_rpow hα0.ne', successProb_def]
  have h1 := successProb_eq_sub (n := n) (w := w) hα0 hα1 hn hw_pos.le
  have hid : w ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w =
      w ^ α * ∫ t in Ioc (0 : ℝ) (w * msmScale n α),
        (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) := by
    have hmul : (n : ℝ) * (w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w) =
        (n : ℝ) * ((w ^ α / (n : ℝ)) *
          ∫ t in Ioc (0 : ℝ) (w * msmScale n α),
            (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) :=
      congrArg ((n : ℝ) * ·) h1
    have hlhs : (n : ℝ) * (w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w) =
        w ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hnR.ne']
    have hrhs : (n : ℝ) * ((w ^ α / (n : ℝ)) *
          ∫ t in Ioc (0 : ℝ) (w * msmScale n α),
            (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) =
        w ^ α * ∫ t in Ioc (0 : ℝ) (w * msmScale n α),
          (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hnR.ne']
    rw [← hlhs, hmul, hrhs]
  rw [hid]
  set u0 := w * msmScale n α
  have hu0 : 0 < u0 := mul_pos hw_pos (msmScale_pos hn α)
  have hu0_rpow : u0 ^ α = w ^ α / (n : ℝ) := by
    rw [mul_rpow hw_pos.le (msmScale_nonneg n α), msmScale_def, ← rpow_mul hnR.le]
    have hexp : -(1 / α) * α = -1 := by field_simp [hα0.ne']
    rw [hexp, rpow_neg_one, div_eq_mul_inv]
  rw [← intervalIntegral.integral_of_le hu0.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) hu0.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hinv_eq : (∫ x in (0 : ℝ)..u0, (1 - Real.exp (-x)) * (α * x ^ (-(α + 1)))) =
      u0 * ∫ s in (0 : ℝ)..1, (1 - Real.exp (-(u0 * s))) * (α * (u0 * s) ^ (-(α + 1))) := by
    have hmul := congrArg (u0 * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hu0.ne', one_mul] at hmul
    exact hmul.symm
  rw [hinv_eq, intervalIntegral.integral_of_le zero_le_one, ← mul_assoc, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs0 : 0 < s := hs.1
  rw [mul_rpow hu0.le hs0.le]
  have hu0_comb : w ^ α * u0 * u0 ^ (-(α + 1)) = (n : ℝ) := by
    have hpow : u0 * u0 ^ (-(α + 1)) = (u0 ^ α)⁻¹ := by
      nth_rw 1 [← rpow_one u0]
      rw [← rpow_add hu0, ← rpow_neg hu0.le]
      congr 1; ring
    rw [mul_assoc, hpow, hu0_rpow, inv_div, mul_div_cancel₀ _ (rpow_pos_of_pos hw_pos _).ne']
  have harg : u0 * s = w * s * msmScale n α := by dsimp [u0]; ring
  rw [harg]
  calc w ^ α * u0 * ((1 - Real.exp (-(w * s * msmScale n α))) *
        (α * (u0 ^ (-(α + 1)) * s ^ (-(α + 1)))))
      = (w ^ α * u0 * u0 ^ (-(α + 1))) *
          ((1 - Real.exp (-(w * s * msmScale n α))) * (α * s ^ (-(α + 1)))) := by ring
    _ = _ := by rw [hu0_comb]

/-- Increment bound on the remainder `R_n(w) = w^α Γ(1 - α) - n q_w`: `R_n` satisfies
`|R_n(w₂) - R_n(w₁)| ≤ (α / (1 - α)) * |w₂ - w₁| * n * δ_n`. -/
lemma abs_mul_successProb_rem_sub_le {n : ℕ} {α w₁ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < n) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    |(w₂ ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w₂) -
        (w₁ ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α w₁)| ≤
      (α / (1 - α)) * |w₂ - w₁| * (n : ℝ) * msmScale n α := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mul_successProb_rem_eq_integral_Ioc_one hα0 hα1 hn hw₂,
    mul_successProb_rem_eq_integral_Ioc_one hα0 hα1 hn hw₁, ← mul_sub]
  have hint : ∀ w ≥ (0 : ℝ), IntegrableOn
      (fun s : ℝ ↦ (1 - Real.exp (-(w * s * msmScale n α))) * (α * s ^ (-(α + 1))))
      (Ioc (0 : ℝ) 1) := by
    intro w hw
    have hdom : IntegrableOn (fun s : ℝ ↦ (w * msmScale n α * α) * s ^ (-α)) (Ioc (0 : ℝ) 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).1).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 < s := hs.1
    have harg : 0 ≤ w * s * msmScale n α :=
      mul_nonneg (mul_nonneg hw hs0.le) (msmScale_nonneg n α)
    have h1 : 1 - Real.exp (-(w * s * msmScale n α)) ≤ w * s * msmScale n α := by
      linarith [Real.add_one_le_exp (-(w * s * msmScale n α))]
    have hnn : 0 ≤ 1 - Real.exp (-(w * s * msmScale n α)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
    calc (1 - Real.exp (-(w * s * msmScale n α))) * (α * s ^ (-(α + 1)))
        ≤ (w * s * msmScale n α) * (α * s ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (w * msmScale n α * α) * (s ^ (1 : ℝ) * s ^ (-(α + 1))) := by rw [rpow_one]; ring
      _ = (w * msmScale n α * α) * s ^ (-α) := by rw [← rpow_add hs0]; ring_nf
  rw [← integral_sub (hint w₂ hw₂) (hint w₁ hw₁), abs_mul, abs_of_pos hnR]
  have hexp_lip_gen : ∀ {u₁ u₂ s : ℝ}, 0 ≤ u₁ → 0 ≤ u₂ → 0 < s →
      |Real.exp (-(u₁ * s * msmScale n α)) -
        Real.exp (-(u₂ * s * msmScale n α))| ≤ |u₂ - u₁| * s * msmScale n α := by
    intro u₁ u₂ s hu₁ hu₂ hs0
    have hle_case : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
        |Real.exp (-(a * s * msmScale n α)) -
          Real.exp (-(b * s * msmScale n α))| ≤ |b - a| * s * msmScale n α := by
      intro a b ha hab
      have ha1 : 0 ≤ a * s * msmScale n α :=
        mul_nonneg (mul_nonneg ha hs0.le) (msmScale_nonneg n α)
      have hdiff_nn : 0 ≤ (b - a) * s * msmScale n α :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hs0.le) (msmScale_nonneg n α)
      have hexp_le : Real.exp (-(b * s * msmScale n α)) ≤
          Real.exp (-(a * s * msmScale n α)) := by
        refine Real.exp_le_exp.mpr ?_
        have : a * s * msmScale n α ≤ b * s * msmScale n α := by nlinarith
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonneg (sub_nonneg.mpr hab)]
      have hfac : Real.exp (-(a * s * msmScale n α)) - Real.exp (-(b * s * msmScale n α)) =
          Real.exp (-(a * s * msmScale n α)) *
            (1 - Real.exp (-((b - a) * s * msmScale n α))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have he1 : Real.exp (-(a * s * msmScale n α)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha1)
      have h1sub : 1 - Real.exp (-((b - a) * s * msmScale n α)) ≤
          (b - a) * s * msmScale n α := by
        linarith [Real.add_one_le_exp (-((b - a) * s * msmScale n α))]
      have h1nn : 0 ≤ 1 - Real.exp (-((b - a) * s * msmScale n α)) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hdiff_nn)]
      rw [hfac]
      calc Real.exp (-(a * s * msmScale n α)) *
            (1 - Real.exp (-((b - a) * s * msmScale n α)))
          ≤ 1 * ((b - a) * s * msmScale n α) :=
            mul_le_mul he1 h1sub h1nn zero_le_one
        _ = (b - a) * s * msmScale n α := one_mul _
    rcases le_total u₁ u₂ with h12 | h21
    · exact hle_case hu₁ h12
    · rw [abs_sub_comm, abs_sub_comm u₂ u₁]
      exact hle_case hu₂ h21
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (|w₂ - w₁| * msmScale n α * α) * s ^ (-α)) (Ioc (0 : ℝ) 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).1).const_mul _
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1,
      |((1 - Real.exp (-(w₂ * s * msmScale n α))) * (α * s ^ (-(α + 1)))) -
        ((1 - Real.exp (-(w₁ * s * msmScale n α))) * (α * s ^ (-(α + 1))))| ≤
        (|w₂ - w₁| * msmScale n α * α) * s ^ (-α) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hexp_lip := hexp_lip_gen hw₁ hw₂ hs0
    have hrew : ((1 - Real.exp (-(w₂ * s * msmScale n α))) * (α * s ^ (-(α + 1)))) -
        ((1 - Real.exp (-(w₁ * s * msmScale n α))) * (α * s ^ (-(α + 1)))) =
        (Real.exp (-(w₁ * s * msmScale n α)) - Real.exp (-(w₂ * s * msmScale n α))) *
          (α * s ^ (-(α + 1))) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α * s ^ (-(α + 1)))]
    calc |Real.exp (-(w₁ * s * msmScale n α)) - Real.exp (-(w₂ * s * msmScale n α))| *
          (α * s ^ (-(α + 1)))
        ≤ (|w₂ - w₁| * s * msmScale n α) * (α * s ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_right hexp_lip (by positivity)
      _ = (|w₂ - w₁| * msmScale n α * α) * (s ^ (1 : ℝ) * s ^ (-(α + 1))) := by
          rw [rpow_one]; ring
      _ = (|w₂ - w₁| * msmScale n α * α) * s ^ (-α) := by rw [← rpow_add hs0]; ring_nf
  have hint_abs : |∫ s in Ioc (0 : ℝ) 1,
      ((1 - Real.exp (-(w₂ * s * msmScale n α))) * (α * s ^ (-(α + 1))) -
        (1 - Real.exp (-(w₁ * s * msmScale n α))) * (α * s ^ (-(α + 1))))| ≤
      ∫ s in Ioc (0 : ℝ) 1, (|w₂ - w₁| * msmScale n α * α) * s ^ (-α) := by
    rw [← Real.norm_eq_abs]
    refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hpt s hs
  have heval : (∫ s in Ioc (0 : ℝ) 1, (|w₂ - w₁| * msmScale n α * α) * s ^ (-α)) =
      (α / (1 - α)) * |w₂ - w₁| * msmScale n α := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith), sub_zero]
    have : -α + 1 = 1 - α := by ring
    rw [this]
    ring
  calc (n : ℝ) * |∫ s in Ioc (0 : ℝ) 1, _|
      ≤ (n : ℝ) * ((α / (1 - α)) * |w₂ - w₁| * msmScale n α) := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left hint_abs hnR.le
    _ = (α / (1 - α)) * |w₂ - w₁| * (n : ℝ) * msmScale n α := by ring

/-! ### Exact Saddle-Point Weight `saddleWeight` and Central Window -/

lemma continuousOn_successProb (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (successProb n α) (Ici (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Ici (0 : ℝ)).domRestrict (successProb n α) = fun w : Ici (0 : ℝ) ↦
      ∫ s in Ioi (1 : ℝ), (1 - Real.exp (-((w : ℝ) * s * msmScale n α))) * paretoPDFReal 1 α s :=
    rfl
  rw [heq]
  refine continuous_of_dominated
    (bound := paretoPDFReal 1 α)
    (fun w ↦ (integrableOn_successProb_integrand hα w.2).aestronglyMeasurable)
    (fun w ↦ ?_)
    (integrableOn_paretoPDFReal_Ioi hα)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s _ ↦ by fun_prop))
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have harg : 0 ≤ (w : ℝ) * s * msmScale n α :=
    mul_nonneg (mul_nonneg w.2 hs0) (msmScale_nonneg n α)
  have h1 : 0 ≤ 1 - Real.exp (-((w : ℝ) * s * msmScale n α)) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
  have hpdf := paretoPDFReal_nonneg zero_le_one hα.le s
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 hpdf)]
  exact mul_le_of_le_one_left hpdf (by linarith [Real.exp_pos (-((w : ℝ) * s * msmScale n α))])

/-- Monotonicity of `successProb n α w` in the vertex weight `w ≥ 0`. -/
lemma successProb_mono {n : ℕ} {α w₁ w₂ : ℝ} (hα : 0 < α) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    successProb n α w₁ ≤ successProb n α w₂ := by
  have hw₂ : 0 ≤ w₂ := hw₁.trans hw
  rw [successProb_def, successProb_def]
  refine setIntegral_mono_on
    (integrableOn_successProb_integrand hα hw₁)
    (integrableOn_successProb_integrand hα hw₂)
    measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have hd := msmScale_nonneg n α
  have harg : -(w₂ * s * msmScale n α) ≤ -(w₁ * s * msmScale n α) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hs0) hd)
  refine mul_le_mul_of_nonneg_right ?_ (paretoPDFReal_nonneg zero_le_one hα.le s)
  linarith [Real.exp_le_exp.mpr harg]

/-- Window exponent `5 / 8 ∈ (1 / 2, 2 / 3)`. -/
noncomputable def windowExp : ℝ := 5 / 8

theorem windowExp_def : windowExp = 5 / 8 := by rfl

/-- Exact saddle-point weight `w_*(n, k) ≥ 0` solving `n * successProb n α w_* = k` whenever
`0 < k < n` and `0 < α` (returning `0` otherwise). -/
noncomputable def saddleWeight (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  if h : 0 < α ∧ 0 < k ∧ k < n then
    Classical.choose (show ∃ w ∈ Ici (0 : ℝ), (n : ℝ) * successProb n α w = (k : ℝ) from by
      obtain ⟨hα0, hk0, hkn⟩ := h
      have hn0 : 0 < n := hk0.trans hkn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      have hknR : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      let f : ℝ → ℝ := fun w ↦ (n : ℝ) * successProb n α w
      have hf_cont : ContinuousOn f (Ici (0 : ℝ)) :=
        continuousOn_const.mul (continuousOn_successProb n hα0)
      have hf0 : f 0 = 0 := by simp [f, successProb_def]
      let q_target := ((k : ℝ) + (n : ℝ)) / (2 * (n : ℝ))
      have hqt_pos : 0 < q_target := by dsimp [q_target]; positivity
      have hqt_gt : (k : ℝ) / (n : ℝ) < q_target := by
        dsimp [q_target]; field_simp [hnR.ne']; linarith
      have hqt_lt1 : q_target < 1 := by
        dsimp [q_target]; rw [div_lt_one (by positivity)]; linarith
      have h1_sub_pos : 0 < 1 - q_target := sub_pos.mpr hqt_lt1
      have h1_sub_le1 : 1 - q_target ≤ 1 := by linarith
      let W := -Real.log (1 - q_target) / msmScale n α
      have hW_nn : 0 ≤ W :=
        div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1_sub_pos.le h1_sub_le1))
          (msmScale_nonneg n α)
      have hfW : (k : ℝ) ≤ f W := by
        have hspW : q_target ≤ successProb n α W := by
          have h1 : q_target = ∫ s in Ioi (1 : ℝ), q_target * paretoPDFReal 1 α s := by
            rw [integral_const_mul, integral_paretoPDFReal_Ioi hα0, mul_one]
          rw [h1, successProb_def]
          refine setIntegral_mono_on
            ((integrableOn_paretoPDFReal_Ioi hα0).const_mul q_target)
            (integrableOn_successProb_integrand hα0 hW_nn)
            measurableSet_Ioi fun s hs ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (paretoPDFReal_nonneg zero_le_one hα0.le s)
          have hd_pos := msmScale_pos hn0 α
          have hWs : -Real.log (1 - q_target) ≤ W * s * msmScale n α := by
            have hW_eq : W * msmScale n α = -Real.log (1 - q_target) :=
              div_mul_cancel₀ _ hd_pos.ne'
            have hlog_nn : 0 ≤ -Real.log (1 - q_target) :=
              neg_nonneg.mpr (Real.log_nonpos h1_sub_pos.le h1_sub_le1)
            calc -Real.log (1 - q_target) = (-Real.log (1 - q_target)) * 1 := (mul_one _).symm
              _ ≤ (-Real.log (1 - q_target)) * s :=
                  mul_le_mul_of_nonneg_left hs.le hlog_nn
              _ = W * s * msmScale n α := by rw [← hW_eq]; ring
          have hexp : Real.exp (-(W * s * msmScale n α)) ≤ 1 - q_target := by
            calc Real.exp (-(W * s * msmScale n α))
                ≤ Real.exp (Real.log (1 - q_target)) := Real.exp_le_exp.mpr (by linarith)
              _ = 1 - q_target := Real.exp_log h1_sub_pos
          linarith
        dsimp [f]
        have hkn_q : (k : ℝ) < q_target * (n : ℝ) := (div_lt_iff₀ hnR).mp hqt_gt
        nlinarith
      obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hW_nn (hf_cont.mono Icc_subset_Ici_self)
        ⟨by rw [hf0]; exact hkR.le, hfW⟩
      exact ⟨w, hw_mem.1, hw_eq⟩)
  else 0

lemma saddleWeight_nonneg (n : ℕ) (α : ℝ) (k : ℕ) : 0 ≤ saddleWeight n α k := by
  dsimp [saddleWeight]
  split_ifs with h
  · exact (Classical.choose_spec (p := fun w ↦ w ∈ Ici (0 : ℝ) ∧
      (n : ℝ) * successProb n α w = (k : ℝ)) _).1
  · exact le_rfl

lemma mul_successProb_saddleWeight {n k : ℕ} {α : ℝ} (hα0 : 0 < α) (hk0 : 0 < k) (hkn : k < n) :
    (n : ℝ) * successProb n α (saddleWeight n α k) = (k : ℝ) := by
  dsimp [saddleWeight]
  split_ifs with h
  · exact (Classical.choose_spec (p := fun w ↦ w ∈ Ici (0 : ℝ) ∧
      (n : ℝ) * successProb n α w = (k : ℝ)) _).2
  · exact False.elim (h ⟨hα0, hk0, hkn⟩)

/-- Center `z_*(n, k) = (saddleWeight n α k)^α * Γ(1 - α)` in `z`-coordinates. -/
noncomputable def windowCenterZ (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  (saddleWeight n α k) ^ α * Real.Gamma (1 - α)

theorem windowCenterZ_def (n : ℕ) (α : ℝ) (k : ℕ) :
    windowCenterZ n α k = (saddleWeight n α k) ^ α * Real.Gamma (1 - α) := by rfl

/-- Lower weight-window endpoint `w_-(n, k) = ((z_*(n, k) - k^{5/8}) / Γ(1 - α))^{1/α}`. -/
noncomputable def windowLower (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ((windowCenterZ n α k - (k : ℝ) ^ windowExp) / Real.Gamma (1 - α)) ^ (1 / α)

theorem windowLower_def (n : ℕ) (α : ℝ) (k : ℕ) :
    windowLower n α k =
      ((windowCenterZ n α k - (k : ℝ) ^ windowExp) / Real.Gamma (1 - α)) ^ (1 / α) := by rfl

/-- Upper weight-window endpoint `w_+(n, k) = ((z_*(n, k) + k^{5/8}) / Γ(1 - α))^{1/α}`. -/
noncomputable def windowUpper (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ((windowCenterZ n α k + (k : ℝ) ^ windowExp) / Real.Gamma (1 - α)) ^ (1 / α)

theorem windowUpper_def (n : ℕ) (α : ℝ) (k : ℕ) :
    windowUpper n α k =
      ((windowCenterZ n α k + (k : ℝ) ^ windowExp) / Real.Gamma (1 - α)) ^ (1 / α) := by rfl

lemma tendsto_nat_of_div_sqrt_tendsto {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto k atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have h1 : ∀ᶠ n : ℕ in atTop, a / 2 < (k n : ℝ) / Real.sqrt n :=
    (tendsto_order.mp hk).1 (a / 2) (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, (2 * (b : ℝ) / a) ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hk_gt, hn_ge, hn_pos⟩ := hN n hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hsqrt_ge : 2 * (b : ℝ) / a ≤ Real.sqrt n := by
    have hnn : 0 ≤ 2 * (b : ℝ) / a := by positivity
    calc 2 * (b : ℝ) / a = Real.sqrt ((2 * (b : ℝ) / a) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn_ge
  have hb_le : (b : ℝ) ≤ (k n : ℝ) := by
    have hmul : (a / 2) * Real.sqrt n < (k n : ℝ) := (lt_div_iff₀ hsqrt_pos).mp hk_gt
    have hprod : (b : ℝ) ≤ (a / 2) * Real.sqrt n := by
      calc (b : ℝ) = (a / 2) * (2 * (b : ℝ) / a) := by field_simp [ha.ne']
        _ ≤ (a / 2) * Real.sqrt n := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
    linarith
  exact Nat.cast_le.mp hb_le

lemma tendsto_div_n_zero_of_div_sqrt_tendsto {a : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul0 : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / Real.sqrt n) * (Real.sqrt n)⁻¹)
      atTop (𝓝 (a * 0)) := hk.mul hinv
  rw [mul_zero] at hmul0
  refine hmul0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (k n : ℝ) / Real.sqrt n * (Real.sqrt n)⁻¹
      = (k n : ℝ) / (Real.sqrt n * Real.sqrt n) := by rw [← div_eq_mul_inv, div_div]
    _ = (k n : ℝ) / (n : ℝ) := by rw [Real.mul_self_sqrt hnR.le]

/-- Asymptotic equivalence `windowCenterZ n α (k n) / k n → 1` (equation (S26)):
at the exact saddle-point `n q_{w_*} = k_n`, `w_*^α Γ(1 - α) = k_n (1 + o(1))`. -/
lemma tendsto_windowCenterZ_div_k {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ windowCenterZ n α (k n) / (k n : ℝ)) atTop (𝓝 1) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_lt_n : ∀ᶠ n : ℕ in atTop, k n < n := by
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_order.mp (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).2 1 zero_lt_one] with n hn hlt
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact_mod_cast (div_lt_one hnR).mp hlt
  let W2 : ℕ → ℝ := fun n ↦ (2 * (k n : ℝ) / Real.Gamma (1 - α)) ^ (1 / α)
  have hW2_delta : Tendsto (fun n : ℕ ↦ W2 n * msmScale n α) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2 * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α)) ^ (1 / α))
        atTop (𝓝 ((2 * 0 / Real.Gamma (1 - α)) ^ (1 / α))) := by
      refine (Real.continuousAt_rpow_const _ (1 / α) (Or.inr (by positivity))).tendsto.comp ?_
      exact ((tendsto_const_nhds.mul (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).div_const _)
    simp only [mul_zero, zero_div, zero_rpow (by positivity : (1 / α) ≠ 0)] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def, W2]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd_pow : msmScale n α = ((n : ℝ)⁻¹) ^ (1 / α) := by
      rw [msmScale_def, inv_rpow hnR.le, ← rpow_neg hnR.le]
    rw [hd_pow, ← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hnR.ne', hG.ne']
  have hrem_ratio_zero : Tendsto (fun n : ℕ ↦
      (2 / Real.Gamma (1 - α)) * ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α)))
      atTop (𝓝 0) := by
    have hrpow0 : Tendsto (fun n : ℕ ↦ (W2 n * msmScale n α) ^ (1 - α)) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith)] at hc
      exact hc.comp hW2_delta
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hrpow0)
  have hw_le_W2 : ∀ᶠ n : ℕ in atTop, saddleWeight n α (k n) ≤ W2 n := by
    filter_upwards [hk_nat.eventually (eventually_gt_atTop 0), hk_lt_n,
      (tendsto_order.mp hrem_ratio_zero).2 1 zero_lt_one] with n hk0 hkn hsm
    have hn0 : 0 < n := hk0.trans hkn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
    have hW2_pos : 0 < W2 n := rpow_pos_of_pos (div_pos (by positivity) hG) _
    have hW2_alpha : (W2 n) ^ α * Real.Gamma (1 - α) = 2 * (k n : ℝ) := by
      dsimp [W2]
      rw [← rpow_mul (div_nonneg (by positivity) hG.le), one_div_mul_cancel hα0.ne',
        rpow_one, div_mul_cancel₀ _ hG.ne']
    have hsb := (successProb_sub_bound (n := n) (w := W2 n) hα0 hα1 hn0 hW2_pos.le).2
    have hrem_W2 : (W2 n) ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α (W2 n) ≤
        (k n : ℝ) * ((2 / Real.Gamma (1 - α)) *
          ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α))) := by
      have hid1 : (n : ℝ) * ((W2 n) ^ α / (n : ℝ) * Real.Gamma (1 - α) -
          successProb n α (W2 n)) =
          (W2 n) ^ α * Real.Gamma (1 - α) - (n : ℝ) * successProb n α (W2 n) := by
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hnR.ne']
      have hd_pos := msmScale_pos hn0 α
      have hu : W2 n * msmScale n α =
          (W2 n * msmScale n α) ^ α * (W2 n * msmScale n α) ^ (1 - α) := by
        rw [← rpow_add (mul_pos hW2_pos hd_pos)]
        have : α + (1 - α) = 1 := by ring
        rw [this, rpow_one]
      have hu_a : (W2 n * msmScale n α) ^ α = (W2 n) ^ α / (n : ℝ) := by
        rw [mul_rpow hW2_pos.le hd_pos.le, msmScale_def, ← rpow_mul hnR.le]
        have : -(1 / α) * α = -1 := by field_simp [hα0.ne']
        rw [this, rpow_neg_one, div_eq_mul_inv]
      have hW2a : (W2 n) ^ α = 2 * (k n : ℝ) / Real.Gamma (1 - α) := by
        rw [← hW2_alpha, mul_div_cancel_right₀ _ hG.ne']
      have hid2 : (n : ℝ) * ((α / (1 - α)) * W2 n * msmScale n α) =
          (k n : ℝ) * ((2 / Real.Gamma (1 - α)) *
            ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α))) := by
        calc (n : ℝ) * ((α / (1 - α)) * W2 n * msmScale n α)
            = (n : ℝ) * ((α / (1 - α)) * (W2 n * msmScale n α)) := by ring
          _ = (n : ℝ) * ((α / (1 - α)) *
                ((W2 n * msmScale n α) ^ α * (W2 n * msmScale n α) ^ (1 - α))) := by rw [← hu]
          _ = (W2 n) ^ α * ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α)) := by
                rw [hu_a]; field_simp [hnR.ne']
          _ = _ := by rw [hW2a]; ring
      rw [← hid1, ← hid2]
      exact mul_le_mul_of_nonneg_left hsb hnR.le
    have hsp_gt : (k n : ℝ) < (n : ℝ) * successProb n α (W2 n) := by
      have : (k n : ℝ) * ((2 / Real.Gamma (1 - α)) *
          ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α))) < (k n : ℝ) * 1 :=
        mul_lt_mul_of_pos_left hsm hkR
      linarith [hW2_alpha, hrem_W2]
    by_contra hgt
    push Not at hgt
    have hmono := successProb_mono (n := n) hα0 hW2_pos.le hgt.le
    have hle := mul_le_mul_of_nonneg_left hmono hnR.le
    rw [mul_successProb_saddleWeight hα0 hk0 hkn] at hle
    linarith
  have hup_lim : Tendsto (fun n : ℕ ↦ 1 +
      (2 / Real.Gamma (1 - α)) * ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α)))
      atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hrem_ratio_zero
  rw [add_zero] at hup_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [hk_nat.eventually (eventually_gt_atTop 0), hk_lt_n] with n hk0 hkn
    have hn0 : 0 < n := hk0.trans hkn
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
    have hsb := (mul_successProb_sub_bound (n := n) (w := saddleWeight n α (k n))
      hα0 hα1 hn0 (saddleWeight_nonneg n α (k n))).1
    rw [mul_successProb_saddleWeight hα0 hk0 hkn] at hsb
    dsimp [windowCenterZ]
    exact (one_le_div hkR).mpr (by linarith)
  · filter_upwards [hk_nat.eventually (eventually_gt_atTop 0), hk_lt_n, hw_le_W2] with n hk0 hkn hw2
    have hn0 : 0 < n := hk0.trans hkn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
    have hW2_pos : 0 < W2 n := rpow_pos_of_pos (div_pos (by positivity) hG) _
    have hW2_alpha : (W2 n) ^ α * Real.Gamma (1 - α) = 2 * (k n : ℝ) := by
      dsimp [W2]
      rw [← rpow_mul (div_nonneg (by positivity) hG.le), one_div_mul_cancel hα0.ne',
        rpow_one, div_mul_cancel₀ _ hG.ne']
    have hsb := (successProb_sub_bound (n := n) (w := saddleWeight n α (k n))
      hα0 hα1 hn0 (saddleWeight_nonneg n α (k n))).2
    have hmul_sb := mul_le_mul_of_nonneg_left hsb hnR.le
    have hid1 : (n : ℝ) * ((saddleWeight n α (k n)) ^ α / (n : ℝ) * Real.Gamma (1 - α) -
        successProb n α (saddleWeight n α (k n))) =
        windowCenterZ n α (k n) - (k n : ℝ) := by
      have hm := mul_successProb_saddleWeight (α := α) hα0 hk0 hkn
      rw [windowCenterZ_def, mul_sub, hm, ← mul_assoc, mul_div_cancel₀ _ hnR.ne']
    have hrhs_le : (n : ℝ) * ((α / (1 - α)) * saddleWeight n α (k n) * msmScale n α) ≤
        (k n : ℝ) * ((2 / Real.Gamma (1 - α)) *
          ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α))) := by
      have hd_pos := msmScale_pos hn0 α
      have hu : W2 n * msmScale n α =
          (W2 n * msmScale n α) ^ α * (W2 n * msmScale n α) ^ (1 - α) := by
        rw [← rpow_add (mul_pos hW2_pos hd_pos)]
        have : α + (1 - α) = 1 := by ring
        rw [this, rpow_one]
      have hu_a : (W2 n * msmScale n α) ^ α = (W2 n) ^ α / (n : ℝ) := by
        rw [mul_rpow hW2_pos.le hd_pos.le, msmScale_def, ← rpow_mul hnR.le]
        have : -(1 / α) * α = -1 := by field_simp [hα0.ne']
        rw [this, rpow_neg_one, div_eq_mul_inv]
      have hW2a : (W2 n) ^ α = 2 * (k n : ℝ) / Real.Gamma (1 - α) := by
        rw [← hW2_alpha, mul_div_cancel_right₀ _ hG.ne']
      calc (n : ℝ) * ((α / (1 - α)) * saddleWeight n α (k n) * msmScale n α)
          ≤ (n : ℝ) * ((α / (1 - α)) * W2 n * msmScale n α) := by
            refine mul_le_mul_of_nonneg_left ?_ hnR.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw2 (div_nonneg hα0.le (by linarith))) hd_pos.le
        _ = (n : ℝ) * ((α / (1 - α)) *
              ((W2 n * msmScale n α) ^ α * (W2 n * msmScale n α) ^ (1 - α))) := by
              rw [← hu]; ring
        _ = (W2 n) ^ α * ((α / (1 - α)) * (W2 n * msmScale n α) ^ (1 - α)) := by
              rw [hu_a]; field_simp [hnR.ne']
        _ = _ := by rw [hW2a]; ring
    rw [div_le_iff₀ hkR]
    linarith

lemma tendsto_windowLower_rescaled {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))))
      atTop (𝓝 (a ^ (1 / α) * tauConst α)) := by
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_of_div_sqrt_tendsto ha hk)
  have hθ1 : windowExp < 1 := by rw [windowExp_def]; norm_num
  have hneg : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 - windowExp))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hk_top
  have hz := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hbase : Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / Real.sqrt n) *
        (windowCenterZ n α (k n) / (k n : ℝ) - (k n : ℝ) ^ (-(1 - windowExp))) /
        Real.Gamma (1 - α))
      atTop (𝓝 (a * (1 - 0) / Real.Gamma (1 - α))) :=
    (hk.mul (hz.sub hneg)).div_const _
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hlim_pos : 0 < a * (1 - 0) / Real.Gamma (1 - α) := by positivity
  have hrpow := (Real.continuousAt_rpow_const _ (1 / α) (Or.inl hlim_pos.ne')).tendsto.comp hbase
  have htarget : (a * (1 - 0) / Real.Gamma (1 - α)) ^ (1 / α) = a ^ (1 / α) * tauConst α := by
    rw [sub_zero, mul_one, div_eq_mul_inv,
      mul_rpow ha.le (inv_nonneg.mpr hG.le), inv_rpow hG.le, ← rpow_neg hG.le, tauConst_def]
  rw [htarget] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    hk_top.eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_order.mp hz).1 (3 / 4) (by norm_num),
    (tendsto_order.mp hneg).2 (1 / 2) (by norm_num)] with n hn hk1 hz_gt hneg_lt
  dsimp only [Function.comp_def, windowLower]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) < k n := zero_lt_one.trans hk1
  have hk_pow : (k n : ℝ) * (k n : ℝ) ^ (-(1 - windowExp)) = (k n : ℝ) ^ windowExp := by
    nth_rw 1 [← rpow_one (k n : ℝ)]
    rw [← rpow_add hk0]
    congr 1; ring
  have hsub_eq : windowCenterZ n α (k n) - (k n : ℝ) ^ windowExp =
      (k n : ℝ) * (windowCenterZ n α (k n) / (k n : ℝ) - (k n : ℝ) ^ (-(1 - windowExp))) := by
    rw [mul_sub, mul_div_cancel₀ _ hk0.ne', hk_pow]
  have hdiff_pos : 0 < windowCenterZ n α (k n) - (k n : ℝ) ^ windowExp := by
    rw [hsub_eq]
    exact mul_pos hk0 (by linarith)
  have hn_pow : (n : ℝ) ^ (-(1 / (2 * α))) = ((Real.sqrt n)⁻¹) ^ (1 / α) := by
    rw [Real.sqrt_eq_rpow, ← rpow_neg_one ((n : ℝ) ^ (1 / 2 : ℝ)),
      ← rpow_mul hnR.le, ← rpow_mul hnR.le]
    congr 1; ring
  rw [hn_pow, ← mul_rpow (div_nonneg hdiff_pos.le hG.le)
    (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  congr 1
  rw [hsub_eq]
  field_simp [hG.ne', (Real.sqrt_pos.mpr hnR).ne']

lemma tendsto_windowUpper_rescaled {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ windowUpper n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))))
      atTop (𝓝 (a ^ (1 / α) * tauConst α)) := by
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_of_div_sqrt_tendsto ha hk)
  have hθ1 : windowExp < 1 := by rw [windowExp_def]; norm_num
  have hneg : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 - windowExp))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hk_top
  have hz := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hbase : Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / Real.sqrt n) *
        (windowCenterZ n α (k n) / (k n : ℝ) + (k n : ℝ) ^ (-(1 - windowExp))) /
        Real.Gamma (1 - α))
      atTop (𝓝 (a * (1 + 0) / Real.Gamma (1 - α))) :=
    (hk.mul (hz.add hneg)).div_const _
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hlim_pos : 0 < a * (1 + 0) / Real.Gamma (1 - α) := by positivity
  have hrpow := (Real.continuousAt_rpow_const _ (1 / α) (Or.inl hlim_pos.ne')).tendsto.comp hbase
  have htarget : (a * (1 + 0) / Real.Gamma (1 - α)) ^ (1 / α) = a ^ (1 / α) * tauConst α := by
    rw [add_zero, mul_one, div_eq_mul_inv,
      mul_rpow ha.le (inv_nonneg.mpr hG.le), inv_rpow hG.le, ← rpow_neg hG.le, tauConst_def]
  rw [htarget] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    hk_top.eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_order.mp hz).1 (3 / 4) (by norm_num)] with n hn hk1 hz_gt
  dsimp only [Function.comp_def, windowUpper]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) < k n := zero_lt_one.trans hk1
  have hk_pow : (k n : ℝ) * (k n : ℝ) ^ (-(1 - windowExp)) = (k n : ℝ) ^ windowExp := by
    nth_rw 1 [← rpow_one (k n : ℝ)]
    rw [← rpow_add hk0]
    congr 1; ring
  have hadd_eq : windowCenterZ n α (k n) + (k n : ℝ) ^ windowExp =
      (k n : ℝ) * (windowCenterZ n α (k n) / (k n : ℝ) + (k n : ℝ) ^ (-(1 - windowExp))) := by
    rw [mul_add, mul_div_cancel₀ _ hk0.ne', hk_pow]
  have hadd_pos : 0 < windowCenterZ n α (k n) + (k n : ℝ) ^ windowExp := by
    rw [hadd_eq]
    have : 0 ≤ (k n : ℝ) ^ (-(1 - windowExp)) := rpow_nonneg hk0.le _
    exact mul_pos hk0 (by linarith)
  have hn_pow : (n : ℝ) ^ (-(1 / (2 * α))) = ((Real.sqrt n)⁻¹) ^ (1 / α) := by
    rw [Real.sqrt_eq_rpow, ← rpow_neg_one ((n : ℝ) ^ (1 / 2 : ℝ)),
      ← rpow_mul hnR.le, ← rpow_mul hnR.le]
    congr 1; ring
  rw [hn_pow, ← mul_rpow (div_nonneg hadd_pos.le hG.le)
    (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  congr 1
  rw [hadd_eq]
  field_simp [hG.ne', (Real.sqrt_pos.mpr hnR).ne']

/-- Uniform remainder-shift bound across the central window `[windowLower, windowUpper]`:
`((α / (1 - α)) * (windowUpper - windowLower) * n * δ_n) / (k_n)^θ → 0` for all `α ∈ (0, 1)`. -/
lemma tendsto_window_rem_osc_div_k_rpow {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦
      ((α / (1 - α)) * (windowUpper n α (k n) - windowLower n α (k n)) *
        (n : ℝ) * msmScale n α) / (k n : ℝ) ^ windowExp)
      atTop (𝓝 0) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hz := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hθ1 : windowExp < 1 := by rw [windowExp_def]; norm_num
  let t : ℕ → ℝ := fun n ↦ (k n : ℝ) ^ windowExp / windowCenterZ n α (k n)
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 - windowExp))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp hk_top
    have hdiv : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 - windowExp)) /
        (windowCenterZ n α (k n) / (k n : ℝ))) atTop (𝓝 (0 / 1)) :=
      hneg.div hz one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hk_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hk0
    dsimp [t]
    have hpow : (k n : ℝ) ^ windowExp = (k n : ℝ) * (k n : ℝ) ^ (-(1 - windowExp)) := by
      nth_rw 2 [← rpow_one (k n : ℝ)]
      rw [← rpow_add hk0]
      congr 1; ring
    rw [hpow]
    field_simp [hk0.ne']
  have hdiff_quot : Tendsto (fun x : ℝ ↦ ((1 + x) ^ (1 / α) - (1 - x) ^ (1 / α)) / x)
      (𝓝[≠] 0) (𝓝 (2 * (1 / α))) := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (1 / α)) (1 / α) 0 := by
      have h :=
        ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := 1 / α) (Or.inl (by norm_num))
      simpa using h
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (1 / α)) (-(1 / α)) 0 := by
      have h :=
        ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (p := 1 / α) (Or.inl (by norm_num))
      simpa using h
    have hd := hd1.sub hd2
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hval : 1 / α - -(1 / α) = 2 * (1 / α) := by ring
    rw [hval] at hd
    refine hd.congr' ?_
    refine Eventually.of_forall fun x ↦ ?_
    simp [slope_def_field]
  have ht_nhdsWithin : Tendsto t atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨ht_zero, ?_⟩
    filter_upwards [hk_top.eventually (eventually_gt_atTop (0 : ℝ)),
      (tendsto_order.mp hz).1 (1 / 2) (by norm_num)] with n hk0 hz_gt
    rw [Set.mem_compl_singleton_iff]
    dsimp [t]
    have hz_pos : 0 < windowCenterZ n α (k n) := by
      have := (lt_div_iff₀ hk0).mp hz_gt
      linarith
    exact (div_pos (rpow_pos_of_pos hk0 _) hz_pos).ne'
  have hquot_seq : Tendsto (fun n : ℕ ↦ ((1 + t n) ^ (1 / α) - (1 - t n) ^ (1 / α)) / t n)
      atTop (𝓝 (2 * (1 / α))) := hdiff_quot.comp ht_nhdsWithin
  have hscale_zero : Tendsto (fun n : ℕ ↦
      ((windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α)) ^
        ((1 - α) / α))
      atTop (𝓝 0) := by
    have hexp_pos : 0 < (1 - α) / α := div_pos (by linarith) hα0
    have hbase0 : Tendsto (fun n : ℕ ↦
        (windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α))
        atTop (𝓝 (1 * 0 / Real.Gamma (1 - α))) :=
      (hz.mul (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).div_const _
    simp only [mul_zero, zero_div] at hbase0
    have hr := (Real.continuousAt_rpow_const 0 ((1 - α) / α) (Or.inr hexp_pos.le)).tendsto.comp
      hbase0
    rwa [zero_rpow hexp_pos.ne'] at hr
  have hprod_zero : Tendsto (fun n : ℕ ↦
      (α / (1 - α)) * (Real.Gamma (1 - α))⁻¹ *
        (((1 + t n) ^ (1 / α) - (1 - t n) ^ (1 / α)) / t n) *
        ((windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α)) ^
          ((1 - α) / α))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds.mul hquot_seq).mul hscale_zero
  refine hprod_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    hk_top.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_order.mp hz).1 (1 / 2) (by norm_num),
    (tendsto_order.mp ht_zero).2 (1 / 2) (by norm_num)] with n hn hk0 hz_gt ht_lt
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz_pos : 0 < windowCenterZ n α (k n) := by
    have := (lt_div_iff₀ hk0).mp hz_gt
    linarith
  have ht_pos : 0 < t n := div_pos (rpow_pos_of_pos hk0 _) hz_pos
  have h1_sub_pos : 0 < 1 - t n := by linarith
  have h1_add_pos : 0 < 1 + t n := by linarith
  have ht_def : (k n : ℝ) ^ windowExp = t n * windowCenterZ n α (k n) := by
    dsimp [t]; exact (div_mul_cancel₀ _ hz_pos.ne').symm
  have hwu_eq : windowUpper n α (k n) =
      (windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) * (1 + t n) ^ (1 / α) := by
    rw [windowUpper_def, ht_def, ← mul_rpow (div_nonneg hz_pos.le hG.le) h1_add_pos.le]
    congr 1
    field_simp [hG.ne']
  have hwl_eq : windowLower n α (k n) =
      (windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) * (1 - t n) ^ (1 / α) := by
    rw [windowLower_def, ht_def, ← mul_rpow (div_nonneg hz_pos.le hG.le) h1_sub_pos.le]
    congr 1
    field_simp [hG.ne']
  have hscale_id : (windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) *
      (n : ℝ) * msmScale n α / windowCenterZ n α (k n) =
      (Real.Gamma (1 - α))⁻¹ *
        ((windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α)) ^
          ((1 - α) / α) := by
    set X := windowCenterZ n α (k n) / Real.Gamma (1 - α)
    have hX_pos : 0 < X := div_pos hz_pos hG
    have hXz : windowCenterZ n α (k n) = X * Real.Gamma (1 - α) := by
      dsimp [X]; exact (div_mul_cancel₀ _ hG.ne').symm
    have hXk : (windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) /
        Real.Gamma (1 - α) = X / (n : ℝ) := by
      dsimp [X]; field_simp [hk0.ne', hnR.ne', hG.ne']
    rw [hXk, hXz]
    have hpowX : X ^ (1 / α) * X⁻¹ = X ^ ((1 - α) / α) := by
      rw [← rpow_neg_one X, ← rpow_add hX_pos]
      congr 1; field_simp [hα0.ne']; ring
    have hpown : (n : ℝ) * msmScale n α = ((n : ℝ)⁻¹) ^ ((1 - α) / α) := by
      rw [msmScale_def]
      nth_rw 1 [← rpow_one (n : ℝ)]
      rw [← rpow_add hnR, inv_rpow hnR.le, ← rpow_neg hnR.le]
      congr 1; field_simp [hα0.ne']; ring
    calc X ^ (1 / α) * (n : ℝ) * msmScale n α / (X * Real.Gamma (1 - α))
        = (Real.Gamma (1 - α))⁻¹ * ((X ^ (1 / α) * X⁻¹) * ((n : ℝ) * msmScale n α)) := by
            field_simp [hX_pos.ne', hG.ne']
      _ = (Real.Gamma (1 - α))⁻¹ * (X ^ ((1 - α) / α) * ((n : ℝ)⁻¹) ^ ((1 - α) / α)) := by
            rw [hpowX, hpown]
      _ = (Real.Gamma (1 - α))⁻¹ * (X / (n : ℝ)) ^ ((1 - α) / α) := by
            rw [← mul_rpow hX_pos.le (inv_nonneg.mpr hnR.le), ← div_eq_mul_inv]
  rw [hwu_eq, hwl_eq, ← mul_sub, ht_def]
  calc (α / (1 - α)) * (Real.Gamma (1 - α))⁻¹ *
        (((1 + t n) ^ (1 / α) - (1 - t n) ^ (1 / α)) / t n) *
        ((windowCenterZ n α (k n) / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) / Real.Gamma (1 - α)) ^
          ((1 - α) / α)
      = (α / (1 - α)) *
          (((1 + t n) ^ (1 / α) - (1 - t n) ^ (1 / α)) / t n) *
          ((windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) *
            (n : ℝ) * msmScale n α / windowCenterZ n α (k n)) := by
          rw [hscale_id]; ring
    _ = ((α / (1 - α)) *
          ((windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) *
            ((1 + t n) ^ (1 / α) - (1 - t n) ^ (1 / α))) *
          (n : ℝ) * msmScale n α) / (t n * windowCenterZ n α (k n)) := by
          field_simp [ht_pos.ne', hz_pos.ne']

end Papers.arxiv_2603_13159
