module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2601_21594.MainTwoFunctionTheorem

import Papers.arxiv_2601_21594.ElementaryInequalities

/-!
# Equality Characterization in Remark 2.4 and Example 2.5 (Mooney Comparison)

This module formalizes the equality characterization in Remark 2.4 and Example 2.5 of Aghajani and
Kinnunen (`arXiv:2601.21594`, Section 2):

1. **Equality characterization in Remark 2.4 (`\label{equality}`, lines 552--555)**:
   * For `1 < p`, `p ≠ 2`, and nonnegative `f, g ∈ Lᵖ(μ)` with `lpNorm g (ENNReal.ofReal p) μ ≠ 0`,
     `upperJ p μ f g = lowerJ p μ f g` holds if and only if either `f * g = 0` almost everywhere
     (disjoint supports) or there exist `α', β' > 0` such that `α' * f x = β' * g x` almost
     everywhere on `{x | g x ≠ 0}`.
2. **Example 2.5 (`\label{comparison}`, lines 558--571)**:
   * On disjoint sets `A, B` with `f = α • A.indicator φ + B.indicator ψ₁` and
     `g = β • A.indicator φ + B.indicator ψ₂` (`2 < p`):
     * When `ψ₂ = 0`, exact equality `lowerJ p μ f g = upperJ p μ f g` holds in Theorem 1.1 while
       `upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p) < mooneyBound p μ f g`, strictly improving on the
       Ivanisvili–Mooney upper bound.
     * By right-continuity at `0`, the strict improvement over `mooneyBound p μ f g` persists for
       all sufficiently small perturbations `ψ₂ = ε • ψ₂₀` (`0 < ε < δ`).

## Main declarations

* `Papers.arxiv_2601_21594.upperJ_eq_lowerJ_iff_disjoint_or_proportional`: equality criterion
  in Remark 2.4.
* `Papers.arxiv_2601_21594.example_eq_and_lt_mooneyBound_of_zero`: Example 2.5 when `ψ₂ = 0`.
* `Papers.arxiv_2601_21594.example_lt_mooneyBound_eventually_small`: Example 2.5 for small
  nonzero `ψ₂`.

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Remark 2.4 (`\label{equality}`, lines 552--555).
  * Example 2.5 (`\label{comparison}`, lines 558--571).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21594

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma lpNorm_ae_eq {r : ℝ≥0∞} {f₁ f₂ : α → ℝ} (h : f₁ =ᵐ[μ] f₂) :
    lpNorm f₁ r μ = lpNorm f₂ r μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

end Helpers

/-! ### Part 1: Equality characterization in Remark 2.4 -/

section EqualityCharacterization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Equality characterization in Remark 2.4 (`1 < p`, `p ≠ 2`).**
For nonnegative `f, g ∈ Lᵖ(μ)` with `lpNorm g (ENNReal.ofReal p) μ ≠ 0`,
`upperJ p μ f g = lowerJ p μ f g` holds if and only if either `f * g = 0` a.e. or there exist
constants `α', β' > 0` such that `α' * f x = β' * g x` almost everywhere on `{x | g x ≠ 0}`. -/
theorem upperJ_eq_lowerJ_iff_disjoint_or_proportional {p : ℝ} (hp1 : 1 < p) (hp2 : p ≠ 2)
    {f g : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJ p μ f g = lowerJ p μ f g ↔
      (∀ᵐ x ∂μ, f x * g x = 0) ∨
        ∃ α' > 0, ∃ β' > 0, ∀ᵐ x ∂μ, g x ≠ 0 → α' * f x = β' * g x := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp1
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hfg1_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (p - 1) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
  have hfg1_int : Integrable (fun x ↦ f x * g x ^ (p - 1)) μ :=
    integrable_mul_rpow_sub_one hp1 hf hg hg_nn
  have hfg1_mem : MemLp (fun x ↦ f x * g x ^ (p - 1)) (ENNReal.ofReal 1) μ := by
    rw [← h1]; exact memLp_one_iff_integrable.2 hfg1_int
  have h_lnum : lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ = ∫ x, f x * g x ^ (p - 1) ∂μ := by
    have h := lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg1_nn hfg1_mem
    simpa only [Real.rpow_one, ← h1] using h
  have h_gp : lpNorm g (ENNReal.ofReal p) μ ^ p = ∫ x, g x ^ p ∂μ :=
    lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg
  have hint_gp_pos : 0 < ∫ x, g x ^ p ∂μ := by
    rw [← h_gp]; exact Real.rpow_pos_of_pos hg_pos _
  have h_unum : lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) :=
    lpNorm_mul_rpow_inv_sub_one_eq hp1 hf_nn hg_nn hf hg
  have h_uden : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
    rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable, ← h_gp,
      ← Real.rpow_mul lpNorm_nonneg]
    congr 1; field_simp [hp1_pos.ne']
  rw [upperJ_eq_lowerJ_iff_ratio_eq hp1]
  constructor
  · intro hratio
    by_cases hzero : ∫ x, f x * g x ^ (p - 1) ∂μ = 0
    · left
      have hae0 : (fun x ↦ f x * g x ^ (p - 1)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hfg1_nn hfg1_int).1 hzero
      filter_upwards [hg_nn, hae0] with x hgx hx
      dsimp only [Pi.zero_apply] at hx
      rcases mul_eq_zero.1 hx with hfx0 | hgpow0
      · rw [hfx0, zero_mul]
      · have hgx0 : g x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hgx (Ne.symm hne)) _).ne' hgpow0
        rw [hgx0, mul_zero]
    · right
      have hint_fg1_pos : 0 < ∫ x, f x * g x ^ (p - 1) ∂μ :=
        lt_of_le_of_ne (integral_nonneg_of_ae hfg1_nn) (Ne.symm hzero)
      have hint_f1g_pos : 0 < ∫ x, f x ^ (p - 1) * g x ∂μ := by
        have hpos_r : 0 < lowerJRatio p μ f g := by
          rw [lowerJRatio_def, h_lnum, h_gp]
          exact div_pos hint_fg1_pos hint_gp_pos
        rw [← hratio, upperJRatio_def, h_unum, h_uden] at hpos_r
        have hnum_pos : 0 < (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) :=
          (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hint_gp_pos _)).1 hpos_r
        by_contra hle
        have h0 : ∫ x, f x ^ (p - 1) * g x ∂μ = 0 :=
          le_antisymm (not_lt.1 hle) (integral_nonneg_of_ae (by
            filter_upwards [hf_nn, hg_nn] with x hfx hgx
            exact mul_nonneg (Real.rpow_nonneg hfx _) hgx))
        rw [h0, Real.zero_rpow (one_div_ne_zero hp1_pos.ne')] at hnum_pos
        exact lt_irrefl 0 hnum_pos
      rcases lt_or_gt_of_ne hp2 with hp_lt2 | hp_gt2
      · have h2p_pos : 0 < 2 - p := sub_pos.2 hp_lt2
        let r : ℝ := 1 / (p - 1)
        let s : ℝ := 1 / (2 - p)
        have hrs : r.HolderConjugate s :=
          Real.holderConjugate_one_div hp1_pos h2p_pos (by ring)
        let U : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((f x * g x ^ (p - 1)) ^ (p - 1))
        let V : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((g x ^ p) ^ (2 - p))
        have hU_meas : AEMeasurable U μ :=
          ((hfg1_int.aemeasurable).pow_const _).ennreal_ofReal
        have hV_meas : AEMeasurable V μ :=
          ((hg.aemeasurable.pow_const _).pow_const _).ennreal_ofReal
        have hUr_eq : (fun x ↦ U x ^ r) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x * g x ^ (p - 1)) := by
          filter_upwards [hfg1_nn] with x hx
          dsimp only [U, r]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) (one_div_nonneg.2 hp1_pos.le),
            ← Real.rpow_mul hx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
        have hVs_eq : (fun x ↦ V x ^ s) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x ^ p) := by
          filter_upwards [hg_nn] with x hgx
          dsimp only [V, s]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hgx _) _)
              (one_div_nonneg.2 h2p_pos.le),
            ← Real.rpow_mul (Real.rpow_nonneg hgx _), mul_one_div_cancel h2p_pos.ne',
            Real.rpow_one]
        have hUV_eq : (fun x ↦ U x * V x) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x ^ (p - 1) * g x) := by
          filter_upwards [hf_nn, hg_nn] with x hfx hgx
          dsimp only [U, V]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hfx (Real.rpow_nonneg hgx _)) _)]
          congr 1
          rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
          · rw [← hgx0]; simp [Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne',
              Real.zero_rpow h2p_pos.ne']
          · rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx_pos.le _), ← Real.rpow_mul hgx_pos.le,
              ← Real.rpow_mul hgx_pos.le, mul_assoc, ← Real.rpow_add hgx_pos]
            congr 1; ring_nf; rw [Real.rpow_one]
        have hU_lint : ∫⁻ x, U x ^ r ∂μ = ENNReal.ofReal (∫ x, f x * g x ^ (p - 1) ∂μ) := by
          rw [lintegral_congr_ae hUr_eq,
            ← ofReal_integral_eq_lintegral_ofReal hfg1_int hfg1_nn]
        have hV_lint : ∫⁻ x, V x ^ s ∂μ = ENNReal.ofReal (∫ x, g x ^ p ∂μ) := by
          have hint_gp : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [lintegral_congr_ae hVs_eq,
            ← ofReal_integral_eq_lintegral_ofReal hint_gp
              (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)]
        have hUV_lint : ∫⁻ x, U x * V x ∂μ = ENNReal.ofReal (∫ x, f x ^ (p - 1) * g x ∂μ) := by
          rw [lintegral_congr_ae hUV_eq,
            ← ofReal_integral_eq_lintegral_ofReal
              (integrable_rpow_sub_one_mul hp1 hf hg hf_nn)
              (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
                  exact mul_nonneg (Real.rpow_nonneg hfx _) hgx)]
        have heq_lint : ∫⁻ x, U x * V x ∂μ =
            (∫⁻ x, U x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, V x ^ s ∂μ) ^ (1 / s) := by
          have h1r : 1 / r = p - 1 := by dsimp [r]; rw [one_div_one_div]
          have h1s : 1 / s = 2 - p := by dsimp [s]; rw [one_div_one_div]
          rw [hUV_lint, hU_lint, hV_lint, h1r, h1s,
            ENNReal.ofReal_rpow_of_nonneg hint_fg1_pos.le hp1_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hint_gp_pos.le h2p_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_fg1_pos.le _)]
          congr 1
          rw [upperJRatio_def, lowerJRatio_def, h_unum, h_uden, h_lnum, h_gp] at hratio
          have h_cross := (div_eq_div_iff (Real.rpow_pos_of_pos hint_gp_pos _).ne'
            hint_gp_pos.ne').1 hratio
          have h_pow := congrArg (fun t : ℝ ↦ t ^ (p - 1)) h_cross
          rw [Real.mul_rpow (Real.rpow_nonneg hint_f1g_pos.le _) hint_gp_pos.le,
            ← Real.rpow_mul hint_f1g_pos.le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one,
            Real.mul_rpow hint_fg1_pos.le (Real.rpow_nonneg hint_gp_pos.le _),
            ← Real.rpow_mul hint_gp_pos.le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one] at h_pow
          have hgp_split : ∫ x, g x ^ p ∂μ =
              (∫ x, g x ^ p ∂μ) ^ (2 - p) * (∫ x, g x ^ p ∂μ) ^ (p - 1) := by
            rw [← Real.rpow_add hint_gp_pos]; ring_nf; rw [Real.rpow_one]
          have hcancel : (∫ x, f x ^ (p - 1) * g x ∂μ) * (∫ x, g x ^ p ∂μ) ^ (p - 1) =
              ((∫ x, f x * g x ^ (p - 1) ∂μ) ^ (p - 1) * (∫ x, g x ^ p ∂μ) ^ (2 - p)) *
                (∫ x, g x ^ p ∂μ) ^ (p - 1) := by
            calc
              (∫ x, f x ^ (p - 1) * g x ∂μ) * (∫ x, g x ^ p ∂μ) ^ (p - 1)
                  = (∫ x, f x * g x ^ (p - 1) ∂μ) ^ (p - 1) * ∫ x, g x ^ p ∂μ := h_pow
              _ = ((∫ x, f x * g x ^ (p - 1) ∂μ) ^ (p - 1) * (∫ x, g x ^ p ∂μ) ^ (2 - p)) *
                    (∫ x, g x ^ p ∂μ) ^ (p - 1) := by
                  conv_lhs => rhs; rw [hgp_split]
                  ring
          exact mul_right_cancel₀ (Real.rpow_pos_of_pos hint_gp_pos _).ne' hcancel
        have hU_netop : ∫⁻ a, U a ^ r ∂μ ≠ ⊤ := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hV_netop : ∫⁻ a, V a ^ s ∂μ ≠ ⊤ := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hU_ne0 : ∫⁻ a, U a ^ r ∂μ ≠ 0 := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_fg1_pos).ne'
        have hV_ne0 : ∫⁻ a, V a ^ s ∂μ ≠ 0 := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
        have hae_norm :=
          (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hrs hU_meas hV_meas
            hU_netop hV_netop hU_ne0 hV_ne0).1 heq_lint
        let I₁ : ℝ := ∫ x, f x * g x ^ (p - 1) ∂μ
        let I₂ : ℝ := ∫ x, g x ^ p ∂μ
        let c : ℝ := I₁ / I₂
        have hc_pos : 0 < c := div_pos hint_fg1_pos hint_gp_pos
        refine ⟨1, zero_lt_one, c, hc_pos, ?_⟩
        filter_upwards [hfg1_nn, hg_nn, hUr_eq, hVs_eq, hae_norm] with
          x hfg1_x hgx hUr_x hVs_x hae_x
        intro hgx_ne
        have hgx_pos : 0 < g x := lt_of_le_of_ne hgx (Ne.symm hgx_ne)
        dsimp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at hae_x
        have hU_lint' : ∫⁻ a, U a ^ r ∂μ = ENNReal.ofReal I₁ := hU_lint
        have hV_lint' : ∫⁻ a, V a ^ s ∂μ = ENNReal.ofReal I₂ := hV_lint
        rw [hU_lint', hV_lint', hUr_x, hVs_x] at hae_x
        have h_mul_en : ENNReal.ofReal (I₂ * (f x * g x ^ (p - 1))) =
            ENNReal.ofReal (I₁ * g x ^ p) := by
          have h1 := congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal I₁ * (z * ENNReal.ofReal I₂)) hae_x
          have hI1_ne0 : ENNReal.ofReal I₁ ≠ 0 := (ENNReal.ofReal_pos.2 hint_fg1_pos).ne'
          have hI2_ne0 : ENNReal.ofReal I₂ ≠ 0 := (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
          calc
            ENNReal.ofReal (I₂ * (f x * g x ^ (p - 1)))
                = ENNReal.ofReal (f x * g x ^ (p - 1)) * ENNReal.ofReal I₂ := by
                    rw [mul_comm I₂, ENNReal.ofReal_mul hfg1_x]
            _ = (ENNReal.ofReal I₁ * (ENNReal.ofReal I₁)⁻¹) *
                  (ENNReal.ofReal (f x * g x ^ (p - 1)) * ENNReal.ofReal I₂) := by
                    rw [ENNReal.mul_inv_cancel hI1_ne0 ENNReal.ofReal_ne_top, one_mul]
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₁)⁻¹ * ENNReal.ofReal (f x * g x ^ (p - 1))) *
                    ENNReal.ofReal I₂) := by ring
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₂)⁻¹ * ENNReal.ofReal (g x ^ p)) *
                    ENNReal.ofReal I₂) := h1
            _ = ENNReal.ofReal I₁ *
                  (ENNReal.ofReal (g x ^ p) * (ENNReal.ofReal I₂ * (ENNReal.ofReal I₂)⁻¹)) := by
                    ring
            _ = ENNReal.ofReal (I₁ * g x ^ p) := by
                    rw [ENNReal.mul_inv_cancel hI2_ne0 ENNReal.ofReal_ne_top, mul_one,
                      ENNReal.ofReal_mul hint_fg1_pos.le]
        have heq_real : f x * g x ^ (p - 1) = c * g x ^ p := by
          have h_r : I₂ * (f x * g x ^ (p - 1)) = I₁ * g x ^ p :=
            (ENNReal.ofReal_eq_ofReal_iff
              (mul_nonneg hint_gp_pos.le hfg1_x)
              (mul_nonneg hint_fg1_pos.le (Real.rpow_nonneg hgx _))).1 h_mul_en
          dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hint_gp_pos.ne']; linarith
        have hgp_eq : g x ^ p = g x * g x ^ (p - 1) := by
          calc
            g x ^ p = g x ^ ((p - 1) + 1) := by ring_nf
            _ = g x ^ (p - 1) * g x := Real.rpow_add_one hgx_pos.ne' _
            _ = g x * g x ^ (p - 1) := mul_comm _ _
        rw [hgp_eq] at heq_real
        have hgp1_ne : g x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hgx_pos _).ne'
        linarith [mul_right_cancel₀ hgp1_ne (by linarith : f x * g x ^ (p - 1) =
          (c * g x) * g x ^ (p - 1))]
      · have hp2_pos : 0 < p - 2 := sub_pos.2 hp_gt2
        let r : ℝ := p - 1
        let s : ℝ := (p - 1) / (p - 2)
        have hr1 : 1 < r := by dsimp [r]; linarith
        have hrs : r.HolderConjugate s := Real.holderConjugate_iff.2
          ⟨hr1, by dsimp [r, s]; field_simp [hp1_pos.ne', hp2_pos.ne']; ring⟩
        let U : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x * g x ^ (1 / (p - 1)))
        let V : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x ^ (p * (p - 2) / (p - 1)))
        have hU_meas : AEMeasurable U μ :=
          (memLp_mul_rpow_inv_sub_one hp1 hf hg hf_nn hg_nn).aemeasurable.ennreal_ofReal
        have hV_meas : AEMeasurable V μ :=
          (hg.aemeasurable.pow_const _).ennreal_ofReal
        have hUr_eq : (fun x ↦ U x ^ r) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x ^ (p - 1) * g x) := by
          filter_upwards [hf_nn, hg_nn] with x hfx hgx
          dsimp only [U, r]
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hfx (Real.rpow_nonneg hgx _)) hp1_pos.le]
          congr 1
          rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx _), ← Real.rpow_mul hgx,
            one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
        have hVs_eq : (fun x ↦ V x ^ s) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x ^ p) := by
          filter_upwards [hg_nn] with x hgx
          dsimp only [V, s]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hgx _)
              (div_nonneg hp1_pos.le hp2_pos.le)]
          congr 1
          rw [← Real.rpow_mul hgx]
          congr 1; field_simp [hp1_pos.ne', hp2_pos.ne']
        have hUV_eq : (fun x ↦ U x * V x) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x * g x ^ (p - 1)) := by
          filter_upwards [hf_nn, hg_nn] with x hfx hgx
          dsimp only [U, V]
          rw [← ENNReal.ofReal_mul (mul_nonneg hfx (Real.rpow_nonneg hgx _))]
          congr 1
          rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
          · rw [← hgx0, one_div]
            simp [Real.zero_rpow (inv_ne_zero hp1_pos.ne'),
              Real.zero_rpow (div_ne_zero (mul_ne_zero hp0.ne' hp2_pos.ne') hp1_pos.ne'),
              Real.zero_rpow hp1_pos.ne']
          · rw [mul_assoc, ← Real.rpow_add hgx_pos]
            congr 2; field_simp [hp1_pos.ne']; ring
        have hU_lint : ∫⁻ x, U x ^ r ∂μ = ENNReal.ofReal (∫ x, f x ^ (p - 1) * g x ∂μ) := by
          rw [lintegral_congr_ae hUr_eq,
            ← ofReal_integral_eq_lintegral_ofReal
              (integrable_rpow_sub_one_mul hp1 hf hg hf_nn)
              (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
                  exact mul_nonneg (Real.rpow_nonneg hfx _) hgx)]
        have hV_lint : ∫⁻ x, V x ^ s ∂μ = ENNReal.ofReal (∫ x, g x ^ p ∂μ) := by
          have hint_gp : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [lintegral_congr_ae hVs_eq,
            ← ofReal_integral_eq_lintegral_ofReal hint_gp
              (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)]
        have hUV_lint : ∫⁻ x, U x * V x ∂μ = ENNReal.ofReal (∫ x, f x * g x ^ (p - 1) ∂μ) := by
          rw [lintegral_congr_ae hUV_eq,
            ← ofReal_integral_eq_lintegral_ofReal hfg1_int hfg1_nn]
        have heq_lint : ∫⁻ x, U x * V x ∂μ =
            (∫⁻ x, U x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, V x ^ s ∂μ) ^ (1 / s) := by
          have h1r : 1 / r = 1 / (p - 1) := rfl
          have h1s : 1 / s = 1 - 1 / (p - 1) := by
            dsimp [s]; field_simp [hp1_pos.ne', hp2_pos.ne']; ring
          have hexp2_pos : 0 < 1 - 1 / (p - 1) := by
            rw [← h1s]; exact one_div_pos.2 (div_pos hp1_pos hp2_pos)
          rw [hUV_lint, hU_lint, hV_lint, h1r, h1s,
            ENNReal.ofReal_rpow_of_nonneg hint_f1g_pos.le (one_div_nonneg.2 hp1_pos.le),
            ENNReal.ofReal_rpow_of_nonneg hint_gp_pos.le hexp2_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_f1g_pos.le _)]
          congr 1
          change ∫ x, f x * g x ^ (p - 1) ∂μ =
            (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
              (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))
          rw [upperJRatio_def, lowerJRatio_def, h_unum, h_uden, h_lnum, h_gp] at hratio
          have h_cross := (div_eq_div_iff (Real.rpow_pos_of_pos hint_gp_pos _).ne'
            hint_gp_pos.ne').1 hratio
          have hgp_split : ∫ x, g x ^ p ∂μ =
              (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1)) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
            rw [← Real.rpow_add hint_gp_pos, sub_add_cancel, Real.rpow_one]
          have hcancel : (∫ x, f x * g x ^ (p - 1) ∂μ) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) =
              ((∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
                (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))) *
                (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
            calc
              (∫ x, f x * g x ^ (p - 1) ∂μ) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1))
                  = (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) * ∫ x, g x ^ p ∂μ := h_cross.symm
              _ = ((∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
                    (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))) *
                    (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
                  conv_lhs => rhs; rw [hgp_split]
                  ring
          exact mul_right_cancel₀ (Real.rpow_pos_of_pos hint_gp_pos _).ne' hcancel
        have hU_netop : ∫⁻ a, U a ^ r ∂μ ≠ ⊤ := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hV_netop : ∫⁻ a, V a ^ s ∂μ ≠ ⊤ := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hU_ne0 : ∫⁻ a, U a ^ r ∂μ ≠ 0 := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_f1g_pos).ne'
        have hV_ne0 : ∫⁻ a, V a ^ s ∂μ ≠ 0 := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
        have hae_norm :=
          (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hrs hU_meas hV_meas
            hU_netop hV_netop hU_ne0 hV_ne0).1 heq_lint
        let I₁ : ℝ := ∫ x, f x ^ (p - 1) * g x ∂μ
        let I₂ : ℝ := ∫ x, g x ^ p ∂μ
        let c : ℝ := I₁ / I₂
        have hc_pos : 0 < c := div_pos hint_f1g_pos hint_gp_pos
        refine ⟨1, zero_lt_one, c ^ (1 / (p - 1)), Real.rpow_pos_of_pos hc_pos _, ?_⟩
        filter_upwards [hf_nn, hg_nn, hUr_eq, hVs_eq, hae_norm] with x hfx hgx hUr_x hVs_x hae_x
        intro hgx_ne
        have hgx_pos : 0 < g x := lt_of_le_of_ne hgx (Ne.symm hgx_ne)
        dsimp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at hae_x
        have hU_lint' : ∫⁻ a, U a ^ r ∂μ = ENNReal.ofReal I₁ := hU_lint
        have hV_lint' : ∫⁻ a, V a ^ s ∂μ = ENNReal.ofReal I₂ := hV_lint
        rw [hU_lint', hV_lint', hUr_x, hVs_x] at hae_x
        have h_mul_en : ENNReal.ofReal (I₂ * (f x ^ (p - 1) * g x)) =
            ENNReal.ofReal (I₁ * g x ^ p) := by
          have h1 := congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal I₁ * (z * ENNReal.ofReal I₂)) hae_x
          have hI1_ne0 : ENNReal.ofReal I₁ ≠ 0 := (ENNReal.ofReal_pos.2 hint_f1g_pos).ne'
          have hI2_ne0 : ENNReal.ofReal I₂ ≠ 0 := (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
          calc
            ENNReal.ofReal (I₂ * (f x ^ (p - 1) * g x))
                = ENNReal.ofReal (f x ^ (p - 1) * g x) * ENNReal.ofReal I₂ := by
                    rw [mul_comm I₂, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hfx _) hgx)]
            _ = (ENNReal.ofReal I₁ * (ENNReal.ofReal I₁)⁻¹) *
                  (ENNReal.ofReal (f x ^ (p - 1) * g x) * ENNReal.ofReal I₂) := by
                    rw [ENNReal.mul_inv_cancel hI1_ne0 ENNReal.ofReal_ne_top, one_mul]
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₁)⁻¹ * ENNReal.ofReal (f x ^ (p - 1) * g x)) *
                    ENNReal.ofReal I₂) := by ring
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₂)⁻¹ * ENNReal.ofReal (g x ^ p)) *
                    ENNReal.ofReal I₂) := h1
            _ = ENNReal.ofReal I₁ *
                  (ENNReal.ofReal (g x ^ p) * (ENNReal.ofReal I₂ * (ENNReal.ofReal I₂)⁻¹)) := by
                    ring
            _ = ENNReal.ofReal (I₁ * g x ^ p) := by
                    rw [ENNReal.mul_inv_cancel hI2_ne0 ENNReal.ofReal_ne_top, mul_one,
                      ENNReal.ofReal_mul hint_f1g_pos.le]
        have heq_real : f x ^ (p - 1) * g x = c * g x ^ p := by
          have h_r : I₂ * (f x ^ (p - 1) * g x) = I₁ * g x ^ p :=
            (ENNReal.ofReal_eq_ofReal_iff
              (mul_nonneg hint_gp_pos.le (mul_nonneg (Real.rpow_nonneg hfx _) hgx))
              (mul_nonneg hint_f1g_pos.le (Real.rpow_nonneg hgx _))).1 h_mul_en
          dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hint_gp_pos.ne']; linarith
        have hgp_eq : g x ^ p = g x ^ (p - 1) * g x := by
          calc
            g x ^ p = g x ^ ((p - 1) + 1) := by ring_nf
            _ = g x ^ (p - 1) * g x := Real.rpow_add_one hgx_pos.ne' _
        rw [hgp_eq] at heq_real
        have hfp_eq : f x ^ (p - 1) = c * g x ^ (p - 1) :=
          mul_right_cancel₀ hgx_pos.ne' (by linarith : f x ^ (p - 1) * g x =
            (c * g x ^ (p - 1)) * g x)
        have h_base := congrArg (fun t : ℝ ↦ t ^ (1 / (p - 1))) hfp_eq
        rw [← Real.rpow_mul hfx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one,
          Real.mul_rpow hc_pos.le (Real.rpow_nonneg hgx _),
          ← Real.rpow_mul hgx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at h_base
        linarith
  · rintro (hdisj | ⟨α', hα, β', hβ, hprop⟩)
    · rw [upperJRatio_eq_zero_of_mul_ae_eq_zero hdisj,
        lowerJRatio_eq_zero_of_mul_ae_eq_zero hp1.ne' hdisj]
    · let c : ℝ := β' / α'
      have hc_pos : 0 < c := div_pos hβ hα
      have hfg1_ae : (fun x ↦ f x * g x ^ (p - 1)) =ᵐ[μ] c • (fun x ↦ g x ^ p) := by
        filter_upwards [hg_nn, hprop] with x hgx hp_x
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
        · rw [← hgx0]; simp [Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne']
        · have hfx_eq : f x = c * g x := by
            have h1 := hp_x hgx_pos.ne'
            dsimp [c]; field_simp [hα.ne']; linarith
          rw [hfx_eq, mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (g x)]
          rw [← Real.rpow_add hgx_pos, add_sub_cancel]
      have hfg2_ae : (fun x ↦ f x * g x ^ (1 / (p - 1))) =ᵐ[μ]
          c • (fun x ↦ g x ^ conjExpReal p) := by
        filter_upwards [hg_nn, hprop] with x hgx hp_x
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
        · rw [← hgx0, one_div]
          simp [Real.zero_rpow (inv_ne_zero hp1_pos.ne'), Real.zero_rpow hq0.ne']
        · have hfx_eq : f x = c * g x := by
            have h1 := hp_x hgx_pos.ne'
            dsimp [c]; field_simp [hα.ne']; linarith
          have hexp : (1 : ℝ) + 1 / (p - 1) = conjExpReal p := by
            rw [conjExpReal_def]; field_simp [hp1_pos.ne']; ring
          rw [hfx_eq, mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (g x)]
          rw [← Real.rpow_add hgx_pos, hexp]
      have hr1 : lowerJRatio p μ f g = c := by
        have hgp_mem : MemLp (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ := by
          have hint : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [← h1]; exact memLp_one_iff_integrable.2 hint
        rw [lowerJRatio_def, lpNorm_ae_eq hfg1_ae, lpNorm_const_smul,
          coe_nnNorm, Real.norm_of_nonneg hc_pos.le, h1,
          ← Real.rpow_one (lpNorm (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ),
          lpNorm_rpow_eq_integral_of_nonneg zero_lt_one
            (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hgp_mem]
        simp only [Real.rpow_one]
        rw [h_gp]
        exact mul_div_cancel_right₀ _ hint_gp_pos.ne'
      have hr2 : upperJRatio p μ f g = c := by
        rw [upperJRatio_def, lpNorm_ae_eq hfg2_ae, lpNorm_const_smul,
          coe_nnNorm, Real.norm_of_nonneg hc_pos.le]
        have hb_ne : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ ≠ 0 := by
          rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable]
          exact (Real.rpow_pos_of_pos hg_pos _).ne'
        have h_conj_eq : (fun x ↦ g x ^ conjExpReal p) = fun x ↦ g x ^ (p / (p - 1)) := rfl
        rw [h_conj_eq]
        exact mul_div_cancel_right₀ _ hb_ne
      rw [hr1, hr2]

end EqualityCharacterization

/-! ### Part 2: Example 2.5 — Strict improvement over the Ivanisvili–Mooney upper bound -/

section Example25

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma disjoint_indicator_rpow_integral {p : ℝ} (hp : 0 < p) {A B : Set α}
    (hdisj : Disjoint A B) {u v : α → ℝ}
    (hu : MemLp (A.indicator u) (ENNReal.ofReal p) μ)
    (hv : MemLp (B.indicator v) (ENNReal.ofReal p) μ)
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator u x) (hv_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator v x) :
    lpNorm (A.indicator u + B.indicator v) (ENNReal.ofReal p) μ ^ p =
      (∫ x, A.indicator u x ^ p ∂μ) + ∫ x, B.indicator v x ^ p ∂μ := by
  have huv_nn : ∀ᵐ x ∂μ, 0 ≤ (A.indicator u + B.indicator v) x := by
    filter_upwards [hu_nn, hv_nn] with x h1 h2; exact add_nonneg h1 h2
  have hae : (fun x ↦ (A.indicator u + B.indicator v) x ^ p) =ᵐ[μ]
      fun x ↦ A.indicator u x ^ p + B.indicator v x ^ p := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [Pi.add_apply]
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
      simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, Real.zero_rpow hp.ne']
    · simp [Set.indicator_of_notMem hxA, Real.zero_rpow hp.ne']
  have hint_u : Integrable (fun x ↦ A.indicator u x ^ p) μ := by
    have h1 := hu.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h1
    exact h1.congr (hu_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
  have hint_v : Integrable (fun x ↦ B.indicator v x ^ p) μ := by
    have h1 := hv.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h1
    exact h1.congr (hv_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
  rw [lpNorm_rpow_eq_integral_of_nonneg hp huv_nn (hu.add hv),
    integral_congr_ae hae, integral_add hint_u hint_v]

omit [MeasurableSpace α] in
private lemma smul_indicator_eq_indicator_smul (c : ℝ) (A : Set α) (φ : α → ℝ) :
    c • A.indicator φ = A.indicator (c • φ) := by
  ext x; by_cases hx : x ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

/-- **Example 2.5 (exactness when `ψ₂ = 0` and strict improvement over Mooney's bound).**
For disjoint sets `A, B`, `α, β > 0`, `2 < p`, `φ 1_A ∈ Lᵖ(μ)` nonnegative with
`0 < ∫ x, (A.indicator φ x) ^ p ∂μ`, and `ψ₁ 1_B ∈ Lᵖ(μ)` nonnegative with
`0 < ∫ x, (B.indicator ψ₁ x) ^ p ∂μ`, setting `f = α • A.indicator φ + B.indicator ψ₁` and
`g = β • A.indicator φ`:
1. `lowerJ p μ f g = upperJ p μ f g`, so exact equality holds in both sides of Theorem 1.1;
2. `upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p) < mooneyBound p μ f g`. -/
theorem example_eq_and_lt_mooneyBound_of_zero {p α' β' : ℝ} (hp : 2 < p)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ)
    (hY_pos : 0 < ∫ x, B.indicator ψ₁ x ^ p ∂μ) :
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    let g : α → ℝ := β' • A.indicator φ
    lowerJ p μ f g = upperJ p μ f g ∧
      upperJ p μ f g * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ∧
      upperJ p μ f g * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) <
        mooneyBound p μ f g := by
  intro f g
  have hp0 : 0 < p := by linarith
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (hφ.const_smul α').add hψ₁
  have hg_mem : MemLp g (ENNReal.ofReal p) μ := hφ.const_smul β'
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hφ_nn, hψ₁_nn] with x h1 h2
    dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hφ_nn] with x h1
    dsimp only [g, Pi.smul_apply, smul_eq_mul]; positivity
  have hφ_norm_pos : 0 < lpNorm (A.indicator φ) (ENNReal.ofReal p) μ := by
    by_contra hle
    have h0 : lpNorm (A.indicator φ) (ENNReal.ofReal p) μ = 0 :=
      le_antisymm (not_lt.1 hle) lpNorm_nonneg
    have h2 := lpNorm_rpow_eq_integral_of_nonneg hp0 hφ_nn hφ
    rw [h0, Real.zero_rpow hp0.ne'] at h2
    linarith
  have hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0 := by
    dsimp [g]
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hβ.le]
    exact mul_ne_zero hβ.ne' hφ_norm_pos.ne'
  have hprop : ∀ᵐ x ∂μ, g x ≠ 0 → β' * f x = α' * g x := by
    refine ae_of_all _ fun x hgx_ne ↦ ?_
    dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgx_ne ⊢
    have hxA : x ∈ A := by
      by_contra hxA
      exact hgx_ne (by simp [Set.indicator_of_notMem hxA])
    have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
    simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]
    ring
  have hJ_eq : upperJ p μ f g = lowerJ p μ f g :=
    (upperJ_eq_lowerJ_iff_disjoint_or_proportional (by linarith) hp.ne' hf_mem hg_mem
      hf_nn hg_nn hg_ne).2 (Or.inr ⟨β', hβ, α', hα, hprop⟩)
  have hmain := main_ineq_of_two_le hp.le hf_mem hg_mem hf_nn hg_nn
    (by
      intro hf0
      have hpos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p := by
        have h_f_eq : f = A.indicator (α' • φ) + B.indicator ψ₁ := by
          dsimp [f]; rw [smul_indicator_eq_indicator_smul]
        have h_ind_mem : MemLp (A.indicator (α' • φ)) (ENNReal.ofReal p) μ := by
          rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul α'
        have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (α' • φ) x := by
          rw [← smul_indicator_eq_indicator_smul]
          exact hφ_nn.mono fun _ h ↦ mul_nonneg hα.le h
        rw [h_f_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
        have h3 : (fun x ↦ A.indicator (α' • φ) x ^ p) =ᵐ[μ]
            fun x ↦ α' ^ p * A.indicator φ x ^ p := by
          rw [← smul_indicator_eq_indicator_smul]
          exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hα.le hx
        rw [integral_congr_ae h3, integral_const_mul]
        positivity
      rw [hf0, Real.zero_rpow hp0.ne'] at hpos
      exact lt_irrefl 0 hpos) hg_ne
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne lpNorm_nonneg hg_ne.symm) _
  have hfp_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ ^ p := Real.rpow_nonneg lpNorm_nonneg _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p := by
    linarith
  have h_quot_eq : upperJ p μ f g =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    have h1 : lowerJ p μ f g ≤ max (lowerJ p μ f g) (lowerJ p μ g f) := le_max_left _ _
    have h2 : min (upperJ p μ f g) (upperJ p μ g f) ≤ upperJ p μ f g := min_le_left _ _
    linarith [hmain.1, hmain.2]
  have h_prod_eq : upperJ p μ f g *
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p := by
    rw [h_quot_eq, div_mul_cancel₀ _ hden_pos.ne']
  let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
  let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
  have hf_pow : lpNorm f (ENNReal.ofReal p) μ ^ p = α' ^ p * X + Y := by
    have h_f_eq : f = A.indicator (α' • φ) + B.indicator ψ₁ := by
      dsimp [f]; rw [smul_indicator_eq_indicator_smul]
    have h_ind_mem : MemLp (A.indicator (α' • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul α'
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (α' • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hα.le h
    rw [h_f_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
    have h3 : (fun x ↦ A.indicator (α' • φ) x ^ p) =ᵐ[μ]
        fun x ↦ α' ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hα.le hx
    rw [integral_congr_ae h3, integral_const_mul]
  have hg_pow : lpNorm g (ENNReal.ofReal p) μ ^ p = β' ^ p * X := by
    dsimp [g, X]
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hβ.le,
      Real.mul_rpow hβ.le lpNorm_nonneg, lpNorm_rpow_eq_integral_of_nonneg hp0 hφ_nn hφ]
  have hfg_pow : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p = (α' + β') ^ p * X + Y := by
    have h_fg_eq : f + g = A.indicator ((α' + β') • φ) + B.indicator ψ₁ := by
      ext x
      dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
      · simp [Set.indicator_of_notMem hxA]
    have hαβ_nn : 0 ≤ α' + β' := by positivity
    have h_ind_mem : MemLp (A.indicator ((α' + β') • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul (α' + β')
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator ((α' + β') • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hαβ_nn h
    rw [h_fg_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
    have h3 : (fun x ↦ A.indicator ((α' + β') • φ) x ^ p) =ᵐ[μ]
        fun x ↦ (α' + β') ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hαβ_nn hx
    rw [integral_congr_ae h3, integral_const_mul]
  have hmooney_eq : mooneyBound p μ f g =
      mooneyScalarRHS p ((α' ^ p + β' ^ p) * X + Y) ((α' * β') ^ (p / 2) * X) := by
    have hprod_ae : (fun x ↦ f x * g x) =ᵐ[μ] (α' * β') • (fun x ↦ A.indicator φ x ^ 2) := by
      refine ae_of_all _ fun x ↦ ?_
      dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
      · simp [Set.indicator_of_notMem hxA]
    have h_half_pow : lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2) =
        (α' * β') ^ (p / 2) * X := by
      rw [lpNorm_ae_eq hprod_ae, lpNorm_const_smul, coe_nnNorm,
        Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) lpNorm_nonneg]
      congr 1
      have hsq_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
      have hsq_mem : MemLp (fun x ↦ A.indicator φ x ^ 2) (ENNReal.ofReal (p / 2)) μ := by
        have h1 := hφ.norm_rpow_div (ENNReal.ofReal 2)
        rw [ENNReal.toReal_ofReal zero_le_two,
          ← ENNReal.ofReal_div_of_pos zero_lt_two] at h1
        refine h1.ae_eq (hφ_nn.mono fun x hx ↦ ?_)
        dsimp only; rw [Real.norm_of_nonneg hx, Real.rpow_two]
      rw [lpNorm_rpow_eq_integral_of_nonneg (by linarith : 0 < p / 2) hsq_nn hsq_mem]
      dsimp [X]
      refine integral_congr_ae (hφ_nn.mono fun x hx ↦ ?_)
      dsimp only
      rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * (p / 2) = p by ring]
    rw [mooneyBound_def, mooneyGamma_def, mooneyScalarRHS_def, mooneyScalarCoeff_def,
      hf_pow, hg_pow, h_half_pow]
    have hsum_eq : α' ^ p * X + Y + β' ^ p * X = (α' ^ p + β' ^ p) * X + Y := by ring
    rw [hsum_eq]
  refine ⟨hJ_eq.symm, h_prod_eq, ?_⟩
  rw [h_prod_eq, hfg_pow, hmooney_eq]
  exact lt_mooneyScalarRHS_of_two_lt hp hα hβ hX_pos hY_pos

private lemma continuousAt_lpNorm_add_smul {p : ℝ} (hp : 1 ≤ p) {u v : α → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) μ) (hv : MemLp v (ENNReal.ofReal p) μ) :
    ContinuousAt (fun ε : ℝ ↦ lpNorm (u + ε • v) (ENNReal.ofReal p) μ) 0 := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine Metric.continuousAt_iff.2 fun η hη ↦ ?_
  let M : ℝ := lpNorm v (ENNReal.ofReal p) μ
  have hM_nn : 0 ≤ M := lpNorm_nonneg
  refine ⟨η / (M + 1), div_pos hη (by linarith), fun {ε} hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  rw [Real.dist_eq]
  have hu0 : u + (0 : ℝ) • v = u := by ext x; simp
  rw [hu0]
  have hdiff1 : lpNorm (u + ε • v) (ENNReal.ofReal p) μ - lpNorm u (ENNReal.ofReal p) μ ≤
      |ε| * M := by
    calc
      lpNorm (u + ε • v) (ENNReal.ofReal p) μ - lpNorm u (ENNReal.ofReal p) μ
          ≤ lpNorm (ε • v) (ENNReal.ofReal p) μ := by
            linarith [lpNorm_add_le (g := ε • v) hu hp1]
      _ = |ε| * M := by
            rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
  have hdiff2 : lpNorm u (ENNReal.ofReal p) μ - lpNorm (u + ε • v) (ENNReal.ofReal p) μ ≤
      |ε| * M := by
    have h1 : u = (u + ε • v) + (-ε) • v := by ext x; simp
    conv_lhs => lhs; rw [h1]
    calc
      lpNorm ((u + ε • v) + (-ε) • v) (ENNReal.ofReal p) μ -
          lpNorm (u + ε • v) (ENNReal.ofReal p) μ
          ≤ lpNorm ((-ε) • v) (ENNReal.ofReal p) μ := by
            linarith [lpNorm_add_le (g := (-ε) • v) (hu.add (hv.const_smul ε)) hp1]
      _ = |ε| * M := by
            rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_neg]
  have habs : |lpNorm (u + ε • v) (ENNReal.ofReal p) μ - lpNorm u (ENNReal.ofReal p) μ| ≤
      |ε| * M := abs_le.2 ⟨by linarith, hdiff1⟩
  have hM : |ε| * M < η := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < M + 1)).1 hε
    nlinarith [abs_nonneg ε]
  exact habs.trans_lt hM

/-- **Example 2.5 (persistence for small nonzero `ψ₂`).** Under the hypotheses of
`example_eq_and_lt_mooneyBound_of_zero`, if `ψ₂₀ 1_B ∈ Lᵖ(μ)` is nonnegative with
`0 < lpNorm (B.indicator ψ₂₀) (ENNReal.ofReal p) μ`, then there exists `δ > 0` such that for all
`ε ∈ Ioo 0 δ`, setting `g_ε = β • A.indicator φ + ε • B.indicator ψ₂₀`, we have
`0 < lpNorm (B.indicator (ε • ψ₂₀)) (ENNReal.ofReal p) μ` and
`upperJ p μ f g_ε * (‖f‖_p^p + ‖g_ε‖_p^p) < mooneyBound p μ f g_ε`. -/
theorem example_lt_mooneyBound_eventually_small {p α' β' : ℝ} (hp : 2 < p)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ ψ₂₀ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hψ₂₀ : MemLp (B.indicator ψ₂₀) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hψ₂₀_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₂₀ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ)
    (hY_pos : 0 < ∫ x, B.indicator ψ₁ x ^ p ∂μ)
    (hψ₂₀_pos : 0 < lpNorm (B.indicator ψ₂₀) (ENNReal.ofReal p) μ) :
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    let g : ℝ → α → ℝ := fun ε ↦ β' • A.indicator φ + ε • B.indicator ψ₂₀
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      0 < lpNorm (B.indicator (ε • ψ₂₀)) (ENNReal.ofReal p) μ ∧
        upperJ p μ f (g ε) *
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm (g ε) (ENNReal.ofReal p) μ ^ p) <
            mooneyBound p μ f (g ε) := by
  intro f g
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h_base := example_eq_and_lt_mooneyBound_of_zero hp hα hβ hdisj hφ hψ₁ hφ_nn hψ₁_nn
    hX_pos hY_pos
  have hg0_eq : g 0 = β' • A.indicator φ := by ext x; simp [g]
  have h_g0_pos : 0 < lpNorm (g 0) (ENNReal.ofReal p) μ := by
    rw [hg0_eq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hβ.le]
    refine mul_pos hβ ?_
    by_contra hle
    have h0 : lpNorm (A.indicator φ) (ENNReal.ofReal p) μ = 0 :=
      le_antisymm (not_lt.1 hle) lpNorm_nonneg
    have h2 := lpNorm_rpow_eq_integral_of_nonneg hp0 hφ_nn hφ
    rw [h0, Real.zero_rpow hp0.ne'] at h2
    linarith
  have h_g0_conj_pos :
      0 < lpNorm (fun x ↦ g 0 x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ := by
    have hg0_nn : ∀ᵐ x ∂μ, 0 ≤ g 0 x := by
      filter_upwards [hφ_nn] with x hx
      dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg hβ.le hx]
    rw [lpNorm_rpow_conj_sub_one hp1 hg0_nn
      (by rw [hg0_eq]; exact (hφ.const_smul β').aestronglyMeasurable)]
    exact Real.rpow_pos_of_pos h_g0_pos _
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (hφ.const_smul α').add hψ₁
  have hg0_mem : MemLp (g 0) (ENNReal.ofReal p) μ := by
    rw [hg0_eq]; exact hφ.const_smul β'
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hφ_nn, hψ₁_nn] with x h1 h2
    dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hg0_nn' : ∀ᵐ x ∂μ, 0 ≤ g 0 x := by
    filter_upwards [hφ_nn] with x hx
    dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg hβ.le hx]
  -- Right-continuity at `0` of `ε ↦ lpNorm (fun x ↦ f x * g ε x ^ (1 / (p - 1))) (p - 1) μ`
  have h_cont_num : ContinuousWithinAt
      (fun ε : ℝ ↦ lpNorm (fun x ↦ f x * g ε x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ)
      (Ici 0) 0 := by
    let u0 : α → ℝ := fun x ↦ f x * g 0 x ^ (1 / (p - 1))
    let v0 : α → ℝ := fun x ↦ B.indicator ψ₁ x * B.indicator ψ₂₀ x ^ (1 / (p - 1))
    have h_ae : ∀ ε ∈ Ici (0 : ℝ),
        (fun x ↦ f x * g ε x ^ (1 / (p - 1))) =ᵐ[μ] u0 + (ε ^ (1 / (p - 1))) • v0 := by
      intro ε hε
      rw [mem_Ici] at hε
      filter_upwards [hψ₂₀_nn] with x hψ2_x
      dsimp only [f, g, u0, v0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB,
          mul_zero, add_zero, zero_mul]
      · by_cases hxB : x ∈ B
        · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB] at hψ2_x ⊢
          simp only [mul_zero, zero_mul, zero_add]
          rw [Real.zero_rpow (one_div_ne_zero hp1_pos.ne'), Real.mul_rpow hε hψ2_x]; ring
        · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB,
            mul_zero, add_zero, zero_mul]
    have h_eq_on : EqOn
        (fun ε : ℝ ↦ lpNorm (fun x ↦ f x * g ε x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ)
        (fun ε : ℝ ↦ lpNorm (u0 + (ε ^ (1 / (p - 1))) • v0) (ENNReal.ofReal (p - 1)) μ)
        (Ici 0) := fun ε hε ↦ lpNorm_ae_eq (h_ae ε hε)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (eventuallyEq_of_mem self_mem_nhdsWithin h_eq_on) (h_eq_on (mem_Ici.2 le_rfl))
    have h_pow_cont : ContinuousWithinAt (fun ε : ℝ ↦ ε ^ (1 / (p - 1))) (Ici 0) 0 :=
      (Real.continuous_rpow_const (one_div_nonneg.2 hp1_pos.le)).continuousWithinAt
    have hu0_mem : MemLp u0 (ENNReal.ofReal (p - 1)) μ :=
      memLp_mul_rpow_inv_sub_one hp1 hf_mem hg0_mem hf_nn hg0_nn'
    have hv0_mem : MemLp v0 (ENNReal.ofReal (p - 1)) μ :=
      memLp_mul_rpow_inv_sub_one hp1 hψ₁ hψ₂₀ hψ₁_nn hψ₂₀_nn
    have h_outer : ContinuousAt
        (fun s : ℝ ↦ lpNorm (u0 + s • v0) (ENNReal.ofReal (p - 1)) μ)
        ((0 : ℝ) ^ (1 / (p - 1))) := by
      rw [Real.zero_rpow (one_div_ne_zero hp1_pos.ne')]
      exact continuousAt_lpNorm_add_smul (by linarith) hu0_mem hv0_mem
    exact h_outer.comp_continuousWithinAt (f := fun ε : ℝ ↦ ε ^ (1 / (p - 1))) h_pow_cont
  -- Right-continuity at `0` of `ε ↦ lpNorm (fun x ↦ g ε x ^ (p / (p - 1))) (p - 1) μ`
  have h_cont_den : ContinuousWithinAt
      (fun ε : ℝ ↦ lpNorm (fun x ↦ g ε x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ)
      (Ici 0) 0 := by
    let u0 : α → ℝ := fun x ↦ g 0 x ^ (p / (p - 1))
    let v0 : α → ℝ := fun x ↦ B.indicator ψ₂₀ x ^ (p / (p - 1))
    have h_ae : ∀ ε ∈ Ici (0 : ℝ),
        (fun x ↦ g ε x ^ (p / (p - 1))) =ᵐ[μ] u0 + (ε ^ (p / (p - 1))) • v0 := by
      intro ε hε
      rw [mem_Ici] at hε
      filter_upwards [hψ₂₀_nn] with x hψ2_x
      dsimp only [g, u0, v0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB,
          mul_zero, add_zero, Real.zero_rpow (div_ne_zero hp0.ne' hp1_pos.ne')]
      · by_cases hxB : x ∈ B
        · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB] at hψ2_x ⊢
          simp only [mul_zero, zero_mul, zero_add]
          rw [Real.zero_rpow (div_ne_zero hp0.ne' hp1_pos.ne'), Real.mul_rpow hε hψ2_x, zero_add]
        · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB,
            mul_zero, add_zero, Real.zero_rpow (div_ne_zero hp0.ne' hp1_pos.ne')]
    have h_eq_on : EqOn
        (fun ε : ℝ ↦ lpNorm (fun x ↦ g ε x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ)
        (fun ε : ℝ ↦ lpNorm (u0 + (ε ^ (p / (p - 1))) • v0) (ENNReal.ofReal (p - 1)) μ)
        (Ici 0) := fun ε hε ↦ lpNorm_ae_eq (h_ae ε hε)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (eventuallyEq_of_mem self_mem_nhdsWithin h_eq_on) (h_eq_on (mem_Ici.2 le_rfl))
    have h_pow_cont : ContinuousWithinAt (fun ε : ℝ ↦ ε ^ (p / (p - 1))) (Ici 0) 0 :=
      (Real.continuous_rpow_const (div_nonneg hp0.le hp1_pos.le)).continuousWithinAt
    have hu0_mem : MemLp u0 (ENNReal.ofReal (p - 1)) μ := by
      have h1 := hg0_mem.norm_rpow_div (ENNReal.ofReal (p / (p - 1)))
      rw [ENNReal.toReal_ofReal (div_nonneg hp0.le hp1_pos.le),
        ← ENNReal.ofReal_div_of_pos (div_pos hp0 hp1_pos),
        div_div_cancel₀ hp0.ne'] at h1
      refine h1.ae_eq (hg0_nn'.mono fun x hx ↦ ?_)
      dsimp only [u0]; rw [Real.norm_of_nonneg hx]
    have hv0_mem : MemLp v0 (ENNReal.ofReal (p - 1)) μ := by
      have h1 := hψ₂₀.norm_rpow_div (ENNReal.ofReal (p / (p - 1)))
      rw [ENNReal.toReal_ofReal (div_nonneg hp0.le hp1_pos.le),
        ← ENNReal.ofReal_div_of_pos (div_pos hp0 hp1_pos),
        div_div_cancel₀ hp0.ne'] at h1
      refine h1.ae_eq (hψ₂₀_nn.mono fun x hx ↦ ?_)
      dsimp only [v0]; rw [Real.norm_of_nonneg hx]
    have h_outer : ContinuousAt
        (fun s : ℝ ↦ lpNorm (u0 + s • v0) (ENNReal.ofReal (p - 1)) μ)
        ((0 : ℝ) ^ (p / (p - 1))) := by
      rw [Real.zero_rpow (div_ne_zero hp0.ne' hp1_pos.ne')]
      exact continuousAt_lpNorm_add_smul (by linarith) hu0_mem hv0_mem
    exact h_outer.comp_continuousWithinAt (f := fun ε : ℝ ↦ ε ^ (p / (p - 1))) h_pow_cont
  -- Continuity at `0` of `ε ↦ lpNorm (g ε) p μ`
  have h_cont_gnorm : ContinuousAt (fun ε : ℝ ↦ lpNorm (g ε) (ENNReal.ofReal p) μ) 0 :=
    continuousAt_lpNorm_add_smul (by linarith) (hφ.const_smul β') hψ₂₀
  -- Continuity at `0` of `ε ↦ lpNorm (fun x ↦ f x * g ε x) (p / 2) μ`
  have h_cont_prod : ContinuousAt
      (fun ε : ℝ ↦ lpNorm (fun x ↦ f x * g ε x) (ENNReal.ofReal (p / 2)) μ) 0 := by
    let u0 : α → ℝ := fun x ↦ f x * g 0 x
    let v0 : α → ℝ := fun x ↦ f x * B.indicator ψ₂₀ x
    have h_eq : (fun ε : ℝ ↦ lpNorm (fun x ↦ f x * g ε x) (ENNReal.ofReal (p / 2)) μ) =
        fun ε : ℝ ↦ lpNorm (u0 + ε • v0) (ENNReal.ofReal (p / 2)) μ := by
      ext ε
      congr 1; ext x
      dsimp only [g, u0, v0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_eq]
    exact continuousAt_lpNorm_add_smul (by linarith)
      (memLp_mul_half hp0 hf_mem hg0_mem) (memLp_mul_half hp0 hf_mem hψ₂₀)
  -- Right-continuity at `0` of `upperJRatio p μ f (g ε)` and `upperJ p μ f (g ε)`
  have h_cont_ratio : ContinuousWithinAt (fun ε : ℝ ↦ upperJRatio p μ f (g ε)) (Ici 0) 0 :=
    h_cont_num.div h_cont_den h_g0_conj_pos.ne'
  have h_cont_upperJ : ContinuousWithinAt (fun ε : ℝ ↦ upperJ p μ f (g ε)) (Ici 0) 0 := by
    have h_num1 : ContinuousWithinAt
        (fun ε : ℝ ↦ (1 + upperJRatio p μ f (g ε)) ^ p - 1 - upperJRatio p μ f (g ε) ^ p)
        (Ici 0) 0 := by
      refine (((continuousWithinAt_const.add h_cont_ratio).rpow_const
        (Or.inr hp0.le)).sub continuousWithinAt_const).sub
        (h_cont_ratio.rpow_const (Or.inr hp0.le))
    have h_den1 : ContinuousWithinAt
        (fun ε : ℝ ↦ 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm (g ε) (ENNReal.ofReal p) μ) ^ p)
        (Ici 0) 0 :=
      continuousWithinAt_const.add
        ((continuousWithinAt_const.div h_cont_gnorm.continuousWithinAt h_g0_pos.ne').rpow_const
          (Or.inr hp0.le))
    have hT0_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ / lpNorm (g 0) (ENNReal.ofReal p) μ :=
      div_nonneg lpNorm_nonneg lpNorm_nonneg
    have h_den1_pos : 0 < 1 +
        (lpNorm f (ENNReal.ofReal p) μ / lpNorm (g 0) (ENNReal.ofReal p) μ) ^ p := by
      positivity
    exact continuousWithinAt_const.add (h_num1.div h_den1 h_den1_pos.ne')
  have h_cont_lhs : ContinuousWithinAt
      (fun ε : ℝ ↦ upperJ p μ f (g ε) *
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm (g ε) (ENNReal.ofReal p) μ ^ p))
      (Ici 0) 0 :=
    h_cont_upperJ.mul (continuousWithinAt_const.add
      (h_cont_gnorm.continuousWithinAt.rpow_const (Or.inr hp0.le)))
  -- Continuity at `0` of `mooneyBound p μ f (g ε)`
  have hgp_pos : 0 < lpNorm (g 0) (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos h_g0_pos _
  have hfp_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ ^ p := Real.rpow_nonneg lpNorm_nonneg _
  have h_sum_pos :
      0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm (g 0) (ENNReal.ofReal p) μ ^ p := by
    linarith
  have h_cont_gamma : ContinuousAt (fun ε : ℝ ↦ mooneyGamma p μ f (g ε)) 0 := by
    refine (continuousAt_const.mul (h_cont_prod.rpow_const (Or.inr (by linarith)))).div
      (continuousAt_const.add (h_cont_gnorm.rpow_const (Or.inr hp0.le))) h_sum_pos.ne'
  have h_gamma_lt_one : mooneyGamma p μ f (g 0) < 1 := by
    have h_f_g0_int : 2 * lpNorm (fun x ↦ f x * g 0 x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2) <
        lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm (g 0) (ENNReal.ofReal p) μ ^ p := by
      rw [hg0_eq]
      let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
      let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
      have hf_pow : lpNorm f (ENNReal.ofReal p) μ ^ p = α' ^ p * X + Y := by
        have h_f_eq : f = A.indicator (α' • φ) + B.indicator ψ₁ := by
          dsimp [f]; rw [smul_indicator_eq_indicator_smul]
        have h_ind_mem : MemLp (A.indicator (α' • φ)) (ENNReal.ofReal p) μ := by
          rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul α'
        have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (α' • φ) x := by
          rw [← smul_indicator_eq_indicator_smul]
          exact hφ_nn.mono fun _ h ↦ mul_nonneg hα.le h
        rw [h_f_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
        have h3 : (fun x ↦ A.indicator (α' • φ) x ^ p) =ᵐ[μ]
            fun x ↦ α' ^ p * A.indicator φ x ^ p := by
          rw [← smul_indicator_eq_indicator_smul]
          exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hα.le hx
        rw [integral_congr_ae h3, integral_const_mul]
      have hg_pow : lpNorm (β' • A.indicator φ) (ENNReal.ofReal p) μ ^ p = β' ^ p * X := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hβ.le,
          Real.mul_rpow hβ.le lpNorm_nonneg, lpNorm_rpow_eq_integral_of_nonneg hp0 hφ_nn hφ]
      have hprod_ae : (fun x ↦ f x * (β' • A.indicator φ) x) =ᵐ[μ]
          (α' * β') • (fun x ↦ A.indicator φ x ^ 2) := by
        refine ae_of_all _ fun x ↦ ?_
        dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hxA : x ∈ A
        · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
          simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
        · simp [Set.indicator_of_notMem hxA]
      have h_half_pow : lpNorm (fun x ↦ f x * (β' • A.indicator φ) x) (ENNReal.ofReal (p / 2)) μ ^
          (p / 2) = (α' * β') ^ (p / 2) * X := by
        rw [lpNorm_ae_eq hprod_ae, lpNorm_const_smul, coe_nnNorm,
          Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) lpNorm_nonneg]
        congr 1
        have hsq_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
        have hsq_mem : MemLp (fun x ↦ A.indicator φ x ^ 2) (ENNReal.ofReal (p / 2)) μ := by
          have h1 := hφ.norm_rpow_div (ENNReal.ofReal 2)
          rw [ENNReal.toReal_ofReal zero_le_two,
            ← ENNReal.ofReal_div_of_pos zero_lt_two] at h1
          refine h1.ae_eq (hφ_nn.mono fun x hx ↦ ?_)
          dsimp only; rw [Real.norm_of_nonneg hx, Real.rpow_two]
        rw [lpNorm_rpow_eq_integral_of_nonneg (by linarith : 0 < p / 2) hsq_nn hsq_mem]
        dsimp [X]
        refine integral_congr_ae (hφ_nn.mono fun x hx ↦ ?_)
        dsimp only
        rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * (p / 2) = p by ring]
      have hamgm_ab : 2 * (α' * β') ^ (p / 2) ≤ α' ^ p + β' ^ p := by
        have hsq : 0 ≤ (α' ^ (p / 2) - β' ^ (p / 2)) ^ 2 := sq_nonneg _
        have ha_sq : (α' ^ (p / 2)) ^ 2 = α' ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; norm_num
        have hb_sq : (β' ^ (p / 2)) ^ 2 = β' ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
        rw [Real.mul_rpow hα.le hβ.le]
        nlinarith
      rw [hf_pow, hg_pow, h_half_pow]
      nlinarith
    rw [mooneyGamma_def, div_lt_one h_sum_pos]
    exact h_f_g0_int
  have h_one_sub_sq_pos : 0 < 1 - mooneyGamma p μ f (g 0) ^ 2 := by
    have hnn := mooneyGamma_nonneg p μ f (g 0)
    nlinarith
  have h_cont_rhs : ContinuousAt (fun ε : ℝ ↦ mooneyBound p μ f (g ε)) 0 := by
    have h_sqrt : ContinuousAt (fun ε : ℝ ↦ √(1 - mooneyGamma p μ f (g ε) ^ 2)) 0 :=
      (continuousAt_const.sub (h_cont_gamma.pow 2)).sqrt
    have h_c1 : ContinuousAt
        (fun ε : ℝ ↦ ((1 + √(1 - mooneyGamma p μ f (g ε) ^ 2)) / 2) ^ (1 / p)) 0 :=
      ((continuousAt_const.add h_sqrt).div_const 2).rpow_const (Or.inr (one_div_nonneg.2 hp0.le))
    have h_c2 : ContinuousAt
        (fun ε : ℝ ↦ ((1 - √(1 - mooneyGamma p μ f (g ε) ^ 2)) / 2) ^ (1 / p)) 0 :=
      ((continuousAt_const.sub h_sqrt).div_const 2).rpow_const (Or.inr (one_div_nonneg.2 hp0.le))
    exact ((h_c1.add h_c2).rpow_const (Or.inr hp0.le)).mul
      (continuousAt_const.add (h_cont_gnorm.rpow_const (Or.inr hp0.le)))
  have h_lt_at_0 : upperJ p μ f (g 0) *
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm (g 0) (ENNReal.ofReal p) μ ^ p) <
      mooneyBound p μ f (g 0) := by
    rw [hg0_eq]; exact h_base.2.2
  have h_ev := h_cont_lhs.eventually_lt h_cont_rhs.continuousWithinAt h_lt_at_0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 h_ev
  refine ⟨δ, hδ_pos, fun ε hε ↦ ?_⟩
  refine ⟨?_, hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2,
    mem_Ici.2 hε.1.le⟩⟩
  rw [← smul_indicator_eq_indicator_smul, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg hε.1.le]
  exact mul_pos hε.1 hψ₂₀_pos

end Example25

end Papers.arxiv_2601_21594
