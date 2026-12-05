module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Potential Lower Bounds and Dominated `L^p` Convergence for Minimizing Sequences

Steps 2 and 3 of the proof of Theorem 1.2 in `arXiv:2607.05928v1` (Zhou–Lei): pointwise radial
decay from `L^p` bounds (`antitone_radial_ball_rpow_le_on`), the uniform lower bound
`C_low (1 + ‖x‖^{α/q' - n}) ≤ V_α(F ‖·‖)(x)` (`step2_potential_lower_bound`), integrability of
the dominating potential envelope (`step2_integrable_envelope`), and local/far-field `L^p`
domination yielding unit `L^p` norm preservation (`step3_unit_lp_norm`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».antitone_radial_ball_rpow_le_on`: pointwise radial decay
  `f r ≤ (M / ω_n)^{1/p} r^{-n/p}` on any set containing `B(0, r) \ {0}`.
- `Papers.«arxiv-2607.05928».step2_potential_lower_bound`: uniform pointwise lower bound
  `C_low (1 + ‖x‖^{α/q' - n}) ≤ V_α(F ‖·‖)(x)` for normalized decreasing radial profiles.
- `Papers.«arxiv-2607.05928».step2_integrable_envelope`: `L¹(ℝⁿ)` integrability of the
  dominating envelope `(C_low (1 + ‖x‖^{α/q' - n}))^q` for `q = negConjugate q' < 0`.
- `Papers.«arxiv-2607.05928».step3_unit_lp_norm`: strong `L^p` norm preservation under a.e.
  convergence via reversed Hölder local domination and far-field potential tail decay.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Section 3, Step 2 (`L825-858`): `step2_potential_lower_bound`, `step2_integrable_envelope`.
  - Section 3, Step 3 (`L859-925`): `step3_unit_lp_norm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

private lemma ennreal_mul_rpow {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (z : ℝ) :
    (x * y) ^ z = x ^ z * y ^ z := by
  simp [ENNReal.mul_rpow_eq_ite, hx0, hxt]

private lemma ennreal_rpow_lt_top_of_neg {x : ℝ≥0∞} {r : ℝ} (hr : r < 0) (hx : x ≠ 0) :
    x ^ r < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff, ENNReal.rpow_eq_top_iff] at htop
  rcases htop with ⟨h0, _⟩ | ⟨_, hpos⟩
  · exact hx h0
  · exact hr.not_gt hpos

/-- Pointwise radial decay `f r ≤ (M / ω_n)^{1/p} r^{-n/p}` for a nonnegative radially
nonincreasing profile `f` satisfying an `L^p` integral bound `≤ M` on a set containing
`B(0, r) \ {0}`. -/
lemma antitone_radial_ball_rpow_le_on {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hf_nn : ∀ r, 0 < r → 0 ≤ f r) (hf_anti : AntitoneOn f (Ioi 0))
    {s : Set (EuclideanSpace ℝ (Fin n))} (_hs : MeasurableSet s)
    {M : ℝ} (hM : 0 < M)
    (hnorm : (∫⁻ x in s, ENNReal.ofReal (f ‖x‖) ^ p) ≤ ENNReal.ofReal M) :
    ∀ r : ℝ, 0 < r →
      ball (0 : EuclideanSpace ℝ (Fin n)) r \ {(0 : EuclideanSpace ℝ (Fin n))} ⊆ s →
      f r ≤ (M / (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)) ^ (1 / p) *
        r ^ (-(n : ℝ) / p) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hvol_pos : 0 < (volume : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  intro r hr hsub_s
  have hvol_ball : (volume : Measure E) (ball (0 : E) r) =
      ENNReal.ofReal (r ^ n) * volume (ball (0 : E) 1) := by
    rw [Measure.addHaar_ball volume (0 : E) hr.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr.le]
  have hfr_nn : 0 ≤ f r := hf_nn r hr
  have hle_ball : ENNReal.ofReal (f r ^ p) * volume (ball (0 : E) r) ≤ ENNReal.ofReal M := by
    have hpt : ∀ x ∈ ball (0 : E) r \ {(0 : E)},
        ENNReal.ofReal (f r ^ p) ≤ ENNReal.ofReal (f ‖x‖) ^ p := fun x hx ↦ by
      have hx0 : x ≠ 0 := by simpa using hx.2
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hfx : f r ≤ f ‖x‖ := hf_anti hx_pos hr (mem_ball_zero_iff.1 hx.1).le
      rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn ‖x‖ hx_pos) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hfr_nn hfx hp0.le)
    have hsub : (∫⁻ x in ball (0 : E) r \ {(0 : E)}, ENNReal.ofReal (f r ^ p)) ≤
        ∫⁻ x in s, ENNReal.ofReal (f ‖x‖) ^ p :=
      (setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton 0)) hpt).trans
        (lintegral_mono_set hsub_s)
    rw [setLIntegral_const, measure_sdiff (singleton_subset_iff.2 (mem_ball_self hr))
      (measurableSet_singleton 0).nullMeasurableSet (by simp), measure_singleton, tsub_zero]
      at hsub
    exact hsub.trans hnorm
  have hprod_le : ENNReal.ofReal (f r ^ p * r ^ n * volume.real (ball (0 : E) 1)) ≤
      ENNReal.ofReal M := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hfr_nn _) (pow_nonneg hr.le _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hfr_nn _), mul_assoc,
      ofReal_measureReal measure_ball_lt_top.ne, ← hvol_ball]
    exact hle_ball
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff hM.le).1 hprod_le
  have hpow_le : f r ^ p ≤ (M / volume.real (ball (0 : E) 1)) * r ^ (-(n : ℝ)) := by
    have hrn_pos : 0 < r ^ n := pow_pos hr n
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hrn_pos,
      le_div_iff₀ hvol_pos]
    linarith
  have hp_inv := Real.rpow_le_rpow (Real.rpow_nonneg hfr_nn _) hpow_le (one_div_pos.2 hp0).le
  rw [← Real.rpow_mul hfr_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (div_nonneg hM.le hvol_pos.le) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, show -(n : ℝ) * (1 / p) = -(n : ℝ) / p by ring] at hp_inv
  exact hp_inv

/-- Uniform pointwise potential lower bound (Step 2): any nonnegative radially nonincreasing
profile `F` with `c₀ ≤ F 1` satisfies `C_low (1 + ‖x‖^{α/q' - n}) ≤ V_α(F ‖·‖)(x)` everywhere on
`ℝⁿ`. -/
lemma step2_potential_lower_bound {n : ℕ} (hn : 1 ≤ n) {α q' c₀ : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) (hc₀ : 0 < c₀) :
    ∃ C_low : ℝ, 0 < C_low ∧
      ∀ (F : ℝ → ℝ), (∀ r, 0 ≤ F r) → AntitoneOn F (Ioi 0) → c₀ ≤ F 1 →
        ∀ x : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ≤
            realHerbstPotential n α q' (fun y ↦ F ‖y‖) x := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hαq'_pos : 0 < α / q' := div_pos (lt_trans (by positivity) hα) hq'0
  let v₀ : ℝ := (volume : Measure E).real (ball (0 : E) (1 / 8))
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) (by norm_num)).ne' measure_ball_lt_top.ne
  obtain ⟨e₁, he₁⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 3 / 4)
  obtain ⟨e₂, he₂⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1 / 4)
  let c₁ : ℝ := c₀ * (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q') * v₀
  let c₂ : ℝ := c₀ * (1 / 2 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q') * v₀
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  let C_low : ℝ := min c₁ c₂ / (1 + (2 : ℝ) ^ (α / q' - (n : ℝ)))
  have hC_low_pos : 0 < C_low := by positivity
  refine ⟨C_low, hC_low_pos, fun F hF_nn hF_anti hF1 x ↦ ?_⟩
  have hFy_ge : ∀ y ∈ ball (0 : E) 1 \ {(0 : E)}, c₀ ≤ F ‖y‖ := fun y hy ↦ by
    have hy0 : y ≠ 0 := by simpa using hy.2
    exact hF1.trans (hF_anti (norm_pos_iff.2 hy0) zero_lt_one (mem_ball_zero_iff.1 hy.1).le)
  let B₁ : Set E := ball e₁ (1 / 8) \ {(0 : E)}
  let B₂ : Set E := ball e₂ (1 / 8) \ {(0 : E)}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_ball.diff (measurableSet_singleton 0)
  have hB₂_meas : MeasurableSet B₂ := measurableSet_ball.diff (measurableSet_singleton 0)
  have hB₁_vol : volume B₁ = ENNReal.ofReal v₀ := by
    dsimp only [B₁, v₀]
    rw [measure_sdiff_null (measure_singleton 0), Measure.addHaar_ball_center,
      ofReal_measureReal measure_ball_lt_top.ne]
  have hB₂_vol : volume B₂ = ENNReal.ofReal v₀ := by
    dsimp only [B₂, v₀]
    rw [measure_sdiff_null (measure_singleton 0), Measure.addHaar_ball_center,
      ofReal_measureReal measure_ball_lt_top.ne]
  have hB₁_sub : B₁ ⊆ ball (0 : E) 1 \ {(0 : E)} := fun y hy ↦ ⟨by
    rw [mem_ball_zero_iff]
    have h1 : ‖y - e₁‖ < 1 / 8 := dist_eq_norm y e₁ ▸ mem_ball.1 hy.1
    calc ‖y‖ = ‖(y - e₁) + e₁‖ := by simp
      _ ≤ ‖y - e₁‖ + ‖e₁‖ := norm_add_le _ _
      _ < 1 / 8 + 3 / 4 := by linarith [he₁]
      _ < 1 := by norm_num, hy.2⟩
  have hB₂_sub : B₂ ⊆ ball (0 : E) 1 \ {(0 : E)} := fun y hy ↦ ⟨by
    rw [mem_ball_zero_iff]
    have h1 : ‖y - e₂‖ < 1 / 8 := dist_eq_norm y e₂ ▸ mem_ball.1 hy.1
    calc ‖y‖ = ‖(y - e₂) + e₂‖ := by simp
      _ ≤ ‖y - e₂‖ + ‖e₂‖ := norm_add_le _ _
      _ < 1 / 8 + 1 / 4 := by linarith [he₂]
      _ < 1 := by norm_num, hy.2⟩
  have hB₁_norm : ∀ y ∈ B₁, 5 / 8 ≤ ‖y‖ := fun y hy ↦ by
    have hye : ‖y - e₁‖ < 1 / 8 := dist_eq_norm y e₁ ▸ mem_ball.1 hy.1
    have h := norm_sub_norm_le e₁ y
    rw [norm_sub_rev] at h
    linarith [he₁]
  have hB₂_norm : ∀ y ∈ B₂, 1 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 8 := fun y hy ↦ by
    have hye : ‖y - e₂‖ < 1 / 8 := dist_eq_norm y e₂ ▸ mem_ball.1 hy.1
    refine ⟨?_, ?_⟩
    · have h := norm_sub_norm_le e₂ y
      rw [norm_sub_rev] at h
      linarith [he₂]
    · calc ‖y‖ = ‖(y - e₂) + e₂‖ := by simp
        _ ≤ ‖y - e₂‖ + ‖e₂‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 4 := by linarith [he₂]
        _ = 3 / 8 := by norm_num
  have hball_lb : ENNReal.ofReal c₁ ≤ realHerbstPotential n α q' (fun y ↦ F ‖y‖) x := by
    rw [realHerbstPotential_apply, herbstPotential_apply]
    by_cases hx_small : ‖x‖ ≤ 1 / 2
    · have hpt : ∀ y ∈ B₁,
          ENNReal.ofReal (c₀ * (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q')) ≤
            ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (F ‖y‖) *
              ENNReal.ofReal (‖y‖ ^ (α / q')) := fun y hy ↦ by
        have hy_ge : 5 / 8 ≤ ‖y‖ := hB₁_norm y hy
        have hxy_ge : 1 / 8 ≤ ‖x - y‖ := by
          have h := norm_sub_norm_le y x
          rw [norm_sub_rev] at h
          linarith
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) ≤ ‖x - y‖ ^ (α / q' - (n : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hxy_ge hγ_pos.le
        have h2 : c₀ ≤ F ‖y‖ := hFy_ge y (hB₁_sub hy)
        have h3 : (1 / 8 : ℝ) ^ (α / q') ≤ ‖y‖ ^ (α / q') :=
          Real.rpow_le_rpow (by norm_num) (by linarith) hαq'_pos.le
        calc c₀ * (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q')
            = (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * c₀ * (1 / 8 : ℝ) ^ (α / q') := by ring
          _ ≤ ‖x - y‖ ^ (α / q' - (n : ℝ)) * F ‖y‖ * ‖y‖ ^ (α / q') :=
              mul_le_mul (mul_le_mul h1 h2 hc₀.le (Real.rpow_nonneg (norm_nonneg _) _))
                h3 (by positivity)
                (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))
      have hsub := (setLIntegral_mono' (μ := volume) hB₁_meas hpt).trans
        (setLIntegral_le_lintegral _ _)
      rw [setLIntegral_const, hB₁_vol, ← ENNReal.ofReal_mul (by positivity)] at hsub
      exact hsub
    · have hx_gt : 1 / 2 < ‖x‖ := not_le.1 hx_small
      have hpt : ∀ y ∈ B₂,
          ENNReal.ofReal (c₀ * (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q')) ≤
            ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (F ‖y‖) *
              ENNReal.ofReal (‖y‖ ^ (α / q')) := fun y hy ↦ by
        obtain ⟨hy_lo, hy_hi⟩ := hB₂_norm y hy
        have hxy_ge : 1 / 8 ≤ ‖x - y‖ := by
          have h := norm_sub_norm_le x y
          linarith
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) ≤ ‖x - y‖ ^ (α / q' - (n : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hxy_ge hγ_pos.le
        have h2 : c₀ ≤ F ‖y‖ := hFy_ge y (hB₂_sub hy)
        have h3 : (1 / 8 : ℝ) ^ (α / q') ≤ ‖y‖ ^ (α / q') :=
          Real.rpow_le_rpow (by norm_num) hy_lo hαq'_pos.le
        calc c₀ * (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q')
            = (1 / 8 : ℝ) ^ (α / q' - (n : ℝ)) * c₀ * (1 / 8 : ℝ) ^ (α / q') := by ring
          _ ≤ ‖x - y‖ ^ (α / q' - (n : ℝ)) * F ‖y‖ * ‖y‖ ^ (α / q') :=
              mul_le_mul (mul_le_mul h1 h2 hc₀.le (Real.rpow_nonneg (norm_nonneg _) _))
                h3 (by positivity)
                (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))
      have hsub := (setLIntegral_mono' (μ := volume) hB₂_meas hpt).trans
        (setLIntegral_le_lintegral _ _)
      rw [setLIntegral_const, hB₂_vol, ← ENNReal.ofReal_mul (by positivity)] at hsub
      exact hsub
  by_cases hx2 : ‖x‖ ≤ 2
  · have hval : C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ))) ≤ c₁ := by
      have h1 : 1 + ‖x‖ ^ (α / q' - (n : ℝ)) ≤ 1 + (2 : ℝ) ^ (α / q' - (n : ℝ)) :=
        add_le_add_right (Real.rpow_le_rpow (norm_nonneg _) hx2 hγ_pos.le) 1
      calc C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))
          ≤ C_low * (1 + (2 : ℝ) ^ (α / q' - (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hC_low_pos.le
        _ = min c₁ c₂ := by
            dsimp only [C_low]
            rw [div_mul_cancel₀ _ (by positivity)]
        _ ≤ c₁ := min_le_left _ _
    exact (ENNReal.ofReal_le_ofReal hval).trans hball_lb
  · have hx_gt2 : 2 < ‖x‖ := not_le.1 hx2
    have hfar_lb : ENNReal.ofReal (c₂ * ‖x‖ ^ (α / q' - (n : ℝ))) ≤
        realHerbstPotential n α q' (fun y ↦ F ‖y‖) x := by
      rw [realHerbstPotential_apply, herbstPotential_apply]
      have hpt : ∀ y ∈ B₂,
          ENNReal.ofReal (c₀ * (1 / 2 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q') *
              ‖x‖ ^ (α / q' - (n : ℝ))) ≤
            ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (F ‖y‖) *
              ENNReal.ofReal (‖y‖ ^ (α / q')) := fun y hy ↦ by
        obtain ⟨hy_lo, hy_hi⟩ := hB₂_norm y hy
        have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h := norm_sub_norm_le x y
          linarith
        have hpow_xy : (1 / 2 : ℝ) ^ (α / q' - (n : ℝ)) * ‖x‖ ^ (α / q' - (n : ℝ)) ≤
            ‖x - y‖ ^ (α / q' - (n : ℝ)) := by
          rw [← Real.mul_rpow (by norm_num) (norm_nonneg _),
            show (1 / 2 : ℝ) * ‖x‖ = ‖x‖ / 2 by ring]
          exact Real.rpow_le_rpow (by positivity) hxy_ge hγ_pos.le
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : c₀ ≤ F ‖y‖ := hFy_ge y (hB₂_sub hy)
        have h3 : (1 / 8 : ℝ) ^ (α / q') ≤ ‖y‖ ^ (α / q') :=
          Real.rpow_le_rpow (by norm_num) hy_lo hαq'_pos.le
        calc c₀ * (1 / 2 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q') *
              ‖x‖ ^ (α / q' - (n : ℝ))
            = ((1 / 2 : ℝ) ^ (α / q' - (n : ℝ)) * ‖x‖ ^ (α / q' - (n : ℝ))) * c₀ *
                (1 / 8 : ℝ) ^ (α / q') := by ring
          _ ≤ ‖x - y‖ ^ (α / q' - (n : ℝ)) * F ‖y‖ * ‖y‖ ^ (α / q') :=
              mul_le_mul (mul_le_mul hpow_xy h2 hc₀.le (Real.rpow_nonneg (norm_nonneg _) _))
                h3 (by positivity)
                (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))
      have hsub := (setLIntegral_mono' (μ := volume) hB₂_meas hpt).trans
        (setLIntegral_le_lintegral _ _)
      rw [setLIntegral_const, hB₂_vol, ← ENNReal.ofReal_mul (by positivity)] at hsub
      calc ENNReal.ofReal (c₂ * ‖x‖ ^ (α / q' - (n : ℝ)))
          = ENNReal.ofReal (c₀ * (1 / 2 : ℝ) ^ (α / q' - (n : ℝ)) * (1 / 8 : ℝ) ^ (α / q') *
              ‖x‖ ^ (α / q' - (n : ℝ)) * v₀) := by
            congr 1; dsimp only [c₂]; ring
        _ ≤ _ := hsub
    have hx_ge1 : 1 ≤ ‖x‖ ^ (α / q' - (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ‖x‖ := by linarith
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 hγ_pos.le
    have hval : C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ))) ≤
        c₂ * ‖x‖ ^ (α / q' - (n : ℝ)) := by
      have h1 : 1 + ‖x‖ ^ (α / q' - (n : ℝ)) ≤ 2 * ‖x‖ ^ (α / q' - (n : ℝ)) := by linarith
      have h2_le : (2 : ℝ) ≤ 1 + (2 : ℝ) ^ (α / q' - (n : ℝ)) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (α / q' - (n : ℝ)) :=
          by simpa only [Real.one_rpow] using
            Real.rpow_le_rpow zero_le_one (by norm_num : (1 : ℝ) ≤ 2) hγ_pos.le
        linarith
      calc C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))
          ≤ C_low * (2 * ‖x‖ ^ (α / q' - (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hC_low_pos.le
        _ = (min c₁ c₂ * (2 / (1 + (2 : ℝ) ^ (α / q' - (n : ℝ))))) *
              ‖x‖ ^ (α / q' - (n : ℝ)) := by dsimp only [C_low]; ring
        _ ≤ (min c₁ c₂ * 1) * ‖x‖ ^ (α / q' - (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
              (le_min hc₁_pos.le hc₂_pos.le)) (Real.rpow_nonneg (norm_nonneg _) _)
            rw [div_le_one (by positivity)]; exact h2_le
        _ ≤ c₂ * ‖x‖ ^ (α / q' - (n : ℝ)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    exact (ENNReal.ofReal_le_ofReal hval).trans hfar_lb

/-- Integrable dominating envelope (Step 2): `(C_low (1 + ‖x‖^{α/q' - n}))^q` belongs to `L¹(ℝⁿ)`
when `q = negConjugate q' < 0` and `n < α`. -/
lemma step2_integrable_envelope {n : ℕ} (hn : 1 ≤ n) {α q' C_low : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) (hC_low : 0 < C_low) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ negConjugate q' < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  let q := negConjugate q'
  have hq_neg : q < 0 := negConjugate_neg hq'0 hq'1
  have h1q : 1 / q = 1 - 1 / q' := by linarith [one_div_negConjugate_add q']
  have hq_exp : (α / q' - (n : ℝ)) * q < -(n : ℝ) := by
    have hq_ne : q ≠ 0 := hq_neg.ne
    have hdiv : (α / q' - (n : ℝ)) * q + (n : ℝ) = q * ((α - (n : ℝ)) / q') := by
      calc (α / q' - (n : ℝ)) * q + (n : ℝ)
          = q * (α / q' - (n : ℝ) + (n : ℝ) * (1 / q)) := by
              field_simp [hq_ne]
        _ = q * (α / q' - (n : ℝ) + (n : ℝ) * (1 - 1 / q')) := by rw [h1q]
        _ = q * ((α - (n : ℝ)) / q') := by ring
    have hneg_val : q * ((α - (n : ℝ)) / q') < 0 :=
      mul_neg_of_neg_of_pos hq_neg (div_pos (sub_pos.2 hα) hq'0)
    linarith
  have hint_out : IntegrableOn (fun x : E ↦ ‖x‖ ^ ((α / q' - (n : ℝ)) * q))
      (closedBall (0 : E) 1)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one, finrank_euclideanSpace_fin]
    exact hq_exp
  have hfin_out : ∫⁻ x in (closedBall (0 : E) 1)ᶜ,
      ENNReal.ofReal (‖x‖ ^ ((α / q' - (n : ℝ)) * q)) < ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (closedBall (0 : E) 1)ᶜ]
        fun x : E ↦ ‖x‖ ^ ((α / q' - (n : ℝ)) * q) :=
      Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_out hnn]
    exact ENNReal.ofReal_lt_top
  have hvol1_top : (volume : Measure E) (closedBall (0 : E) 1) < ⊤ :=
    measure_closedBall_lt_top
  rw [← lintegral_add_compl _ isClosed_closedBall.measurableSet (s := closedBall (0 : E) 1)]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · have hpt_in : ∀ x ∈ closedBall (0 : E) 1,
        ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ q ≤
          ENNReal.ofReal C_low ^ q := fun x _ ↦ by
      refine ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal ?_) hq_neg.le
      nlinarith [Real.rpow_nonneg (norm_nonneg x) (α / q' - (n : ℝ))]
    refine (setLIntegral_mono' isClosed_closedBall.measurableSet hpt_in).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top
      (ennreal_rpow_lt_top_of_neg hq_neg (ENNReal.ofReal_pos.2 hC_low).ne') hvol1_top
  · have hpt_out : ∀ x ∈ (closedBall (0 : E) 1)ᶜ,
        ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ q ≤
          ENNReal.ofReal C_low ^ q * ENNReal.ofReal (‖x‖ ^ ((α / q' - (n : ℝ)) * q)) :=
        fun x hx ↦ by
      have hx_gt : 1 < ‖x‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hx)
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx_gt
      have hge : C_low * ‖x‖ ^ (α / q' - (n : ℝ)) ≤
          C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ))) := by
        nlinarith
      calc ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ q
          ≤ ENNReal.ofReal (C_low * ‖x‖ ^ (α / q' - (n : ℝ))) ^ q :=
            ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hge) hq_neg.le
        _ = ENNReal.ofReal C_low ^ q * ENNReal.ofReal (‖x‖ ^ (α / q' - (n : ℝ))) ^ q := by
            rw [ENNReal.ofReal_mul hC_low.le,
              ennreal_mul_rpow (ENNReal.ofReal_pos.2 hC_low).ne' ENNReal.ofReal_ne_top q]
        _ = ENNReal.ofReal C_low ^ q * ENNReal.ofReal (‖x‖ ^ ((α / q' - (n : ℝ)) * q)) := by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_pos _),
              ← Real.rpow_mul hx_pos.le]
    refine (setLIntegral_mono' isClosed_closedBall.measurableSet.compl hpt_out).trans_lt ?_
    rw [lintegral_const_mul' _ _
      (ennreal_rpow_lt_top_of_neg hq_neg (ENNReal.ofReal_pos.2 hC_low).ne').ne]
    exact ENNReal.mul_lt_top
      (ennreal_rpow_lt_top_of_neg hq_neg (ENNReal.ofReal_pos.2 hC_low).ne') hfin_out

private lemma step3_local_lp_domination {n : ℕ} (hn : 1 ≤ n) {α p q' C_w1 : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (_hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') (_hCw1_pos : 0 < C_w1) :
    ∃ (τ : ℝ), p < τ ∧ τ < 1 ∧
      ∀ R : ℝ, 0 < R →
        ∃ M_R : ℝ, 0 < M_R ∧
          ∀ (F : ℝ → ℝ), Measurable F → (∀ r, 0 ≤ F r) → AntitoneOn F (Ioi 0) →
            (∫⁻ y : EuclideanSpace ℝ (Fin n),
                ENNReal.ofReal (F ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤ ENNReal.ofReal C_w1 →
            ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R \ {(0 : EuclideanSpace ℝ (Fin n))},
              ENNReal.ofReal (F ‖y‖) ^ p ≤ ENNReal.ofReal (M_R * ‖y‖ ^ (-(n : ℝ) * p / τ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  have h1p_gt : 1 + α / ((n : ℝ) * q') < 1 / p :=
    one_add_alpha_div_lt_one_div_p hn hq'0 hα hcri
  let invτ : ℝ := (1 + α / ((n : ℝ) * q') + 1 / p) / 2
  have hinvτ_lo : 1 + α / ((n : ℝ) * q') < invτ := by dsimp only [invτ]; linarith
  have hinvτ_hi : invτ < 1 / p := by dsimp only [invτ]; linarith
  have hinvτ_gt1 : 1 < invτ := lt_trans (by
    have : 0 < α / ((n : ℝ) * q') := div_pos hα_pos (mul_pos (by exact_mod_cast hn) hq'0)
    linarith) hinvτ_lo
  let τ : ℝ := invτ⁻¹
  have hτ_pos : 0 < τ := inv_pos.2 (zero_lt_one.trans hinvτ_gt1)
  have hτ_lt1 : τ < 1 := inv_lt_one_of_one_lt₀ hinvτ_gt1
  have hp_lt_τ : p < τ := by
    dsimp only [τ]
    rw [lt_inv_comm₀ hp0 (zero_lt_one.trans hinvτ_gt1), ← one_div]
    exact hinvτ_hi
  let τ' : ℝ := negConjugate τ
  have hτ'_neg : τ' < 0 := negConjugate_neg hτ_pos hτ_lt1
  have hττ' : 1 / τ + 1 / τ' = 1 := by rw [add_comm]; exact one_div_negConjugate_add τ
  have hexp_gt : -(n : ℝ) < α * τ' / q' := by
    have h1τ' : 1 / τ' = 1 - invτ := by
      have : 1 / τ = invτ := by dsimp only [τ]; rw [one_div, inv_inv]
      linarith
    have hlt_neg : 1 / τ' < -(α / ((n : ℝ) * q')) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hprod_lt : α / ((n : ℝ) * q') < -(1 / τ') := by linarith
    have h1 : α * τ' / q' + (n : ℝ) = ((n : ℝ) * (-τ')) * (-(1 / τ') - α / ((n : ℝ) * q')) := by
      have hτ'_ne : τ' ≠ 0 := hτ'_neg.ne
      field_simp [hq'0.ne', hn_pos.ne', hτ'_ne]
      ring
    have hpos_prod : 0 < ((n : ℝ) * (-τ')) * (-(1 / τ') - α / ((n : ℝ) * q')) :=
      mul_pos (mul_pos hn_pos (neg_pos.2 hτ'_neg)) (sub_pos.2 hprod_lt)
    linarith
  have hvol1_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨τ, hp_lt_τ, hτ_lt1, fun R hR ↦ ?_⟩
  have hint_wt : IntegrableOn (fun y : E ↦ ‖y‖ ^ (α * τ' / q')) (ball (0 : E) R) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; exact hexp_gt)
  have hI_wt_pos : 0 < ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖y‖ ^ (α / q')) ^ τ' := by
    have hpt : ∀ y ∈ ball (0 : E) R \ {(0 : E)},
        ENNReal.ofReal (R ^ (α * τ' / q')) ≤ ENNReal.ofReal (‖y‖ ^ (α / q')) ^ τ' := fun y hy ↦ by
      have hy0 : y ≠ 0 := by simpa using hy.2
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le,
        show α / q' * τ' = α * τ' / q' by ring]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hy_pos (mem_ball_zero_iff.1 hy.1).le
          (show α * τ' / q' ≤ 0 from
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα_pos.le hτ'_neg.le)
              hq'0.le))
    have hsub := (setLIntegral_mono' (μ := volume)
        (measurableSet_ball.diff (measurableSet_singleton 0)) hpt).trans
      (lintegral_mono_set Set.sdiff_subset)
    rw [setLIntegral_const, measure_sdiff_null (measure_singleton 0)] at hsub
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR _)).ne'
      (measure_ball_pos volume (0 : E) hR).ne') hsub
  have hI_wt_lt : ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖y‖ ^ (α / q')) ^ τ' < ⊤ := by
    have hcongr : (fun y : E ↦ ENNReal.ofReal (‖y‖ ^ (α / q')) ^ τ') =ᵐ[volume.restrict (ball 0 R)]
        fun y : E ↦ ENNReal.ofReal (‖y‖ ^ (α * τ' / q')) := by
      filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne 0)] with y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le,
        show α / q' * τ' = α * τ' / q' by ring]
    rw [lintegral_congr_ae hcongr]
    have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : E) R)] fun y : E ↦ ‖y‖ ^ (α * τ' / q') :=
      Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg y) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_wt hnn]
    exact ENNReal.ofReal_lt_top
  let wnorm : ℝ≥0∞ := signedLpNorm (fun y : E ↦ ENNReal.ofReal (‖y‖ ^ (α / q')))
    τ' (volume.restrict (ball (0 : E) R))
  have hwnorm_pos : 0 < wnorm := by
    dsimp only [wnorm]; rw [signedLpNorm_def]
    exact ENNReal.rpow_pos hI_wt_pos hI_wt_lt.ne
  have hwnorm_lt : wnorm < ⊤ := by
    dsimp only [wnorm]; rw [signedLpNorm_def]
    exact ennreal_rpow_lt_top_of_neg (one_div_neg.2 hτ'_neg) hI_wt_pos.ne'
  let K_R : ℝ := (ENNReal.ofReal C_w1 * wnorm⁻¹).toReal ^ τ + 1
  have hKR_pos : 0 < K_R := by positivity
  let M_R : ℝ := ((K_R / (volume : Measure E).real (ball 0 1)) ^ (1 / τ)) ^ p
  have hMR_pos : 0 < M_R := Real.rpow_pos_of_pos
    (Real.rpow_pos_of_pos (div_pos hKR_pos hvol1_pos) _) _
  refine ⟨M_R, hMR_pos, fun F hF_meas hF_nn hF_anti hFw1 y hy ↦ ?_⟩
  have hholder := signedLpNorm_mul_le_lintegral hτ_pos hτ_lt1 hττ'
    (ENNReal.measurable_ofReal.comp (hF_meas.comp continuous_norm.measurable)).aemeasurable
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const (α / q'))).aemeasurable
    (μ := volume.restrict (ball (0 : E) R))
  have hball_w1 : (∫⁻ y in ball (0 : E) R,
      ENNReal.ofReal (F ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤ ENNReal.ofReal C_w1 :=
    (setLIntegral_le_lintegral _ _).trans hFw1
  have hnorm_τ_le : signedLpNorm (fun y : E ↦ ENNReal.ofReal (F ‖y‖)) τ
      (volume.restrict (ball (0 : E) R)) ≤ ENNReal.ofReal C_w1 * wnorm⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hwnorm_pos.ne') (Or.inl hwnorm_lt.ne)]
    exact hholder.trans hball_w1
  have hF_tau_le : (∫⁻ y in ball (0 : E) R, ENNReal.ofReal (F ‖y‖) ^ τ) ≤ ENNReal.ofReal K_R := by
    have hpow := ENNReal.rpow_le_rpow hnorm_τ_le hτ_pos.le
    rw [signedLpNorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hτ_pos.ne', ENNReal.rpow_one]
      at hpow
    have htop : ENNReal.ofReal C_w1 * wnorm⁻¹ ≠ ∞ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 hwnorm_pos)).ne
    refine hpow.trans ?_
    rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hτ_pos.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [K_R]; linarith)
  have hy0 : y ≠ 0 := by simpa using hy.2
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hyR : ‖y‖ < R := mem_ball_zero_iff.1 hy.1
  have hsub_ball : ball (0 : E) ‖y‖ \ {(0 : E)} ⊆ ball (0 : E) R := fun z hz ↦
    mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz.1).trans hyR)
  have hFr : F ‖y‖ ≤ (K_R / (volume : Measure E).real (ball 0 1)) ^ (1 / τ) *
      ‖y‖ ^ (-(n : ℝ) / τ) :=
    antitone_radial_ball_rpow_le_on hn hτ_pos (fun r _ ↦ hF_nn r) hF_anti
      measurableSet_ball hKR_pos hF_tau_le ‖y‖ hy_pos hsub_ball
  have hFr_p : F ‖y‖ ^ p ≤ M_R * ‖y‖ ^ (-(n : ℝ) * p / τ) := by
    have hpow := Real.rpow_le_rpow (hF_nn _) hFr hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hKR_pos.le hvol1_pos.le) _)
        (Real.rpow_nonneg hy_pos.le _),
      ← Real.rpow_mul hy_pos.le, show (-(n : ℝ) / τ) * p = -(n : ℝ) * p / τ by ring] at hpow
    exact hpow
  rw [ENNReal.ofReal_rpow_of_nonneg (hF_nn _) hp0.le]
  exact ENNReal.ofReal_le_ofReal hFr_p

private lemma step3_far_field_domination {n : ℕ} (hn : 1 ≤ n) {α p q' R₀ M_pot : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hR₀ : 0 < R₀) (hM_pot : 0 < M_pot) {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : 2 * ‖x₁‖ ≤ R₀) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ (F : ℝ → ℝ), (∀ r, 0 ≤ F r) → AntitoneOn F (Ioi 0) →
        realHerbstPotential n α q' (fun y ↦ F ‖y‖) x₁ ≤ ENNReal.ofReal M_pot →
        ∀ y : EuclideanSpace ℝ (Fin n), R₀ < ‖y‖ →
          ENNReal.ofReal (F ‖y‖) ^ p ≤ ENNReal.ofReal (C_far * ‖y‖ ^ (-(2 * p * α / q'))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hαq'_pos : 0 < α / q' := div_pos (lt_trans (by positivity) hα) hq'0
  have hvol_diff_pos :
      0 < (volume : Measure E).real (ball (0 : E) 1 \ closedBall (0 : E) (3 / 4)) := by
    have hvol_34 : (volume : Measure E) (closedBall (0 : E) (3 / 4)) =
        ENNReal.ofReal ((3 / 4 : ℝ) ^ n) * volume (ball (0 : E) 1) := by
      rw [Measure.addHaar_closedBall volume (0 : E) (by norm_num), finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow (by norm_num)]
    have hmeas_pos : 0 < (volume : Measure E) (ball (0 : E) 1 \ closedBall (0 : E) (3 / 4)) := by
      rw [measure_sdiff (closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1))
        isClosed_closedBall.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne, hvol_34]
      have h34_lt : ENNReal.ofReal ((3 / 4 : ℝ) ^ n) < 1 := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hlt_ball : ENNReal.ofReal ((3 / 4 : ℝ) ^ n) * volume (ball (0 : E) 1) <
          1 * volume (ball (0 : E) 1) :=
        ENNReal.mul_lt_mul_left (measure_ball_pos volume (0 : E) zero_lt_one).ne'
          measure_ball_lt_top.ne h34_lt
      rw [one_mul] at hlt_ball
      exact tsub_pos_of_lt hlt_ball
    exact ENNReal.toReal_pos hmeas_pos.ne'
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset))
  let v_ann : ℝ := (volume : Measure E).real (ball (0 : E) 1 \ closedBall (0 : E) (3 / 4))
  let c_ann : ℝ := (1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * (3 / 4 : ℝ) ^ (α / q') * v_ann
  have hc_ann_pos : 0 < c_ann := by positivity
  let C_far : ℝ := (M_pot / c_ann) ^ p
  have hC_far_pos : 0 < C_far := Real.rpow_pos_of_pos (div_pos hM_pot hc_ann_pos) _
  refine ⟨C_far, hC_far_pos, fun F hF_nn hF_anti hVx₁ y hy ↦ ?_⟩
  let R : ℝ := ‖y‖
  have hR_pos : 0 < R := lt_trans hR₀ hy
  let A_R : Set E := ball (0 : E) R \ closedBall (0 : E) (3 / 4 * R)
  have hA_meas : MeasurableSet A_R :=
    measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hA_vol : volume A_R = ENNReal.ofReal (R ^ n * v_ann) := by
    have himg : A_R = R • (ball (0 : E) 1 \ closedBall (0 : E) (3 / 4)) := by
      ext z
      rw [Set.mem_smul_set]
      constructor
      · intro hz
        refine ⟨R⁻¹ • z, ?_, by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]⟩
        rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le)]
        have hz1 : ‖z‖ < R := mem_ball_zero_iff.1 hz.1
        have hz2 : 3 / 4 * R < ‖z‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hz.2)
        refine ⟨?_, ?_⟩
        · rw [inv_mul_lt_iff₀ hR_pos, mul_one]; exact hz1
        · rw [lt_inv_mul_iff₀ hR_pos]; linarith
      · rintro ⟨w, hw, rfl⟩
        rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
          norm_smul, Real.norm_of_nonneg hR_pos.le]
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
        have hw2 : 3 / 4 < ‖w‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hw.2)
        exact ⟨by nlinarith, by nlinarith⟩
    rw [himg, Measure.addHaar_smul_of_nonneg volume hR_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hR_pos.le n),
      ofReal_measureReal
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset))]
  have hpt : ∀ z ∈ A_R,
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * (3 / 4 : ℝ) ^ (α / q') *
          R ^ (2 * α / q' - (n : ℝ)) * F R) ≤
        ENNReal.ofReal (‖x₁ - z‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (F ‖z‖) *
          ENNReal.ofReal (‖z‖ ^ (α / q')) := fun z hz ↦ by
    have hz_lt : ‖z‖ < R := mem_ball_zero_iff.1 hz.1
    have hz_gt : 3 / 4 * R < ‖z‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hz.2)
    have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz_gt
    have hx₁_le : ‖x₁‖ ≤ R / 2 := by linarith
    have hxz_ge : R / 4 ≤ ‖x₁ - z‖ := by
      have h := norm_sub_norm_le z x₁
      rw [norm_sub_rev] at h
      linarith
    have h1 : (1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * R ^ (α / q' - (n : ℝ)) ≤
        ‖x₁ - z‖ ^ (α / q' - (n : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) hR_pos.le, show (1 / 4 : ℝ) * R = R / 4 by ring]
      exact Real.rpow_le_rpow (by positivity) hxz_ge hγ_pos.le
    have h2 : F R ≤ F ‖z‖ := hF_anti hz_pos hR_pos hz_lt.le
    have h3 : (3 / 4 : ℝ) ^ (α / q') * R ^ (α / q') ≤ ‖z‖ ^ (α / q') := by
      rw [← Real.mul_rpow (by norm_num) hR_pos.le]
      exact Real.rpow_le_rpow (by positivity) hz_gt.le hαq'_pos.le
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_R : R ^ (2 * α / q' - (n : ℝ)) = R ^ (α / q' - (n : ℝ)) * R ^ (α / q') := by
      rw [← Real.rpow_add hR_pos]
      congr 1; ring
    calc (1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * (3 / 4 : ℝ) ^ (α / q') *
            R ^ (2 * α / q' - (n : ℝ)) * F R
        = ((1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * R ^ (α / q' - (n : ℝ))) * F R *
            ((3 / 4 : ℝ) ^ (α / q') * R ^ (α / q')) := by rw [hpow_R]; ring
      _ ≤ ‖x₁ - z‖ ^ (α / q' - (n : ℝ)) * F ‖z‖ * ‖z‖ ^ (α / q') :=
          mul_le_mul (mul_le_mul h1 h2 (hF_nn _) (Real.rpow_nonneg (norm_nonneg _) _))
            h3 (by positivity)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF_nn _))
  have hsub := (setLIntegral_mono' (μ := volume) hA_meas hpt).trans
    (setLIntegral_le_lintegral _ _)
  rw [setLIntegral_const, hA_vol,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hR_pos.le _))
      (hF_nn _))] at hsub
  have hV_eq : (∫⁻ z : E, ENNReal.ofReal (‖x₁ - z‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (F ‖z‖) *
        ENNReal.ofReal (‖z‖ ^ (α / q'))) =
      realHerbstPotential n α q' (fun w ↦ F ‖w‖) x₁ := by
    rw [realHerbstPotential_apply, herbstPotential_apply]
  have hM_le : ENNReal.ofReal (c_ann * R ^ (2 * α / q') * F R) ≤ ENNReal.ofReal M_pot := by
    refine le_trans ?_ (hsub.trans (hV_eq.symm ▸ hVx₁))
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow_R : R ^ (2 * α / q' - (n : ℝ)) * R ^ n = R ^ (2 * α / q') := by
      rw [← Real.rpow_natCast R n, ← Real.rpow_add hR_pos]
      congr 1; ring
    calc c_ann * R ^ (2 * α / q') * F R
        = (1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * (3 / 4 : ℝ) ^ (α / q') * v_ann *
            (R ^ (2 * α / q' - (n : ℝ)) * R ^ n) * F R := by
          dsimp only [c_ann]; rw [hpow_R]
      _ = (1 / 4 : ℝ) ^ (α / q' - (n : ℝ)) * (3 / 4 : ℝ) ^ (α / q') *
            R ^ (2 * α / q' - (n : ℝ)) * F R * (R ^ n * v_ann) := by ring
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff hM_pot.le).1 hM_le
  have hFR_le : F R ≤ (M_pot / c_ann) * R ^ (-(2 * α / q')) := by
    have hRα_pos : 0 < R ^ (2 * α / q') := Real.rpow_pos_of_pos hR_pos _
    rw [Real.rpow_neg hR_pos.le, ← div_eq_mul_inv, le_div_iff₀ hRα_pos, le_div_iff₀ hc_ann_pos]
    linarith
  have hFR_p : F R ^ p ≤ C_far * R ^ (-(2 * p * α / q')) := by
    have hpow := Real.rpow_le_rpow (hF_nn _) hFR_le hp0.le
    rw [Real.mul_rpow (div_nonneg hM_pot.le hc_ann_pos.le) (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_mul hR_pos.le, show -(2 * α / q') * p = -(2 * p * α / q') by ring] at hpow
    exact hpow
  rw [ENNReal.ofReal_rpow_of_nonneg (hF_nn _) hp0.le]
  exact ENNReal.ofReal_le_ofReal hFR_p

/-- Dominated convergence unit `L^p` norm preservation (Step 3): if nonnegative radially
nonincreasing functions `F j ‖·‖` with `‖F j ‖·‖‖_{L^p} = 1` converge a.e. to `f ‖·‖` and satisfy
uniform weighted `L¹` and pointwise potential bounds, then `‖f ‖·‖‖_{L^p} = 1`. -/
lemma step3_unit_lp_norm {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q')
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF_meas : ∀ j, Measurable (F j)) (hF_nn : ∀ j r, 0 ≤ F j r)
    (hF_anti : ∀ j, AntitoneOn (F j) (Ioi 0))
    (hF_norm : ∀ j, realSignedLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ F j ‖x‖) p volume = 1)
    (_hf_meas : Measurable f) (hf_nn : ∀ r, 0 ≤ f r)
    (hF_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun j ↦ F j ‖x‖) atTop (𝓝 (f ‖x‖)))
    {C_w1 : ℝ} (hCw1_pos : 0 < C_w1)
    (hFw1 : ∀ j, (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (F j ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤ ENNReal.ofReal C_w1)
    {x₁ : EuclideanSpace ℝ (Fin n)} {M_pot : ℝ} (hM_pot : 0 < M_pot)
    (hVx₁ : ∀ j, realHerbstPotential n α q' (fun y ↦ F j ‖y‖) x₁ ≤ ENNReal.ofReal M_pot) :
    realSignedLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p volume = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hF_lp1 : ∀ j, ∫⁻ y : E, ENNReal.ofReal (F j ‖y‖) ^ p = 1 := fun j ↦ by
    have h := hF_norm j
    rw [realSignedLpNorm_def, signedLpNorm_def,
      show (fun y : E ↦ ENNReal.ofReal |F j ‖y‖| ^ p) =
          fun y : E ↦ ENNReal.ofReal (F j ‖y‖) ^ p from
        funext fun y ↦ by rw [abs_of_nonneg (hF_nn j _)]] at h
    have hpow := congrArg (· ^ p) h
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  let R₀ : ℝ := max 1 (2 * ‖x₁‖)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx₁_le : 2 * ‖x₁‖ ≤ R₀ := le_max_right _ _
  obtain ⟨τ, hpτ, _hτ1, h_loc_dom⟩ := step3_local_lp_domination hn hp0 hq'0 hq'1 hα hcri hCw1_pos
  obtain ⟨M_loc, hMloc_pos, h_loc_bd⟩ := h_loc_dom R₀ hR₀_pos
  obtain ⟨C_far, hCfar_pos, h_far_bd⟩ :=
    step3_far_field_domination hn hp0 hq'0 hq'1 hα hR₀_pos hM_pot hx₁_le
  let bound : E → ℝ≥0∞ := fun y ↦
    if ‖y‖ < R₀ then ENNReal.ofReal (M_loc * ‖y‖ ^ (-(n : ℝ) * p / τ))
    else ENNReal.ofReal (C_far * ‖y‖ ^ (-(2 * p * α / q')))
  have hbound_fin : ∫⁻ y : E, bound y < ⊤ := by
    rw [← lintegral_add_compl _ measurableSet_ball (s := ball (0 : E) R₀)]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · have hexp_in : -(Module.finrank ℝ E : ℝ) < -(n : ℝ) * p / τ := by
        rw [finrank_euclideanSpace_fin]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 : p / τ < 1 := (div_lt_one (lt_trans hp0 hpτ)).2 hpτ
        nlinarith [show -(n : ℝ) * p / τ = -(n : ℝ) * (p / τ) by ring]
      have hint_in : IntegrableOn (fun y : E ↦ M_loc * ‖y‖ ^ (-(n : ℝ) * p / τ))
          (ball (0 : E) R₀) volume :=
        (TauCeti.integrableOn_norm_rpow_ball hexp_in).const_mul M_loc
      have hcongr : (fun y : E ↦ bound y) =ᵐ[volume.restrict (ball (0 : E) R₀)]
          fun y : E ↦ ENNReal.ofReal (M_loc * ‖y‖ ^ (-(n : ℝ) * p / τ)) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        simp only [bound, mem_ball_zero_iff.1 hy, ↓reduceIte]
      rw [lintegral_congr_ae hcongr]
      have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : E) R₀)]
          fun y : E ↦ M_loc * ‖y‖ ^ (-(n : ℝ) * p / τ) :=
        Eventually.of_forall fun y ↦ mul_nonneg hMloc_pos.le (Real.rpow_nonneg (norm_nonneg y) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_in hnn]
      exact ENNReal.ofReal_lt_top
    · have hexp_out : -(2 * p * α / q') < -(Module.finrank ℝ E : ℝ) := by
        rw [finrank_euclideanSpace_fin]
        linarith [n_lt_two_mul_p_mul_alpha_div_q' hn hp0 hq'0 hq'1 hcri]
      have hint_out : IntegrableOn (fun y : E ↦ C_far * ‖y‖ ^ (-(2 * p * α / q')))
          (closedBall (0 : E) R₀)ᶜ volume :=
        ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR₀_pos).2 hexp_out).const_mul C_far
      have hsub_compl : (ball (0 : E) R₀)ᶜ \ sphere (0 : E) R₀ = (closedBall (0 : E) R₀)ᶜ := by
        ext y
        simp only [Set.mem_sdiff, mem_compl_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm,
          mem_closedBall_zero_iff, not_le, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2),
          fun h ↦ ⟨h.le, h.ne'⟩⟩
      have hnull_sph : (volume : Measure E) (sphere (0 : E) R₀) = 0 :=
        Measure.addHaar_sphere volume 0 R₀
      have hvol_eq : (volume.restrict (ball (0 : E) R₀)ᶜ) =
          volume.restrict (closedBall (0 : E) R₀)ᶜ := by
        rw [← hsub_compl,
          Measure.restrict_congr_set (sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right
            hnull_sph))]
      have hcongr : (fun y : E ↦ bound y) =ᵐ[volume.restrict (closedBall (0 : E) R₀)ᶜ]
          fun y : E ↦ ENNReal.ofReal (C_far * ‖y‖ ^ (-(2 * p * α / q'))) := by
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
        have hy_gt : R₀ < ‖y‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hy)
        simp only [bound, not_lt.2 hy_gt.le, ↓reduceIte]
      rw [hvol_eq, lintegral_congr_ae hcongr]
      have hnn : 0 ≤ᵐ[volume.restrict (closedBall (0 : E) R₀)ᶜ]
          fun y : E ↦ C_far * ‖y‖ ^ (-(2 * p * α / q')) :=
        Eventually.of_forall fun y ↦ mul_nonneg hCfar_pos.le (Real.rpow_nonneg (norm_nonneg y) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_out hnn]
      exact ENNReal.ofReal_lt_top
  have h_ae_bound : ∀ j, (fun y : E ↦ ENNReal.ofReal (F j ‖y‖) ^ p) ≤ᵐ[volume] bound := fun j ↦ by
    have hnull : (volume : Measure E) ({(0 : E)} ∪ sphere (0 : E) R₀) = 0 :=
      measure_union_null (measure_singleton 0) (Measure.addHaar_sphere volume 0 R₀)
    filter_upwards [compl_mem_ae_iff.2 hnull] with y hy
    have hy0 : y ≠ 0 := fun h0 ↦ hy (Or.inl h0)
    have hy_ne : ‖y‖ ≠ R₀ := fun hr ↦ hy (Or.inr (mem_sphere_zero_iff_norm.2 hr))
    dsimp only [bound]
    by_cases hyR : ‖y‖ < R₀
    · simp only [hyR, ↓reduceIte]
      exact h_loc_bd (F j) (hF_meas j) (hF_nn j) (hF_anti j) (hFw1 j) y
        ⟨mem_ball_zero_iff.2 hyR, hy0⟩
    · have hy_gt : R₀ < ‖y‖ := lt_of_le_of_ne (not_lt.1 hyR) (Ne.symm hy_ne)
      simp only [hyR, ↓reduceIte]
      exact h_far_bd (F j) (hF_nn j) (hF_anti j) (hVx₁ j) y hy_gt
  have hlim_ae : ∀ᵐ y ∂(volume : Measure E),
      Tendsto (fun j ↦ ENNReal.ofReal (F j ‖y‖) ^ p) atTop
        (𝓝 (ENNReal.ofReal (f ‖y‖) ^ p)) := by
    filter_upwards [hF_ae] with y hy
    exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp (ENNReal.tendsto_ofReal hy)
  have htend := tendsto_lintegral_of_dominated_convergence bound
    (fun j ↦
      (ENNReal.measurable_ofReal.comp ((hF_meas j).comp continuous_norm.measurable)).pow_const p)
    h_ae_bound hbound_fin.ne hlim_ae
  have hconst_tend : Tendsto (fun j ↦ ∫⁻ y : E, ENNReal.ofReal (F j ‖y‖) ^ p) atTop (𝓝 1) := by
    simp_rw [hF_lp1]; exact tendsto_const_nhds
  have hf_eq1 : ∫⁻ y : E, ENNReal.ofReal (f ‖y‖) ^ p = 1 :=
    tendsto_nhds_unique htend hconst_tend
  rw [realSignedLpNorm_def, signedLpNorm_def,
    show (fun y : E ↦ ENNReal.ofReal |f ‖y‖| ^ p) = fun y : E ↦ ENNReal.ofReal (f ‖y‖) ^ p from
      funext fun y ↦ by rw [abs_of_nonneg (hf_nn _)],
    hf_eq1, ENNReal.one_rpow]

end Papers.arxiv_2607_05928

end
