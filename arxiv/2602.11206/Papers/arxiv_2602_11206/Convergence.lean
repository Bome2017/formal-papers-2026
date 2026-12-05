module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Marie Antonio Miñoza, "UltraLIF: Fully
   Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra",
   arXiv:2602.11206 (v1), https://arxiv.org/abs/2602.11206v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11206.Defs
public import Papers.arxiv_2602_11206.GradientsAndLipschitz
public import Papers.arxiv_2602_11206.LseAndTropical

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convergence of UltraLIF and UltraDLIF to Classical Max-Plus LIF Dynamics

Formalizes the low-temperature (`ε → 0⁺`) convergence results from Section 5.1 and Appendix C.1:

1. **Sigmoid Convergence (`lem:sigmoid`)**: exponential convergence rate
   `|σ_ε(x) - H(x)| ≤ exp(-|x| / ε)` for `x ≠ 0` and `ε > 0`, implying
   `lim_{ε → 0⁺} σ_ε(x) = H(x)`.
2. **Convergence to LIF (`prop:convergence`)**: trajectory convergence `V_ε(t) → v(t)` and spike
   convergence `s_ε(t) → s(t)` as `ε → 0⁺` under bounded inputs and nonzero threshold margins,
   asymptotic linear trajectory error bound `|V_ε(t) - v(t)| ≤ t * ε * log 2` for nonnegative
   pre-voltages (and `t * ε * c` for any `c > log 2` unconditionally), exponential spike
   convergence rates, and counterexamples to the uniform non-asymptotic and unguarded negative
   pre-voltage `log 2` bounds.
3. **UltraDLIF Convergence (`cor:ultradlif_convergence`)**: spatial trajectory and spike
   convergence to max-plus diffusion dynamics as `ε → 0⁺`, with asymptotic error bound
   `|V_{i,ε}(t) - V_i(t)| ≤ t * ε * log 3` for nonnegative pre-voltages (and `t * ε * c` for any
   `c > log 3` unconditionally).

## Main declarations

- `Papers.arxiv_2602_11206.abs_sigmoidTemp_sub_heaviside_le`,
  `Papers.arxiv_2602_11206.tendsto_sigmoidTemp_nhdsGT`: sigmoid convergence to Heaviside.
- `Papers.arxiv_2602_11206.tendsto_ultralifTrajectory`,
  `Papers.arxiv_2602_11206.tendsto_ultralifSpikeSeq`,
  `Papers.arxiv_2602_11206.eventually_abs_ultralifTrajectory_sub_lifTrajectory_le`,
  `Papers.arxiv_2602_11206.eventually_abs_ultralifTrajectory_sub_lifTrajectory_le_of_nonneg`,
  `Papers.arxiv_2602_11206.eventually_abs_ultralifTrajectory_sub_lifTrajectory_le_of_lt`,
  `Papers.arxiv_2602_11206.abs_ultralifSpikeSeq_zero_sub_le`,
  `Papers.arxiv_2602_11206.eventually_abs_ultralifSpikeSeq_succ_sub_le`,
  `Papers.arxiv_2602_11206.prop_convergence_nonasymptotic_counterexample`,
  `Papers.arxiv_2602_11206.prop_convergence_negative_prevoltage_counterexample`: UltraLIF
  convergence to classical LIF, quantitative bounds, and counterexamples.
- `Papers.arxiv_2602_11206.tendsto_ultradlifTrajectory`,
  `Papers.arxiv_2602_11206.tendsto_ultradlifSpikeSeq`,
  `Papers.arxiv_2602_11206.eventually_abs_ultradlifTrajectory_sub_le`,
  `Papers.arxiv_2602_11206.eventually_abs_ultradlifTrajectory_sub_le_of_nonneg`,
  `Papers.arxiv_2602_11206.eventually_abs_ultradlifTrajectory_sub_le_of_lt`: spatial UltraDLIF
  convergence to max-plus diffusion dynamics.

## Source correspondence

Compiled source: `main_arxiv.tex` (`arXiv:2602.11206v1`):
- Section 5.1: `abs_sigmoidTemp_sub_heaviside_le`,
  `tendsto_sigmoidTemp_nhdsGT`.
- Section 5.1 & Appendix C.1: `tendsto_ultralifTrajectory`,
  `tendsto_ultralifSpikeSeq`, `eventually_abs_ultralifTrajectory_sub_lifTrajectory_le`,
  `eventually_abs_ultralifTrajectory_sub_lifTrajectory_le_of_lt`,
  `abs_ultralifSpikeSeq_zero_sub_le`, `eventually_abs_ultralifSpikeSeq_succ_sub_le`,
  `prop_convergence_nonasymptotic_counterexample`,
  `prop_convergence_negative_prevoltage_counterexample`.
- Section 5.1: `tendsto_ultradlifTrajectory`,
  `tendsto_ultradlifSpikeSeq`, `eventually_abs_ultradlifTrajectory_sub_le`,
  `eventually_abs_ultradlifTrajectory_sub_le_of_lt`.

## Formalization Notes

1. Non-asymptotic regime: the linear trajectory bound
   `|V_ε(t) - v(t)| ≤ t * ε * log 2` holds asymptotically as `ε → 0⁺` for nonnegative pre-reset
   potentials, rather than uniformly for all `ε > 0`. At `ε = 1`, `v₀ = 0`, `τ₀ = exp(-100)`,
   `I(t) = 100`, `θ = 99.99`, all assumptions hold yet `1 * 1 * log 2 < |V_1(1) - v(1)|`
   (`prop_convergence_nonasymptotic_counterexample`).
2. Negative pre-reset potentials (`\label{prop:convergence}` & `\label{cor:ultradlif_convergence}`):
   when `ṽ < 0` and `ṽ < θ`, the reset interpolation `Ṽ_ε * (1 - s_ε)` shifts `Ṽ_ε` upward
   toward `V_reset = 0` by `(-Ṽ_ε) * s_ε > 0`. At `v₀ = 0`, `τ₀ = exp(-10)`, `I(t) = -10`,
   `θ = 1`, `ṽ_ε(0) - ṽ(0) = ε * log 2` and `|V_ε(1) - v(1)| > ε * log 2` for every
   `ε ∈ (0, 10 / log 2)` (`prop_convergence_negative_prevoltage_counterexample`). Requiring
   `0 ≤ ṽ(k)` restores the exact `t * ε * log 2` (or `log 3`) bound as `ε → 0⁺`, while for
   unrestricted signs the asymptotic bound holds for every `c > log 2` (or `c > log 3`).
3. Threshold margin index: spike generation at step `t + 1` is
   evaluated at the pre-reset potential `ṽ(t)` rather than the post-reset potential `v(t + 1)`, so
   the nonzero margin hypothesis applies to `ṽ(k) - θ ≠ 0` for `k < t` (and `v₀ - θ ≠ 0` at
   `t = 0`).
-/

public section

namespace Papers.arxiv_2602_11206

open Filter Topology

/-! ### Section 5.1: Lemma `lem:sigmoid` (Sigmoid Convergence) -/

private lemma sigmoid_le_exp (z : ℝ) : Real.sigmoid z ≤ Real.exp z := by
  rw [Real.sigmoid_def]
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hle : Real.exp (-z) ≤ 1 + Real.exp (-z) := by linarith
  calc
    (1 + Real.exp (-z))⁻¹ ≤ (Real.exp (-z))⁻¹ := inv_anti₀ hexp_pos hle
    _ = Real.exp z := by rw [← Real.exp_neg, neg_neg]

/-- For `x ≠ 0` and `ε > 0`, `|σ_ε(x) - H(x)| ≤ exp(-|x| / ε)`. -/
theorem abs_sigmoidTemp_sub_heaviside_le {x ε : ℝ} (hx : x ≠ 0) (_hε : 0 < ε) :
    |sigmoidTemp ε x - heaviside x| ≤ Real.exp (-|x| / ε) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [heaviside_of_nonpos hx_neg.le, sub_zero, abs_of_pos (sigmoidTemp_pos ε x),
      sigmoidTemp_def, abs_of_neg hx_neg]
    calc
      Real.sigmoid (x / ε) ≤ Real.exp (x / ε) := sigmoid_le_exp (x / ε)
      _ = Real.exp (- -x / ε) := by ring_nf
  · rw [heaviside_of_pos hx_pos, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (sigmoidTemp_lt_one ε x)), sigmoidTemp_def,
      ← Real.sigmoid_neg, abs_of_pos hx_pos]
    calc
      Real.sigmoid (-(x / ε)) ≤ Real.exp (-(x / ε)) := sigmoid_le_exp (-(x / ε))
      _ = Real.exp (-x / ε) := by ring_nf

private lemma tendsto_exp_neg_div_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-c / ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ c * ε⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have h3 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  refine h3.congr fun ε ↦ ?_
  simp only [Function.comp_apply]
  ring_nf

/-- For `x ≠ 0`, `lim_{ε → 0⁺} σ_ε(x) = H(x)`. -/
theorem tendsto_sigmoidTemp_nhdsGT {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε ↦ sigmoidTemp ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (heaviside x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_div_nhdsGT (abs_pos.mpr hx))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]
  exact abs_sigmoidTemp_sub_heaviside_le hx hε

/-! ### Shared One-Step Reset Asymptotics -/

private lemma tendsto_mul_exp_neg_atTop' :
    Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (nhds 0) := by
  have hhalf : Tendsto (fun y : ℝ ↦ 2 * Real.exp (-(y / 2))) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -(y / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact mul_nonneg hy (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have hexp_half : y ≤ 2 * Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    calc
      y * Real.exp (-y) ≤ (2 * Real.exp (y / 2)) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hexp_half (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(y / 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma eventually_mul_exp_neg_div_le {A c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), A * Real.exp (-c / ε) ≤ ε * b := by
  have hy : Tendsto (fun ε : ℝ ↦ c / ε) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have hdiv : Tendsto (fun ε : ℝ ↦ Real.exp (-c / ε) / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlim : Tendsto (fun ε : ℝ ↦ c⁻¹ * ((c / ε) * Real.exp (-(c / ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_mul_exp_neg_atTop'.comp hy)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [neg_div]
    field_simp [hc.ne', hε.ne']
  have hscaled : Tendsto (fun ε : ℝ ↦ |A| * (Real.exp (-c / ε) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_const_nhds.mul hdiv
  have hlt : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), |A| * (Real.exp (-c / ε) / ε) < b :=
    (tendsto_order.mp hscaled).2 b hb
  filter_upwards [self_mem_nhdsWithin, hlt] with ε (hε : 0 < ε) hε_lt
  calc
    A * Real.exp (-c / ε) ≤ |A| * Real.exp (-c / ε) :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_nonneg _)
    _ = (|A| * (Real.exp (-c / ε) / ε)) * ε := by field_simp [hε.ne']
    _ ≤ b * ε := mul_le_mul_of_nonneg_right hε_lt.le hε.le
    _ = ε * b := mul_comm b ε

private lemma eventually_abs_spike_step_le {vTildeEps : ℝ → ℝ} {vTilde θ : ℝ}
    (hv : Tendsto vTildeEps (nhdsWithin 0 (Set.Ioi 0)) (nhds vTilde))
    (hmargin : vTilde - θ ≠ 0) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |sigmoidTemp ε (vTildeEps ε - θ) - heaviside (vTilde - θ)| ≤
        Real.exp (-|vTilde - θ| / (2 * ε)) := by
  set δ : ℝ := |vTilde - θ|
  have hδ : 0 < δ := abs_pos.mpr hmargin
  have hdist : Tendsto (fun ε ↦ |vTildeEps ε - vTilde|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hv)
  have hclose : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), |vTildeEps ε - vTilde| < δ / 2 :=
    (tendsto_order.mp hdist).2 (δ / 2) (half_pos hδ)
  filter_upwards [self_mem_nhdsWithin, hclose] with ε (hε : 0 < ε) hcl
  have hdiff : |(vTildeEps ε - θ) - (vTilde - θ)| < δ / 2 := by
    simpa [sub_sub_sub_cancel_right] using hcl
  have hsame : heaviside (vTildeEps ε - θ) = heaviside (vTilde - θ) := by
    rcases lt_or_gt_of_ne hmargin with hneg | hpos
    · have : vTildeEps ε - θ < 0 := by
        have := abs_of_neg hneg
        linarith [(abs_lt.mp hdiff).2]
      rw [heaviside_of_nonpos this.le, heaviside_of_nonpos hneg.le]
    · have : 0 < vTildeEps ε - θ := by
        have := abs_of_pos hpos
        linarith [(abs_lt.mp hdiff).1]
      rw [heaviside_of_pos this, heaviside_of_pos hpos]
  have hlower_abs : δ / 2 ≤ |vTildeEps ε - θ| := by
    have htri := abs_sub_abs_le_abs_sub (vTilde - θ) (vTildeEps ε - θ)
    rw [abs_sub_comm (vTilde - θ)] at htri
    linarith
  have hne : vTildeEps ε - θ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos hδ) hlower_abs)
  rw [← hsame]
  calc
    |sigmoidTemp ε (vTildeEps ε - θ) - heaviside (vTildeEps ε - θ)|
      ≤ Real.exp (-|vTildeEps ε - θ| / ε) := abs_sigmoidTemp_sub_heaviside_le hne hε
    _ ≤ Real.exp (-δ / (2 * ε)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : -|vTildeEps ε - θ| / ε ≤ -(δ / 2) / ε :=
        div_le_div_of_nonneg_right (neg_le_neg hlower_abs) hε.le
      linarith [show -(δ / 2) / ε = -δ / (2 * ε) by ring]

private lemma tendsto_reset_step {vTildeEps : ℝ → ℝ} {vTilde θ : ℝ}
    (hv : Tendsto vTildeEps (nhdsWithin 0 (Set.Ioi 0)) (nhds vTilde))
    (hmargin : vTilde - θ ≠ 0) :
    Tendsto (fun ε ↦ vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (vTilde * (1 - heaviside (vTilde - θ)))) := by
  have hspike := eventually_abs_spike_step_le hv hmargin
  have hbound : Tendsto (fun ε : ℝ ↦ Real.exp (-(|vTilde - θ| / 2) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_exp_neg_div_nhdsGT (half_pos (abs_pos.mpr hmargin))
  have hsig : Tendsto (fun ε ↦ sigmoidTemp ε (vTildeEps ε - θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (heaviside (vTilde - θ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hspike] with ε hε
    rw [Real.norm_eq_abs]
    calc
      |sigmoidTemp ε (vTildeEps ε - θ) - heaviside (vTilde - θ)|
        ≤ Real.exp (-|vTilde - θ| / (2 * ε)) := hε
      _ = Real.exp (-(|vTilde - θ| / 2) / ε) := by ring_nf
  exact hv.mul (tendsto_const_nhds.sub hsig)

private lemma eventually_abs_reset_step_le {vTildeEps : ℝ → ℝ} {vTilde θ c : ℝ} (t : ℕ)
    (hc : 0 < c) (hmargin : vTilde - θ ≠ 0) (hnonneg : 0 ≤ vTilde)
    (hlower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), vTilde - (t : ℝ) * ε * c ≤ vTildeEps ε)
    (hupper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      vTildeEps ε ≤ vTilde + ((t + 1 : ℕ) : ℝ) * ε * c) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)) -
        vTilde * (1 - heaviside (vTilde - θ))| ≤ ((t + 1 : ℕ) : ℝ) * ε * c := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hBt1 : Tendsto (fun ε : ℝ ↦ ((t + 1 : ℕ) : ℝ) * ε * c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hid).mul tendsto_const_nhds
  have hdelta_pos : 0 < |vTilde - θ| := abs_pos.mpr hmargin
  have hBt1_le1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((t + 1 : ℕ) : ℝ) * ε * c ≤ min 1 (|vTilde - θ| / 2) :=
    ((tendsto_order.mp hBt1).2 _ (lt_min zero_lt_one (half_pos hdelta_pos))).mono fun _ h ↦ h.le
  rcases lt_or_gt_of_ne hmargin with hneg | hpos
  · rw [heaviside_of_nonpos hneg.le, sub_zero, mul_one]
    have hexp := eventually_mul_exp_neg_div_le (A := |vTilde| + 1) (half_pos hdelta_pos) hc
    filter_upwards [self_mem_nhdsWithin, hlower, hupper, hBt1_le1, hexp] with
      ε (hε : 0 < ε) hlo hup hB hexp_le
    have hB1 : ((t + 1 : ℕ) : ℝ) * ε * c ≤ 1 := le_trans hB (min_le_left _ _)
    have hB2 : ((t + 1 : ℕ) : ℝ) * ε * c ≤ |vTilde - θ| / 2 := le_trans hB (min_le_right _ _)
    have hsub_neg : vTildeEps ε - θ ≤ -(|vTilde - θ| / 2) := by
      have := abs_of_neg hneg
      linarith
    have hsig_pos : 0 < sigmoidTemp ε (vTildeEps ε - θ) := sigmoidTemp_pos ε _
    have hsig_lt : sigmoidTemp ε (vTildeEps ε - θ) < 1 := sigmoidTemp_lt_one ε _
    have hsig_le : sigmoidTemp ε (vTildeEps ε - θ) ≤ Real.exp (-(|vTilde - θ| / 2) / ε) := by
      have hsub_ne : vTildeEps ε - θ ≠ 0 := by linarith
      have hsub_le0 : vTildeEps ε - θ ≤ 0 := by linarith
      have hb := abs_sigmoidTemp_sub_heaviside_le hsub_ne hε
      rw [heaviside_of_nonpos hsub_le0, sub_zero, abs_of_pos hsig_pos,
        abs_of_neg (by linarith)] at hb
      exact hb.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε.le))
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · by_cases hv_neg : vTildeEps ε < 0
      · have : vTildeEps ε ≤ vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)) := by nlinarith
        have : (t : ℝ) * ε * c ≤ ((t + 1 : ℕ) : ℝ) * ε * c := by push_cast; nlinarith
        linarith
      · push Not at hv_neg
        have hv_abs : vTildeEps ε ≤ |vTilde| + 1 := by linarith [le_abs_self vTilde]
        have : vTildeEps ε * sigmoidTemp ε (vTildeEps ε - θ) ≤
            (|vTilde| + 1) * Real.exp (-(|vTilde - θ| / 2) / ε) :=
          mul_le_mul hv_abs hsig_le hsig_pos.le (by positivity)
        have : ((t + 1 : ℕ) : ℝ) * ε * c = (t : ℝ) * ε * c + ε * c := by push_cast; ring
        linarith
    · by_cases hv_neg : vTildeEps ε < 0
      · have : vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)) ≤ 0 := by nlinarith
        have : 0 ≤ ((t + 1 : ℕ) : ℝ) * ε * c := by positivity
        linarith
      · push Not at hv_neg
        have : vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)) ≤ vTildeEps ε := by nlinarith
        linarith
  · rw [heaviside_of_pos hpos, sub_self, mul_zero]
    simp only [sub_zero]
    have hexp := eventually_mul_exp_neg_div_le (A := |vTilde| + 1) (half_pos hdelta_pos)
      (show 0 < ((t + 1 : ℕ) : ℝ) * c by positivity)
    filter_upwards [self_mem_nhdsWithin, hlower, hupper, hBt1_le1, hexp] with
      ε (hε : 0 < ε) hlo hup hB hexp_le
    have hB1 : ((t + 1 : ℕ) : ℝ) * ε * c ≤ 1 := le_trans hB (min_le_left _ _)
    have hB2 : ((t + 1 : ℕ) : ℝ) * ε * c ≤ |vTilde - θ| / 2 := le_trans hB (min_le_right _ _)
    have hBt_le : (t : ℝ) * ε * c ≤ ((t + 1 : ℕ) : ℝ) * ε * c := by push_cast; nlinarith
    have hsub_pos : |vTilde - θ| / 2 ≤ vTildeEps ε - θ := by
      have := abs_of_pos hpos
      linarith
    have hone_sub : 1 - sigmoidTemp ε (vTildeEps ε - θ) ≤ Real.exp (-(|vTilde - θ| / 2) / ε) := by
      have hsub_pos' : 0 < vTildeEps ε - θ := by linarith
      have hb := abs_sigmoidTemp_sub_heaviside_le hsub_pos'.ne' hε
      rw [heaviside_of_pos hsub_pos', abs_sub_comm,
        abs_of_pos (sub_pos.mpr (sigmoidTemp_lt_one ε _)), abs_of_pos hsub_pos'] at hb
      exact hb.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε.le))
    have hv_abs : |vTildeEps ε| ≤ |vTilde| + 1 := by
      have hBt_nonneg : 0 ≤ (t : ℝ) * ε * c := by positivity
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le vTilde], by linarith [le_abs_self vTilde]⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (sigmoidTemp_lt_one ε _).le)]
    calc
      |vTildeEps ε| * (1 - sigmoidTemp ε (vTildeEps ε - θ))
        ≤ (|vTilde| + 1) * Real.exp (-(|vTilde - θ| / 2) / ε) :=
          mul_le_mul hv_abs hone_sub (sub_nonneg.mpr (sigmoidTemp_lt_one ε _).le) (by positivity)
      _ ≤ ε * (((t + 1 : ℕ) : ℝ) * c) := hexp_le
      _ = ((t + 1 : ℕ) : ℝ) * ε * c := by ring

private lemma eventually_abs_reset_step_le_of_lt {vTildeEps : ℝ → ℝ} {vTilde θ c c₀ : ℝ} (t : ℕ)
    (hc₀ : 0 < c₀) (hlt : c₀ < c) (hmargin : vTilde - θ ≠ 0)
    (hpre : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |vTildeEps ε - vTilde| ≤ (t : ℝ) * ε * c + ε * c₀) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)) -
        vTilde * (1 - heaviside (vTilde - θ))| ≤ ((t + 1 : ℕ) : ℝ) * ε * c := by
  have hc : 0 < c := hc₀.trans hlt
  have hη : 0 < c - c₀ := sub_pos.mpr hlt
  have hδ : 0 < |vTilde - θ| := abs_pos.mpr hmargin
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun ε : ℝ ↦ (t : ℝ) * ε * c + ε * c₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul hid).mul tendsto_const_nhds).add
      (hid.mul tendsto_const_nhds)
  have hB_small : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (t : ℝ) * ε * c + ε * c₀ ≤ min 1 (|vTilde - θ| / 2) :=
    ((tendsto_order.mp hB).2 _ (lt_min zero_lt_one (half_pos hδ))).mono fun _ h ↦ h.le
  have hexp_η := eventually_mul_exp_neg_div_le (A := |vTilde| + 1) (half_pos hδ) hη
  have hexp_c := eventually_mul_exp_neg_div_le (A := |vTilde| + 1) (half_pos hδ)
    (show 0 < ((t + 1 : ℕ) : ℝ) * c by positivity)
  filter_upwards [self_mem_nhdsWithin, hpre, hB_small, hexp_η, hexp_c] with
    ε (hε : 0 < ε) hpre_ε hBs hη_le hc_le
  have hBs1 : (t : ℝ) * ε * c + ε * c₀ ≤ 1 := le_trans hBs (min_le_left _ _)
  have hBs2 : (t : ℝ) * ε * c + ε * c₀ ≤ |vTilde - θ| / 2 := le_trans hBs (min_le_right _ _)
  have hv_abs : |vTildeEps ε| ≤ |vTilde| + 1 := by
    rw [abs_le] at hpre_ε ⊢
    exact ⟨by linarith [neg_abs_le vTilde], by linarith [le_abs_self vTilde]⟩
  rcases lt_or_gt_of_ne hmargin with hneg | hpos
  · rw [heaviside_of_nonpos hneg.le, sub_zero, mul_one]
    have hsub : vTildeEps ε - θ ≤ -(|vTilde - θ| / 2) := by
      have := abs_of_neg hneg
      linarith [(abs_le.mp hpre_ε).2]
    have hsig_pos : 0 < sigmoidTemp ε (vTildeEps ε - θ) := sigmoidTemp_pos ε _
    have hsig_le : sigmoidTemp ε (vTildeEps ε - θ) ≤ Real.exp (-(|vTilde - θ| / 2) / ε) := by
      have hsub_ne : vTildeEps ε - θ ≠ 0 := by linarith
      have hsub_le0 : vTildeEps ε - θ ≤ 0 := by linarith
      have hb := abs_sigmoidTemp_sub_heaviside_le hsub_ne hε
      rw [heaviside_of_nonpos hsub_le0, sub_zero, abs_of_pos hsig_pos,
        abs_of_neg (by linarith)] at hb
      exact hb.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε.le))
    have hdiff : vTildeEps ε * (1 - sigmoidTemp ε (vTildeEps ε - θ)) - vTilde =
        (vTildeEps ε - vTilde) - vTildeEps ε * sigmoidTemp ε (vTildeEps ε - θ) := by ring
    rw [hdiff]
    calc
      |(vTildeEps ε - vTilde) - vTildeEps ε * sigmoidTemp ε (vTildeEps ε - θ)|
        ≤ |vTildeEps ε - vTilde| + |vTildeEps ε * sigmoidTemp ε (vTildeEps ε - θ)| :=
          abs_sub _ _
      _ = |vTildeEps ε - vTilde| + |vTildeEps ε| * sigmoidTemp ε (vTildeEps ε - θ) := by
          rw [abs_mul, abs_of_pos hsig_pos]
      _ ≤ ((t : ℝ) * ε * c + ε * c₀) + (|vTilde| + 1) * Real.exp (-(|vTilde - θ| / 2) / ε) :=
          add_le_add hpre_ε (mul_le_mul hv_abs hsig_le hsig_pos.le (by positivity))
      _ ≤ ((t : ℝ) * ε * c + ε * c₀) + ε * (c - c₀) :=
          add_le_add_right hη_le ((t : ℝ) * ε * c + ε * c₀)
      _ = ((t + 1 : ℕ) : ℝ) * ε * c := by push_cast; ring
  · rw [heaviside_of_pos hpos, sub_self, mul_zero, sub_zero]
    have hsub : |vTilde - θ| / 2 ≤ vTildeEps ε - θ := by
      have := abs_of_pos hpos
      linarith [(abs_le.mp hpre_ε).1]
    have hone_sub : 1 - sigmoidTemp ε (vTildeEps ε - θ) ≤ Real.exp (-(|vTilde - θ| / 2) / ε) := by
      have hsub_pos' : 0 < vTildeEps ε - θ := by linarith
      have hb := abs_sigmoidTemp_sub_heaviside_le hsub_pos'.ne' hε
      rw [heaviside_of_pos hsub_pos', abs_sub_comm,
        abs_of_pos (sub_pos.mpr (sigmoidTemp_lt_one ε _)), abs_of_pos hsub_pos'] at hb
      exact hb.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε.le))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (sigmoidTemp_lt_one ε _).le)]
    calc
      |vTildeEps ε| * (1 - sigmoidTemp ε (vTildeEps ε - θ))
        ≤ (|vTilde| + 1) * Real.exp (-(|vTilde - θ| / 2) / ε) :=
          mul_le_mul hv_abs hone_sub (sub_nonneg.mpr (sigmoidTemp_lt_one ε _).le) (by positivity)
      _ ≤ ε * (((t + 1 : ℕ) : ℝ) * c) := hc_le
      _ = ((t + 1 : ℕ) : ℝ) * ε * c := by ring

/-! ### Section 5.1 & Appendix C.1: Proposition `prop:convergence` (Convergence to LIF) -/

private lemma abs_ultralifPreVoltage_sub_lifPreVoltage_le {ε : ℝ} (hε : 0 < ε)
    (τ₀ vEps v input : ℝ) :
    |ultralifPreVoltage ε τ₀ vEps input - lifPreVoltage τ₀ v input| ≤
      |vEps - v| + ε * Real.log 2 := by
  let xEps : Fin 2 → ℝ := ![vEps + Real.log τ₀, input]
  let x : Fin 2 → ℝ := ![v + Real.log τ₀, input]
  have hmax : lifPreVoltage τ₀ v input = Finset.univ.sup' Finset.univ_nonempty x := by
    rw [lifPreVoltage_def]
    refine le_antisymm
      (max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1)))
      (Finset.sup'_le _ _ fun i _ ↦ ?_)
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hdist : dist xEps x ≤ |vEps - v| := by
    rw [dist_pi_le_iff (abs_nonneg _)]
    intro i
    fin_cases i
    · simp [xEps, x, Real.dist_eq]
    · simp [xEps, x]
  have hlip : |lseFin ε xEps - lseFin ε x| ≤ |vEps - v| := by
    have h1 := (lipschitzWith_lseFin 2 hε).dist_le_mul xEps x
    rw [NNReal.coe_one, one_mul] at h1
    simpa [Real.dist_eq] using h1.trans hdist
  have herr : |lseFin ε x - lifPreVoltage τ₀ v input| ≤ ε * Real.log 2 := by
    rw [hmax]
    simpa using abs_lseFin_sub_sup'_le hε x
  rw [ultralifPreVoltage_def]
  calc
    |lseFin ε xEps - lifPreVoltage τ₀ v input|
      ≤ |lseFin ε xEps - lseFin ε x| + |lseFin ε x - lifPreVoltage τ₀ v input| :=
        abs_sub_le _ _ _
    _ ≤ |vEps - v| + ε * Real.log 2 := add_le_add hlip herr

private lemma lifPreVoltage_sub_ultralifPreVoltage_le {ε : ℝ} (hε : 0 < ε)
    (τ₀ vEps v input : ℝ) :
    lifPreVoltage τ₀ v input - ultralifPreVoltage ε τ₀ vEps input ≤ |vEps - v| := by
  let xEps : Fin 2 → ℝ := ![vEps + Real.log τ₀, input]
  have hsup : max (vEps + Real.log τ₀) input ≤ ultralifPreVoltage ε τ₀ vEps input := by
    rw [ultralifPreVoltage_def, lseFin_def]
    have h0 := sup'_le_lseTemp (Finset.univ_nonempty (α := Fin 2)) hε xEps
    have hmax : Finset.univ.sup' Finset.univ_nonempty xEps = max (vEps + Real.log τ₀) input := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (max_le (Finset.le_sup' xEps (Finset.mem_univ 0))
          (Finset.le_sup' xEps (Finset.mem_univ 1)))
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith
  rw [lifPreVoltage_def]
  have h1 : v + Real.log τ₀ ≤ vEps + Real.log τ₀ + |vEps - v| := by
    linarith [neg_abs_le (vEps - v)]
  have h2 : input ≤ input + |vEps - v| := le_add_of_nonneg_right (abs_nonneg _)
  have hmax_le : max (v + Real.log τ₀) input ≤ max (vEps + Real.log τ₀) input + |vEps - v| :=
    max_le (by linarith [le_max_left (vEps + Real.log τ₀) input])
      (by linarith [le_max_right (vEps + Real.log τ₀) input])
  linarith

private lemma tendsto_ultralifPreVoltage_of_tendsto {vEps : ℝ → ℝ} {v : ℝ}
    (hv : Tendsto vEps (nhdsWithin 0 (Set.Ioi 0)) (nhds v)) (τ₀ input : ℝ) :
    Tendsto (fun ε ↦ ultralifPreVoltage ε τ₀ (vEps ε) input)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lifPreVoltage τ₀ v input)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdist : Tendsto (fun ε ↦ |vEps ε - v| + ε * Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hv)
    have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hid.mul tendsto_const_nhds
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]
  exact abs_ultralifPreVoltage_sub_lifPreVoltage_le hε τ₀ (vEps ε) v input

/-- Pointwise convergence of the UltraLIF post-reset voltage trajectory `V_ε(t)` to the classical
max-plus LIF trajectory `v(t)` as `ε → 0⁺`. -/
theorem tendsto_ultralifTrajectory (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ)
    (_hbound : ∃ Imax, ∀ k, |inputs k| ≤ Imax) (_hv₀ : v₀ - θ ≠ 0)
    (hmargin : ∀ k < t, lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k) - θ ≠ 0) :
    Tendsto (fun ε ↦ ultralifTrajectory ε τ₀ θ 0 v₀ inputs t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lifTrajectory τ₀ θ 0 v₀ inputs t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun k hk ↦ hmargin k (Nat.lt_succ_of_lt hk)
    have hstep := tendsto_reset_step (tendsto_ultralifPreVoltage_of_tendsto ih' τ₀ (inputs t))
      (hmargin t (Nat.lt_succ_self t))
    rw [lifTrajectory_succ, lifNextVoltage_def, lifSpike_def, zero_mul, add_zero]
    refine hstep.congr fun ε ↦ ?_
    simp [ultralifTrajectory_succ, ultralifNextVoltage_def, ultralifSpike_def]

/-- Initial spike approximation error `|s_ε(0) - s(0)| ≤ exp(-|v₀ - θ| / ε)` for `ε > 0`. -/
theorem abs_ultralifSpikeSeq_zero_sub_le {ε : ℝ} (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ)
    (hv₀ : v₀ - θ ≠ 0) (hε : 0 < ε) :
    |ultralifSpikeSeq ε τ₀ θ v₀ inputs 0 - lifSpikeSeq τ₀ θ v₀ inputs 0| ≤
      Real.exp (-|v₀ - θ| / ε) := by
  rw [ultralifSpikeSeq_zero, ultralifSpike_def, lifSpikeSeq_zero, lifSpike_def]
  exact abs_sigmoidTemp_sub_heaviside_le hv₀ hε

/-- Asymptotic exponential spike error bound `|s_ε(t + 1) - s(t + 1)| ≤ exp(-|ṽ(t) - θ| / (2ε))`
as `ε → 0⁺`. -/
theorem eventually_abs_ultralifSpikeSeq_succ_sub_le (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ)
    (hbound : ∃ Imax, ∀ k, |inputs k| ≤ Imax) (hv₀ : v₀ - θ ≠ 0)
    (hmargin : ∀ k ≤ t, lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k) - θ ≠ 0) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |ultralifSpikeSeq ε τ₀ θ v₀ inputs (t + 1) - lifSpikeSeq τ₀ θ v₀ inputs (t + 1)| ≤
        Real.exp (-|lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t) - θ| /
          (2 * ε)) := by
  have htraj := tendsto_ultralifTrajectory τ₀ θ v₀ inputs t hbound hv₀
    fun k hk ↦ hmargin k (Nat.le_of_lt hk)
  have hstep := eventually_abs_spike_step_le
    (tendsto_ultralifPreVoltage_of_tendsto htraj τ₀ (inputs t)) (hmargin t le_rfl)
  filter_upwards [hstep] with ε hε_step
  simpa [ultralifSpikeSeq_succ, ultralifSpike_def, lifSpikeSeq_succ, lifSpike_def] using hε_step

/-- Pointwise convergence of the UltraLIF soft spike sequence `s_ε(t)` to the classical hard LIF
spike sequence `s(t)` as `ε → 0⁺`. -/
theorem tendsto_ultralifSpikeSeq (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ)
    (hbound : ∃ Imax, ∀ k, |inputs k| ≤ Imax) (hv₀ : v₀ - θ ≠ 0)
    (hmargin : ∀ k ≤ t, lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k) - θ ≠ 0) :
    Tendsto (fun ε ↦ ultralifSpikeSeq ε τ₀ θ v₀ inputs t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lifSpikeSeq τ₀ θ v₀ inputs t)) := by
  cases t with
  | zero =>
    simpa [ultralifSpikeSeq_zero, ultralifSpike_def, lifSpikeSeq_zero, lifSpike_def] using
      tendsto_sigmoidTemp_nhdsGT hv₀
  | succ t =>
    have hev := eventually_abs_ultralifSpikeSeq_succ_sub_le τ₀ θ v₀ inputs t hbound hv₀
      fun k hk ↦ hmargin k (Nat.le_succ_of_le hk)
    set δ : ℝ := |lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t) - θ|
    have hδ : 0 < δ := abs_pos.mpr (hmargin t (Nat.le_succ t))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_div_nhdsGT (half_pos hδ))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev] with ε hε
    rw [Real.norm_eq_abs]
    calc
      |ultralifSpikeSeq ε τ₀ θ v₀ inputs (t + 1) - lifSpikeSeq τ₀ θ v₀ inputs (t + 1)|
        ≤ Real.exp (-δ / (2 * ε)) := hε
      _ = Real.exp (-(δ / 2) / ε) := by ring_nf

/-- Asymptotic linear trajectory error bound `|V_ε(t) - v(t)| ≤ t * ε * log 2` as `ε → 0⁺` under
bounded inputs, nonzero threshold margins, and nonnegative pre-reset potentials. -/
theorem eventually_abs_ultralifTrajectory_sub_lifTrajectory_le (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ)
    (t : ℕ) (_hbound : ∃ Imax, ∀ k, |inputs k| ≤ Imax) (_hv₀ : v₀ - θ ≠ 0)
    (hmargin : ∀ k < t, lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k) - θ ≠ 0)
    (hnonneg : ∀ k < t, 0 ≤ lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k)) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |ultralifTrajectory ε τ₀ θ 0 v₀ inputs t - lifTrajectory τ₀ θ 0 v₀ inputs t| ≤
        (t : ℝ) * ε * Real.log 2 := by
  induction t with
  | zero => filter_upwards with ε; simp
  | succ t ih =>
    have ih' := ih (fun k hk ↦ hmargin k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hnonneg k (Nat.lt_succ_of_lt hk))
    have hlower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t) -
          (t : ℝ) * ε * Real.log 2 ≤
        ultralifPreVoltage ε τ₀ (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (inputs t) := by
      filter_upwards [self_mem_nhdsWithin, ih'] with ε (hε : 0 < ε) hih
      have h1 := lifPreVoltage_sub_ultralifPreVoltage_le hε τ₀
        (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t)
      linarith
    have hupper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ultralifPreVoltage ε τ₀ (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (inputs t) ≤
        lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t) +
          ((t + 1 : ℕ) : ℝ) * ε * Real.log 2 := by
      filter_upwards [self_mem_nhdsWithin, ih'] with ε (hε : 0 < ε) hih
      have h1 := (abs_le.mp (abs_ultralifPreVoltage_sub_lifPreVoltage_le hε τ₀
        (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t)
        (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t))).2
      have hsplit : ((t + 1 : ℕ) : ℝ) * ε * Real.log 2 =
          (t : ℝ) * ε * Real.log 2 + ε * Real.log 2 := by push_cast; ring
      linarith
    have hstep := eventually_abs_reset_step_le t (Real.log_pos (by norm_num))
      (hmargin t (Nat.lt_succ_self t)) (hnonneg t (Nat.lt_succ_self t)) hlower hupper
    filter_upwards [hstep] with ε hε_step
    simpa [ultralifTrajectory_succ, ultralifNextVoltage_def, ultralifSpike_def,
      lifTrajectory_succ, lifNextVoltage_def, lifSpike_def] using hε_step

/-- Corollary of `eventually_abs_ultralifTrajectory_sub_lifTrajectory_le` when all input currents
are nonnegative. -/
theorem eventually_abs_ultralifTrajectory_sub_lifTrajectory_le_of_nonneg (τ₀ θ v₀ : ℝ)
    (inputs : ℕ → ℝ) (t : ℕ) (hbound : ∃ Imax, ∀ k, |inputs k| ≤ Imax) (hv₀ : v₀ - θ ≠ 0)
    (hmargin : ∀ k < t, lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k) - θ ≠ 0)
    (hinputs : ∀ k, 0 ≤ inputs k) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |ultralifTrajectory ε τ₀ θ 0 v₀ inputs t - lifTrajectory τ₀ θ 0 v₀ inputs t| ≤
        (t : ℝ) * ε * Real.log 2 :=
  eventually_abs_ultralifTrajectory_sub_lifTrajectory_le τ₀ θ v₀ inputs t hbound hv₀ hmargin
    fun k _ ↦ by rw [lifPreVoltage_def]; exact le_trans (hinputs k) (le_max_right _ _)

/-- Without assuming nonnegative pre-reset potentials, the asymptotic trajectory error bound holds
for every rate constant `c > Real.log 2`. -/
theorem eventually_abs_ultralifTrajectory_sub_lifTrajectory_le_of_lt (τ₀ θ v₀ : ℝ)
    (inputs : ℕ → ℝ) (t : ℕ) (_hbound : ∃ Imax, ∀ k, |inputs k| ≤ Imax) (_hv₀ : v₀ - θ ≠ 0)
    (hmargin : ∀ k < t, lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs k) (inputs k) - θ ≠ 0)
    {c : ℝ} (hc : Real.log 2 < c) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |ultralifTrajectory ε τ₀ θ 0 v₀ inputs t - lifTrajectory τ₀ θ 0 v₀ inputs t| ≤
        (t : ℝ) * ε * c := by
  induction t with
  | zero => filter_upwards with ε; simp
  | succ t ih =>
    have ih' := ih fun k hk ↦ hmargin k (Nat.lt_succ_of_lt hk)
    have hpre : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |ultralifPreVoltage ε τ₀ (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (inputs t) -
          lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t)| ≤
          (t : ℝ) * ε * c + ε * Real.log 2 := by
      filter_upwards [self_mem_nhdsWithin, ih'] with ε (hε : 0 < ε) hih
      linarith [abs_ultralifPreVoltage_sub_lifPreVoltage_le hε τ₀
        (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t)]
    have hstep := eventually_abs_reset_step_le_of_lt t (Real.log_pos (by norm_num)) hc
      (hmargin t (Nat.lt_succ_self t)) hpre
    filter_upwards [hstep] with ε hε_step
    simpa [ultralifTrajectory_succ, ultralifNextVoltage_def, ultralifSpike_def,
      lifTrajectory_succ, lifNextVoltage_def, lifSpike_def] using hε_step

/-- Explicit counterexample showing that the linear error bound `|V_ε(t) - v(t)| ≤ t * ε * log 2`
in Proposition `prop:convergence` can fail non-asymptotically (here at `ε = 1`, `t = 1`) even when
all standing hypotheses `(A1)` and `(A2)` hold. -/
theorem prop_convergence_nonasymptotic_counterexample :
    let ε : ℝ := 1
    let v₀ : ℝ := 0
    let τ₀ : ℝ := Real.exp (-100)
    let inputs : ℕ → ℝ := fun _ ↦ 100
    let θ : ℝ := 99.99
    0 < ε ∧ 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < θ ∧
      (∃ Imax, ∀ t, |inputs t| ≤ Imax) ∧
      (∀ t, |lifTrajectory τ₀ θ 0 v₀ inputs t - θ| > 0) ∧
      (∀ t, |lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t) - θ| > 0) ∧
      (1 : ℝ) * ε * Real.log 2 <
        |ultralifTrajectory ε τ₀ θ 0 v₀ inputs 1 - lifTrajectory τ₀ θ 0 v₀ inputs 1| := by
  dsimp only
  have hτ₀_pos : 0 < Real.exp (-100) := Real.exp_pos _
  have hτ₀_lt : Real.exp (-100) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have htraj_zero : ∀ t, lifTrajectory (Real.exp (-100)) 99.99 0 0 (fun _ ↦ 100) t = 0 ∧
      lifPreVoltage (Real.exp (-100)) (lifTrajectory (Real.exp (-100)) 99.99 0 0 (fun _ ↦ 100) t)
        100 = 100 := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [lifTrajectory_zero, lifPreVoltage_def, Real.log_exp]; norm_num
    | succ t ih =>
      have hnext : lifTrajectory (Real.exp (-100)) 99.99 0 0 (fun _ ↦ 100) (t + 1) = 0 := by
        rw [lifTrajectory_succ, lifNextVoltage_def, lifSpike_def, ih.2,
          heaviside_of_pos (by norm_num)]
        norm_num
      refine ⟨hnext, ?_⟩
      rw [hnext, lifPreVoltage_def, Real.log_exp]; norm_num
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  refine ⟨by norm_num, hτ₀_pos, hτ₀_lt, by norm_num, ⟨100, fun _ ↦ by norm_num⟩,
    fun t ↦ by rw [(htraj_zero t).1]; norm_num,
    fun t ↦ by rw [(htraj_zero t).2]; norm_num, ?_⟩
  rw [(htraj_zero 1).1, sub_zero, ultralifTrajectory_succ, ultralifTrajectory_zero,
    ultralifNextVoltage_def, ultralifSpike_def, sigmoidTemp_def]
  set vTilde1 : ℝ := ultralifPreVoltage 1 (Real.exp (-100)) 0 100
  have hv1_gt : 100 < vTilde1 := by
    rw [show vTilde1 = lseFin 1 ![0 + Real.log (Real.exp (-100)), 100] from rfl,
      Real.log_exp, lseFin_def, lseTemp_def, Finset.logSumExp_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, div_one, zero_add]
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith [Real.exp_pos (-100)]
  have hv1_lt : vTilde1 < 101 := by
    let xvec : Fin 2 → ℝ := ![0 + Real.log (Real.exp (-100)), 100]
    have hb :=
      lseTemp_le_sup'_add_mul_log_card Finset.univ_nonempty (by norm_num : (0 : ℝ) < 1) xvec
    have hsup : Finset.univ.sup' Finset.univ_nonempty xvec ≤ 100 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · simp [xvec, Real.log_exp]
      · simp [xvec]
    change vTilde1 ≤ Finset.univ.sup' Finset.univ_nonempty xvec + 1 * Real.log (2 : ℕ) at hb
    norm_num at hb
    linarith
  have hexp_lt : Real.exp ((vTilde1 - 99.99) / 1) < 9 := by
    have hle : Real.exp ((vTilde1 - 99.99) / 1) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have he1 := Real.exp_one_lt_three
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hone_sub_gt : (1 : ℝ) / 10 < 1 - Real.sigmoid ((vTilde1 - 99.99) / 1) := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
    rw [one_div, inv_lt_inv₀ (by norm_num) (by positivity)]
    linarith
  have hprod_pos : 0 < vTilde1 * (1 - Real.sigmoid ((vTilde1 - 99.99) / 1)) +
      0 * Real.sigmoid ((vTilde1 - 99.99) / 1) := by nlinarith
  rw [abs_of_pos hprod_pos]
  nlinarith

/-- Explicit counterexample showing that without a nonnegativity hypothesis on pre-reset potentials,
the exact bound `|V_ε(1) - v(1)| ≤ ε * log 2` can fail for all small `ε > 0` (hence even
asymptotically as `ε → 0⁺`) due to the upward shift `(-Ṽ_ε) * s_ε` toward `V_reset = 0`. -/
theorem prop_convergence_negative_prevoltage_counterexample :
    let v₀ : ℝ := 0
    let τ₀ : ℝ := Real.exp (-10)
    let inputs : ℕ → ℝ := fun _ ↦ -10
    let θ : ℝ := 1
    0 < τ₀ ∧ τ₀ < 1 ∧ 0 < θ ∧
      (∃ Imax, ∀ t, |inputs t| ≤ Imax) ∧
      (∀ t, |lifTrajectory τ₀ θ 0 v₀ inputs t - θ| > 0) ∧
      (∀ t, |lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t) - θ| > 0) ∧
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 : ℝ) * ε * Real.log 2 <
          |ultralifTrajectory ε τ₀ θ 0 v₀ inputs 1 - lifTrajectory τ₀ θ 0 v₀ inputs 1| := by
  dsimp only
  have hτ₀_pos : 0 < Real.exp (-10) := Real.exp_pos _
  have hτ₀_lt : Real.exp (-10) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have htraj_neg : ∀ t, (lifTrajectory (Real.exp (-10)) 1 0 0 (fun _ ↦ -10) t = 0 ∨
        lifTrajectory (Real.exp (-10)) 1 0 0 (fun _ ↦ -10) t = -10) ∧
      lifPreVoltage (Real.exp (-10)) (lifTrajectory (Real.exp (-10)) 1 0 0 (fun _ ↦ -10) t)
        (-10) = -10 := by
    intro t
    induction t with
    | zero =>
      refine ⟨Or.inl rfl, ?_⟩
      rw [lifTrajectory_zero, lifPreVoltage_def, Real.log_exp]; norm_num
    | succ t ih =>
      have hnext : lifTrajectory (Real.exp (-10)) 1 0 0 (fun _ ↦ -10) (t + 1) = -10 := by
        rw [lifTrajectory_succ, lifNextVoltage_def, lifSpike_def, ih.2,
          heaviside_of_nonpos (by norm_num)]
        norm_num
      refine ⟨Or.inr hnext, ?_⟩
      rw [hnext, lifPreVoltage_def, Real.log_exp]; norm_num
  refine ⟨hτ₀_pos, hτ₀_lt, by norm_num, ⟨10, fun _ ↦ by norm_num⟩, ?_, ?_, ?_⟩
  · intro t
    rcases (htraj_neg t).1 with h0 | h10
    · rw [h0]; norm_num
    · rw [h10]; norm_num
  · intro t
    rw [(htraj_neg t).2]; norm_num
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε * Real.log 2 < 10 :=
      (tendsto_order.mp (by simpa using hid.mul tendsto_const_nhds)).2 10 (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hev] with ε (hε : 0 < ε) hε_lt
    have hv1 : lifTrajectory (Real.exp (-10)) 1 0 0 (fun _ ↦ -10) 1 = -10 := by
      rw [lifTrajectory_succ, lifNextVoltage_def, lifSpike_def, (htraj_neg 0).2,
        heaviside_of_nonpos (by norm_num)]
      norm_num
    have hvTilde : ultralifPreVoltage ε (Real.exp (-10)) 0 (-10) = -10 + ε * Real.log 2 := by
      rw [ultralifPreVoltage_def, zero_add, Real.log_exp, lseFin_def, lseTemp_def,
        Finset.logSumExp_def, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← two_mul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, mul_add,
        mul_div_cancel₀ _ hε.ne']
      ring
    rw [hv1, ultralifTrajectory_succ, ultralifTrajectory_zero, ultralifNextVoltage_def,
      ultralifSpike_def, hvTilde, zero_mul, add_zero]
    set s := sigmoidTemp ε (-10 + ε * Real.log 2 - 1)
    have hs_pos : 0 < s := sigmoidTemp_pos ε _
    have hdiff_eq : (-10 + ε * Real.log 2) * (1 - s) - (-10) =
        ε * Real.log 2 + (10 - ε * Real.log 2) * s := by ring
    have hpos : 0 < ε * Real.log 2 + (10 - ε * Real.log 2) * s := by nlinarith
    rw [hdiff_eq, abs_of_pos hpos]
    nlinarith

/-! ### Section 5.1: Corollary `cor:ultradlif_convergence` (UltraDLIF Convergence) -/

private lemma abs_ultradlifPreVoltage_sub_le {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    (vEps v input : Fin N → ℝ) (i : Fin N) :
    |ultradlifPreVoltage ε vEps input i - maxPlusDiffusionPreVoltage v input i| ≤
      dist (spatialTriple vEps i) (spatialTriple v i) + ε * Real.log 3 := by
  have hmax : maxPlusDiffusionPreVoltage v input i =
      Finset.univ.sup' Finset.univ_nonempty (spatialTriple v i) + input i := by
    rw [maxPlusDiffusionPreVoltage_def, spatialMaxStep_def, spatialTriple_def]
    refine congrArg (· + input i) ?_
    refine le_antisymm
      (max_le (Finset.le_sup' (spatialTriple v i) (Finset.mem_univ (0 : Fin 3)))
        (max_le (Finset.le_sup' (spatialTriple v i) (Finset.mem_univ (1 : Fin 3)))
          (Finset.le_sup' (spatialTriple v i) (Finset.mem_univ (2 : Fin 3)))))
      (Finset.sup'_le _ _ fun k _ ↦ ?_)
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hlip : |lseFin ε (spatialTriple vEps i) - lseFin ε (spatialTriple v i)| ≤
      dist (spatialTriple vEps i) (spatialTriple v i) := by
    have h1 := (lipschitzWith_lseFin 3 hε).dist_le_mul (spatialTriple vEps i) (spatialTriple v i)
    simpa [Real.dist_eq] using h1
  have herr : |lseFin ε (spatialTriple v i) -
      Finset.univ.sup' Finset.univ_nonempty (spatialTriple v i)| ≤ ε * Real.log 3 := by
    simpa using abs_lseFin_sub_sup'_le hε (spatialTriple v i)
  rw [ultradlifPreVoltage_def, hmax, add_sub_add_right_eq_sub]
  calc
    |lseFin ε (spatialTriple vEps i) - Finset.univ.sup' Finset.univ_nonempty (spatialTriple v i)|
      ≤ |lseFin ε (spatialTriple vEps i) - lseFin ε (spatialTriple v i)| +
          |lseFin ε (spatialTriple v i) -
            Finset.univ.sup' Finset.univ_nonempty (spatialTriple v i)| := abs_sub_le _ _ _
    _ ≤ dist (spatialTriple vEps i) (spatialTriple v i) + ε * Real.log 3 :=
        add_le_add hlip herr

private lemma maxPlusDiffusionPreVoltage_sub_ultradlifPreVoltage_le {N : ℕ} [NeZero N] {ε : ℝ}
    (hε : 0 < ε) (vEps v input : Fin N → ℝ) (i : Fin N) :
    maxPlusDiffusionPreVoltage v input i - ultradlifPreVoltage ε vEps input i ≤
      dist (spatialTriple vEps i) (spatialTriple v i) := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (spatialTriple vEps i) ≤
      lseFin ε (spatialTriple vEps i) := by
    rw [lseFin_def]
    exact sup'_le_lseTemp Finset.univ_nonempty hε (spatialTriple vEps i)
  have hle (k : Fin 3) : spatialTriple v i k ≤
      spatialTriple vEps i k + dist (spatialTriple vEps i) (spatialTriple v i) := by
    have hd := dist_le_pi_dist (spatialTriple vEps i) (spatialTriple v i) k
    rw [Real.dist_eq] at hd
    linarith [neg_abs_le (spatialTriple vEps i k - spatialTriple v i k)]
  have hs0 : vEps (circLeft i) ≤ Finset.univ.sup' Finset.univ_nonempty (spatialTriple vEps i) :=
    Finset.le_sup' (spatialTriple vEps i) (Finset.mem_univ 0)
  have hs1 : vEps i ≤ Finset.univ.sup' Finset.univ_nonempty (spatialTriple vEps i) :=
    Finset.le_sup' (spatialTriple vEps i) (Finset.mem_univ 1)
  have hs2 : vEps (circRight i) ≤ Finset.univ.sup' Finset.univ_nonempty (spatialTriple vEps i) :=
    Finset.le_sup' (spatialTriple vEps i) (Finset.mem_univ 2)
  have h0 : v (circLeft i) ≤ spatialTriple vEps i 0 +
      dist (spatialTriple vEps i) (spatialTriple v i) := hle 0
  have h1 : v i ≤ spatialTriple vEps i 1 + dist (spatialTriple vEps i) (spatialTriple v i) := hle 1
  have h2 : v (circRight i) ≤ spatialTriple vEps i 2 +
      dist (spatialTriple vEps i) (spatialTriple v i) := hle 2
  have h0' : spatialTriple vEps i 0 = vEps (circLeft i) := rfl
  have h1' : spatialTriple vEps i 1 = vEps i := rfl
  have h2' : spatialTriple vEps i 2 = vEps (circRight i) := rfl
  rw [h0'] at h0
  rw [h1'] at h1
  rw [h2'] at h2
  have hmax : spatialMaxStep (v (circLeft i)) (v i) (v (circRight i)) ≤
      Finset.univ.sup' Finset.univ_nonempty (spatialTriple vEps i) +
        dist (spatialTriple vEps i) (spatialTriple v i) := by
    rw [spatialMaxStep_def]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rw [maxPlusDiffusionPreVoltage_def, ultradlifPreVoltage_def]
  linarith

private lemma tendsto_ultradlifPreVoltage_of_tendsto {N : ℕ} [NeZero N]
    {vEps : ℝ → Fin N → ℝ} {v : Fin N → ℝ}
    (hv : ∀ j, Tendsto (fun ε ↦ vEps ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds (v j)))
    (input : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun ε ↦ ultradlifPreVoltage ε (vEps ε) input i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxPlusDiffusionPreVoltage v input i)) := by
  have htriple : Tendsto (fun ε ↦ spatialTriple (vEps ε) i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (spatialTriple v i)) := by
    rw [tendsto_pi_nhds]
    intro k
    fin_cases k
    · exact hv (circLeft i)
    · exact hv i
    · exact hv (circRight i)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdist : Tendsto (fun ε ↦ dist (spatialTriple (vEps ε) i) (spatialTriple v i) +
      ε * Real.log 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := tendsto_iff_dist_tendsto_zero.mp htriple
    have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hid.mul tendsto_const_nhds
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]
  exact abs_ultradlifPreVoltage_sub_le hε (vEps ε) v input i

/-- Pointwise convergence of the spatial UltraDLIF post-reset voltage trajectory `V_{i,ε}(t)` to
the max-plus diffusion trajectory `V_i(t)` as `ε → 0⁺`. -/
theorem tendsto_ultradlifTrajectory {N : ℕ} [NeZero N] (θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N)
    (_hbound : ∃ Imax, ∀ k j, |inputs k j| ≤ Imax) (_hv₀ : ∀ j, v₀ j - θ ≠ 0)
    (hmargin : ∀ k < t, ∀ j,
      maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j - θ ≠ 0) :
    Tendsto (fun ε ↦ ultradlifTrajectory ε θ 0 v₀ inputs t i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxPlusDiffusionTrajectory θ 0 v₀ inputs t i)) := by
  revert i
  induction t with
  | zero => intro i; simp
  | succ t ih =>
    intro i
    have ih' := fun j ↦ ih (fun k hk j' ↦ hmargin k (Nat.lt_succ_of_lt hk) j') j
    have hstep := tendsto_reset_step (tendsto_ultradlifPreVoltage_of_tendsto ih' (inputs t) i)
      (hmargin t (Nat.lt_succ_self t) i)
    rw [maxPlusDiffusionTrajectory_succ, maxPlusDiffusionNextVoltage_def, zero_mul, add_zero]
    refine hstep.congr fun ε ↦ ?_
    simp [ultradlifTrajectory_succ, ultradlifNextVoltage_def, ultradlifSpike_def]

/-- Pointwise convergence of the spatial UltraDLIF soft spike sequence `s_{i,ε}(t)` to the hard
max-plus diffusion spike sequence `s_i(t)` as `ε → 0⁺`. -/
theorem tendsto_ultradlifSpikeSeq {N : ℕ} [NeZero N] (θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N)
    (hbound : ∃ Imax, ∀ k j, |inputs k j| ≤ Imax) (hv₀ : ∀ j, v₀ j - θ ≠ 0)
    (hmargin : ∀ k < t, ∀ j,
      maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j - θ ≠ 0) :
    Tendsto (fun ε ↦ ultradlifSpikeSeq ε θ v₀ inputs t i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxPlusDiffusionSpikeSeq θ v₀ inputs t i)) := by
  cases t with
  | zero =>
    simpa [ultradlifSpikeSeq_zero, maxPlusDiffusionSpikeSeq_zero] using
      tendsto_sigmoidTemp_nhdsGT (hv₀ i)
  | succ t =>
    have htraj := fun j ↦ tendsto_ultradlifTrajectory θ v₀ inputs t j hbound hv₀
      fun k hk j' ↦ hmargin k (Nat.lt_succ_of_lt hk) j'
    have hstep := eventually_abs_spike_step_le
      (tendsto_ultradlifPreVoltage_of_tendsto htraj (inputs t) i) (hmargin t (Nat.lt_succ_self t) i)
    set δ : ℝ := |maxPlusDiffusionPreVoltage
      (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i - θ|
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_div_nhdsGT (half_pos (abs_pos.mpr (hmargin t (Nat.lt_succ_self t) i))))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hstep] with ε hε_step
    rw [Real.norm_eq_abs, ultradlifSpikeSeq_succ, ultradlifSpike_def, maxPlusDiffusionSpikeSeq_succ]
    calc
      |sigmoidTemp ε (ultradlifPreVoltage ε (ultradlifTrajectory ε θ 0 v₀ inputs t)
            (inputs t) i - θ) -
          heaviside (maxPlusDiffusionPreVoltage
            (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i - θ)|
        ≤ Real.exp (-δ / (2 * ε)) := hε_step
      _ = Real.exp (-(δ / 2) / ε) := by ring_nf

/-- Asymptotic linear trajectory error bound `|V_{i,ε}(t) - V_i(t)| ≤ t * ε * log 3` as `ε → 0⁺`
for spatial UltraDLIF with nonnegative pre-reset potentials. -/
theorem eventually_abs_ultradlifTrajectory_sub_le {N : ℕ} [NeZero N] (θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ)
    (_hbound : ∃ Imax, ∀ k j, |inputs k j| ≤ Imax) (_hv₀ : ∀ j, v₀ j - θ ≠ 0)
    (hmargin : ∀ k < t, ∀ j,
      maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j - θ ≠ 0)
    (hnonneg : ∀ k < t, ∀ j,
      0 ≤ maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ i : Fin N,
      |ultradlifTrajectory ε θ 0 v₀ inputs t i -
        maxPlusDiffusionTrajectory θ 0 v₀ inputs t i| ≤ (t : ℝ) * ε * Real.log 3 := by
  induction t with
  | zero => filter_upwards with ε i; simp
  | succ t ih =>
    have ih' := ih (fun k hk j ↦ hmargin k (Nat.lt_succ_of_lt hk) j)
      (fun k hk j ↦ hnonneg k (Nat.lt_succ_of_lt hk) j)
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have htriple_dist : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        dist (spatialTriple (ultradlifTrajectory ε θ 0 v₀ inputs t) i)
          (spatialTriple (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) i) ≤
          (t : ℝ) * ε * Real.log 3 := by
      filter_upwards [self_mem_nhdsWithin, ih'] with ε (hε : 0 < ε) hih
      rw [dist_pi_le_iff (by positivity)]
      intro k
      fin_cases k
      · exact hih (circLeft i)
      · exact hih i
      · exact hih (circRight i)
    have hlower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i -
          (t : ℝ) * ε * Real.log 3 ≤
        ultradlifPreVoltage ε (ultradlifTrajectory ε θ 0 v₀ inputs t) (inputs t) i := by
      filter_upwards [self_mem_nhdsWithin, htriple_dist] with ε (hε : 0 < ε) hd
      linarith [maxPlusDiffusionPreVoltage_sub_ultradlifPreVoltage_le hε
        (ultradlifTrajectory ε θ 0 v₀ inputs t)
        (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i]
    have hupper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ultradlifPreVoltage ε (ultradlifTrajectory ε θ 0 v₀ inputs t) (inputs t) i ≤
        maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i +
          ((t + 1 : ℕ) : ℝ) * ε * Real.log 3 := by
      filter_upwards [self_mem_nhdsWithin, htriple_dist] with ε (hε : 0 < ε) hd
      have h1 := (abs_le.mp (abs_ultradlifPreVoltage_sub_le hε
        (ultradlifTrajectory ε θ 0 v₀ inputs t)
        (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i)).2
      have hsplit : ((t + 1 : ℕ) : ℝ) * ε * Real.log 3 =
          (t : ℝ) * ε * Real.log 3 + ε * Real.log 3 := by push_cast; ring
      linarith
    have hstep := eventually_abs_reset_step_le t (Real.log_pos (by norm_num))
      (hmargin t (Nat.lt_succ_self t) i) (hnonneg t (Nat.lt_succ_self t) i) hlower hupper
    filter_upwards [hstep] with ε hε_step
    simpa [ultradlifTrajectory_succ, ultradlifNextVoltage_def, ultradlifSpike_def,
      maxPlusDiffusionTrajectory_succ, maxPlusDiffusionNextVoltage_def] using hε_step

/-- Corollary of `eventually_abs_ultradlifTrajectory_sub_le` when initial potentials and input
currents are nonnegative. -/
theorem eventually_abs_ultradlifTrajectory_sub_le_of_nonneg {N : ℕ} [NeZero N] (θ : ℝ)
    (v₀ : Fin N → ℝ) (inputs : ℕ → Fin N → ℝ) (t : ℕ)
    (hbound : ∃ Imax, ∀ k j, |inputs k j| ≤ Imax) (hv₀ : ∀ j, v₀ j - θ ≠ 0)
    (hmargin : ∀ k < t, ∀ j,
      maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j - θ ≠ 0)
    (hv₀_nonneg : ∀ j, 0 ≤ v₀ j) (hinputs : ∀ k j, 0 ≤ inputs k j) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ i : Fin N,
      |ultradlifTrajectory ε θ 0 v₀ inputs t i -
        maxPlusDiffusionTrajectory θ 0 v₀ inputs t i| ≤ (t : ℝ) * ε * Real.log 3 := by
  have hnonneg_both : ∀ k j, 0 ≤ maxPlusDiffusionTrajectory θ 0 v₀ inputs k j ∧
      0 ≤ maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j := by
    intro k
    induction k with
    | zero =>
      intro j
      refine ⟨hv₀_nonneg j, ?_⟩
      rw [maxPlusDiffusionPreVoltage_def, spatialMaxStep_def, maxPlusDiffusionTrajectory_zero]
      have h2 : 0 ≤ max (v₀ (circLeft j)) (max (v₀ j) (v₀ (circRight j))) :=
        le_trans (hv₀_nonneg _) (le_max_left _ _)
      linarith [hinputs 0 j]
    | succ k ih =>
      intro j
      have hstep : ∀ q, 0 ≤ maxPlusDiffusionTrajectory θ 0 v₀ inputs (k + 1) q := fun q ↦ by
        rw [maxPlusDiffusionTrajectory_succ, maxPlusDiffusionNextVoltage_def]
        have hp := (ih q).2
        set s := heaviside (maxPlusDiffusionPreVoltage
          (maxPlusDiffusionTrajectory θ 0 v₀ inputs k) (inputs k) q - θ)
        have hs : s ≤ 1 := by
          dsimp only [s]
          rw [heaviside_def]
          split_ifs <;> norm_num
        nlinarith
      refine ⟨hstep j, ?_⟩
      rw [maxPlusDiffusionPreVoltage_def, spatialMaxStep_def]
      have h2 := le_trans (hstep (circLeft j)) (le_max_left _ (max
        (maxPlusDiffusionTrajectory θ 0 v₀ inputs (k + 1) j)
        (maxPlusDiffusionTrajectory θ 0 v₀ inputs (k + 1) (circRight j))))
      linarith [hinputs (k + 1) j]
  exact eventually_abs_ultradlifTrajectory_sub_le θ v₀ inputs t hbound hv₀ hmargin
    fun k _ j ↦ (hnonneg_both k j).2

/-- Without assuming nonnegative pre-reset potentials, the spatial UltraDLIF asymptotic trajectory
error bound holds for every rate constant `c > Real.log 3`. -/
theorem eventually_abs_ultradlifTrajectory_sub_le_of_lt {N : ℕ} [NeZero N] (θ : ℝ)
    (v₀ : Fin N → ℝ) (inputs : ℕ → Fin N → ℝ) (t : ℕ)
    (_hbound : ∃ Imax, ∀ k j, |inputs k j| ≤ Imax) (_hv₀ : ∀ j, v₀ j - θ ≠ 0)
    (hmargin : ∀ k < t, ∀ j,
      maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs k)
        (inputs k) j - θ ≠ 0)
    {c : ℝ} (hc : Real.log 3 < c) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ i : Fin N,
      |ultradlifTrajectory ε θ 0 v₀ inputs t i -
        maxPlusDiffusionTrajectory θ 0 v₀ inputs t i| ≤ (t : ℝ) * ε * c := by
  induction t with
  | zero => filter_upwards with ε i; simp
  | succ t ih =>
    have ih' := ih fun k hk j ↦ hmargin k (Nat.lt_succ_of_lt hk) j
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hpre : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |ultradlifPreVoltage ε (ultradlifTrajectory ε θ 0 v₀ inputs t) (inputs t) i -
          maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs t)
            (inputs t) i| ≤ (t : ℝ) * ε * c + ε * Real.log 3 := by
      filter_upwards [self_mem_nhdsWithin, ih'] with ε (hε : 0 < ε) hih
      have hd : dist (spatialTriple (ultradlifTrajectory ε θ 0 v₀ inputs t) i)
          (spatialTriple (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) i) ≤ (t : ℝ) * ε * c := by
        have hc0 : 0 ≤ c := (Real.log_pos (by norm_num)).le.trans hc.le
        rw [dist_pi_le_iff (by positivity)]
        intro k
        fin_cases k
        · exact hih (circLeft i)
        · exact hih i
        · exact hih (circRight i)
      linarith [abs_ultradlifPreVoltage_sub_le hε
        (ultradlifTrajectory ε θ 0 v₀ inputs t)
        (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i]
    have hstep := eventually_abs_reset_step_le_of_lt t (Real.log_pos (by norm_num)) hc
      (hmargin t (Nat.lt_succ_self t) i) hpre
    filter_upwards [hstep] with ε hε_step
    simpa [ultradlifTrajectory_succ, ultradlifNextVoltage_def, ultradlifSpike_def,
      maxPlusDiffusionTrajectory_succ, maxPlusDiffusionNextVoltage_def] using hε_step

end Papers.arxiv_2602_11206
