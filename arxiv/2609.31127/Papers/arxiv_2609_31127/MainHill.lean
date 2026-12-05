module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.MainHillBounds

import PaperLib.Analysis.SpecialFunctions.LambertW
import PaperLib.Analysis.SpecialFunctions.LambertWBranches
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Main Hill Deviation Theorem and Large-Deviation Corollaries

Formalizes the upper and lower Hill deviation bounds (`\label{thm:upper-bounds}`,
`\label{thm:lower-bounds}`), the main Hill deviation theorem (`\label{thm:main-hill}`), and its
large-deviation and Lambert-W corollaries (`\label{cor:hill-ld}`, `\label{rem:lambert}`,
`\label{cor:rescaled-hill-ld}`) from Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart,
*Large and Moderate Deviations for Conservative Tail-Index Estimation* (`arXiv:2609.31127`),
under standard Lean axioms.

## Main declarations

* `thm_upper_bounds_upperTail`, `thm_upper_bounds_lowerTail` (`\label{thm:upper-bounds}`).
* `thm_lower_bounds_upperTail`, `thm_lower_bounds_lowerTail` (`\label{thm:lower-bounds}`).
* `thm_main_hill_upperTail`, `thm_main_hill_lowerTail`, `thm_main_hill_upperTail_of_inv_sqrt`,
  `thm_main_hill_lowerTail_of_inv_sqrt`, `thm_main_hill_upperTail_of_rpow`,
  `thm_main_hill_lowerTail_of_rpow`, `thm_main_hill_upperTail_md`,
  `thm_main_hill_lowerTail_md` (`\label{thm:main-hill}`).
* `cor_hill_ld_upperTail`, `cor_hill_ld_lowerTail` (`\label{cor:hill-ld}`),
  `rem_lambert_pos`, `rem_lambert_neg` (`\label{rem:lambert}`),
  `cor_rescaled_hill_ld` (`\label{cor:rescaled-hill-ld}`).

## Source correspondence

Corresponds to `body.tex`: L191–207 (`\label{thm:main-hill}`),
L366–429 (`\label{thm:upper-bounds}`, `\label{thm:lower-bounds}`), and L434–459
(`\label{cor:hill-ld}`, `\label{rem:lambert}`, `\label{cor:rescaled-hill-ld}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Tail Preparation and Signed Conditioning Bounds -/

private lemma ereal_neg_div_coe {x : EReal} {b : ℝ} (hb : 0 < b) :
    (-x) / (b : EReal) = -(x / (b : EReal)) := by
  have hb0 := EReal.coe_pos.mpr hb; have hbt := EReal.coe_ne_top b
  cases x with
  | bot => rw [EReal.neg_bot, EReal.top_div_of_pos_ne_top hb0 hbt,
      EReal.bot_div_of_pos_ne_top hb0 hbt, EReal.neg_bot]
  | top => rw [EReal.neg_top, EReal.bot_div_of_pos_ne_top hb0 hbt,
      EReal.top_div_of_pos_ne_top hb0 hbt, EReal.neg_top]
  | coe y => change (((-y) / b : ℝ) : EReal) = ((-(y / b) : ℝ) : EReal); rw [neg_div]

private lemma ereal_div_mul_div_coe {x : EReal} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (x / (a : EReal)) * ((a / b : ℝ) : EReal) = x / (b : EReal) := by
  have ha0 := EReal.coe_pos.mpr ha; have hb0 := EReal.coe_pos.mpr hb
  cases x with
  | bot => rw [EReal.bot_div_of_pos_ne_top ha0 (EReal.coe_ne_top _),
      EReal.bot_div_of_pos_ne_top hb0 (EReal.coe_ne_top _),
      EReal.bot_mul_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | top => rw [EReal.top_div_of_pos_ne_top ha0 (EReal.coe_ne_top _),
      EReal.top_div_of_pos_ne_top hb0 (EReal.coe_ne_top _),
      EReal.top_mul_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | coe y =>
    change (((y / a) * (a / b) : ℝ) : EReal) = ((y / b : ℝ) : EReal)
    rw [div_mul_div_cancel₀ ha.ne']

private lemma tendsto_neg_log_div_of_limsup_le_and_le_liminf {P : ℕ → ℝ≥0∞} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop)
    (hup : Filter.limsup (fun n ↦ ENNReal.log (P n) / ((lam n : ℝ) : EReal)) atTop ≤ -1)
    (hlo : (-1 : EReal) ≤
      Filter.liminf (fun n ↦ ENNReal.log (P n) / ((lam n : ℝ) : EReal)) atTop) :
    Tendsto (fun n ↦ (-ENNReal.log (P n)) / ((lam n : ℝ) : EReal))
      atTop (𝓝 (1 : EReal)) := by
  have hneg : Tendsto (fun n ↦ -(ENNReal.log (P n) / ((lam n : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
    simpa only [neg_neg] using (tendsto_of_le_liminf_of_limsup_le hlo hup).neg
  exact hneg.congr' ((hlam.eventually_gt_atTop 0).mono fun _ h ↦ (ereal_neg_div_coe h).symm)

private lemma exists_lt_one_of_limsup_coe_lt_one {ι : Type*} {l : Filter ι} {θ : ι → ℝ}
    (hlt : Filter.limsup (fun i ↦ ((θ i : ℝ) : EReal)) l < 1) :
    ∃ C < (1 : ℝ), ∀ᶠ i in l, θ i ≤ C := by
  cases h : Filter.limsup (fun i ↦ ((θ i : ℝ) : EReal)) l with
  | bot =>
    refine ⟨0, zero_lt_one, ?_⟩
    exact (Filter.eventually_lt_of_limsup_lt (by rw [h]; exact EReal.bot_lt_coe 0)).mono
      fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le
  | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe c =>
    have hc : c < 1 := by rw [h] at hlt; exact EReal.coe_lt_coe_iff.mp hlt
    refine ⟨(c + 1) / 2, by linarith, ?_⟩
    have hlt' : Filter.limsup (fun i ↦ ((θ i : ℝ) : EReal)) l <
        (((c + 1) / 2 : ℝ) : EReal) := by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    exact (Filter.eventually_lt_of_limsup_lt hlt').mono fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le

private def thetaPerturb (s₁ s₂ α : ℝ) (k : ℕ) (θ ε : ℝ) : ℝ :=
  s₁ * ((k : ℝ) / ((k : ℝ) - 1) *
    ((1 + s₁ * θ - α * Real.log (1 + s₂ * ε)) / (1 + s₂ * ε)) - 1)

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  have hhi : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlo : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos); rw [Real.log_inv] at h
    have hid : (1 + u)⁻¹ - 1 = -u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    rw [hid] at h; linarith [show -u / (1 + u) = -(u / (1 + u)) by ring]
  rw [abs_le]; constructor
  · have hdiv : -(2 * |u|) ≤ u / (1 + u) := calc
      -(2 * |u|) = -|u| / (1 / 2) := by ring
      _ ≤ -|u| / (1 + u) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) h1u
      _ ≤ u / (1 + u) := div_le_div_of_nonneg_right (neg_abs_le u) h1u_pos.le
    linarith
  · exact hhi.trans ((le_abs_self u).trans (by linarith [abs_nonneg u]))

private lemma tendsto_thetaPerturb_div {k : ℕ → ℕ} {θ ε : ℕ → ℝ} {s₁ s₂ α : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hε_div : Tendsto (fun n ↦ ε n / θ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ thetaPerturb s₁ s₂ α (k n) (θ n) (ε n) / θ n) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := hθ_bdd
  have hk2 : ∀ᶠ n in atTop, 2 ≤ k n := hk.eventually_le 2
  have hkR : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1
  have hkm1R : Tendsto (fun n ↦ (k n : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using hkR.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / ((k n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 + ((k n : ℝ) - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hkm1R)
    rw [add_zero] at h1; refine h1.congr' (hk2.mono fun n hn ↦ ?_)
    have hm : (k n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k n ≠ 1))
    field_simp [hm]; ring
  have h1u : Tendsto (fun n ↦ 1 + s₂ * ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hε_zero)
  have hθ_over_ksq : Tendsto (fun n ↦ θ n / ((k n : ℝ) * (θ n) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := max C 1).div_atTop hθ_sqrt)
    · filter_upwards [hk2, hθ_pos] with n _ hθn; positivity
    · filter_upwards [hk2, hθ_pos, hC] with n _ _ hnC
      exact div_le_div_of_nonneg_right (hnC.trans (le_max_left _ _)) (by positivity)
  have hinv_km1θ : Tendsto (fun n ↦ ((k n : ℝ) - 1)⁻¹ / θ n) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (k n : ℝ) / ((k n : ℝ) - 1) * (θ n / ((k n : ℝ) * (θ n) ^ 2)))
        atTop (𝓝 (1 * 0)) := hk_ratio.mul hθ_over_ksq
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hk2, hθ_pos] with n hn hθn
    have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm : (k n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k n ≠ 1))
    field_simp [hk0, hm, hθn.ne']
  have hlog_div : Tendsto (fun n ↦ Real.log (1 + s₂ * ε n) / θ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hε_div)
    filter_upwards [hθ_pos, hε_nn,
      hε_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hθn hεn hball
    rw [Real.dist_eq, sub_zero] at hball
    have hs₂_abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
    have habs_u : |s₂ * ε n| ≤ 1 / 2 := by rw [abs_mul, hs₂_abs, one_mul]; exact hball.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hθn]
    calc |Real.log (1 + s₂ * ε n)| / θ n ≤ (2 * |s₂ * ε n|) / θ n :=
          div_le_div_of_nonneg_right (abs_log_one_add_le habs_u) hθn.le
      _ = 2 * (ε n / θ n) := by rw [abs_mul, hs₂_abs, one_mul, abs_of_nonneg hεn, mul_div_assoc]
  have hmain : Tendsto (fun n ↦
      ((k n : ℝ) / ((k n : ℝ) - 1)) / (1 + s₂ * ε n) +
        s₁ / (1 + s₂ * ε n) * ((((k n : ℝ) - 1)⁻¹ / θ n) - s₂ * (ε n / θ n) -
          ((k n : ℝ) / ((k n : ℝ) - 1)) * α * (Real.log (1 + s₂ * ε n) / θ n)))
      atTop (𝓝 1) := by
    have hterm1 : Tendsto (fun n ↦ ((k n : ℝ) / ((k n : ℝ) - 1)) / (1 + s₂ * ε n))
        atTop (𝓝 1) := by
      have h := hk_ratio.div h1u one_ne_zero; rw [div_one] at h; exact h
    have hcoef : Tendsto (fun n ↦ s₁ / (1 + s₂ * ε n)) atTop (𝓝 s₁) := by
      have h := (tendsto_const_nhds (x := s₁)).div h1u one_ne_zero; rw [div_one] at h; exact h
    have hbracket : Tendsto (fun n ↦ (((k n : ℝ) - 1)⁻¹ / θ n) - s₂ * (ε n / θ n) -
        ((k n : ℝ) / ((k n : ℝ) - 1)) * α * (Real.log (1 + s₂ * ε n) / θ n))
        atTop (𝓝 0) := by
      simpa using (hinv_km1θ.sub (tendsto_const_nhds.mul hε_div)).sub
        ((hk_ratio.mul tendsto_const_nhds).mul hlog_div)
    simpa using hterm1.add (hcoef.mul hbracket)
  refine hmain.congr' ?_
  filter_upwards [hk2, hθ_pos, hε_nn,
    hε_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hθn hεn hε_lt
  have hm_ne : (k n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k n ≠ 1))
  have h1u_ne : 1 + s₂ * ε n ≠ 0 := by rcases hs₂ with rfl | rfl <;> linarith
  have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  dsimp only [thetaPerturb]
  calc ((k n : ℝ) / ((k n : ℝ) - 1)) / (1 + s₂ * ε n) +
      s₁ / (1 + s₂ * ε n) * ((((k n : ℝ) - 1)⁻¹ / θ n) - s₂ * (ε n / θ n) -
        ((k n : ℝ) / ((k n : ℝ) - 1)) * α * (Real.log (1 + s₂ * ε n) / θ n))
      = (s₁ * s₁) * (((k n : ℝ) / ((k n : ℝ) - 1)) / (1 + s₂ * ε n)) +
          s₁ / (1 + s₂ * ε n) * ((((k n : ℝ) - 1)⁻¹ / θ n) - s₂ * (ε n / θ n) -
            ((k n : ℝ) / ((k n : ℝ) - 1)) * α * (Real.log (1 + s₂ * ε n) / θ n)) := by
        rw [hs₁_sq, one_mul]
    _ = s₁ * ((k n : ℝ) / ((k n : ℝ) - 1) *
          ((1 + s₁ * θ n - α * Real.log (1 + s₂ * ε n)) / (1 + s₂ * ε n)) - 1) / θ n := by
        field_simp [hm_ne, h1u_ne, hθn.ne']; ring

private lemma cond_renyiPrefix_eq_gammaMeasure (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) (b : ℝ)
    (hG_pos : (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | b ≤ renyiOrderDec n δ k} ≠ 0)
    {T : Set ℝ} (hT : MeasurableSet T) :
    cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | b ≤ renyiOrderDec n δ k}
        ((fun δ : Fin n → ℝ ↦
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j) ⁻¹' T) =
      gammaMeasure ((k - 1 : ℕ) : ℝ) 1 T := by
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Sfn : (Fin n → ℝ) → ℝ := fun δ ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j
  let G : Set (Fin n → ℝ) := {δ | b ≤ renyiOrderDec n δ k}
  have hG_meas : MeasurableSet G :=
    measurableSet_le measurable_const (measurable_renyiOrderDec n k)
  have hind := (indepFun_sum_renyiPrefix_renyiOrderDec n k hk.le hkn).symm
  have hinter : μE (G ∩ Sfn ⁻¹' T) = μE G * μE (Sfn ⁻¹' T) :=
    hind.measure_inter_preimage_eq_mul (Set.Ici b) T measurableSet_Ici hT
  have hcond_eq : cond μE G (Sfn ⁻¹' T) = μE (Sfn ⁻¹' T) := by
    rw [cond_apply hG_meas, hinter, ENNReal.inv_mul_cancel_left hG_pos (measure_ne_top μE G)]
  have hSfn_meas : Measurable Sfn := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hgam : μE (Sfn ⁻¹' T) = gammaMeasure ((k - 1 : ℕ) : ℝ) 1 T := by
    rw [← (hasLaw_sum_renyiPrefix_gammaMeasure n k hk hkn).map_eq, Measure.map_apply hSfn_meas hT]
  exact hcond_eq.trans hgam

private lemma ereal_div_coe_le_coe_div {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : x ≤ (a : EReal)) :
    x / (b : EReal) ≤ ((a / b : ℝ) : EReal) := by
  cases x with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact bot_le
  | top => exact absurd hx (by simp)
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

private lemma ereal_coe_div_le_div_coe {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : (a : EReal) ≤ x) :
    ((a / b : ℝ) : EReal) ≤ x / (b : EReal) := by
  cases x with
  | bot => exact absurd hx (by simp)
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact le_top
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

private lemma exists_etaEff_for_signed_bounds {U : ℝ → ℝ} {α s₁ C : ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₁C : -s₁ * C < 1) (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hC : ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    let lam := fun n : ℕ ↦ (k n : ℝ) * rateFun (-s₁ * θ n)
    Tendsto lam atTop atTop ∧
      ∃ ηeff : ℕ → ℝ, (∀ n, 1 < ηeff n) ∧ (∃ M : ℝ, ∀ n, ηeff n ≤ M) ∧
        Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (ηeff n * (k n : ℝ))) / θ n)
          atTop (𝓝 0) ∧
        (1 : EReal) < Filter.liminf (fun n ↦
          (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
            {e : Fin n → ℝ | decOrderStatFin e (k n) <
              Real.log ((n : ℝ) / (k n : ℝ)) - Real.log (ηeff n)})) /
            ((lam n : ℝ) : EReal)) atTop := by
  obtain ⟨_, hθ₀, hC₀⟩ := (hθ_pos.and hC).exists
  have hC_pos : 0 < C := hθ₀.trans_le hC₀
  have hlam : Tendsto (fun n ↦ (k n : ℝ) * rateFun (-s₁ * θ n)) atTop atTop := by
    rcases hs₁ with rfl | rfl
    · refine Filter.tendsto_atTop_mono' _ ?_
        (hθ_sqrt.atTop_div_const (by positivity : 0 < 2 * (1 + C)))
      filter_upwards [hθ_pos, hC] with n hθn hnC
      have hle : (θ n) ^ 2 / (2 * (1 + C)) ≤ rateFun (-θ n) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
          (rateFun_neg_ge_div_of_nonneg hθn.le)
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (k n))
    · refine Filter.tendsto_atTop_mono' _ ?_ (hθ_sqrt.atTop_div_const two_pos)
      filter_upwards [hθ_pos, hC] with n hθn hnC
      have hrf := rateFun_sq_div_two_le hθn.le (hnC.trans_lt (by linarith))
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hrf (Nat.cast_nonneg (k n))
  have hlam_le : ∃ B : ℝ, ∀ᶠ n in atTop, (k n : ℝ) * rateFun (-s₁ * θ n) ≤ B * (k n : ℝ) := by
    refine ⟨rateFun (-s₁ * C), ?_⟩
    filter_upwards [hθ_pos, hC] with n hθn hnC
    have hrf : rateFun (-s₁ * θ n) ≤ rateFun (-s₁ * C) := by
      rcases hs₁ with rfl | rfl
      · simpa using rateFun_neg_strictMonoOn_Ici.monotoneOn hθn.le hC_pos.le hnC
      · simpa using rateFun_strictMonoOn_Ico.monotoneOn
          ⟨hθn.le, hnC.trans_lt (by linarith)⟩ ⟨hC_pos.le, by linarith⟩ hnC
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hrf (Nat.cast_nonneg (k n))
  obtain ⟨η, hη1, hη_lim⟩ := hη
  have hL : 0 < η - 1 - Real.log η := by
    linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hη1) hη1.ne']
  have hcont0 : Tendsto rateFun (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [rateFun_zero] using
      (continuousOn_rateFun.continuousAt (Iio_mem_nhds zero_lt_one)).tendsto.mono_left
        nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ_rf⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one)
      (hcont0.eventually (Iio_mem_nhds (half_pos hL))))
  have hδ_lt : rateFun δ < (η - 1 - Real.log η) / 2 := hδ_rf
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * rateFun (-s₁ * θ n)
  let lam_cap : ℕ → ℝ := fun n ↦ min (lam n) ((k n : ℝ) * rateFun δ)
  have hrf_δ : 0 < rateFun δ := rateFun_pos_of_ne_zero hδ1 hδ0.ne'
  have hk_rf : Tendsto (fun n ↦ (k n : ℝ) * rateFun δ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1).atTop_mul_const hrf_δ
  have hlam_cap : Tendsto lam_cap atTop atTop := tendsto_atTop.mpr fun b ↦
    ((hlam.eventually_ge_atTop b).and (hk_rf.eventually_ge_atTop b)).mono fun _ ⟨h1, h2⟩ ↦
      le_min h1 h2
  have hGc_η := intermediate_exp_orderStat_ld_of_eventually_le hk
    (hlam_cap.eventually_gt_atTop 0) hη1 (by linarith)
    ((hk.eventually_le 1).mono fun n hk1 ↦ (div_le_iff₀ (Nat.cast_pos.mpr hk1)).mpr
      (by rw [mul_comm]; exact min_le_right _ _))
  obtain ⟨η', hη'1, hGc_η'⟩ :=
    exists_eta_intermediate_exp_orderStat_ld hk (hlam.eventually_gt_atTop 0) hlam_le
  let ηeff : ℕ → ℝ := fun n ↦ if θ n ≤ δ then η else η'
  refine ⟨hlam, ηeff, fun n ↦ by dsimp only [ηeff]; split_ifs <;> assumption,
    ⟨max η η', fun n ↦ by dsimp only [ηeff]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]⟩,
    ?_, ?_⟩
  · have hpot :=
      (potterSet_nonempty_and_tendsto_potterRate hα hU.monotoneOn hU.isRegularlyVarying).2
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (η' * (k n : ℝ))) atTop atTop :=
      (hk.tendsto_div_atTop.atTop_div_const (zero_lt_one.trans hη'1)).congr fun _ ↦ by
        rw [div_div, mul_comm]
    have hg2 : Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η' * (k n : ℝ))) / δ)
        atTop (𝓝 0) := by
      simpa using (hpot.comp hdiv).div_const δ
    refine squeeze_zero' (hθ_pos.mono fun n hn ↦ div_nonneg (potterRate_nonneg _ _ _) hn.le) ?_
      (by simpa using hη_lim.add hg2)
    filter_upwards [hθ_pos] with n hθn; dsimp only [ηeff]; split_ifs with hle
    · exact le_add_of_nonneg_right (div_nonneg (potterRate_nonneg _ _ _) hδ0.le)
    · exact (div_le_div_of_nonneg_left (potterRate_nonneg _ _ _) hδ0
        (le_of_not_ge hle)).trans (le_add_of_nonneg_left (div_nonneg (potterRate_nonneg _ _ _)
          hθn.le))
  · have hx : ∀ L : EReal, (1 : EReal) < L → ∃ r : ℝ, 1 < r ∧ (r : EReal) < L := fun L hL ↦ by
      cases L with
      | bot => exact absurd hL (by simp)
      | top => exact ⟨2, by norm_num, EReal.coe_lt_top 2⟩
      | coe c =>
        have hc := EReal.coe_lt_coe_iff.mp hL
        exact ⟨(1 + c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨r₁, hr₁, hr₁L⟩ := hx _ hGc_η; obtain ⟨r₂, hr₂, hr₂L⟩ := hx _ hGc_η'
    let r : ℝ := min r₁ r₂
    have hr1 : (1 : ℝ) < r := lt_min hr₁ hr₂
    have hcap_eq : ∀ᶠ n in atTop, θ n ≤ δ → lam_cap n = lam n := hθ_pos.mono fun n hθn hnδ ↦
      min_eq_left (mul_le_mul_of_nonneg_left (by
        rcases hs₁ with rfl | rfl
        · simpa using (rateFun_neg_le_self hθn.le (hnδ.trans_lt hδ1)).trans
            (rateFun_strictMonoOn_Ico.monotoneOn ⟨hθn.le, hnδ.trans_lt hδ1⟩ ⟨hδ0.le, hδ1⟩ hnδ)
        · simpa using rateFun_strictMonoOn_Ico.monotoneOn
            ⟨hθn.le, hnδ.trans_lt hδ1⟩ ⟨hδ0.le, hδ1⟩ hnδ) (Nat.cast_nonneg _))
    refine (EReal.coe_lt_coe_iff.mpr hr1).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [Filter.eventually_lt_of_lt_liminf
        ((EReal.coe_le_coe_iff.mpr (min_le_left r₁ r₂)).trans_lt hr₁L),
      Filter.eventually_lt_of_lt_liminf
        ((EReal.coe_le_coe_iff.mpr (min_le_right r₁ r₂)).trans_lt hr₂L), hcap_eq] with
      n h1 h2 hcap
    by_cases hnδ : θ n ≤ δ
    · have heq : ηeff n = η := ite_eq_left_iff.mpr fun h ↦ absurd hnδ h
      rw [heq]; change (r : EReal) ≤ (-ENNReal.log _) / ((lam n : ℝ) : EReal)
      rw [← hcap hnδ]; exact h1.le
    · have heq : ηeff n = η' := ite_eq_right_iff.mpr fun h ↦ absurd h hnδ
      rw [heq]; exact h2.le

private lemma hill_spacing_signed_ineq {U : ℝ → ℝ} {α b : ℝ} {n k : ℕ} {δ : Fin n → ℝ}
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hα : 0 < α) (hk : 1 < k)
    (hb : 0 < b) (hUpos : ∀ t > (1 : ℝ), 0 < U t)
    (hne : (potterSet U α (Real.exp b)).Nonempty) (hε1 : potterRate U α (Real.exp b) < 1)
    (hδ_nn : ∀ j : Fin n, 0 ≤ δ j) (hEk : b ≤ renyiOrderDec n δ k) (θ : ℝ) :
    let ε := potterRate U α (Real.exp b)
    let S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j
    let θ' := thetaPerturb s₁ s₂ α k θ ε
    (s₁ = s₂ → θ < s₁ * (α * renyiHillStat U n k δ - 1) →
      θ' < s₁ * (S / ((k - 1 : ℕ) : ℝ) - 1)) ∧
    (s₁ = -s₂ → θ' < s₁ * (S / ((k - 1 : ℕ) : ℝ) - 1) →
      θ < s₁ * (α * renyiHillStat U n k δ - 1)) := by
  intro ε S θ'
  have hbd := lem_hill_bound hα (by omega) hb hUpos hne hε1 hδ_nn hEk; dsimp only at hbd
  have hε_nn : 0 ≤ ε := potterRate_nonneg U α (Real.exp b)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.le, Nat.cast_one]
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith
  have hu_pos : 0 < 1 + s₂ * ε := by rcases hs₂ with rfl | rfl <;> linarith
  have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hdiff : s₁ * (S / ((k : ℝ) - 1) - 1) - θ' =
      ((k : ℝ) / ((k : ℝ) - 1) / (1 + s₂ * ε)) *
        (s₁ * (α * Real.log (1 + s₂ * ε) + (1 + s₂ * ε) * (S / (k : ℝ))) - (s₁ + θ)) := by
    dsimp only [θ', thetaPerturb]
    calc s₁ * (S / ((k : ℝ) - 1) - 1) - s₁ * ((k : ℝ) / ((k : ℝ) - 1) *
          ((1 + s₁ * θ - α * Real.log (1 + s₂ * ε)) / (1 + s₂ * ε)) - 1)
        = s₁ * (S / ((k : ℝ) - 1) - (k : ℝ) / ((k : ℝ) - 1) *
            ((1 + s₁ * θ - α * Real.log (1 + s₂ * ε)) / (1 + s₂ * ε))) := by ring
      _ = ((k : ℝ) / ((k : ℝ) - 1) / (1 + s₂ * ε)) *
            (s₁ * (α * Real.log (1 + s₂ * ε) + (1 + s₂ * ε) * (S / (k : ℝ))) -
              (s₁ * 1 + (s₁ * s₁) * θ)) := by
          field_simp [hk_pos.ne', hkm1_pos.ne', hu_pos.ne']; ring
      _ = _ := by rw [hs₁_sq, mul_one, one_mul]
  have hpos_fac : 0 < (k : ℝ) / ((k : ℝ) - 1) / (1 + s₂ * ε) := by positivity
  have hdiff_R : s₁ * (α * renyiHillStat U n k δ - 1) - θ =
      s₁ * (α * renyiHillStat U n k δ) - (s₁ + θ) := by ring
  rw [hkm1_eq]; constructor
  · intro hs12 h1
    have hR : s₁ * (α * renyiHillStat U n k δ) ≤
        s₁ * (α * Real.log (1 + s₂ * ε) + (1 + s₂ * ε) * (S / (k : ℝ))) := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · simpa using hbd.2
      · norm_num at hs12
      · norm_num at hs12
      · simpa [neg_mul, one_mul, sub_eq_add_neg] using neg_le_neg hbd.1
    have hpos : 0 < s₁ * (α * Real.log (1 + s₂ * ε) + (1 + s₂ * ε) * (S / (k : ℝ))) - (s₁ + θ) := by
      linarith
    have := mul_pos hpos_fac hpos; linarith
  · intro hs12 h1
    have hR : s₁ * (α * Real.log (1 + s₂ * ε) + (1 + s₂ * ε) * (S / (k : ℝ))) ≤
        s₁ * (α * renyiHillStat U n k δ) := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · norm_num at hs12
      · simpa [sub_eq_add_neg] using hbd.1
      · simpa [neg_mul, one_mul] using neg_le_neg hbd.2
      · norm_num at hs12
    have hpos : 0 < s₁ * (α * Real.log (1 + s₂ * ε) + (1 + s₂ * ε) * (S / (k : ℝ))) - (s₁ + θ) :=
      (mul_pos_iff_of_pos_left hpos_fac).mp (by linarith)
    linarith

private lemma hill_signed_cond_prep {U : ℝ → ℝ} {α s₁ s₂ C : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hs₁C : -s₁ * C < 1) (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hC : ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    let lam := fun n : ℕ ↦ (k n : ℝ) * rateFun (-s₁ * θ n)
    ∃ (b : ℕ → ℝ) (θ' : ℕ → ℝ),
      Tendsto lam atTop atTop ∧
      Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ) * rateFun (-s₁ * θ' n) / lam n) atTop (𝓝 1) ∧
      (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | b n ≤ renyiOrderDec n δ (k n)}ᶜ)) / ((lam n : ℝ) : EReal)) atTop ∧
      (∀ᶠ n in atTop, 0 < θ' n) ∧
      (∃ C' : ℝ, -s₁ * C' < 1 ∧ ∀ᶠ n in atTop, θ' n ≤ C') ∧
      Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ) * (θ' n) ^ 2) atTop atTop ∧
      (∀ᶠ n in atTop,
        let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
        let G : Set (Fin n → ℝ) := {δ | b n ≤ renyiOrderDec n δ (k n)}
        let A : Set (Fin n → ℝ) :=
          {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}
        let T : Set ℝ := {y | θ' n < s₁ * (y / ((k n - 1 : ℕ) : ℝ) - 1)}
        let Sfn : (Fin n → ℝ) → ℝ :=
          fun δ ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j
        (Measure.pi fun _ : Fin n ↦ rvLaw U) {x | θ n < s₁ * (α * hillStatFin (k n) x - 1)} =
          μE A ∧
        cond μE G (Sfn ⁻¹' T) = gammaMeasure ((k n - 1 : ℕ) : ℝ) 1 T ∧
        (s₁ = s₂ → cond μE G A ≤ cond μE G (Sfn ⁻¹' T)) ∧
        (s₁ = -s₂ → cond μE G (Sfn ⁻¹' T) ≤ cond μE G A)) := by
  obtain ⟨hlam, ηeff, hη_gt1, ⟨M, hη_le⟩, hε_div0, hGc_ord⟩ :=
    exists_etaEff_for_signed_bounds hs₁ hs₁C hα hU hk hθ_pos hC hθ_sqrt hη
  have hM_pos : 0 < M := (zero_lt_one.trans (hη_gt1 0)).trans_le (hη_le 0)
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / (ηeff n * (k n : ℝ))) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ (hk.tendsto_div_atTop.atTop_div_const hM_pos)
    filter_upwards [eventually_gt_atTop 0, hk.eventually_le 1] with n hn0 hk1
    have h1 : (n : ℝ) / (M * (k n : ℝ)) = (n : ℝ) / (k n : ℝ) / M := by rw [div_div, mul_comm]
    rw [← h1]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      (mul_pos (zero_lt_one.trans (hη_gt1 n)) (Nat.cast_pos.mpr hk1))
      (mul_le_mul_of_nonneg_right (hη_le n) (Nat.cast_nonneg _))
  obtain ⟨hne_top, hpot_top⟩ :=
    potterSet_nonempty_and_tendsto_potterRate hα hU.monotoneOn hU.isRegularlyVarying
  let b : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) / (k n : ℝ)) - Real.log (ηeff n)
  let ε : ℕ → ℝ := fun n ↦ potterRate (tailRestrict U) α (Real.exp (b n))
  let θ' : ℕ → ℝ := fun n ↦ thetaPerturb s₁ s₂ α (k n) (θ n) (ε n)
  have hexp_b : ∀ᶠ n in atTop, Real.exp (b n) = (n : ℝ) / (ηeff n * (k n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0, hk.eventually_le 1] with n hn0 hk1
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hηR : 0 < ηeff n := zero_lt_one.trans (hη_gt1 n)
    dsimp only [b]; rw [Real.exp_sub, Real.exp_log (div_pos hnR hkR), Real.exp_log hηR]
    field_simp [hnR.ne', hkR.ne', hηR.ne']
  have hε_eq : ∀ᶠ n in atTop, ε n = potterRate U α ((n : ℝ) / (ηeff n * (k n : ℝ))) := by
    filter_upwards [hexp_b, hdiv_atTop.eventually (eventually_gt_atTop 1)] with n heqb hgt1
    dsimp only [ε]; rw [heqb, potterRate_tailRestrict_eq hgt1]
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    (hpot_top.comp hdiv_atTop).congr' (hε_eq.mono fun _ h ↦ h.symm)
  have hε_div : Tendsto (fun n ↦ ε n / θ n) atTop (𝓝 0) :=
    hε_div0.congr' (hε_eq.mono fun n h ↦ by dsimp only; rw [h])
  have hratio : Tendsto (fun n ↦ θ' n / θ n) atTop (𝓝 1) :=
    tendsto_thetaPerturb_div hs₁ hs₂ hk hθ_pos ⟨C, hC⟩ hθ_sqrt
      (Eventually.of_forall fun _ ↦ potterRate_nonneg _ _ _) hε_zero hε_div
  have hθ'_pos : ∀ᶠ n in atTop, 0 < θ' n := by
    filter_upwards [hθ_pos, hratio.eventually (Ioi_mem_nhds zero_lt_one)] with n hθn hr
    have := mul_pos hr hθn; rwa [div_mul_cancel₀ _ hθn.ne'] at this
  have hkm1_ratio : Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ) / (k n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1))
    rw [sub_zero] at hinv
    refine hinv.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
    dsimp only
    rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp [(Nat.cast_pos.mpr hk1).ne']
  have hlam'_ratio : Tendsto (fun n ↦
      ((k n - 1 : ℕ) : ℝ) * rateFun (-s₁ * θ' n) / ((k n : ℝ) * rateFun (-s₁ * θ n)))
      atTop (𝓝 1) := by
    have hrf := tendsto_rateFun_signed_div_of_bounded (s := -s₁)
      (by rcases hs₁ with rfl | rfl <;> simp) hs₁C hθ_pos hC hratio
    simpa only [mul_one] using (hkm1_ratio.mul hrf).congr'
      ((hk.eventually_le 1).mono fun n _ ↦ by ring)
  have hkm1_sq : Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ) * (θ' n) ^ 2) atTop atTop := by
    have hpre : Tendsto (fun n ↦ ((k n - 1 : ℕ) : ℝ) / (k n : ℝ) * (θ' n / θ n) ^ 2) atTop (𝓝 1) :=
      by simpa using hkm1_ratio.mul (hratio.pow 2)
    refine (hpre.pos_mul_atTop zero_lt_one hθ_sqrt).congr' ?_
    filter_upwards [hk.eventually_le 1, hθ_pos] with n hk1 hθn
    field_simp [(Nat.cast_pos.mpr hk1).ne', hθn.ne']
  have hGc_renyi : (1 : EReal) < Filter.liminf (fun n ↦
      (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | b n ≤ renyiOrderDec n δ (k n)}ᶜ)) /
        (((k n : ℝ) * rateFun (-s₁ * θ n) : ℝ) : EReal)) atTop := by
    refine hGc_ord.trans_eq (Filter.liminf_congr ?_)
    filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
    have hcompl : {δ : Fin n → ℝ | b n ≤ renyiOrderDec n δ (k n)}ᶜ =
        {δ : Fin n → ℝ | renyiOrderDec n δ (k n) < b n} := by
      ext δ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl, expMeasure_renyiOrderDec_lt_eq n (k n) hk1 hkn.le (b n)]
  have hG_one : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      {δ : Fin n → ℝ | b n ≤ renyiOrderDec n δ (k n)}) atTop (𝓝 1) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    exact (tendsto_measure_one_of_compl_ld
      (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
      hlam hGc_renyi).1
  refine ⟨b, θ', hlam, hlam'_ratio, hGc_renyi, hθ'_pos, ?_, hkm1_sq, ?_⟩
  · obtain ⟨_, hθ₀, hC₀⟩ := (hθ_pos.and hC).exists
    have hCpos : 0 < C := hθ₀.trans_le hC₀
    let C' : ℝ := if s₁ = -1 then (C + 1) / 2 else 2 * C
    have hCC' : C < C' := by
      rcases hs₁ with rfl | rfl <;> [norm_num [C']; norm_num [C']] <;> linarith
    have hsC' : -s₁ * C' < 1 := by
      rcases hs₁ with rfl | rfl <;> [norm_num [C']; norm_num [C']] <;> linarith
    refine ⟨C', hsC', ?_⟩
    have hlt_r : 1 < C' / C := (one_lt_div hCpos).mpr hCC'
    filter_upwards [hθ_pos, hC, hratio.eventually (Iio_mem_nhds hlt_r)] with n hθn hnC hrt
    have heq : θ' n = (θ' n / θ n) * θ n := (div_mul_cancel₀ _ hθn.ne').symm
    rw [heq]; calc (θ' n / θ n) * θ n ≤ (C' / C) * C :=
          mul_le_mul hrt.le hnC hθn.le (by positivity)
      _ = C' := div_mul_cancel₀ _ hCpos.ne'
  · filter_upwards [hk.eventually_le 2, hk.eventually_lt, hexp_b,
      hdiv_atTop.eventually (eventually_gt_atTop 1), hdiv_atTop.eventually hne_top,
      hε_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hG_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with
      n hk2 hkn heqb hgt1 hne1 hε_lt hG_pos
    let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let G : Set (Fin n → ℝ) := {δ | b n ≤ renyiOrderDec n δ (k n)}
    let A : Set (Fin n → ℝ) :=
      {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}
    let T : Set ℝ := {y | θ' n < s₁ * (y / ((k n - 1 : ℕ) : ℝ) - 1)}
    let Sfn : (Fin n → ℝ) → ℝ :=
      fun δ ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j
    have hG_meas : MeasurableSet G :=
      measurableSet_le measurable_const (measurable_renyiOrderDec n (k n))
    have hS_meas : MeasurableSet {t : ℝ | θ n < s₁ * (α * t - 1)} :=
      measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_const.mul measurable_id).sub measurable_const))
    have hT_meas : MeasurableSet T :=
      measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_id.div_const _).sub measurable_const))
    have hb_pos : 0 < b n := Real.one_lt_exp_iff.mp (heqb ▸ hgt1)
    have htr_pos : ∀ t > (1 : ℝ), 0 < tailRestrict U t := fun t ht ↦ by
      rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]; exact hU.pos ht
    have hne_tr : (potterSet (tailRestrict U) α (Real.exp (b n))).Nonempty := by
      rwa [potterSet_tailRestrict_eq (heqb ▸ hgt1), heqb]
    have hε1 : potterRate (tailRestrict U) α (Real.exp (b n)) < 1 := hε_lt.trans (by norm_num)
    have hnull : μE {δ : Fin n → ℝ | ∀ j : Fin n, 0 ≤ δ j}ᶜ = 0 :=
      ae_iff.mp (ae_all_iff.mpr fun j ↦
        ((Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)).mono
          fun _ h ↦ h.le)
    refine ⟨prob_rvLaw_hillStatFin_eq_renyi hU.monotoneOn (by omega) hkn.le hS_meas,
      cond_renyiPrefix_eq_gammaMeasure n (k n) hk2 hkn.le (b n) hG_pos.ne' hT_meas, ?_, ?_⟩
    · intro hs12; rw [cond_apply hG_meas, cond_apply hG_meas]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsub : G ∩ A ⊆ (G ∩ Sfn ⁻¹' T) ∪ {δ : Fin n → ℝ | ∀ j : Fin n, 0 ≤ δ j}ᶜ :=
        fun δ ⟨hδG, hδA⟩ ↦ (em (∀ j, 0 ≤ δ j)).elim (fun hnn ↦ Or.inl ⟨hδG,
          (hill_spacing_signed_ineq hs₁ hs₂ hα hk2 hb_pos htr_pos hne_tr hε1 hnn hδG (θ n)).1
            hs12 hδA⟩) Or.inr
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
    · intro hs12; rw [cond_apply hG_meas, cond_apply hG_meas]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsub : G ∩ Sfn ⁻¹' T ⊆ (G ∩ A) ∪ {δ : Fin n → ℝ | ∀ j : Fin n, 0 ≤ δ j}ᶜ :=
        fun δ ⟨hδG, hδT⟩ ↦ (em (∀ j, 0 ≤ δ j)).elim (fun hnn ↦ Or.inl ⟨hδG,
          (hill_spacing_signed_ineq hs₁ hs₂ hα hk2 hb_pos htr_pos hne_tr hε1 hnn hδG (θ n)).2
            hs12 hδT⟩) Or.inr
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

private lemma upper_bounds_signed {U : ℝ → ℝ} {α s₁ C : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₁C : -s₁ * C < 1) (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hC : ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | θ n < s₁ * (α * hillStatFin (k n) x - 1)}) /
        (((k n : ℝ) * rateFun (-s₁ * θ n) : ℝ) : EReal)) atTop ≤ -1 := by
  obtain ⟨b, θ', hlam, hlam'_ratio, hGc, hθ'_pos, ⟨C', hs₁C', hC'⟩, _, hprep⟩ :=
    hill_signed_cond_prep hs₁ hs₁ hs₁C hα hU hk hθ_pos hC hθ_sqrt hη
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * rateFun (-s₁ * θ n)
  let lam' : ℕ → ℝ := fun n ↦ ((k n - 1 : ℕ) : ℝ) * rateFun (-s₁ * θ' n)
  let μE : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hθ'_ub : ∀ᶠ n in atTop, -s₁ * θ' n < 1 := by
    rcases hs₁ with rfl | rfl
    · exact hθ'_pos.mono fun _ h ↦ by linarith
    · exact hC'.mono fun _ h ↦ by linarith
  have hcond_le : Filter.limsup (fun n ↦ ENNReal.log (cond (μE n)
      {δ | b n ≤ renyiOrderDec n δ (k n)}
      {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}) /
      ((lam n : ℝ) : EReal)) atTop ≤ -1 := by
    have hreal : ∀ x : ℝ, -1 < x → ∀ᶠ n in atTop, ENNReal.log (cond (μE n)
        {δ | b n ≤ renyiOrderDec n δ (k n)}
        {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}) /
        ((lam n : ℝ) : EReal) < (x : EReal) := fun x hx ↦ by
      filter_upwards [hk.eventually_le 2, hlam.eventually_gt_atTop 0, hθ'_pos, hθ'_ub,
        hlam'_ratio.eventually (Ioi_mem_nhds (show -x < 1 by linarith)), hprep] with
        n hk2 hlam_n hθ'n hθ'ub hrat ⟨_, hcond_gam, hcond_sub, _⟩
      have hm1 : 1 ≤ k n - 1 := by omega
      have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
      have hgam_le : (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
          {y | θ' n < s₁ * (y / ((k n - 1 : ℕ) : ℝ) - 1)} ≤ Real.exp (-lam' n) := by
        rcases hs₁ with rfl | rfl
        · have hset : {y : ℝ | θ' n < 1 * (y / ((k n - 1 : ℕ) : ℝ) - 1)} =
              {y | ((k n - 1 : ℕ) : ℝ) * (1 + θ' n) < y} := by
            ext y; simp only [Set.mem_ofPred_eq, one_mul, lt_sub_iff_add_lt, lt_div_iff₀ hm_pos,
              add_comm, mul_comm]
          rw [hset]; dsimp only [lam']; rw [show (-1 : ℝ) * θ' n = -θ' n by ring]
          simpa only [neg_mul] using gammaMeasure_real_gt_le hm1 hθ'n.le
        · have hset : {y : ℝ | θ' n < (-1) * (y / ((k n - 1 : ℕ) : ℝ) - 1)} =
              {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - θ' n)} := by
            ext y; simp only [Set.mem_ofPred_eq]
            constructor
            · intro h
              have h1 : y / ((k n - 1 : ℕ) : ℝ) < 1 - θ' n := by linarith
              have h2 := (div_lt_iff₀ hm_pos).mp h1
              linarith
            · intro h
              have h1 : y / ((k n - 1 : ℕ) : ℝ) < 1 - θ' n :=
                (div_lt_iff₀ hm_pos).mpr (by linarith)
              linarith
          rw [hset]; dsimp only [lam']; rw [show -(-1 : ℝ) * θ' n = θ' n by ring]
          simpa only [neg_mul] using gammaMeasure_real_lt_le hm1 hθ'n.le (by linarith)
      let _ : IsProbabilityMeasure (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1) :=
        isProbabilityMeasure_gammaMeasure hm_pos one_pos
      have hcond_enn : cond (μE n) {δ | b n ≤ renyiOrderDec n δ (k n)}
          {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)} ≤
          ENNReal.ofReal (Real.exp (-lam' n)) := by
        calc _ ≤ _ := hcond_sub rfl
          _ = gammaMeasure ((k n - 1 : ℕ) : ℝ) 1 _ := hcond_gam
          _ = ENNReal.ofReal ((gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real _) :=
              (ofReal_measureReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal (Real.exp (-lam' n)) := ENNReal.ofReal_le_ofReal hgam_le
      have hlog : ENNReal.log (cond (μE n) {δ | b n ≤ renyiOrderDec n δ (k n)}
          {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}) ≤
          ((-lam' n : ℝ) : EReal) :=
        (ENNReal.log_monotone hcond_enn).trans_eq (by
          rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp])
      exact (ereal_div_coe_le_coe_div hlam_n hlog).trans_lt
        (EReal.coe_lt_coe_iff.mpr (by rw [neg_div]; linarith))
    rw [Filter.limsup_le_iff]; intro b₀ hb₀; cases b₀ with
    | bot => exact absurd hb₀ (by simp)
    | top => exact (hreal 0 (by norm_num)).mono fun _ h ↦ h.trans (EReal.coe_lt_top _)
    | coe x => exact hreal x (EReal.coe_lt_coe_iff.mp hb₀)
  have hmain := limsup_log_div_le_neg_one_of_cond
    (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
    hlam hGc hcond_le
  exact (Filter.limsup_congr (hprep.mono fun n h ↦ by simp only [h.1])).trans_le hmain

private lemma lower_bounds_signed {U : ℝ → ℝ} {α s₁ C : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₁C : -s₁ * C < 1) (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hC : ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    (-1 : EReal) ≤ Filter.liminf (fun n ↦ ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | θ n < s₁ * (α * hillStatFin (k n) x - 1)}) /
        (((k n : ℝ) * rateFun (-s₁ * θ n) : ℝ) : EReal)) atTop := by
  have hs₂ : -s₁ = 1 ∨ -s₁ = -1 := by rcases hs₁ with rfl | rfl <;> simp
  obtain ⟨b, θ', hlam, hlam'_ratio, hGc, hθ'_pos, ⟨C', hs₁C', hC'⟩, hkm1_sq, hprep⟩ :=
    hill_signed_cond_prep hs₁ hs₂ hs₁C hα hU hk hθ_pos hC hθ_sqrt hη
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * rateFun (-s₁ * θ n)
  let lam' : ℕ → ℝ := fun n ↦ ((k n - 1 : ℕ) : ℝ) * rateFun (-s₁ * θ' n)
  let μE : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hkm1 : Tendsto (fun n ↦ k n - 1) atTop atTop :=
    tendsto_atTop.mpr fun m ↦ (hk.eventually_le (m + 1)).mono fun _ hn ↦ by omega
  have hev_gam : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, Real.exp (-(1 + ε) * lam' n) ≤
      (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
        {y | θ' n < s₁ * (y / ((k n - 1 : ℕ) : ℝ) - 1)} := fun ε hε ↦ by
    rcases hs₁ with rfl | rfl
    · have hgam := eventually_gammaMeasure_real_gt_ge_exp_rateFun hkm1 hθ'_pos ⟨C', hC'⟩
        hkm1_sq ε hε
      filter_upwards [hk.eventually_le 2, hgam] with n hk2 hg
      have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hset : {y : ℝ | θ' n < 1 * (y / ((k n - 1 : ℕ) : ℝ) - 1)} =
          {y | ((k n - 1 : ℕ) : ℝ) * (1 + θ' n) < y} := by
        ext y; simp only [Set.mem_ofPred_eq, one_mul, lt_sub_iff_add_lt, lt_div_iff₀ hm_pos,
          add_comm, mul_comm]
      rw [hset]; dsimp only [lam']; rw [show (-1 : ℝ) * θ' n = -θ' n by ring]; exact hg
    · have hgam := eventually_gammaMeasure_real_lt_ge_exp_rateFun hkm1 hθ'_pos
        ⟨C', by linarith, hC'⟩ hkm1_sq ε hε
      filter_upwards [hk.eventually_le 2, hgam] with n hk2 hg
      have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hset : {y : ℝ | θ' n < (-1) * (y / ((k n - 1 : ℕ) : ℝ) - 1)} =
          {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - θ' n)} := by
        ext y; simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          have h1 : y / ((k n - 1 : ℕ) : ℝ) < 1 - θ' n := by linarith
          have h2 := (div_lt_iff₀ hm_pos).mp h1
          linarith
        · intro h
          have h1 : y / ((k n - 1 : ℕ) : ℝ) < 1 - θ' n := (div_lt_iff₀ hm_pos).mpr (by linarith)
          linarith
      rw [hset]; dsimp only [lam']; rw [show -(-1 : ℝ) * θ' n = θ' n by ring]; exact hg
  have hcond_ge : (-1 : EReal) ≤ Filter.liminf (fun n ↦ ENNReal.log (cond (μE n)
      {δ | b n ≤ renyiOrderDec n δ (k n)}
      {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}) /
      ((lam n : ℝ) : EReal)) atTop := by
    have hreal : ∀ x : ℝ, x < -1 → ∀ᶠ n in atTop, (x : EReal) < ENNReal.log (cond (μE n)
        {δ | b n ≤ renyiOrderDec n δ (k n)}
        {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}) /
        ((lam n : ℝ) : EReal) := fun x hx ↦ by
      let ε : ℝ := (-1 - x) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hlim_ratio : Tendsto (fun n ↦ -(1 + ε) * (lam' n / lam n)) atTop (𝓝 (-(1 + ε))) := by
        simpa [lam', lam] using (tendsto_const_nhds (x := -(1 + ε))).mul hlam'_ratio
      filter_upwards [hk.eventually_le 2, hlam.eventually_gt_atTop 0, hev_gam ε hε,
        hlim_ratio.eventually (Ioi_mem_nhds (show x < -(1 + ε) by dsimp only [ε]; linarith)),
        hprep] with n hk2 hlam_n hgam_n hrat ⟨_, hcond_gam, _, hcond_sub⟩
      have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      let _ : IsProbabilityMeasure (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1) :=
        isProbabilityMeasure_gammaMeasure hm_pos one_pos
      have hcond_enn : ENNReal.ofReal (Real.exp (-(1 + ε) * lam' n)) ≤
          cond (μE n) {δ | b n ≤ renyiOrderDec n δ (k n)}
            {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)} := calc
        ENNReal.ofReal (Real.exp (-(1 + ε) * lam' n))
            ≤ ENNReal.ofReal ((gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real _) :=
              ENNReal.ofReal_le_ofReal hgam_n
        _ = gammaMeasure ((k n - 1 : ℕ) : ℝ) 1 _ := ofReal_measureReal (measure_ne_top _ _)
        _ = cond (μE n) _ _ := hcond_gam.symm
        _ ≤ cond (μE n) _ _ := hcond_sub (neg_neg s₁).symm
      have hlog : ((-(1 + ε) * lam' n : ℝ) : EReal) ≤ ENNReal.log (cond (μE n)
          {δ | b n ≤ renyiOrderDec n δ (k n)}
          {δ | θ n < s₁ * (α * renyiHillStat (tailRestrict U) n (k n) δ - 1)}) :=
        (by rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] :
          ((-(1 + ε) * lam' n : ℝ) : EReal) =
            ENNReal.log (ENNReal.ofReal (Real.exp (-(1 + ε) * lam' n)))).trans_le
          (ENNReal.log_monotone hcond_enn)
      have hdiv := ereal_coe_div_le_div_coe hlam_n hlog
      rw [show (-(1 + ε) * lam' n) / lam n = -(1 + ε) * (lam' n / lam n) by ring] at hdiv
      exact (EReal.coe_lt_coe_iff.mpr hrat).trans_le hdiv
    rw [Filter.le_liminf_iff]; intro b₀ hb₀; cases b₀ with
    | bot => exact (hreal (-2) (by norm_num)).mono fun _ h ↦ (EReal.bot_lt_coe _).trans h
    | top => exact absurd hb₀ (by simp)
    | coe x => exact hreal x (EReal.coe_lt_coe_iff.mp hb₀)
  have hmain := liminf_log_div_ge_neg_one_of_cond
    (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
    hlam hGc hcond_ge
  exact hmain.trans (Filter.liminf_congr (hprep.mono fun n h ↦ by simp only [h.1])).le

/-! ### 2. Public Upper Bounds, Lower Bounds, and Main Hill Theorem (`\label{thm:main-hill}`) -/

private lemma hillStat_signed_set_eq' {α : ℝ} (k n : ℕ) (θ : ℝ) :
    {x : Fin n → ℝ | α * hillStatFin k x < 1 - θ} =
      {x : Fin n → ℝ | θ < -1 * (α * hillStatFin k x - 1)} := by
  ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

/-- Upper tail of `\label{thm:upper-bounds}`. -/
theorem thm_upper_bounds_upperTail {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x}) /
        (((k n : ℝ) * rateFun (-θ n) : ℝ) : EReal)) atTop ≤ -1 := by
  obtain ⟨C, hC⟩ := hθ_bdd
  have h := upper_bounds_signed (s₁ := 1) (Or.inl rfl)
    (by obtain ⟨_, h1, h2⟩ := (hθ_pos.and hC).exists; linarith) hα hU hk hθ_pos hC hθ_sqrt hη
  refine (Filter.limsup_congr (Eventually.of_forall fun n ↦ ?_)).trans_le h
  simp only [one_mul, neg_mul, lt_sub_iff_add_lt, add_comm]

/-- Lower tail of `\label{thm:upper-bounds}`. -/
theorem thm_upper_bounds_lowerTail {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_lt : Filter.limsup (fun n ↦ ((θ n : ℝ) : EReal)) atTop < 1)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n}) /
        (((k n : ℝ) * rateFun (θ n) : ℝ) : EReal)) atTop ≤ -1 := by
  obtain ⟨C, _, hC⟩ := exists_lt_one_of_limsup_coe_lt_one hθ_lt
  have h := upper_bounds_signed (s₁ := -1) (Or.inr rfl) (by linarith) hα hU hk hθ_pos hC hθ_sqrt hη
  refine (Filter.limsup_congr (Eventually.of_forall fun n ↦ ?_)).trans_le h
  simp only [hillStat_signed_set_eq', neg_mul, one_mul, neg_neg]

/-- Upper tail of `\label{thm:lower-bounds}`. -/
theorem thm_lower_bounds_upperTail {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    (-1 : EReal) ≤ Filter.liminf (fun n ↦ ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x}) /
        (((k n : ℝ) * rateFun (-θ n) : ℝ) : EReal)) atTop := by
  obtain ⟨C, hC⟩ := hθ_bdd
  have h := lower_bounds_signed (s₁ := 1) (Or.inl rfl)
    (by obtain ⟨_, h1, h2⟩ := (hθ_pos.and hC).exists; linarith) hα hU hk hθ_pos hC hθ_sqrt hη
  refine h.trans (Filter.liminf_congr (Eventually.of_forall fun n ↦ ?_)).le
  simp only [one_mul, neg_mul, lt_sub_iff_add_lt, add_comm]

/-- Lower tail of `\label{thm:lower-bounds}`. -/
theorem thm_lower_bounds_lowerTail {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_lt : Filter.limsup (fun n ↦ ((θ n : ℝ) : EReal)) atTop < 1)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    (-1 : EReal) ≤ Filter.liminf (fun n ↦ ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n}) /
        (((k n : ℝ) * rateFun (θ n) : ℝ) : EReal)) atTop := by
  obtain ⟨C, _, hC⟩ := exists_lt_one_of_limsup_coe_lt_one hθ_lt
  have h := lower_bounds_signed (s₁ := -1) (Or.inr rfl) (by linarith) hα hU hk hθ_pos hC hθ_sqrt hη
  refine h.trans (Filter.liminf_congr (Eventually.of_forall fun n ↦ ?_)).le
  simp only [hillStat_signed_set_eq', neg_mul, one_mul, neg_neg]

/-- Upper tail of `\label{thm:main-hill}`. -/
theorem thm_main_hill_upperTail {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
        (((k n : ℝ) * rateFun (-θ n) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
  obtain ⟨C, hC⟩ := hθ_bdd; obtain ⟨_, hθ₀, hC₀⟩ := (hθ_pos.and hC).exists
  have hC_pos : 0 < C := hθ₀.trans_le hC₀
  have hlam : Tendsto (fun n ↦ (k n : ℝ) * rateFun (-θ n)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_
      (hθ_sqrt.atTop_div_const (by positivity : 0 < 2 * (1 + C)))
    filter_upwards [hθ_pos, hC] with n hθn hnC
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
        (rateFun_neg_ge_div_of_nonneg hθn.le)) (Nat.cast_nonneg (k n))
  exact tendsto_neg_log_div_of_limsup_le_and_le_liminf hlam
    (thm_upper_bounds_upperTail hα hU hk hθ_pos ⟨C, hC⟩ hθ_sqrt hη)
    (thm_lower_bounds_upperTail hα hU hk hθ_pos ⟨C, hC⟩ hθ_sqrt hη)

/-- Lower tail of `\label{thm:main-hill}`. -/
theorem thm_main_hill_lowerTail {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_lt : Filter.limsup (fun n ↦ ((θ n : ℝ) : EReal)) atTop < 1)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
        (((k n : ℝ) * rateFun (θ n) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
  obtain ⟨C, hC_lt, hC⟩ := exists_lt_one_of_limsup_coe_lt_one hθ_lt
  have hlam : Tendsto (fun n ↦ (k n : ℝ) * rateFun (θ n)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ (hθ_sqrt.atTop_div_const two_pos)
    filter_upwards [hθ_pos, hC] with n hθn hnC
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left
      (rateFun_sq_div_two_le hθn.le (hnC.trans_lt hC_lt)) (Nat.cast_nonneg (k n))
  exact tendsto_neg_log_div_of_limsup_le_and_le_liminf hlam
    (thm_upper_bounds_lowerTail hα hU hk hθ_pos hθ_lt hθ_sqrt hη)
    (thm_lower_bounds_lowerTail hα hU hk hθ_pos hθ_lt hθ_sqrt hη)

/-- Upper tail of `\label{thm:main-hill}` phrased with `(Real.sqrt (k n))⁻¹ / θ n → 0`. -/
theorem thm_main_hill_upperTail_of_inv_sqrt {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hα : 0 < α) (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹ / θ n) atTop (𝓝 0))
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
        (((k n : ℝ) * rateFun (-θ n) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  thm_main_hill_upperTail hα hU hk hθ_pos hθ_bdd
    ((tendsto_mul_sq_atTop_iff_tendsto_inv_sqrt_div_zero (isIntermediateSeq_iff.mp hk).1
      hθ_pos).mpr hθ_sqrt) hη

/-- Lower tail of `\label{thm:main-hill}` phrased with `(Real.sqrt (k n))⁻¹ / θ n → 0`. -/
theorem thm_main_hill_lowerTail_of_inv_sqrt {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hα : 0 < α) (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_lt : Filter.limsup (fun n ↦ ((θ n : ℝ) : EReal)) atTop < 1)
    (hθ_sqrt : Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹ / θ n) atTop (𝓝 0))
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
        (((k n : ℝ) * rateFun (θ n) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  thm_main_hill_lowerTail hα hU hk hθ_pos hθ_lt
    ((tendsto_mul_sq_atTop_iff_tendsto_inv_sqrt_div_zero (isIntermediateSeq_iff.mp hk).1
      hθ_pos).mpr hθ_sqrt) hη

/-- Upper tail of `\label{thm:main-hill}` phrased with `(k n : ℝ) ^ (-(1/2 : ℝ)) / θ n → 0`. -/
theorem thm_main_hill_upperTail_of_rpow {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hα : 0 < α) (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, θ n ≤ C)
    (hθ_sqrt : Tendsto (fun n ↦ ((k n : ℝ) ^ (-(1 / 2 : ℝ))) / θ n) atTop (𝓝 0))
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
        (((k n : ℝ) * rateFun (-θ n) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  thm_main_hill_upperTail hα hU hk hθ_pos hθ_bdd
    ((tendsto_mul_sq_atTop_iff_tendsto_rpow_div_zero (isIntermediateSeq_iff.mp hk).1
      hθ_pos).mpr hθ_sqrt) hη

/-- Lower tail of `\label{thm:main-hill}` phrased with `(k n : ℝ) ^ (-(1/2 : ℝ)) / θ n → 0`. -/
theorem thm_main_hill_lowerTail_of_rpow {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hα : 0 < α) (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_lt : Filter.limsup (fun n ↦ ((θ n : ℝ) : EReal)) atTop < 1)
    (hθ_sqrt : Tendsto (fun n ↦ ((k n : ℝ) ^ (-(1 / 2 : ℝ))) / θ n) atTop (𝓝 0))
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
        (((k n : ℝ) * rateFun (θ n) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  thm_main_hill_lowerTail hα hU hk hθ_pos hθ_lt
    ((tendsto_mul_sq_atTop_iff_tendsto_rpow_div_zero (isIntermediateSeq_iff.mp hk).1
      hθ_pos).mpr hθ_sqrt) hη

private lemma tendsto_neg_log_div_md_of_rateFun {k : ℕ → ℕ} {θ : ℕ → ℝ} {s : ℝ}
    {P : ℕ → ℝ≥0∞} (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hmain : Tendsto (fun n ↦ (-ENNReal.log (P n)) / (((k n : ℝ) * rateFun (s * θ n) : ℝ) :
      EReal)) atTop (𝓝 (1 : EReal)))
    (hs_lim : Tendsto (fun x : ℝ ↦ rateFun (s * x) / (x ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1))
    (hrf_pos : ∀ᶠ n in atTop, 0 < rateFun (s * θ n)) :
    Tendsto (fun n ↦ (-ENNReal.log (P n)) / ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have hr : Tendsto (fun n ↦ (k n : ℝ) * rateFun (s * θ n) /
      ((k n : ℝ) * (θ n) ^ 2 / 2)) atTop (𝓝 1) :=
    (hs_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
      (hθ_pos.mono fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne'))).congr'
      ((hk.eventually_le 1).and hθ_pos |>.mono fun n ⟨hk1, hθn⟩ ↦ by
        dsimp only [Function.comp_apply]; field_simp [(Nat.cast_pos.mpr hk1).ne', hθn.ne'])
  have hrf : Tendsto (fun n ↦ (((k n : ℝ) * rateFun (s * θ n) /
      ((k n : ℝ) * (θ n) ^ 2 / 2) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
    EReal.tendsto_coe.mpr hr
  have hprod := (EReal.tendsto_mul (Or.inl one_ne_zero) (Or.inl one_ne_zero)
    (Or.inr one_ne_zero) (Or.inr one_ne_zero)).comp (hmain.prodMk_nhds hrf)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hk.eventually_le 1, hθ_pos, hrf_pos] with n hk1 hθn hrfp
  exact ereal_div_mul_div_coe (mul_pos (Nat.cast_pos.mpr hk1) hrfp) (by positivity)

/-- Moderate-deviation upper tail of `\label{thm:main-hill}` with speed `k * θ ^ 2 / 2`. -/
theorem thm_main_hill_upperTail_md {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop (𝓝 (1 : EReal)) := by
  have hmain := thm_main_hill_upperTail hα hU hk hθ_pos
    ⟨1 / 2, (hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le⟩ hθ_sqrt hη
  exact tendsto_neg_log_div_md_of_rateFun (s := -1) hk hθ_pos hθ_zero
    (by simpa only [neg_mul, one_mul] using hmain)
    (by simpa only [neg_mul, one_mul] using tendsto_rateFun_neg_div_sq)
    (hθ_pos.mono fun _ h ↦ rateFun_pos_of_ne_zero (by linarith) (by linarith))

/-- Moderate-deviation lower tail of `\label{thm:main-hill}` with speed `k * θ ^ 2 / 2`. -/
theorem thm_main_hill_lowerTail_md {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hη : ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop (𝓝 (1 : EReal)) := by
  have hlt : Filter.limsup (fun n ↦ ((θ n : ℝ) : EReal)) atTop < 1 := by
    rw [(EReal.tendsto_coe.mpr hθ_zero).limsup_eq]
    exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  exact tendsto_neg_log_div_md_of_rateFun (s := 1) hk hθ_pos hθ_zero
    (by simpa only [one_mul] using thm_main_hill_lowerTail hα hU hk hθ_pos hlt hθ_sqrt hη)
    (by simpa only [one_mul] using tendsto_rateFun_div_sq)
    ((hθ_pos.and (hθ_zero.eventually (Iio_mem_nhds zero_lt_one))).mono fun _ ⟨h0, h1⟩ ↦
      by simpa only [one_mul] using rateFun_pos_of_ne_zero h1 h0.ne')

/-! ### 3. Large Deviations (`cor:hill-ld`, `rem:lambert`, `cor:rescaled-hill-ld`) -/

private lemma potterRate_two_div_tendsto_zero {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k) (θ : ℝ) :
    ∃ η > 1, Tendsto (fun n : ℕ ↦ potterRate U α ((n : ℝ) / (η * (k n : ℝ))) / θ)
      atTop (𝓝 0) :=
  ⟨2, one_lt_two, by
    have hpot :=
      (potterSet_nonempty_and_tendsto_potterRate hα hU.monotoneOn hU.isRegularlyVarying).2
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (k n : ℝ))) atTop atTop :=
      (hk.tendsto_div_atTop.atTop_div_const two_pos).congr fun _ ↦ by rw [div_div, mul_comm]
    simpa using (hpot.comp hdiv).div_const θ⟩

/-- Upper tail large deviations of the Hill estimator (`\label{cor:hill-ld}`). -/
theorem cor_hill_ld_upperTail {U : ℝ → ℝ} {α θ : ℝ} {k : ℕ → ℕ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k) (hθ : 0 < θ) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ < α * hillStatFin (k n) x})) /
        (((k n : ℝ) * rateFun (-θ) : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  thm_main_hill_upperTail hα hU hk (Eventually.of_forall fun _ ↦ hθ)
    ⟨θ, Eventually.of_forall fun _ ↦ le_rfl⟩
    ((tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1).atTop_mul_const
      (sq_pos_of_pos hθ))
    (potterRate_two_div_tendsto_zero hα hU hk θ)

/-- Lower tail large deviations of the Hill estimator (`\label{cor:hill-ld}`). -/
theorem cor_hill_ld_lowerTail {U : ℝ → ℝ} {α θ : ℝ} {k : ℕ → ℕ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ})) /
        (((k n : ℝ) * rateFun θ : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  thm_main_hill_lowerTail hα hU hk (Eventually.of_forall fun _ ↦ hθ0)
    (by simpa only [limsup_const, EReal.coe_one] using EReal.coe_lt_coe_iff.mpr hθ1)
    ((tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1).atTop_mul_const
      (sq_pos_of_pos hθ0))
    (potterRate_two_div_tendsto_zero hα hU hk θ)

private lemma rateFun_eq_iff_mul_exp {lam θ : ℝ} (hlam : 0 < lam) (hθ : θ < 1) :
    rateFun θ = lam ↔
      θ - 1 = Real.lambertW (-Real.exp (-(1 + lam))) ∨
        θ - 1 = Real.lambertWNeg (-Real.exp (-(1 + lam))) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hmul_iff : rateFun θ = lam ↔ (θ - 1) * Real.exp (θ - 1) = -Real.exp (-(1 + lam)) := by
    rw [rateFun_def]; constructor
    · intro h
      have hexp := congrArg Real.exp (show Real.log (1 - θ) = (1 - θ) - (1 + lam) by linarith)
      rw [Real.exp_log h1θ, Real.exp_sub] at hexp
      have hid := congrArg (· * Real.exp (θ - 1)) hexp
      rw [div_mul_eq_mul_div, ← Real.exp_add, show 1 - θ + (θ - 1) = 0 by ring,
        Real.exp_zero, one_div] at hid
      calc (θ - 1) * Real.exp (θ - 1) = -((1 - θ) * Real.exp (θ - 1)) := by ring
        _ = -(Real.exp (1 + lam))⁻¹ := by linarith
        _ = -Real.exp (-(1 + lam)) := by rw [Real.exp_neg]
    · intro h
      have hlog := congrArg Real.log (show (1 - θ) * Real.exp (θ - 1) = Real.exp (-(1 + lam)) by
        linarith)
      rw [Real.log_mul h1θ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog; linarith
  exact hmul_iff.trans (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt
    (neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))) (neg_neg_of_pos (Real.exp_pos _)) _)

/-- Positive branch of `\label{rem:lambert}`: unique solution in `(0, 1)` to `rateFun θ = lam`. -/
theorem rem_lambert_pos {lam θ : ℝ} (hlam : 0 < lam) :
    (θ ∈ Set.Ioo (0 : ℝ) 1 ∧ rateFun θ = lam) ↔
      θ = 1 + Real.lambertW (-Real.exp (-(1 + lam))) := by
  set c : ℝ := -Real.exp (-(1 + lam))
  have hc1 : -Real.exp (-1) < c := neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
  have hc0 : c < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hW_gt : -1 < Real.lambertW c := Real.lambertW_neg_one_lt hc1
  have hW_lt : Real.lambertW c < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hc1.le (neg_nonpos.mpr (Real.exp_pos _).le) hc0
  have hWn_lt : Real.lambertWNeg c < -1 := Real.lambertWNeg_lt_neg_one hc1 hc0
  constructor
  · rintro ⟨hθ, hrf⟩
    rcases (rateFun_eq_iff_mul_exp hlam hθ.2).mp hrf with h | h <;> linarith [hθ.1]
  · rintro rfl; refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    exact (rateFun_eq_iff_mul_exp hlam (by linarith)).mpr (Or.inl (by ring))

/-- Negative branch of `\label{rem:lambert}`: unique solution in `(-∞, 0)` to `rateFun θ = lam`. -/
theorem rem_lambert_neg {lam θ : ℝ} (hlam : 0 < lam) :
    (θ < 0 ∧ rateFun θ = lam) ↔ θ = 1 + Real.lambertWNeg (-Real.exp (-(1 + lam))) := by
  set c : ℝ := -Real.exp (-(1 + lam))
  have hc1 : -Real.exp (-1) < c := neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
  have hc0 : c < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hW_gt : -1 < Real.lambertW c := Real.lambertW_neg_one_lt hc1
  have hWn_lt : Real.lambertWNeg c < -1 := Real.lambertWNeg_lt_neg_one hc1 hc0
  constructor
  · rintro ⟨hθ, hrf⟩
    rcases (rateFun_eq_iff_mul_exp hlam (hθ.trans zero_lt_one)).mp hrf with h | h <;> linarith
  · rintro rfl; refine ⟨by linarith, ?_⟩
    exact (rateFun_eq_iff_mul_exp hlam (by linarith)).mpr (Or.inr (by ring))

/-- `\label{cor:rescaled-hill-ld}`: `rescaledHillEstimator θ (k n) n` achieves decay rate
`(k n) * rateFun θ` for `θ ∈ (0, 1)`. -/
theorem cor_rescaled_hill_ld {k : ℕ → ℕ} {θ : ℝ} (hk : IsIntermediateSeq k)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    AchievesDecayRate (fun n ↦ rescaledHillEstimator θ (k n) n)
      (fun n ↦ (k n : ℝ) * rateFun θ) := by
  rw [achievesDecayRate_def]
  refine ⟨fun n ↦ measurable_rescaledHillEstimator θ (k n) n,
    (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1).atTop_mul_const
      (rateFun_pos_of_ne_zero hθ.2 hθ.1.ne'),
    fun α hα U hU ↦ ?_⟩
  have hset : ∀ n : ℕ, {x : Fin n → ℝ | ENNReal.ofReal α < rescaledHillEstimator θ (k n) n x} =
      {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ} := fun n ↦ by
    ext x; simp only [Set.mem_ofPred_eq, rescaledHillEstimator_def]
    exact ofReal_lt_recipEstimator_iff (sub_pos.mpr hθ.2) hα
  simpa only [hset] using cor_hill_ld_lowerTail hα hU hk hθ.1 hθ.2

end Papers.arxiv_2609_31127
