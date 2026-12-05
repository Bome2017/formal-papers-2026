module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.LRSBackwardLeftCone

import PaperLib.Analysis.ODE.TwoSidedLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Backward `LRS₁` Strip Dynamics, Critical/Supercritical Blowup, and Fiber Map

Formalization of backward-time `LRS1Set5` behavior in the intermediate strip `Σ₊ ∈ [-1, 1]`,
continuous dependence on initial data, universal finite-time backward blowup for `v ∈ [1 / 4, 1)`
(`lrs1Set5_backward_critical_supercritical`), and the canonical fiber parameterization
(`lrs1MinN1`, `lrs1Point`) under standard Lean axioms. Sub-quarter (`v ∈ (0, 1 / 4)`) basin entry
and separatrix trichotomy reside in `Papers.arxiv_2603_13104.LRSBackwardSubQuarter` and
`Papers.arxiv_2603_13104.LRSBackwardSeparatrix`.

## Main declarations

* `lrs1Set5_eq_of_coords_eq`
* `lrs1Set5_backward_w_z_of_tendsto`
* `lrs1Set5_backward_continuous_dependence`
* `lrs1Set5_backward_mid_strip`, `lrs1Set5_backward_critical_supercritical`
* `lrs1MinN1`, `lrs1Point`, `lrs1Point_mem`, `lrs1Point_eq_of_mem_lrs1Set5`

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (repaired backward regimes).
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2603_13104

/-! ### 1. Backward Coordinate & Continuous-Dependence Utilities -/

section BackwardUtilities

private lemma exp_ge_of_hasDerivAt_ge_mul_Ici {z z' : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ s ≥ a, HasDerivAt z (z' s) s) (hge : ∀ s ≥ a, c * z s ≤ z' s) :
    ∀ s ≥ a, z a * Real.exp (c * (s - a)) ≤ z s := by
  intro s hs
  let g : ℝ → ℝ := fun τ ↦ z τ * Real.exp (-c * (τ - a))
  have hg_mono : MonotoneOn g (Icc a s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a s)
      (fun τ hτ ↦ ((hd τ hτ.1).continuousAt.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)))).continuousWithinAt)
      (f' := fun τ ↦ (z' τ - c * z τ) * Real.exp (-c * (τ - a)))
      (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
    · have hτ_ge : a ≤ τ := (interior_subset hτ).1
      have he : HasDerivAt (fun r ↦ Real.exp (-c * (r - a)))
          (Real.exp (-c * (τ - a)) * (-c)) τ :=
        (((hasDerivAt_id' τ).sub_const a).const_mul (-c)).exp.congr_deriv (by ring)
      exact ((hd τ hτ_ge).mul he).hasDerivWithinAt.congr_deriv
        (show z' τ * Real.exp (-c * (τ - a)) + z τ * (Real.exp (-c * (τ - a)) * (-c)) =
          (z' τ - c * z τ) * Real.exp (-c * (τ - a)) by ring)
    · have hτ_ge : a ≤ τ := (interior_subset hτ).1
      exact mul_nonneg (sub_nonneg.mpr (hge τ hτ_ge)) (Real.exp_pos _).le
  have hle := hg_mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  dsimp [g] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hexp : Real.exp (-c * (s - a)) * Real.exp (c * (s - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc z a * Real.exp (c * (s - a))
      ≤ (z s * Real.exp (-c * (s - a))) * Real.exp (c * (s - a)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = z s := by rw [mul_assoc, hexp, mul_one]

private lemma lower_bound_of_log_deriv_ge_neg_exp_Ici {U U' : ℝ → ℝ} {a M α : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hU_pos : ∀ s ≥ a, 0 < U s)
    (hd : ∀ s ≥ a, HasDerivAt U (U' s) s)
    (hge : ∀ s ≥ a, -M * Real.exp (-α * (s - a)) * U s ≤ U' s) :
    ∀ s ≥ a, U a * Real.exp (-M / α) ≤ U s := by
  let h : ℝ → ℝ := fun s ↦ Real.log (U s) - (M / α) * Real.exp (-α * (s - a))
  have hh_mono : MonotoneOn h (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun s hs ↦ (((hd s hs).log (hU_pos s hs).ne').sub
        (((((hasDerivAt_id' s).sub_const a).const_mul (-α)).exp).const_mul
          (M / α))).continuousAt.continuousWithinAt)
      (f' := fun s ↦ U' s / U s - -M * Real.exp (-α * (s - a)))
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hs' : a ≤ s := interior_subset hs
      have hlog := (hd s hs').log (hU_pos s hs').ne'
      have hexp : HasDerivAt (fun r ↦ (M / α) * Real.exp (-α * (r - a)))
          (-M * Real.exp (-α * (s - a))) s := by
        have h1 := (((hasDerivAt_id' s).sub_const a).const_mul (-α)).exp.const_mul (M / α)
        refine h1.congr_deriv ?_; field_simp [hα.ne']
      exact (hlog.sub hexp).hasDerivWithinAt
    · have hs' : a ≤ s := interior_subset hs
      have hdiv := (div_le_div_iff_of_pos_right (hU_pos s hs')).mpr (hge s hs')
      rw [show -M * Real.exp (-α * (s - a)) * U s / U s = -M * Real.exp (-α * (s - a)) by
        field_simp [(hU_pos s hs').ne']] at hdiv
      linarith
  intro s hs
  have hle := hh_mono (le_rfl : a ∈ Ici a) hs hs
  dsimp [h] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hlog_le : Real.log (U a) - M / α ≤ Real.log (U s) := by
    linarith [mul_nonneg (div_nonneg hM hα.le) (Real.exp_pos (-α * (s - a))).le]
  rw [← Real.exp_log (hU_pos a le_rfl), ← Real.exp_log (hU_pos s hs),
    ← Real.exp_add, show Real.log (U a) + -M / α = Real.log (U a) - M / α by ring]
  exact Real.exp_le_exp.mpr hlog_le

/-- Two points in `LRS1Set5` agreeing in coordinates `(Σ₊, N₁)` are equal. -/
theorem lrs1Set5_eq_of_coords_eq {y₁ y₂ : EuclideanSpace ℝ (Fin 5)}
    (hy₁ : y₁ ∈ LRS1Set5) (hy₂ : y₂ ∈ LRS1Set5)
    (h0 : y₁ 0 = y₂ 0) (h2 : y₁ 2 = y₂ 2) : y₁ = y₂ := by
  have hinv₁ := lrsInvariant_eq_of_mem_lrs1Set5 hy₁
  have hinv₂ := lrsInvariant_eq_of_mem_lrs1Set5 hy₂
  rw [lrsInvariant_apply] at hinv₁ hinv₂
  rw [← h0, ← h2] at hinv₂
  have h3 : y₁ 3 = y₂ 3 := by
    have h4w : 4 * y₁ 2 * y₁ 3 = 4 * y₁ 2 * y₂ 3 := by linarith
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hy₁.2.2.1.ne') h4w
  exact euclidean_fin5_ext h0 (hy₁.2.1.trans hy₂.2.1.symm) h2 h3
    (hy₁.2.2.2.1.symm.trans (h3.trans hy₂.2.2.2.1))

/-- Along any backward-global `LRS1Set5` solution with `γ t 0 → L ∈ [1, 1 / v)` as `t → -∞`,
we have `γ t 2 → 0`, `γ t 3 → +∞`, `γ t 4 → +∞`, and `α(γ) = ∅`. -/
theorem lrs1Set5_backward_w_z_of_tendsto {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ L : ℝ}
    (hL : L ∈ Ico 1 (1 / v)) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ_prop : ∀ t ≤ t₀, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hlim0 : Tendsto (fun t ↦ γ t 0) atBot (𝓝 L)) :
    Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
    Tendsto (fun t ↦ γ t 3) atBot atTop ∧
    Tendsto (fun t ↦ γ t 4) atBot atTop ∧
    ODE.alphaLimitSet γ = ∅ := by
  let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
  have hd_s : ∀ s ≥ 0, HasDerivAt w (w' s) s ∧ HasDerivAt z (z' s) s := fun s hs ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) (by linarith)
    obtain ⟨-, hd2, hd3, -⟩ := rev_coords_hasDerivAt hmem hd
    exact ⟨hd2, hd3⟩
  have hshift : Tendsto (fun s : ℝ ↦ t₀ - s) atTop atBot :=
    (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds).congr fun s ↦ by ring
  have hu_lim : Tendsto u atTop (𝓝 L) := hlim0.comp hshift
  have hw_coef_lim : Tendsto (fun s ↦ 4 * (v * u s - 1) * u s) atTop
      (𝓝 (4 * (v * L - 1) * L)) := by
    have := (((hu_lim.const_mul v).sub_const 1).const_mul 4).mul hu_lim
    exact this.congr' (Eventually.of_forall fun _ ↦ rfl)
  have hαw_lim : 4 * (v * L - 1) * L < 0 := by
    have hvL : v * L < 1 := by
      have := mul_lt_mul_of_pos_left hL.2 hv.1
      rwa [mul_one_div_cancel hv.1.ne'] at this
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith [hL.1])
  let αw : ℝ := -2 * (v * L - 1) * L
  have hαw_pos : 0 < αw := by dsimp [αw]; linarith
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp
    (hw_coef_lim.eventually (Iio_mem_nhds (show 4 * (v * L - 1) * L < -αw by
      dsimp [αw]; linarith)))
  let A₁ : ℝ := max 0 S₁
  have hw_le : ∀ s ∈ Ici A₁, w s ≤ w A₁ * Real.exp (-αw * (s - A₁)) := fun s hs ↦
    exp_le_of_hasDerivAt_le_mul_Ico (a := A₁) (c := -αw) (mem_Ici.mpr le_rfl) ordConnected_Ici
      (fun τ hτ ↦ (hd_s τ ((le_max_left 0 S₁).trans hτ)).1)
      (fun τ hτ _ ↦ by
        have hrt := mem_Iio.mp (hS₁ τ ((le_max_right 0 S₁).trans hτ))
        have hw_pos := (hγ_prop (t₀ - τ) (by linarith [(le_max_left 0 S₁).trans hτ])).1.2.2.1
        exact (mul_le_mul_of_nonneg_right hrt.le hw_pos.le).trans_eq (by ring))
      s hs hs
  have hw_lim_s : Tendsto w atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun s ↦ w A₁ * Real.exp (-αw * (s - A₁))) atTop (𝓝 0) := by
      have harg : Tendsto (fun s ↦ -αw * (s - A₁)) atTop atBot := by
        rw [show (fun s : ℝ ↦ -αw * (s - A₁)) = fun s ↦ -(αw * s) + αw * A₁ by ext s; ring]
        exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hαw_pos)).atBot_add
          tendsto_const_nhds
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (w A₁)
    exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun s hs ↦
      (hγ_prop (t₀ - s) (by linarith)).1.2.2.1.le⟩) (eventually_atTop.mpr ⟨A₁, hw_le⟩) hexp_lim
  have hz_coef_lim : Tendsto (fun s ↦ 2 * (2 * v * u s + 1) * u s) atTop
      (𝓝 (2 * (2 * v * L + 1) * L)) := by
    have := (((hu_lim.const_mul (2 * v)).add_const 1).const_mul 2).mul hu_lim
    exact this.congr' (Eventually.of_forall fun _ ↦ rfl)
  let αz : ℝ := (2 * v * L + 1) * L
  have hαz_pos : 0 < αz := by
    dsimp [αz]
    have hvL : 0 ≤ v * L := mul_nonneg hv.1.le (by linarith [hL.1])
    nlinarith [hL.1]
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp
    (hz_coef_lim.eventually (Ioi_mem_nhds (show αz < 2 * (2 * v * L + 1) * L by
      dsimp [αz]; linarith)))
  let A₂ : ℝ := max 0 S₂
  have hz_ge : ∀ s ≥ A₂, z A₂ * Real.exp (αz * (s - A₂)) ≤ z s :=
    exp_ge_of_hasDerivAt_ge_mul_Ici
      (fun s hs ↦ (hd_s s ((le_max_left 0 S₂).trans hs)).2)
      fun s hs ↦ by
        have hrt := mem_Ioi.mp (hS₂ s ((le_max_right 0 S₂).trans hs))
        have hz_pos := (hγ_prop (t₀ - s) (by linarith [(le_max_left 0 S₂).trans hs])).1.2.2.2.2
        exact (mul_le_mul_of_nonneg_right hrt.le hz_pos.le).trans_eq (by ring)
  have hz_lim_s : Tendsto z atTop atTop := by
    have harg : Tendsto (fun s ↦ αz * (s - A₂)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-A₂) tendsto_id).const_mul_atTop hαz_pos
    have hzA_pos : 0 < z A₂ :=
      (hγ_prop (t₀ - A₂) (by linarith [le_max_left 0 S₂])).1.2.2.2.2
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨A₂, hz_ge⟩)
      ((Real.tendsto_exp_atTop.comp harg).const_mul_atTop hzA_pos)
  have hshift_t : Tendsto (fun t : ℝ ↦ t₀ - t) atBot atTop :=
    (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds).congr fun t ↦ by ring
  have hw_bot : Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) :=
    (hw_lim_s.comp hshift_t).congr fun t ↦ by simp [w]
  have hz_bot : Tendsto (fun t ↦ γ t 3) atBot atTop :=
    (hz_lim_s.comp hshift_t).congr fun t ↦ by simp [z]
  have hw4_bot : Tendsto (fun t ↦ γ t 4) atBot atTop :=
    hz_bot.congr' (eventually_atBot.mpr ⟨t₀, fun t ht ↦ (hγ_prop t ht).1.2.2.2.1⟩)
  have hα_empty : ODE.alphaLimitSet γ = ∅ := by
    ext p
    simp only [mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨t, -, ht_bot, ht_lim⟩ := (ODE.mem_alphaLimitSet_iff_exists_seq_le t₀).mp hp
    have hp3 : Tendsto (fun k ↦ γ (t k) 3) atTop (𝓝 (p 3)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 3).tendsto p).comp ht_lim
    exact not_tendsto_nhds_of_tendsto_atTop (hz_bot.comp ht_bot) (p 3) hp3
  exact ⟨hw_bot, hz_bot, hw4_bot, hα_empty⟩

/-- **Backward continuous dependence on `LRS1Set5`**: if the maximal solution `(I₁, γ₁)` from
`(t₀, y₁)` extends backward to `t₀ - S` (`0 ≤ S`), then for every `ε > 0` there exists `δ > 0`
such that any `y₂ ∈ LRS1Set5` with `‖y₂ - y₁‖ < δ` has its maximal solution `(I₂, γ₂)` defined on
`Icc (t₀ - S) t₀` and satisfying `‖γ₂ (t₀ - S) - γ₁ (t₀ - S)‖ < ε`. -/
theorem lrs1Set5_backward_continuous_dependence {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ S : ℝ}
    (hS : 0 ≤ S) {y₁ : EuclideanSpace ℝ (Fin 5)}
    {I₁ : Set ℝ} {γ₁ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI₁_ord : I₁.OrdConnected) (ht₀I₁ : t₀ ∈ I₁) (hS_I₁ : t₀ - S ∈ I₁)
    (hγ₁0 : γ₁ t₀ = y₁)
    (hγ₁_prop : ∀ t ∈ I₁, γ₁ t ∈ LRS1Set5 ∧ HasDerivAt γ₁ (bianchi5VF v (γ₁ t)) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y₂ ∈ LRS1Set5, ‖y₂ - y₁‖ < δ →
      ∃ (I₂ : Set ℝ) (γ₂ : ℝ → EuclideanSpace ℝ (Fin 5)),
        IsOpen I₂ ∧ I₂.OrdConnected ∧ Ici t₀ ⊆ I₂ ∧ γ₂ t₀ = y₂ ∧
        IsSolution5On v γ₂ I₂ ∧
        (∀ t ∈ I₂, γ₂ t ∈ LRS1Set5 ∧ HasDerivAt γ₂ (bianchi5VF v (γ₂ t)) t) ∧
        (I₂ = univ ∨ ∃ T_min < t₀, I₂ = Ioi T_min) ∧
        (I₂ ≠ univ → ∀ T_min < t₀, I₂ = Ioi T_min → ∀ K : Set (EuclideanSpace ℝ (Fin 5)),
          IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ₂ t ∉ K) ∧
        (∀ (I' : Set ℝ) (δ' : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ' t₀ = y₂ → IsODE5On v δ' I' → I' ⊆ I₂ ∧ EqOn δ' γ₂ I') ∧
        Icc (t₀ - S) t₀ ⊆ I₂ ∧ ‖γ₂ (t₀ - S) - γ₁ (t₀ - S)‖ < ε := by
  let f : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun y ↦ -bianchi5VF v y
  let δ₁ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ γ₁ (t₀ - s)
  have hsub₁ : ∀ s ∈ Icc 0 S, t₀ - s ∈ I₁ := fun s hs ↦
    hI₁_ord.out hS_I₁ ht₀I₁ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hδ₁_der : ∀ s ∈ Icc 0 S, HasDerivAt δ₁ (f (δ₁ s)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1) s :=
      ((hasDerivAt_id' s).const_sub t₀).congr_deriv (by simp)
    exact ((hγ₁_prop (t₀ - s) (hsub₁ s hs)).2.scomp s hsub).congr_deriv (by rw [neg_one_smul])
  have hδ₁_cont : ContinuousOn δ₁ (Icc 0 S) := fun s hs ↦
    (hδ₁_der s hs).continuousAt.continuousWithinAt
  have hcomp₁ : IsCompact (δ₁ '' Icc 0 S) := isCompact_Icc.image_of_continuousOn hδ₁_cont
  obtain ⟨R₀, hR₀⟩ := hcomp₁.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 5))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₁_ball : ∀ s ∈ Icc 0 S, ‖δ₁ s‖ ≤ R := fun s hs ↦ by
    have hb := hR₀ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact hb.trans (le_max_left _ _)
  let B : Set (EuclideanSpace ℝ (Fin 5)) := Metric.closedBall 0 (R + 1)
  have hf_cd : ContDiff ℝ ⊤ f := (contDiff_bianchi5VF v).neg
  have hfd_cont : Continuous (fun y ↦ ‖fderiv ℝ f y‖) :=
    continuous_norm.comp (hf_cd.continuous_fderiv (by simp))
  have hB_comp : IsCompact B := isCompact_closedBall 0 (R + 1)
  have hB_bdd : BddAbove ((fun y ↦ ‖fderiv ℝ f y‖) '' B) :=
    (hB_comp.image hfd_cont).bddAbove
  let K₀ : ℝ := sSup ((fun y ↦ ‖fderiv ℝ f y‖) '' B)
  let L : ℝ≥0 := ⟨max K₀ 1, by positivity⟩
  have hL_lip : LipschitzOnWith L f B := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ (hf_cd.differentiable (by simp)).differentiableAt)
      (fun y hy ↦ ?_) (convex_closedBall 0 (R + 1))
    change ‖fderiv ℝ f y‖ ≤ max K₀ 1
    exact (le_csSup hB_bdd ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  let η : ℝ := min (1 / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε)
  let δ : ℝ := η / Real.exp ((L : ℝ) * S)
  have hδ_pos : 0 < δ := div_pos hη_pos (Real.exp_pos _)
  refine ⟨δ, hδ_pos, fun y₂ hy₂ hy₂_dist ↦ ?_⟩
  obtain ⟨I₂, γ₂, hI₂_open, hI₂_ord, hIci₂, hγ₂0, hγ₂_sol, hγ₂_prop, hI₂_form, hescape₂, huniq₂⟩ :=
    existsUnique_maximal_lrs1Set5 hv t₀ hy₂
  let I_s₂ : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I₂}
  have hI_s₂_ord : I_s₂.OrdConnected := ⟨fun a ha b hb _ hc ↦
    ⟨ha.1.trans hc.1, hI₂_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
  have h0_mem : (0 : ℝ) ∈ I_s₂ := ⟨le_rfl, by simpa using hIci₂ le_rfl⟩
  let δ₂ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ γ₂ (t₀ - s)
  have hδ₂_der : ∀ s ∈ I_s₂, HasDerivAt δ₂ (f (δ₂ s)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1) s :=
      ((hasDerivAt_id' s).const_sub t₀).congr_deriv (by simp)
    exact ((hγ₂_prop (t₀ - s) hs.2).2.scomp s hsub).congr_deriv (by rw [neg_one_smul])
  have hlt_half : ∀ s ∈ I_s₂ ∩ Icc 0 S, ‖δ₂ s - δ₁ s‖ < 1 / 2 := by
    intro sbad hsbad
    by_contra hge
    push Not at hge
    have hsub : Icc 0 sbad ⊆ I_s₂ ∩ Icc 0 S := fun τ hτ ↦
      ⟨hI_s₂_ord.out h0_mem hsbad.1 hτ, ⟨hτ.1, hτ.2.trans hsbad.2.2⟩⟩
    have hdiff_cont : ContinuousOn (fun τ ↦ ‖δ₂ τ - δ₁ τ‖) (Icc 0 sbad) := fun τ hτ ↦
      ((hδ₂_der τ (hsub hτ).1).sub (hδ₁_der τ (hsub hτ).2)).continuousAt.norm.continuousWithinAt
    let K : Set ℝ := {τ ∈ Icc 0 sbad | 1 / 2 ≤ ‖δ₂ τ - δ₁ τ‖}
    have hK_closed : IsClosed K :=
      hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hK_bdd : BddBelow K := ⟨0, fun _ h ↦ h.1.1⟩
    have hsbad_mem : sbad ∈ K := ⟨⟨hsbad.2.1, le_rfl⟩, hge⟩
    let sstar : ℝ := sInf K
    have hs_mem : sstar ∈ K := hK_closed.csInf_mem ⟨sbad, hsbad_mem⟩ hK_bdd
    have hs_Icc : sstar ∈ Icc 0 sbad := hs_mem.1
    have h0_lt : ‖δ₂ 0 - δ₁ 0‖ < 1 / 2 := by
      have : δ₂ 0 - δ₁ 0 = y₂ - y₁ := by simp [δ₂, δ₁, hγ₂0, hγ₁0]
      rw [this]
      have h1e : 1 ≤ Real.exp ((L : ℝ) * S) := Real.one_le_exp (mul_nonneg L.coe_nonneg hS)
      have hδη : δ ≤ η := div_le_self hη_pos.le h1e
      exact hy₂_dist.trans_le (hδη.trans (min_le_left _ _))
    have hs_pos : 0 < sstar := lt_of_le_of_ne hs_Icc.1 fun h ↦ by linarith [h ▸ hs_mem.2]
    have h_gronwall_band : ∀ τ ∈ Icc 0 sstar, ‖δ₂ τ - δ₁ τ‖ ≤ 1 / 2 := fun τ hτ ↦ by
      rcases hτ.2.lt_or_eq with hlt | rfl
      · by_contra hgt
        push Not at hgt
        have hτK : τ ∈ K := ⟨⟨hτ.1, hτ.2.trans hs_Icc.2⟩, hgt.le⟩
        linarith [csInf_le hK_bdd hτK]
      · have hlim : Tendsto (fun ρ ↦ ‖δ₂ ρ - δ₁ ρ‖) (𝓝[<] sstar) (𝓝 ‖δ₂ sstar - δ₁ sstar‖) :=
          (hdiff_cont sstar hs_Icc).mono_left (nhdsWithin_le_of_mem
            (mem_of_superset (Ioo_mem_nhdsLT hs_pos) fun ρ hρ ↦ ⟨hρ.1.le, hρ.2.le.trans hs_Icc.2⟩))
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hs_pos] with ρ hρ
        by_contra hgt
        push Not at hgt
        have hρK : ρ ∈ K := ⟨⟨hρ.1.le, hρ.2.le.trans hs_Icc.2⟩, hgt.le⟩
        linarith [csInf_le hK_bdd hρK, hρ.2]
    have hsub_s : Icc 0 sstar ⊆ I_s₂ ∩ Icc 0 S := fun τ hτ ↦
      hsub ⟨hτ.1, hτ.2.trans hs_Icc.2⟩
    have hgron : ‖δ₂ sstar - δ₁ sstar‖ ≤ ‖δ₂ 0 - δ₁ 0‖ * Real.exp ((L : ℝ) * sstar) := by
      have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ f) (s := fun _ ↦ B)
        (fun _ _ ↦ hL_lip)
        (fun τ hτ ↦ (hδ₂_der τ (hsub_s hτ).1).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hδ₂_der τ (hsub_s ⟨hτ.1, hτ.2.le⟩).1).hasDerivWithinAt)
        (fun τ hτ ↦ by
          have hτ_cc : τ ∈ Icc 0 sstar := ⟨hτ.1, hτ.2.le⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have := norm_add_le (δ₁ τ) (δ₂ τ - δ₁ τ)
          rw [add_sub_cancel] at this
          linarith [hδ₁_ball τ (hsub_s hτ_cc).2, h_gronwall_band τ hτ_cc])
        (fun τ hτ ↦ (hδ₁_der τ (hsub_s hτ).2).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hδ₁_der τ (hsub_s ⟨hτ.1, hτ.2.le⟩).2).hasDerivWithinAt)
        (fun τ hτ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hδ₁_ball τ (hsub_s ⟨hτ.1, hτ.2.le⟩).2).trans (by linarith))
        (by rw [dist_eq_norm]) sstar ⟨hs_pos.le, le_rfl⟩
      simpa [dist_eq_norm] using hdist
    have hexp_le : Real.exp ((L : ℝ) * sstar) ≤ Real.exp ((L : ℝ) * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs_Icc.2.trans hsbad.2.2) L.coe_nonneg)
    have h0_eq : ‖δ₂ 0 - δ₁ 0‖ = ‖y₂ - y₁‖ := by simp [δ₂, δ₁, hγ₂0, hγ₁0]
    have hlt_eta : ‖δ₂ sstar - δ₁ sstar‖ < η := by
      calc ‖δ₂ sstar - δ₁ sstar‖
          ≤ ‖y₂ - y₁‖ * Real.exp ((L : ℝ) * sstar) := by rwa [← h0_eq]
        _ ≤ ‖y₂ - y₁‖ * Real.exp ((L : ℝ) * S) := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ < δ * Real.exp ((L : ℝ) * S) :=
            mul_lt_mul_of_pos_right hy₂_dist (Real.exp_pos _)
        _ = η := by dsimp [δ]; field_simp [(Real.exp_pos _).ne']
    linarith [hs_mem.2, min_le_left (1 / 2) (ε / 2)]
  have hS_mem : S ∈ I_s₂ := by
    by_contra hS_not
    rcases hI₂_form with hU | ⟨T_min, hT_lt, hI₂_eq⟩
    · exact hS_not ⟨hS, by simp [hU]⟩
    · have hT_le : t₀ - S ≤ T_min := by
        by_contra hgt
        push Not at hgt
        exact hS_not ⟨hS, by rw [hI₂_eq, mem_Ioi]; exact hgt⟩
      have hneU : I₂ ≠ univ := fun hU ↦ absurd (hU ▸ mem_univ T_min) (by rw [hI₂_eq]; simp)
      obtain ⟨t, ht_Ioo, ht_notB⟩ :=
        ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hT_lt)).and
          (hescape₂ hneU T_min hT_lt hI₂_eq B hB_comp)).exists
      let s : ℝ := t₀ - t
      have hs_mem : s ∈ I_s₂ ∩ Icc 0 S :=
        ⟨⟨by linarith [ht_Ioo.2], by rw [hI₂_eq, mem_Ioi]; dsimp [s]; linarith [ht_Ioo.1]⟩,
         ⟨by linarith [ht_Ioo.2], by dsimp [s]; linarith [ht_Ioo.1]⟩⟩
      have hdiff := hlt_half s hs_mem
      have hnorm : ‖γ₂ t‖ ≤ R + 1 := by
        have ht_eq : γ₂ t = δ₂ s := by dsimp [δ₂, s]; rw [sub_sub_cancel]
        have := norm_add_le (δ₁ s) (δ₂ s - δ₁ s)
        rw [add_sub_cancel] at this
        rw [ht_eq]; linarith [hδ₁_ball s hs_mem.2, hdiff]
      exact ht_notB (by rwa [Metric.mem_closedBall, dist_zero_right])
  have hIcc_sub : Icc (t₀ - S) t₀ ⊆ I₂ := fun t ht ↦ by
    have hts : t₀ - t ∈ I_s₂ := hI_s₂_ord.out h0_mem hS_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using hts.2
  have hgron_S : ‖δ₂ S - δ₁ S‖ ≤ ‖δ₂ 0 - δ₁ 0‖ * Real.exp ((L : ℝ) * S) := by
    have hsub_S : Icc 0 S ⊆ I_s₂ := fun τ hτ ↦ hI_s₂_ord.out h0_mem hS_mem hτ
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ f) (s := fun _ ↦ B)
      (fun _ _ ↦ hL_lip)
      (fun τ hτ ↦ (hδ₂_der τ (hsub_S hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hδ₂_der τ (hsub_S ⟨hτ.1, hτ.2.le⟩)).hasDerivWithinAt)
      (fun τ hτ ↦ by
        have hτ_cc : τ ∈ Icc 0 S := ⟨hτ.1, hτ.2.le⟩
        have hlt := hlt_half τ ⟨hsub_S hτ_cc, hτ_cc⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_add_le (δ₁ τ) (δ₂ τ - δ₁ τ)
        rw [add_sub_cancel] at this
        linarith [hδ₁_ball τ hτ_cc, hlt])
      (fun τ hτ ↦ (hδ₁_der τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hδ₁_der τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hδ₁_ball τ ⟨hτ.1, hτ.2.le⟩).trans (by linarith))
      (by rw [dist_eq_norm]) S ⟨hS, le_rfl⟩
    simpa [dist_eq_norm] using hdist
  have h0_eq : ‖δ₂ 0 - δ₁ 0‖ = ‖y₂ - y₁‖ := by simp [δ₂, δ₁, hγ₂0, hγ₁0]
  have hS_lt : ‖γ₂ (t₀ - S) - γ₁ (t₀ - S)‖ < ε := by
    calc ‖δ₂ S - δ₁ S‖
        ≤ ‖y₂ - y₁‖ * Real.exp ((L : ℝ) * S) := by rwa [← h0_eq]
      _ < δ * Real.exp ((L : ℝ) * S) := mul_lt_mul_of_pos_right hy₂_dist (Real.exp_pos _)
      _ = η := by dsimp [δ]; field_simp [(Real.exp_pos _).ne']
      _ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  exact ⟨I₂, γ₂, hI₂_open, hI₂_ord, hIci₂, hγ₂0, hγ₂_sol, hγ₂_prop, hI₂_form, hescape₂, huniq₂,
    hIcc_sub, hS_lt⟩

end BackwardUtilities

/-! ### 2. Branch 3 (`Σ₊ ∈ [-1, 1]`) and Critical/Supercritical Blowup (`v ∈ [1 / 4, 1)`) -/

section MidStripAndCriticalSupercritical

/-- Any maximal `LRS1Set5` solution staying strictly below `1` in `Σ₊` on `I ∩ Iic t₁` after
entering `Σ₊ ≥ -1` forces `v < 1 / 4`, global backward existence `I = univ`, and convergence to
`Q₁ = (1, 0, 0)` with `N₂, N₃ → +∞` and `α(γ) = ∅`. -/
theorem lrs1Set5_backward_mid_strip {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ t₁ : ℝ}
    {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₁_le : t₁ ≤ t₀) (ht₁I : t₁ ∈ I)
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hge_neg1 : -1 ≤ γ t₁ 0) (hlt_one : ∀ t ∈ I, t ≤ t₁ → γ t 0 < 1) :
    v < 1 / 4 ∧ I = univ ∧
      Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
      Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ γ t 3) atBot atTop ∧
      Tendsto (fun t ↦ γ t 4) atBot atTop ∧
      ODE.alphaLimitSet γ = ∅ := by
  let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
  have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
    ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
  have hI_s_conv : Convex ℝ I_s := hI_s_ord.convex
  let s₁ : ℝ := t₀ - t₁
  have hs₁_mem : s₁ ∈ I_s := ⟨sub_nonneg.mpr ht₁_le, by simpa [s₁] using ht₁I⟩
  let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let U : ℝ → ℝ := fun s ↦ lrsInvariant (γ (t₀ - s))
  let u' : ℝ → ℝ := fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
  let U' : ℝ → ℝ := fun s ↦ 2 * u s * (4 * v * u s - 1) * U s
  have hd_s : ∀ s ∈ I_s, HasDerivAt u (u' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s ∧ HasDerivAt U (U' s) s := fun s hs ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
    exact rev_coords_hasDerivAt hmem hd
  have hu_ge_m1 : ∀ s ∈ I_s, s₁ ≤ s → -1 ≤ u s := by
    refine barrier_ge_of_hasDerivAt_pos_at_eq hs₁_mem hI_s_ord (fun s hs ↦ (hd_s s hs).1)
      (by simpa [u, s₁] using hge_neg1) fun s hs _ hseq ↦ ?_
    have hw_pos := (hγ_prop (t₀ - s) hs.2).1.2.2.1
    dsimp [u']; rw [hseq]; nlinarith [sq_pos_of_pos hw_pos]
  have hu_lt_1 : ∀ s ∈ I_s, s₁ ≤ s → u s < 1 := fun s hs hss ↦
    hlt_one (t₀ - s) hs.2 (by dsimp [s₁] at hss; linarith)
  have hI_eq_univ : I = univ := by
    by_contra hneU
    rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
    · exact hneU hU
    · let S_max : ℝ := t₀ - T_min
      have hI_s_eq : I_s = Ico 0 S_max := by
        ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      have hw_bdd : ∀ s ∈ I_s, s₁ ≤ s → w s ≤ w s₁ * Real.exp (8 * S_max) := fun s hs hss ↦ by
        have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := 8) hs₁_mem hI_s_ord
          (fun τ hτ ↦ (hd_s τ hτ).2.1) (fun τ hτ hτs ↦ ?_) s hs hss
        · have hS : s - s₁ ≤ S_max := by linarith [(hI_s_eq ▸ hs).2, hs₁_mem.1]
          have hexp : Real.exp (8 * (s - s₁)) ≤ Real.exp (8 * S_max) :=
            Real.exp_le_exp.mpr (by linarith)
          exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ hs₁_mem.2).1.2.2.1.le)
        · have hu1 := hu_ge_m1 τ hτ hτs
          have hu2 := hu_lt_1 τ hτ hτs
          have hsq : u τ ^ 2 ≤ 1 := by nlinarith
          have hw_pos := (hγ_prop _ hτ.2).1.2.2.1
          have hrate : 4 * (v * u τ - 1) * u τ ≤ 8 := by nlinarith [hv.1, hv.2]
          exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring)
      have hz_bdd : ∀ s ∈ I_s, s₁ ≤ s → z s ≤ z s₁ * Real.exp (6 * S_max) := fun s hs hss ↦ by
        have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := 6) hs₁_mem hI_s_ord
          (fun τ hτ ↦ (hd_s τ hτ).2.2.1) (fun τ hτ hτs ↦ ?_) s hs hss
        · have hS : s - s₁ ≤ S_max := by linarith [(hI_s_eq ▸ hs).2, hs₁_mem.1]
          have hexp : Real.exp (6 * (s - s₁)) ≤ Real.exp (6 * S_max) :=
            Real.exp_le_exp.mpr (by linarith)
          exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ hs₁_mem.2).1.2.2.2.2.le)
        · have hu1 := hu_ge_m1 τ hτ hτs
          have hu2 := hu_lt_1 τ hτ hτs
          have hsq : u τ ^ 2 ≤ 1 := by nlinarith
          have hz_pos := (hγ_prop _ hτ.2).1.2.2.2.2
          have hrate : 2 * (2 * v * u τ + 1) * u τ ≤ 6 := by nlinarith [hv.1, hv.2]
          exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
      refine false_of_bdd_coords_on_finite_backward (M₀ := 1)
        (M₂ := w s₁ * Real.exp (8 * S_max)) (M₃ := z s₁ * Real.exp (6 * S_max))
        (hI_s_eq ▸ hs₁_mem) (hescape hneU T_min hT_lt hI_eq)
        (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
        fun s hs ↦ ?_
      have hs' : s ∈ I_s := hI_s_eq ▸ ⟨hs₁_mem.1.trans hs.1, hs.2⟩
      have hu1 := hu_ge_m1 s hs' hs.1
      have hu2 := hu_lt_1 s hs' hs.1
      have hw_pos := (hγ_prop _ hs'.2).1.2.2.1
      have hz_pos := (hγ_prop _ hs'.2).1.2.2.2.2
      exact ⟨abs_le.mpr ⟨hu1, hu2.le⟩, (abs_of_pos hw_pos).trans_le (hw_bdd s hs' hs.1),
        (abs_of_pos hz_pos).trans_le (hz_bdd s hs' hs.1)⟩
  have hI_s_eq : I_s = Ici 0 := by
    ext s; simp [I_s, hI_eq_univ]
  have hs_mem_I_s : ∀ s ≥ 0, s ∈ I_s := fun s hs ↦ hI_s_eq ▸ hs
  have hu_pos_d : ∀ s ≥ s₁, 0 < u' s := fun s hs ↦ by
    have hsI := hs_mem_I_s s (hs₁_mem.1.trans hs)
    have hmem := (hγ_prop (t₀ - s) hsI.2).1
    have hU := lrsInvariant_pos_of_mem_lrs1Set5 hmem
    have hu1 := hu_ge_m1 s hsI hs
    have hu2 := hu_lt_1 s hsI hs
    have hid : u' s = 4 * (1 - u s ^ 2) * (1 - v * u s) + 3 * U s := by
      dsimp [u', U]; rw [lrsInvariant_apply]; ring
    have h1u : 0 ≤ 1 - u s ^ 2 := by nlinarith
    have hvu : 0 < 1 - v * u s := by nlinarith [hv.1, hv.2]
    rw [hid]; nlinarith [mul_nonneg h1u hvu.le]
  have hu_strict : StrictMonoOn u (Ici s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici s₁)
      (fun s hs ↦ (hd_s s (hs_mem_I_s s (hs₁_mem.1.trans hs))).1.continuousAt.continuousWithinAt)
      fun s hs ↦ ?_
    have hsg : s₁ ≤ s := interior_subset hs
    rw [(hd_s s (hs_mem_I_s s (hs₁_mem.1.trans hsg))).1.deriv]
    exact hu_pos_d s hsg
  let f_ext : ℝ → ℝ := fun s ↦ u (max s₁ s)
  have hf_mono : Monotone f_ext := fun a b hab ↦
    hu_strict.monotoneOn (le_max_left s₁ a) (le_max_left s₁ b) (max_le_max_left s₁ hab)
  have hf_bdd : BddAbove (range f_ext) := ⟨1, by
    rintro _ ⟨s, rfl⟩
    exact (hu_lt_1 _ (hs_mem_I_s _ (hs₁_mem.1.trans (le_max_left s₁ s)))
      (le_max_left s₁ s)).le⟩
  let L : ℝ := ⨆ s : ℝ, f_ext s
  have hL_le1 : L ≤ 1 := ciSup_le fun s ↦
    (hu_lt_1 _ (hs_mem_I_s _ (hs₁_mem.1.trans (le_max_left s₁ s))) (le_max_left s₁ s)).le
  have hL_ge : u (s₁ + 1) ≤ L := by
    simpa [f_ext, max_eq_right (by linarith : s₁ ≤ s₁ + 1)] using le_ciSup hf_bdd (s₁ + 1)
  have hu_lim_s : Tendsto u atTop (𝓝 L) :=
    (tendsto_atTop_ciSup hf_mono hf_bdd).congr'
      (eventually_atTop.mpr ⟨s₁, fun s hs ↦ by simp [f_ext, max_eq_right hs]⟩)
  have hL_eq : L = 1 := by
    refine le_antisymm hL_le1 (not_lt.mp fun hlt1 ↦ ?_)
    have h_m1_lt : -1 < u (s₁ + 1) :=
      lt_of_le_of_lt (hu_ge_m1 s₁ hs₁_mem le_rfl)
        (hu_strict (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith))
    let κ : ℝ := 4 * (1 + u (s₁ + 1)) * (1 - L) * (1 - v)
    have hκ_pos : 0 < κ := by
      dsimp [κ]; exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
        (by linarith [hv.2])
    have hlin_mono : MonotoneOn (fun s ↦ u s - κ * s) (Ici (s₁ + 1)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (s₁ + 1))
        (fun s hs ↦ ((hd_s s (hs_mem_I_s s (by linarith [hs₁_mem.1, hs.out]))).1.sub
          ((hasDerivAt_id' s).const_mul κ)).continuousAt.continuousWithinAt)
        (f' := fun s ↦ u' s - κ) (fun s hs ↦ ?_) fun s hs ↦ ?_
      · have hs' := hs_mem_I_s s (by linarith [hs₁_mem.1, (interior_subset hs).out])
        exact ((hd_s s hs').1.sub ((hasDerivAt_id' s).const_mul κ)).hasDerivWithinAt.congr_deriv
          (by ring)
      · have hsg : s₁ + 1 ≤ s := interior_subset hs
        have hs' := hs_mem_I_s s (by linarith [hs₁_mem.1])
        have hmem := (hγ_prop (t₀ - s) hs'.2).1
        have hU := lrsInvariant_pos_of_mem_lrs1Set5 hmem
        have hlow : u (s₁ + 1) ≤ u s :=
          hu_strict.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hsg
        have hhi : u s ≤ L := by
          simpa [f_ext, max_eq_right (by linarith : s₁ ≤ s)] using le_ciSup hf_bdd s
        have hhid : u' s = 4 * (1 + u s) * (1 - u s) * (1 - v * u s) + 3 * U s := by
          dsimp [u', U]; rw [lrsInvariant_apply]; ring
        have h1 : 1 + u (s₁ + 1) ≤ 1 + u s := by linarith
        have h2 : 1 - L ≤ 1 - u s := by linarith
        have h3 : 1 - v ≤ 1 - v * u s := by nlinarith [hv.1, hL_le1]
        have hmul1 : (1 + u (s₁ + 1)) * (1 - L) ≤ (1 + u s) * (1 - u s) :=
          mul_le_mul h1 h2 (by linarith) (by linarith)
        have hmul2 : (1 + u (s₁ + 1)) * (1 - L) * (1 - v) ≤
            (1 + u s) * (1 - u s) * (1 - v * u s) :=
          mul_le_mul hmul1 h3 (by linarith [hv.2]) (mul_nonneg (by linarith) (by linarith))
        dsimp [κ]; linarith
    let s_bad : ℝ := s₁ + 1 + max 0 ((1 - u (s₁ + 1) + 1) / κ)
    have hmax0 : 0 ≤ max 0 ((1 - u (s₁ + 1) + 1) / κ) := le_max_left _ _
    have hle := hlin_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_add_of_nonneg_right hmax0))
      (le_add_of_nonneg_right hmax0)
    have hκ_ge : 1 - u (s₁ + 1) + 1 ≤ κ * (s_bad - (s₁ + 1)) := by
      rw [mul_comm κ, ← div_le_iff₀ hκ_pos]
      simp only [s_bad, add_sub_cancel_left, le_max_right]
    have hu_bad := hu_lt_1 s_bad (hs_mem_I_s s_bad (by linarith [hs₁_mem.1, hmax0]))
      (by linarith [hmax0])
    linarith
  have hu_one : Tendsto u atTop (𝓝 1) := hL_eq ▸ hu_lim_s
  have hv_lt : v < 1 / 4 := by
    by_contra hv_ge
    push Not at hv_ge
    rcases hv_ge.lt_or_eq with hv_gt | hv_eq
    · obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp
        (hu_one.eventually (Ioi_mem_nhds (show max (1 / (4 * v)) 0 < 1 from
          max_lt ((div_lt_one (by linarith [hv.1] : 0 < 4 * v)).mpr (by linarith)) zero_lt_one)))
      let s₂ : ℝ := max s₁ S₂
      have hs₂_1 : s₁ ≤ s₂ := le_max_left _ _
      have hs₂_mem := hs_mem_I_s s₂ (hs₁_mem.1.trans hs₂_1)
      have hU_mono : MonotoneOn U (Ici s₂) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s₂)
          (fun s hs ↦ (hd_s s (hs_mem_I_s s (hs₁_mem.1.trans
            (hs₂_1.trans hs)))).2.2.2.continuousAt.continuousWithinAt)
          (f' := U') (fun s hs ↦ (hd_s s (hs_mem_I_s s (hs₁_mem.1.trans
            (hs₂_1.trans (interior_subset hs))))).2.2.2.hasDerivWithinAt)
          fun s hs ↦ ?_
        have hsg : s₂ ≤ s := interior_subset hs
        have hgt := mem_Ioi.mp (hS₂ s ((le_max_right s₁ S₂).trans hsg))
        have hu4v : 1 ≤ 4 * v * u s := by
          have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hgt.le)
            (by linarith [hv.1] : 0 ≤ 4 * v)
          rwa [mul_one_div_cancel (by linarith [hv.1])] at this
        have hupos : 0 ≤ u s := (le_max_right _ _).trans hgt.le
        have hUpos := lrsInvariant_pos_of_mem_lrs1Set5
          (hγ_prop (t₀ - s) (hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hsg))).2).1
        dsimp [U']; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hUpos.le
      let c₀ : ℝ := 3 * U s₂
      have hc₀_pos : 0 < c₀ :=
        mul_pos (by norm_num) (lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop (t₀ - s₂) hs₂_mem.2).1)
      have hlin : MonotoneOn (fun s ↦ u s - c₀ * s) (Ici s₂) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s₂)
          (fun s hs ↦ ((hd_s s (hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hs)))).1.sub
            ((hasDerivAt_id' s).const_mul c₀)).continuousAt.continuousWithinAt)
          (f' := fun s ↦ u' s - c₀)
          (fun s hs ↦ ((hd_s s (hs_mem_I_s s (hs₁_mem.1.trans
            (hs₂_1.trans (interior_subset hs))))).1.sub
            ((hasDerivAt_id' s).const_mul c₀)).hasDerivWithinAt.congr_deriv (by ring))
          fun s hs ↦ ?_
        have hsg : s₂ ≤ s := interior_subset hs
        have hsI := hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hsg))
        have hU_ge : U s₂ ≤ U s := hU_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hsg) hsg
        have hu1 := hu_ge_m1 s hsI (hs₂_1.trans hsg)
        have hu2 := hu_lt_1 s hsI (hs₂_1.trans hsg)
        have hid : u' s = 4 * (1 - u s ^ 2) * (1 - v * u s) + 3 * U s := by
          dsimp [u', U]; rw [lrsInvariant_apply]; ring
        have h1u : 0 ≤ 1 - u s ^ 2 := by nlinarith
        have hvu : 0 ≤ 1 - v * u s := by nlinarith [hv.1, hv.2]
        rw [hid]; dsimp [c₀]; linarith [mul_nonneg h1u hvu]
      let s_bad : ℝ := s₂ + max 0 ((1 - u s₂ + 1) / c₀)
      have hle := hlin (b := s_bad) (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (le_add_of_nonneg_right (le_max_left _ _)))
        (le_add_of_nonneg_right (le_max_left _ _))
      have hc_ge : 1 - u s₂ + 1 ≤ c₀ * (s_bad - s₂) := by
        rw [mul_comm c₀, ← div_le_iff₀ hc₀_pos]
        simp only [s_bad, add_sub_cancel_left, le_max_right]
      have hu_bad := hu_lt_1 s_bad (hs_mem_I_s s_bad (hs₁_mem.1.trans (hs₂_1.trans
        (le_add_of_nonneg_right (le_max_left _ _)))))
        (hs₂_1.trans (le_add_of_nonneg_right (le_max_left _ _)))
      linarith
    · obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp
        (hu_one.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
      let s₂ : ℝ := max s₁ S₂
      have hs₂_1 : s₁ ≤ s₂ := le_max_left _ _
      have hs₂_mem := hs_mem_I_s s₂ (hs₁_mem.1.trans hs₂_1)
      have hw_le : ∀ s ≥ s₂, w s ≤ w s₂ * Real.exp (-2 * (s - s₂)) := fun s hs ↦
        exp_le_of_hasDerivAt_le_mul_Ico (c := -2) (mem_Ici.mpr le_rfl) ordConnected_Ici
          (fun τ hτ ↦ (hd_s τ (hs_mem_I_s τ (hs₁_mem.1.trans (hs₂_1.trans hτ)))).2.1)
          (fun τ hτ _ ↦ by
            have hu_gt := mem_Ioi.mp (hS₂ τ ((le_max_right s₁ S₂).trans hτ))
            have hu_lt := hu_lt_1 τ (hs_mem_I_s τ (hs₁_mem.1.trans (hs₂_1.trans hτ)))
              (hs₂_1.trans hτ)
            have hw_pos := (hγ_prop _ (hs_mem_I_s τ
              (hs₁_mem.1.trans (hs₂_1.trans hτ))).2).1.2.2.1
            have hquad : 0 ≤ (1 - u τ) * (u τ - 1 / 2) := by
              nlinarith
            have hrate : 4 * (v * u τ - 1) * u τ ≤ -2 := by rw [← hv_eq]; nlinarith
            exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring))
          s hs hs
      have hU_lb : ∀ s ≥ s₂, U s₂ * Real.exp (-(2 * w s₂ ^ 2) / 4) ≤ U s := by
        refine lower_bound_of_log_deriv_ge_neg_exp_Ici (by norm_num)
          (by positivity)
          (fun s hs ↦ lrsInvariant_pos_of_mem_lrs1Set5
            (hγ_prop _ (hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hs))).2).1)
          (fun s hs ↦ (hd_s s (hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hs)))).2.2.2)
          fun s hs ↦ ?_
        have hsI := hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hs))
        have hu_gt := mem_Ioi.mp (hS₂ s ((le_max_right s₁ S₂).trans hs))
        have hu_lt := hu_lt_1 s hsI (hs₂_1.trans hs)
        have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hsI.2).1
        have hw_sq : w s ^ 2 ≤ w s₂ ^ 2 * Real.exp (-4 * (s - s₂)) := by
          have hp := pow_le_pow_left₀ (hγ_prop _ hsI.2).1.2.2.1.le (hw_le s hs) 2
          rw [mul_pow, ← Real.exp_nat_mul] at hp
          simpa only [show (2 : ℕ) * (-2 * (s - s₂)) = -4 * (s - s₂) by push_cast; ring] using hp
        have h1mu : 1 - u s ≤ w s ^ 2 := by
          have hU' := hU_pos
          rw [lrsInvariant_apply] at hU'
          dsimp [u, w] at *; nlinarith
        have hrate : -(2 * w s₂ ^ 2) * Real.exp (-4 * (s - s₂)) ≤ 2 * u s * (4 * v * u s - 1) := by
          rw [← hv_eq]
          have : 2 * u s * (4 * (1 / 4 : ℝ) * u s - 1) = -2 * u s * (1 - u s) := by ring
          rw [this]
          have hstep : u s * (1 - u s) ≤ w s ^ 2 := by nlinarith
          nlinarith [sq_nonneg (w s₂), Real.exp_pos (-4 * (s - s₂))]
        have := mul_le_mul_of_nonneg_right hrate hU_pos.le
        dsimp [U']; linarith
      let c₀ : ℝ := 3 * (U s₂ * Real.exp (-(2 * w s₂ ^ 2) / 4))
      have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (mul_pos
        (lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hs₂_mem.2).1) (Real.exp_pos _))
      have hlin : MonotoneOn (fun s ↦ u s - c₀ * s) (Ici s₂) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s₂)
          (fun s hs ↦ ((hd_s s (hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hs)))).1.sub
            ((hasDerivAt_id' s).const_mul c₀)).continuousAt.continuousWithinAt)
          (f' := fun s ↦ u' s - c₀)
          (fun s hs ↦ ((hd_s s (hs_mem_I_s s (hs₁_mem.1.trans
            (hs₂_1.trans (interior_subset hs))))).1.sub
            ((hasDerivAt_id' s).const_mul c₀)).hasDerivWithinAt.congr_deriv (by ring))
          fun s hs ↦ ?_
        have hsg : s₂ ≤ s := interior_subset hs
        have hsI := hs_mem_I_s s (hs₁_mem.1.trans (hs₂_1.trans hsg))
        have hu1 := hu_ge_m1 s hsI (hs₂_1.trans hsg)
        have hu2 := hu_lt_1 s hsI (hs₂_1.trans hsg)
        have hid : u' s = 4 * (1 - u s ^ 2) * (1 - v * u s) + 3 * U s := by
          dsimp [u', U]; rw [lrsInvariant_apply]; ring
        have h1u : 0 ≤ 1 - u s ^ 2 := by nlinarith
        have hvu : 0 ≤ 1 - v * u s := by nlinarith [hv.1, hv.2]
        rw [hid]; dsimp [c₀]; linarith [hU_lb s hsg, mul_nonneg h1u hvu]
      let s_bad : ℝ := s₂ + max 0 ((1 - u s₂ + 1) / c₀)
      have hle := hlin (b := s_bad) (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (le_add_of_nonneg_right (le_max_left _ _)))
        (le_add_of_nonneg_right (le_max_left _ _))
      have hc_ge : 1 - u s₂ + 1 ≤ c₀ * (s_bad - s₂) := by
        rw [mul_comm c₀, ← div_le_iff₀ hc₀_pos]
        simp only [s_bad, add_sub_cancel_left, le_max_right]
      have hu_bad := hu_lt_1 s_bad (hs_mem_I_s s_bad (hs₁_mem.1.trans (hs₂_1.trans
        (le_add_of_nonneg_right (le_max_left _ _)))))
        (hs₂_1.trans (le_add_of_nonneg_right (le_max_left _ _)))
      linarith
  have hu_bot : Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) := by
    have hshift : Tendsto (fun t : ℝ ↦ t₀ - t) atBot atTop :=
      (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds).congr fun t ↦ by ring
    exact (hu_one.comp hshift).congr fun t ↦ by simp [u]
  obtain ⟨hw_bot, hz_bot, hw4_bot, hα_empty⟩ := lrs1Set5_backward_w_z_of_tendsto (t₀ := t₀) hv
    ⟨le_rfl, one_lt_one_div hv.1 hv.2⟩ (fun t _ ↦ hγ_prop t (by simp [hI_eq_univ])) hu_bot
  exact ⟨hv_lt, hI_eq_univ, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩

/-- **Critical and supercritical universal backward blowup (`v ∈ [1 / 4, 1)`)**:
for every `v ∈ [1 / 4, 1)`, `t₀ : ℝ`, and `y₀ ∈ LRS1Set5`, the maximal solution `(Ioi T_min, γ)`
blows up at a finite backward time `T_min < t₀` (`(γ t 0 → +∞ ∨ γ t 0 → -∞)` and
`γ t 2, γ t 3, γ t 4 → +∞` as `t → T_min⁺`), so no backward-global solution on `Iic t₀` exists. -/
theorem lrs1Set5_backward_critical_supercritical {v : ℝ} (hv : v ∈ Ico (1 / 4) 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5) :
    ∃ (T_min : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
      T_min < t₀ ∧ γ t₀ = y₀ ∧ IsSolution5On v γ (Ioi T_min) ∧
      (∀ t ∈ Ioi T_min, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      (Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∨
        Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atBot) ∧
      Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop ∧
      (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
        δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ Ioi T_min ∧ EqOn δ γ I') := by
  have hv01 : v ∈ Ioo 0 1 := ⟨by linarith [hv.1], hv.2⟩
  obtain ⟨I, γ, _, hI_ord, hIci, hγt₀, hγ_sol, hγ_prop, hI_form, hescape, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 t₀ hy₀
  have hmax1 : max 1 (1 / (4 * v)) = 1 :=
    max_eq_left ((div_le_one (by linarith [hv.1])).mpr (by linarith [hv.1]))
  have h_of_ge_neg1 : ∀ t₁ ∈ I, t₁ ≤ t₀ → -1 ≤ γ t₁ 0 → ∃ t₂ ∈ I, t₂ ≤ t₁ ∧ 1 ≤ γ t₂ 0 := by
    intro t₁ ht₁I ht₁_le hge_neg1
    by_contra hlt_one
    push Not at hlt_one
    obtain ⟨hv_lt, -⟩ := lrs1Set5_backward_mid_strip hv01 hI_ord ht₁_le ht₁I hI_form hγ_prop
      hescape hge_neg1 fun t ht hle ↦ hlt_one t ht hle
    linarith [hv.1]
  have finish_from_right : ∀ t₂ ∈ I, t₂ ≤ t₀ → 1 ≤ γ t₂ 0 →
      ∃ (T_min : ℝ) (γ' : ℝ → EuclideanSpace ℝ (Fin 5)),
        T_min < t₀ ∧ γ' t₀ = y₀ ∧ IsSolution5On v γ' (Ioi T_min) ∧
        (∀ t ∈ Ioi T_min, γ' t ∈ LRS1Set5 ∧ HasDerivAt γ' (bianchi5VF v (γ' t)) t) ∧
        (Tendsto (fun t ↦ γ' t 0) (𝓝[>] T_min) atTop ∨
          Tendsto (fun t ↦ γ' t 0) (𝓝[>] T_min) atBot) ∧
        Tendsto (fun t ↦ γ' t 2) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ' t 3) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ' t 4) (𝓝[>] T_min) atTop ∧
        (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ Ioi T_min ∧ EqOn δ γ' I') := by
    intro t₂ ht₂I ht₂_le hge1
    obtain ⟨T_min, hT_lt, hI_eq, -, -, hu_top, hw_top, hz_top, hw4_top⟩ :=
      lrs1Set5_backward_rightCone_blowup hv01 hI_ord ht₂_le ht₂I hI_form hγ_prop hescape
        (hmax1.symm ▸ hge1)
    exact ⟨T_min, γ, hT_lt, hγt₀, hI_eq ▸ hγ_sol, hI_eq ▸ hγ_prop,
      Or.inl hu_top, hw_top, hz_top, hw4_top,
      fun I' δ hI'_conv ht₀I' hδ0 hδ ↦ by simpa [hI_eq] using huniq I' δ hI'_conv ht₀I' hδ0 hδ⟩
  rcases lt_or_ge (γ t₀ 0) (-1) with _ | hge_m1
  · rcases lrs1Set5_backward_leftCone_dichotomy hv01 hI_ord (hIci le_rfl) hI_form hγ_prop
        hescape with ⟨t₁, ht₁I, ht₁_le, hge1⟩ |
        ⟨T_min, hT_lt, hI_eq, -, hu_bot, hw_top, hz_top, hw4_top⟩
    · obtain ⟨t₂, ht₂I, ht₂_le, hge1'⟩ := h_of_ge_neg1 t₁ ht₁I ht₁_le hge1
      exact finish_from_right t₂ ht₂I (ht₂_le.trans ht₁_le) hge1'
    · exact ⟨T_min, γ, hT_lt, hγt₀, hI_eq ▸ hγ_sol, hI_eq ▸ hγ_prop,
        Or.inr hu_bot, hw_top, hz_top, hw4_top,
        fun I' δ hI'_conv ht₀I' hδ0 hδ ↦ by simpa [hI_eq] using huniq I' δ hI'_conv ht₀I' hδ0 hδ⟩
  · obtain ⟨t₂, ht₂I, ht₂_le, hge1'⟩ := h_of_ge_neg1 t₀ (hIci le_rfl) le_rfl hge_m1
    exact finish_from_right t₂ ht₂I ht₂_le hge1'

end MidStripAndCriticalSupercritical

/-! ### 3. Sub-Quarter (`v ∈ (0, 1 / 4)`) Fiber Parametrization and Basin Classification -/

section SubQuarterBasins

/-- Minimum valid positive coordinate `N₁` on the `LRS1Set5` fiber over `Σ₊ = u`. -/
noncomputable def lrs1MinN1 (u : ℝ) : ℝ :=
  if |u| ≤ 1 then Real.sqrt (1 - u ^ 2) else 0

/-- Unapplied definition of `lrs1MinN1`. -/
theorem lrs1MinN1_def :
    lrs1MinN1 = fun u : ℝ ↦ if |u| ≤ 1 then Real.sqrt (1 - u ^ 2) else 0 := by rfl

/-- Nonnegativity of `lrs1MinN1`. -/
theorem lrs1MinN1_nonneg (u : ℝ) : 0 ≤ lrs1MinN1 u := by
  dsimp [lrs1MinN1]; split_ifs <;> positivity

/-- Characterization of `lrs1MinN1 u < w`: equivalent to `0 < w ∧ 1 < u ^ 2 + w ^ 2`. -/
theorem lrs1MinN1_lt_iff {u w : ℝ} : lrs1MinN1 u < w ↔ 0 < w ∧ 1 < u ^ 2 + w ^ 2 := by
  dsimp [lrs1MinN1]
  split_ifs with hu
  · have h1u : 0 ≤ 1 - u ^ 2 := by obtain ⟨h1, h2⟩ := abs_le.mp hu; nlinarith
    constructor
    · intro hw
      have hw_pos : 0 < w := lt_of_le_of_lt (Real.sqrt_nonneg _) hw
      have hsq : 1 - u ^ 2 < w ^ 2 := by
        calc 1 - u ^ 2 = Real.sqrt (1 - u ^ 2) ^ 2 := (Real.sq_sqrt h1u).symm
          _ < w ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - u ^ 2)]) hw
      exact ⟨hw_pos, by linarith⟩
    · rintro ⟨hw_pos, hU⟩
      rw [← Real.sqrt_sq hw_pos.le]
      exact Real.sqrt_lt_sqrt h1u (by linarith)
  · push Not at hu
    have hu2 : 1 < u ^ 2 := by rcases lt_abs.mp hu with h | h <;> nlinarith
    exact ⟨fun hw ↦ ⟨hw, by nlinarith [sq_nonneg w]⟩, fun h ↦ h.1⟩

/-- Canonical `LRS1Set5` point with prescribed `(Σ₊, N₁) = (u, w)` (valid for `w > lrs1MinN1 u`). -/
noncomputable def lrs1Point (u w : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![u, 0, w, (u ^ 2 + w ^ 2 - 1) / (4 * w), (u ^ 2 + w ^ 2 - 1) / (4 * w)]

/-- Evaluation lemmas for `lrs1Point`. -/
@[simp, grind =] theorem lrs1Point_zero (u w : ℝ) : lrs1Point u w 0 = u := by
  simp [lrs1Point]
@[simp, grind =] theorem lrs1Point_one (u w : ℝ) : lrs1Point u w 1 = 0 := by
  simp [lrs1Point]
@[simp, grind =] theorem lrs1Point_two (u w : ℝ) : lrs1Point u w 2 = w := by
  simp [lrs1Point]
@[simp, grind =] theorem lrs1Point_three (u w : ℝ) :
    lrs1Point u w 3 = (u ^ 2 + w ^ 2 - 1) / (4 * w) := by simp [lrs1Point]
@[simp, grind =] theorem lrs1Point_four (u w : ℝ) :
    lrs1Point u w 4 = (u ^ 2 + w ^ 2 - 1) / (4 * w) := by simp [lrs1Point]

/-- Membership of `lrs1Point u w` in `LRS1Set5` whenever `lrs1MinN1 u < w`. -/
theorem lrs1Point_mem {u w : ℝ} (hw : lrs1MinN1 u < w) : lrs1Point u w ∈ LRS1Set5 := by
  rcases lrs1MinN1_lt_iff.mp hw with ⟨hw_pos, hU⟩
  refine ⟨?_, by simp, by simp [hw_pos], by simp, ?_⟩
  · simp [constraint5_def, sigmaSq5_def, omegaK5_def]
    field_simp [hw_pos.ne']; ring
  · change 0 < lrs1Point u w 3
    rw [lrs1Point_three]
    exact div_pos (by linarith) (by linarith)

/-- Every point `y ∈ LRS1Set5` equals `lrs1Point (y 0) (y 2)` and satisfies `lrs1MinN1 (y 0) < y 2`.
-/
theorem lrs1Point_eq_of_mem_lrs1Set5 {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ LRS1Set5) :
    lrs1MinN1 (y 0) < y 2 ∧ y = lrs1Point (y 0) (y 2) := by
  have hU := lrsInvariant_pos_of_mem_lrs1Set5 hy
  rw [lrsInvariant_apply] at hU
  have hmin : lrs1MinN1 (y 0) < y 2 := lrs1MinN1_lt_iff.mpr ⟨hy.2.2.1, by linarith⟩
  exact ⟨hmin, lrs1Set5_eq_of_coords_eq hy (lrs1Point_mem hmin) (by simp) (by simp)⟩

/-- Continuity of `w ↦ lrs1Point u w` on `Ioi (lrs1MinN1 u)`. -/
theorem continuousOn_lrs1Point (u : ℝ) :
    ContinuousOn (lrs1Point u) (Ioi (lrs1MinN1 u)) := by
  refine continuousOn_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · simpa using continuousOn_const
  · simpa using continuousOn_const
  · change ContinuousOn (fun w ↦ lrs1Point u w 2) (Ioi (lrs1MinN1 u))
    simp only [lrs1Point_two]
    exact continuousOn_id
  · have hfn : (fun w ↦ lrs1Point u w 3) = fun w ↦ (u ^ 2 + w ^ 2 - 1) / (4 * w) := by
      ext w; simp
    change ContinuousOn (fun w ↦ lrs1Point u w 3) (Ioi (lrs1MinN1 u))
    rw [hfn]
    refine ((continuousOn_const.add (continuousOn_id.pow 2)).sub continuousOn_const).div
      (continuousOn_const.mul continuousOn_id) fun w hw ↦ ?_
    exact mul_ne_zero (by norm_num) (lt_of_le_of_lt (lrs1MinN1_nonneg u) hw).ne'
  · have hfn : (fun w ↦ lrs1Point u w 4) = fun w ↦ (u ^ 2 + w ^ 2 - 1) / (4 * w) := by
      ext w; simp
    change ContinuousOn (fun w ↦ lrs1Point u w 4) (Ioi (lrs1MinN1 u))
    rw [hfn]
    refine ((continuousOn_const.add (continuousOn_id.pow 2)).sub continuousOn_const).div
      (continuousOn_const.mul continuousOn_id) fun w hw ↦ ?_
    exact mul_ne_zero (by norm_num) (lt_of_le_of_lt (lrs1MinN1_nonneg u) hw).ne'

end SubQuarterBasins

end Papers.arxiv_2603_13104
