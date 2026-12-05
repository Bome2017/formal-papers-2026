module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import Papers.arxiv_2605_07198.EnergyConvergence
public import Papers.arxiv_2605_07198.PlanarODE
public import Papers.arxiv_2605_07198.PoincareChartU1
public import Papers.arxiv_2605_07198.PoincareChartU2
public import Papers.arxiv_2605_07198.PositiveUnboundedWaves

import PaperLib.Analysis.ODE.DampedOscillation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr

/-!
# Sign-Changing Unbounded Traveling Waves, Underdamped Oscillation, and Symmetric Orbits

Formalizes Theorem `\label{thm:UBTW2}`, the global connecting-orbit symmetry discussion in
Subsection `\label{sub:UBTW-dyn6}` (`E_4, E_5, E_7 → E_0` via `\label{eq:UBTW-dyn3}`), and the
proof of Theorem `\label{thm:UBTW2}` in Subsection `\label{sub:UBTW-pro2}` of Yu Ichida's
preprint *"Minimal speed of unbounded traveling wave solutions for a 1D reaction-diffusion
equation and their relationship with the dynamics at infinity"* (`arXiv:2605.07198v1`) under
standard Lean axioms.

## Main declarations

* `not_exists_literal_turning_zero`, `sourceThmUBTW2TurningPointErratum_witness`: disproof of
  the literal printed condition `\phi(\xi^*) = 0` in `\label{thm:UBTW2}`(ii-2).
* `tendsto_energy_atBot_atTop_of_isProfileSolution_ne_zero`,
  `not_forall_nonneg_atBot_of_lt_minimalSpeed`, `not_forall_nonpos_atBot_of_lt_minimalSpeed`,
  `oscillating_atBot_of_isProfileSolution_ne_zero`,
  `exists_oscillating_unbounded_wave_of_lt_minimalSpeed`: underdamped infinite oscillation with
  unbounded positive peaks and negative troughs as `\xi → -∞` for `0 < c < minimalSpeed s`
  (`\label{thm:UBTW2}`(i)).
* `signChangingWave`, `signChangingWave_mem_positiveFastWedge_of_neg`,
  `signChangingWave_tendsto_atBot_atTop`, `signChangingWave_tendsto_asympSlopeMinus`,
  `signChangingWave_neg_of_pos`, `signChangingWave_eq_zero_iff`,
  `existsUnique_deriv_signChangingWave_eq_zero`,
  `existsUnique_turningPoint_signChangingWave`, `signChangingWave_not_translate`: continuum
  family of sign-changing unbounded waves with a unique negative turning point for
  `minimalSpeed s ≤ c` (`\label{thm:UBTW2}`(ii) repaired).
* `exists_negative_unbounded_waves_chartU2`: symmetric negative monotone unbounded waves
  converging to `E_4`, `E_5` (for `c > minimalSpeed s`) and `E_7` (for `c = minimalSpeed s`) in
  Poincaré chart `\overline{U}_2`.
* `sign_changing_unbounded_waves`: headline theorem `\label{thm:UBTW2}` (repaired).

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Theorem `\label{thm:UBTW2}`,
Subsection 3.5, and Subsection 4.2.

## Formalization Notes

* Theorem `\label{thm:UBTW2}`(ii-2) (`arXiv:2605.07198v1`, line 288): the printed condition
  `\phi(\xi^*) = 0` is incompatible with `\phi'(\xi) > 0` on `(\xi^*, +∞)` and
  `\lim_{\xi → +∞} \phi(\xi) = 0`, as established by `not_exists_literal_turning_zero` and
  `sourceThmUBTW2TurningPointErratum_witness`. The proof in Subsection `\label{sub:UBTW-pro2}`
  (line 765) confirms that `\xi^*` is the unique point where `\psi(\xi^*) = \phi'(\xi^*) = 0`
  (with `\phi(\xi^*) < 0`), formalized in `existsUnique_turningPoint_signChangingWave` and
  `sign_changing_unbounded_waves`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_07198

/-! ### 1. Disproof of the Literal Printed Turning-Point Zero Condition -/

section TurningPointErratum

/-- No differentiable profile `φ` converging to `0` at `+∞` can vanish at `ξ_star` while having
strictly positive derivative on `(ξ_star, +∞)`. -/
theorem not_exists_literal_turning_zero {φ : ℝ → ℝ} {ξ_star : ℝ} (hdiff : Differentiable ℝ φ)
    (hlim : Tendsto φ atTop (𝓝 0)) (hz : φ ξ_star = 0)
    (hpos : ∀ ξ > ξ_star, 0 < deriv φ ξ) : False := by
  have hmono : StrictMonoOn φ (Ici ξ_star) :=
    strictMonoOn_of_deriv_pos (convex_Ici ξ_star) hdiff.continuous.continuousOn fun ξ hξ ↦
      hpos ξ (by simpa [interior_Ici] using hξ)
  have hgt : 0 < φ (ξ_star + 1) :=
    hz ▸ hmono self_mem_Ici (by linarith : ξ_star ≤ ξ_star + 1) (lt_add_one ξ_star)
  have hle : φ (ξ_star + 1) ≤ 0 := ge_of_tendsto hlim
    ((eventually_ge_atTop (ξ_star + 1)).mono fun ξ hξ ↦
      hmono.monotoneOn (by linarith : ξ_star ≤ ξ_star + 1) (by linarith : ξ_star ≤ ξ) hξ)
  linarith

/-- Concrete witness at `s = 1`, `c = 2` (`c = minimalSpeed 1`) refuting the literal printed
condition `φ ξ_star = 0` when combined with `deriv φ ξ > 0` for `ξ > ξ_star` and
`Tendsto φ atTop (𝓝 0)`. -/
theorem sourceThmUBTW2TurningPointErratum_witness :
    0 < (1 : ℝ) ∧ minimalSpeed 1 ≤ 2 ∧
      ¬ ∃ (φ : ℝ → ℝ) (ξ_star : ℝ), IsProfileSolution 1 2 φ ∧ Tendsto φ atTop (𝓝 0) ∧
        (∀ ξ < ξ_star, deriv φ ξ < 0) ∧ φ ξ_star = 0 ∧ (∀ ξ > ξ_star, 0 < deriv φ ξ) := by
  refine ⟨zero_lt_one, by rw [minimalSpeed_def, Real.sqrt_one, div_one], ?_⟩
  rintro ⟨φ, ξ_star, hφ, hlim, _, hz, hpos⟩
  exact not_exists_literal_turning_zero (hφ.contDiff.differentiable (by norm_num)) hlim hz hpos

end TurningPointErratum

/-! ### 2. Underdamped Infinite Oscillation (`0 < c < minimalSpeed s`) -/

section UnderdampedOscillation

/-- For `c > 0` and `s > 0`, the mechanical energy `energy s (φ ξ, deriv φ ξ)` along any
non-zero profile solution `φ` diverges to `+∞` as `ξ → -∞`. -/
theorem tendsto_energy_atBot_atTop_of_isProfileSolution_ne_zero {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) :
    Tendsto (fun ξ ↦ energy s (φ ξ, deriv φ ξ)) atBot atTop := by
  have hanti : Antitone (fun ξ ↦ energy s (φ ξ, deriv φ ξ)) := by
    intro a b hab; dsimp only
    rw [eq_planarSol_of_isProfileSolution hs hφ a, eq_planarSol_of_isProfileSolution hs hφ b]
    exact antitone_energy_planarSol hc.le hs (φ 0, deriv φ 0) hab
  rw [tendsto_atBot_atTop]
  intro B
  by_contra hnot
  have hall_lt : ∀ b : ℝ, energy s (φ b, deriv φ b) < B := fun b ↦
    lt_of_not_ge fun hge ↦ hnot ⟨b, fun ξ hξ ↦ hge.trans (hanti hξ)⟩
  let E0 := max B 0
  let C := max ((2 * (2 * s ^ 2 * E0 + Real.log 2 - 1 / 2)) / s) 0
  have hbd : ∀ ξ ≤ 0, |φ ξ| ≤ Real.sqrt C := fun ξ _ ↦ by
    have hpot_le : potential s (φ ξ) ≤ E0 := by
      have hE : energy s (φ ξ, deriv φ ξ) ≤ E0 := (hall_lt ξ).le.trans (le_max_left _ _)
      linarith [energy_apply s (φ ξ, deriv φ ξ), sq_nonneg (deriv φ ξ)]
    have hlb := (potential_lower_bound hs (φ ξ)).trans hpot_le
    rw [div_le_iff₀ (by positivity)] at hlb
    exact Real.abs_le_sqrt (le_max_of_le_left ((le_div_iff₀ hs).mpr (by linarith)))
  obtain ⟨ξ₀, hξ₀⟩ := hne
  exact hξ₀ (bounded_atBot_eq_zero_of_isProfileSolution hc hs hφ ⟨Real.sqrt C, hbd⟩ ξ₀)

private lemma not_forall_nonneg_Iic_zero_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) (hnonneg : ∀ ξ ≤ 0, 0 ≤ φ ξ) : False := by
  have hpos_neg : ∀ ξ < 0, 0 < φ ξ := fun ξ hξ ↦
    lt_of_le_of_ne (hnonneg ξ hξ.le) fun hz ↦ by
      have hmin : IsLocalMin φ ξ :=
        Filter.eventually_of_mem (Iio_mem_nhds hξ) fun y hy ↦ by
          rw [← hz]; exact hnonneg y hy.le
      obtain ⟨ξ₀, hξ₀⟩ := hne
      exact hξ₀ (isProfileSolution_eq_zero_of_pair_zero hs hφ hz.symm hmin.deriv_eq_zero ξ₀)
  have hderiv_nonpos : ∀ ξ < 0, deriv φ ξ ≤ 0 := fun ξ₀ hξ₀ ↦ by
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨ξ₁, hξ₁_lt, hξ₁_le⟩ : ∃ ξ₁ < ξ₀, deriv φ ξ₁ ≤ 0 := by
      by_contra hall; push Not at hall
      have hmono : MonotoneOn φ (Iic ξ₀) :=
        monotoneOn_of_deriv_nonneg (convex_Iic ξ₀) hφ.contDiff.continuous.continuousOn
          (hφ.contDiff.differentiable (by norm_num)).differentiableOn
          fun x hx ↦ (hall x (by simpa [interior_Iic] using hx)).le
      obtain ⟨M₀, hM₀⟩ := (no_finite_blowup_isProfileSolution hφ).1 ξ₀ 0
      have hbd : ∀ ξ ≤ 0, |φ ξ| ≤ max M₀ (φ ξ₀) := fun ξ hξ ↦ by
        rcases le_total ξ ξ₀ with hle | hge
        · rw [abs_of_nonneg (hnonneg ξ hξ)]
          exact le_max_of_le_right (hmono hle self_mem_Iic hle)
        · exact le_max_of_le_left (hM₀ ξ ⟨hge, hξ⟩)
      obtain ⟨z₀, hz₀⟩ := hne
      exact hz₀ (bounded_atBot_eq_zero_of_isProfileSolution hc hs hφ ⟨_, hbd⟩ z₀)
    have hcont_d : Continuous (deriv φ) := hφ.contDiff.continuous_deriv (by norm_num)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_max⟩ :=
      (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_Iic.preimage hcont_d))
        inter_subset_left).exists_isGreatest ⟨ξ₁, ⟨le_rfl, hξ₁_lt.le⟩, hξ₁_le⟩
    have hξ₂_lt : ξ₂ < ξ₀ := lt_of_le_of_ne hξ₂_mem.1.2 fun heq ↦ by
      have : ξ₀ ∈ Icc ξ₁ ξ₀ ∩ (deriv φ) ⁻¹' Iic 0 := heq ▸ hξ₂_mem
      linarith [show deriv φ ξ₀ ≤ 0 from this.2]
    have hpos_on : ∀ y ∈ Ioo ξ₂ ξ₀, 0 < deriv φ y := fun y hy ↦
      lt_of_not_ge fun hle ↦
        hy.1.not_ge (hξ₂_max ⟨⟨hξ₂_mem.1.1.trans hy.1.le, hy.2.le⟩, hle⟩)
    have hdξ₂ : deriv φ ξ₂ = 0 := le_antisymm hξ₂_mem.2 <|
      ge_of_tendsto (hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsGT hξ₂_lt) fun y hy ↦ (hpos_on y hy).le)
    have hdd : HasDerivAt (deriv φ) (-reaction s (φ ξ₂)) ξ₂ := by
      simpa [hdξ₂] using hφ.hasDerivAt_deriv ξ₂
    have hsl : Tendsto (slope (deriv φ) ξ₂) (𝓝[>] ξ₂) (𝓝 (-reaction s (φ ξ₂))) :=
      (hasDerivAt_iff_tendsto_slope.mp hdd).mono_left
        (nhdsWithin_mono ξ₂ fun _ hy ↦ ne_of_gt hy)
    have hge0 : 0 ≤ -reaction s (φ ξ₂) := ge_of_tendsto hsl <|
      eventually_of_mem (Ioo_mem_nhdsGT hξ₂_lt) fun y hy ↦ by
        rw [slope_def_field, hdξ₂, sub_zero]
        exact div_nonneg (hpos_on y hy).le (sub_pos.mpr hy.1).le
    linarith [reaction_pos hs.le (hpos_neg ξ₂ (hξ₂_lt.trans hξ₀))]
  have hanti : AntitoneOn φ (Iic (-1)) :=
    antitoneOn_of_deriv_nonpos (convex_Iic (-1)) hφ.contDiff.continuous.continuousOn
      (hφ.contDiff.differentiable (by norm_num)).differentiableOn fun x hx ↦
        hderiv_nonpos x ((by simpa [interior_Iic] using hx : x < -1).trans (by norm_num))
  have hlim : Tendsto φ atBot atTop := by
    rw [tendsto_atBot_atTop]; intro K
    obtain ⟨M₀, hM₀⟩ := (no_finite_blowup_isProfileSolution hφ).1 (-1) 0
    obtain ⟨ξ₁, hξ₁_le, hgt⟩ :=
      unbounded_atBot_of_isProfileSolution_ne_zero hc hs hφ hne (max K M₀)
    have hξ₁_lt : ξ₁ < -1 := lt_of_not_ge fun hge ↦
      (hM₀ ξ₁ ⟨hge, hξ₁_le⟩).not_gt ((le_max_right K M₀).trans_lt hgt)
    rw [abs_of_pos (hpos_neg ξ₁ (hξ₁_lt.trans (by norm_num)))] at hgt
    exact ⟨ξ₁, fun ξ hξ ↦
      ((le_max_left K M₀).trans hgt.le).trans (hanti (hξ.trans hξ₁_lt.le) hξ₁_lt.le hξ)⟩
  have hc_lt : c < criticalSpeed s := by rwa [← minimalSpeed_eq_criticalSpeed]
  have hsq_lt : c ^ 2 < 4 * (1 / s) := by
    rw [← criticalSpeed_sq hs]; exact sq_lt_sq' (by linarith [criticalSpeed_pos hs]) hc_lt
  let m : ℝ := (c ^ 2 / 4 + 1 / s) / 2
  have hm_gt : c ^ 2 < 4 * m := by dsimp [m]; linarith
  have hm_lt : m < 1 / s := by dsimp [m]; linarith
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp
    (((tendsto_reaction_div_atTop hs).comp hlim).eventually (Ioi_mem_nhds hm_lt))
  let b := min ξ₀ (-1)
  have hb_neg : b < 0 := (min_le_right ξ₀ (-1)).trans_lt (by norm_num)
  let L : ℝ := Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)
  obtain ⟨t, ht_mem, ht0⟩ := ODE.exists_zero_of_underdamped_dampedSecondOrder_deriv (c := c)
    (m := m) (a := b - (L + 1)) (b := b) (q := fun ξ ↦ reaction s (φ ξ) / φ ξ) (u := φ) hm_gt
    (by dsimp [L]; linarith) (fun t ht ↦ (hξ₀ t (ht.2.trans (min_le_left _ _))).le)
    (fun t _ ↦ (hφ.hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (hφ.contDiff.differentiable_deriv_two t).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ by
      rw [div_mul_cancel₀ _ (hpos_neg t (ht.2.trans_lt hb_neg)).ne']; linarith [hφ.eq t])
  exact (hpos_neg t (ht_mem.2.trans hb_neg)).ne' ht0

/-- In the underdamped regime `0 < c < minimalSpeed s`, no non-zero global profile solution can
stay nonnegative on `(-∞, T]` for any `T : ℝ`. -/
theorem not_forall_nonneg_atBot_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) (T : ℝ) : ¬ ∀ ξ ≤ T, 0 ≤ φ ξ := fun hnonneg ↦ by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  exact not_forall_nonneg_Iic_zero_of_lt_minimalSpeed hc hs hlt (hφ.translate T)
    ⟨ξ₀ - T, by simpa [sub_add_cancel] using hξ₀⟩ fun ξ hξ ↦ hnonneg (ξ + T) (by linarith)

/-- In the underdamped regime `0 < c < minimalSpeed s`, no non-zero global profile solution can
stay nonpositive on `(-∞, T]` for any `T : ℝ`. -/
theorem not_forall_nonpos_atBot_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) (T : ℝ) : ¬ ∀ ξ ≤ T, φ ξ ≤ 0 := fun hnonpos ↦ by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  exact not_forall_nonneg_atBot_of_lt_minimalSpeed hc hs hlt hφ.neg
    ⟨ξ₀, neg_ne_zero.mpr hξ₀⟩ T fun ξ hξ ↦ neg_nonneg.mpr (hnonpos ξ hξ)

private lemma exists_localMax_gt_atBot_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) (T : ℝ) {M : ℝ} (hM : 0 < M) :
    (∃ z < T, φ z = 0 ∧ deriv φ z ≠ 0) ∧
      ∃ x_max < T, IsLocalMax φ x_max ∧ deriv φ x_max = 0 ∧ M < φ x_max := by
  have hE := tendsto_energy_atBot_atTop_of_isProfileSolution_ne_zero hc hs hφ hne
  obtain ⟨R, hR⟩ := eventually_atBot.mp (hE.eventually (Ioi_mem_atTop (potential s M)))
  let T₁ := min T R
  have hex_neg : ∀ B : ℝ, ∃ x < B, φ x < 0 := fun B ↦ by
    have hnot := not_forall_nonneg_atBot_of_lt_minimalSpeed hc hs hlt hφ hne (B - 1)
    push Not at hnot; obtain ⟨x, hx, hx_neg⟩ := hnot; exact ⟨x, by linarith, hx_neg⟩
  have hex_pos : ∀ B : ℝ, ∃ x < B, 0 < φ x := fun B ↦ by
    have hnot := not_forall_nonpos_atBot_of_lt_minimalSpeed hc hs hlt hφ hne (B - 1)
    push Not at hnot; obtain ⟨x, hx, hx_pos⟩ := hnot; exact ⟨x, by linarith, hx_pos⟩
  obtain ⟨a, ha_lt, ha_neg⟩ := hex_neg T₁
  obtain ⟨p, hp_lt, hp_pos⟩ := hex_pos a
  obtain ⟨b, hb_lt, hb_neg⟩ := hex_neg p
  have hcont : Continuous φ := hφ.contDiff.continuous
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := intermediate_value_Icc hb_lt.le hcont.continuousOn
    ⟨hb_neg.le, hp_pos.le⟩
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := intermediate_value_Icc' hp_lt.le hcont.continuousOn
    ⟨ha_neg.le, hp_pos.le⟩
  have hz₁_lt_p : z₁ < p := lt_of_le_of_ne hz₁_mem.2 fun e ↦ hp_pos.ne' (e ▸ hz₁_eq)
  have hp_lt_z₂ : p < z₂ := lt_of_le_of_ne hz₂_mem.1 fun e ↦ hp_pos.ne' (e ▸ hz₂_eq)
  have hz₂_lt_T : z₂ < T := (hz₂_mem.2.trans_lt ha_lt).trans_le (min_le_left T R)
  have hz₂_deriv_ne : deriv φ z₂ ≠ 0 := fun hd0 ↦ by
    obtain ⟨ξ₀, hξ₀⟩ := hne
    exact hξ₀ (isProfileSolution_eq_zero_of_pair_zero hs hφ hz₂_eq hd0 ξ₀)
  obtain ⟨x_max, hm_mem, hm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨p, hz₁_lt_p.le, hp_lt_z₂.le⟩ hcont.continuousOn
  have hm_pos : 0 < φ x_max := hp_pos.trans_le (hm_max ⟨hz₁_lt_p.le, hp_lt_z₂.le⟩)
  have hm_oo : x_max ∈ Ioo z₁ z₂ :=
    ⟨lt_of_le_of_ne hm_mem.1 fun e ↦ hm_pos.ne' (e ▸ hz₁_eq),
     lt_of_le_of_ne hm_mem.2 fun e ↦ hm_pos.ne' (e ▸ hz₂_eq)⟩
  have hloc : IsLocalMax φ x_max := hm_max.isLocalMax (Icc_mem_nhds hm_oo.1 hm_oo.2)
  have hdm : deriv φ x_max = 0 := hloc.deriv_eq_zero
  have hm_le_R : x_max ≤ R :=
    (hm_oo.2.trans (hz₂_mem.2.trans_lt ha_lt)).le.trans (min_le_right T R)
  have hpot_lt : potential s M < potential s (φ x_max) := by
    have hER := hR x_max hm_le_R
    rw [energy_apply, hdm] at hER; linarith
  have hM_lt : M < φ x_max := lt_of_not_ge fun hle ↦
    hpot_lt.not_ge ((strictMonoOn_potential_Ici hs).monotoneOn hm_pos.le hM.le hle)
  exact ⟨⟨z₂, hz₂_lt_T, hz₂_eq, hz₂_deriv_ne⟩,
    ⟨x_max, hm_oo.2.trans hz₂_lt_T, hloc, hdm, hM_lt⟩⟩

/-- Every non-zero global profile solution in the underdamped regime `0 < c < minimalSpeed s`
has diverging mechanical energy as `ξ → -∞` and oscillates infinitely many times with
arbitrarily large positive local maxima and negative local minima. -/
theorem oscillating_atBot_of_isProfileSolution_ne_zero {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) :
    Tendsto (fun ξ ↦ energy s (φ ξ, deriv φ ξ)) atBot atTop ∧
      ∀ T : ℝ, ∀ M > 0,
        (∃ z < T, φ z = 0 ∧ deriv φ z ≠ 0) ∧
        (∃ x_max < T, IsLocalMax φ x_max ∧ deriv φ x_max = 0 ∧ M < φ x_max) ∧
        (∃ x_min < T, IsLocalMin φ x_min ∧ deriv φ x_min = 0 ∧ φ x_min < -M) := by
  refine ⟨tendsto_energy_atBot_atTop_of_isProfileSolution_ne_zero hc hs hφ hne,
    fun T M hM ↦ ?_⟩
  obtain ⟨hz, hm_pos⟩ := exists_localMax_gt_atBot_of_lt_minimalSpeed hc hs hlt hφ hne T hM
  obtain ⟨ξ₀, hξ₀⟩ := hne
  obtain ⟨_, x_min, hm_lt, hloc_neg, hd_neg, hgt_neg⟩ :=
    exists_localMax_gt_atBot_of_lt_minimalSpeed hc hs hlt hφ.neg ⟨ξ₀, neg_ne_zero.mpr hξ₀⟩ T hM
  have hmin : IsLocalMin φ x_min := hloc_neg.mono fun x hx ↦ neg_le_neg_iff.mp hx
  have hdm_min : deriv φ x_min = 0 := by
    have hd : deriv (fun x ↦ -φ x) x_min = -deriv φ x_min := (hφ.hasDerivAt x_min).neg.deriv
    linarith
  exact ⟨hz, hm_pos, ⟨x_min, hm_lt, hmin, hdm_min, by linarith⟩⟩

/-- Existence of an unbounded traveling wave solution that converges to `0` at `+∞` and
oscillates infinitely many times with unbounded peaks and troughs as `ξ → -∞` when
`0 < c < minimalSpeed s`. -/
theorem exists_oscillating_unbounded_wave_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hlt : c < minimalSpeed s) :
    ∃ φ : ℝ → ℝ, IsProfileSolution s c φ ∧
      Tendsto φ atTop (𝓝 0) ∧ Tendsto (deriv φ) atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ energy s (φ ξ, deriv φ ξ)) atBot atTop ∧
      ∀ T : ℝ, ∀ M > 0,
        (∃ z < T, φ z = 0 ∧ deriv φ z ≠ 0) ∧
        (∃ x_max < T, IsLocalMax φ x_max ∧ deriv φ x_max = 0 ∧ M < φ x_max) ∧
        (∃ x_min < T, IsLocalMin φ x_min ∧ deriv φ x_min = 0 ∧ φ x_min < -M) := by
  let φ : ℝ → ℝ := fun ξ ↦ (planarSol c s hs (1, 0) ξ).1
  have hφ : IsProfileSolution s c φ := isProfileSolution_fst_planarSol c hs (1, 0)
  have hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0 := ⟨0, by simp [φ, planarSol_zero]⟩
  obtain ⟨htop1, htop2⟩ := isProfileSolution_tendsto_zero_atTop hc hs hφ
  obtain ⟨hE, hosc⟩ := oscillating_atBot_of_isProfileSolution_ne_zero hc hs hlt hφ hne
  exact ⟨φ, hφ, htop1, htop2, hE, hosc⟩

end UnderdampedOscillation

/-! ### 3. Sign-Changing Single-Turning-Point Waves (`minimalSpeed s ≤ c`) -/

section SignChangingFamily

/-- Sign-changing traveling-wave profile `φ(ξ) = (planarSol c s hs (0, ψ₀) ξ).1` normalized by
`φ(0) = 0` and `φ'(0) = ψ₀`. -/
noncomputable def signChangingWave (c s : ℝ) (hs : 0 < s) (ψ₀ ξ : ℝ) : ℝ :=
  (planarSol c s hs (0, ψ₀) ξ).1

/-- Explicit defining equation for `signChangingWave`. -/
theorem signChangingWave_def (c s : ℝ) (hs : 0 < s) (ψ₀ : ℝ) :
    signChangingWave c s hs ψ₀ = fun ξ ↦ (planarSol c s hs (0, ψ₀) ξ).1 := (rfl)

/-- Pointwise evaluation formula for `signChangingWave`. -/
@[simp, grind =] theorem signChangingWave_apply (c s : ℝ) (hs : 0 < s) (ψ₀ ξ : ℝ) :
    signChangingWave c s hs ψ₀ ξ = (planarSol c s hs (0, ψ₀) ξ).1 := (rfl)

/-- Normalization `signChangingWave c s hs ψ₀ 0 = 0`. -/
@[grind =] theorem signChangingWave_zero (c : ℝ) {s : ℝ} (hs : 0 < s) (ψ₀ : ℝ) :
    signChangingWave c s hs ψ₀ 0 = 0 := by
  rw [signChangingWave_apply, planarSol_zero]

/-- `signChangingWave c s hs ψ₀` solves the traveling-wave profile ODE. -/
theorem isProfileSolution_signChangingWave (c : ℝ) {s : ℝ} (hs : 0 < s) (ψ₀ : ℝ) :
    IsProfileSolution s c (signChangingWave c s hs ψ₀) := by
  rw [signChangingWave_def]; exact isProfileSolution_fst_planarSol c hs (0, ψ₀)

/-- First derivative of `signChangingWave c s hs ψ₀` equals the second component of `planarSol`. -/
theorem hasDerivAt_signChangingWave (c : ℝ) {s : ℝ} (hs : 0 < s) (ψ₀ ξ : ℝ) :
    HasDerivAt (signChangingWave c s hs ψ₀) (planarSol c s hs (0, ψ₀) ξ).2 ξ := by
  rw [signChangingWave_def]; exact hasDerivAt_planarSol_fst c hs (0, ψ₀) ξ

/-- Pointwise identity for `deriv (signChangingWave c s hs ψ₀)`. -/
theorem deriv_signChangingWave (c : ℝ) {s : ℝ} (hs : 0 < s) (ψ₀ ξ : ℝ) :
    deriv (signChangingWave c s hs ψ₀) ξ = (planarSol c s hs (0, ψ₀) ξ).2 :=
  (hasDerivAt_signChangingWave c hs ψ₀ ξ).deriv

/-- Initial slope `deriv (signChangingWave c s hs ψ₀) 0 = ψ₀`. -/
@[simp] theorem deriv_signChangingWave_zero (c : ℝ) {s : ℝ} (hs : 0 < s) (ψ₀ : ℝ) :
    deriv (signChangingWave c s hs ψ₀) 0 = ψ₀ := by
  rw [deriv_signChangingWave, planarSol_zero]

/-- Forward convergence of `signChangingWave` and its derivative to `0` as `ξ → +∞` for `c > 0`. -/
theorem signChangingWave_tendsto_zero_atTop {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (ψ₀ : ℝ) :
    Tendsto (signChangingWave c s hs ψ₀) atTop (𝓝 0) ∧
      Tendsto (deriv (signChangingWave c s hs ψ₀)) atTop (𝓝 0) :=
  isProfileSolution_tendsto_zero_atTop hc hs (isProfileSolution_signChangingWave c hs ψ₀)

/-- Backward fast-wedge membership, negativity of `deriv`, and divergence to `+∞` as `ξ → -∞`
for `signChangingWave` when `minimalSpeed s ≤ c` and `ψ₀ < 0`. -/
theorem signChangingWave_mem_positiveFastWedge_of_neg {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) :
    (∀ ξ < 0, (signChangingWave c s hs ψ₀ ξ, deriv (signChangingWave c s hs ψ₀) ξ) ∈
      positiveFastWedge c s) ∧
    (∀ ξ ≤ 0, deriv (signChangingWave c s hs ψ₀) ξ < 0) ∧
    Tendsto (signChangingWave c s hs ψ₀) atBot atTop := by
  let γ := planarSol c s hs (0, ψ₀)
  let M := asympSlopePlus c s
  have hcont2 : Continuous fun t ↦ (γ t).2 := (continuous_planarSol_apply c hs (0, ψ₀)).snd
  have hcont_cone : Continuous fun t ↦ (γ t).2 - M * (γ t).1 :=
    hcont2.sub (continuous_const.mul (continuous_planarSol_apply c hs (0, ψ₀)).fst)
  have h0_neg : (γ 0).2 < 0 := by simp [γ, planarSol_zero, hψ₀]
  have h0_cone : (γ 0).2 - M * (γ 0).1 < 0 := by simp [γ, planarSol_zero, hψ₀]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont2.continuousAt.tendsto.eventually (Iio_mem_nhds h0_neg)).and
      (hcont_cone.continuousAt.tendsto.eventually (Iio_mem_nhds h0_cone)))
  have hnear : ∀ t ∈ Icc (-δ / 2) 0, (γ t).2 < 0 ∧ (γ t).2 < M * (γ t).1 := fun t ht ↦ by
    have hd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos ht.2]; linarith [ht.1]
    exact ⟨(hball hd).1, sub_neg.mp (hball hd).2⟩
  have hanti_near : StrictAntiOn (fun t ↦ (γ t).1) (Icc (-δ / 2) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-δ / 2) 0)
      (continuous_planarSol_apply c hs (0, ψ₀)).fst.continuousOn fun t ht ↦ by
        rw [(hasDerivAt_planarSol_fst c hs (0, ψ₀) t).deriv]
        exact (hnear t (interior_subset ht)).1
  let t₀ := -δ / 2
  have ht₀_neg : t₀ < 0 := by dsimp [t₀]; linarith
  have ht₀_pos : 0 < (γ t₀).1 := by
    have h0 : (γ 0).1 = 0 := by simp [γ, planarSol_zero]
    exact h0 ▸ hanti_near ⟨le_rfl, ht₀_neg.le⟩ ⟨ht₀_neg.le, le_rfl⟩ ht₀_neg
  have ht₀_cone : (γ t₀).2 < M * (γ t₀).1 := (hnear t₀ ⟨le_rfl, ht₀_neg.le⟩).2
  have hbwd := planarSol_mem_positiveFastWedge_of_le hs hc ht₀_pos ht₀_cone.le
  have hshift : ∀ ξ : ℝ, planarSol c s hs (0, ψ₀) ξ = planarSol c s hs (γ t₀) (ξ - t₀) :=
    fun ξ ↦ by simpa [sub_add_cancel] using planarSol_add c hs (0, ψ₀) t₀ (ξ - t₀)
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
  · rw [signChangingWave_apply, deriv_signChangingWave, Prod.mk.eta]
    rcases le_or_gt ξ t₀ with hle | hgt
    · rw [hshift ξ]; exact hbwd.2.2.1 ht₀_cone (ξ - t₀) (sub_nonpos.mpr hle)
    · rw [mem_positiveFastWedge_iff]
      have hpos_ξ : 0 < (planarSol c s hs (0, ψ₀) ξ).1 := by
        simpa [γ, planarSol_zero] using hanti_near ⟨hgt.le, hξ.le⟩ ⟨ht₀_neg.le, le_rfl⟩ hξ
      exact ⟨hpos_ξ, (hnear ξ ⟨hgt.le, hξ.le⟩).2⟩
  · rw [deriv_signChangingWave]
    rcases le_or_gt ξ t₀ with hle | hgt
    · rw [hshift ξ]; exact (hbwd.1 (ξ - t₀) (sub_nonpos.mpr hle)).2.2
    · exact (hnear ξ ⟨hgt.le, hξ⟩).1
  · rw [show signChangingWave c s hs ψ₀ = fun ξ ↦ (planarSol c s hs (γ t₀) (ξ - t₀)).1 from
      funext fun ξ ↦ by rw [signChangingWave_apply, ← hshift ξ]]
    exact hbwd.2.2.2.comp
      (Filter.tendsto_atBot_atBot.mpr fun b ↦ ⟨b + t₀, fun ξ hξ ↦ by linarith⟩)

/-- Divergence `signChangingWave c s hs ψ₀ ξ → +∞` as `ξ → -∞` for `minimalSpeed s ≤ c` and
`ψ₀ < 0`. -/
theorem signChangingWave_tendsto_atBot_atTop {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) : Tendsto (signChangingWave c s hs ψ₀) atBot atTop :=
  (signChangingWave_mem_positiveFastWedge_of_neg hs hc hψ₀).2.2

private lemma not_forall_le_atBot_of_deriv_le_neg {w w' : ℝ → ℝ} {T η U : ℝ} (hη : 0 < η)
    (hw : ∀ t ≤ T, HasDerivAt w (w' t) t) (hbd : ∀ ξ ≤ T, w ξ ≤ U)
    (hder : ∀ ξ ≤ T, w' ξ ≤ -η) : False := by
  let ξ := T - 2 * (U - w T + 1) / η
  have hξ_lt : ξ < T := by
    have := hbd T le_rfl; dsimp [ξ]; linarith [show 0 < 2 * (U - w T + 1) / η by positivity]
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope w w' hξ_lt
    (fun t ht ↦ (hw t ht.2).continuousAt.continuousWithinAt) (fun t ht ↦ hw t ht.2.le)
  have hle := hder θ hθ.2.le; rw [hslope, div_le_iff₀ (sub_pos.mpr hξ_lt)] at hle
  have hlen : -η * (T - ξ) = -2 * (U - w T + 1) := by dsimp [ξ]; field_simp [hη.ne']; ring
  linarith [hbd ξ hξ_lt.le, hbd T le_rfl]

/-- For `minimalSpeed s ≤ c` and `ψ₀ < 0`, the logarithmic derivative of `signChangingWave`
tends to `asympSlopeMinus c s` (`E_1`, or `E_3` at `c = minimalSpeed s`) as `ξ → -∞`. -/
theorem signChangingWave_tendsto_asympSlopeMinus {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) :
    Tendsto (fun ξ ↦ deriv (signChangingWave c s hs ψ₀) ξ / signChangingWave c s hs ψ₀ ξ)
      atBot (𝓝 (asympSlopeMinus c s)) := by
  have hc_crit : criticalSpeed s ≤ c := by rwa [← minimalSpeed_eq_criticalSpeed]
  let φ := signChangingWave c s hs ψ₀
  have hprof := isProfileSolution_signChangingWave c hs ψ₀
  obtain ⟨hwedge, _, hbot⟩ := signChangingWave_mem_positiveFastWedge_of_neg hs hc hψ₀
  have hpos : ∀ ξ < 0, 0 < φ ξ := fun ξ hξ ↦ (mem_positiveFastWedge_iff.mp (hwedge ξ hξ)).1
  have hw_lt_plus : ∀ ξ < 0, deriv φ ξ / φ ξ < asympSlopePlus c s := fun ξ hξ ↦ by
    have hm := mem_positiveFastWedge_iff.mp (hwedge ξ hξ)
    exact (div_lt_iff₀ hm.1).mpr hm.2
  let w : ℝ → ℝ := fun ξ ↦ deriv φ ξ / φ ξ
  let ε : ℝ → ℝ := fun ξ ↦ 1 / (s * (1 + s * φ ξ ^ 2))
  let w' : ℝ → ℝ := fun ξ ↦ -(w ξ - asympSlopeMinus c s) * (w ξ - asympSlopePlus c s) + ε ξ
  have hw : ∀ ξ < 0, HasDerivAt w (w' ξ) ξ := fun ξ hξ ↦ by
    have hp := hpos ξ hξ
    refine ((hprof.hasDerivAt_deriv ξ).div (hprof.hasDerivAt ξ) hp.ne').congr_deriv ?_
    have hfac := u1InfEq_factor hs hc_crit (w ξ)
    have hre : reaction s (φ ξ) = φ ξ / s - φ ξ / (s * (1 + s * φ ξ ^ 2)) := by
      linarith [reaction_sub_div hs (φ ξ)]
    have hden : 1 + s * φ ξ ^ 2 ≠ 0 := by positivity
    rw [hre]
    have halg : ((-c * deriv φ ξ - (φ ξ / s - φ ξ / (s * (1 + s * φ ξ ^ 2)))) * φ ξ -
        deriv φ ξ * deriv φ ξ) / φ ξ ^ 2 =
        -((-s * (w ξ) ^ 2 - c * s * (w ξ) - 1) / (-s)) + ε ξ := by
      dsimp [w, ε]; field_simp [hp.ne', hs.ne', hden]; ring
    dsimp [w']; rw [halg, hfac]; field_simp [hs.ne']
  have hε_pos : ∀ ξ, 0 < ε ξ := fun ξ ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atBot (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_atTop_add_const_left atBot 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      hbot |>.const_mul_atTop hs)).const_mul_atTop hs)
  have hM_le : asympSlopeMinus c s ≤ asympSlopePlus c s := (eq_or_lt_of_le hc_crit).elim
    (fun e ↦ by
      subst e; rw [asympSlopeMinus_eq_at_critical hs, asympSlopePlus_eq_at_critical hs])
    fun hlt ↦ (asympSlopeMinus_lt_asympSlopePlus hs hlt).le
  have hlower : ∀ δ > 0, ∀ᶠ ξ in atBot, asympSlopeMinus c s - δ < w ξ := fun δ hδ ↦ by
    obtain ⟨T₀, hT₀⟩ :=
      eventually_atBot.mp (hε_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ ^ 2 / 2)))
    let T := min T₀ (-1)
    have hT_neg : T < 0 := (min_le_right T₀ (-1)).trans_lt (by norm_num)
    have hder : ∀ ξ ≤ T, w ξ ≤ asympSlopeMinus c s - δ → w' ξ ≤ -(δ ^ 2 / 2) :=
      fun ξ hξ hle ↦ by
        have hsq : δ ^ 2 ≤ (w ξ - asympSlopeMinus c s) * (w ξ - asympSlopePlus c s) := by
          nlinarith [hM_le]
        linarith [hT₀ ξ (hξ.trans (min_le_left _ _))]
    obtain ⟨ξ₁, hξ₁_le, hξ₁_gt⟩ : ∃ ξ₁ ≤ T, asympSlopeMinus c s - δ < w ξ₁ := by
      by_contra hall; push Not at hall
      exact not_forall_le_atBot_of_deriv_le_neg (by positivity : 0 < δ ^ 2 / 2)
        (fun t ht ↦ hw t (ht.trans_lt hT_neg)) hall fun ξ hξ ↦ hder ξ hξ (hall ξ hξ)
    refine eventually_atBot.mpr ⟨ξ₁, fun ξ hξ ↦ lt_of_not_ge fun hle ↦ ?_⟩
    have hlt_ξ : ξ < ξ₁ := lt_of_le_of_ne hξ fun e ↦ hle.not_gt (e ▸ hξ₁_gt)
    have hw_cont : ContinuousOn w (Icc ξ ξ₁) :=
      fun t ht ↦ (hw t ((ht.2.trans hξ₁_le).trans_lt hT_neg)).continuousAt.continuousWithinAt
    obtain ⟨m, hm_mem, hm_max⟩ := (isCompact_Icc.of_isClosed_subset
      (hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left).exists_isGreatest ⟨ξ, ⟨le_rfl, hlt_ξ.le⟩, hle⟩
    have hm_lt : m < ξ₁ := lt_of_le_of_ne hm_mem.1.2 fun e ↦ hξ₁_gt.not_ge (e ▸ hm_mem.2)
    have hgt_on : ∀ y ∈ Ioo m ξ₁, asympSlopeMinus c s - δ < w y := fun y hy ↦
      lt_of_not_ge fun hy_le ↦ hy.1.not_ge (hm_max ⟨⟨hm_mem.1.1.trans hy.1.le, hy.2.le⟩, hy_le⟩)
    have hwm_eq : w m = asympSlopeMinus c s - δ := le_antisymm hm_mem.2 <|
      ge_of_tendsto ((hw m ((hm_lt.le.trans hξ₁_le).trans_lt hT_neg)).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsGT hm_lt) fun y hy ↦ (hgt_on y hy).le)
    have hsl : Tendsto (slope w m) (𝓝[>] m) (𝓝 (w' m)) :=
      (hasDerivAt_iff_tendsto_slope.mp
        (hw m ((hm_lt.le.trans hξ₁_le).trans_lt hT_neg))).mono_left
        (nhdsWithin_mono m fun _ hy ↦ ne_of_gt hy)
    have hge0 : 0 ≤ w' m := ge_of_tendsto hsl <|
      eventually_of_mem (Ioo_mem_nhdsGT hm_lt) fun y hy ↦ by
        rw [slope_def_field, hwm_eq]
        exact div_nonneg (sub_pos.mpr (hgt_on y hy)).le (sub_pos.mpr hy.1).le
    linarith [hder m (hm_lt.le.trans hξ₁_le) hwm_eq.le, sq_pos_of_pos hδ]
  rcases eq_or_lt_of_le hc_crit with rfl | hgt
  · have hM_eq : asympSlopeMinus (criticalSpeed s) s = asympSlopePlus (criticalSpeed s) s := by
      rw [asympSlopeMinus_eq_at_critical hs, asympSlopePlus_eq_at_critical hs]
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨T, hT⟩ := eventually_atBot.mp (hlower δ hδ)
    refine eventually_atBot.mpr ⟨min T (-1), fun ξ hξ ↦ ?_⟩
    have h1 := hT ξ (hξ.trans (min_le_left _ _))
    have h2 := hw_lt_plus ξ ((hξ.trans (min_le_right _ _)).trans_lt (by norm_num))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · rw [Metric.tendsto_nhds]; intro δ hδ
    let δ' := min (δ / 2) ((asympSlopePlus c s - asympSlopeMinus c s) / 2)
    have hδ' : 0 < δ' :=
      lt_min (by positivity) (half_pos (sub_pos.mpr (asympSlopeMinus_lt_asympSlopePlus hs hgt)))
    have hder_pos : ∀ t < 0, asympSlopeMinus c s + δ' ≤ w t → 0 < w' t := fun t ht hge ↦ by
      have hlt_p := hw_lt_plus t ht
      have hprod : 0 ≤ -(w t - asympSlopeMinus c s) * (w t - asympSlopePlus c s) := by nlinarith
      dsimp [w']; linarith [hε_pos t]
    obtain ⟨ξ₂, hξ₂_lt, hξ₂_le⟩ : ∃ ξ₂ < 0, w ξ₂ ≤ asympSlopeMinus c s + δ' := by
      by_contra hall_gt; push Not at hall_gt
      have hmono : MonotoneOn w (Iio 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iio 0)
          (fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hw t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            rw [interior_Iio] at ht; rw [(hw t ht).deriv]
            exact (hder_pos t ht (hall_gt t ht).le).le
      let L : ℝ := sInf (w '' Iio 0)
      have hbdd : BddBelow (w '' Iio 0) :=
        ⟨asympSlopeMinus c s + δ', fun y ⟨x, hx, heq⟩ ↦ heq ▸ (hall_gt x hx).le⟩
      have hne_set : (w '' Iio 0).Nonempty := ⟨w (-1), -1, by norm_num, rfl⟩
      have hL_lim : Tendsto w atBot (𝓝 L) := by
        rw [Metric.tendsto_nhds]; intro r hr
        obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := Real.lt_sInf_add_pos hne_set hr
        refine eventually_atBot.mpr ⟨x₀, fun ξ hξ ↦ ?_⟩
        have hL_le : L ≤ w ξ := csInf_le hbdd ⟨ξ, hξ.trans_lt hx₀, rfl⟩
        have hw_le : w ξ ≤ w x₀ := hmono (hξ.trans_lt hx₀) hx₀ hξ
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hL_ge : asympSlopeMinus c s + δ' ≤ L :=
        le_csInf hne_set fun y ⟨x, hx, heq⟩ ↦ heq ▸ (hall_gt x hx).le
      have hL_lt : L < asympSlopePlus c s :=
        (csInf_le hbdd ⟨-1, by norm_num, rfl⟩).trans_lt (hw_lt_plus (-1) (by norm_num))
      let η₀ : ℝ := -(L - asympSlopeMinus c s) * (L - asympSlopePlus c s)
      have hη₀ : 0 < η₀ := by dsimp [η₀]; nlinarith
      have hw'_lim : Tendsto w' atBot (𝓝 η₀) := by
        simpa only [add_zero] using ((hL_lim.sub_const (asympSlopeMinus c s)).neg.mul
          (hL_lim.sub_const (asympSlopePlus c s))).add hε_lim
      obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
        (hw'_lim.eventually (Ioi_mem_nhds (by linarith : η₀ / 2 < η₀)))
      let b₀ := min T₀ (-1)
      have hb₀_neg : b₀ < 0 := (min_le_right T₀ (-1)).trans_lt (by norm_num)
      exact not_forall_le_atBot_of_deriv_le_neg (w := fun t ↦ -w t) (w' := fun t ↦ -w' t)
        (T := b₀) (η := η₀ / 2) (U := -asympSlopeMinus c s) (by linarith)
        (fun t ht ↦ (hw t (ht.trans_lt hb₀_neg)).neg)
        (fun ξ hξ ↦ by linarith [hall_gt ξ (hξ.trans_lt hb₀_neg)])
        fun ξ hξ ↦ by linarith [hT₀ ξ (hξ.trans (min_le_left _ _))]
    have hupper : ∀ ξ ≤ ξ₂, w ξ ≤ asympSlopeMinus c s + δ' := fun ξ hξ ↦
      le_of_not_gt fun hgt_ξ ↦ by
        have hlt_ξ : ξ < ξ₂ := lt_of_le_of_ne hξ fun e ↦ hgt_ξ.not_ge (e ▸ hξ₂_le)
        have hw_cont : ContinuousOn w (Icc ξ ξ₂) :=
          fun t ht ↦ (hw t (ht.2.trans_lt hξ₂_lt)).continuousAt.continuousWithinAt
        obtain ⟨m, hm_mem, hm_min⟩ := (isCompact_Icc.of_isClosed_subset
          (hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
          inter_subset_left).exists_isLeast ⟨ξ₂, ⟨hlt_ξ.le, le_rfl⟩, hξ₂_le⟩
        have hm_gt : ξ < m := lt_of_le_of_ne hm_mem.1.1 fun e ↦ hgt_ξ.not_ge (e.symm ▸ hm_mem.2)
        have hgt_on : ∀ y ∈ Ioo ξ m, asympSlopeMinus c s + δ' < w y := fun y hy ↦
          lt_of_not_ge fun hy_le ↦
            hy.2.not_ge (hm_min ⟨⟨hy.1.le, hy.2.le.trans hm_mem.1.2⟩, hy_le⟩)
        have hwm_eq : w m = asympSlopeMinus c s + δ' := le_antisymm hm_mem.2 <|
          ge_of_tendsto ((hw m (hm_mem.1.2.trans_lt hξ₂_lt)).continuousAt.tendsto
            |>.mono_left nhdsWithin_le_nhds)
            (eventually_of_mem (Ioo_mem_nhdsLT hm_gt) fun y hy ↦ (hgt_on y hy).le)
        have hsl : Tendsto (slope w m) (𝓝[<] m) (𝓝 (w' m)) :=
          (hasDerivAt_iff_tendsto_slope.mp
            (hw m (hm_mem.1.2.trans_lt hξ₂_lt))).mono_left
            (nhdsWithin_mono m fun _ hy ↦ ne_of_lt hy)
        have hle0 : w' m ≤ 0 := le_of_tendsto hsl <|
          eventually_of_mem (Ioo_mem_nhdsLT hm_gt) fun y hy ↦ by
            rw [slope_def_field, hwm_eq]
            exact div_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hgt_on y hy)).le
              (sub_neg.mpr hy.2).le
        linarith [hder_pos m (hm_mem.1.2.trans_lt hξ₂_lt) hwm_eq.ge]
    obtain ⟨T, hT⟩ := eventually_atBot.mp (hlower δ hδ)
    refine eventually_atBot.mpr ⟨min T ξ₂, fun ξ hξ ↦ ?_⟩
    have h1 := hT ξ (hξ.trans (min_le_left _ _))
    have h2 := hupper ξ (hξ.trans (min_le_right _ _))
    have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Strict negativity `signChangingWave c s hs ψ₀ ξ < 0` on `(0, +∞)` for `minimalSpeed s ≤ c`
and `ψ₀ < 0`, proved via the overdamped exponential barrier on `-signChangingWave`. -/
theorem signChangingWave_neg_of_pos {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) {ξ : ℝ} (hξ : 0 < ξ) :
    signChangingWave c s hs ψ₀ ξ < 0 := by
  have hc_crit : criticalSpeed s ≤ c := by rwa [← minimalSpeed_eq_criticalSpeed]
  let γ := planarSol c s hs (0, ψ₀)
  let M := asympSlopePlus c s
  let z : ℝ → ℝ := fun t ↦ -(γ t).1
  let z' : ℝ → ℝ := fun t ↦ -(γ t).2
  let z'' : ℝ → ℝ := fun t ↦ -c * z' t - reaction s (z t)
  have hz : ∀ t : ℝ, HasDerivAt z (z' t) t :=
    fun t ↦ (hasDerivAt_planarSol_fst c hs (0, ψ₀) t).neg
  have hz' : ∀ t : ℝ, HasDerivAt z' (z'' t) t := fun t ↦
    ((hasDerivAt_planarSol_snd c hs (0, ψ₀) t).neg).congr_deriv
      (by dsimp [z, z', z'']; rw [reaction_neg]; ring)
  have hcont_z' : Continuous z' := (continuous_planarSol_apply c hs (0, ψ₀)).snd.neg
  have hcont_cone : Continuous fun t ↦ z' t - M * z t :=
    hcont_z'.sub (continuous_const.mul (continuous_planarSol_apply c hs (0, ψ₀)).fst.neg)
  have h0_pos : 0 < z' 0 := by simp [z', γ, planarSol_zero, hψ₀]
  have h0_cone : 0 < z' 0 - M * z 0 := by simp [z, z', γ, planarSol_zero, hψ₀]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_z'.continuousAt.tendsto.eventually (Ioi_mem_nhds h0_pos)).and
      (hcont_cone.continuousAt.tendsto.eventually (Ioi_mem_nhds h0_cone)))
  have hnear : ∀ t ∈ Icc 0 (δ / 2), 0 < z' t ∧ M * z t < z' t := fun t ht ↦ by
    have hd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    exact ⟨(hball hd).1, sub_pos.mp (hball hd).2⟩
  have hmono_near : StrictMonoOn z (Icc 0 (δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
      (continuous_planarSol_apply c hs (0, ψ₀)).fst.neg.continuousOn fun t ht ↦ by
        rw [(hz t).deriv]; exact (hnear t (interior_subset ht)).1
  have hz_pos_near : ∀ t ∈ Ioc 0 (δ / 2), 0 < z t := fun t ht ↦ by
    have hz0 : z 0 = 0 := by simp [z, γ, planarSol_zero]
    exact hz0 ▸ hmono_near ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rcases le_or_gt ξ (δ / 2) with hle | hgt
  · have hpos_z := hz_pos_near ξ ⟨hξ, hle⟩
    rw [signChangingWave_apply]; dsimp [z, γ] at hpos_z; linarith
  · have hchar : M ^ 2 + c * M + 1 / s = 0 := by
      have hq := asympSlopePlus_sq_eq hs hc_crit
      dsimp [M]; field_simp [hs.ne']; linear_combination hq
    have hbar := ODE.pos_of_overdamped_barrier_Ici (c := c) (m := 1 / s) (r := M) (t₀ := δ / 2)
      (z := z) (z' := z') (z'' := z'') hchar
      (fun t _ ↦ (hz t).hasDerivWithinAt) (fun t _ ↦ (hz' t).hasDerivWithinAt)
      (hz_pos_near (δ / 2) ⟨by positivity, le_rfl⟩)
      (hnear (δ / 2) ⟨by positivity, le_rfl⟩).2.le
      (fun t _ hp ↦ by
        have hsub := reaction_sub_div hs (z t)
        have h1s : 1 / s * z t = z t / s := by ring
        have hden : 0 < s * (1 + s * z t ^ 2) := by positivity
        dsimp [z'']; linarith [div_pos hp hden])
    have hzξ_pos : 0 < z ξ := lt_of_lt_of_le
      (mul_pos (hz_pos_near (δ / 2) ⟨by positivity, le_rfl⟩) (Real.exp_pos _))
      (hbar ξ hgt.le).1
    rw [signChangingWave_apply]; dsimp [z, γ] at hzξ_pos; linarith

/-- `0` is the unique zero of `signChangingWave c s hs ψ₀` when `minimalSpeed s ≤ c` and
`ψ₀ < 0`. -/
theorem signChangingWave_eq_zero_iff {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) (ξ : ℝ) :
    signChangingWave c s hs ψ₀ ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ signChangingWave_zero c hs ψ₀⟩
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · exact absurd hz (mem_positiveFastWedge_iff.mp
      ((signChangingWave_mem_positiveFastWedge_of_neg hs hc hψ₀).1 ξ hlt)).1.ne'
  · rfl
  · exact absurd hz (signChangingWave_neg_of_pos hs hc hψ₀ hgt).ne

private lemma pos_of_gt_zero_of_pos_deriv_at_zeros {g : ℝ → ℝ} (hcont : Continuous g) {z₀ : ℝ}
    (hz₀ : g z₀ = 0) (hpos_at_zero : ∀ z : ℝ, g z = 0 → ∃ v > 0, HasDerivAt g v z) :
    ∀ x > z₀, 0 < g x := by
  intro x hx
  by_contra hle; rw [not_lt] at hle
  obtain ⟨v₀, hv₀, hd₀⟩ := hpos_at_zero z₀ hz₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hd₀).eventually (Ioi_mem_nhds (half_lt_self hv₀))))
  let a := z₀ + min (δ / 2) ((x - z₀) / 2)
  have ha_gt : z₀ < a := by
    dsimp [a]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx))]
  have ha_lt_x : a < x := by
    dsimp [a]; linarith [min_le_right (δ / 2) ((x - z₀) / 2)]
  have hga_pos : 0 < g a := by
    have hsl := hball (show dist a z₀ < δ by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha_gt)]
      dsimp [a]; linarith [min_le_left (δ / 2) ((x - z₀) / 2)]) ha_gt.ne'
    rw [slope_def_field, hz₀, sub_zero, lt_div_iff₀ (sub_pos.mpr ha_gt)] at hsl
    linarith [mul_pos (half_pos hv₀) (sub_pos.mpr ha_gt)]
  obtain ⟨m, hm_mem, hm_min⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Iic.preimage hcont)) inter_subset_left).exists_isLeast
    ⟨x, ⟨ha_lt_x.le, le_rfl⟩, hle⟩
  have hm_gt : a < m := lt_of_le_of_ne hm_mem.1.1 fun e ↦ hga_pos.not_ge (e.symm ▸ hm_mem.2)
  have hpos_on : ∀ y ∈ Ioo a m, 0 < g y := fun y hy ↦
    lt_of_not_ge fun hy_le ↦
      hy.2.not_ge (hm_min ⟨⟨hy.1.le, hy.2.le.trans hm_mem.1.2⟩, hy_le⟩)
  have hgm_eq : g m = 0 := le_antisymm hm_mem.2 <|
    ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hm_gt) fun y hy ↦ (hpos_on y hy).le)
  obtain ⟨vₘ, hvₘ, hdₘ⟩ := hpos_at_zero m hgm_eq
  have hsl : Tendsto (slope g m) (𝓝[<] m) (𝓝 vₘ) :=
    (hasDerivAt_iff_tendsto_slope.mp hdₘ).mono_left
      (nhdsWithin_mono m fun _ hy ↦ ne_of_lt hy)
  have hle0 : vₘ ≤ 0 := le_of_tendsto hsl <|
    eventually_of_mem (Ioo_mem_nhdsLT hm_gt) fun y hy ↦ by
      rw [slope_def_field, hgm_eq, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hpos_on y hy).le (sub_neg.mpr hy.2).le
  linarith

private lemma neg_of_lt_zero_of_pos_deriv_at_zeros {g : ℝ → ℝ} (hcont : Continuous g) {z₀ : ℝ}
    (hz₀ : g z₀ = 0) (hpos_at_zero : ∀ z : ℝ, g z = 0 → ∃ v > 0, HasDerivAt g v z) :
    ∀ x < z₀, g x < 0 := by
  let h : ℝ → ℝ := fun u ↦ -g (-u)
  have hh_pos := pos_of_gt_zero_of_pos_deriv_at_zeros (hcont.comp continuous_neg).neg
    (z₀ := -z₀) (by dsimp [h]; rw [neg_neg, hz₀, neg_zero]) fun u hu ↦ by
      have hgu : g (-u) = 0 := by dsimp [h] at hu; linarith
      obtain ⟨v, hv, hd⟩ := hpos_at_zero (-u) hgu
      exact ⟨v, hv, ((hd.scomp u (hasDerivAt_neg u)).neg).congr_deriv
        (by simp [smul_eq_mul])⟩
  intro x hx
  have hpos_x := hh_pos (-x) (neg_lt_neg hx)
  dsimp [h] at hpos_x; rw [neg_neg] at hpos_x; linarith

/-- Existence and uniqueness of a turning point `ξ_star` of `signChangingWave c s hs ψ₀` for
`minimalSpeed s ≤ c` and `ψ₀ < 0`: `deriv φ < 0` on `(-∞, ξ_star)`, `deriv φ ξ_star = 0`,
`φ ξ_star < 0`, and `0 < deriv φ` on `(ξ_star, +∞)`. -/
theorem existsUnique_turningPoint_signChangingWave {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) :
    ∃! ξ_star : ℝ,
      (∀ ξ < ξ_star, deriv (signChangingWave c s hs ψ₀) ξ < 0) ∧
      deriv (signChangingWave c s hs ψ₀) ξ_star = 0 ∧
      signChangingWave c s hs ψ₀ ξ_star < 0 ∧
      (∀ ξ > ξ_star, 0 < deriv (signChangingWave c s hs ψ₀) ξ) := by
  let φ := signChangingWave c s hs ψ₀
  have hprof := isProfileSolution_signChangingWave c hs ψ₀
  have hc_pos : 0 < c := (minimalSpeed_pos hs).trans_le hc
  have hlim0 := (signChangingWave_tendsto_zero_atTop hc_pos hs ψ₀).1
  have hφ1_neg : φ 1 < 0 := signChangingWave_neg_of_pos hs hc hψ₀ zero_lt_one
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hlim0.eventually (Ioi_mem_nhds (by linarith : φ 1 / 2 < 0)))
  let R := max R₀ 2
  have h1_lt_R : (1 : ℝ) < R := lt_of_lt_of_le one_lt_two (le_max_right R₀ 2)
  obtain ⟨ξ_star, hξ_mem, hξ_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, zero_le_one, h1_lt_R.le⟩ hprof.contDiff.continuous.continuousOn
  have hφ_le_1 : φ ξ_star ≤ φ 1 := hξ_min ⟨zero_le_one, h1_lt_R.le⟩
  have hφ_star_neg : φ ξ_star < 0 := hφ_le_1.trans_lt hφ1_neg
  have hφR_gt : φ 1 < φ R := by linarith [hR₀ R (le_max_left R₀ 2)]
  have hξ_oo : ξ_star ∈ Ioo 0 R :=
    ⟨lt_of_le_of_ne hξ_mem.1 fun e ↦ hφ_star_neg.ne
       (e ▸ signChangingWave_zero c hs ψ₀),
     lt_of_le_of_ne hξ_mem.2 fun e ↦ (hφ_le_1.trans_lt hφR_gt).ne (congrArg φ e)⟩
  have hd_star : deriv φ ξ_star = 0 :=
    (hξ_min.isLocalMin (Icc_mem_nhds hξ_oo.1 hξ_oo.2)).deriv_eq_zero
  have hbwd_deriv := (signChangingWave_mem_positiveFastWedge_of_neg hs hc hψ₀).2.1
  have hpos_at_zero : ∀ z : ℝ, deriv φ z = 0 → ∃ v > 0, HasDerivAt (deriv φ) v z := fun z hz ↦ by
    have hz_pos : 0 < z := lt_of_not_ge fun hle ↦ (hbwd_deriv z hle).ne hz
    have hφz_neg : φ z < 0 := signChangingWave_neg_of_pos hs hc hψ₀ hz_pos
    exact ⟨-reaction s (φ z), neg_pos.mpr (reaction_neg_of_neg hs.le hφz_neg),
      (hprof.hasDerivAt_deriv z).congr_deriv (by change -c * deriv φ z - _ = _; rw [hz]; ring)⟩
  have hcont_d : Continuous (deriv φ) := hprof.contDiff.continuous_deriv (by norm_num)
  have hneg_left := neg_of_lt_zero_of_pos_deriv_at_zeros hcont_d hd_star hpos_at_zero
  have hpos_right := pos_of_gt_zero_of_pos_deriv_at_zeros hcont_d hd_star hpos_at_zero
  refine ⟨ξ_star, ⟨hneg_left, hd_star, hφ_star_neg, hpos_right⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y ξ_star with hlt | rfl | hgt
  · exact absurd hy.2.1 (hneg_left y hlt).ne
  · rfl
  · exact absurd hy.2.1 (hpos_right y hgt).ne'

/-- `signChangingWave c s hs ψ₀` has a unique critical point (`deriv φ ξ_star = 0`) on `ℝ` for
`minimalSpeed s ≤ c` and `ψ₀ < 0`. -/
theorem existsUnique_deriv_signChangingWave_eq_zero {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {ψ₀ : ℝ} (hψ₀ : ψ₀ < 0) :
    ∃! ξ_star : ℝ, deriv (signChangingWave c s hs ψ₀) ξ_star = 0 := by
  obtain ⟨ξ_star, ⟨hneg_l, hd0, _, hpos_r⟩, _⟩ :=
    existsUnique_turningPoint_signChangingWave hs hc hψ₀
  refine ⟨ξ_star, hd0, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y ξ_star with hlt | rfl | hgt
  · exact absurd hy (hneg_l y hlt).ne
  · rfl
  · exact absurd hy (hpos_r y hgt).ne'

/-- Distinct negative initial slopes `ψ₁ ≠ ψ₂` generate pairwise non-translate sign-changing
unbounded traveling waves because `0` is the unique zero of each profile. -/
theorem signChangingWave_not_translate {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {ψ₁ ψ₂ : ℝ} (hψ₁ : ψ₁ < 0) (hne : ψ₁ ≠ ψ₂) (τ : ℝ) :
    ∃ ξ : ℝ, signChangingWave c s hs ψ₂ ξ ≠ signChangingWave c s hs ψ₁ (ξ + τ) := by
  by_contra hcon; push Not at hcon
  have hτ0 : τ = 0 := (signChangingWave_eq_zero_iff hs hc hψ₁ τ).mp <| by
    have h0 := hcon 0; rw [signChangingWave_zero, zero_add] at h0; exact h0.symm
  subst hτ0
  have heq : signChangingWave c s hs ψ₂ = signChangingWave c s hs ψ₁ :=
    funext fun ξ ↦ by simpa only [add_zero] using hcon ξ
  have hd : deriv (signChangingWave c s hs ψ₂) 0 = deriv (signChangingWave c s hs ψ₁) 0 :=
    congrArg (fun f ↦ deriv f 0) heq
  rw [deriv_signChangingWave_zero, deriv_signChangingWave_zero] at hd
  exact hne hd.symm

end SignChangingFamily

/-! ### 4. Symmetric Negative Unbounded Orbits in Chart $\overline{U}_2$ -/

section SymmetricNegativeOrbits

private lemma neg_positiveWave_chartU2_tendsto {c s M : ℝ} (hs : 0 < s) (hM : M < 0)
    {ψ : ℝ → ℝ} (hψ : IsPositiveUnboundedTravelingWave s c ψ)
    (hslope : Tendsto (fun ξ ↦ deriv ψ ξ / ψ ξ) atBot (𝓝 M)) :
    let φ : ℝ → ℝ := fun ξ ↦ -ψ ξ
    IsProfileSolution s c φ ∧ (∀ ξ : ℝ, φ ξ < 0) ∧ (∀ ξ : ℝ, 0 < deriv φ ξ) ∧
      Tendsto φ atBot atBot ∧ Tendsto φ atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ (1 / deriv φ ξ, φ ξ / deriv φ ξ)) atBot (𝓝 (0, 1 / M)) := by
  intro φ
  have hdφ : ∀ ξ : ℝ, deriv φ ξ = -deriv ψ ξ :=
    fun ξ ↦ (hψ.isProfileSolution.hasDerivAt ξ).neg.deriv
  have hdφ_pos : ∀ ξ : ℝ, 0 < deriv φ ξ := fun ξ ↦ by
    rw [hdφ ξ]; exact neg_pos.mpr (hψ.deriv_neg hs.le ξ)
  have hdφ_bot : Tendsto (deriv φ) atBot atTop := by
    have hev : ∀ᶠ ξ in atBot, (-M / 2) * ψ ξ ≤ deriv φ ξ :=
      (hslope.eventually (Iio_mem_nhds (by linarith : M < M / 2))).mono fun ξ hξ ↦ by
        have hlt := (div_lt_iff₀ (hψ.pos ξ)).mp hξ
        rw [hdφ ξ]; linarith
    exact tendsto_atTop_mono' atBot hev (hψ.tendsto_atBot.const_mul_atTop (by linarith))
  have h1 : Tendsto (fun ξ ↦ 1 / deriv φ ξ) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdφ_bot
  have h2 : Tendsto (fun ξ ↦ φ ξ / deriv φ ξ) atBot (𝓝 (1 / M)) := by
    have hdiv : Tendsto (fun ξ ↦ 1 / (deriv ψ ξ / ψ ξ)) atBot (𝓝 (1 / M)) :=
      tendsto_const_nhds.div hslope hM.ne
    refine hdiv.congr fun ξ ↦ ?_
    have hp := (hψ.pos ξ).ne'
    have hd := (hψ.deriv_neg hs.le ξ).ne
    dsimp [φ]; rw [hdφ ξ]; field_simp [hp, hd]
  exact ⟨hψ.isProfileSolution.neg, fun ξ ↦ neg_lt_zero.mpr (hψ.pos ξ), hdφ_pos,
    tendsto_neg_atTop_atBot.comp hψ.tendsto_atBot,
    by simpa using hψ.tendsto_atTop.neg, h1.prodMk_nhds h2⟩

/-- Odd-symmetry (`(φ, ψ) ↦ (-φ, -ψ)`) negative monotone unbounded traveling waves converging
to `0` at `+∞`, to `-∞` at `-∞`, and in Poincaré chart `\overline{U}_2` coordinates
`(1 / deriv φ, φ / deriv φ)` as `ξ → -∞` to `u2Equilibrium4 c s` (`E_4`) and
`u2Equilibrium5 c s` (`E_5`) when `minimalSpeed s < c`, and to `u2Equilibrium7 s` (`E_7`) when
`c = minimalSpeed s`. -/
theorem exists_negative_unbounded_waves_chartU2 {s : ℝ} (hs : 0 < s) :
    (∀ c : ℝ, minimalSpeed s < c →
      (∃ φ : ℝ → ℝ, IsProfileSolution s c φ ∧ (∀ ξ : ℝ, φ ξ < 0) ∧
        (∀ ξ : ℝ, 0 < deriv φ ξ) ∧ Tendsto φ atBot atBot ∧ Tendsto φ atTop (𝓝 0) ∧
        Tendsto (fun ξ ↦ (1 / deriv φ ξ, φ ξ / deriv φ ξ)) atBot (𝓝 (u2Equilibrium4 c s))) ∧
      (∃ φ : ℝ → ℝ, IsProfileSolution s c φ ∧ (∀ ξ : ℝ, φ ξ < 0) ∧
        (∀ ξ : ℝ, 0 < deriv φ ξ) ∧ Tendsto φ atBot atBot ∧ Tendsto φ atTop (𝓝 0) ∧
        Tendsto (fun ξ ↦ (1 / deriv φ ξ, φ ξ / deriv φ ξ)) atBot (𝓝 (u2Equilibrium5 c s)))) ∧
    (∃ φ : ℝ → ℝ, IsProfileSolution s (minimalSpeed s) φ ∧ (∀ ξ : ℝ, φ ξ < 0) ∧
      (∀ ξ : ℝ, 0 < deriv φ ξ) ∧ Tendsto φ atBot atBot ∧ Tendsto φ atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ (1 / deriv φ ξ, φ ξ / deriv φ ξ)) atBot (𝓝 (u2Equilibrium7 s))) := by
  refine ⟨fun c hc ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨ψ, hψ, hsl⟩ := exists_type2_positive_unbounded_wave_of_gt_minimalSpeed hs hc
    have hc' : criticalSpeed s ≤ c := by rw [← minimalSpeed_eq_criticalSpeed]; exact hc.le
    have hneg := neg_positiveWave_chartU2_tendsto hs (asympSlopePlus_neg hs hc') hψ hsl
    refine ⟨fun ξ ↦ -ψ ξ, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hneg.2.2.2.2.1, ?_⟩
    rw [u2Equilibrium4_def, mul_asympSlopeMinus_eq_inv_asympSlopePlus hs hc']
    exact hneg.2.2.2.2.2
  · let ψ : ℝ → ℝ := fun ξ ↦ (planarSol c s hs (1, asympSlopePlus c s * 1) ξ).1
    have hψ := isPositiveUnboundedTravelingWave_boundaryOrbit hs hc.le zero_lt_one
    have hsl := boundaryOrbit_tendsto_asympSlopeMinus hs hc.le zero_lt_one
    have hc' : criticalSpeed s ≤ c := by rw [← minimalSpeed_eq_criticalSpeed]; exact hc.le
    have hneg := neg_positiveWave_chartU2_tendsto hs (asympSlopeMinus_neg hs hc') hψ hsl
    refine ⟨fun ξ ↦ -ψ ξ, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hneg.2.2.2.2.1, ?_⟩
    rw [u2Equilibrium5_def, mul_asympSlopePlus_eq_inv_asympSlopeMinus hs hc']
    exact hneg.2.2.2.2.2
  · let ψ : ℝ → ℝ :=
      fun ξ ↦ (planarSol (minimalSpeed s) s hs (1, asympSlopePlus (minimalSpeed s) s * 1) ξ).1
    have hψ := isPositiveUnboundedTravelingWave_boundaryOrbit hs le_rfl zero_lt_one
    have hsl := isPositiveUnboundedTravelingWave_slope_at_critical hs hψ
    have hM_neg : -1 / Real.sqrt s < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hs)
    have hneg := neg_positiveWave_chartU2_tendsto hs hM_neg hψ hsl
    refine ⟨fun ξ ↦ -ψ ξ, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hneg.2.2.2.2.1, ?_⟩
    have hinv : (1 : ℝ) / (-1 / Real.sqrt s) = -Real.sqrt s := by
      field_simp [(Real.sqrt_pos.mpr hs).ne']
    rw [u2Equilibrium7_def, ← hinv]
    exact hneg.2.2.2.2.2

end SymmetricNegativeOrbits

/-! ### 5. Main Sign-Changing Unbounded Traveling Wave Theorem (`\label{thm:UBTW2}` Repaired) -/

section MainTheorem

/-- **Sign-changing unbounded traveling waves across the critical speed**: for `s > 0`,
`minimalSpeed s = 2 / √s > 0` separates:
(i) `0 < c < c_*`: existence of an unbounded traveling wave converging to `0` at `+∞` that
oscillates infinitely many times with arbitrarily large positive peaks and negative troughs as
`ξ → -∞`;
(ii) `c ≥ c_*`: existence of a continuum family of pairwise non-translate unbounded traveling
waves connecting `+∞` at `-∞` to `0` at `+∞` with asymptotic slope `asympSlopeMinus c s`, each
possessing a unique turning point `ξ_star ∈ ℝ` where `deriv φ ξ_star = 0`, `φ ξ_star < 0`,
`deriv φ < 0` on `(-∞, ξ_star)`, and `0 < deriv φ` on `(ξ_star, +∞)`. -/
theorem sign_changing_unbounded_waves {s : ℝ} (hs : 0 < s) :
    0 < minimalSpeed s ∧ minimalSpeed s = 2 / Real.sqrt s ∧
      (∀ c ∈ Ioo 0 (minimalSpeed s),
        ∃ φ : ℝ → ℝ, IsProfileSolution s c φ ∧
          Tendsto φ atTop (𝓝 0) ∧ Tendsto (deriv φ) atTop (𝓝 0) ∧
          Tendsto (fun ξ ↦ energy s (φ ξ, deriv φ ξ)) atBot atTop ∧
          ∀ T : ℝ, ∀ M > 0,
            (∃ z < T, φ z = 0 ∧ deriv φ z ≠ 0) ∧
            (∃ x_max < T, IsLocalMax φ x_max ∧ deriv φ x_max = 0 ∧ M < φ x_max) ∧
            (∃ x_min < T, IsLocalMin φ x_min ∧ deriv φ x_min = 0 ∧ φ x_min < -M)) ∧
      (∀ c : ℝ, minimalSpeed s ≤ c →
        ∃ Φ : ℝ → ℝ → ℝ,
          (∀ ψ₀ < 0,
            IsProfileSolution s c (Φ ψ₀) ∧
            Tendsto (Φ ψ₀) atBot atTop ∧
            Tendsto (Φ ψ₀) atTop (𝓝 0) ∧
            Tendsto (fun ξ ↦ deriv (Φ ψ₀) ξ / Φ ψ₀ ξ) atBot (𝓝 (asympSlopeMinus c s)) ∧
            (∃! ξ_star : ℝ,
              (∀ ξ < ξ_star, deriv (Φ ψ₀) ξ < 0) ∧
              deriv (Φ ψ₀) ξ_star = 0 ∧
              Φ ψ₀ ξ_star < 0 ∧
              (∀ ξ > ξ_star, 0 < deriv (Φ ψ₀) ξ))) ∧
          (∀ ψ₁ < 0, ∀ ψ₂ < 0, ψ₁ ≠ ψ₂ → ∀ τ : ℝ, ∃ ξ : ℝ, Φ ψ₂ ξ ≠ Φ ψ₁ (ξ + τ))) :=
  ⟨minimalSpeed_pos hs, minimalSpeed_def s,
    fun _ hc ↦ exists_oscillating_unbounded_wave_of_lt_minimalSpeed hc.1 hs hc.2,
    fun c hc ↦ ⟨signChangingWave c s hs,
      fun ψ₀ hψ₀ ↦ ⟨isProfileSolution_signChangingWave c hs ψ₀,
        signChangingWave_tendsto_atBot_atTop hs hc hψ₀,
        (signChangingWave_tendsto_zero_atTop ((minimalSpeed_pos hs).trans_le hc) hs ψ₀).1,
        signChangingWave_tendsto_asympSlopeMinus hs hc hψ₀,
        existsUnique_turningPoint_signChangingWave hs hc hψ₀⟩,
      fun _ hψ₁ _ _ hne τ ↦ signChangingWave_not_translate hs hc hψ₁ hne τ⟩⟩

end MainTheorem

end Papers.arxiv_2605_07198
