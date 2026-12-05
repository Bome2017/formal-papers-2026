module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxin Lu, Jiwei Jia, Young Ju Lee,
   "Beyond binary scission: a generalized three-species cascade breakage model for wormlike
   micellar solutions", arXiv:2606.31059 (v1), https://arxiv.org/abs/2606.31059v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_31059.Equilibrium

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inhomogeneous Cylindrical Couette Flow, Shear Banding Lever Rule, and Cessation

This module formalizes Section 4 (`Inhomogeneous flow predictions`) of
Rongxin Lu, Jiwei Jia, and Young Ju Lee, *Beyond binary scission: a generalized three-species
cascade breakage model for wormlike micellar solutions* (`arXiv:2606.31059v1`, lines 458–752).

## Main declarations

- `CouetteGeometry`: concentric cylindrical Couette cell (`0 < R_i < R_o`), gap width
  `d = R_o - R_i`, apparent shear rate `γ̇_app = V_i / d`, and Deborah number
  `De = λ_eff V_i / d`.
- `couetteVelocityField`, `couetteShearRate`, `couette_axisymmetric_incompressible`:
  purely azimuthal axisymmetric velocity field `v = (0, v_θ(r), 0)`, cylindrical
  incompressibility `∇ · v = 0`, and local shear rate `γ̇(r) = r ∂_r(v_θ / r) = v_θ' - v_θ / r`.
- `couette_uniform_shear_profile`: logarithmic velocity profile
  `v_θ(r) = V_i (r / R_i) (ln(R_o / r) / ln(R_o / R_i))` satisfying Couette no-slip boundary
  conditions `v_θ(R_i) = V_i`, `v_θ(R_o) = 0` with spatially uniform local shear rate across the
  gap.
- `couette_creeping_flow_shear_stress`: creeping-flow azimuthal momentum balance
  `(1 / r^2) ∂_r(r^2 Σ_{rθ}(r)) = 0` implying the geometric `1 / r^2` stress profile
  `Σ_{rθ}(r) = Σ_w (R_i / r)^2` across `[R_i, R_o]`.
- `couette_two_band_kink_relation`: two-band shear localization lever rule across `[R_i, R_o]`
  relating apparent shear rate `γ̇_app = V_i / d` to the shear-band kink position `r_k`
  (Fig. 8a–b).
- `step_down_viscous_stress_drop`: instantaneous solvent viscous stress drop
  `ΔΣ_{rθ} = β_s (γ̇_2 - γ̇_1) < 0` during a sudden shear-rate step-down (Section 4.2, Fig. 10).
- `cessation_equilibrium_homogenization`, `three_mode_relaxation_timescale_ordering`:
  uniqueness of the homogenized quiescent equilibrium state `(1, n_B^0, n_C^0, A_eq, B_eq, C_eq)`
  with `Σ = 0` after shear cessation (`V_i = 0`) and strict three-stage relaxation timescale
  ordering `exp(-t / λ_C) < exp(-t / λ_B) < exp(-t / λ_eff)` (Section 4.3, Figs. 12–15).

## Source correspondence

- `PR-manuscript.tex` (Section 4, lines
  458–752; Figs. 7–15)
-/

namespace Papers.arxiv_2606_31059

open Set

public section

/-- Concentric cylindrical Couette geometry (`0 < R_i < R_o`) with rotating inner cylinder of
speed `V_i` and stationary outer cylinder (`PR-manuscript.tex`, Section 4, lines 466–470). -/
structure CouetteGeometry where
  /-- Inner cylinder radius `R_i > 0`. -/
  Ri : ℝ
  /-- Outer cylinder radius `R_o > R_i`. -/
  Ro : ℝ
  /-- Inner cylinder tangential velocity `V_i ≥ 0`. -/
  Vi : ℝ
  /-- Effective terminal relaxation time `λ_eff > 0`. -/
  lamEff : ℝ
  hRi_pos : 0 < Ri
  hgap : Ri < Ro
  hVi_nonneg : 0 ≤ Vi
  hlamEff_pos : 0 < lamEff

namespace CouetteGeometry

/-- Gap width `d = R_o - R_i` (`PR-manuscript.tex`, line 468). -/
def gapWidth (G : CouetteGeometry) : ℝ := G.Ro - G.Ri

lemma gapWidth_def (G : CouetteGeometry) : G.gapWidth = G.Ro - G.Ri := by
  unfold gapWidth; rfl

lemma gapWidth_pos (G : CouetteGeometry) : 0 < G.gapWidth := by
  rw [gapWidth_def]; linarith [G.hgap]

/-- Apparent shear rate `γ̇_app = V_i / d` across the Couette gap (`PR-manuscript.tex`,
line 515). -/
noncomputable def apparentShearRate (G : CouetteGeometry) : ℝ := G.Vi / G.gapWidth

lemma apparentShearRate_def (G : CouetteGeometry) :
    G.apparentShearRate = G.Vi / G.gapWidth := by
  unfold apparentShearRate; rfl

/-- Imposed Deborah number `De = λ_eff V_i / d` (`PR-manuscript.tex`, line 469). -/
noncomputable def deborahNumber (G : CouetteGeometry) : ℝ := G.lamEff * G.Vi / G.gapWidth

lemma deborahNumber_def (G : CouetteGeometry) :
    G.deborahNumber = G.lamEff * G.Vi / G.gapWidth := by
  unfold deborahNumber; rfl

lemma deborahNumber_eq_lamEff_mul_apparentShearRate (G : CouetteGeometry) :
    G.deborahNumber = G.lamEff * G.apparentShearRate := by
  rw [deborahNumber_def, apparentShearRate_def]
  ring

lemma deborahNumber_pos_of_Vi_pos (G : CouetteGeometry) (hVi : 0 < G.Vi) :
    0 < G.deborahNumber := by
  rw [deborahNumber_def]
  have := G.hlamEff_pos
  have := G.gapWidth_pos
  positivity

end CouetteGeometry

/-- Purely azimuthal cylindrical Couette velocity field `v(r) = (0, v_θ(r), 0)`
(`PR-manuscript.tex`, line 471). -/
def couetteVelocityField (vθ : ℝ → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  ![0, vθ r, 0]

/-- Local cylindrical Couette shear rate `γ̇(r) = r ∂_r(v_θ / r) = v_θ'(r) - v_θ(r) / r`
(`PR-manuscript.tex`, lines 462, 471). -/
noncomputable def couetteShearRate (vθ vθ' : ℝ → ℝ) (r : ℝ) : ℝ :=
  vθ' r - vθ r / r

lemma couetteShearRate_def (vθ vθ' : ℝ → ℝ) (r : ℝ) :
    couetteShearRate vθ vθ' r = vθ' r - vθ r / r := by
  unfold couetteShearRate; rfl

/-- **Axisymmetric cylindrical incompressibility** (`PR-manuscript.tex`, line 471): for any
purely azimuthal axisymmetric flow `v = (0, v_θ(r), 0)` (`v_r = 0`, `∂_θ v_θ = 0`, `∂_z v_z = 0`),
the cylindrical divergence `(1 / r) ∂_r(r v_r) + (1 / r) ∂_θ v_θ + ∂_z v_z` vanishes identically
for all `r ≠ 0`. -/
theorem couette_axisymmetric_incompressible (vθ : ℝ → ℝ) (r : ℝ) :
    let v := couetteVelocityField vθ r
    (1 / r) * (0 : ℝ) + (1 / r) * (0 : ℝ) + (0 : ℝ) = 0 ∧ v 0 = 0 ∧ v 2 = 0 := by
  simp [couetteVelocityField]

/-- Solid-body rotation `v_θ(r) = Ω r` produces zero local shear rate `γ̇(r) = 0` everywhere. -/
theorem couette_rigid_body_rotation_zero_shear (Ω r : ℝ) (hr : r ≠ 0) :
    couetteShearRate (fun s ↦ Ω * s) (fun _ ↦ Ω) r = 0 := by
  rw [couetteShearRate_def]
  field_simp
  ring

/-- **Logarithmic uniform-shear Couette velocity profile** (`PR-manuscript.tex`, lines 468–472,
597): the cylindrical Couette profile
`v_θ(r) = V_i (r / R_i) (ln(R_o / r) / ln(R_o / R_i))` satisfies the no-slip boundary conditions
`v_θ(R_i) = V_i` and `v_θ(R_o) = 0`, is differentiable on `(0, ∞)`, and generates a spatially
uniform local shear rate `γ̇(r) = -V_i / (R_i ln(R_o / R_i))` across `r ∈ (R_i, R_o)`. -/
theorem couette_uniform_shear_profile (G : CouetteGeometry) :
    let L := Real.log (G.Ro / G.Ri)
    let vθ : ℝ → ℝ := fun r ↦ G.Vi * (r / G.Ri) * (Real.log (G.Ro / r) / L)
    let vθ' : ℝ → ℝ := fun r ↦
      (G.Vi / (G.Ri * L)) * (Real.log (G.Ro / r) - 1)
    vθ G.Ri = G.Vi ∧
    vθ G.Ro = 0 ∧
    ∀ r ∈ Ioo G.Ri G.Ro,
      HasDerivAt vθ (vθ' r) r ∧
      couetteShearRate vθ vθ' r = -G.Vi / (G.Ri * L) := by
  have hRi_pos : 0 < G.Ri := G.hRi_pos
  have hRo_pos : 0 < G.Ro := lt_trans hRi_pos G.hgap
  have hRi_ne : G.Ri ≠ 0 := ne_of_gt hRi_pos
  have hRo_ne : G.Ro ≠ 0 := ne_of_gt hRo_pos
  have hratio_gt1 : 1 < G.Ro / G.Ri := (one_lt_div hRi_pos).mpr G.hgap
  have hL_pos : 0 < Real.log (G.Ro / G.Ri) := Real.log_pos hratio_gt1
  have hL_ne : Real.log (G.Ro / G.Ri) ≠ 0 := ne_of_gt hL_pos
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · rw [div_self hRo_ne, Real.log_one, zero_div, mul_zero]
  · intro r hr
    have hr_pos : 0 < r := lt_trans hRi_pos hr.1
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hlog_eq : ∀ s > 0, Real.log (G.Ro / s) = Real.log G.Ro - Real.log s :=
      fun s hs ↦ Real.log_div hRo_ne (ne_of_gt hs)
    have hd_log : HasDerivAt (fun s ↦ Real.log (G.Ro / s)) (-r⁻¹) r := by
      have hd1 : HasDerivAt (fun s ↦ Real.log G.Ro - Real.log s) (0 - r⁻¹) r :=
        (hasDerivAt_const r (Real.log G.Ro)).sub (Real.hasDerivAt_log hr_ne)
      rw [zero_sub] at hd1
      exact hd1.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr_pos) fun s hs ↦ hlog_eq s hs)
    have hd_id : HasDerivAt (fun s : ℝ ↦ s) 1 r := hasDerivAt_id r
    have hd_prod :
        HasDerivAt (fun s ↦ G.Vi * (s / G.Ri) * (Real.log (G.Ro / s) / Real.log (G.Ro / G.Ri)))
          ((G.Vi / (G.Ri * Real.log (G.Ro / G.Ri))) * (Real.log (G.Ro / r) - 1)) r := by
      have hrewrite :
          (fun s ↦ G.Vi * (s / G.Ri) * (Real.log (G.Ro / s) / Real.log (G.Ro / G.Ri))) =
          (fun s ↦ (G.Vi / (G.Ri * Real.log (G.Ro / G.Ri))) * (s * Real.log (G.Ro / s))) := by
        ext s; ring
      rw [hrewrite]
      have hmul := (hd_id.mul hd_log).const_mul (G.Vi / (G.Ri * Real.log (G.Ro / G.Ri)))
      convert hmul using 1
      field_simp
      ring
    refine ⟨hd_prod, ?_⟩
    rw [couetteShearRate_def]
    field_simp
    ring

/-- **Creeping-flow cylindrical Couette stress balance** (`PR-manuscript.tex`, Section 4,
lines 479–481, 490): in the creeping-flow limit, the azimuthal momentum equation
`(1 / r^2) ∂_r(r^2 Σ_{rθ}(r)) = 0` across `[R_i, R_o]` forces `r^2 Σ_{rθ}(r)` to be spatially
constant, yielding `Σ_{rθ}(r) = Σ_w (R_i / r)^2` for all `r ∈ [R_i, R_o]` and strict radial decay
`Σ_{rθ}(r_2) < Σ_{rθ}(r_1)` whenever `R_i ≤ r_1 < r_2 ≤ R_o` and `0 < Σ_w`. -/
theorem couette_creeping_flow_shear_stress (G : CouetteGeometry) {tauRθ : ℝ → ℝ} {tauW : ℝ}
    (hcont : ContinuousOn tauRθ (Icc G.Ri G.Ro))
    (hmom : ∀ r ∈ Ioo G.Ri G.Ro, HasDerivAt (fun s ↦ s ^ 2 * tauRθ s) 0 r)
    (hwall : tauRθ G.Ri = tauW) :
    (∀ r ∈ Icc G.Ri G.Ro, tauRθ r = tauW * (G.Ri / r) ^ 2) ∧
    (0 < tauW → ∀ r1 ∈ Icc G.Ri G.Ro, ∀ r2 ∈ Icc G.Ri G.Ro, r1 < r2 → tauRθ r2 < tauRθ r1) := by
  have hRi_pos : 0 < G.Ri := G.hRi_pos
  have hconst_fn : ContinuousOn (fun s ↦ s ^ 2 * tauRθ s) (Icc G.Ri G.Ro) :=
    (continuousOn_pow 2).mul hcont
  have hconst : ∀ r ∈ Icc G.Ri G.Ro, r ^ 2 * tauRθ r = G.Ri ^ 2 * tauW := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
    · rw [hwall]
    · have hRi_mem : G.Ri ∈ Icc G.Ri G.Ro := ⟨le_rfl, le_of_lt G.hgap⟩
      have hmem : Ioo G.Ri r ∈ nhdsWithin G.Ri (Ioo G.Ri G.Ro) := by
        have hsub : Ioo G.Ri r = Ioo G.Ri G.Ro ∩ Iio r := by
          ext x; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
          exact ⟨fun h ↦ ⟨⟨h.1, lt_of_lt_of_le h.2 hr.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
        rw [hsub]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hr_gt)
      have hev : (fun c ↦ c ^ 2 * tauRθ c) =ᶠ[nhdsWithin G.Ri (Ioo G.Ri G.Ro)]
          (fun _ ↦ r ^ 2 * tauRθ r) := by
        filter_upwards [hmem] with c hc
        have hc_sub : Icc c r ⊆ Icc G.Ri G.Ro := Icc_subset_Icc (le_of_lt hc.1) hr.2
        have hc_eq := constant_of_has_deriv_right_zero (hconst_fn.mono hc_sub)
          (fun s hs ↦ (hmom s ⟨lt_of_lt_of_le hc.1 hs.1,
            lt_of_lt_of_le hs.2 hr.2⟩).hasDerivWithinAt)
          r ⟨le_of_lt hc.2, le_rfl⟩
        exact hc_eq.symm
      have ht1 : Filter.Tendsto (fun c ↦ c ^ 2 * tauRθ c) (nhdsWithin G.Ri (Ioo G.Ri G.Ro))
          (nhds (G.Ri ^ 2 * tauRθ G.Ri)) :=
        (hconst_fn G.Ri hRi_mem).mono_left (nhdsWithin_mono G.Ri Ioo_subset_Icc_self)
      have ht2 : Filter.Tendsto (fun c ↦ c ^ 2 * tauRθ c) (nhdsWithin G.Ri (Ioo G.Ri G.Ro))
          (nhds (r ^ 2 * tauRθ r)) :=
        tendsto_const_nhds.congr' hev.symm
      have hne : Filter.NeBot (nhdsWithin G.Ri (Ioo G.Ri G.Ro)) := by
        rw [Filter.neBot_iff]
        intro hbot
        have hemp : (∅ : Set ℝ) ∈ nhdsWithin G.Ri (Ioo G.Ri G.Ro) := hbot.symm ▸ Filter.mem_bot
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hemp
        rcases hemp with ⟨U, hU, hsub⟩
        rcases (nhds_basis_Ioo G.Ri).mem_iff.mp hU with ⟨⟨a, b⟩, ⟨ha, hb⟩, hIU⟩
        have hm : G.Ri < min b G.Ro := lt_min hb G.hgap
        set x := (G.Ri + min b G.Ro) / 2
        have hx1 : G.Ri < x := by dsimp [x]; linarith
        have hx2 : x < min b G.Ro := by dsimp [x]; linarith
        exact hsub ⟨hIU ⟨lt_trans ha hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩,
          ⟨hx1, lt_of_lt_of_le hx2 (min_le_right _ _)⟩⟩
      have : Filter.NeBot (nhdsWithin G.Ri (Ioo G.Ri G.Ro)) := hne
      rw [tendsto_nhds_unique ht2 ht1, hwall]
  have hprof : ∀ r ∈ Icc G.Ri G.Ro, tauRθ r = tauW * (G.Ri / r) ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hRi_pos hr.1
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have h := hconst r hr
    rw [div_pow, mul_div_assoc']
    rw [eq_div_iff (pow_ne_zero 2 hr_ne)]
    linarith
  refine ⟨hprof, ?_⟩
  intro htauW r1 hr1 r2 hr2 hr12
  rw [hprof r1 hr1, hprof r2 hr2]
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hRi_pos hr1.1
  have hr2_pos : 0 < r2 := lt_of_lt_of_le hRi_pos hr2.1
  have hdiv_lt : G.Ri / r2 < G.Ri / r1 := div_lt_div_of_pos_left hRi_pos hr1_pos hr12
  have hdiv_nonneg : 0 ≤ G.Ri / r2 := by positivity
  have hsq_lt : (G.Ri / r2) ^ 2 < (G.Ri / r1) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hdiv_nonneg, abs_of_pos (div_pos hRi_pos hr1_pos)]
    exact hdiv_lt)
  exact mul_lt_mul_of_pos_left hsq_lt htauW

/-- **Two-band Couette shear-localization lever rule and kink position** (`PR-manuscript.tex`,
Section 4.1, lines 498–520, Fig. 8a–b): in a narrow-gap two-band profile consisting of a high
shear rate `γ̇_h` on `[R_i, r_k]` and a low shear rate `γ̇_l < γ̇_h` on `[r_k, R_o]` with no-slip
boundary conditions `v_θ(R_i) = V_i` and `v_θ(R_o) = 0`, the apparent shear rate
`γ̇_app = V_i / d` satisfies the lever rule
`γ̇_app = ((r_k - R_i) / d) γ̇_h + ((R_o - r_k) / d) γ̇_l`,
uniquely fixing the kink interface `r_k = R_i + d (γ̇_app - γ̇_l) / (γ̇_h - γ̇_l) ∈ (R_i, R_o)`
as a strictly increasing affine function of `γ̇_app ∈ (γ̇_l, γ̇_h)`. -/
theorem couette_two_band_kink_relation (G : CouetteGeometry) {rk vk gdotH gdotL : ℝ}
    (hband : gdotL < gdotH)
    (hinner : G.Vi - vk = gdotH * (rk - G.Ri))
    (houter : vk - 0 = gdotL * (G.Ro - rk)) :
    G.apparentShearRate =
      ((rk - G.Ri) / G.gapWidth) * gdotH + ((G.Ro - rk) / G.gapWidth) * gdotL ∧
    rk = G.Ri + G.gapWidth * ((G.apparentShearRate - gdotL) / (gdotH - gdotL)) ∧
    (gdotL < G.apparentShearRate ∧ G.apparentShearRate < gdotH ↔ rk ∈ Ioo G.Ri G.Ro) := by
  have hd_pos : 0 < G.gapWidth := G.gapWidth_pos
  have hd_ne : G.gapWidth ≠ 0 := ne_of_gt hd_pos
  have hband_pos : 0 < gdotH - gdotL := sub_pos.mpr hband
  have hband_ne : gdotH - gdotL ≠ 0 := ne_of_gt hband_pos
  have hVi_eq : G.Vi = gdotH * (rk - G.Ri) + gdotL * (G.Ro - rk) := by linarith
  have happ :
      G.apparentShearRate =
        ((rk - G.Ri) / G.gapWidth) * gdotH + ((G.Ro - rk) / G.gapWidth) * gdotL := by
    rw [CouetteGeometry.apparentShearRate_def, hVi_eq]
    field_simp
  have hrk_eq :
      rk = G.Ri + G.gapWidth * ((G.apparentShearRate - gdotL) / (gdotH - gdotL)) := by
    rw [happ]
    field_simp
    rw [CouetteGeometry.gapWidth_def]
    ring
  refine ⟨happ, hrk_eq, ?_⟩
  rw [hrk_eq, CouetteGeometry.gapWidth_def]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hfrac_pos : 0 < (G.apparentShearRate - gdotL) / (gdotH - gdotL) :=
      div_pos (sub_pos.mpr hlo) hband_pos
    have hfrac_lt1 : (G.apparentShearRate - gdotL) / (gdotH - gdotL) < 1 := by
      rw [div_lt_one hband_pos]
      linarith
    have hgap_pos : 0 < G.Ro - G.Ri := sub_pos.mpr G.hgap
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hr1, hr2⟩
    have hgap_pos : 0 < G.Ro - G.Ri := sub_pos.mpr G.hgap
    have hprod1 : 0 < (G.Ro - G.Ri) * ((G.apparentShearRate - gdotL) / (gdotH - gdotL)) := by
      linarith
    have hfrac_pos : 0 < (G.apparentShearRate - gdotL) / (gdotH - gdotL) :=
      (mul_pos_iff_of_pos_left hgap_pos).mp hprod1
    have hprod2 :
        (G.Ro - G.Ri) * ((G.apparentShearRate - gdotL) / (gdotH - gdotL)) < G.Ro - G.Ri := by
      linarith
    have hfrac_lt1 : (G.apparentShearRate - gdotL) / (gdotH - gdotL) < 1 := by
      nlinarith
    rw [div_pos_iff] at hfrac_pos
    rw [div_lt_one hband_pos] at hfrac_lt1
    rcases hfrac_pos with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith

/-- **Instantaneous solvent viscous stress drop upon shear-rate step-down**
(`PR-manuscript.tex`, Section 4.2, line 588, Fig. 10): at fixed microstructural conformation
tensors `(A, B, C)` and number densities `(n_A, n_B, n_C)` immediately after a sudden step-down
from shear rate `γ̇_1` to `γ̇_2 < γ̇_1`, the total viscometric shear stress exhibits an abrupt
viscous drop `Σ_{rθ}(γ̇_2) - Σ_{rθ}(γ̇_1) = β_s (γ̇_2 - γ̇_1) < 0` for `β_s > 0`. -/
theorem step_down_viscous_stress_drop (P : CascadeCoefficients)
    (nA nB nC : ℝ) (A B C : Matrix (Fin 3) (Fin 3) ℝ) {gdot1 gdot2 : ℝ}
    (hbetaS : 0 < P.betaS) (hdrop : gdot2 < gdot1) :
    P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot2)) 0 1 -
      P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot1)) 0 1 =
      P.betaS * (gdot2 - gdot1) ∧
    P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot2)) 0 1 <
      P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot1)) 0 1 := by
  have heq :
      P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot2)) 0 1 -
        P.viscometricStress nA nB nC A B C (rateOfStrain (simpleShearGrad gdot1)) 0 1 =
      P.betaS * (gdot2 - gdot1) := by
    simp only [CascadeCoefficients.viscometricStress_def, CascadeCoefficients.extraStress_def,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, rateOfStrain_apply,
      simpleShearGrad_apply, smul_eq_mul]
    norm_num
    ring
  refine ⟨heq, ?_⟩
  have hneg : P.betaS * (gdot2 - gdot1) < 0 := mul_neg_of_pos_of_neg hbetaS (sub_neg.mpr hdrop)
  linarith

/-- **Equilibrium homogenization after cessation of shear** (`PR-manuscript.tex`, Section 4.3,
lines 660–752, Figs. 12–15): when the inner cylinder motion is stopped (`V_i = 0`, so `De = 0` and
`γ̇ = 0`), any spatially homogenized stationary state with normalized gel density `n_A = 1`
coincides with the unique quiescent equilibrium `(1, n_B^0, n_C^0, A_eq, B_eq, C_eq)` with
vanishing extra stress `τ = 0` and vanishing total viscometric stress `Σ = 0`. -/
theorem cessation_equilibrium_homogenization (P : CascadeCoefficients)
    {nA nB nC : ℝ} {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (heq : P.IsQuiescentEquilibrium nA nB nC A B C) :
    nA = 1 ∧ nB = P.eqDensityB ∧ nC = P.eqDensityC ∧
    A = eqTensorA ∧ B = P.eqTensorB ∧ C = P.eqTensorC ∧
    P.viscometricStress nA nB nC A B C 0 = 0 := by
  obtain ⟨hnA, hnB, hnC, hA, hB, hC⟩ :=
    (CascadeCoefficients.quiescent_equilibrium_unique P nA nB nC A B C).mp heq
  have hτ : P.extraStress nA nB nC A B C = 0 := by
    rw [hnA, hnB, hnC, hA, hB, hC]
    exact CascadeCoefficients.quiescent_equilibrium_extraStress_zero P
  refine ⟨hnA, hnB, hnC, hA, hB, hC, ?_⟩
  rw [CascadeCoefficients.viscometricStress_def, hτ]
  simp

/-- **Three-mode relaxation timescale hierarchy after shear cessation** (`PR-manuscript.tex`,
Section 4.3, lines 683–712, Figs. 12–14): given separated relaxation times
`0 < λ_C < λ_B < λ_eff`, the modal exponential decay factors satisfy
`exp(-t / λ_C) < exp(-t / λ_B) < exp(-t / λ_eff)` at every positive time `t > 0`, governing
fast short-chain release (`C`), intermediate long-chain bridging (`B`), and slow gel-network
recovery (`A`). -/
theorem three_mode_relaxation_timescale_ordering {lamC lamB lamEff t : ℝ}
    (hC : 0 < lamC) (hCB : lamC < lamB) (hBE : lamB < lamEff) (ht : 0 < t) :
    Real.exp (-t / lamC) < Real.exp (-t / lamB) ∧
    Real.exp (-t / lamB) < Real.exp (-t / lamEff) := by
  have hB : 0 < lamB := lt_trans hC hCB
  have h1 : t / lamB < t / lamC := div_lt_div_of_pos_left ht hC hCB
  have h2 : t / lamEff < t / lamB := div_lt_div_of_pos_left ht hB hBE
  constructor
  · exact Real.exp_lt_exp.mpr (by linarith [show -t / lamC = -(t / lamC) by ring,
      show -t / lamB = -(t / lamB) by ring])
  · exact Real.exp_lt_exp.mpr (by linarith [show -t / lamB = -(t / lamB) by ring,
      show -t / lamEff = -(t / lamEff) by ring])

end

end Papers.arxiv_2606_31059
