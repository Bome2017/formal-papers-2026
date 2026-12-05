module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sharp-Interface Limit and Rankine–Hugoniot Jump Conditions

Sharp-interface limit ($\Delta T \to 0$, mushy thickness $s_2 - s_1 \to 0$) of the improved
low-Mach velocity-divergence constraint and distributional equivalence with the classical
sharp-interface Stefan jump relations under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.finiteWidth_velocity_jump_eq`,
  `Papers.arxiv_2608_00960.reynoldsTransport_piecewise_const`,
  `Papers.arxiv_2608_00960.reynoldsTransport_piecewise`
- `Papers.arxiv_2608_00960.rankineHugoniot_mass_jump`,
  `Papers.arxiv_2608_00960.rankineHugoniot_liquid_vel_of_solid_zero`,
  `Papers.arxiv_2608_00960.rankineHugoniot_heat_flux_jump`,
  `Papers.arxiv_2608_00960.sharpInterface_coeff_cancellation`
- `Papers.arxiv_2608_00960.weak_jump_pairing`,
  `Papers.arxiv_2608_00960.weak_div_sharp_velocity`,
  `Papers.arxiv_2608_00960.weak_div_sharp_heatFlux`,
  `Papers.arxiv_2608_00960.mushySource_tendsto_sharp_limit`

## Source correspondence & errata

- `paper.tex`: `sec_improved_low_mach`,
  `subsec_MassBalance_enthalpy_eqns`, `eqn_divu_casewise`, `eqn_divu_sharp`, `eqn_heat_flux_jump`.
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### Finite-Width Mushy Velocity Jump -/

/-- Finite-$\Delta T$ integral velocity jump across $[s_1, s_2]$ under boundary flux continuity
$\mathrm{flux}(s_1) = \kappa^{\mathrm{S}} q^{\mathrm{S}}$ and
$\mathrm{flux}(s_2) = \kappa^{\mathrm{L}} q^{\mathrm{L}}$. -/
theorem finiteWidth_velocity_jump_eq (p : ThermophysicalParams) {s₁ s₂ qS qL : ℝ} {u flux : ℝ → ℝ}
    (hu_diff : ∀ x ∈ Set.uIcc s₁ s₂, DifferentiableAt ℝ u x)
    (hflux_diff : ∀ x ∈ Set.uIcc s₁ s₂, DifferentiableAt ℝ flux x)
    (hu_int : IntervalIntegrable (deriv u) volume s₁ s₂)
    (hflux_int : IntervalIntegrable (deriv flux) volume s₁ s₂)
    (hdiv : ∀ x ∈ Set.uIcc s₁ s₂,
      deriv u x = ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * deriv flux x)
    (hbc₁ : flux s₁ = p.κS * qS) (hbc₂ : flux s₂ = p.κL * qL) :
    u s₂ - u s₁ =
      ((p.ρS - p.ρL) / (p.ρL * p.ρS * (p.hliq - p.hsol))) * (p.κL * qL - p.κS * qS) := by
  have hu_eq := intervalIntegral.integral_deriv_eq_sub hu_diff hu_int
  have hflux_eq := intervalIntegral.integral_deriv_eq_sub hflux_diff hflux_int
  have hint_eq : ∫ x in s₁..s₂, deriv u x =
      ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) *
        ∫ x in s₁..s₂, deriv flux x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x hx ↦ hdiv x hx
  rw [← hu_eq, hint_eq, hflux_eq, hbc₁, hbc₂, p.hliq_sub_hsol]; ring

/-! ### One-Dimensional Moving-Interface Reynolds Transport -/

/-- Reynolds transport derivative for piecewise time-independent integrable profiles separated by
a $C^1$ moving interface $x = s(t)$. -/
theorem reynoldsTransport_piecewise_const {a b t₀ : ℝ} {s : ℝ → ℝ} {u_n : ℝ}
    (hs : HasDerivAt s u_n t₀) {fS fL : ℝ → ℝ}
    (hfS_int : IntervalIntegrable fS volume a (s t₀))
    (hfS_meas : StronglyMeasurableAtFilter fS (𝓝 (s t₀)) volume)
    (hfS_cont : ContinuousAt fS (s t₀))
    (hfL_int : IntervalIntegrable fL volume (s t₀) b)
    (hfL_meas : StronglyMeasurableAtFilter fL (𝓝 (s t₀)) volume)
    (hfL_cont : ContinuousAt fL (s t₀)) :
    HasDerivAt (fun t ↦ (∫ x in a..(s t), fS x) + ∫ x in (s t)..b, fL x)
      ((fS (s t₀) - fL (s t₀)) * u_n) t₀ := by
  have h1 := (intervalIntegral.integral_hasDerivAt_right hfS_int hfS_meas hfS_cont).comp t₀ hs
  have h2 := (intervalIntegral.integral_hasDerivAt_left hfL_int hfL_meas hfL_cont).comp t₀ hs
  exact (show HasDerivAt (fun t ↦ (∫ x in a..(s t), fS x) + ∫ x in (s t)..b, fL x)
    (fS (s t₀) * u_n + -fL (s t₀) * u_n) t₀ from h1.add h2).congr_deriv (by ring)

/-- Auxiliary Leibniz differentiation rule on $[a, s(t)]$ across a moving upper endpoint. -/
private lemma reynoldsTransport_left_piece {a t₀ : ℝ} {s : ℝ → ℝ} {u_n : ℝ}
    (hs : HasDerivAt s u_n t₀) {f : ℝ → ℝ → ℝ} {I' : ℝ}
    (h_fixed : HasDerivAt (fun t ↦ ∫ x in a..(s t₀), f t x) I' t₀)
    (hf_cont : ContinuousAt (Function.uncurry f) (t₀, s t₀))
    (hf_int_fixed : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (f t) volume a (s t₀))
    (hf_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (f t) volume (s t₀) (s t))
    (hf0_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (f t₀) volume (s t₀) (s t))
    (hf0_meas : StronglyMeasurableAtFilter (f t₀) (𝓝 (s t₀)) volume) :
    HasDerivAt (fun t ↦ ∫ x in a..(s t), f t x) (I' + f t₀ (s t₀) * u_n) t₀ := by
  have hf0_cont := hf_cont.comp (continuousAt_const.prodMk continuousAt_id)
  have h_tip : HasDerivAt (fun t ↦ ∫ x in (s t₀)..(s t), f t₀ x) (f t₀ (s t₀) * u_n) t₀ :=
    (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hf0_meas hf0_cont).comp
      t₀ hs
  rw [hasDerivAt_iff_isLittleO]
  have h1_o : (fun x' ↦ ((∫ x in a..(s t₀), f x' x) - ∫ x in a..(s t₀), f t₀ x) -
      (x' - t₀) • I') =o[𝓝 t₀] fun x' ↦ x' - t₀ := hasDerivAt_iff_isLittleO.mp h_fixed
  have h2_o : (fun x' ↦ ((∫ x in (s t₀)..(s x'), f t₀ x) - ∫ x in (s t₀)..(s t₀), f t₀ x) -
      (x' - t₀) • (f t₀ (s t₀) * u_n)) =o[𝓝 t₀] fun x' ↦ x' - t₀ :=
    hasDerivAt_iff_isLittleO.mp h_tip
  have h_eq : (fun x' ↦
      (((∫ x in a..(s t₀), f x' x) - ∫ x in a..(s t₀), f t₀ x) - (x' - t₀) • I') +
      (((∫ x in (s t₀)..(s x'), f t₀ x) - ∫ x in (s t₀)..(s t₀), f t₀ x) -
        (x' - t₀) • (f t₀ (s t₀) * u_n)) +
      ∫ x in (s t₀)..(s x'), (f x' x - f t₀ x)) =ᶠ[𝓝 t₀]
      fun x' ↦ (∫ x in a..(s x'), f x' x) - (∫ x in a..(s t₀), f t₀ x) -
        (x' - t₀) • (I' + f t₀ (s t₀) * u_n) := by
    filter_upwards [hf_int_fixed, hf_int_tip, hf0_int_tip] with t h1 h2 h3
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsub := intervalIntegral.integral_sub h2 h3
    have hsame : ∫ x in (s t₀)..(s t₀), f t₀ x = 0 := intervalIntegral.integral_same
    rw [hsub, hsame, ← hadd]; simp only [smul_eq_mul]; ring
  have h3_o : (fun t ↦ ∫ x in (s t₀)..(s t), (f t x - f t₀ x)) =o[𝓝 t₀] fun t ↦ t - t₀ := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨C, hC_pos, hC⟩ : ∃ C > 0, ∀ᶠ t in 𝓝 t₀, ‖s t - s t₀‖ ≤ C * ‖t - t₀‖ := by
      obtain ⟨C, hC⟩ := hs.isBigO_sub.bound
      exact ⟨max C 1, by positivity, hC.mono fun t ht ↦
        ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    set ε : ℝ := c / (2 * C)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont ε (by positivity)
    filter_upwards [hs.continuousAt.eventually (Metric.ball_mem_nhds (s t₀) hδ_pos),
      Metric.ball_mem_nhds t₀ hδ_pos, hC] with t hst htt hCb
    have h_norm : ‖∫ x in (s t₀)..(s t), (f t x - f t₀ x)‖ ≤ (2 * ε) * |s t - s t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      have h_dx : dist x (s t₀) < δ := by
        rw [Real.dist_eq] at hst ⊢
        rcases le_total (s t₀) (s t) with hle | hle
        · rw [Set.uIoc_of_le hle] at hx; rw [abs_of_pos (sub_pos.mpr hx.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hst; linarith [hx.2]
        · rw [Set.uIoc_of_ge hle] at hx; rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hst; linarith [hx.1]
      have h1 := hδ (show dist (t, x) (t₀, s t₀) < δ from
        by rw [Prod.dist_eq]; exact max_lt htt h_dx)
      have h2 := hδ (show dist (t₀, x) (t₀, s t₀) < δ from
        by rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos h_dx)
      dsimp only [Function.uncurry] at h1 h2
      rw [Real.dist_eq] at h1 h2; rw [Real.norm_eq_abs]
      calc |f t x - f t₀ x| = |(f t x - f t₀ (s t₀)) - (f t₀ x - f t₀ (s t₀))| := by ring_nf
        _ ≤ |f t x - f t₀ (s t₀)| + |f t₀ x - f t₀ (s t₀)| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    calc ‖∫ x in (s t₀)..(s t), (f t x - f t₀ x)‖
        ≤ (2 * ε) * ‖s t - s t₀‖ := by simpa [Real.norm_eq_abs] using h_norm
      _ ≤ (2 * ε) * (C * ‖t - t₀‖) := mul_le_mul_of_nonneg_left hCb (by positivity)
      _ = c * ‖t - t₀‖ := by
        simp only [ε]; have hCne : C ≠ 0 := hC_pos.ne'; field_simp [hCne]
  exact ((h1_o.add h2_o).add h3_o).congr' h_eq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Reynolds transport theorem for time-dependent fields $f^{\mathrm{S}}, f^{\mathrm{L}}$
separated by a $C^1$ moving interface $x = s(t)$ with velocity $u_n = s'(t_0)$. -/
theorem reynoldsTransport_piecewise {a b t₀ : ℝ} {s : ℝ → ℝ} {u_n : ℝ}
    (hs : HasDerivAt s u_n t₀) {fS fL : ℝ → ℝ → ℝ} {I'S I'L : ℝ}
    (hS_fixed : HasDerivAt (fun t ↦ ∫ x in a..(s t₀), fS t x) I'S t₀)
    (hfS_cont : ContinuousAt (Function.uncurry fS) (t₀, s t₀))
    (hfS_int_fixed : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fS t) volume a (s t₀))
    (hfS_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fS t) volume (s t₀) (s t))
    (hfS0_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fS t₀) volume (s t₀) (s t))
    (hfS0_meas : StronglyMeasurableAtFilter (fS t₀) (𝓝 (s t₀)) volume)
    (hL_fixed : HasDerivAt (fun t ↦ ∫ x in (s t₀)..b, fL t x) I'L t₀)
    (hfL_cont : ContinuousAt (Function.uncurry fL) (t₀, s t₀))
    (hfL_int_fixed : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fL t) volume (s t₀) b)
    (hfL_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fL t) volume (s t₀) (s t))
    (hfL0_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fL t₀) volume (s t₀) (s t))
    (hfL0_meas : StronglyMeasurableAtFilter (fL t₀) (𝓝 (s t₀)) volume) :
    HasDerivAt (fun t ↦ (∫ x in a..(s t), fS t x) + ∫ x in (s t)..b, fL t x)
      (I'S + I'L + (fS t₀ (s t₀) - fL t₀ (s t₀)) * u_n) t₀ := by
  have hL_fixed' : HasDerivAt (fun t ↦ ∫ x in b..(s t₀), fL t x) (-I'L) t₀ := by
    rw [show (fun t ↦ ∫ x in b..(s t₀), fL t x) = fun t ↦ -(∫ x in (s t₀)..b, fL t x) from
      funext fun t ↦ intervalIntegral.integral_symm _ _]; exact hL_fixed.neg
  have hS := reynoldsTransport_left_piece hs hS_fixed hfS_cont hfS_int_fixed hfS_int_tip
    hfS0_int_tip hfS0_meas
  have hL' := reynoldsTransport_left_piece hs hL_fixed' hfL_cont
    (hfL_int_fixed.mono fun _ ht ↦ ht.symm) hfL_int_tip hfL0_int_tip hfL0_meas
  have hL : HasDerivAt (fun t ↦ ∫ x in (s t)..b, fL t x) (I'L - fL t₀ (s t₀) * u_n) t₀ := by
    rw [show (fun t ↦ ∫ x in (s t)..b, fL t x) = fun t ↦ -(∫ x in b..(s t), fL t x) from
      funext fun t ↦ intervalIntegral.integral_symm _ _]
    refine hL'.neg.congr_deriv ?_; ring
  have hadd : HasDerivAt (fun t ↦ (∫ x in a..(s t), fS t x) + ∫ x in (s t)..b, fL t x)
      ((I'S + fS t₀ (s t₀) * u_n) + (I'L - fL t₀ (s t₀) * u_n)) t₀ := hS.add hL
  exact hadd.congr_deriv (by ring)

/-! ### Rankine–Hugoniot Jump Relations and Coefficient Cancellation -/

/-- Rankine–Hugoniot mass jump condition $\rho^{\mathrm{L}}(u^{\mathrm{L}} - u_n) =
\rho^{\mathrm{S}}(u^{\mathrm{S}} - u_n)$ across a $C^1$ moving interface $x = s(t)$. -/
theorem rankineHugoniot_mass_jump (p : ThermophysicalParams) {a b t₀ uS uL u_n : ℝ}
    {s : ℝ → ℝ} (hs : HasDerivAt s u_n t₀)
    (hbal : HasDerivAt (fun t ↦ (∫ _ in a..(s t), p.ρS) + ∫ _ in (s t)..b, p.ρL)
      (p.ρS * uS - p.ρL * uL) t₀) : p.ρL * (uL - u_n) = p.ρS * (uS - u_n) := by
  have hrey := reynoldsTransport_piecewise_const (a := a) (b := b) hs
    intervalIntegrable_const
    ((continuous_const : Continuous (fun _ : ℝ ↦ p.ρS)).stronglyMeasurableAtFilter _ _)
    continuousAt_const intervalIntegrable_const
    ((continuous_const : Continuous (fun _ : ℝ ↦ p.ρL)).stronglyMeasurableAtFilter _ _)
    continuousAt_const
  linarith [hrey.unique hbal]

/-- For a stationary solid phase ($u^{\mathrm{S}} = 0$), the Rankine–Hugoniot mass jump yields
$u^{\mathrm{L}} = (1 - \rho^{\mathrm{S}}/\rho^{\mathrm{L}}) u_n$. -/
theorem rankineHugoniot_liquid_vel_of_solid_zero (p : ThermophysicalParams) {uL u_n : ℝ}
    (hjump : p.ρL * (uL - u_n) = p.ρS * (0 - u_n)) : uL = (1 - p.ρS / p.ρL) * u_n := by
  have hρL := p.hρL.ne'; field_simp [hρL]; linarith

/-- Rankine–Hugoniot heat-flux jump condition
$\kappa^{\mathrm{L}} q^{\mathrm{L}} - \kappa^{\mathrm{S}} q^{\mathrm{S}} =
\rho^{\mathrm{S}}(h^{\mathrm{sol}} - h^{\mathrm{liq}})(u_n - u^{\mathrm{S}})$ across a
$C^1$ moving interface $x = s(t)$. -/
theorem rankineHugoniot_heat_flux_jump (p : ThermophysicalParams)
    {a b t₀ uS uL u_n qS qL Fa Fb : ℝ} {s : ℝ → ℝ} {hS hL : ℝ → ℝ → ℝ}
    (hs : HasDerivAt s u_n t₀) (hhS_if : hS t₀ (s t₀) = p.hsol) (hhL_if : hL t₀ (s t₀) = p.hliq)
    (hS_pde : HasDerivAt (fun t ↦ ∫ x in a..(s t₀), p.ρS * hS t x)
      (Fa - (p.ρS * uS * p.hsol - p.κS * qS)) t₀)
    (hL_pde : HasDerivAt (fun t ↦ ∫ x in (s t₀)..b, p.ρL * hL t x)
      ((p.ρL * uL * p.hliq - p.κL * qL) - Fb) t₀)
    (hfS_cont : ContinuousAt (Function.uncurry (fun t x ↦ p.ρS * hS t x)) (t₀, s t₀))
    (hfS_int_fixed : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fun x ↦ p.ρS * hS t x) volume a (s t₀))
    (hfS_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fun x ↦ p.ρS * hS t x) volume (s t₀) (s t))
    (hfS0_int_tip : ∀ᶠ t in 𝓝 t₀,
      IntervalIntegrable (fun x ↦ p.ρS * hS t₀ x) volume (s t₀) (s t))
    (hfS0_meas : StronglyMeasurableAtFilter (fun x ↦ p.ρS * hS t₀ x) (𝓝 (s t₀)) volume)
    (hfL_cont : ContinuousAt (Function.uncurry (fun t x ↦ p.ρL * hL t x)) (t₀, s t₀))
    (hfL_int_fixed : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fun x ↦ p.ρL * hL t x) volume (s t₀) b)
    (hfL_int_tip : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fun x ↦ p.ρL * hL t x) volume (s t₀) (s t))
    (hfL0_int_tip : ∀ᶠ t in 𝓝 t₀,
      IntervalIntegrable (fun x ↦ p.ρL * hL t₀ x) volume (s t₀) (s t))
    (hfL0_meas : StronglyMeasurableAtFilter (fun x ↦ p.ρL * hL t₀ x) (𝓝 (s t₀)) volume)
    (hglobal : HasDerivAt
      (fun t ↦ (∫ x in a..(s t), p.ρS * hS t x) + ∫ x in (s t)..b, p.ρL * hL t x) (Fa - Fb) t₀)
    (hmass_jump : p.ρL * (uL - u_n) = p.ρS * (uS - u_n)) :
    p.κL * qL - p.κS * qS = p.ρS * (p.hsol - p.hliq) * (u_n - uS) := by
  have hrey := reynoldsTransport_piecewise hs hS_pde hfS_cont hfS_int_fixed hfS_int_tip
    hfS0_int_tip hfS0_meas hL_pde hfL_cont hfL_int_fixed hfL_int_tip hfL0_int_tip hfL0_meas
  have heq := hrey.unique hglobal
  rw [hhS_if, hhL_if] at heq
  have hflux_diff : p.κL * qL - p.κS * qS =
      p.ρL * (uL - u_n) * p.hliq - p.ρS * (uS - u_n) * p.hsol := by linarith
  rw [hflux_diff, hmass_jump]; ring

/-- Algebraic cancellation recovering the sharp-interface velocity jump coefficient from the
mushy divergence factor and latent heat jump. -/
theorem sharpInterface_coeff_cancellation (p : ThermophysicalParams) (u_n : ℝ) :
    ((p.ρS - p.ρL) / (p.ρL * p.ρS * (p.hliq - p.hsol))) *
      (p.ρS * (p.hsol - p.hliq) * u_n) = (1 - p.ρS / p.ρL) * u_n := by
  have hρS := p.hρS.ne'; have hρL := p.hρL.ne'
  have hΔh := p.hliq_sub_hsol_ne_zero
  field_simp [hρS, hρL, hΔh]; ring

/-! ### Distributional Jump Pairing and Sharp-Interface Divergence -/

/-- Distributional pairing of the derivative of a piecewise $C^1$ function against
$\psi \in C^1_c(\mathbb{R})$. -/
theorem weak_jump_pairing {s a b : ℝ} (has : a < s) (hsb : s < b)
    {fS fL ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Ioo a b)
    (hfS : ∀ x ∈ Icc a s, DifferentiableAt ℝ fS x)
    (hfL : ∀ x ∈ Icc s b, DifferentiableAt ℝ fL x)
    (hfS_int : IntervalIntegrable (deriv fS) volume a s)
    (hfL_int : IntervalIntegrable (deriv fL) volume s b) :
    -(∫ x, (if x < s then fS x else fL x) * deriv ψ x) =
      ((∫ x in a..s, deriv fS x * ψ x) + ∫ x in s..b, deriv fL x * ψ x) +
        (fL s - fS s) * ψ s := by
  have hψ_diff : ∀ x, HasDerivAt ψ (deriv ψ x) x :=
    fun x ↦ (hψ.differentiable one_ne_zero x).hasDerivAt
  have hψ'_cont : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hψ_a : ψ a = 0 := by
    by_contra hne
    exact absurd (hsupp (subset_tsupport ψ (Function.mem_support.mpr hne))).1 (lt_irrefl a)
  have hψ_b : ψ b = 0 := by
    by_contra hne
    exact absurd (hsupp (subset_tsupport ψ (Function.mem_support.mpr hne))).2 (lt_irrefl b)
  have hsupp_sub : Function.support (fun x ↦ (if x < s then fS x else fL x) * deriv ψ x) ⊆
      Ioc a b := by
    intro x hx
    have hd : deriv ψ x ≠ 0 := right_ne_zero_of_mul (Function.mem_support.mp hx)
    have hx_ts : x ∈ tsupport ψ := by
      by_contra hnt
      have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hnt] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hd (by rw [hev.deriv_eq]; exact deriv_const x (0 : ℝ))
    exact Ioo_subset_Ioc_self (hsupp hx_ts)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp_sub]
  have hfS_cont : ContinuousOn fS (Icc a s) :=
    fun x hx ↦ (hfS x hx).continuousAt.continuousWithinAt
  have hfL_cont : ContinuousOn fL (Icc s b) :=
    fun x hx ↦ (hfL x hx).continuousAt.continuousWithinAt
  have hfS_int' : IntervalIntegrable (fun x ↦ fS x * deriv ψ x) volume a s :=
    (ContinuousOn.mul hfS_cont hψ'_cont.continuousOn).intervalIntegrable_of_Icc has.le
  have hfL_int' : IntervalIntegrable (fun x ↦ fL x * deriv ψ x) volume s b :=
    (ContinuousOn.mul hfL_cont hψ'_cont.continuousOn).intervalIntegrable_of_Icc hsb.le
  have hleft_ae : ∀ᵐ x ∂volume.restrict (Ioc a s),
      (if x < s then fS x else fL x) * deriv ψ x = fS x * deriv ψ x := by
    have hne : ∀ᵐ x ∂volume, x ≠ s := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with x hxs hx
    rw [ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne hx.2 hxs)).elim]
  have hleft_int :
      IntervalIntegrable (fun x ↦ (if x < s then fS x else fL x) * deriv ψ x) volume a s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has.le] at hfS_int' ⊢
    exact Integrable.congr hfS_int' (hleft_ae.mono fun _ h ↦ h.symm)
  have hright_int :
      IntervalIntegrable (fun x ↦ (if x < s then fS x else fL x) * deriv ψ x) volume s b :=
    hfL_int'.congr fun x hx ↦ by
      rw [Set.uIoc_of_le hsb.le] at hx
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.1.le h).elim]
  have hleft_eq : ∫ x in a..s, (if x < s then fS x else fL x) * deriv ψ x =
      ∫ x in a..s, fS x * deriv ψ x := by
    rw [intervalIntegral.integral_of_le has.le, intervalIntegral.integral_of_le has.le]
    exact integral_congr_ae hleft_ae
  have hright_eq : ∫ x in s..b, (if x < s then fS x else fL x) * deriv ψ x =
      ∫ x in s..b, fL x * deriv ψ x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hsb.le] at hx; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.1 h).elim]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int,
    hleft_eq, hright_eq]
  have hibpS := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ (hfS x (by rwa [Set.uIcc_of_le has.le] at hx)).hasDerivAt)
    (fun x _ ↦ hψ_diff x) hfS_int (hψ'_cont.intervalIntegrable a s)
  have hibpL := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ (hfL x (by rwa [Set.uIcc_of_le hsb.le] at hx)).hasDerivAt)
    (fun x _ ↦ hψ_diff x) hfL_int (hψ'_cont.intervalIntegrable s b)
  rw [hibpS, hibpL, hψ_a, hψ_b]; ring

/-- Compactly supported functions have topological support inside an open interval around $s$. -/
private lemma exists_Ioo_tsupport_subset {ψ : ℝ → ℝ} (hsupp : HasCompactSupport ψ) (s : ℝ) :
    ∃ a b : ℝ, a < s ∧ s < b ∧ tsupport ψ ⊆ Ioo a b := by
  rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨s - 1, s + 1, by linarith, by linarith, ?_⟩; rw [hemp]; exact empty_subset _
  · obtain ⟨m, hm⟩ := hsupp.isCompact.bddBelow; obtain ⟨M, hM⟩ := hsupp.isCompact.bddAbove
    refine ⟨min m s - 1, max M s + 1, by linarith [min_le_right m s],
      by linarith [le_max_right M s], fun x hx ↦ ?_⟩
    exact ⟨by linarith [hm hx, min_le_left m s], by linarith [hM hx, le_max_left M s]⟩

/-- Distributional divergence of the sharp-interface velocity field
$u(x) = \mathbf{1}_{x \ge s} (1 - \rho^{\mathrm{S}}/\rho^{\mathrm{L}}) u_n$ against
$\psi \in C^1_c(\mathbb{R})$. -/
theorem weak_div_sharp_velocity (p : ThermophysicalParams) (s u_n : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    -(∫ x, (if x < s then (0 : ℝ) else (1 - p.ρS / p.ρL) * u_n) * deriv ψ x) =
      (1 - p.ρS / p.ρL) * u_n * ψ s := by
  obtain ⟨a, b, has, hsb, hsub⟩ := exists_Ioo_tsupport_subset hsupp s
  have hpair := weak_jump_pairing (fS := fun _ ↦ 0) (fL := fun _ ↦ (1 - p.ρS / p.ρL) * u_n)
    has hsb hψ hsub (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    (by simp) (by simp)
  simpa using hpair

/-- Distributional divergence of the piecewise-constant sharp-interface heat flux satisfying the
Rankine–Hugoniot jump against $\psi \in C^1_c(\mathbb{R})$. -/
theorem weak_div_sharp_heatFlux (p : ThermophysicalParams) (s qS qL u_n : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (hjump : p.κL * qL - p.κS * qS = p.ρS * (p.hsol - p.hliq) * u_n) :
    -(∫ x, (if x < s then p.κS * qS else p.κL * qL) * deriv ψ x) =
      p.ρS * (p.hsol - p.hliq) * u_n * ψ s := by
  obtain ⟨a, b, has, hsb, hsub⟩ := exists_Ioo_tsupport_subset hsupp s
  have hpair := weak_jump_pairing (fS := fun _ ↦ p.κS * qS) (fL := fun _ ↦ p.κL * qL)
    has hsb hψ hsub (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    (by simp) (by simp)
  simpa [hjump] using hpair

/-! ### Vanishing-Width Convergence of the Mushy Divergence Source -/

/-- Squeeze lemma for $(\psi(\mathrm{pt}_i) - \psi(s))\,\mathrm{val}_i \to 0$ when
$\mathrm{pt}_i \to s$ and $|\mathrm{val}_i|$ is eventually bounded. -/
private lemma tendsto_sub_mul_bounded_zero {ι : Type*} {l : Filter ι} {s M : ℝ}
    {pt : ι → ℝ} {val : ι → ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hpt : Tendsto pt l (𝓝 s)) (hb : ∀ᶠ i in l, |val i| ≤ M) :
    Tendsto (fun i ↦ (ψ (pt i) - ψ s) * val i) l (𝓝 0) := by
  have h0 : Tendsto (fun i ↦ |ψ (pt i) - ψ s| * M) l (𝓝 0) := by
    simpa using (((hψ.continuousAt.tendsto.comp hpt).sub_const (ψ s)).abs).mul_const M
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
  filter_upwards [hb] with i hi
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

/-- Sharp-interface limit as the mushy thickness $s_2 - s_1 \to 0$: under uniform flux bounds,
boundary flux continuity, and convergence to the Rankine–Hugoniot jump, the finite-width mushy
source converges distributionally to $(1 - \rho^{\mathrm{S}}/\rho^{\mathrm{L}}) u_n \psi(s)$. -/
theorem mushySource_tendsto_sharp_limit (p : ThermophysicalParams) {ι : Type*} (l : Filter ι)
    {s u_n : ℝ} {s₁ s₂ : ι → ℝ} {flux : ι → ℝ → ℝ} {qS qL : ι → ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hs₁ : Tendsto s₁ l (𝓝 s)) (hs₂ : Tendsto s₂ l (𝓝 s))
    (hdiff : ∀ᶠ i in l, ∀ x ∈ Set.uIcc (s₁ i) (s₂ i), DifferentiableAt ℝ (flux i) x)
    (hint : ∀ᶠ i in l, IntervalIntegrable (deriv (flux i)) volume (s₁ i) (s₂ i))
    (hbound : ∃ M : ℝ, ∀ᶠ i in l, ∀ x ∈ Set.uIcc (s₁ i) (s₂ i), |flux i x| ≤ M)
    (hbc : ∀ᶠ i in l, flux i (s₁ i) = p.κS * qS i ∧ flux i (s₂ i) = p.κL * qL i)
    (hjump : Tendsto (fun i ↦ p.κL * qL i - p.κS * qS i) l
      (𝓝 (p.ρS * (p.hsol - p.hliq) * u_n))) :
    Tendsto (fun i ↦ ∫ x in (s₁ i)..(s₂ i),
        ψ x * ((p.ρS - p.ρL) / (p.ρL * p.ρS * (p.hliq - p.hsol))) * deriv (flux i) x)
      l (𝓝 ((1 - p.ρS / p.ρL) * u_n * ψ s)) := by
  set C : ℝ := (p.ρS - p.ρL) / (p.ρL * p.ρS * (p.hliq - p.hsol))
  have hcancel := sharpInterface_coeff_cancellation p u_n
  obtain ⟨M, hM⟩ := hbound
  have hψ_cont := hψ.continuous; have hψ'_cont := hψ.continuous_deriv_one
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ x ∈ Set.uIcc (s₁ i) (s₂ i),
      |deriv ψ x| ≤ K := by
    obtain ⟨y, _, hy⟩ := (isCompact_Icc : IsCompact (Icc (s - 1) (s + 1))).exists_isMaxOn
      ⟨s, by linarith, by linarith⟩ hψ'_cont.abs.continuousOn
    refine ⟨max |deriv ψ y| 0, le_max_right _ _, ?_⟩
    have hlt : s - 1 < s ∧ s < s + 1 := ⟨by linarith, by linarith⟩
    filter_upwards [hs₁.eventually (Icc_mem_nhds hlt.1 hlt.2),
      hs₂.eventually (Icc_mem_nhds hlt.1 hlt.2)] with i hi1 hi2 x hx
    exact (hy ⟨le_trans (le_min hi1.1 hi2.1) hx.1, le_trans hx.2 (max_le hi1.2 hi2.2)⟩).trans
      (le_max_left _ _)
  have h_ibp : (fun i ↦ ∫ x in (s₁ i)..(s₂ i), ψ x * C * deriv (flux i) x) =ᶠ[l] fun i ↦
        C * ((ψ (s₂ i) - ψ s) * flux i (s₂ i) - (ψ (s₁ i) - ψ s) * flux i (s₁ i) +
          ψ s * (p.κL * qL i - p.κS * qS i) -
          ∫ x in (s₁ i)..(s₂ i), deriv ψ x * flux i x) := by
    filter_upwards [hdiff, hint, hbc] with i hdi hin hbi
    have hpull : (∫ x in (s₁ i)..(s₂ i), ψ x * C * deriv (flux i) x) =
        C * ∫ x in (s₁ i)..(s₂ i), ψ x * deriv (flux i) x := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
    rw [hpull]; congr 1
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hψ.differentiable one_ne_zero x).hasDerivAt)
      (fun x hx ↦ (hdi x hx).hasDerivAt) (hψ'_cont.intervalIntegrable _ _) hin,
      ← hbi.1, ← hbi.2]; ring
  have h_term2 := tendsto_sub_mul_bounded_zero hψ_cont hs₂
    (hM.mono fun _ hi ↦ hi _ right_mem_uIcc)
  have h_term1 := tendsto_sub_mul_bounded_zero hψ_cont hs₁ (hM.mono fun _ hi ↦ hi _ left_mem_uIcc)
  have h_int_zero : Tendsto (fun i ↦ ∫ x in (s₁ i)..(s₂ i), deriv ψ x * flux i x) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ K * M * |s₂ i - s₁ i|) l (𝓝 0) := by
      simpa using ((hs₂.sub hs₁).abs).const_mul (K * M)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
    filter_upwards [hM, hK] with i hiM hiK
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * M) fun x hx ↦ ?_).trans
      (by rw [mul_assoc])
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hiK x (Set.Ioc_subset_Icc_self hx)) (hiM x (Set.Ioc_subset_Icc_self hx))
      (abs_nonneg _) hK0
  have h_rhs : Tendsto (fun i ↦
      C * ((ψ (s₂ i) - ψ s) * flux i (s₂ i) - (ψ (s₁ i) - ψ s) * flux i (s₁ i) +
        ψ s * (p.κL * qL i - p.κS * qS i) -
        ∫ x in (s₁ i)..(s₂ i), deriv ψ x * flux i x)) l
      (𝓝 ((1 - p.ρS / p.ρL) * u_n * ψ s)) := by
    have hmain : Tendsto (fun i ↦
        C * ((ψ (s₂ i) - ψ s) * flux i (s₂ i) - (ψ (s₁ i) - ψ s) * flux i (s₁ i) +
          ψ s * (p.κL * qL i - p.κS * qS i) -
          ∫ x in (s₁ i)..(s₂ i), deriv ψ x * flux i x)) l
        (𝓝 (C * (0 - 0 + ψ s * (p.ρS * (p.hsol - p.hliq) * u_n) - 0))) :=
      (((h_term2.sub h_term1).add (hjump.const_mul (ψ s))).sub h_int_zero).const_mul C
    rwa [show C * (0 - 0 + ψ s * (p.ρS * (p.hsol - p.hliq) * u_n) - 0) =
      C * (p.ρS * (p.hsol - p.hliq) * u_n) * ψ s by ring, hcancel] at hmain
  exact Tendsto.congr' h_ibp.symm h_rhs

end Papers.arxiv_2608_00960
