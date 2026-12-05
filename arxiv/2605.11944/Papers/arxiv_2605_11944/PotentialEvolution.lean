module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.DiscreteScheme
public import Papers.arxiv_2605_11944.TiltingStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative Potential Time Differentiation, Uniform Rate Bounds, and Exact Gibbs Tilt Evolution

This module formalizes in Lean with standard Lean axioms the analytical bridge between the
relative Schrödinger potentials `(relPotPhi, relPotPsi)` and the canonical infinitesimal tilting
rates `(tiltingRateA, tiltingRateB, jointTiltingRate)` in `arXiv:2605.11944`:
1. Everywhere on `[0, 1]` and `Euclid d`, `(relPotPhi A · x, relPotPsi A · y)` admits time
   derivatives `(tiltingRateA A t x + c, tiltingRateB A t y - c)` (`hasDerivWithinAt_relPot_pair`)
   and their sum `relPotPhi A · x + relPotPsi A · y` has derivative
   `jointTiltingRate A t (x, y)` (`hasDerivWithinAt_relPot_sum`), with no gauge ambiguity.
2. Uniform `L^∞` boundedness `|jointTiltingRate A t z| ≤ relPotTimeLipBound A` for all `t : ℝ`
   and `z : Euclid d × Euclid d` (`tiltingRate_uniform_linfty`), proved via
   `hasDerivWithinAt_relPot_sum` without invoking Rademacher almost-everywhere restriction.
3. Exact Fundamental Theorem of Calculus potential increment `relPot_sum_eq_intervalIntegral` and
   continuous-to-discrete Gibbs tilting representation `exactCouplingMeasure_eq_gibbsTilt` from
   Equation `\eqref{eq:pi_t+delta}`.

## Main declarations

- `Papers.«arxiv-2605.11944».hasDerivWithinAt_relPot_pair`,
  `Papers.«arxiv-2605.11944».hasDerivWithinAt_relPot_sum`.
- `Papers.«arxiv-2605.11944».tiltingRate_uniform_linfty`.
- `Papers.«arxiv-2605.11944».relPot_sum_eq_intervalIntegral`,
  `Papers.«arxiv-2605.11944».exactCouplingMeasure_eq_gibbsTilt`.

## Source correspondence

- `main.tex`: Section 4.2 (`\eqref{eq:def-a-b-path}`),
  Section 6 (`\eqref{eq:pi_t+delta}`), Appendix F.1 (`\label{prop:ab_uniform_Linfty}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11944

private lemma abs_exp_sub_one_le_pe (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h2 : (1 - u) * Real.exp u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] :
        1 - u ≤ Real.exp (-u)) (Real.exp_pos u).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), neg_sub, abs_of_nonpos hu]
    exact (by linarith [Real.add_one_le_exp u] : 1 - Real.exp u ≤ -u).trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hu) (Real.one_le_exp (neg_nonneg.mpr hu)))

private lemma abs_exp_sub_one_sub_le_pe (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  let f : ℝ → ℝ := fun s ↦ Real.exp s - 1 - s
  have hf : ∀ s ∈ uIcc 0 u, HasDerivWithinAt f (Real.exp s - 1) (uIcc 0 u) s := fun s _ ↦
    (((Real.hasDerivAt_exp s).sub (hasDerivAt_const s 1)).sub
      (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
  have hbd : ∀ s ∈ uIcc 0 u, ‖Real.exp s - 1‖ ≤ |u| * Real.exp |u| := fun s hs ↦ by
    have hsu : |s| ≤ |u| := by
      rcases le_total 0 u with hu | hu
      · rw [uIcc_of_le hu] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg hu]; exact hs.2
      · rw [uIcc_of_ge hu] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hu]; exact neg_le_neg hs.1
    rw [Real.norm_eq_abs]
    exact (abs_exp_sub_one_le_pe s).trans (mul_le_mul hsu (Real.exp_le_exp.mpr hsu)
      (Real.exp_pos _).le (abs_nonneg _))
  have hmvt := (convex_uIcc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
    left_mem_uIcc right_mem_uIcc
  simp only [f, Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by rw [← sq_abs u, sq]; ring)

private lemma setIntegral_sub_eq_pe {d : ℕ} (Ω : CompactStateSpace d) {f g : Euclid d → ℝ}
    (hf : Integrable f Ω.vol) (hg : Integrable g Ω.vol) :
    ∫ x in Ω.carrier, (f x - g x) = (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x := by
  have hsub := integral_sub hf hg
  change (∫ x in Ω.carrier, (f x - g x)) =
      (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x at hsub
  exact hsub

private lemma setIntegral_add_eq_pe {d : ℕ} (Ω : CompactStateSpace d) {f g : Euclid d → ℝ}
    (hf : Integrable f Ω.vol) (hg : Integrable g Ω.vol) :
    ∫ x in Ω.carrier, (f x + g x) = (∫ x in Ω.carrier, f x) + ∫ x in Ω.carrier, g x := by
  have hadd := integral_add hf hg
  change (∫ x in Ω.carrier, (f x + g x)) =
      (∫ x in Ω.carrier, f x) + ∫ x in Ω.carrier, g x at hadd
  exact hadd

private lemma mvt_log_marginal_sub {d : ℕ} (A : TransferAssumptions d) {r t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hζ_close : ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ |r - t| → ∀ x ∈ A.Ω.carrier,
      |forcingZeta A s x - forcingZeta A t x| ≤ ε₀)
    (hη_close : ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ |r - t| → ∀ y ∈ A.Ω.carrier,
      |forcingEta A s y - forcingEta A t y| ≤ ε₀) :
    (∀ x ∈ A.Ω.carrier,
      |(logμDensity A r x - logμDensity A t x) - (r - t) * forcingZeta A t x| ≤ ε₀ * |r - t|) ∧
    (∀ y ∈ A.Ω.carrier,
      |(logνDensity A r y - logνDensity A t y) - (r - t) * forcingEta A t y| ≤ ε₀ * |r - t|) := by
  have hsub : uIcc t r ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hr
  have hs_dist : ∀ s ∈ uIcc t r, |s - t| ≤ |r - t| := fun s hs ↦ by
    rcases le_total t r with htr | hrt
    · rw [uIcc_of_le htr] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr htr)]
      exact sub_le_sub_right hs.2 t
    · rw [uIcc_of_ge hrt] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hrt),
        neg_sub, neg_sub]
      exact sub_le_sub_left hs.1 t
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · let g : ℝ → ℝ := fun s ↦ logμDensity A s x - s * forcingZeta A t x
    have hg : ∀ s ∈ uIcc t r,
        HasDerivWithinAt g (forcingZeta A s x - forcingZeta A t x) (uIcc t r) s := fun s hs ↦
      ((hasDerivWithinAt_logμDensity A (hsub hs) x).mono hsub).sub
        (((hasDerivAt_id s).mul_const _).hasDerivWithinAt.congr_deriv (by simp))
    have hbd : ∀ s ∈ uIcc t r, ‖forcingZeta A s x - forcingZeta A t x‖ ≤ ε₀ := fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hζ_close s (hsub hs) (hs_dist s hs) x hx
    have hmvt := (convex_uIcc t r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (hg s hs).hasFDerivWithinAt)
      (fun s hs ↦ ContinuousLinearMap.opNorm_le_bound _ hε₀ fun u ↦ by
        have h := mul_le_mul_of_nonneg_right (hbd s hs) (abs_nonneg u)
        simpa [Real.norm_eq_abs, abs_mul, mul_comm] using h)
      left_mem_uIcc right_mem_uIcc
    simpa [g, Real.norm_eq_abs, sub_mul, sub_sub_sub_comm] using hmvt
  · let g : ℝ → ℝ := fun s ↦ logνDensity A s y - s * forcingEta A t y
    have hg : ∀ s ∈ uIcc t r,
        HasDerivWithinAt g (forcingEta A s y - forcingEta A t y) (uIcc t r) s := fun s hs ↦
      ((hasDerivWithinAt_logνDensity A (hsub hs) y).mono hsub).sub
        (((hasDerivAt_id s).mul_const _).hasDerivWithinAt.congr_deriv (by simp))
    have hbd : ∀ s ∈ uIcc t r, ‖forcingEta A s y - forcingEta A t y‖ ≤ ε₀ := fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hη_close s (hsub hs) (hs_dist s hs) y hy
    have hmvt := (convex_uIcc t r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (hg s hs).hasFDerivWithinAt)
      (fun s hs ↦ ContinuousLinearMap.opNorm_le_bound _ hε₀ fun u ↦ by
        have h := mul_le_mul_of_nonneg_right (hbd s hs) (abs_nonneg u)
        simpa [Real.norm_eq_abs, abs_mul, mul_comm] using h)
      left_mem_uIcc right_mem_uIcc
    simpa [g, Real.norm_eq_abs, sub_mul, sub_sub_sub_comm] using hmvt

/-! ### 1. Exact time-differentiability of relative potentials -/

/-- **Time-differentiability of the gauge-fixed relative potential pair**
(`eq:def-a-b-path`): for every `t ∈ [0, 1]`, there exists a constant `c : ℝ` such that for all
`x, y : Euclid d`, `s ↦ relPotPhi A s x` has derivative within `[0, 1]` at `t` equal to
`tiltingRateA A t x + c` and `s ↦ relPotPsi A s y` has derivative within `[0, 1]` at `t` equal
to `tiltingRateB A t y - c`. -/
theorem hasDerivWithinAt_relPot_pair {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℝ,
      (∀ x : Euclid d,
        HasDerivWithinAt (fun s ↦ relPotPhi A s x) (tiltingRateA A t x + c)
          (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ y : Euclid d,
        HasDerivWithinAt (fun s ↦ relPotPsi A s y) (tiltingRateB A t y - c)
          (Set.Icc (0 : ℝ) 1) t) := by
  let c : ℝ := ∫ z in A.Ω.carrier,
    (tiltingRateB A t z + forcingEta A t z) * (Real.exp (relPotPsi A t z) * νDensity A t z)
  refine ⟨c, ?_⟩
  have hα : 0 < doeblinAlpha A := doeblinAlpha_pos A
  have hL : 0 ≤ relPotTimeLipBound A := relPotTimeLipBound_nonneg A
  have hB : 0 ≤ forcingSupBound A := forcingSupBound_nonneg A
  have hC_unif : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc (0 : ℝ) 1, |r - t| < δ →
      (∀ x ∈ A.Ω.carrier,
        |(relPotPhi A r x - relPotPhi A t x) - (r - t) * (tiltingRateA A t x + c)| ≤
          ε * |r - t|) ∧
      (∀ y ∈ A.Ω.carrier,
        |(relPotPsi A r y - relPotPsi A t y) - (r - t) * (tiltingRateB A t y - c)| ≤
          ε * |r - t|) := by
    intro ε hε
    set C := eotPositiveCoupling A ht
    set at_ := tiltingRateA A t
    set bt := tiltingRateB A t
    obtain ⟨-, hnormA, hnormB⟩ := tiltingRate_solves_normal_eq A ht
    have hat_c : ContinuousOn at_ A.Ω.carrier := (continuous_tiltingRateA A t).continuousOn
    have hbt_c : ContinuousOn bt A.Ω.carrier := (continuous_tiltingRateB A t).continuousOn
    have hνt_c : ContinuousOn (νDensity A t) A.Ω.carrier :=
      (contDiff_one_νDensity A ht).continuous.continuousOn
    have hpψ_c : ContinuousOn (fun y ↦ Real.exp (relPotPsi A t y) * νDensity A t y)
        A.Ω.carrier := (Real.continuous_exp.comp (continuous_relPotPsi A t)).continuousOn.mul hνt_c
    have hpψ_nn : ∀ y ∈ A.Ω.carrier, 0 ≤ Real.exp (relPotPsi A t y) * νDensity A t y :=
      fun y _ ↦ mul_nonneg (Real.exp_pos _).le (νDensity_pos A t y).le
    have hpψ_int : IntegrableOn (fun y ↦ Real.exp (relPotPsi A t y) * νDensity A t y)
        A.Ω.carrier volume := hpψ_c.integrableOn_compact A.Ω.isCompact
    have hgψ : ∫ y in A.Ω.carrier, Real.exp (relPotPsi A t y) * νDensity A t y = 1 :=
      relPotPsi_gauge A ht
    have hη_c : ContinuousOn (forcingEta A t) A.Ω.carrier :=
      (continuousOn_forcingEta A).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ ⟨ht, hy⟩
    set Lh : ℝ := relPotTimeLipBound A / 2
    have hLh0 : 0 ≤ Lh := div_nonneg hL zero_le_two
    set K₁ : ℝ := 2 * Lh ^ 2 * Real.exp Lh
    set K₂ : ℝ := (Lh + forcingSupBound A) ^ 2 * Real.exp (Lh + forcingSupBound A)
    set K_tot : ℝ := (1 + 4 / doeblinAlpha A) * K₁ + K₂
    have hK₁0 : 0 ≤ K₁ := by positivity
    have hK₂0 : 0 ≤ K₂ := by positivity
    have hKtot0 : 0 ≤ K_tot := by positivity
    set C_ε : ℝ := 2 + 4 / doeblinAlpha A
    have hCε0 : 0 < C_ε := by positivity
    set ε₀ : ℝ := ε / (2 * C_ε)
    have hε₀0 : 0 < ε₀ := by positivity
    obtain ⟨δ₁, hδ₁, huc⟩ := forcing_unif_time_close A hε₀0
    set δ : ℝ := min 1 (min δ₁ (ε / (2 * (K_tot + 1))))
    have hδ0 : 0 < δ := lt_min one_pos (lt_min hδ₁ (by positivity))
    refine ⟨δ, hδ0, fun r hr hrt ↦ ?_⟩
    have hrt1 : |r - t| ≤ 1 := (hrt.trans_le (min_le_left _ _)).le
    have hrtδ₁ : |r - t| < δ₁ := hrt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hrtK : |r - t| < ε / (2 * (K_tot + 1)) :=
      hrt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmvt := mvt_log_marginal_sub A hr ht hε₀0.le
      (fun s hs hst x hx ↦ (huc s hs t ht (hst.trans_lt hrtδ₁)).1 x hx)
      (fun s hs hst y hy ↦ (huc s hs t ht (hst.trans_lt hrtδ₁)).2 y hy)
    set Δφ : Euclid d → ℝ := fun x ↦ relPotPhi A r x - relPotPhi A t x
    set Δψ : Euclid d → ℝ := fun y ↦ relPotPsi A r y - relPotPsi A t y
    have hΔφ_c : ContinuousOn Δφ A.Ω.carrier :=
      ((continuous_relPotPhi A r).sub (continuous_relPotPhi A t)).continuousOn
    have hΔψ_c : ContinuousOn Δψ A.Ω.carrier :=
      ((continuous_relPotPsi A r).sub (continuous_relPotPsi A t)).continuousOn
    have hΔφ_bd : ∀ x ∈ A.Ω.carrier, |Δφ x| ≤ Lh * |r - t| := fun x hx ↦ by
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hΔφ_c hx
      rw [Real.norm_eq_abs] at hn; exact hn.trans (pot_lip_time_linfty A r t).1
    have hΔψ_bd : ∀ y ∈ A.Ω.carrier, |Δψ y| ≤ Lh * |r - t| := fun y hy ↦ by
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hΔψ_c hy
      rw [Real.norm_eq_abs] at hn; exact hn.trans (pot_lip_time_linfty A r t).2.1
    set δφ : Euclid d → ℝ := fun x ↦ Δφ x - (r - t) * (at_ x + c)
    set δψ : Euclid d → ℝ := fun y ↦ Δψ y - (r - t) * (bt y - c)
    have hδφ_c : ContinuousOn δφ A.Ω.carrier :=
      hΔφ_c.sub (continuousOn_const.mul (hat_c.add continuousOn_const))
    have hδψ_c : ContinuousOn δψ A.Ω.carrier :=
      hΔψ_c.sub (continuousOn_const.mul (hbt_c.sub continuousOn_const))
    set E_q : ℝ := ε₀ * |r - t| + K₁ * |r - t| ^ 2
    have hEq0 : 0 ≤ E_q := by positivity
    have hδφ_T : ∀ x ∈ A.Ω.carrier, |δφ x + tiltingOpT C δψ x| ≤ E_q := fun x hx ↦ by
      have hZ_c (s : ℝ) : ContinuousOn
          (fun y ↦ A.ref.π0Density (x, y) * Real.exp (relPotPsi A s y)) A.Ω.carrier :=
        (A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩).mul
          (Real.continuous_exp.comp (continuous_relPotPsi A s)).continuousOn
      have hZr_pos : 0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A r y) :=
        integral_pos_of_continuousOn_pos A.Ω (hZ_c r) fun y hy ↦
          mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
      have hZt_pos : 0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) :=
        integral_pos_of_continuousOn_pos A.Ω (hZ_c t) fun y hy ↦
          mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
      have hw_eq : ∫ y in A.Ω.carrier, Real.exp (Δψ y) * condYGivenX C x y =
          (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A r y)) /
            ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) := by
        rw [div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ ?_
        have hexp_φ : Real.exp (relPotPhi A t x) = μDensity A t x /
            ∫ z in A.Ω.carrier, A.ref.π0Density (x, z) * Real.exp (relPotPsi A t z) := by
          rw [relPotPhi_sinkhorn A ht hx, Real.exp_sub, Real.exp_log hZt_pos, ← μDensity_def]
        have hexp_sub : Real.exp (Δψ y) =
            Real.exp (relPotPsi A r y) / Real.exp (relPotPsi A t y) :=
          Real.exp_sub _ _
        rw [condYGivenX_def, eotPositiveCoupling_π, eotPositiveCoupling_μ,
          eotCouplingDensity_apply, Real.exp_add]
        dsimp only
        rw [hexp_φ, hexp_sub]
        have hμ_ne : μDensity A t x ≠ 0 := (μDensity_pos A t x).ne'
        have hψ_ne : Real.exp (relPotPsi A t y) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hμ_ne, hψ_ne, hZt_pos.ne']
      set I_w : ℝ := ∫ y in A.Ω.carrier, Real.exp (Δψ y) * condYGivenX C x y
      set w : ℝ := Real.log I_w
      have hcond_c : ContinuousOn (condYGivenX C x) A.Ω.carrier := continuousOn_condYGivenX_snd C hx
      have hcond_nn : ∀ y ∈ A.Ω.carrier, 0 ≤ condYGivenX C x y := fun y hy ↦
        (condYGivenX_pos C hx hy).le
      have hcond_mass : ∫ y in A.Ω.carrier, condYGivenX C x y = 1 :=
        integral_condYGivenX_eq_one C hx
      have hw_abs : |w| ≤ Lh * |r - t| := by
        have hi_e : IntegrableOn (fun y ↦ Real.exp (Δψ y) * condYGivenX C x y) A.Ω.carrier volume :=
          ((Real.continuous_exp.comp_continuousOn hΔψ_c).mul hcond_c).integrableOn_compact
            A.Ω.isCompact
        have hi_c : IntegrableOn (condYGivenX C x) A.Ω.carrier volume :=
          hcond_c.integrableOn_compact A.Ω.isCompact
        have hlo : Real.exp (-(Lh * |r - t|)) ≤ I_w := by
          calc Real.exp (-(Lh * |r - t|))
              = Real.exp (-(Lh * |r - t|)) * ∫ y in A.Ω.carrier, condYGivenX C x y := by
                rw [hcond_mass, mul_one]
            _ = ∫ y in A.Ω.carrier, Real.exp (-(Lh * |r - t|)) * condYGivenX C x y := by
                rw [MeasureTheory.integral_const_mul]
            _ ≤ I_w := setIntegral_mono_on (hi_c.const_mul _) hi_e A.Ω.measurableSet fun y hy ↦
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (abs_le.mp (hΔψ_bd y hy)).1) (hcond_nn y hy)
        have hhi : I_w ≤ Real.exp (Lh * |r - t|) := by
          calc I_w ≤ ∫ y in A.Ω.carrier, Real.exp (Lh * |r - t|) * condYGivenX C x y :=
                setIntegral_mono_on hi_e (hi_c.const_mul _) A.Ω.measurableSet fun y hy ↦
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (abs_le.mp (hΔψ_bd y hy)).2) (hcond_nn y hy)
            _ = Real.exp (Lh * |r - t|) := by
                rw [MeasureTheory.integral_const_mul, hcond_mass, mul_one]
        have hIw_pos : 0 < I_w := lt_of_lt_of_le (Real.exp_pos _) hlo
        refine abs_le.mpr ⟨?_, ?_⟩
        · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
        · simpa only [Real.log_exp] using Real.log_le_log hIw_pos hhi
      have hw_le_Lh : |w| ≤ Lh := hw_abs.trans (mul_le_of_le_one_right hLh0 hrt1)
      have hIw_pos : 0 < I_w := by rw [hw_eq]; exact div_pos hZr_pos hZt_pos
      have hexp_w_sub : Real.exp w - 1 - tiltingOpT C Δψ x =
          ∫ y in A.Ω.carrier, (Real.exp (Δψ y) - 1 - Δψ y) * condYGivenX C x y := by
        have h1 : IntegrableOn (fun y ↦ (Real.exp (Δψ y) - 1) * condYGivenX C x y)
            A.Ω.carrier volume :=
          (((Real.continuous_exp.comp_continuousOn hΔψ_c).sub continuousOn_const).mul
            hcond_c).integrableOn_compact A.Ω.isCompact
        have h2 : IntegrableOn (fun y ↦ Δψ y * condYGivenX C x y) A.Ω.carrier volume :=
          (hΔψ_c.mul hcond_c).integrableOn_compact A.Ω.isCompact
        have hi_e : IntegrableOn (fun y ↦ Real.exp (Δψ y) * condYGivenX C x y) A.Ω.carrier volume :=
          ((Real.continuous_exp.comp_continuousOn hΔψ_c).mul hcond_c).integrableOn_compact
            A.Ω.isCompact
        have hi_c : IntegrableOn (condYGivenX C x) A.Ω.carrier volume :=
          hcond_c.integrableOn_compact A.Ω.isCompact
        rw [Real.exp_log hIw_pos, tiltingOpT_def,
          show (fun y ↦ (Real.exp (Δψ y) - 1 - Δψ y) * condYGivenX C x y) =
            fun y ↦ (Real.exp (Δψ y) - 1) * condYGivenX C x y - Δψ y * condYGivenX C x y
            by ext y; ring,
          setIntegral_sub_eq_pe A.Ω h1 h2,
          show (fun y ↦ (Real.exp (Δψ y) - 1) * condYGivenX C x y) =
            fun y ↦ Real.exp (Δψ y) * condYGivenX C x y - condYGivenX C x y by ext y; ring,
          setIntegral_sub_eq_pe A.Ω hi_e hi_c, hcond_mass]
      have hquad_w : |w - tiltingOpT C Δψ x| ≤ K₁ * |r - t| ^ 2 := by
        have hw_id : w - tiltingOpT C Δψ x =
            (Real.exp w - 1 - tiltingOpT C Δψ x) - (Real.exp w - 1 - w) := by ring
        have h1 : |Real.exp w - 1 - tiltingOpT C Δψ x| ≤
            (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
          rw [hexp_w_sub]
          have hi_rem : IntegrableOn
              (fun y ↦ (Real.exp (Δψ y) - 1 - Δψ y) * condYGivenX C x y) A.Ω.carrier volume :=
            ((((Real.continuous_exp.comp_continuousOn hΔψ_c).sub continuousOn_const).sub
              hΔψ_c).mul hcond_c).integrableOn_compact A.Ω.isCompact
          calc |∫ y in A.Ω.carrier, (Real.exp (Δψ y) - 1 - Δψ y) * condYGivenX C x y|
              ≤ ∫ y in A.Ω.carrier, |(Real.exp (Δψ y) - 1 - Δψ y) * condYGivenX C x y| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y in A.Ω.carrier, ((Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2) * condYGivenX C x y := by
                refine setIntegral_mono_on hi_rem.abs
                  ((hcond_c.integrableOn_compact A.Ω.isCompact).const_mul _) A.Ω.measurableSet
                  fun y hy ↦ ?_
                rw [abs_mul, abs_of_nonneg (hcond_nn y hy)]
                have hΔy_le : |Δψ y| ≤ Lh := (hΔψ_bd y hy).trans (mul_le_of_le_one_right hLh0 hrt1)
                have hrem : |Real.exp (Δψ y) - 1 - Δψ y| ≤
                    (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
                  have h0 := abs_exp_sub_one_sub_le_pe (Δψ y)
                  have hsq : Δψ y ^ 2 ≤ Lh ^ 2 * |r - t| ^ 2 := by
                    rw [← sq_abs (Δψ y), ← mul_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hΔψ_bd y hy) 2
                  exact h0.trans ((mul_le_mul hsq (Real.exp_le_exp.mpr hΔy_le)
                    (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
                exact mul_le_mul_of_nonneg_right hrem (hcond_nn y hy)
            _ = (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
                rw [MeasureTheory.integral_const_mul, hcond_mass, mul_one]
        have h2 : |Real.exp w - 1 - w| ≤ (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
          have h0 := abs_exp_sub_one_sub_le_pe w
          have hsq : w ^ 2 ≤ Lh ^ 2 * |r - t| ^ 2 := by
            rw [← sq_abs w, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
          exact h0.trans ((mul_le_mul hsq (Real.exp_le_exp.mpr hw_le_Lh)
            (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
        rw [hw_id]
        calc |(Real.exp w - 1 - tiltingOpT C Δψ x) - (Real.exp w - 1 - w)|
            ≤ |Real.exp w - 1 - tiltingOpT C Δψ x| + |Real.exp w - 1 - w| := abs_sub _ _
          _ ≤ (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 + (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 :=
              add_le_add h1 h2
          _ = K₁ * |r - t| ^ 2 := by dsimp only [K₁]; ring
      have hT_split : tiltingOpT C δψ x =
          tiltingOpT C Δψ x - (r - t) * (tiltingOpT C bt x - c) := by
        have i1 : IntegrableOn (fun y ↦ Δψ y * condYGivenX C x y) A.Ω.carrier volume :=
          (hΔψ_c.mul hcond_c).integrableOn_compact A.Ω.isCompact
        have i2 : IntegrableOn (fun y ↦ ((r - t) * (bt y - c)) * condYGivenX C x y)
            A.Ω.carrier volume :=
          ((continuousOn_const.mul (hbt_c.sub continuousOn_const)).mul
            hcond_c).integrableOn_compact A.Ω.isCompact
        have i3 : IntegrableOn (fun y ↦ bt y * condYGivenX C x y) A.Ω.carrier volume :=
          (hbt_c.mul hcond_c).integrableOn_compact A.Ω.isCompact
        have i4 : IntegrableOn (fun y ↦ c * condYGivenX C x y) A.Ω.carrier volume :=
          (hcond_c.integrableOn_compact A.Ω.isCompact).const_mul c
        rw [tiltingOpT_def, show (fun y ↦ δψ y * condYGivenX C x y) =
          fun y ↦ Δψ y * condYGivenX C x y - ((r - t) * (bt y - c)) * condYGivenX C x y
          by ext y; dsimp [δψ]; ring, setIntegral_sub_eq_pe A.Ω i1 i2,
          show (fun y ↦ ((r - t) * (bt y - c)) * condYGivenX C x y) =
          fun y ↦ (r - t) * (bt y * condYGivenX C x y - c * condYGivenX C x y) by ext y; ring,
          MeasureTheory.integral_const_mul, setIntegral_sub_eq_pe A.Ω i3 i4,
          MeasureTheory.integral_const_mul, hcond_mass, mul_one]
        rfl
      have hΔφ_eq : Δφ x = (logμDensity A r x - logμDensity A t x) - w := by
        dsimp only [Δφ, w]
        rw [hw_eq, Real.log_div hZr_pos.ne' hZt_pos.ne',
          relPotPhi_sinkhorn A hr hx, relPotPhi_sinkhorn A ht hx]
        ring
      have hcomb : δφ x + tiltingOpT C δψ x =
          ((logμDensity A r x - logμDensity A t x) - (r - t) * forcingZeta A t x) -
            (w - tiltingOpT C Δψ x) := by
        dsimp only [δφ]
        have hnx : at_ x + tiltingOpT C bt x = forcingZeta A t x := hnormA x hx
        rw [hΔφ_eq, hT_split, show forcingZeta A t x = at_ x + tiltingOpT C bt x from hnx.symm]
        ring
      rw [hcomb]
      exact (abs_sub _ _).trans (add_le_add (hmvt.1 x hx) hquad_w)
    have hδψ_S : ∀ y ∈ A.Ω.carrier, |δψ y + tiltingOpS C δφ y| ≤ E_q := fun y hy ↦ by
      have hZ_c (s : ℝ) : ContinuousOn
          (fun x ↦ A.ref.π0Density (x, y) * Real.exp (relPotPhi A s x)) A.Ω.carrier :=
        (A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩).mul
          (Real.continuous_exp.comp (continuous_relPotPhi A s)).continuousOn
      have hZr_pos : 0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A r x) :=
        integral_pos_of_continuousOn_pos A.Ω (hZ_c r) fun x hx ↦
          mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
      have hZt_pos : 0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) :=
        integral_pos_of_continuousOn_pos A.Ω (hZ_c t) fun x hx ↦
          mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
      have hu_eq : ∫ x in A.Ω.carrier, Real.exp (Δφ x) * condXGivenY C x y =
          (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A r x)) /
            ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) := by
        rw [div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ ?_
        have hexp_ψ : Real.exp (relPotPsi A t y) = νDensity A t y /
            ∫ z in A.Ω.carrier, A.ref.π0Density (z, y) * Real.exp (relPotPhi A t z) := by
          rw [relPotPsi_sinkhorn A ht hy, Real.exp_sub, Real.exp_log hZt_pos, ← νDensity_def]
        have hexp_sub : Real.exp (Δφ x) =
            Real.exp (relPotPhi A r x) / Real.exp (relPotPhi A t x) :=
          Real.exp_sub _ _
        rw [condXGivenY_def, eotPositiveCoupling_π, eotPositiveCoupling_ν,
          eotCouplingDensity_apply, Real.exp_add]
        dsimp only
        rw [hexp_ψ, hexp_sub]
        have hν_ne : νDensity A t y ≠ 0 := (νDensity_pos A t y).ne'
        have hφ_ne : Real.exp (relPotPhi A t x) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hν_ne, hφ_ne, hZt_pos.ne']
      set I_u : ℝ := ∫ x in A.Ω.carrier, Real.exp (Δφ x) * condXGivenY C x y
      set u : ℝ := Real.log I_u
      have hcond_c : ContinuousOn (fun x ↦ condXGivenY C x y) A.Ω.carrier :=
        continuousOn_condYGivenX_snd C.symm hy
      have hcond_nn : ∀ x ∈ A.Ω.carrier, 0 ≤ condXGivenY C x y := fun x hx ↦
        (condXGivenY_pos C hx hy).le
      have hcond_mass : ∫ x in A.Ω.carrier, condXGivenY C x y = 1 :=
        integral_condXGivenY_eq_one C hy
      have hu_abs : |u| ≤ Lh * |r - t| := by
        have hi_e : IntegrableOn (fun x ↦ Real.exp (Δφ x) * condXGivenY C x y)
            A.Ω.carrier volume :=
          ((Real.continuous_exp.comp_continuousOn hΔφ_c).mul hcond_c).integrableOn_compact
            A.Ω.isCompact
        have hi_c : IntegrableOn (fun x ↦ condXGivenY C x y) A.Ω.carrier volume :=
          hcond_c.integrableOn_compact A.Ω.isCompact
        have hlo : Real.exp (-(Lh * |r - t|)) ≤ I_u := by
          calc Real.exp (-(Lh * |r - t|))
              = Real.exp (-(Lh * |r - t|)) * ∫ x in A.Ω.carrier, condXGivenY C x y := by
                rw [hcond_mass, mul_one]
            _ = ∫ x in A.Ω.carrier, Real.exp (-(Lh * |r - t|)) * condXGivenY C x y := by
                rw [MeasureTheory.integral_const_mul]
            _ ≤ I_u := setIntegral_mono_on (hi_c.const_mul _) hi_e A.Ω.measurableSet fun x hx ↦
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (abs_le.mp (hΔφ_bd x hx)).1) (hcond_nn x hx)
        have hhi : I_u ≤ Real.exp (Lh * |r - t|) := by
          calc I_u ≤ ∫ x in A.Ω.carrier, Real.exp (Lh * |r - t|) * condXGivenY C x y :=
                setIntegral_mono_on hi_e (hi_c.const_mul _) A.Ω.measurableSet fun x hx ↦
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (abs_le.mp (hΔφ_bd x hx)).2) (hcond_nn x hx)
            _ = Real.exp (Lh * |r - t|) := by
                rw [MeasureTheory.integral_const_mul, hcond_mass, mul_one]
        have hIu_pos : 0 < I_u := lt_of_lt_of_le (Real.exp_pos _) hlo
        refine abs_le.mpr ⟨?_, ?_⟩
        · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
        · simpa only [Real.log_exp] using Real.log_le_log hIu_pos hhi
      have hu_le_Lh : |u| ≤ Lh := hu_abs.trans (mul_le_of_le_one_right hLh0 hrt1)
      have hIu_pos : 0 < I_u := by rw [hu_eq]; exact div_pos hZr_pos hZt_pos
      have hexp_u_sub : Real.exp u - 1 - tiltingOpS C Δφ y =
          ∫ x in A.Ω.carrier, (Real.exp (Δφ x) - 1 - Δφ x) * condXGivenY C x y := by
        have h1 : IntegrableOn (fun x ↦ (Real.exp (Δφ x) - 1) * condXGivenY C x y)
            A.Ω.carrier volume :=
          (((Real.continuous_exp.comp_continuousOn hΔφ_c).sub continuousOn_const).mul
            hcond_c).integrableOn_compact A.Ω.isCompact
        have h2 : IntegrableOn (fun x ↦ Δφ x * condXGivenY C x y) A.Ω.carrier volume :=
          (hΔφ_c.mul hcond_c).integrableOn_compact A.Ω.isCompact
        have hi_e : IntegrableOn (fun x ↦ Real.exp (Δφ x) * condXGivenY C x y)
            A.Ω.carrier volume :=
          ((Real.continuous_exp.comp_continuousOn hΔφ_c).mul hcond_c).integrableOn_compact
            A.Ω.isCompact
        have hi_c : IntegrableOn (fun x ↦ condXGivenY C x y) A.Ω.carrier volume :=
          hcond_c.integrableOn_compact A.Ω.isCompact
        rw [Real.exp_log hIu_pos, tiltingOpS_def,
          show (fun x ↦ (Real.exp (Δφ x) - 1 - Δφ x) * condXGivenY C x y) =
            fun x ↦ (Real.exp (Δφ x) - 1) * condXGivenY C x y - Δφ x * condXGivenY C x y
            by ext x; ring,
          setIntegral_sub_eq_pe A.Ω h1 h2,
          show (fun x ↦ (Real.exp (Δφ x) - 1) * condXGivenY C x y) =
            fun x ↦ Real.exp (Δφ x) * condXGivenY C x y - condXGivenY C x y by ext x; ring,
          setIntegral_sub_eq_pe A.Ω hi_e hi_c, hcond_mass]
      have hquad_u : |u - tiltingOpS C Δφ y| ≤ K₁ * |r - t| ^ 2 := by
        have hu_id : u - tiltingOpS C Δφ y =
            (Real.exp u - 1 - tiltingOpS C Δφ y) - (Real.exp u - 1 - u) := by ring
        have h1 : |Real.exp u - 1 - tiltingOpS C Δφ y| ≤
            (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
          rw [hexp_u_sub]
          have hi_rem : IntegrableOn
              (fun x ↦ (Real.exp (Δφ x) - 1 - Δφ x) * condXGivenY C x y) A.Ω.carrier volume :=
            ((((Real.continuous_exp.comp_continuousOn hΔφ_c).sub continuousOn_const).sub
              hΔφ_c).mul hcond_c).integrableOn_compact A.Ω.isCompact
          calc |∫ x in A.Ω.carrier, (Real.exp (Δφ x) - 1 - Δφ x) * condXGivenY C x y|
              ≤ ∫ x in A.Ω.carrier, |(Real.exp (Δφ x) - 1 - Δφ x) * condXGivenY C x y| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ x in A.Ω.carrier, ((Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2) * condXGivenY C x y := by
                refine setIntegral_mono_on hi_rem.abs
                  ((hcond_c.integrableOn_compact A.Ω.isCompact).const_mul _) A.Ω.measurableSet
                  fun x hx ↦ ?_
                rw [abs_mul, abs_of_nonneg (hcond_nn x hx)]
                have hΔx_le : |Δφ x| ≤ Lh := (hΔφ_bd x hx).trans (mul_le_of_le_one_right hLh0 hrt1)
                have hrem : |Real.exp (Δφ x) - 1 - Δφ x| ≤
                    (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
                  have h0 := abs_exp_sub_one_sub_le_pe (Δφ x)
                  have hsq : Δφ x ^ 2 ≤ Lh ^ 2 * |r - t| ^ 2 := by
                    rw [← sq_abs (Δφ x), ← mul_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hΔφ_bd x hx) 2
                  exact h0.trans ((mul_le_mul hsq (Real.exp_le_exp.mpr hΔx_le)
                    (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
                exact mul_le_mul_of_nonneg_right hrem (hcond_nn x hx)
            _ = (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
                rw [MeasureTheory.integral_const_mul, hcond_mass, mul_one]
        have h2 : |Real.exp u - 1 - u| ≤ (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 := by
          have h0 := abs_exp_sub_one_sub_le_pe u
          have hsq : u ^ 2 ≤ Lh ^ 2 * |r - t| ^ 2 := by
            rw [← sq_abs u, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
          exact h0.trans ((mul_le_mul hsq (Real.exp_le_exp.mpr hu_le_Lh)
            (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
        rw [hu_id]
        calc |(Real.exp u - 1 - tiltingOpS C Δφ y) - (Real.exp u - 1 - u)|
            ≤ |Real.exp u - 1 - tiltingOpS C Δφ y| + |Real.exp u - 1 - u| := abs_sub _ _
          _ ≤ (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 + (Lh ^ 2 * Real.exp Lh) * |r - t| ^ 2 :=
              add_le_add h1 h2
          _ = K₁ * |r - t| ^ 2 := by dsimp only [K₁]; ring
      have hS_split : tiltingOpS C δφ y =
          tiltingOpS C Δφ y - (r - t) * (tiltingOpS C at_ y + c) := by
        have i1 : IntegrableOn (fun x ↦ Δφ x * condXGivenY C x y) A.Ω.carrier volume :=
          (hΔφ_c.mul hcond_c).integrableOn_compact A.Ω.isCompact
        have i2 : IntegrableOn (fun x ↦ ((r - t) * (at_ x + c)) * condXGivenY C x y)
            A.Ω.carrier volume :=
          ((continuousOn_const.mul (hat_c.add continuousOn_const)).mul
            hcond_c).integrableOn_compact A.Ω.isCompact
        have i3 : IntegrableOn (fun x ↦ at_ x * condXGivenY C x y) A.Ω.carrier volume :=
          (hat_c.mul hcond_c).integrableOn_compact A.Ω.isCompact
        have i4 : IntegrableOn (fun x ↦ c * condXGivenY C x y) A.Ω.carrier volume :=
          (hcond_c.integrableOn_compact A.Ω.isCompact).const_mul c
        rw [tiltingOpS_def, show (fun x ↦ δφ x * condXGivenY C x y) =
          fun x ↦ Δφ x * condXGivenY C x y - ((r - t) * (at_ x + c)) * condXGivenY C x y
          by ext x; dsimp [δφ]; ring, setIntegral_sub_eq_pe A.Ω i1 i2,
          show (fun x ↦ ((r - t) * (at_ x + c)) * condXGivenY C x y) =
          fun x ↦ (r - t) * (at_ x * condXGivenY C x y + c * condXGivenY C x y) by ext x; ring,
          MeasureTheory.integral_const_mul, setIntegral_add_eq_pe A.Ω i3 i4,
          MeasureTheory.integral_const_mul, hcond_mass, mul_one]
        rfl
      have hΔψ_eq : Δψ y = (logνDensity A r y - logνDensity A t y) - u := by
        dsimp only [Δψ, u]
        rw [hu_eq, Real.log_div hZr_pos.ne' hZt_pos.ne',
          relPotPsi_sinkhorn A hr hy, relPotPsi_sinkhorn A ht hy]
        ring
      have hcomb : δψ y + tiltingOpS C δφ y =
          ((logνDensity A r y - logνDensity A t y) - (r - t) * forcingEta A t y) -
            (u - tiltingOpS C Δφ y) := by
        dsimp only [δψ]
        have hny : bt y + tiltingOpS C at_ y = forcingEta A t y := hnormB y hy
        rw [hΔψ_eq, hS_split, show forcingEta A t y = bt y + tiltingOpS C at_ y from hny.symm]
        ring
      rw [hcomb]
      exact (abs_sub _ _).trans (add_le_add (hmvt.2 y hy) hquad_u)
    have hS_δφ_bd :
        supNormOn A.Ω.carrier (tiltingOpS C (fun x ↦ δφ x + tiltingOpT C δψ x)) ≤ E_q := by
      have hc_add : ContinuousOn (fun x ↦ δφ x + tiltingOpT C δψ x) A.Ω.carrier :=
        hδφ_c.add (continuousOn_tiltingOpT C hδψ_c)
      refine (supNormOn_tiltingOpS_le C (hc_add.aestronglyMeasurable A.Ω.measurableSet)
        hδφ_T).trans ?_
      exact supNormOn_le_of_forall_le hEq0 fun x hx ↦ by rw [Real.norm_eq_abs]; exact hδφ_T x hx
    have hδψ_ST_sup : supNormOn A.Ω.carrier (fun y ↦ δψ y - tiltingOpS C (tiltingOpT C δψ) y) ≤
        2 * E_q := by
      refine supNormOn_le_of_forall_le (by positivity) fun y hy ↦ ?_
      have hc_cond : ContinuousOn (fun x ↦ condXGivenY C x y) A.Ω.carrier :=
        continuousOn_condYGivenX_snd C.symm hy
      have i1 : IntegrableOn (fun x ↦ δφ x * condXGivenY C x y) A.Ω.carrier volume :=
        (hδφ_c.mul hc_cond).integrableOn_compact A.Ω.isCompact
      have i2 : IntegrableOn (fun x ↦ tiltingOpT C δψ x * condXGivenY C x y) A.Ω.carrier volume :=
        ((continuousOn_tiltingOpT C hδψ_c).mul hc_cond).integrableOn_compact A.Ω.isCompact
      have hS_add : tiltingOpS C (fun x ↦ δφ x + tiltingOpT C δψ x) y =
          tiltingOpS C δφ y + tiltingOpS C (tiltingOpT C δψ) y := by
        rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def, ← setIntegral_add_eq_pe A.Ω i1 i2]
        exact setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by ring
      have hS_term : |tiltingOpS C (fun x ↦ δφ x + tiltingOpT C δψ x) y| ≤ E_q := by
        have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
          (continuousOn_tiltingOpS C (hδφ_c.add (continuousOn_tiltingOpT C hδψ_c))) hy
        rw [Real.norm_eq_abs] at hn; exact hn.trans hS_δφ_bd
      rw [Real.norm_eq_abs, show δψ y - tiltingOpS C (tiltingOpT C δψ) y =
        (δψ y + tiltingOpS C δφ y) - tiltingOpS C (fun x ↦ δφ x + tiltingOpT C δψ x) y by
          rw [hS_add]; ring]
      exact (abs_sub _ _).trans ((add_le_add (hδψ_S y hy) hS_term).trans_eq (by ring))
    set mψ : ℝ := ∫ y in A.Ω.carrier, δψ y * νDensity A t y
    let wψ : Euclid d → ℝ := fun y ↦ δψ y - mψ
    have hwψ_c : ContinuousOn wψ A.Ω.carrier := hδψ_c.sub continuousOn_const
    obtain ⟨Mwψ, hMwψ⟩ := A.Ω.isCompact.exists_bound_of_continuousOn hwψ_c
    have hwψ_cent : ∫ y in A.Ω.carrier, wψ y * νDensity A t y = 0 := by
      have hi1 : IntegrableOn (fun y ↦ δψ y * νDensity A t y) A.Ω.carrier volume :=
        (hδψ_c.mul hνt_c).integrableOn_compact A.Ω.isCompact
      have hi2 : IntegrableOn (fun y ↦ mψ * νDensity A t y) A.Ω.carrier volume :=
        (hνt_c.integrableOn_compact A.Ω.isCompact).const_mul mψ
      rw [show (fun y ↦ wψ y * νDensity A t y) =
        fun y ↦ δψ y * νDensity A t y - mψ * νDensity A t y by ext y; dsimp [wψ]; ring,
        setIntegral_sub_eq_pe A.Ω hi1 hi2, MeasureTheory.integral_const_mul,
        νDensity_mass_one A ht, mul_one,
        show ∫ y in A.Ω.carrier, δψ y * νDensity A t y = mψ from rfl, sub_self]
    have hST_wψ : ∀ y ∈ A.Ω.carrier,
        wψ y - tiltingOpS C (tiltingOpT C wψ) y = δψ y - tiltingOpS C (tiltingOpT C δψ) y :=
      fun y hy ↦ by
        have hT_wψ : ∀ x ∈ A.Ω.carrier, tiltingOpT C wψ x = tiltingOpT C δψ x - mψ :=
          fun x hx ↦ by
            have hc_c := continuousOn_condYGivenX_snd C hx
            have i1 : IntegrableOn (fun z ↦ δψ z * condYGivenX C x z) A.Ω.carrier volume :=
              (hδψ_c.mul hc_c).integrableOn_compact A.Ω.isCompact
            have i2 : IntegrableOn (fun z ↦ mψ * condYGivenX C x z) A.Ω.carrier volume :=
              (hc_c.integrableOn_compact A.Ω.isCompact).const_mul mψ
            rw [tiltingOpT_def, tiltingOpT_def,
              show (fun z ↦ wψ z * condYGivenX C x z) =
                fun z ↦ δψ z * condYGivenX C x z - mψ * condYGivenX C x z
                by ext z; dsimp [wψ]; ring,
              setIntegral_sub_eq_pe A.Ω i1 i2, MeasureTheory.integral_const_mul,
              integral_condYGivenX_eq_one C hx, mul_one]
        have hc_s : ContinuousOn (fun x ↦ condXGivenY C x y) A.Ω.carrier :=
          continuousOn_condYGivenX_snd C.symm hy
        have iS1 : IntegrableOn (fun x ↦ tiltingOpT C δψ x * condXGivenY C x y)
            A.Ω.carrier volume :=
          ((continuousOn_tiltingOpT C hδψ_c).mul hc_s).integrableOn_compact A.Ω.isCompact
        have iS2 : IntegrableOn (fun x ↦ mψ * condXGivenY C x y) A.Ω.carrier volume :=
          (hc_s.integrableOn_compact A.Ω.isCompact).const_mul mψ
        rw [tiltingOpS_def, tiltingOpS_def,
          setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [hT_wψ x hx, sub_mul],
          setIntegral_sub_eq_pe A.Ω iS1 iS2, MeasureTheory.integral_const_mul,
          integral_condXGivenY_eq_one C hy, mul_one]
        dsimp [wψ]; ring
    have hdoeb_w := (doeblin_centered_linfty A ht).2.1 wψ Mwψ
      (hwψ_c.aestronglyMeasurable A.Ω.measurableSet)
      (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMwψ y hy) hwψ_cent
    have hsup_w_le : supNormOn A.Ω.carrier wψ ≤
        2 * E_q + (1 - doeblinAlpha A) * supNormOn A.Ω.carrier wψ := by
      refine supNormOn_le_of_forall_le (by
        have := (doeblinAlpha_mem_Ioc A).2; have := supNormOn_nonneg A.Ω.carrier wψ; positivity)
        fun y hy ↦ ?_
      rw [Real.norm_eq_abs, show wψ y =
        (wψ y - tiltingOpS C (tiltingOpT C wψ) y) + tiltingOpS C (tiltingOpT C wψ) y by ring]
      have h1 : |wψ y - tiltingOpS C (tiltingOpT C wψ) y| ≤ 2 * E_q := by
        rw [hST_wψ y hy]
        have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
          (hδψ_c.sub (continuousOn_tiltingOpS C (continuousOn_tiltingOpT C hδψ_c))) hy
        rw [Real.norm_eq_abs] at hn; exact hn.trans hδψ_ST_sup
      have h2 : |tiltingOpS C (tiltingOpT C wψ) y| ≤
          (1 - doeblinAlpha A) * supNormOn A.Ω.carrier wψ := by
        have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
          (continuousOn_tiltingOpS C (continuousOn_tiltingOpT C hwψ_c)) hy
        rw [Real.norm_eq_abs] at hn; exact hn.trans hdoeb_w.2
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hsup_w : supNormOn A.Ω.carrier wψ ≤ (2 / doeblinAlpha A) * E_q := by
      have hmul : doeblinAlpha A * supNormOn A.Ω.carrier wψ ≤ 2 * E_q := by linarith
      exact (le_div_iff₀' hα).mpr hmul |>.trans_eq (by ring)
    have hmψ_abs : |mψ| ≤ ε₀ * |r - t| + K₂ * |r - t| ^ 2 + (2 / doeblinAlpha A) * E_q := by
      set uν : Euclid d → ℝ := fun y ↦ Δψ y + (logνDensity A r y - logνDensity A t y)
      have huν_c : ContinuousOn uν A.Ω.carrier := hΔψ_c.add
        (((contDiff_one_logνDensity A hr).continuous.sub
          (contDiff_one_logνDensity A ht).continuous).continuousOn)
      have hlogν_sub (y : Euclid d) (hy : y ∈ A.Ω.carrier) :
          |logνDensity A r y - logνDensity A t y| ≤ forcingSupBound A * |r - t| := by
        simpa [Real.norm_eq_abs] using
          (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun s hs ↦ (hasDerivWithinAt_logνDensity A hs y).hasFDerivWithinAt)
          (fun s hs ↦ (ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ by
            simpa [Real.norm_eq_abs, abs_mul, mul_comm] using
              mul_le_mul_of_nonneg_right (abs_forcing_le A hs hy).2 (abs_nonneg v))) ht hr
      have huν_bd : ∀ y ∈ A.Ω.carrier, |uν y| ≤ (Lh + forcingSupBound A) * |r - t| :=
        fun y hy ↦ (abs_add_le _ _).trans
          ((add_le_add (hΔψ_bd y hy) (hlogν_sub y hy)).trans_eq (by ring))
      have hgauge_diff : ∫ y in A.Ω.carrier,
          (Real.exp (uν y) - 1) * (Real.exp (relPotPsi A t y) * νDensity A t y) = 0 := by
        have h1 : IntegrableOn (fun y ↦ Real.exp (relPotPsi A r y) * νDensity A r y)
            A.Ω.carrier volume :=
          ((Real.continuous_exp.comp (continuous_relPotPsi A r)).continuousOn.mul
            (contDiff_one_νDensity A hr).continuous.continuousOn).integrableOn_compact
            A.Ω.isCompact
        have heq : (fun y ↦ (Real.exp (uν y) - 1) * (Real.exp (relPotPsi A t y) * νDensity A t y)) =
            fun y ↦ Real.exp (relPotPsi A r y) * νDensity A r y -
              Real.exp (relPotPsi A t y) * νDensity A t y := by
          ext y; dsimp only [uν, Δψ]
          rw [νDensity_def, νDensity_def, sub_mul, one_mul]
          congr 1
          calc Real.exp ((relPotPsi A r y - relPotPsi A t y) +
                  (logνDensity A r y - logνDensity A t y)) *
                (Real.exp (relPotPsi A t y) * Real.exp (logνDensity A t y))
              = Real.exp (relPotPsi A r y - relPotPsi A t y) * Real.exp (relPotPsi A t y) *
                  (Real.exp (logνDensity A r y - logνDensity A t y) *
                    Real.exp (logνDensity A t y)) := by
                rw [Real.exp_add]; ring
            _ = Real.exp (relPotPsi A r y) * Real.exp (logνDensity A r y) := by
                rw [← Real.exp_add, ← Real.exp_add, sub_add_cancel, sub_add_cancel]
        rw [heq, setIntegral_sub_eq_pe A.Ω h1 hpψ_int, relPotPsi_gauge A hr, hgψ, sub_self]
      have hrem_int : ∫ y in A.Ω.carrier, (Real.exp (uν y) - 1) *
          (Real.exp (relPotPsi A t y) * νDensity A t y) =
          (∫ y in A.Ω.carrier, δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)) +
          (∫ y in A.Ω.carrier, ((logνDensity A r y - logνDensity A t y) -
            (r - t) * forcingEta A t y) * (Real.exp (relPotPsi A t y) * νDensity A t y)) +
          (∫ y in A.Ω.carrier, (Real.exp (uν y) - 1 - uν y) *
            (Real.exp (relPotPsi A t y) * νDensity A t y)) := by
        have hlin_bd : ∫ y in A.Ω.carrier, ((r - t) * (bt y + forcingEta A t y - c)) *
            (Real.exp (relPotPsi A t y) * νDensity A t y) = 0 := by
          have i1 : IntegrableOn (fun y ↦ (bt y + forcingEta A t y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y)) A.Ω.carrier volume :=
            ((hbt_c.add hη_c).mul hpψ_c).integrableOn_compact A.Ω.isCompact
          have i2 : IntegrableOn (fun y ↦ c * (Real.exp (relPotPsi A t y) * νDensity A t y))
              A.Ω.carrier volume := hpψ_int.const_mul c
          rw [show (fun y ↦ ((r - t) * (bt y + forcingEta A t y - c)) *
              (Real.exp (relPotPsi A t y) * νDensity A t y)) =
            fun y ↦ (r - t) * ((bt y + forcingEta A t y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y) -
              c * (Real.exp (relPotPsi A t y) * νDensity A t y)) by ext y; ring,
            MeasureTheory.integral_const_mul, setIntegral_sub_eq_pe A.Ω i1 i2,
            MeasureTheory.integral_const_mul, hgψ, mul_one,
            show ∫ y in A.Ω.carrier, (bt y + forcingEta A t y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y) = c from rfl, sub_self, mul_zero]
        have ia : IntegrableOn (fun y ↦ δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y))
            A.Ω.carrier volume := (hδψ_c.mul hpψ_c).integrableOn_compact A.Ω.isCompact
        have ib : IntegrableOn (fun y ↦ ((logνDensity A r y - logνDensity A t y) -
            (r - t) * forcingEta A t y) * (Real.exp (relPotPsi A t y) * νDensity A t y))
            A.Ω.carrier volume :=
          ((((((contDiff_one_logνDensity A hr).continuous.sub
            (contDiff_one_logνDensity A ht).continuous).continuousOn).sub
            (continuousOn_const.mul hη_c)).mul hpψ_c)).integrableOn_compact A.Ω.isCompact
        have ic : IntegrableOn (fun y ↦ (Real.exp (uν y) - 1 - uν y) *
            (Real.exp (relPotPsi A t y) * νDensity A t y)) A.Ω.carrier volume :=
          ((((Real.continuous_exp.comp_continuousOn huν_c).sub continuousOn_const).sub
            huν_c).mul hpψ_c).integrableOn_compact A.Ω.isCompact
        have id : IntegrableOn (fun y ↦ ((r - t) * (bt y + forcingEta A t y - c)) *
            (Real.exp (relPotPsi A t y) * νDensity A t y)) A.Ω.carrier volume :=
          ((continuousOn_const.mul ((hbt_c.add hη_c).sub continuousOn_const)).mul
            hpψ_c).integrableOn_compact A.Ω.isCompact
        have heq_fn : (fun y ↦ (Real.exp (uν y) - 1) *
            (Real.exp (relPotPsi A t y) * νDensity A t y)) =
            fun y ↦ ((δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y) +
              ((logνDensity A r y - logνDensity A t y) - (r - t) * forcingEta A t y) *
                (Real.exp (relPotPsi A t y) * νDensity A t y)) +
              (Real.exp (uν y) - 1 - uν y) * (Real.exp (relPotPsi A t y) * νDensity A t y)) +
              ((r - t) * (bt y + forcingEta A t y - c)) *
                (Real.exp (relPotPsi A t y) * νDensity A t y) := by
          ext y; dsimp only [uν, δψ]; ring
        have iab : IntegrableOn (fun y ↦ δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y) +
            ((logνDensity A r y - logνDensity A t y) - (r - t) * forcingEta A t y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y)) A.Ω.carrier volume := ia.add ib
        have iabc : IntegrableOn (fun y ↦ (δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y) +
            ((logνDensity A r y - logνDensity A t y) - (r - t) * forcingEta A t y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y)) +
            (Real.exp (uν y) - 1 - uν y) * (Real.exp (relPotPsi A t y) * νDensity A t y))
            A.Ω.carrier volume := iab.add ic
        rw [heq_fn, setIntegral_add_eq_pe A.Ω iabc id,
          setIntegral_add_eq_pe A.Ω iab ic, setIntegral_add_eq_pe A.Ω ia ib,
          hlin_bd, add_zero]
      have hδψ_p_bd : |∫ y in A.Ω.carrier, δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)| ≤
          ε₀ * |r - t| + K₂ * |r - t| ^ 2 := by
        have hI1 : |∫ y in A.Ω.carrier, ((logνDensity A r y - logνDensity A t y) -
            (r - t) * forcingEta A t y) * (Real.exp (relPotPsi A t y) * νDensity A t y)| ≤
            ε₀ * |r - t| := by
          have ib : IntegrableOn (fun y ↦ ((logνDensity A r y - logνDensity A t y) -
              (r - t) * forcingEta A t y) * (Real.exp (relPotPsi A t y) * νDensity A t y))
              A.Ω.carrier volume :=
            ((((((contDiff_one_logνDensity A hr).continuous.sub
              (contDiff_one_logνDensity A ht).continuous).continuousOn).sub
              (continuousOn_const.mul hη_c)).mul hpψ_c)).integrableOn_compact A.Ω.isCompact
          calc |∫ y in A.Ω.carrier, _ * _|
              ≤ ∫ y in A.Ω.carrier, |((logνDensity A r y - logνDensity A t y) -
                  (r - t) * forcingEta A t y) * (Real.exp (relPotPsi A t y) * νDensity A t y)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y in A.Ω.carrier, (ε₀ * |r - t|) *
                  (Real.exp (relPotPsi A t y) * νDensity A t y) := by
                refine setIntegral_mono_on ib.abs (hpψ_int.const_mul _) A.Ω.measurableSet
                  fun y hy ↦ ?_
                rw [abs_mul, abs_of_nonneg (hpψ_nn y hy)]
                exact mul_le_mul_of_nonneg_right (hmvt.2 y hy) (hpψ_nn y hy)
            _ = ε₀ * |r - t| := by rw [MeasureTheory.integral_const_mul, hgψ, mul_one]
        have hI2 : |∫ y in A.Ω.carrier, (Real.exp (uν y) - 1 - uν y) *
            (Real.exp (relPotPsi A t y) * νDensity A t y)| ≤ K₂ * |r - t| ^ 2 := by
          have ic : IntegrableOn (fun y ↦ (Real.exp (uν y) - 1 - uν y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y)) A.Ω.carrier volume :=
            ((((Real.continuous_exp.comp_continuousOn huν_c).sub continuousOn_const).sub
              huν_c).mul hpψ_c).integrableOn_compact A.Ω.isCompact
          calc |∫ y in A.Ω.carrier, _ * _|
              ≤ ∫ y in A.Ω.carrier, |(Real.exp (uν y) - 1 - uν y) *
                  (Real.exp (relPotPsi A t y) * νDensity A t y)| := abs_integral_le_integral_abs
            _ ≤ ∫ y in A.Ω.carrier, (K₂ * |r - t| ^ 2) *
                  (Real.exp (relPotPsi A t y) * νDensity A t y) := by
                refine setIntegral_mono_on ic.abs (hpψ_int.const_mul _) A.Ω.measurableSet
                  fun y hy ↦ ?_
                rw [abs_mul, abs_of_nonneg (hpψ_nn y hy)]
                have hu_le : |uν y| ≤ Lh + forcingSupBound A :=
                  (huν_bd y hy).trans (mul_le_of_le_one_right (by positivity) hrt1)
                have hrem : |Real.exp (uν y) - 1 - uν y| ≤ K₂ * |r - t| ^ 2 := by
                  have h0 := abs_exp_sub_one_sub_le_pe (uν y)
                  have hsq : uν y ^ 2 ≤ (Lh + forcingSupBound A) ^ 2 * |r - t| ^ 2 := by
                    rw [← sq_abs (uν y), ← mul_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) (huν_bd y hy) 2
                  exact h0.trans ((mul_le_mul hsq (Real.exp_le_exp.mpr hu_le)
                    (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp only [K₂]; ring))
                exact mul_le_mul_of_nonneg_right hrem (hpψ_nn y hy)
            _ = K₂ * |r - t| ^ 2 := by rw [MeasureTheory.integral_const_mul, hgψ, mul_one]
        have hzero : ∫ y in A.Ω.carrier, δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y) =
            -((∫ y in A.Ω.carrier, ((logνDensity A r y - logνDensity A t y) -
              (r - t) * forcingEta A t y) * (Real.exp (relPotPsi A t y) * νDensity A t y)) +
            (∫ y in A.Ω.carrier, (Real.exp (uν y) - 1 - uν y) *
              (Real.exp (relPotPsi A t y) * νDensity A t y))) := by linarith [hgauge_diff, hrem_int]
        rw [hzero, abs_neg]
        exact (abs_add_le _ _).trans (add_le_add hI1 hI2)
      have hm_eq : mψ = (∫ y in A.Ω.carrier, δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)) -
          ∫ y in A.Ω.carrier, wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y) := by
        have ia : IntegrableOn (fun y ↦ δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y))
            A.Ω.carrier volume := (hδψ_c.mul hpψ_c).integrableOn_compact A.Ω.isCompact
        have ib : IntegrableOn (fun y ↦ wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y))
            A.Ω.carrier volume := (hwψ_c.mul hpψ_c).integrableOn_compact A.Ω.isCompact
        rw [← setIntegral_sub_eq_pe A.Ω ia ib,
          show (fun y ↦ δψ y * (Real.exp (relPotPsi A t y) * νDensity A t y) -
            wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)) =
            fun y ↦ mψ * (Real.exp (relPotPsi A t y) * νDensity A t y) by
            ext y; dsimp [wψ]; ring,
          MeasureTheory.integral_const_mul, hgψ, mul_one]
      have hw_pψ_bd : |∫ y in A.Ω.carrier, wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)| ≤
          (2 / doeblinAlpha A) * E_q := by
        have ib : IntegrableOn (fun y ↦ wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y))
            A.Ω.carrier volume := (hwψ_c.mul hpψ_c).integrableOn_compact A.Ω.isCompact
        calc |∫ y in A.Ω.carrier, wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)|
            ≤ ∫ y in A.Ω.carrier, |wψ y * (Real.exp (relPotPsi A t y) * νDensity A t y)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y in A.Ω.carrier, ((2 / doeblinAlpha A) * E_q) *
                (Real.exp (relPotPsi A t y) * νDensity A t y) := by
              refine setIntegral_mono_on ib.abs (hpψ_int.const_mul _) A.Ω.measurableSet
                fun y hy ↦ ?_
              rw [abs_mul, abs_of_nonneg (hpψ_nn y hy)]
              have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hwψ_c hy
              rw [Real.norm_eq_abs] at hn
              exact mul_le_mul_of_nonneg_right (hn.trans hsup_w) (hpψ_nn y hy)
          _ = (2 / doeblinAlpha A) * E_q := by rw [MeasureTheory.integral_const_mul, hgψ, mul_one]
      rw [hm_eq]
      exact (abs_sub _ _).trans (add_le_add hδψ_p_bd hw_pψ_bd)
    have hδψ_bd : ∀ y ∈ A.Ω.carrier, |δψ y| ≤ ε * |r - t| := fun y hy ↦ by
      have hw_y : |wψ y| ≤ (2 / doeblinAlpha A) * E_q := by
        have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hwψ_c hy
        rw [Real.norm_eq_abs] at hn; exact hn.trans hsup_w
      have htot : |δψ y| ≤ (1 + 4 / doeblinAlpha A) * E_q + ε₀ * |r - t| + K₂ * |r - t| ^ 2 := by
        rw [show δψ y = wψ y + mψ by dsimp [wψ]; ring]
        calc |wψ y + mψ| ≤ |wψ y| + |mψ| := abs_add_le _ _
          _ ≤ (2 / doeblinAlpha A) * E_q + (ε₀ * |r - t| + K₂ * |r - t| ^ 2 +
                (2 / doeblinAlpha A) * E_q) := add_le_add hw_y hmψ_abs
          _ ≤ _ := by
            have h4 : (2 / doeblinAlpha A) * E_q + (2 / doeblinAlpha A) * E_q =
                (4 / doeblinAlpha A) * E_q := by ring
            linarith [hEq0, h4]
      have hlin : (1 + 4 / doeblinAlpha A) * E_q + ε₀ * |r - t| + K₂ * |r - t| ^ 2 ≤
          C_ε * ε₀ * |r - t| + K_tot * |r - t| ^ 2 := by
        dsimp only [E_q, C_ε, K_tot]; ring_nf; linarith [abs_nonneg (r - t)]
      have hc1 : C_ε * ε₀ = ε / 2 := by dsimp only [ε₀]; field_simp [hCε0.ne']
      have hc2 : K_tot * |r - t| ≤ ε / 2 := by
        calc K_tot * |r - t| ≤ (K_tot + 1) * |r - t| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ (K_tot + 1) * (ε / (2 * (K_tot + 1))) :=
              mul_le_mul_of_nonneg_left hrtK.le (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : 0 < K_tot + 1).ne']
      calc |δψ y| ≤ C_ε * ε₀ * |r - t| + K_tot * |r - t| ^ 2 := htot.trans hlin
        _ = (ε / 2) * |r - t| + (K_tot * |r - t|) * |r - t| := by rw [hc1]; ring
        _ ≤ (ε / 2) * |r - t| + (ε / 2) * |r - t| := by
            gcongr
        _ = ε * |r - t| := by ring
    have hδψ_sup : supNormOn A.Ω.carrier δψ ≤ (4 / doeblinAlpha A) * E_q + ε₀ * |r - t| +
        K₂ * |r - t| ^ 2 := by
      refine supNormOn_le_of_forall_le (by positivity) fun y hy ↦ ?_
      rw [Real.norm_eq_abs, show δψ y = wψ y + mψ by dsimp [wψ]; ring]
      have hw_y : |wψ y| ≤ (2 / doeblinAlpha A) * E_q := by
        have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hwψ_c hy
        rw [Real.norm_eq_abs] at hn; exact hn.trans hsup_w
      calc |wψ y + mψ| ≤ |wψ y| + |mψ| := abs_add_le _ _
        _ ≤ _ := add_le_add hw_y hmψ_abs
        _ = _ := by ring
    have hδφ_bd : ∀ x ∈ A.Ω.carrier, |δφ x| ≤ ε * |r - t| := fun x hx ↦ by
      have hT_bd : |tiltingOpT C δψ x| ≤ (4 / doeblinAlpha A) * E_q + ε₀ * |r - t| +
          K₂ * |r - t| ^ 2 := by
        have hT_le := supNormOn_tiltingOpT_le C (hδψ_c.aestronglyMeasurable A.Ω.measurableSet)
          (fun y hy ↦ (hδψ_bd y hy))
        have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
          (continuousOn_tiltingOpT C hδψ_c) hx
        rw [Real.norm_eq_abs] at hn; exact hn.trans (hT_le.trans hδψ_sup)
      have htot : |δφ x| ≤
          E_q + ((4 / doeblinAlpha A) * E_q + ε₀ * |r - t| + K₂ * |r - t| ^ 2) := by
        rw [show δφ x = (δφ x + tiltingOpT C δψ x) - tiltingOpT C δψ x by ring]
        exact (abs_sub _ _).trans (add_le_add (hδφ_T x hx) hT_bd)
      have hlin : E_q + ((4 / doeblinAlpha A) * E_q + ε₀ * |r - t| + K₂ * |r - t| ^ 2) =
          C_ε * ε₀ * |r - t| + K_tot * |r - t| ^ 2 := by
        dsimp only [E_q, C_ε, K_tot]; ring
      have hc1 : C_ε * ε₀ = ε / 2 := by dsimp only [ε₀]; field_simp [hCε0.ne']
      have hc2 : K_tot * |r - t| ≤ ε / 2 := by
        calc K_tot * |r - t| ≤ (K_tot + 1) * |r - t| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ (K_tot + 1) * (ε / (2 * (K_tot + 1))) :=
              mul_le_mul_of_nonneg_left hrtK.le (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : 0 < K_tot + 1).ne']
      calc |δφ x| ≤ C_ε * ε₀ * |r - t| + K_tot * |r - t| ^ 2 := htot.trans_eq hlin
        _ = (ε / 2) * |r - t| + (K_tot * |r - t|) * |r - t| := by rw [hc1]; ring
        _ ≤ (ε / 2) * |r - t| + (ε / 2) * |r - t| := by
            gcongr
        _ = ε * |r - t| := by ring
    exact ⟨hδφ_bd, hδψ_bd⟩
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := hC_unif ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun r hdr hr ↦ ?_⟩
    rw [Real.dist_eq] at hdr
    simpa only [smul_eq_mul, Real.norm_eq_abs, ← relPotPhi_projCarrier A r x,
      ← relPotPhi_projCarrier A t x, ← tiltingRateA_projCarrier A t x] using
      (hbd r hr hdr).1 (projCarrier A.Ω x : Euclid d) (projCarrier A.Ω x).2
  · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := hC_unif ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun r hdr hr ↦ ?_⟩
    rw [Real.dist_eq] at hdr
    simpa only [smul_eq_mul, Real.norm_eq_abs, ← relPotPsi_projCarrier A r y,
      ← relPotPsi_projCarrier A t y, ← tiltingRateB_projCarrier A t y] using
      (hbd r hr hdr).2 (projCarrier A.Ω y : Euclid d) (projCarrier A.Ω y).2

/-- **Gauge-free time-differentiability of the joint relative potential sum**
`t ↦ relPotPhi A t z.1 + relPotPsi A t z.2` within `[0, 1]`, with exact derivative
`jointTiltingRate A t z` for every `t ∈ [0, 1]` and `z : Euclid d × Euclid d`. -/
theorem hasDerivWithinAt_relPot_sum {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : Euclid d × Euclid d) :
    HasDerivWithinAt (fun s ↦ relPotPhi A s z.1 + relPotPsi A s z.2)
      (jointTiltingRate A t z) (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨c, hφ, hψ⟩ := hasDerivWithinAt_relPot_pair A ht
  rw [jointTiltingRate_apply]
  exact ((hφ z.1).add (hψ z.2)).congr_deriv (by ring)

/-! ### 2. Uniform `L^∞` bound, FTC potential integral, and exact Gibbs evolution -/

/-- **Uniform `L^∞` boundedness of the canonical joint tilting rate**
(`prop:ab_uniform_Linfty`, pointwise everywhere without Rademacher null-set omission):
`|jointTiltingRate A t z| ≤ relPotTimeLipBound A` for all `t : ℝ` and `z : Euclid d × Euclid d`,
and `supNormOn (A.Ω.carrier ×ˢ A.Ω.carrier) (jointTiltingRate A t) ≤ relPotTimeLipBound A`. -/
theorem tiltingRate_uniform_linfty {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    (∀ z : Euclid d × Euclid d, |jointTiltingRate A t z| ≤ relPotTimeLipBound A) ∧
      supNormOn (A.Ω.carrier ×ˢ A.Ω.carrier) (jointTiltingRate A t) ≤ relPotTimeLipBound A := by
  have hL0 := relPotTimeLipBound_nonneg A
  have hpt : ∀ z : Euclid d × Euclid d,
      |jointTiltingRate A t z| ≤ relPotTimeLipBound A := fun z ↦ by
    rw [jointTiltingRate_clamp]
    set t₀ := clamp01 t
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := clamp01_mem t
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hderiv := hasDerivWithinAt_relPot_sum A ht₀ z
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hderiv
    have hwithin := hderiv hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hwithin
    obtain ⟨δ, hδ, hball⟩ := hwithin
    set h := min (δ / 2) (1 / 4 : ℝ)
    have hh0 : 0 < h := lt_min (half_pos hδ) (by norm_num)
    let r : ℝ := if t₀ ≤ 1 / 2 then t₀ + h else t₀ - h
    have hr_mem : r ∈ Icc (0 : ℝ) 1 := by
      dsimp only [r]; split_ifs with hhalf
      · exact ⟨by linarith [ht₀.1], by linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]⟩
      · have : 1 / 2 < t₀ := lt_of_not_ge hhalf
        exact ⟨by linarith [min_le_right (δ / 2) (1 / 4 : ℝ)], by linarith [ht₀.2]⟩
    have hr_sub : |r - t₀| = h := by
      dsimp only [r]; split_ifs with hhalf
      · rw [add_sub_cancel_left, abs_of_pos hh0]
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh0]
    have hr_dist : dist r t₀ < δ := by
      rw [Real.dist_eq, hr_sub]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hrem := hball hr_dist hr_mem
    simp only [smul_eq_mul, Real.norm_eq_abs] at hrem
    have hlipφ : |relPotPhi A r z.1 - relPotPhi A t₀ z.1| ≤ (relPotTimeLipBound A / 2) * h := by
      simpa only [Real.dist_eq, Real.coe_toNNReal _ (div_nonneg hL0 zero_le_two), hr_sub] using
        (lipschitzWith_relPotPhi_time A z.1).dist_le_mul r t₀
    have hlipψ : |relPotPsi A r z.2 - relPotPsi A t₀ z.2| ≤ (relPotTimeLipBound A / 2) * h := by
      simpa only [Real.dist_eq, Real.coe_toNNReal _ (div_nonneg hL0 zero_le_two), hr_sub] using
        (lipschitzWith_relPotPsi_time A z.2).dist_le_mul r t₀
    have hsum_lip : |(relPotPhi A r z.1 + relPotPsi A r z.2) -
        (relPotPhi A t₀ z.1 + relPotPsi A t₀ z.2)| ≤ relPotTimeLipBound A * h := by
      rw [show (relPotPhi A r z.1 + relPotPsi A r z.2) -
          (relPotPhi A t₀ z.1 + relPotPsi A t₀ z.2) =
          (relPotPhi A r z.1 - relPotPhi A t₀ z.1) +
          (relPotPsi A r z.2 - relPotPsi A t₀ z.2) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hlipφ hlipψ).trans_eq (by ring))
    have hmul_le : h * |jointTiltingRate A t₀ z| ≤ (relPotTimeLipBound A + ε) * h := by
      have h1 : |(r - t₀) * jointTiltingRate A t₀ z| ≤
          |(relPotPhi A r z.1 + relPotPsi A r z.2) -
            (relPotPhi A t₀ z.1 + relPotPsi A t₀ z.2)| +
          |(relPotPhi A r z.1 + relPotPsi A r z.2) -
            (relPotPhi A t₀ z.1 + relPotPsi A t₀ z.2) -
            (r - t₀) * jointTiltingRate A t₀ z| := by
        set dΦ := (relPotPhi A r z.1 + relPotPsi A r z.2) -
          (relPotPhi A t₀ z.1 + relPotPsi A t₀ z.2)
        have hd : (r - t₀) * jointTiltingRate A t₀ z =
            dΦ - (dΦ - (r - t₀) * jointTiltingRate A t₀ z) := by ring
        calc |(r - t₀) * jointTiltingRate A t₀ z|
            = |dΦ - (dΦ - (r - t₀) * jointTiltingRate A t₀ z)| := congrArg abs hd
          _ ≤ |dΦ| + |dΦ - (r - t₀) * jointTiltingRate A t₀ z| := abs_sub _ _
      rw [abs_mul, hr_sub] at h1
      rw [hr_sub] at hrem
      linarith
    have hle_div : |jointTiltingRate A t₀ z| ≤ relPotTimeLipBound A + ε := by
      rw [mul_comm h] at hmul_le
      exact le_of_mul_le_mul_right hmul_le hh0
    exact hle_div
  exact ⟨hpt, supNormOn_le_of_forall_le hL0 fun z _ ↦ by
    rw [Real.norm_eq_abs]; exact hpt z⟩

/-- **Fundamental Theorem of Calculus for the integrated joint tilting rate**: for `0 ≤ t₁ ≤ t₂ ≤ 1`
and all `z : Euclid d × Euclid d`,
`∫ r in t₁..t₂, jointTiltingRate A r z = (φ_{t₂}(x) + ψ_{t₂}(y)) - (φ_{t₁}(x) + ψ_{t₁}(y))`. -/
theorem relPot_sum_eq_intervalIntegral {d : ℕ} (A : TransferAssumptions d) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) (z : Euclid d × Euclid d) :
    ∫ r in t₁..t₂, jointTiltingRate A r z =
      (relPotPhi A t₂ z.1 + relPotPsi A t₂ z.2) -
        (relPotPhi A t₁ z.1 + relPotPsi A t₁ z.2) := by
  have hcont : ContinuousOn (fun r ↦ relPotPhi A r z.1 + relPotPsi A r z.2) (Set.Icc t₁ t₂) :=
    ((lipschitzWith_relPotPhi_time A z.1).continuous.add
      (lipschitzWith_relPotPsi_time A z.2).continuous).continuousOn
  have hderiv : ∀ r ∈ Set.Ioo t₁ t₂,
      HasDerivAt (fun s ↦ relPotPhi A s z.1 + relPotPsi A s z.2) (jointTiltingRate A r z) r :=
    fun r hr ↦
      (hasDerivWithinAt_relPot_sum A ⟨ht₁.trans hr.1.le, hr.2.le.trans ht₂⟩ z).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt ht₁ hr.1) (lt_of_lt_of_le hr.2 ht₂))
  have hint : IntervalIntegrable (fun r ↦ jointTiltingRate A r z) volume t₁ t₂ :=
    ((continuousOn_jointTiltingRate_time A z).mono
      (Icc_subset_Icc ht₁ ht₂)).intervalIntegrable_of_Icc ht₁₂
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hcont hderiv hint

/-- **Exact continuous-time Gibbs tilt evolution** (`\eqref{eq:pi_t+delta}`): for all
`0 ≤ t₁ ≤ t₂ ≤ 1`, `exactCouplingMeasure A t₂` equals
`gibbsTilt (exactCouplingMeasure A t₁) (fun z ↦ ∫ r in t₁..t₂, jointTiltingRate A r z)`. -/
theorem exactCouplingMeasure_eq_gibbsTilt {d : ℕ} (A : TransferAssumptions d) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    exactCouplingMeasure A t₂ =
      gibbsTilt (exactCouplingMeasure A t₁)
        (fun z ↦ ∫ r in t₁..t₂, jointTiltingRate A r z) := by
  let G : Euclid d × Euclid d → ℝ := fun z ↦ ∫ r in t₁..t₂, jointTiltingRate A r z
  have hG_eq : ∀ z : Euclid d × Euclid d,
      G z = (relPotPhi A t₂ z.1 + relPotPsi A t₂ z.2) -
        (relPotPhi A t₁ z.1 + relPotPsi A t₁ z.2) :=
    relPot_sum_eq_intervalIntegral A ht₁ ht₁₂ ht₂
  have hG_cont : Continuous G := by
    have heq : G = fun z ↦ (relPotPhi A t₂ z.1 + relPotPsi A t₂ z.2) -
        (relPotPhi A t₁ z.1 + relPotPsi A t₁ z.2) := funext hG_eq
    rw [heq]
    exact (((continuous_relPotPhi A t₂).comp continuous_fst).add
      ((continuous_relPotPsi A t₂).comp continuous_snd)).sub
      (((continuous_relPotPhi A t₁).comp continuous_fst).add
      ((continuous_relPotPsi A t₁).comp continuous_snd))
  have hG_meas : Measurable G := hG_cont.measurable
  have h1_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁, ht₁₂.trans ht₂⟩
  have h2_mem : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.trans ht₁₂, ht₂⟩
  have := isProbabilityMeasure_exactCouplingMeasure A h1_mem
  have := isProbabilityMeasure_exactCouplingMeasure A h2_mem
  have hw_eq : (exactCouplingMeasure A t₁).withDensity (fun z ↦ ENNReal.ofReal (Real.exp (G z))) =
      exactCouplingMeasure A t₂ := by
    have hm1 : Measurable fun z : Euclid d × Euclid d ↦
        ENNReal.ofReal (Real.exp (relPotPhi A t₁ z.1 + relPotPsi A t₁ z.2)) :=
      (Real.continuous_exp.comp (((continuous_relPotPhi A t₁).comp continuous_fst).add
        ((continuous_relPotPsi A t₁).comp continuous_snd))).measurable.ennreal_ofReal
    have hm2 : Measurable fun z : Euclid d × Euclid d ↦ ENNReal.ofReal (Real.exp (G z)) :=
      hG_meas.exp.ennreal_ofReal
    rw [exactCouplingMeasure_eq_withDensity A t₁, exactCouplingMeasure_eq_withDensity A t₂,
      ← withDensity_mul A.ref.π0Measure hm1 hm2]
    refine withDensity_congr_ae (ae_of_all A.ref.π0Measure fun z ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hG_eq z, add_sub_cancel]
  have hG_bd : ∃ M : ℝ, ∀ z : Euclid d × Euclid d, |G z| ≤ M := by
    have hpot := (pot_lip_time_linfty A t₂ t₁).2.2
    refine ⟨relPotTimeLipBound A * |t₂ - t₁|, fun z ↦ ?_⟩
    rw [hG_eq z, show (relPotPhi A t₂ z.1 + relPotPsi A t₂ z.2) -
        (relPotPhi A t₁ z.1 + relPotPsi A t₁ z.2) =
        (relPotPhi A t₂ z.1 - relPotPhi A t₁ z.1) +
        (relPotPsi A t₂ z.2 - relPotPsi A t₁ z.2) by ring]
    have h1 := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_relPotPhi A t₂).sub (continuous_relPotPhi A t₁)).continuousOn
      (projCarrier A.Ω z.1).2
    have h2 := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_relPotPsi A t₂).sub (continuous_relPotPsi A t₁)).continuousOn
      (projCarrier A.Ω z.2).2
    simp only [Real.norm_eq_abs, Pi.sub_apply, relPotPhi_projCarrier] at h1
    simp only [Real.norm_eq_abs, Pi.sub_apply, relPotPsi_projCarrier] at h2
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (pot_lip_time_linfty A t₂ t₁).2.2)
  obtain ⟨M, hM⟩ := hG_bd
  have hint_exp : Integrable (fun z ↦ Real.exp (G z)) (exactCouplingMeasure A t₁) :=
    integrable_exp_of_abs_le (exactCouplingMeasure A t₁) hG_meas hM
  have hZ_one : ∫ z, Real.exp (G z) ∂(exactCouplingMeasure A t₁) = 1 := by
    have hof : ENNReal.ofReal (∫ z, Real.exp (G z) ∂(exactCouplingMeasure A t₁)) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun z ↦ (Real.exp_pos _).le)]
      calc ∫⁻ z, ENNReal.ofReal (Real.exp (G z)) ∂(exactCouplingMeasure A t₁)
          = ((exactCouplingMeasure A t₁).withDensity
              fun z ↦ ENNReal.ofReal (Real.exp (G z))) Set.univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = exactCouplingMeasure A t₂ Set.univ := by rw [hw_eq]
        _ = 1 := measure_univ
    exact (ENNReal.ofReal_eq_one.mp hof)
  change exactCouplingMeasure A t₂ = gibbsTilt (exactCouplingMeasure A t₁) G
  rw [gibbsTilt_def, hZ_one, ENNReal.ofReal_one, inv_one, one_smul, hw_eq]

end Papers.arxiv_2605_11944
