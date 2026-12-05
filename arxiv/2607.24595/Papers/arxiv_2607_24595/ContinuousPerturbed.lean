module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayContraction
public import Papers.arxiv_2607_24595.ContinuousNominal
public import Papers.arxiv_2607_24595.ContinuousUnperturbedTraj

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbed Continuous-Time Delay Stabilization: Theorem 2 and Remarks 4–6

Formalization of Section 2.2 Theorem 2 (`\label{the_4}`, `paper.tex:695-739`)
and Remarks 4–6 (`paper.tex:681-692`, `743-764`, `829-843`) of `arXiv:2607.24595v3` (*Fixed-time
stabilization of systems with nilpotent matrices in the presence of large unknown delays*),
building on `ContinuousNominal` and `ContinuousUnperturbedTraj` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 2.3 Proposition 1 and
Remark 7 live in `ContinuousFastVarying`.

## Main declarations

* **Theorem 2 (`\label{the_4}`, `paper.tex:695-739`)**:
  `Papers.arxiv_2607_24595.ctPerturbed_almostFixedTimeISS`,
  `Papers.arxiv_2607_24595.ctPerturbed_almostFixedTimeISS_of_const_bounds`,
  `Papers.arxiv_2607_24595.ctPerturbed_almostFixedTimeISS_of_small_pert`,
  `Papers.arxiv_2607_24595.ctPerturbed_unperturbed_fixedTimeISS`,
  `Papers.arxiv_2607_24595.ctPerturbed_unperturbed_fixedTimeISS_of_const_bounds`, and
  `Papers.arxiv_2607_24595.ctPerturbed_unperturbed_isCtFixedTimeISS`.
* **Remark 4 (`paper.tex:681-692`, perturbed drift absorption)**:
  `Papers.arxiv_2607_24595.ctRemark4_perturbedDrift_isCtSol`,
  `Papers.arxiv_2607_24595.ctRemark4_perturbedDrift_sector`, and
  `Papers.arxiv_2607_24595.ctRemark4_perturbedDrift_almostFixedTimeISS`.
* **Remark 5 (`paper.tex:743-764`, zero-delay cycle-boundary specialization)**:
  `Papers.arxiv_2607_24595.ctRemark5_zeroDelay_delta_eq_zero`,
  `Papers.arxiv_2607_24595.ctRemark5_zeroDelay_theta_eq`,
  `Papers.arxiv_2607_24595.ctRemark5_zeroDelay_period_eq`,
  `Papers.arxiv_2607_24595.ctRemark5_zeroDelay_period_bound`, and
  `Papers.arxiv_2607_24595.ctRemark5_zeroDelay_period_bound_of_const_bounds`.
* **Remark 6 (`paper.tex:829-843`, unknown constant input delay)**:
  `Papers.arxiv_2607_24595.ctRemark6_inputDelay_shift`,
  `Papers.arxiv_2607_24595.ctRemark6_inputDelay_iss`, and
  `Papers.arxiv_2607_24595.ctRemark6_inputDelay_unperturbed_fixedTimeISS`.
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section Theorem2AndRemarks

/-- **Theorem 2 (`\label{the_4}`, almost fixed-time ISS under unknown constant
delay and perturbations)**: under Assumption 1 (`CtNominalAssump q A B₀`), admissible weight `S`,
`0 ≤ τ₀ ≤ h`, `0 ≤ f₀`, single-index contraction `ctRho A B₀ dB S h τ₀ q f₀ < 1`, and locally
bounded disturbances `w₁`, `w₂`, every closed-loop trajectory satisfies
`‖x(t)‖ ≤ |x|_{[0, 3(q+1)h]} exp(ln(ρ(q))(t - 3(q+1)h)/(3(q+1)h))`
`+ δ(|w₁|_{[0,t]} + |w₂|_{[0,t]}) / (1 - ρ(q))^2` for all `t ≥ 3(q+1)h`. -/
theorem ctPerturbed_almostFixedTimeISS {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho A B₀ dB S h τ₀ q f₀ < 1)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * ((q : ℝ) + 1) * h) *
        Real.exp (Real.log (ctRho A B₀ dB S h τ₀ q f₀) *
          (t - 3 * ((q : ℝ) + 1) * h) / (3 * ((q : ℝ) + 1) * h)) +
        ctDeltaGain A B₀ dB S h τ₀ * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho A B₀ dB S h τ₀ q f₀) ^ 2 := by
  have hh_pos : 0 < h := hS.pos_h
  have ⟨_, hn1⟩ := hass.pos_index
  have hbdd := bddAbove_ctF_pow_of_ctRho_lt_one hn1 hS hτh hf₀ hρ
  have hW_pos : 0 < 3 * ((q : ℝ) + 1) * h := by positivity
  refine iss_of_delay_window hW_pos (ctRho_nonneg A B₀ dB S q hh_pos.le hτh hf₀) hρ
    (ctDeltaGain_nonneg A B₀ dB S hh_pos.le hτh) hx.continuousOn hw₁_bdd hw₂_bdd
    fun s hs ↦ norm_ctSol_delay_contraction_window hass.isControllable hS hτ₀ hτh hf₀ hbdd hx
      hw₂_int hw₁_bdd hw₂_bdd (fun r hr ↦ hf_bound r ((sub_nonneg.mpr hs).trans hr.1)) hs

/-- **Theorem 2 (constant-bound disturbance specialization)**: specialization of
`ctPerturbed_almostFixedTimeISS` to globally bounded disturbances `‖w₁ s‖ ≤ w₁Max`,
`‖w₂ s‖ ≤ w₂Max`. -/
theorem ctPerturbed_almostFixedTimeISS_of_const_bounds {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ w₁Max w₂Max : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho A B₀ dB S h τ₀ q f₀ < 1)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖)
    (hw₁_bound : ∀ s : ℝ, 0 ≤ s → ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * ((q : ℝ) + 1) * h) *
        Real.exp (Real.log (ctRho A B₀ dB S h τ₀ q f₀) *
          (t - 3 * ((q : ℝ) + 1) * h) / (3 * ((q : ℝ) + 1) * h)) +
        ctDeltaGain A B₀ dB S h τ₀ * (w₁Max + w₂Max) /
          (1 - ctRho A B₀ dB S h τ₀ q f₀) ^ 2 := by
  intro t ht
  have hh_pos : 0 < h := hS.pos_h
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 := ctPerturbed_almostFixedTimeISS hass hS hτ₀ hτh hf₀ hρ hx hw₂_int
    (IsLocallyBoundedOnIci.of_bdd hw₁_bound) (IsLocallyBoundedOnIci.of_bdd hw₂_bound)
    hf_bound t ht
  have hsup1 : intervalSupNorm w₁ 0 t ≤ w₁Max :=
    intervalSupNorm_le ht0 fun s hs ↦ hw₁_bound s hs.1
  have hsup2 : intervalSupNorm w₂ 0 t ≤ w₂Max :=
    intervalSupNorm_le ht0 fun s hs ↦ hw₂_bound s hs.1
  have hδ := ctDeltaGain_nonneg A B₀ dB S hh_pos.le hτh
  have hden : 0 ≤ (1 - ctRho A B₀ dB S h τ₀ q f₀) ^ 2 := sq_nonneg _
  exact h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hsup1 hsup2) hδ) hden))

/-- **Theorem 2 (`paper.tex:732-735`, almost fixed-time ISS rate divergence)**: for any target
exponential convergence rate `R : ℝ`, sufficiently small uncertainty bounds `ε₀ > 0` and
`f₀_max > 0` guarantee uniformly over `τ₀ ∈ [0, τM]`, `‖dB‖ ≤ ε₀`, and `0 < f₀ ≤ f₀_max` that
the decay rate in `(\ref{ni_A_1})` is at least `R` and the ISS estimate holds for every
closed-loop trajectory. -/
theorem ctPerturbed_almostFixedTimeISS_of_small_pert {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτM : 0 ≤ τM) (hh : τM ≤ h) (R : ℝ) :
    ∃ ε₀ > 0, ∃ f₀_max > 0,
      ∀ (τ₀ : ℝ) (dB : Matrix (Fin n) (Fin m) ℝ) (f₀ : ℝ),
        τ₀ ∈ Set.Icc 0 τM → ‖dB‖ ≤ ε₀ → 0 < f₀ → f₀ ≤ f₀_max →
          0 < ctRho A B₀ dB S h τ₀ q f₀ ∧
          ctRho A B₀ dB S h τ₀ q f₀ < 1 ∧
          R ≤ -Real.log (ctRho A B₀ dB S h τ₀ q f₀) / (3 * ((q : ℝ) + 1) * h) ∧
          ∀ {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
            {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)},
            IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x →
            (∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) →
            IsLocallyBoundedOnIci w₁ → IsLocallyBoundedOnIci w₂ →
            (∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) →
            ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
              ‖x t‖ ≤ intervalSupNorm x 0 (3 * ((q : ℝ) + 1) * h) *
                Real.exp (Real.log (ctRho A B₀ dB S h τ₀ q f₀) *
                  (t - 3 * ((q : ℝ) + 1) * h) / (3 * ((q : ℝ) + 1) * h)) +
                ctDeltaGain A B₀ dB S h τ₀ * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
                  (1 - ctRho A B₀ dB S h τ₀ q f₀) ^ 2 := by
  obtain ⟨_, hn1⟩ := hass.pos_index
  obtain ⟨ε₀, hε₀, f₀_max, hf₀_max, hrate⟩ :=
    ctRemark3_decay_rate_tendsto_atTop B₀ hn1 hass.isControllable hS hass.pow_q_eq_zero hτM hh R
  refine ⟨ε₀, hε₀, f₀_max, hf₀_max, fun τ₀ dB f₀ hτ₀ hdB hf₀_pos hf₀_le ↦ ?_⟩
  obtain ⟨hρ_pos, hρ_lt, hR⟩ := hrate τ₀ hτ₀ dB f₀ hdB hf₀_pos hf₀_le
  exact ⟨hρ_pos, hρ_lt, hR, fun hx hw₂_int hw₁_bdd hw₂_bdd hf_bd ↦
    ctPerturbed_almostFixedTimeISS hass hS hτ₀.1 (hτ₀.2.trans hh) hf₀_pos.le hρ_lt hx
      hw₂_int hw₁_bdd hw₂_bdd hf_bd⟩

/-- **Theorem 2 (unperturbed specialization `dB = 0`, `f₀ = 0`, `paper.tex:735-739`)**: when
`dB = 0` and `f₀ = 0`, we have `ρ(q) = 0` and the moving-window ISS bound
`‖x(t)‖ ≤ δ(|w₁|_{[t - 3(q+1)h, t]} + |w₂|_{[t - 3(q+1)h, t]})` for all `t ≥ 3(q+1)h`. -/
theorem ctPerturbed_unperturbed_fixedTimeISS {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
      ‖x t‖ ≤ ctDeltaGain A B₀ 0 S h τ₀ *
        (intervalSupNorm w₁ (t - 3 * ((q : ℝ) + 1) * h) t +
          intervalSupNorm w₂ (t - 3 * ((q : ℝ) + 1) * h) t) := by
  intro t ht
  have ⟨_, hn1⟩ := hass.pos_index
  have hx' : IsCtSol A (B₀ + 0) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x := by
    simpa only [add_zero] using hx
  have hwin := norm_ctSol_delay_contraction_window hass.isControllable hS hτ₀ hτh le_rfl
    (bddAbove_ctF_pow_of_zero_dB B₀ S h τ₀ hn1 hass.pow_q_eq_zero)
    hx' hw₂_int hw₁_bdd hw₂_bdd
    (fun r hr ↦ hf_bound r ((sub_nonneg.mpr ht).trans hr.1)) ht
  rwa [ctRho_eq_zero_of_zero_pert rfl rfl hass.pow_q_eq_zero le_rfl, zero_mul, zero_add] at hwin

/-- **Theorem 2 (unperturbed constant-bound corollary)**: specialization of
`ctPerturbed_unperturbed_fixedTimeISS` to globally bounded disturbances `‖w₁ s‖ ≤ w₁Max`,
`‖w₂ s‖ ≤ w₂Max`. -/
theorem ctPerturbed_unperturbed_fixedTimeISS_of_const_bounds {n m q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ}
    {h τ₀ w₁Max w₂Max : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖)
    (hw₁_bound : ∀ s : ℝ, 0 ≤ s → ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
      ‖x t‖ ≤ ctDeltaGain A B₀ 0 S h τ₀ * (w₁Max + w₂Max) := by
  intro t ht
  have hh_pos : 0 < h := hS.pos_h
  have h1 := ctPerturbed_unperturbed_fixedTimeISS hass hS hτ₀ hτh hx hw₂_int
    (IsLocallyBoundedOnIci.of_bdd hw₁_bound) (IsLocallyBoundedOnIci.of_bdd hw₂_bound)
    hf_bound t ht
  have hW_nn : 0 ≤ 3 * ((q : ℝ) + 1) * h := by positivity
  have hwin_nn : 0 ≤ t - 3 * ((q : ℝ) + 1) * h := sub_nonneg.mpr ht
  have hsup1 : intervalSupNorm w₁ (t - 3 * ((q : ℝ) + 1) * h) t ≤ w₁Max :=
    intervalSupNorm_le (by linarith) fun s hs ↦ hw₁_bound s (hwin_nn.trans hs.1)
  have hsup2 : intervalSupNorm w₂ (t - 3 * ((q : ℝ) + 1) * h) t ≤ w₂Max :=
    intervalSupNorm_le (by linarith) fun s hs ↦ hw₂_bound s (hwin_nn.trans hs.1)
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hsup1 hsup2)
    (ctDeltaGain_nonneg A B₀ 0 S hh_pos.le hτh))

/-- **Theorem 2 / Definition 2 (`paper.tex:735-739`)**: when `dB = 0` and
`f = 0`, the closed-loop system with locally bounded interval-integrable disturbance pair
`δ t = (w₁ t, w₂ t)` satisfies `IsCtFixedTimeISS` with settling horizon and window
`T₁ = T₂ = 3 * (q + 1) * h` and linear class-`K` gain `r ↦ (2 * δ) * r`. -/
theorem ctPerturbed_unperturbed_isCtFixedTimeISS {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) :
    IsCtFixedTimeISS
      (D := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (E := EuclideanSpace ℝ (Fin n))
      (fun _ ↦ True)
      (fun δ ↦ IsLocallyBoundedOnIci δ ∧ ∀ s : ℝ, 0 ≤ s → IntervalIntegrable δ volume 0 s)
      (fun _ δ x ↦ IsCtSol A B₀
        (ctControl A B₀ S h (ctMeasConst τ₀ x (fun t ↦ (δ t).2)))
        0 (fun t ↦ (δ t).1) x) := by
  have hh_pos : 0 < h := hS.pos_h
  have hW_nn : 0 ≤ 3 * ((q : ℝ) + 1) * h := by positivity
  have hgain_pos : 0 < 2 * ctDeltaGain A B₀ 0 S h τ₀ :=
    mul_pos two_pos (ctDeltaGain_pos A B₀ 0 S hh_pos hτh)
  rw [isCtFixedTimeISS_iff]
  refine ⟨fun r ↦ (2 * ctDeltaGain A B₀ 0 S h τ₀) * r,
    3 * ((q : ℝ) + 1) * h, 3 * ((q : ℝ) + 1) * h,
    ODE.isClassK_mul_left hgain_pos, hW_nn, le_rfl, ?_⟩
  intro x₀ _ δ ⟨hδ_bdd, hδ_int⟩
  rw [isLocallyBoundedOnIci_iff] at hδ_bdd
  let w₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (δ t).1
  let w₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (δ t).2
  have hw₁_bdd : IsLocallyBoundedOnIci w₁ := by
    rw [isLocallyBoundedOnIci_iff]; intro t ht
    obtain ⟨M, hM⟩ := hδ_bdd t ht
    exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact (le_max_left _ _).trans (hM ⟨s, hs, rfl⟩)⟩
  have hw₂_bdd : IsLocallyBoundedOnIci w₂ := by
    rw [isLocallyBoundedOnIci_iff]; intro t ht
    obtain ⟨M, hM⟩ := hδ_bdd t ht
    exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact (le_max_right _ _).trans (hM ⟨s, hs, rfl⟩)⟩
  have hw₁_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₁ volume 0 s :=
    fun s hs ↦ (intervalIntegrable_fst_snd (hδ_int s hs)).1
  have hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s :=
    fun s hs ↦ (intervalIntegrable_fst_snd (hδ_int s hs)).2
  have hM_bdd : ∀ s : ℝ, ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := fun _ ↦ Matrix.l2_opNorm_one_le
  have hτ_range : ∀ _ : ℝ, 0 ≤ τ₀ ∧ τ₀ ≤ h := fun _ ↦ ⟨hτ₀, hτh⟩
  refine ⟨⟨unperturbedGenTraj A B₀ S h (fun _ ↦ 1) (fun _ ↦ τ₀) w₁ w₂ x₀,
      unperturbedGenTraj_zero A B₀ S (fun _ ↦ 1) (fun _ ↦ τ₀) w₁ w₂ x₀ hh_pos, ?_⟩,
    fun x₁ x₂ h10 h20 hx₁ hx₂ ↦ ?_, fun x _ hx t ht ↦ ?_⟩
  · have hsol := isCtSol_unperturbedGenTraj A B₀ (fun _ ↦ 1) (fun _ ↦ τ₀) w₁ w₂ x₀
      hS (fun _ _ ↦ measurable_const) hM_bdd measurable_const hτ_range hw₁_int hw₂_int
    dsimp only at hsol; rwa [genControl_eq_ctControl_const] at hsol
  · rw [← genControl_eq_ctControl_const] at hx₁ hx₂
    exact genControl_sol_unique A B₀ (fun _ ↦ 1) (fun _ ↦ τ₀) w₁ w₂ x₁ x₂
      hS (fun _ _ ↦ measurable_const) hM_bdd measurable_const hτ_range hw₂_int
      (h10.trans h20.symm) hx₁ hx₂
  · have hbound := ctPerturbed_unperturbed_fixedTimeISS hass hS hτ₀ hτh hx hw₂_int
      hw₁_bdd hw₂_bdd (fun s _ ↦ by simp) t ht
    have hwin_nn : 0 ≤ t - 3 * ((q : ℝ) + 1) * h := sub_nonneg.mpr ht
    have h1 := intervalSupNorm_fst_le_prod hw₁_bdd hw₂_bdd
      (a := t - 3 * ((q : ℝ) + 1) * h) (b := t) hwin_nn (by linarith)
    have h2 := intervalSupNorm_snd_le_prod hw₁_bdd hw₂_bdd
      (a := t - 3 * ((q : ℝ) + 1) * h) (b := t) hwin_nn (by linarith)
    exact hbound.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (ctDeltaGain_nonneg A B₀ 0 S hh_pos.le hτh)).trans_eq (by ring))

/-- **Remark 4 (`paper.tex:681-692`, perturbed drift absorption)**: a solution of the closed-loop
system with perturbed drift $\widetilde{A} = A + \Delta A$ and nonlinearity $f(t, x)$ is a
solution of the system with nominal nilpotent drift $A$ and absorbed nonlinearity
$\widetilde{f}(t, x) = f(t, x) + \Delta A x$. -/
theorem ctRemark4_perturbedDrift_isCtSol {n m : ℕ} {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCtSol (A + ΔA) B u f w₁ x) :
    IsCtSol A B u (fun t v ↦ f t v + matMulVec ΔA v) w₁ x := by
  have heq : (fun s ↦ matMulVec A (x s) + matMulVec B (u s) +
        (f s (x s) + matMulVec ΔA (x s)) + w₁ s) =
      fun s ↦ matMulVec (A + ΔA) (x s) + matMulVec B (u s) + f s (x s) + w₁ s := by
    funext s; rw [add_matMulVec]; abel
  rw [isCtSol_iff] at hx ⊢
  refine ⟨hx.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq]; exact hx.2.1 t ht
  · rw [heq]; exact hx.2.2 t ht

/-- **Remark 4 (`paper.tex:686-687`, absorbed sector bound)**: if `‖f(t, x)‖ ≤ f₀ ‖x‖`, then
`‖f(t, x) + ΔA x‖ ≤ (f₀ + ‖ΔA‖) ‖x‖`. -/
theorem ctRemark4_perturbedDrift_sector {n : ℕ} (ΔA : Matrix (Fin n) (Fin n) ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {f₀ : ℝ}
    (hf : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ s : ℝ, 0 ≤ s → ‖f s (x s) + matMulVec ΔA (x s)‖ ≤ (f₀ + ‖ΔA‖) * ‖x s‖ := fun s hs ↦
  (norm_add_le _ _).trans ((add_le_add (hf s hs) (norm_matMulVec_le ΔA (x s))).trans_eq
    (by ring))

/-- **Remark 4 (`paper.tex:681-692`, almost fixed-time ISS under non-nilpotent drift
perturbation $\widetilde{A} = A + \Delta A$)**: designing the controller with nilpotent `A`
(`CtNominalAssump q A B₀`) and replacing `f₀` by `f₀ + ‖ΔA‖` in Assumption 2 yields the
Theorem 2 almost fixed-time ISS estimate even when `A + ΔA` is not nilpotent. -/
theorem ctRemark4_perturbedDrift_almostFixedTimeISS {n m q : ℕ}
    {A ΔA : Matrix (Fin n) (Fin n) ℝ} {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ}
    {h τ₀ f₀ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho A B₀ dB S h τ₀ q (f₀ + ‖ΔA‖) < 1)
    (hx : IsCtSol (A + ΔA) (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * ((q : ℝ) + 1) * h) *
        Real.exp (Real.log (ctRho A B₀ dB S h τ₀ q (f₀ + ‖ΔA‖)) *
          (t - 3 * ((q : ℝ) + 1) * h) / (3 * ((q : ℝ) + 1) * h)) +
        ctDeltaGain A B₀ dB S h τ₀ * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho A B₀ dB S h τ₀ q (f₀ + ‖ΔA‖)) ^ 2 :=
  ctPerturbed_almostFixedTimeISS hass hS hτ₀ hτh (add_nonneg hf₀ (norm_nonneg ΔA)) hρ
    (ctRemark4_perturbedDrift_isCtSol hx) hw₂_int hw₁_bdd hw₂_bdd
    (ctRemark4_perturbedDrift_sector ΔA hf_bound)

/-- **Remark 5 (`paper.tex:743-746`, zero-delay vanishing of `Δ((3l+3)h)`)**: when `τ₀ = 0`,
under Kalman controllability and `IsAdmissibleWeight`, `Δ((3l+3)h) = I_n - e^{-A·0} = 0`. -/
theorem ctRemark5_zeroDelay_delta_eq_zero {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ} (l : ℕ)
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) :
    ctDelta A B₀ S h 0 l (((3 * l + 3 : ℕ) : ℝ) * h) = 0 := by
  rw [ctDelta_def, show ((3 * l + 3 : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h by push_cast; ring,
    ctDeltaBlock_three_mul 0 hctrl hS, neg_zero, zero_smul, NormedSpace.exp_zero, sub_self]

/-- **Remark 5 (`paper.tex:752-754`, cycle-boundary constancy of `Θ`)**:
`Θ((3l+3)h) = Θ_blk(3h)` is independent of the cycle index `l`. -/
theorem ctRemark5_zeroDelay_theta_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (l : ℕ) :
    ctTheta A B₀ dB S h 0 l (((3 * l + 3 : ℕ) : ℝ) * h) =
      ctThetaBlock A B₀ dB S h 0 (3 * h) := by
  rw [ctTheta_def, show ((3 * l + 3 : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h by push_cast; ring]

/-- **Remark 5 (`paper.tex:743-754`, zero-delay cycle-boundary identity)**: when `τ₀ = 0`,
`Δ((3l+3)h) = 0`, so `F = Θ_* = Θ((3l+3)h)` and
`x(3hl) = Θ_*^l x(0) + ∑_{i=0}^{l-1} Θ_*^{l-1-i} e^{3Ah} Π_w(3h(i+1))`. -/
theorem ctRemark5_zeroDelay_period_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst 0 x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    let Θ_star := ctThetaBlock A B₀ dB S h 0 (3 * h)
    x (3 * (l : ℝ) * h) =
      matMulVec (Θ_star ^ l) (x 0) +
      ∑ i ∈ Finset.range l,
        matMulVec (Θ_star ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
          (ctPiW A B₀ (B₀ + dB) S h 0 i (fun s ↦ f s (x s) + w₁ s) w₂
            (((3 * (i + 1) : ℕ) : ℝ) * h)) := by
  have hF_eq : ctF A B₀ dB S h 0 = ctThetaBlock A B₀ dB S h 0 (3 * h) := by
    rw [ctF_def, neg_zero, zero_smul, NormedSpace.exp_zero, sub_self, Matrix.mul_zero, zero_add]
  have hp := ctSol_period_pow_eq l hctrl hS le_rfl hS.pos_h.le hx hw₂_int
  rw [← hF_eq]; simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hp

/-- **Remark 5 (`paper.tex:743-764`, zero-delay cycle-boundary bound)**: when `τ₀ = 0`, `f = 0`,
and `‖Θ(3h)‖ ≤ θ_bar < 1`, the period-epoch state satisfies
`‖x(3hl)‖ ≤ θ_bar^l ‖x(0)‖ + ((1 - θ_bar^l)/(1 - θ_bar))`
`* e^{3|A|h}(α₁ |w₁|_{[0,3hl]} + α₂ |w₂|_{[0,3hl]})`. -/
theorem ctRemark5_zeroDelay_period_bound {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h θ_bar : ℝ} (l : ℕ)
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hθ_lt : θ_bar < 1)
    (hθ : ‖ctThetaBlock A B₀ dB S h 0 (3 * h)‖ ≤ θ_bar)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst 0 x w₂)) (fun _ _ ↦ 0) w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂) :
    ‖x (3 * (l : ℝ) * h)‖ ≤
      θ_bar ^ l * ‖x 0‖ +
      (1 - θ_bar ^ l) / (1 - θ_bar) * Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h 0 * intervalSupNorm w₁ 0 (3 * (l : ℝ) * h) +
          ctAlpha2 A B₀ (B₀ + dB) S h * intervalSupNorm w₂ 0 (3 * (l : ℝ) * h)) := by
  have hh := hS.pos_h
  have hF_eq : ctF A B₀ dB S h 0 = ctThetaBlock A B₀ dB S h 0 (3 * h) := by
    rw [ctF_def, neg_zero, zero_smul, NormedSpace.exp_zero, sub_self, Matrix.mul_zero, zero_add]
  have hw₁_nn : 0 ≤ intervalSupNorm w₁ 0 (3 * (l : ℝ) * h) := intervalSupNorm_nonneg _ _ _
  have hw₂_nn : 0 ≤ intervalSupNorm w₂ 0 (3 * (l : ℝ) * h) := intervalSupNorm_nonneg _ _ _
  have hcast : ((3 * l : ℕ) : ℝ) * h = 3 * (l : ℝ) * h := by push_cast; ring
  have hp := norm_ctSol_period_le l hctrl hS le_rfl hh.le hx hw₂_int hw₁_nn hw₂_nn
    (fun s hs ↦ by
      rw [zero_add]; rw [hcast] at hs
      exact hw₁_bdd.norm_le_intervalSupNorm le_rfl hs)
    (fun s hs ↦ by
      rw [hcast] at hs
      exact hw₂_bdd.norm_le_intervalSupNorm le_rfl hs)
  rw [hcast] at hp
  have hsum : ∑ j ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ j‖ ≤
      (1 - θ_bar ^ l) / (1 - θ_bar) :=
    (Finset.sum_le_sum fun j _ ↦ (norm_pow_le_pow_norm _ j).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hF_eq ▸ hθ) j)).trans_eq (by
        rw [geom_sum_eq (ne_of_lt hθ_lt) l, ← neg_div_neg_eq, neg_sub, neg_sub])
  have hpow : ‖ctF A B₀ dB S h 0 ^ l‖ ≤ θ_bar ^ l :=
    (norm_pow_le_pow_norm _ l).trans (pow_le_pow_left₀ (norm_nonneg _) (hF_eq ▸ hθ) l)
  have hnonneg : 0 ≤ ctAlpha1 A B₀ (B₀ + dB) S h 0 * intervalSupNorm w₁ 0 (3 * (l : ℝ) * h) +
      ctAlpha2 A B₀ (B₀ + dB) S h * intervalSupNorm w₂ 0 (3 * (l : ℝ) * h) :=
    add_nonneg (mul_nonneg (ctAlpha1_nonneg A B₀ (B₀ + dB) S hh.le hh.le) hw₁_nn)
      (mul_nonneg (ctAlpha2_nonneg A B₀ (B₀ + dB) S hh.le) hw₂_nn)
  exact hp.trans (add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le) hnonneg))

/-- **Remark 5 (constant-bound corollary)**: specialization of `ctRemark5_zeroDelay_period_bound`
to globally bounded disturbances `‖w₁ s‖ ≤ w₁Max`, `‖w₂ s‖ ≤ w₂Max`. -/
theorem ctRemark5_zeroDelay_period_bound_of_const_bounds {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ}
    {h w₁Max w₂Max θ_bar : ℝ} (l : ℕ) {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hθ_lt : θ_bar < 1) (hθ : ‖ctThetaBlock A B₀ dB S h 0 (3 * h)‖ ≤ θ_bar)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst 0 x w₂)) (fun _ _ ↦ 0) w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bound : ∀ s : ℝ, 0 ≤ s → ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max) :
    ‖x (3 * (l : ℝ) * h)‖ ≤
      θ_bar ^ l * ‖x 0‖ +
      (1 - θ_bar ^ l) / (1 - θ_bar) * Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h 0 * w₁Max + ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by
  have hh := hS.pos_h
  have h0l : 0 ≤ 3 * (l : ℝ) * h := by positivity
  have h1 := ctRemark5_zeroDelay_period_bound l hctrl hS hθ_lt hθ hx hw₂_int
    (IsLocallyBoundedOnIci.of_bdd hw₁_bound) (IsLocallyBoundedOnIci.of_bdd hw₂_bound)
  have hsup1 : intervalSupNorm w₁ 0 (3 * (l : ℝ) * h) ≤ w₁Max :=
    intervalSupNorm_le h0l fun s hs ↦ hw₁_bound s hs.1
  have hsup2 : intervalSupNorm w₂ 0 (3 * (l : ℝ) * h) ≤ w₂Max :=
    intervalSupNorm_le h0l fun s hs ↦ hw₂_bound s hs.1
  have hfrac_nn : 0 ≤ (1 - θ_bar ^ l) / (1 - θ_bar) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ((norm_nonneg _).trans hθ) hθ_lt.le))
      (sub_pos.mpr hθ_lt).le
  have hα1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh.le hh.le
  have hα2 := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh.le
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hsup1 hα1) (mul_le_mul_of_nonneg_left hsup2 hα2))
    (mul_nonneg hfrac_nn (Real.exp_pos _).le)))

private lemma isCtSol_comp_add_left {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u u' : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hx : IsCtSol A B u f w₁ x) (hu : ∀ s : ℝ, 0 < s → u' s = u (T₀ + s)) :
    IsCtSol A B u' (fun r v ↦ f (T₀ + r) v) (fun r ↦ w₁ (T₀ + r)) (fun r ↦ x (T₀ + r)) := by
  rw [isCtSol_iff]
  refine ⟨hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs ↦ by change 0 ≤ T₀ + s; linarith [show 0 ≤ s from hs]),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcomp : IntervalIntegrable
        (fun s ↦ matMulVec A (x (T₀ + s)) + matMulVec B (u (T₀ + s)) +
          f (T₀ + s) (x (T₀ + s)) + w₁ (T₀ + s)) volume 0 t := by
      simpa only [sub_self, add_sub_cancel_left] using
        (hx.intervalIntegrable_on hT₀ (add_nonneg hT₀ ht)).comp_add_left T₀
    refine hcomp.congr_ae ?_
    rw [Set.uIoc_of_le ht]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      change matMulVec A (x (T₀ + s)) + matMulVec B (u (T₀ + s)) +
        f (T₀ + s) (x (T₀ + s)) + w₁ (T₀ + s) =
        matMulVec A (x (T₀ + s)) + matMulVec B (u' s) +
        f (T₀ + s) (x (T₀ + s)) + w₁ (T₀ + s)
      rw [hu s hs.1]
  · have hsub := hx.integral_eq_sub hT₀ (add_nonneg hT₀ ht)
    have hshift := intervalIntegral.integral_comp_add_left (fun r ↦ matMulVec A (x r) +
      matMulVec B (u r) + f r (x r) + w₁ r) T₀ (a := 0) (b := t)
    rw [add_zero] at hshift ⊢
    have hcongr : (∫ s in (0 : ℝ)..t, (matMulVec A (x (T₀ + s)) +
        matMulVec B (u' s) + f (T₀ + s) (x (T₀ + s)) + w₁ (T₀ + s))) =
        ∫ s in (0 : ℝ)..t, (matMulVec A (x (T₀ + s)) +
          matMulVec B (u (T₀ + s)) + f (T₀ + s) (x (T₀ + s)) + w₁ (T₀ + s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht]
      exact Filter.Eventually.of_forall fun s hs ↦ by rw [hu s hs.1]
    rw [hcongr, hshift, ← hsub]

/-- **Remark 6 (`paper.tex:829-843`, time-axis shift equivalence for unknown constant input
delay `τ₁`)**: if `x` solves the closed-loop system with delayed input `u(t - τ₁)` (`0 ≤ τ₁`),
then `z(s) = x(s + τ₁)` solves the closed-loop system with total measurement delay `τ₀ + τ₁`. -/
theorem ctRemark6_inputDelay_shift {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ B : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ τ₁ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₁ : 0 ≤ τ₁)
    (hx : IsCtSol A B (fun t ↦ ctControl A B₀ S h (ctMeasConst τ₀ x w₂) (t - τ₁)) f w₁ x) :
    IsCtSol A B (ctControl A B₀ S h (ctMeasConst (τ₀ + τ₁) (fun s ↦ x (s + τ₁)) w₂))
      (fun s v ↦ f (s + τ₁) v) (fun s ↦ w₁ (s + τ₁)) (fun s ↦ x (s + τ₁)) := by
  rw [show (fun s ↦ x (s + τ₁)) = fun s ↦ x (τ₁ + s) from funext fun s ↦ congrArg x (add_comm s τ₁),
    show (fun s v ↦ f (s + τ₁) v) = fun s v ↦ f (τ₁ + s) v from
      funext fun s ↦ funext fun v ↦ by rw [add_comm s τ₁],
    show (fun s ↦ w₁ (s + τ₁)) = fun s ↦ w₁ (τ₁ + s) from
      funext fun s ↦ congrArg w₁ (add_comm s τ₁)]
  refine isCtSol_comp_add_left hτ₁ hx fun s _ ↦ ?_
  rw [add_sub_cancel_left, ctControl_def, ctControl_def]
  rcases le_or_gt (s - h) 0 with hsh | hhs
  · rw [ctMeasConst_of_nonpos hsh, ctMeasConst_of_nonpos hsh]
  · rw [ctMeasConst_of_pos hhs, ctMeasConst_of_pos hhs]
    refine congrArg
      (fun v ↦ -(S s * ctSwitch h s) • matMulVec (ctGain A B₀ S h s) v) ?_
    rw [show τ₁ + (s - h - (τ₀ + τ₁)) = s - h - τ₀ by ring]

/-- **Remark 6 (`paper.tex:829-843`, almost fixed-time ISS under unknown constant input delay
`τ₁ ≤ τM1`)**: when `0 ≤ τ₀ ≤ τM`, `0 ≤ τ₁ ≤ τM1`, `τM + τM1 ≤ h`, and
`ctRho A B₀ dB S h (τ₀ + τ₁) q f₀ < 1`, replacing `3(q+1)h` by `3(q+1)h + τM1` in `(\ref{ni_A_1})`
yields the almost fixed-time ISS estimate for all `t ≥ 3(q+1)h + τM1`. -/
theorem ctRemark6_inputDelay_iss {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ τ₁ τM τM1 f₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτM1 : 0 ≤ τM1) (hτ₀ : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τM)
    (hτ₁ : 0 ≤ τ₁) (hτ₁_le : τ₁ ≤ τM1) (hh : τM + τM1 ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho A B₀ dB S h (τ₀ + τ₁) q f₀ < 1)
    (hx : IsCtSol A (B₀ + dB)
      (fun t ↦ ctControl A B₀ S h (ctMeasConst τ₀ x w₂) (t - τ₁)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h + τM1 ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * ((q : ℝ) + 1) * h + τM1) *
        Real.exp (Real.log (ctRho A B₀ dB S h (τ₀ + τ₁) q f₀) *
          (t - (3 * ((q : ℝ) + 1) * h + τM1)) / (3 * ((q : ℝ) + 1) * h + τM1)) +
        ctDeltaGain A B₀ dB S h (τ₀ + τ₁) * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho A B₀ dB S h (τ₀ + τ₁) q f₀) ^ 2 := by
  intro t ht
  have hh_pos : 0 < h := hS.pos_h
  have hτ_sum : τ₀ + τ₁ ≤ h := (add_le_add hτ₀_le hτ₁_le).trans hh
  have hmain := ctPerturbed_almostFixedTimeISS hass hS (add_nonneg hτ₀ hτ₁) hτ_sum hf₀ hρ
    (ctRemark6_inputDelay_shift hτ₁ hx) hw₂_int
    (by simpa only [add_comm _ τ₁] using hw₁_bdd.comp_add_left hτ₁) hw₂_bdd
    (fun s hs ↦ hf_bound (s + τ₁) (by linarith)) (t - τ₁) (by linarith)
  rw [sub_add_cancel] at hmain
  set W : ℝ := 3 * ((q : ℝ) + 1) * h
  have hW_pos : 0 < W := by positivity
  have hsup_x : intervalSupNorm (fun s ↦ x (s + τ₁)) 0 W ≤ intervalSupNorm x 0 (W + τM1) := by
    rw [show (fun s ↦ x (s + τ₁)) = fun s ↦ x (τ₁ + s) from
        funext fun s ↦ congrArg x (add_comm s τ₁),
      intervalSupNorm_comp_add_left]
    exact intervalSupNorm_mono (by linarith)
      (Set.Icc_subset_Icc (by linarith) (by linarith))
      (hx.continuousOn.mono Set.Icc_subset_Ici_self)
  have hratio : (t - (W + τM1)) / (W + τM1) ≤ (t - τ₁ - W) / W :=
    (div_le_div_of_nonneg_left (sub_nonneg.mpr ht) hW_pos (by linarith : W ≤ W + τM1)).trans
      (div_le_div_of_nonneg_right (by linarith : t - (W + τM1) ≤ t - τ₁ - W) hW_pos.le)
  have hρ_nn := ctRho_nonneg A B₀ dB S q hh_pos.le hτ_sum hf₀
  have hexp_le :
      Real.exp (Real.log (ctRho A B₀ dB S h (τ₀ + τ₁) q f₀) * (t - τ₁ - W) / W) ≤
      Real.exp (Real.log (ctRho A B₀ dB S h (τ₀ + τ₁) q f₀) * (t - (W + τM1)) / (W + τM1)) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hratio (Real.log_nonpos hρ_nn hρ.le))
  have hw₁_mono : intervalSupNorm (fun s ↦ w₁ (s + τ₁)) 0 (t - τ₁) ≤ intervalSupNorm w₁ 0 t := by
    rw [show (fun s ↦ w₁ (s + τ₁)) = fun s ↦ w₁ (τ₁ + s) from
        funext fun s ↦ congrArg w₁ (add_comm s τ₁),
      intervalSupNorm_comp_add_left, add_zero, add_sub_cancel]
    exact hw₁_bdd.intervalSupNorm_mono (by linarith) le_rfl (Set.Icc_subset_Icc hτ₁ le_rfl)
  have hw₂_mono : intervalSupNorm w₂ 0 (t - τ₁) ≤ intervalSupNorm w₂ 0 t :=
    hw₂_bdd.intervalSupNorm_mono (by linarith) le_rfl (Set.Icc_subset_Icc le_rfl (by linarith))
  have hδ := ctDeltaGain_nonneg A B₀ dB S hh_pos.le hτ_sum
  have hden : 0 ≤ (1 - ctRho A B₀ dB S h (τ₀ + τ₁) q f₀) ^ 2 := sq_nonneg _
  exact hmain.trans (add_le_add
    (mul_le_mul hsup_x hexp_le (Real.exp_pos _).le (intervalSupNorm_nonneg x 0 (W + τM1)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hw₁_mono hw₂_mono) hδ)
      hden))

/-- **Remark 6 (unperturbed constant input delay specialization)**: when `dB = 0` and `f₀ = 0`,
`‖x(t)‖ ≤ δ(|w₁|_{[t - (3(q+1)h + τM1), t]} + |w₂|_{[t - (3(q+1)h + τM1), t]})` for all
`t ≥ 3(q+1)h + τM1`. -/
theorem ctRemark6_inputDelay_unperturbed_fixedTimeISS {n m q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ}
    {h τ₀ τ₁ τM τM1 : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτM1 : 0 ≤ τM1) (hτ₀ : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τM)
    (hτ₁ : 0 ≤ τ₁) (hτ₁_le : τ₁ ≤ τM1) (hh : τM + τM1 ≤ h)
    (hx : IsCtSol A B₀
      (fun t ↦ ctControl A B₀ S h (ctMeasConst τ₀ x w₂) (t - τ₁)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h + τM1 ≤ t →
      ‖x t‖ ≤ ctDeltaGain A B₀ 0 S h (τ₀ + τ₁) *
        (intervalSupNorm w₁ (t - (3 * ((q : ℝ) + 1) * h + τM1)) t +
          intervalSupNorm w₂ (t - (3 * ((q : ℝ) + 1) * h + τM1)) t) := by
  intro t ht
  have hh_pos : 0 < h := hS.pos_h
  have hτ_sum : τ₀ + τ₁ ≤ h := (add_le_add hτ₀_le hτ₁_le).trans hh
  have hmain := ctPerturbed_unperturbed_fixedTimeISS hass hS (add_nonneg hτ₀ hτ₁) hτ_sum
    (ctRemark6_inputDelay_shift hτ₁ hx) hw₂_int
    (by simpa only [add_comm _ τ₁] using hw₁_bdd.comp_add_left hτ₁) hw₂_bdd
    (fun s hs ↦ hf_bound (s + τ₁) (by linarith)) (t - τ₁) (by linarith)
  rw [sub_add_cancel] at hmain
  set W : ℝ := 3 * ((q : ℝ) + 1) * h
  have hW_nn : 0 ≤ W := by positivity
  have hwin_nn : 0 ≤ t - (W + τM1) := sub_nonneg.mpr ht
  have hw₁_mono : intervalSupNorm (fun s ↦ w₁ (s + τ₁)) (t - τ₁ - W) (t - τ₁) ≤
      intervalSupNorm w₁ (t - (W + τM1)) t := by
    rw [show (fun s ↦ w₁ (s + τ₁)) = fun s ↦ w₁ (τ₁ + s) from
        funext fun s ↦ congrArg w₁ (add_comm s τ₁),
      intervalSupNorm_comp_add_left,
      show τ₁ + (t - τ₁ - W) = t - W by ring, add_sub_cancel]
    exact hw₁_bdd.intervalSupNorm_mono (by linarith) hwin_nn
      (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hw₂_mono : intervalSupNorm w₂ (t - τ₁ - W) (t - τ₁) ≤
      intervalSupNorm w₂ (t - (W + τM1)) t :=
    hw₂_bdd.intervalSupNorm_mono (by linarith) hwin_nn
      (Set.Icc_subset_Icc (by linarith) (by linarith))
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hw₁_mono hw₂_mono)
    (ctDeltaGain_nonneg A B₀ 0 S hh_pos.le hτ_sum))

end Theorem2AndRemarks

end Papers.arxiv_2607_24595
