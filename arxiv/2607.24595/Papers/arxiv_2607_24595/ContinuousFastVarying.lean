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

public import Papers.arxiv_2607_24595.ContinuousCompensatedDelay

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Fast-Varying Delays: Proposition 1 (Unknown Delay, `A = 0`)

Formalization of Section 2.3 Proposition 1 (`\label{corl1}`, `arXiv:2607.24595v3`,
`paper.tex:844-885`): unknown measurable delay `0 ≤ τ(t) ≤ τM ≤ h` for the scalar single
integrator (`A = 0`, `n = 1`, `m = 1`), in `EuclideanSpace ℝ (Fin 1)` and `ℝ → ℝ`, building on
the delay-compensated Remark 7 theory in `ContinuousCompensatedDelay` and
`ContinuousCompensatedTraj`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section PropositionOne

/-- **Subsection 2.3 (single-integrator controllability)**: `(0, B₀)` on `ℝ¹` is Kalman
controllable iff `B₀ ≠ 0`. -/
theorem isControllable_zero_finOne_iff {m : ℕ} (B₀ : Matrix (Fin 1) (Fin m) ℝ) :
    Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ ↔ B₀ ≠ 0 := by
  constructor
  · intro hctrl hzero; subst hzero
    have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Matrix.reachableSubmodule
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin m) ℝ) :=
      (Matrix.isControllable_iff.mp hctrl) ▸ Submodule.mem_top
    have hle : Matrix.reachableSubmodule (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin m) ℝ) ≤ ⊥ := by
      rw [Matrix.reachableSubmodule_def, iSup_le_iff]; rintro k y ⟨v, rfl⟩; simp
    simpa using congr_fun ((Submodule.mem_bot ℝ).mp (hle hmem)) 0
  · intro hne
    have hex : ∃ j : Fin m, B₀ 0 j ≠ 0 := by
      by_contra h; apply hne; ext i j; rw [Fin.eq_zero i]; by_contra hij; exact h ⟨j, hij⟩
    obtain ⟨j, hj⟩ := hex; rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro y
    have heq : ((0 : Matrix (Fin 1) (Fin 1) ℝ) ^ 0 * B₀) *ᵥ Pi.single j (y 0 / B₀ 0 j) = y := by
      ext i; rw [Fin.eq_zero i, pow_zero, Matrix.one_mul, Matrix.mulVec, dotProduct]
      simp [Pi.single_apply, mul_comm (B₀ 0 j), div_mul_cancel₀ _ hj]
    rw [← heq]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _

/-- **Subsection 2.3 (Assumption 1)**: `CtNominalAssump q 0 B₀` on `ℝ¹` holds iff `q = 1` and
`B₀ ≠ 0`. -/
theorem ctNominalAssump_zero_finOne_iff {m : ℕ} (q : ℕ) (B₀ : Matrix (Fin 1) (Fin m) ℝ) :
    CtNominalAssump q (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ ↔ q = 1 ∧ B₀ ≠ 0 := by
  rw [ctNominalAssump_iff, isControllable_zero_finOne_iff]; constructor
  · rintro ⟨hB₀, _, hq0_pow, _⟩; refine ⟨?_, hB₀⟩; by_contra hne
    have hq0 : q = 0 := by omega
    subst hq0; simpa using congr_fun (congr_fun hq0_pow 0) 0
  · rintro ⟨rfl, hB₀⟩; refine ⟨hB₀, le_rfl, pow_one _, fun h0 ↦ ?_⟩
    simpa using congr_fun (congr_fun h0 0) 0

/-- **Proposition 1 (`\label{corl1}`, `paper.tex:876-883`, `A = 0` delay block)**: `Δ(3h) = 0`
when `A = 0` and `(0, B₀)` is controllable. -/
theorem ctDeltaBlock_zero_matrix {n m : ℕ} {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ}
    (τ₀ : ℝ) (hctrl : Matrix.IsControllable (0 : Matrix (Fin n) (Fin n) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) :
    ctDeltaBlock (0 : Matrix (Fin n) (Fin n) ℝ) B₀ S h τ₀ (3 * h) = 0 := by
  rw [ctDeltaBlock_three_mul τ₀ hctrl hS, smul_zero, NormedSpace.exp_zero, sub_self]

/-- **Proposition 1 (`\label{corl1}`, `paper.tex:844-885`, almost fixed-time ISS `(ni_A_1)`)**:
for the scalar single integrator (`A = 0`, `n = 1`, `m = 1`), unknown measurable delay
`0 ≤ τ(t) ≤ τM ≤ h`, and `ctRho 0 B₀ dB S h 0 1 f₀ < 1`, `(ni_A_1)` holds for `t ≥ 6 * h`. -/
theorem ctScalarFastVarying_almostFixedTimeISS
    {B₀ dB : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM f₀ : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀ < 1)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (B₀ + dB)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 6 * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (6 * h) * Real.exp (Real.log
          (ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀) * (t - 6 * h) / (6 * h)) +
        ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 *
            (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀) ^ 2 := by
  simpa only [Nat.cast_one, show (3 : ℝ) * (1 + 1) * h = 6 * h by ring,
    ctCompDeltaGain_eq_ctDeltaGain_of_zero_matrix] using
    ctRemark7_knownFastVaryingDelay_almostFixedTimeISS (q := 1) le_rfl hctrl hS hτ_meas
      hτ_range hh hf₀ hρ (by simpa only [ctControlCompensated_zero] using hx) hw₂_int hw₁_bdd
      hw₂_bdd hf_bound

/-- **Proposition 1 (sharper `3h`-horizon almost fixed-time ISS)**: under the hypotheses of
`ctScalarFastVarying_almostFixedTimeISS`, the exponential ISS bound holds for `t ≥ 3 * h`. -/
theorem ctScalarFastVarying_almostFixedTimeISS_three_mul
    {B₀ dB : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM f₀ : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀ < 1)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (B₀ + dB)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 3 * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * h) * Real.exp (Real.log
          (ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀) * (t - 3 * h) / (3 * h)) +
        ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 *
            (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀) ^ 2 := by
  simpa only [ctCompDeltaGain_eq_ctDeltaGain_of_zero_matrix] using
    ctRemark7_knownFastVaryingDelay_almostFixedTimeISS_three_mul le_rfl hctrl hS hτ_meas
      hτ_range hh hf₀ hρ (by simpa only [ctControlCompensated_zero] using hx) hw₂_int hw₁_bdd
      hw₂_bdd hf_bound

/-- **Proposition 1 (constant-bound corollary)**: uniform global bounds `w₁Max`, `w₂Max`. -/
theorem ctScalarFastVarying_almostFixedTimeISS_of_const_bounds
    {B₀ dB : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM f₀ w₁Max w₂Max : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀ < 1)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (B₀ + dB)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖)
    (hw₁_bound : ∀ s : ℝ, 0 ≤ s → ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max) :
    ∀ t : ℝ, 3 * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * h) * Real.exp (Real.log
          (ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀) * (t - 3 * h) / (3 * h)) +
        ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 * (w₁Max + w₂Max) /
          (1 - ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S h 0 1 f₀) ^ 2 := by
  intro t ht; have hh_pos := hS.pos_h; have ht0 : 0 ≤ t := le_trans (by positivity) ht
  exact (ctScalarFastVarying_almostFixedTimeISS_three_mul hctrl hS hτ_meas hτ_range hh hf₀ hρ
    hx hw₂_int (IsLocallyBoundedOnIci.of_bdd hw₁_bound) (IsLocallyBoundedOnIci.of_bdd hw₂_bound)
    hf_bound t ht).trans (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (intervalSupNorm_le ht0 fun s hs ↦ hw₁_bound s hs.1)
      (intervalSupNorm_le ht0 fun s hs ↦ hw₂_bound s hs.1))
    (ctDeltaGain_nonneg (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ dB S hh_pos.le hh_pos.le))
    (sq_pos_of_pos (sub_pos.mpr hρ)).le))

/-- **Proposition 1 (unperturbed fixed-time ISS on `[t - 6h, t]`, `dB = 0`, `f₀ = 0`)**. -/
theorem ctScalarFastVarying_unperturbed_fixedTimeISS
    {B₀ : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (B₀ + 0)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) :
    ∀ t : ℝ, 6 * h ≤ t → ‖x t‖ ≤ ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ 0 S h 0 *
      (intervalSupNorm w₁ (t - 6 * h) t + intervalSupNorm w₂ (t - 6 * h) t) := by
  simpa only [ctCompDeltaGain_eq_ctDeltaGain_of_zero_matrix] using
    ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS le_rfl hctrl hS hτ_meas hτ_range hh
      (by simpa only [ctControlCompensated_zero] using hx) hw₂_int hw₁_bdd hw₂_bdd hf_bound

/-- **Proposition 1 (unperturbed `3h`-horizon fixed-time ISS, `dB = 0`, `f₀ = 0`)**. -/
theorem ctScalarFastVarying_unperturbed_fixedTimeISS_three_mul
    {B₀ : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (B₀ + 0)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) :
    ∀ t : ℝ, 3 * h ≤ t → ‖x t‖ ≤ ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ 0 S h 0 *
      (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) := by
  simpa only [ctCompDeltaGain_eq_ctDeltaGain_of_zero_matrix] using
    ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS_three_mul le_rfl hctrl hS hτ_meas
      hτ_range hh (by simpa only [ctControlCompensated_zero] using hx) hw₂_int hw₁_bdd hw₂_bdd
      hf_bound

/-- **Proposition 1 (unperturbed constant-bound corollary)**. -/
theorem ctScalarFastVarying_unperturbed_fixedTimeISS_of_const_bounds
    {B₀ : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM w₁Max w₂Max : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (B₀ + 0)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖)
    (hw₁_bound : ∀ s : ℝ, 0 ≤ s → ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max) : ∀ t : ℝ, 3 * h ≤ t →
      ‖x t‖ ≤ ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ 0 S h 0 * (w₁Max + w₂Max) := by
  intro t ht; have hh_pos := hS.pos_h; have ht0 : 0 ≤ t := le_trans (by positivity) ht
  exact (ctScalarFastVarying_unperturbed_fixedTimeISS_three_mul hctrl hS hτ_meas hτ_range hh
    hx hw₂_int (IsLocallyBoundedOnIci.of_bdd hw₁_bound) (IsLocallyBoundedOnIci.of_bdd hw₂_bound)
    hf_bound t ht).trans (mul_le_mul_of_nonneg_left (add_le_add (intervalSupNorm_le ht0 fun s hs ↦
      hw₁_bound s hs.1) (intervalSupNorm_le ht0 fun s hs ↦ hw₂_bound s hs.1))
    (ctDeltaGain_nonneg (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ 0 S hh_pos.le hh_pos.le))

/-- **Proposition 1 (`IsCtFixedTimeISS` under Definition 2)**: unperturbed scalar single
integrator (`A = 0`, `n = 1`, `dB = 0`, `f = 0`) with `T₁ = T₂ = 6h`. -/
theorem ctScalarFastVarying_unperturbed_isCtFixedTimeISS
    {B₀ : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) :
    IsCtFixedTimeISS
      (D := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (E := EuclideanSpace ℝ (Fin 1))
      (fun _ ↦ True)
      (fun δ ↦ IsLocallyBoundedOnIci δ ∧ ∀ s : ℝ, 0 ≤ s → IntervalIntegrable δ volume 0 s)
      (fun _ δ x ↦ IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀
        (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x (fun s ↦ (δ s).2)))
        0 (fun s ↦ (δ s).1) x) := by
  simpa only [ctControlCompensated_zero] using
    ctRemark7_knownFastVaryingDelay_unperturbed_isCtFixedTimeISS (n := 1) le_rfl hctrl hS hτ_meas
      hτ_range hh

/-- **Proposition 1 (noise-free fixed-time stabilization)**: `x(t) = 0` and `u(t) = 0` for
`t ≥ 3 * h` when `dB = 0`, `f = 0`, `w₁ = 0`, `w₂ = 0`. -/
theorem ctScalarFastVarying_noise_free
    {B₀ : Matrix (Fin 1) (Fin 1) ℝ} {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hctrl : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x 0)) 0 0 x) :
    ∀ t : ℝ, 3 * h ≤ t →
      x t = 0 ∧ ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) B₀ S h (ctMeasVarying τ x 0) t = 0 := by
  simpa only [ctControlCompensated_zero] using
    ctRemark7_knownFastVaryingDelay_noise_free le_rfl hctrl hS hτ_meas hτ_range hh
      (by simpa only [ctControlCompensated_zero] using hx)

private noncomputable abbrev finOneVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
private abbrev finOneMat (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ c)
private lemma finOneVec_ofLp (v : EuclideanSpace ℝ (Fin 1)) : finOneVec (v.ofLp 0) = v := by
  ext i; rw [Fin.eq_zero i]
private lemma finOneMat_mul (a b : ℝ) : finOneMat a * finOneMat b = finOneMat (a * b) := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
private lemma finOneMat_transpose (a : ℝ) : (finOneMat a)ᵀ = finOneMat a := by
  ext i j; fin_cases i; fin_cases j; rfl
private lemma finOneMat_smul (c a : ℝ) : c • finOneMat a = finOneMat (c * a) := by
  ext i j; fin_cases i; fin_cases j; rfl
private lemma finOneMat_inv (a : ℝ) : (finOneMat a)⁻¹ = finOneMat a⁻¹ := by
  ext i j; fin_cases i; fin_cases j; rw [Matrix.inv_def, Matrix.det_fin_one,
    Matrix.adjugate_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Ring.inverse_eq_inv']; rfl
private lemma matMulVec_finOneMat (a r : ℝ) :
    matMulVec (finOneMat a) (finOneVec r) = finOneVec (a * r) := by
  ext i; fin_cases i; simp [matMulVec_def, Matrix.mulVec, dotProduct]

private noncomputable def finOneEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ({ toFun := finOneVec, invFun := fun v ↦ v.ofLp 0, left_inv := fun _ ↦ rfl,
     right_inv := finOneVec_ofLp, map_add' := fun _ _ ↦ by ext i; fin_cases i; simp,
     map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp } :
    ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearEquiv
private noncomputable def finOneMatEquiv : ℝ ≃L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
  ({ toFun := finOneMat, invFun := fun M ↦ M 0 0, left_inv := fun _ ↦ rfl,
     right_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl,
     map_add' := fun _ _ ↦ by ext i j; fin_cases i; fin_cases j; rfl,
     map_smul' := fun _ _ ↦ by ext i j; fin_cases i; fin_cases j; rfl } :
    ℝ ≃ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ).toContinuousLinearEquiv
private lemma finOneMat_integral {f : ℝ → ℝ} {a b : ℝ} :
    (∫ s in a..b, finOneMat (f s)) = finOneMat (∫ s in a..b, f s) := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact finOneMatEquiv.toContinuousLinearMap.intervalIntegral_comp_comm hf
  · have hnf : ¬ IntervalIntegrable (fun s ↦ finOneMat (f s)) volume a b := fun h ↦ hf
      ⟨finOneMatEquiv.symm.toContinuousLinearMap.integrable_comp h.1,
       finOneMatEquiv.symm.toContinuousLinearMap.integrable_comp h.2⟩
    rw [intervalIntegral.integral_undef hnf, intervalIntegral.integral_undef hf]; ext; rfl

/-- Scalar act-and-wait controller (`paper.tex:850-868`) for `A = 0`, `n = 1`, `m = 1`. -/
noncomputable def ctScalarControl (B₀ : ℝ) (S : ℝ → ℝ) (h : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(S t * ctSwitch h t) * (B₀ * (B₀ ^ 2 * ∫ s in (2 * h)..(3 * h), S s)⁻¹) * y (t - h)

/-- Defining equation for `ctScalarControl`. -/
theorem ctScalarControl_def (B₀ : ℝ) (S : ℝ → ℝ) (h : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    ctScalarControl B₀ S h y t =
      -(S t * ctSwitch h t) * (B₀ * (B₀ ^ 2 * ∫ s in (2 * h)..(3 * h), S s)⁻¹) * y (t - h) := by
  rfl

private lemma finOneVec_ctScalarControl (B₀ : ℝ) (S : ℝ → ℝ) (h : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    finOneVec (ctScalarControl B₀ S h y t) =
      ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) S h (fun s ↦ finOneVec (y s)) t := by
  have hgram : ctGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) S h =
      finOneMat (B₀ ^ 2 * ∫ s in (2 * h)..(3 * h), S s) := by
    rw [ctGramian_def, Matrix.weightedControllabilityGramian_def]
    simp_rw [Matrix.transpose_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
      finOneMat_transpose, finOneMat_mul, ← sq, finOneMat_smul, finOneMat_integral,
      intervalIntegral.integral_mul_const, mul_comm _ (B₀ ^ 2)]
  rw [ctControl_def, ctGain_def]; dsimp only; rw [ctGainBlock_def]
  simp_rw [Matrix.transpose_zero, smul_zero, NormedSpace.exp_zero, Matrix.mul_one]
  rw [hgram, finOneMat_transpose, finOneMat_inv, finOneMat_mul, matMulVec_finOneMat]
  ext i; fin_cases i; simp [ctScalarControl_def, mul_assoc]

/-- Equivalence between `ctScalarControl` and `(Fin 1)` matrix-vector `ctControl`. -/
theorem ctScalarControl_eq_ctControl (B₀ : ℝ) (S : ℝ → ℝ) (h : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    ctScalarControl B₀ S h y t =
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of (fun _ _ : Fin 1 ↦ B₀)) S h
        (fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ y s)) t).ofLp 0 :=
  congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (finOneVec_ctScalarControl B₀ S h y t)

private lemma intervalSupNorm_finOneVec (x : ℝ → ℝ) (a b : ℝ) :
    intervalSupNorm (fun s ↦ finOneVec (x s)) a b = intervalSupNorm x a b := by
  simp only [intervalSupNorm_def, norm_finOne_toLp, Real.norm_eq_abs]
private lemma isLocallyBoundedOnIci_finOneVec {w : ℝ → ℝ} (hw : IsLocallyBoundedOnIci w) :
    IsLocallyBoundedOnIci (fun s ↦ finOneVec (w s)) := by
  rw [isLocallyBoundedOnIci_iff] at hw ⊢; intro t ht; obtain ⟨M, hM⟩ := hw t ht
  exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [norm_finOne_toLp]; exact hM ⟨s, hs, rfl⟩⟩
private lemma intervalIntegrable_finOneVec_iff {w : ℝ → ℝ} {a b : ℝ} :
    IntervalIntegrable (fun s ↦ finOneVec (w s)) volume a b ↔ IntervalIntegrable w volume a b :=
  ⟨fun h ↦ ⟨finOneEquiv.symm.toContinuousLinearMap.integrable_comp h.1,
     finOneEquiv.symm.toContinuousLinearMap.integrable_comp h.2⟩,
   fun h ↦ ⟨finOneEquiv.toContinuousLinearMap.integrable_comp h.1,
     finOneEquiv.toContinuousLinearMap.integrable_comp h.2⟩⟩
private lemma isControllable_finOneMat_of_ne_zero {B₀ : ℝ} (hB₀ : B₀ ≠ 0) :
    Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) :=
  (isControllable_zero_finOne_iff _).mpr fun hz ↦ hB₀ (congr_fun (congr_fun hz 0) 0)

private lemma isCtSol_finOne_bridge {B₀ dB : ℝ} {S : ℝ → ℝ} {h : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {w₁ w₂ x : ℝ → ℝ} :
    IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀ + finOneMat dB)
        (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) S h
          (ctMeasVarying τ (fun s ↦ finOneVec (x s)) (fun s ↦ finOneVec (w₂ s))))
        (fun s v ↦ finOneVec (f s (v.ofLp 0))) (fun s ↦ finOneVec (w₁ s))
        (fun s ↦ finOneVec (x s)) ↔
      ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ (B₀ + dB) * ctScalarControl B₀ S h
          (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + f s (x s) + w₁ s) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, ((B₀ + dB) * ctScalarControl B₀ S h
          (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + f s (x s) + w₁ s)) := by
  let u := fun s ↦ ctScalarControl B₀ S h (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s
  have hcongr : (fun s ↦ finOneVec (u s)) = ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (finOneMat B₀) S h (ctMeasVarying τ (fun s ↦ finOneVec (x s))
        (fun s ↦ finOneVec (w₂ s))) := by
    rw [show ctMeasVarying τ (fun s ↦ finOneVec (x s)) (fun s ↦ finOneVec (w₂ s)) =
      fun s ↦ finOneVec (if s ≤ 0 then 0 else x (s - τ s) + w₂ s) from funext fun s ↦ by
        rw [ctMeasVarying_def]; split_ifs <;> (ext _; rfl)]
    exact funext (finOneVec_ctScalarControl B₀ S h _)
  have he_rhs : ∀ s : ℝ, matMulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneVec (x s)) +
      matMulVec (finOneMat B₀ + finOneMat dB) (finOneVec (u s)) +
      finOneVec (f s ((finOneVec (x s)).ofLp 0)) + finOneVec (w₁ s) =
      finOneVec ((B₀ + dB) * u s + f s (x s) + w₁ s) := fun s ↦ by
    rw [zero_matMulVec, zero_add, add_matMulVec, matMulVec_finOneMat, matMulVec_finOneMat]
    ext i; fin_cases i; simp [add_mul, add_assoc]
  rw [← hcongr, isCtSol_iff]; constructor
  · rintro ⟨hc, hi, he⟩
    refine ⟨finOneEquiv.symm.continuous.comp_continuousOn hc,
      fun t ht ↦ intervalIntegrable_finOneVec_iff.mp ((hi t ht).congr fun s _ ↦ he_rhs s),
      fun t ht ↦ ?_⟩
    have ht_eq := congr_arg finOneEquiv.symm (he t ht); rw [map_add] at ht_eq
    change x t = x 0 + finOneEquiv.symm.toContinuousLinearMap _ at ht_eq
    rwa [intervalIntegral.integral_congr fun s _ ↦ he_rhs s,
      ← finOneEquiv.symm.toContinuousLinearMap.intervalIntegral_comp_comm
        ((hi t ht).congr fun s _ ↦ he_rhs s)] at ht_eq
  · rintro ⟨hc, hi, he⟩
    refine ⟨finOneEquiv.continuous.comp_continuousOn hc,
      fun t ht ↦ (intervalIntegrable_finOneVec_iff.mpr (hi t ht)).congr fun s _ ↦ (he_rhs s).symm,
      fun t ht ↦ ?_⟩
    have ht_eq := congr_arg finOneEquiv (he t ht); rw [map_add] at ht_eq
    change finOneVec (x t) = finOneVec (x 0) + finOneEquiv.toContinuousLinearMap _ at ht_eq
    rw [← finOneEquiv.toContinuousLinearMap.intervalIntegral_comp_comm (hi t ht)] at ht_eq
    exact ht_eq.trans (congrArg _ (intervalIntegral.integral_congr fun s _ ↦ (he_rhs s).symm))

private lemma isCtSol_finOne_zero_bridge {B₀ : ℝ} {S : ℝ → ℝ} {h : ℝ} {τ : ℝ → ℝ}
    {w₁ w₂ x : ℝ → ℝ} :
    IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀)
        (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) S h
          (ctMeasVarying τ (fun s ↦ finOneVec (x s)) (fun s ↦ finOneVec (w₂ s))))
        0 (fun s ↦ finOneVec (w₁ s)) (fun s ↦ finOneVec (x s)) ↔
      ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ B₀ * ctScalarControl B₀ S h
          (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + w₁ s) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, (B₀ * ctScalarControl B₀ S h
          (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + w₁ s)) := by
  have h0f : (fun s (v : EuclideanSpace ℝ (Fin 1)) ↦ finOneVec ((0 : ℝ → ℝ → ℝ) s (v.ofLp 0))) =
      0 := by funext _ _; ext _; rfl
  have hbr := isCtSol_finOne_bridge (B₀ := B₀) (dB := 0) (S := S) (h := h) (τ := τ) (f := 0)
    (w₁ := w₁) (w₂ := w₂) (x := x)
  rw [← (by ext; rfl : (0 : Matrix (Fin 1) (Fin 1) ℝ) = finOneMat 0), add_zero, h0f] at hbr
  simpa only [add_zero, Pi.zero_apply] using hbr

/-- **Proposition 1 (`\label{corl1}`, `paper.tex:850-868`, native `ℝ → ℝ` specialization)**. -/
theorem ctScalarFastVarying_almostFixedTimeISS_real {B₀ dB : ℝ} {S : ℝ → ℝ} {h τM f₀ : ℝ}
    {τ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {w₁ w₂ x : ℝ → ℝ} (hB₀ : B₀ ≠ 0)
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ : Fin 1 ↦ B₀)
      (Matrix.of fun _ _ : Fin 1 ↦ dB) S h 0 1 f₀ < 1)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ (B₀ + dB) * ctScalarControl B₀ S h
      (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + f s (x s) + w₁ s) volume 0 t)
    (hx_eq : ∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, ((B₀ + dB) * ctScalarControl B₀ S h
      (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + f s (x s) + w₁ s))
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → |f s (x s)| ≤ f₀ * |x s|) : ∀ t : ℝ, 6 * h ≤ t →
      |x t| ≤ intervalSupNorm x 0 (6 * h) * Real.exp (Real.log (ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (Matrix.of fun _ _ : Fin 1 ↦ B₀) (Matrix.of fun _ _ : Fin 1 ↦ dB) S h 0 1 f₀) *
            (t - 6 * h) / (6 * h)) +
        ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (Matrix.of fun _ _ : Fin 1 ↦ B₀) (Matrix.of fun _ _ : Fin 1 ↦ dB) S h 0 *
            (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (Matrix.of fun _ _ : Fin 1 ↦ B₀) (Matrix.of fun _ _ : Fin 1 ↦ dB) S h 0 1 f₀) ^ 2 := by
  intro t ht
  simpa only [norm_finOne_toLp, intervalSupNorm_finOneVec] using
    ctScalarFastVarying_almostFixedTimeISS (isControllable_finOneMat_of_ne_zero hB₀) hS
      hτ_meas hτ_range hh hf₀ hρ (isCtSol_finOne_bridge.mpr ⟨hx_cont, hx_int, hx_eq⟩)
      (fun s hs ↦ intervalIntegrable_finOneVec_iff.mpr (hw₂_int s hs))
      (isLocallyBoundedOnIci_finOneVec hw₁_bdd) (isLocallyBoundedOnIci_finOneVec hw₂_bdd)
      (fun s hs ↦ by simpa [norm_finOne_toLp] using hf_bound s hs) t ht

/-- **Proposition 1 (`\label{corl1}`, `ℝ → ℝ` unperturbed fixed-time ISS)**. -/
theorem ctScalarFastVarying_unperturbed_fixedTimeISS_real {B₀ : ℝ} {S : ℝ → ℝ} {h τM : ℝ}
    {τ : ℝ → ℝ} {w₁ w₂ x : ℝ → ℝ} (hB₀ : B₀ ≠ 0) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ B₀ * ctScalarControl B₀ S h
      (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + w₁ s) volume 0 t)
    (hx_eq : ∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, (B₀ * ctScalarControl B₀ S h
      (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + w₂ r) s + w₁ s))
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂) : ∀ t : ℝ, 6 * h ≤ t →
      |x t| ≤ ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ : Fin 1 ↦ B₀) 0 S h 0 *
        (intervalSupNorm w₁ (t - 6 * h) t + intervalSupNorm w₂ (t - 6 * h) t) := by
  intro t ht
  have hsol : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀ + 0)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) S h
        (ctMeasVarying τ (fun s ↦ finOneVec (x s)) (fun s ↦ finOneVec (w₂ s))))
      0 (fun s ↦ finOneVec (w₁ s)) (fun s ↦ finOneVec (x s)) :=
    (add_zero (finOneMat B₀)).symm ▸ isCtSol_finOne_zero_bridge.mpr ⟨hx_cont, hx_int, hx_eq⟩
  simpa only [norm_finOne_toLp, intervalSupNorm_finOneVec] using
    ctScalarFastVarying_unperturbed_fixedTimeISS (isControllable_finOneMat_of_ne_zero hB₀) hS
      hτ_meas hτ_range hh hsol (fun s hs ↦ intervalIntegrable_finOneVec_iff.mpr (hw₂_int s hs))
      (isLocallyBoundedOnIci_finOneVec hw₁_bdd) (isLocallyBoundedOnIci_finOneVec hw₂_bdd)
      (fun _ _ ↦ by simp) t ht

/-- **Proposition 1 (`IsCtFixedTimeISS`, `ℝ → ℝ` specialization)** (`T₁ = T₂ = 6h`). -/
theorem ctScalarFastVarying_unperturbed_isCtFixedTimeISS_real {B₀ : ℝ} {S : ℝ → ℝ} {h τM : ℝ}
    {τ : ℝ → ℝ} (hB₀ : B₀ ≠ 0) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) :
    IsCtFixedTimeISS (D := ℝ × ℝ) (E := ℝ) (fun _ ↦ True)
      (fun δ ↦ IsLocallyBoundedOnIci δ ∧ ∀ s : ℝ, 0 ≤ s → IntervalIntegrable δ volume 0 s)
      (fun _ δ x ↦ ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ B₀ * ctScalarControl B₀ S h
          (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + (δ r).2) s + (δ s).1) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, (B₀ * ctScalarControl B₀ S h
          (fun r ↦ if r ≤ 0 then 0 else x (r - τ r) + (δ r).2) s + (δ s).1))) := by
  have hvec := ctScalarFastVarying_unperturbed_isCtFixedTimeISS
    (isControllable_finOneMat_of_ne_zero hB₀) hS hτ_meas hτ_range hh
  rw [isCtFixedTimeISS_iff] at hvec ⊢; obtain ⟨κ, T₁, T₂, hκ, hT₁, hT₂, hprop⟩ := hvec
  refine ⟨κ, T₁, T₂, hκ, hT₁, hT₂, ?_⟩; rintro x₀ _ δ ⟨hδ_bdd, hδ_int⟩
  let δE : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ (finOneVec (δ s).1, finOneVec (δ s).2)
  have hδ_norm : ∀ s : ℝ, ‖δE s‖ = ‖δ s‖ := fun s ↦ by
    simp [δE, Prod.norm_def, norm_finOne_toLp, Real.norm_eq_abs]
  have hδE_bdd : IsLocallyBoundedOnIci δE := by
    rw [isLocallyBoundedOnIci_iff] at hδ_bdd ⊢; intro t ht; obtain ⟨M, hM⟩ := hδ_bdd t ht
    exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [hδ_norm]; exact hM ⟨s, hs, rfl⟩⟩
  let e₂ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (finOneEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (finOneEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  obtain ⟨⟨xE, hxE0, hxE_sol⟩, hxE_uniq, hxE_iss⟩ := hprop (finOneVec x₀) trivial δE
    ⟨hδE_bdd, fun s hs ↦ ⟨e₂.integrable_comp (hδ_int s hs).1, e₂.integrable_comp (hδ_int s hs).2⟩⟩
  have hbridge : ∀ x : ℝ → ℝ, _ ↔ IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) (finOneMat B₀) S h
        (ctMeasVarying τ (fun s ↦ finOneVec (x s)) (fun s ↦ (δE s).2)))
      0 (fun s ↦ (δE s).1) (fun s ↦ finOneVec (x s)) := fun x ↦ by
    dsimp only [δE]; exact (isCtSol_finOne_zero_bridge (B₀ := B₀) (S := S) (h := h) (τ := τ)
      (w₁ := fun s ↦ (δ s).1) (w₂ := fun s ↦ (δ s).2) (x := x)).symm
  refine ⟨⟨fun t ↦ (xE t).ofLp 0, congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hxE0,
      (hbridge fun t ↦ (xE t).ofLp 0).mpr (by simpa only [finOneVec_ofLp] using hxE_sol)⟩,
    fun x₁ x₂ h10 h20 hx₁ hx₂ t ht ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (hxE_uniq (fun s ↦ finOneVec (x₁ s)) (fun s ↦ finOneVec (x₂ s)) (congrArg finOneVec h10)
        (congrArg finOneVec h20) ((hbridge x₁).mp hx₁) ((hbridge x₂).mp hx₂) ht), ?_⟩
  intro x hx0 hx t ht; simpa only [norm_finOne_toLp, ← Real.norm_eq_abs, intervalSupNorm_def,
    hδ_norm] using hxE_iss (fun s ↦ finOneVec (x s)) (congrArg finOneVec hx0) ((hbridge x).mp hx)
    t ht

/-- **Proposition 1 (`ℝ → ℝ` noise-free stabilization)**: `x(t) = 0` and scalar control vanishes
for `t ≥ 3 * h`. -/
theorem ctScalarFastVarying_noise_free_real {B₀ : ℝ} {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    {x : ℝ → ℝ} (hB₀ : B₀ ≠ 0) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦
      B₀ * ctScalarControl B₀ S h (fun r ↦ if r ≤ 0 then 0 else x (r - τ r)) s) volume 0 t)
    (hx_eq : ∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t,
      B₀ * ctScalarControl B₀ S h (fun r ↦ if r ≤ 0 then 0 else x (r - τ r)) s) :
    ∀ t : ℝ, 3 * h ≤ t →
      x t = 0 ∧ ctScalarControl B₀ S h (fun r ↦ if r ≤ 0 then 0 else x (r - τ r)) t = 0 := by
  have h0w : (fun s ↦ finOneVec ((0 : ℝ → ℝ) s)) = 0 := by funext _; ext _; rfl
  have hsol := isCtSol_finOne_zero_bridge (B₀ := B₀) (S := S) (h := h) (τ := τ)
    (w₁ := 0) (w₂ := 0) (x := x)
  rw [h0w] at hsol
  intro t ht
  obtain ⟨hx0, hu0⟩ := ctScalarFastVarying_noise_free (isControllable_finOneMat_of_ne_zero hB₀)
    hS hτ_meas hτ_range hh (hsol.mpr ⟨hx_cont, by simpa using hx_int, by simpa using hx_eq⟩)
    t ht
  have hmeas_eq : (fun s ↦ finOneVec (if s ≤ 0 then 0 else x (s - τ s))) =
      ctMeasVarying τ (fun s ↦ finOneVec (x s)) 0 := by
    funext s; rw [ctMeasVarying_def]; split_ifs <;> (ext _; simp)
  rw [ctScalarControl_eq_ctControl]; have hu0' := congr_fun (congr_arg WithLp.ofLp hu0) 0
  rw [← hmeas_eq] at hu0'
  exact ⟨congr_fun (congr_arg WithLp.ofLp hx0) 0,
    by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hu0'⟩

end PropositionOne

end Papers.arxiv_2607_24595
