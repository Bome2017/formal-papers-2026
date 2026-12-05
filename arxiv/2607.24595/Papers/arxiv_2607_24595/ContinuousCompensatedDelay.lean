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
public import Papers.arxiv_2607_24595.ContinuousCompensatedTraj

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Known Fast-Varying Delay Stabilization via Delay Compensation (Remark 7)

Formalization of Remark 7 (`\label{remark_tv_delay}`, `arXiv:2607.24595v3`, `paper.tex:886-929`)
for known measurable fast-varying delays `0 ≤ τ(t) ≤ τM ≤ h` on controllable pairs `(A, B₀)`
via `ctControlCompensated`:
* Almost fixed-time ISS (`(ni_A_1)`):
  `ctRemark7_knownFastVaryingDelay_almostFixedTimeISS` and
  `ctRemark7_knownFastVaryingDelay_almostFixedTimeISS_three_mul`.
* Unperturbed fixed-time ISS (`dB = 0`, `f = 0`):
  `ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS`,
  `ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS_three_mul`, and
  `ctRemark7_knownFastVaryingDelay_unperturbed_isCtFixedTimeISS`.
* Noise-free stabilization (`ctRemark7_knownFastVaryingDelay_noise_free`) and the `2 × 2`
  double-integrator non-nilpotent uncompensated witness (`ctRemark7_uncompensated_not_nilpotent`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_24595

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section SharedFastVaryingHelpers

private lemma iss_of_shift_origin_bound {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {T ρ_bar D t : ℝ} (hT : 0 < T) (hρ₀ : 0 ≤ ρ_bar) (hρ₁ : ρ_bar < 1) (hD : 0 ≤ D)
    (ht : T ≤ t) (hx_cont : ContinuousOn x (Set.Icc 0 t))
    (hstep : ∀ (k₀ : ℕ) (s : ℝ), T ≤ s → s ≤ 2 * T → ((k₀ : ℝ) * T) + s ≤ t →
      ‖x (((k₀ : ℝ) * T) + s)‖ ≤
        ρ_bar * intervalSupNorm (fun r ↦ x (((k₀ : ℝ) * T) + r)) 0 s + D) :
    ‖x t‖ ≤ intervalSupNorm x 0 T * Real.exp (Real.log ρ_bar * (t - T) / T) +
      D / (1 - ρ_bar) ^ 2 := by
  let M : ℕ → ℝ := fun k ↦ intervalSupNorm x ((k : ℝ) * T) (min t (((k + 1 : ℕ) : ℝ) * T))
  let k_last := Nat.floor (t / T); let k' := k_last - 1
  have hk_last_pos : 1 ≤ k_last :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ t / T by simpa using (one_le_div hT).mpr ht)
  have hk_last_eq : k' + 1 = k_last := Nat.sub_add_cancel hk_last_pos
  have hfl1 : (k_last : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (hT.le.trans ht) hT.le))
  have hfl2 : t ≤ ((k_last + 1 : ℕ) : ℝ) * T := by
    have := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T)); push_cast; linarith
  have hM_step : ∀ k : ℕ, k ≤ k' → M (k + 1) ≤ ρ_bar * max (M k) (M (k + 1)) + D := by
    intro k hk
    have hk1_le : ((k + 1 : ℕ) : ℝ) * T ≤ t := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show k + 1 ≤ k_last by omega)) hT.le).trans hfl1
    refine intervalSupNorm_le (le_min hk1_le
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hT.le)) fun u hu ↦ ?_
    let T₀ : ℝ := (k : ℝ) * T; let s : ℝ := u - T₀
    have hs1 : T ≤ s := by dsimp only [s, T₀]; have := hu.1; push_cast at this; linarith
    have hs2 : s ≤ 2 * T := by
      have hu2 := hu.2.trans (min_le_right _ _); dsimp only [s, T₀]; push_cast at hu2; linarith
    have hut : T₀ + s ≤ t := by
      rw [show T₀ + s = u by dsimp only [s]; ring]; exact hu.2.trans (min_le_left _ _)
    have hsup : intervalSupNorm (fun r ↦ x (T₀ + r)) 0 s ≤ max (M k) (M (k + 1)) := by
      rw [intervalSupNorm_comp_add_left x T₀ 0 s, add_zero]
      refine intervalSupNorm_le (by linarith) fun r hr ↦ ?_; have hrt : r ≤ t := hr.2.trans hut
      rcases le_or_gt r (((k + 1 : ℕ) : ℝ) * T) with hr1 | hr1
      · exact le_max_of_le_left (norm_le_intervalSupNorm (hx_cont.mono (Set.Icc_subset_Icc
          (mul_nonneg (Nat.cast_nonneg k) hT.le) (min_le_left _ _))) ⟨hr.1, le_min hrt hr1⟩)
      · exact le_max_of_le_right (norm_le_intervalSupNorm (hx_cont.mono (Set.Icc_subset_Icc
          (mul_nonneg (Nat.cast_nonneg _) hT.le) (min_le_left _ _))) ⟨hr1.le, le_min hrt (by
            have := hr.2; dsimp only [T₀] at this; push_cast; linarith)⟩)
    exact ((add_sub_cancel T₀ u) ▸ hstep k s hs1 hs2 hut).trans (by gcongr)
  have hM_ind : ∀ k : ℕ, k ≤ k' → M (k + 1) ≤ ρ_bar ^ (k + 1) * M 0 + D / (1 - ρ_bar) := by
    intro k hk; induction k with
    | zero =>
      exact (PaperLib.ODE.delayContraction_max_bootstrap hρ₀ hρ₁ (intervalSupNorm_nonneg x _ _)
        (le_add_of_nonneg_right (div_nonneg hD (sub_nonneg.mpr hρ₁.le)))
        (hM_step 0 hk)).trans_eq (by rw [zero_add, pow_one])
    | succ k ih =>
      exact (PaperLib.ODE.delayContraction_max_bootstrap hρ₀ hρ₁
        (mul_nonneg (pow_nonneg hρ₀ _) (intervalSupNorm_nonneg x _ _))
        (ih (Nat.le_of_succ_le hk)) (hM_step (k + 1) hk)).trans_eq
        (by rw [← mul_assoc, ← pow_succ'])
  have hbound : ‖x t‖ ≤ ρ_bar ^ k_last * intervalSupNorm x 0 T + D / (1 - ρ_bar) := by
    have hxt := norm_le_intervalSupNorm (hx_cont.mono (Set.Icc_subset_Icc
      (mul_nonneg (Nat.cast_nonneg _) hT.le) (min_le_left _ _))) ⟨hfl1, le_min le_rfl hfl2⟩
    have hM0 : M 0 = intervalSupNorm x 0 T := by
      dsimp only [M]; rw [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, min_eq_right ht]
    have hMk := hM_ind k' le_rfl; rw [hk_last_eq, hM0] at hMk; exact hxt.trans hMk
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ_pos
  · simp only [zero_pow (Nat.pos_iff_ne_zero.mp hk_last_pos), zero_mul, zero_add, sub_zero,
      one_pow, div_one] at hbound ⊢
    exact hbound.trans (le_add_of_nonneg_left
      (mul_nonneg (intervalSupNorm_nonneg x 0 T) (Real.exp_pos _).le))
  · have hexp := PaperLib.ODE.delayContraction_pow_succ_le_exp hρ_pos hρ₁
      (show (t - T) / T ≤ ((k' + 1 : ℕ) : ℝ) by
        rw [hk_last_eq]; refine (div_le_iff₀ hT).mpr ?_; push_cast at hfl2; linarith)
    rw [hk_last_eq, show Real.log ρ_bar / T * (t - T) = Real.log ρ_bar * (t - T) / T by ring]
      at hexp
    exact hbound.trans (add_le_add ((mul_le_mul_of_nonneg_right hexp
      (intervalSupNorm_nonneg x 0 T)).trans_eq (mul_comm _ _))
      (PaperLib.ODE.delayContraction_div_le_div_sq hρ₀ hρ₁ hD))

private lemma nat_floor_div_three_mul_fv {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (hl : ((3 * l : ℕ) : ℝ) * h ≤ t) (hr : t < ((3 * l + 3 : ℕ) : ℝ) * h) :
    Nat.floor (t / (3 * h)) = l := by
  have h3h : 0 < 3 * h := by positivity
  exact (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hl) h3h.le)).mpr
    ⟨(le_div_iff₀ h3h).mpr (by push_cast at hl ⊢; linarith),
     (div_lt_iff₀ h3h).mpr (by push_cast at hr ⊢; linarith)⟩

private lemma intervalIntegrable_shift_three_mul {n : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin n)}
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (hw : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w volume 0 s) :
    ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ w (((3 * k : ℕ) : ℝ) * h + r)) volume 0 s :=
  fun s hs ↦ by
    have hT₀ : 0 ≤ ((3 * k : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    simpa only [zero_add, add_sub_cancel_right, sub_self, add_comm (((3 * k : ℕ) : ℝ) * h)] using
      ((hw _ hT₀).symm.trans (hw _ (add_nonneg hT₀ hs))).comp_add_right (((3 * k : ℕ) : ℝ) * h)

private lemma floor_three_mul_bounds {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    ((3 * Nat.floor (t / (3 * h)) : ℕ) : ℝ) * h ≤ t ∧
      t < ((3 * Nat.floor (t / (3 * h)) + 3 : ℕ) : ℝ) * h := by
  have h3h : 0 < 3 * h := by positivity
  have h1 := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg ht h3h.le))
  have h2 := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h)))
  push_cast; exact ⟨by linarith, by linarith⟩

end SharedFastVaryingHelpers

section CompensatedFastVaryingDelay

private lemma norm_compWaitIntegral_end_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {h t₀ t lam1Max : ℝ} {lam1 : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht₀t : t₀ ≤ t) (htb : t ≤ t₀ + 3 * h) (hΛ₁ : 0 ≤ lam1Max)
    (hlam1_bound : ∀ s ∈ Set.Icc t₀ t, ‖lam1 s‖ ≤ lam1Max)
    (hlam1_int : IntervalIntegrable lam1 volume t₀ t) :
    ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (lam1 s)‖ ≤
      (∫ σ in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * σ)) * lam1Max := by
  have hcont : Continuous fun s : ℝ ↦ Real.exp (‖A‖ * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have h1 : ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (lam1 s)‖ ≤
      (∫ s in t₀..t, Real.exp (‖A‖ * (t - s))) * lam1Max := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht₀t).trans ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on ht₀t (intervalIntegrable_exp_sub_matMulVec A t
      hlam1_int).norm ((hcont.mul continuous_const).intervalIntegrable t₀ t) fun s hs ↦ ?_
    exact (norm_matMulVec_le _ _).trans (mul_le_mul ((l2_opNorm_exp_smul_le A (t - s)).trans
      (Real.exp_le_exp.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hs.2), mul_comm])))
      (hlam1_bound s hs) (norm_nonneg _) (Real.exp_pos _).le)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hΛ₁)
  rw [← show (∫ s in (t - 3 * h)..t, Real.exp (‖A‖ * (t - s))) =
      ∫ σ in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * σ) by
    rw [intervalIntegral.integral_comp_sub_left (fun σ ↦ Real.exp (‖A‖ * σ)) t, sub_self,
      sub_sub_cancel]]
  exact intervalIntegral.integral_mono_interval (by linarith) ht₀t le_rfl
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (hcont.intervalIntegrable (t - 3 * h) t)

private lemma ctCompRho_deltaGain_combine {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} (S : ℝ → ℝ) {h τM f₀ w₁Max w₂Max M_x xNorm : ℝ} {l : ℕ}
    (hh : 0 ≤ h) (hf₀ : 0 ≤ f₀) (hw₁ : 0 ≤ w₁Max) (hw₂ : 0 ≤ w₂Max) (hMx : 0 ≤ M_x)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖))
    (hbound : xNorm ≤ ctEta A B₀ dB S h 0 * (‖ctF A B₀ dB S h 0 ^ l‖ * M_x +
        sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖) *
          Real.exp (3 * ‖A‖ * h) * (ctAlpha1 A B₀ (B₀ + dB) S h 0 * (f₀ * M_x + w₁Max) +
            Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max)) +
      Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) * (f₀ * M_x + w₁Max) +
      Real.exp (3 * ‖A‖ * h) * (ctAlpha1 A B₀ (B₀ + dB) S h 0 * (f₀ * M_x + w₁Max) +
        Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max)) :
    xNorm ≤ ctRho A B₀ dB S h 0 l f₀ * M_x + ctCompDeltaGain A B₀ dB S h τM * (w₁Max + w₂Max) := by
  set η := ctEta A B₀ dB S h 0; set α₁ := ctAlpha1 A B₀ (B₀ + dB) S h 0
  set α₂' := Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h
  set E3 := Real.exp (3 * ‖A‖ * h); set J0 := ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)
  set S_F := sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖)
  set SF_exp := sSup (Set.range fun k : ℕ ↦
    ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖ * Real.exp (3 * ‖A‖ * h))
  set Fl := ‖ctF A B₀ dB S h 0 ^ l‖
  have hSF_nn : 0 ≤ S_F :=
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (le_csSup hbdd_F ⟨0, rfl⟩)
  have ha1_nn := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh hh
  have ha2_nn : 0 ≤ α₂' := mul_nonneg (Real.exp_pos _).le (ctAlpha2_nonneg A B₀ (B₀ + dB) S hh)
  have heta_nn := ctEta_nonneg A B₀ dB S h 0; have hE3_nn : 0 ≤ E3 := (Real.exp_pos _).le
  have hJ0_nn : 0 ≤ J0 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hbdd_F_exp : BddAbove (Set.range fun k : ℕ ↦
      ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖ * Real.exp (3 * ‖A‖ * h)) := by
    refine ⟨S_F * E3, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_csSup hbdd_F ⟨k, rfl⟩) hE3_nn
  have hSF_exp_le : S_F * E3 ≤ SF_exp := by
    have hE3_pos : 0 < E3 := Real.exp_pos _
    rw [← le_div_iff₀ hE3_pos]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩; dsimp only; rw [le_div_iff₀ hE3_pos, Finset.sum_mul]
    exact le_csSup hbdd_F_exp ⟨k, rfl⟩
  rw [ctRho_def, ctRho0_def, ctRho1_def, ctCompDeltaGain_def]
  change xNorm ≤ (η * Fl + (α₁ * η * SF_exp + E3 * J0 + E3 * α₁) * f₀) * M_x +
    (η * S_F * E3 * (α₁ + α₂') + E3 * J0 + E3 * (α₁ + α₂')) * (w₁Max + w₂Max)
  change 0 ≤ η at heta_nn; change 0 ≤ α₁ at ha1_nn; change 0 ≤ α₂' at ha2_nn
  have hbound' : xNorm ≤ η * Fl * M_x + α₁ * η * (S_F * E3) * f₀ * M_x + E3 * J0 * f₀ * M_x +
      E3 * α₁ * f₀ * M_x + (η * S_F * E3 * α₁ + E3 * J0 + E3 * α₁) * w₁Max +
      (η * S_F * E3 * α₂' + E3 * α₂') * w₂Max := hbound.trans_eq (by ring)
  clear_value η α₁ α₂' E3 J0 S_F SF_exp Fl
  have h1 : α₁ * η * (S_F * E3) * f₀ * M_x ≤ α₁ * η * SF_exp * f₀ * M_x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSF_exp_le (by positivity)) hf₀) hMx
  have hw_gain : (η * S_F * E3 * α₁ + E3 * J0 + E3 * α₁) * w₁Max +
      (η * S_F * E3 * α₂' + E3 * α₂') * w₂Max ≤
      (η * S_F * E3 * (α₁ + α₂') + E3 * J0 + E3 * (α₁ + α₂')) * (w₁Max + w₂Max) := by
    have : 0 ≤ η * S_F * E3 * α₁ * w₂Max + E3 * J0 * w₂Max + E3 * α₁ * w₂Max +
        η * S_F * E3 * α₂' * w₁Max + E3 * α₂' * w₁Max := by positivity
    linarith
  rw [show (η * Fl + (α₁ * η * SF_exp + E3 * J0 + E3 * α₁) * f₀) * M_x =
    η * Fl * M_x + α₁ * η * SF_exp * f₀ * M_x + E3 * J0 * f₀ * M_x + E3 * α₁ * f₀ * M_x by ring]
  linarith

private lemma norm_compSol_le_origin_of_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τM f₀ w₁Max w₂Max t : ℝ}
    (τ : ℝ → ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hf₀ : 0 ≤ f₀) (hw₁ : 0 ≤ w₁Max) (hw₂ : 0 ≤ w₂Max)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖))
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s ∈ Set.Icc 0 t, ‖f s (x s)‖ ≤ f₀ * ‖x s‖)
    (hw₁_bound : ∀ s ∈ Set.Icc 0 t, ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s ∈ Set.Icc 0 t, ‖w₂ s‖ ≤ w₂Max) (ht : 0 ≤ t) :
    ‖x t‖ ≤ ctRho A B₀ dB S h 0 (Nat.floor (t / (3 * h))) f₀ * intervalSupNorm x 0 t +
        ctCompDeltaGain A B₀ dB S h τM * (w₁Max + w₂Max) := by
  have hh_pos := hS.pos_h; let l := Nat.floor (t / (3 * h))
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
  let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  obtain ⟨ht₀t, htb_lt⟩ := floor_three_mul_bounds hh_pos ht; have htb : t ≤ b := htb_lt.le
  let M_x := intervalSupNorm x 0 t; let lam1Max := f₀ * M_x + w₁Max
  have hMx_nn : 0 ≤ M_x := intervalSupNorm_nonneg x 0 t
  have hΛ₁ : 0 ≤ lam1Max := by dsimp only [lam1Max]; positivity
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := hx.continuousOn.mono Set.Icc_subset_Ici_self
  have hlam1_bd : ∀ s ∈ Set.Icc 0 t, ‖f s (x s) + w₁ s‖ ≤ lam1Max := fun s hs ↦
    (norm_add_le _ _).trans (by
      have := mul_le_mul_of_nonneg_left (norm_le_intervalSupNorm hx_cont hs) hf₀
      linarith [hf_bound s hs, hw₁_bound s hs])
  have hSF_ge := le_csSup hbdd_F ⟨l, rfl⟩
  have ha1_nn := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh_pos.le hh_pos.le
  have ha2_nn := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh_pos.le
  have heta_nn := ctEta_nonneg A B₀ dB S h 0; have hE3_ge1 : 1 ≤ Real.exp (3 * ‖A‖ * h) :=
    Real.one_le_exp (by positivity)
  have hJ0_nn : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hx0 : ‖x 0‖ ≤ M_x := norm_le_intervalSupNorm hx_cont ⟨le_rfl, ht⟩
  have hx_per : ‖x t₀‖ ≤ ‖ctF A B₀ dB S h 0 ^ l‖ * M_x +
      sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h 0 ^ i‖) *
        Real.exp (3 * ‖A‖ * h) * (ctAlpha1 A B₀ (B₀ + dB) S h 0 * lam1Max +
          Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) :=
    (norm_compSol_period_le τ l hctrl hS hτ_meas hτ_range hh hx hw₂_int hΛ₁ hw₂
      (fun s hs ↦ hlam1_bd s ⟨hs.1, hs.2.trans ht₀t⟩)
      (fun s hs ↦ hw₂_bound s ⟨hs.1, hs.2.trans ht₀t⟩)).trans (by gcongr)
  refine ctCompRho_deltaGain_combine S hh_pos.le hf₀ hw₁ hw₂ hMx_nn hbdd_F ?_
  obtain ⟨hw₂_l, _, hlam1_b⟩ :=
    compActControl_intervalIntegrable A B₀ dB τ l hS hτ_meas hτ_range hh hx hw₂_int
  have hr_mem : t - 3 * (l : ℝ) * h ∈ Set.Icc (0 : ℝ) (3 * h) := by
    have : t₀ = 3 * (l : ℝ) * h := by dsimp only [t₀]; push_cast; ring
    have : b = 3 * (l : ℝ) * h + 3 * h := by dsimp only [b]; push_cast; ring
    exact ⟨by linarith, by linarith⟩
  have he_ts : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
    (l2_opNorm_exp_smul_le A (t - 3 * (l : ℝ) * h)).trans (Real.exp_le_exp.mpr
      (by rw [abs_of_nonneg hr_mem.1]; nlinarith [norm_nonneg A, hr_mem.2]))
  rcases le_or_gt t a with hta | hat
  · have : b = t₀ + 3 * h := by dsimp only [b, t₀]; push_cast; ring
    have hx_w : ‖x t‖ ≤ Real.exp (3 * ‖A‖ * h) * ‖x t₀‖ +
        (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) * lam1Max := by
      rw [compSol_eq_on_wait τ hx hh_pos l ⟨ht₀t, hta⟩]
      exact (norm_add_le _ _).trans (add_le_add ((norm_matMulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right he_ts (norm_nonneg _))) (norm_compWaitIntegral_end_le A
        (h := h) ht₀t (by linarith) hΛ₁ (fun s hs ↦ hlam1_bd s ⟨ht₀_nn.trans hs.1, hs.2⟩)
        (hlam1_b.mono_set (uIcc_subset_uIcc_of_le ht₀t (ht₀t.trans htb) le_rfl htb))))
    have h1 := mul_le_mul (exp_three_mul_le_ctEta A B₀ dB 0 hS) hx_per (norm_nonneg _) heta_nn
    have h2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hJ0_nn hE3_ge1) hΛ₁
    have h3 : 0 ≤ Real.exp (3 * ‖A‖ * h) * (ctAlpha1 A B₀ (B₀ + dB) S h 0 * lam1Max +
        Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by positivity
    linarith
  · have hpi := norm_compPiW_le A B₀ (B₀ + dB) τ l hS hτ_meas hτ_range hh ⟨hat.le, htb⟩ hΛ₁ hw₂
      (fun s hs ↦ hlam1_bd s ⟨ht₀_nn.trans hs.1, hs.2⟩)
      (fun s hs ↦ hw₂_bound s ⟨ht₀_nn.trans hs.1, hs.2⟩) hlam1_b hw₂_l
    have hmat_le : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        ctDelta A B₀ S h 0 l t + ctTheta A B₀ dB S h 0 l t‖ ≤ ctEta A B₀ dB S h 0 := by
      rw [ctDelta_def, ctTheta_def]
      have hadd := norm_add_le (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
          ctDeltaBlock A B₀ S h 0 (t - 3 * (l : ℝ) * h))
        (ctThetaBlock A B₀ dB S h 0 (t - 3 * (l : ℝ) * h))
      have hmul := (Matrix.l2_opNorm_mul (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (ctDeltaBlock A B₀ S h 0 (t - 3 * (l : ℝ) * h))).trans
        (mul_le_mul_of_nonneg_right he_ts (norm_nonneg _))
      have h1 : 0 ≤ Real.exp (3 * ‖A‖ * h) := (Real.exp_pos _).le
      have : a = 2 * h + 3 * (l : ℝ) * h := by dsimp only [a]; push_cast; ring
      have : b = 3 * h + 3 * (l : ℝ) * h := by dsimp only [b]; push_cast; ring
      linarith [norm_delta_theta_le_ctEta A B₀ dB 0 hS (show t - 3 * (l : ℝ) * h ∈
        Set.Icc (2 * h) (3 * h) from ⟨by linarith [hat], by linarith [htb]⟩)]
    have hx_a : ‖x t‖ ≤ ctEta A B₀ dB S h 0 * ‖x t₀‖ + Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h 0 * lam1Max +
          Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by
      rw [compSol_eq_on_act A B₀ dB τ l hS hτ_meas hτ_range hh hx hw₂_int ⟨hat.le, htb⟩]
      exact (norm_add_le _ _).trans (add_le_add ((norm_matMulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right hmat_le (norm_nonneg _))) ((norm_matMulVec_le _ _).trans
        (mul_le_mul he_ts hpi (norm_nonneg _) (by positivity))))
    have h1 := mul_le_mul_of_nonneg_left hx_per heta_nn
    have h2 : 0 ≤ Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h),
      Real.exp (‖A‖ * s)) * lam1Max := by positivity
    linarith

private lemma isCtSol_compControl_shift_three_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ B : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ} (τ : ℝ → ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S) (k : ℕ)
    (hx : IsCtSol A B (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x) :
    let T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
    IsCtSol A B (ctControlCompensated A B₀ S h (fun u ↦ τ (T₀ + u))
      (ctMeasVarying (fun u ↦ τ (T₀ + u)) (fun r ↦ x (T₀ + r)) (fun r ↦ w₂ (T₀ + r))))
      (fun r v ↦ f (T₀ + r) v) (fun r ↦ w₁ (T₀ + r)) (fun r ↦ x (T₀ + r)) := by
  intro T₀; have hh_pos := hS.pos_h; have hT₀_nn : 0 ≤ T₀ :=
    mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hu_eq : ∀ s : ℝ, 0 ≤ s → ctControlCompensated A B₀ S h (fun u ↦ τ (T₀ + u))
      (ctMeasVarying (fun u ↦ τ (T₀ + u)) (fun r ↦ x (T₀ + r)) (fun r ↦ w₂ (T₀ + r))) s =
      ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) (T₀ + s) := fun s hs ↦ by
    obtain ⟨hl_lo, hl_hi⟩ := floor_three_mul_bounds hh_pos hs; set l := Nat.floor (s / (3 * h))
    rcases le_or_gt s (((3 * l + 2 : ℕ) : ℝ) * h) with hwait | hact
    · rw [ctControlCompensated_eq_zero_of_mem_Icc A B₀ S _ _ hh_pos ⟨hl_lo, hwait⟩,
        ctControlCompensated_eq_zero_of_mem_Icc A B₀ S _ _ (l := k + l) hh_pos (by
          dsimp only [T₀]; push_cast at hl_lo hwait ⊢; exact ⟨by linarith, by linarith⟩)]
    · have hact' : T₀ + s ∈ Set.Ioc (((3 * (k + l) + 2 : ℕ) : ℝ) * h)
          (((3 * (k + l) + 3 : ℕ) : ℝ) * h) := by
        dsimp only [T₀]; push_cast at hact hl_hi ⊢; exact ⟨by linarith, by linarith⟩
      rw [ctControlCompensated_eq_block_measVarying A B₀ _ _ _ hS ⟨hact, hl_hi.le⟩,
        ctControlCompensated_eq_block_measVarying A B₀ _ _ _ hS hact',
        show S (T₀ + s) = S s from (show T₀ + s = s + 3 * (k : ℝ) * h by
          dsimp only [T₀]; push_cast; ring) ▸ hS.add_three_mul k hs,
        show T₀ + s - 3 * ((k + l : ℕ) : ℝ) * h = s - 3 * (l : ℝ) * h by
          dsimp only [T₀]; push_cast; ring]
      simp only [add_sub_assoc]
  let g := fun s ↦ matMulVec A (x s) +
    matMulVec B (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) s) + f s (x s) + w₁ s
  let g' := fun s ↦ matMulVec A (x (T₀ + s)) +
    matMulVec B (ctControlCompensated A B₀ S h (fun u ↦ τ (T₀ + u))
      (ctMeasVarying (fun u ↦ τ (T₀ + u)) (fun r ↦ x (T₀ + r)) (fun r ↦ w₂ (T₀ + r))) s) +
    f (T₀ + s) (x (T₀ + s)) + w₁ (T₀ + s)
  have hg_eq : ∀ s : ℝ, 0 ≤ s → g' s = g (T₀ + s) := fun s hs ↦ by
    dsimp only [g, g']; rw [hu_eq s hs]
  rw [isCtSol_iff]; refine ⟨hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ add_nonneg hT₀_nn hs, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hint : IntervalIntegrable (fun s ↦ g (T₀ + s)) volume 0 t := by
      simpa only [sub_self, add_sub_cancel_right,
        add_comm T₀] using ((hx.intervalIntegrable hT₀_nn).symm.trans
        (hx.intervalIntegrable (add_nonneg hT₀_nn ht))).comp_add_right T₀
    exact hint.congr_ae (Set.uIoc_of_le ht ▸ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (hg_eq s hs.1.le).symm)
  · have ht' := hx.integral_eq (add_nonneg hT₀_nn ht)
    have hint := intervalIntegral.integral_add_adjacent_intervals (hx.intervalIntegrable hT₀_nn)
      ((hx.intervalIntegrable hT₀_nn).symm.trans (hx.intervalIntegrable (add_nonneg hT₀_nn ht)))
    rw [← hint, ← add_assoc, ← hx.integral_eq hT₀_nn] at ht'; rw [ht', add_zero]; congr 1
    have hsh := intervalIntegral.integral_comp_add_left g T₀ (a := 0) (b := t)
    rw [add_zero] at hsh; rw [← hsh]
    exact intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (Set.uIoc_of_le ht ▸
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only [g'] at hg_eq; exact (hg_eq s hs.1.le).symm))

private lemma ctRho_le_one_of_one_le {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h f₀ : ℝ} {l : ℕ}
    (hS : IsAdmissibleWeight h S) (hf₀ : 0 ≤ f₀) (hρ : ctRho A B₀ dB S h 0 1 f₀ < 1)
    (hl : 1 ≤ l) : ctRho A B₀ dB S h 0 l f₀ ≤ ctRho A B₀ dB S h 0 1 f₀ := by
  have hη := one_le_ctEta A B₀ dB 0 hS
  have hρ₁ := mul_nonneg (ctRho1_nonneg A B₀ dB S hS.pos_h.le hS.pos_h.le) hf₀
  have hF_le : ‖ctF A B₀ dB S h 0‖ ≤ ctRho A B₀ dB S h 0 1 f₀ := by
    rw [ctRho_def, ctRho0_def, pow_one]; nlinarith [norm_nonneg (ctF A B₀ dB S h 0)]
  have hFl_le : ‖ctF A B₀ dB S h 0 ^ l‖ ≤ ‖ctF A B₀ dB S h 0 ^ 1‖ := by
    rw [pow_one]; exact (l2_opNorm_pow_le _ l).trans
      (pow_le_of_le_one (norm_nonneg _) (hF_le.trans hρ.le) (by omega))
  rw [ctRho_def, ctRho_def, ctRho0_def, ctRho0_def]
  linarith [mul_le_mul_of_nonneg_left hFl_le (ctEta_nonneg A B₀ dB S h 0)]

private lemma ctRemark7_shift_origin_bound {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τM f₀ a s : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ r : ℝ, 0 ≤ τ r ∧ τ r ≤ τM) (hh : τM ≤ h) (hf₀ : 0 ≤ f₀)
    (hbdd_F : BddAbove (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ i‖))
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ r : ℝ, 0 ≤ r → IntervalIntegrable w₂ volume 0 r)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ r : ℝ, 0 ≤ r → ‖f r (x r)‖ ≤ f₀ * ‖x r‖)
    (ha : 0 ≤ a) (ha_T₀ : a ≤ ((3 * k : ℕ) : ℝ) * h) (hT₀_s : ((3 * k : ℕ) : ℝ) * h ≤ s) :
    let T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
    ‖x s‖ ≤ ctRho A B₀ dB S h 0 (Nat.floor ((s - T₀) / (3 * h))) f₀ * intervalSupNorm x T₀ s +
      ctCompDeltaGain A B₀ dB S h τM * (intervalSupNorm w₁ a s + intervalSupNorm w₂ a s) := by
  intro T₀; have hh_pos := hS.pos_h; have hT₀_nn : 0 ≤ T₀ :=
    mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hmem : ∀ r ∈ Set.Icc 0 (s - T₀), T₀ + r ∈ Set.Icc a s := fun r hr ↦
    ⟨by linarith [ha_T₀, hr.1], by linarith [hr.2]⟩
  have horig := norm_compSol_le_origin_of_bounds (fun u ↦ τ (T₀ + u)) hctrl hS
    (hτ_meas.comp (measurable_const.add measurable_id)) (fun u ↦ hτ_range _) hh hf₀
    (intervalSupNorm_nonneg w₁ a s) (intervalSupNorm_nonneg w₂ a s) hbdd_F
    (isCtSol_compControl_shift_three_mul τ hS k hx)
    (intervalIntegrable_shift_three_mul hh_pos.le k hw₂_int)
    (fun r hr ↦ hf_bound _ (add_nonneg hT₀_nn hr.1))
    (fun r hr ↦ hw₁_bdd.norm_le_intervalSupNorm ha (hmem r hr))
    (fun r hr ↦ hw₂_bdd.norm_le_intervalSupNorm ha (hmem r hr)) (sub_nonneg.mpr hT₀_s)
  dsimp only [T₀] at horig ⊢
  rwa [add_sub_cancel, intervalSupNorm_comp_add_left, add_zero, add_sub_cancel] at horig

/-- **Remark 7 (`\label{remark_tv_delay}`, `paper.tex:886-914`, almost fixed-time ISS)**:
for controllable `(A, B₀)` (`1 ≤ n`) with known measurable delay `0 ≤ τ(t) ≤ τM ≤ h`,
`ctControlCompensated` yields `(ni_A_1)` exponential ISS decay for `t ≥ 3 * (q + 1) * h`. -/
theorem ctRemark7_knownFastVaryingDelay_almostFixedTimeISS {n m q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ dB : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM f₀ : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM)
    (hh : τM ≤ h) (hf₀ : 0 ≤ f₀) (hρ : ctRho A B₀ dB S h 0 q f₀ < 1)
    (hx : IsCtSol A (B₀ + dB)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 3 * ((q : ℝ) + 1) * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * ((q : ℝ) + 1) * h) * Real.exp (Real.log
          (ctRho A B₀ dB S h 0 q f₀) * (t - 3 * ((q : ℝ) + 1) * h) / (3 * ((q : ℝ) + 1) * h)) +
        ctCompDeltaGain A B₀ dB S h τM * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho A B₀ dB S h 0 q f₀) ^ 2 := by
  have hh_pos := hS.pos_h; have h3h : 0 < 3 * h := by positivity
  have hρ_nn := ctRho_nonneg A B₀ dB S q hh_pos.le hh_pos.le hf₀
  refine iss_of_delay_window (by positivity) hρ_nn hρ
    (ctCompDeltaGain_nonneg A B₀ dB S τM hh_pos.le) hx.continuousOn hw₁_bdd hw₂_bdd fun s hs ↦ ?_
  obtain ⟨hl_lo, hl_hi⟩ := floor_three_mul_bounds hh_pos (le_trans (by positivity) hs)
  let l := Nat.floor (s / (3 * h))
  have hql : q ≤ l := Nat.le_floor ((le_div_iff₀ h3h).mpr (by nlinarith [hh_pos.le]))
  let k := l - q; let T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
  have hT₀_eq : T₀ = 3 * (l : ℝ) * h - 3 * (q : ℝ) * h := by
    dsimp only [T₀]; rw [Nat.cast_mul, Nat.cast_sub hql]; push_cast; ring
  have hwin_T₀ : s - 3 * ((q : ℝ) + 1) * h ≤ T₀ := by push_cast at hl_hi; linarith [hT₀_eq]
  have hT₀_le_s : T₀ ≤ s := by
    have : 0 ≤ (q : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    push_cast at hl_lo; linarith [hT₀_eq]
  have hfl : Nat.floor ((s - T₀) / (3 * h)) = q := nat_floor_div_three_mul_fv hh_pos
    (by push_cast at hl_lo ⊢; linarith [hT₀_eq]) (by push_cast at hl_hi ⊢; linarith [hT₀_eq])
  have hbound := ctRemark7_shift_origin_bound k hctrl hS hτ_meas hτ_range hh hf₀
    (bddAbove_ctF_pow_of_ctRho_lt_one hn hS hh_pos.le hf₀ hρ) hx hw₂_int hw₁_bdd hw₂_bdd
    hf_bound (sub_nonneg.mpr hs) hwin_T₀ hT₀_le_s
  dsimp only at hbound; dsimp only [T₀] at hfl; rw [hfl] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (intervalSupNorm_mono hT₀_le_s
    (Set.Icc_subset_Icc_left hwin_T₀) (hx.continuousOn.mono fun _ hr ↦
      (sub_nonneg.mpr hs).trans hr.1)) hρ_nn) le_rfl)

/-- **Remark 7 (`3h`-horizon almost fixed-time ISS under `ctRho A B₀ dB S h 0 1 f₀ < 1`)**. -/
theorem ctRemark7_knownFastVaryingDelay_almostFixedTimeISS_three_mul {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ dB : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM f₀ : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM)
    (hh : τM ≤ h) (hf₀ : 0 ≤ f₀) (hρ : ctRho A B₀ dB S h 0 1 f₀ < 1)
    (hx : IsCtSol A (B₀ + dB)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ f₀ * ‖x s‖) :
    ∀ t : ℝ, 3 * h ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 (3 * h) *
          Real.exp (Real.log (ctRho A B₀ dB S h 0 1 f₀) * (t - 3 * h) / (3 * h)) +
        ctCompDeltaGain A B₀ dB S h τM * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) /
          (1 - ctRho A B₀ dB S h 0 1 f₀) ^ 2 := by
  intro t ht; have hh_pos := hS.pos_h; have h3h : 0 < 3 * h := by positivity
  have hδ_nn := ctCompDeltaGain_nonneg A B₀ dB S τM hh_pos.le
  refine iss_of_shift_origin_bound h3h (ctRho_nonneg A B₀ dB S 1 hh_pos.le hh_pos.le hf₀) hρ
    (mul_nonneg hδ_nn (add_nonneg (intervalSupNorm_nonneg w₁ 0 t) (intervalSupNorm_nonneg w₂ 0 t)))
    ht (hx.continuousOn.mono Set.Icc_subset_Ici_self) fun k₀ s hs1 _ hut ↦ ?_
  have hT₀_nn : 0 ≤ ((3 * k₀ : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  rw [show (k₀ : ℝ) * (3 * h) = ((3 * k₀ : ℕ) : ℝ) * h by push_cast; ring] at hut ⊢
  have hs_nn : 0 ≤ ((3 * k₀ : ℕ) : ℝ) * h + s := by linarith [hT₀_nn, h3h, hs1]
  have hbound := ctRemark7_shift_origin_bound (a := 0) (s := ((3 * k₀ : ℕ) : ℝ) * h + s) k₀
    hctrl hS hτ_meas hτ_range hh hf₀ (bddAbove_ctF_pow_of_ctRho_lt_one hn hS hh_pos.le hf₀ hρ)
    hx hw₂_int hw₁_bdd hw₂_bdd hf_bound le_rfl hT₀_nn (by linarith [h3h, hs1])
  dsimp only at hbound
  rw [add_sub_cancel_left] at hbound
  have hsup_eq :
      intervalSupNorm (fun r ↦ x (((3 * k₀ : ℕ) : ℝ) * h + r)) 0 s =
        intervalSupNorm x (((3 * k₀ : ℕ) : ℝ) * h) (((3 * k₀ : ℕ) : ℝ) * h + s) := by
    rw [intervalSupNorm_comp_add_left, add_zero]
  rw [← hsup_eq] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_right (ctRho_le_one_of_one_le hS hf₀ hρ
    (Nat.le_floor ((le_div_iff₀ h3h).mpr (by push_cast; linarith)))) (intervalSupNorm_nonneg _ 0 s))
    (mul_le_mul_of_nonneg_left (add_le_add
      (hw₁_bdd.intervalSupNorm_mono hs_nn le_rfl (Set.Icc_subset_Icc_right hut))
      (hw₂_bdd.intervalSupNorm_mono hs_nn le_rfl (Set.Icc_subset_Icc_right hut))) hδ_nn))

private lemma ctRemark7_unperturbed_window_bound {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τM a t : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + 0)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) (ht : 3 * h ≤ t) (ha : 0 ≤ a)
    (ha_win : a ≤ ((3 * (Nat.floor (t / (3 * h)) - 1) : ℕ) : ℝ) * h) :
    ‖x t‖ ≤ ctCompDeltaGain A B₀ 0 S h τM * (intervalSupNorm w₁ a t + intervalSupNorm w₂ a t) := by
  have hh_pos := hS.pos_h; have h3h : 0 < 3 * h := by positivity
  have hF0 : ctF A B₀ 0 S h 0 = 0 := by
    rw [ctF_zero_dB, neg_zero, zero_smul, NormedSpace.exp_zero, sub_self, Matrix.mul_zero]
  have hbdd_F := bddAbove_sum_pow_of_pow_le_lt_one (ctF A B₀ 0 S h 0) hn le_rfl le_rfl zero_lt_one
    (by rw [pow_one, hF0, norm_zero])
  let l := Nat.floor (t / (3 * h))
  have hl_lo := (floor_three_mul_bounds hh_pos (show 0 ≤ t by linarith)).1
  have h1l : 1 ≤ l := Nat.le_floor ((le_div_iff₀ h3h).mpr (by push_cast; linarith))
  let k := l - 1; let T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
  have hT₀_eq : T₀ = 3 * (l : ℝ) * h - 3 * h := by
    dsimp only [T₀]; rw [Nat.cast_mul, Nat.cast_sub h1l]; push_cast; ring
  have hT₀_t : T₀ ≤ t := by push_cast at hl_lo; linarith [hT₀_eq]
  have hfl : 1 ≤ Nat.floor ((t - T₀) / (3 * h)) :=
    Nat.le_floor ((le_div_iff₀ h3h).mpr (by push_cast at hl_lo ⊢; linarith [hT₀_eq]))
  have hbound := ctRemark7_shift_origin_bound k hctrl hS hτ_meas hτ_range hh le_rfl hbdd_F hx
    hw₂_int hw₁_bdd hw₂_bdd hf_bound ha ha_win hT₀_t
  have hrho0 : ctRho A B₀ 0 S h 0 (Nat.floor ((t - T₀) / (3 * h))) 0 = 0 := by
    rw [ctRho_def, ctRho0_def, ← Nat.sub_add_cancel hfl, pow_add, pow_one, hF0, mul_zero,
      norm_zero, mul_zero, mul_zero, zero_add]
  dsimp only at hbound; rwa [hrho0, zero_mul, zero_add] at hbound

/-- **Remark 7 (unperturbed fixed-time ISS on `[t - 6h, t]`, `dB = 0`, `f₀ = 0`)**. -/
theorem ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + 0)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) :
    ∀ t : ℝ, 6 * h ≤ t → ‖x t‖ ≤ ctCompDeltaGain A B₀ 0 S h τM *
      (intervalSupNorm w₁ (t - 6 * h) t + intervalSupNorm w₂ (t - 6 * h) t) := fun t ht ↦ by
  have hh_pos := hS.pos_h; have h3h : 0 < 3 * h := by positivity
  have hl_hi := (floor_three_mul_bounds hh_pos (by linarith)).2
  have h1l : 1 ≤ Nat.floor (t / (3 * h)) :=
    Nat.le_floor ((le_div_iff₀ h3h).mpr (by push_cast; linarith))
  exact ctRemark7_unperturbed_window_bound hn hctrl hS hτ_meas hτ_range hh hx hw₂_int hw₁_bdd
    hw₂_bdd hf_bound (by linarith) (sub_nonneg.mpr ht) (by
      rw [Nat.cast_mul, Nat.cast_sub h1l]; push_cast at hl_hi ⊢; linarith)

/-- **Remark 7 (unperturbed `3h`-horizon fixed-time ISS, `dB = 0`, `f₀ = 0`)**. -/
theorem ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS_three_mul {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + 0)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s : ℝ, 0 ≤ s → ‖f s (x s)‖ ≤ 0 * ‖x s‖) :
    ∀ t : ℝ, 3 * h ≤ t → ‖x t‖ ≤ ctCompDeltaGain A B₀ 0 S h τM *
      (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) := fun _t ht ↦
  ctRemark7_unperturbed_window_bound hn hctrl hS hτ_meas hτ_range hh hx hw₂_int hw₁_bdd hw₂_bdd
    hf_bound ht le_rfl (mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le)

/-- **Remark 7 (`IsCtFixedTimeISS` under Definition 2)**: for any controllable `(A, B₀)`
(`1 ≤ n`) with `0 ≤ τ(t) ≤ τM ≤ h`, `dB = 0`, `f = 0`, with `T₁ = T₂ = 6 * h`. -/
theorem ctRemark7_knownFastVaryingDelay_unperturbed_isCtFixedTimeISS {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) :
    IsCtFixedTimeISS
      (D := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (E := EuclideanSpace ℝ (Fin n))
      (fun _ ↦ True)
      (fun δ ↦ IsLocallyBoundedOnIci δ ∧ ∀ s : ℝ, 0 ≤ s → IntervalIntegrable δ volume 0 s)
      (fun _ δ x ↦ IsCtSol A B₀
        (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x (fun s ↦ (δ s).2)))
        0 (fun s ↦ (δ s).1) x) := by
  have hh_pos := hS.pos_h
  have hδ_pos : 0 < 2 * ctCompDeltaGain A B₀ 0 S h τM := by
    have := ctCompDeltaGain_pos A B₀ 0 S τM hh_pos; positivity
  have hτh : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h := fun s ↦ ⟨(hτ_range s).1, (hτ_range s).2.trans hh⟩
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp (τ (s - h) • A)
  rw [isCtFixedTimeISS_iff]; refine ⟨fun r ↦ (2 * ctCompDeltaGain A B₀ 0 S h τM) * r,
    6 * h, 6 * h, ODE.isClassK_mul_left hδ_pos, by positivity, le_rfl, ?_⟩
  rintro x₀ _ δ ⟨hδ_bdd, hδ_int⟩; rw [isLocallyBoundedOnIci_iff] at hδ_bdd
  have hw_bdd : ∀ {p : _ → EuclideanSpace ℝ (Fin n)}, (∀ v, ‖p v‖ ≤ ‖v‖) →
      IsLocallyBoundedOnIci (fun s ↦ p (δ s)) := fun hp ↦ by
    rw [isLocallyBoundedOnIci_iff]; intro t ht; obtain ⟨M₀, hM₀⟩ := hδ_bdd t ht
    exact ⟨M₀, by rintro _ ⟨s, hs, rfl⟩; exact (hp _).trans (hM₀ ⟨s, hs, rfl⟩)⟩
  have hw₁_bdd := hw_bdd (fun _ ↦ le_max_left _ _)
  have hw₂_bdd := hw_bdd (fun _ ↦ le_max_right _ _)
  have hw_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ (δ r).1) volume 0 s ∧
      IntervalIntegrable (fun r ↦ (δ r).2) volume 0 s :=
        fun s hs ↦ intervalIntegrable_fst_snd (hδ_int s hs)
  refine ⟨⟨unperturbedGenTraj A B₀ S h M τ (fun s ↦ (δ s).1) (fun s ↦ (δ s).2) x₀,
      unperturbedGenTraj_zero A B₀ S M τ _ _ x₀ hh_pos, ?_⟩,
    fun x₁ x₂ h10 h20 hx₁ hx₂ ↦ ?_, fun x _ hx t ht ↦ ?_⟩
  · have hsol := isCtSol_unperturbedGenTraj A B₀ M τ (fun s ↦ (δ s).1) (fun s ↦ (δ s).2) x₀ hS
      (exp_measurable_entries A hτ_meas h) (exp_norm_bound_of_range A hτ_range) hτ_meas hτh
      (fun s hs ↦ (hw_int s hs).1) (fun s hs ↦ (hw_int s hs).2)
    dsimp only at hsol; rwa [genControl_eq_ctControlCompensated] at hsol
  · rw [← genControl_eq_ctControlCompensated] at hx₁ hx₂
    exact genControl_sol_unique A B₀ M τ _ _ x₁ x₂ hS (exp_measurable_entries A hτ_meas h)
      (exp_norm_bound_of_range A hτ_range) hτ_meas hτh (fun s hs ↦ (hw_int s hs).2)
      (h10.trans h20.symm) hx₁ hx₂
  · exact (ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS hn hctrl hS hτ_meas hτ_range hh
      (by simpa only [add_zero] using hx) (fun s hs ↦ (hw_int s hs).2) hw₁_bdd hw₂_bdd
      (fun _ _ ↦ by simp) t ht).trans ((mul_le_mul_of_nonneg_left (add_le_add
      (intervalSupNorm_fst_le_prod hw₁_bdd hw₂_bdd (sub_nonneg.mpr ht) (by linarith))
      (intervalSupNorm_snd_le_prod hw₁_bdd hw₂_bdd (sub_nonneg.mpr ht) (by linarith)))
      (ctCompDeltaGain_nonneg A B₀ 0 S τM hh_pos.le)).trans_eq (by ring))

/-- **Remark 7 (noise-free fixed-time stabilization)**: `x(t) = 0` and
`ctControlCompensated ... t = 0` for all `t ≥ 3 * h` when `dB = 0`, `f = 0`, `w₁ = 0`, `w₂ = 0`. -/
theorem ctRemark7_knownFastVaryingDelay_noise_free {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM : ℝ} {τ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A B₀ (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x 0)) 0 0 x) :
    ∀ t : ℝ, 3 * h ≤ t →
      x t = 0 ∧ ctControlCompensated A B₀ S h τ (ctMeasVarying τ x 0) t = 0 := by
  have hh_pos := hS.pos_h; have h3h : 0 < 3 * h := by positivity
  have hx0 : ∀ t : ℝ, 3 * h ≤ t → x t = 0 := fun t ht ↦ by
    have hbound := ctRemark7_knownFastVaryingDelay_unperturbed_fixedTimeISS_three_mul hn hctrl hS
      hτ_meas hτ_range hh (by simpa only [add_zero] using hx) (fun _ _ ↦ IntervalIntegrable.zero)
      (IsLocallyBoundedOnIci.of_bdd (C := 0) (fun _ _ ↦ by simp))
      (IsLocallyBoundedOnIci.of_bdd (C := 0) (fun _ _ ↦ by simp)) (fun _ _ ↦ by simp) t ht
    rw [le_antisymm (intervalSupNorm_le (by linarith) fun _ _ ↦ by simp)
      (intervalSupNorm_nonneg _ _ _), add_zero,
        mul_zero] at hbound; exact norm_le_zero_iff.mp hbound
  intro t ht; refine ⟨hx0 t ht, ?_⟩; obtain ⟨hl_lo, hl_hi⟩ :=
    floor_three_mul_bounds hh_pos (by linarith)
  set l := Nat.floor (t / (3 * h))
  have h1l : 1 ≤ l := Nat.le_floor ((le_div_iff₀ h3h).mpr (by push_cast; linarith))
  rcases le_or_gt t (((3 * l + 2 : ℕ) : ℝ) * h) with hwait | hact
  · exact ctControlCompensated_eq_zero_of_mem_Icc A B₀ S τ _ hh_pos ⟨hl_lo, hwait⟩
  · have hdel : 3 * h ≤ t - h - τ (t - h) := by
      have h3lh : 3 * h ≤ ((3 * l : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 3 h1l) hh_pos.le
      have : ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h - h - h := by
        push_cast; ring_nf; rfl
      linarith [(hτ_range (t - h)).2, hh]
    rw [ctControlCompensated_eq_block_measVarying A B₀ τ x 0 hS ⟨hact, hl_hi.le⟩, hx0 _ hdel,
      Pi.zero_apply, add_zero, matMulVec_zero, smul_zero]

/-- **Remark 7 (`\label{remark_tv_delay}`, `paper.tex:915-920`, non-nilpotent uncompensated
witness)**: for the `2 × 2` double integrator (`h = 1`, `S = ctWeight 1`) with
`τ(u) = if u < 3 / 2 then 1 else 0`, neither `Δ_uncomp` nor `exp(3 A) * Δ_uncomp` is
nilpotent. -/
theorem ctRemark7_uncompensated_not_nilpotent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := integratorChainA 2
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := integratorChainB 2
    let S : ℝ → ℝ := ctWeight 1
    let τ : ℝ → ℝ := fun u ↦ if u < 3 / 2 then 1 else 0
    let Δ_uncomp : Matrix (Fin 2) (Fin 2) ℝ :=
      1 - ∫ s in (2 : ℝ)..3,
        (S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))) *
          (ctGramian A B₀ S 1)⁻¹ * NormedSpace.exp ((-τ (s - 1)) • A)
    Matrix.IsControllable A B₀ ∧ A ^ 2 = 0 ∧ A ≠ 0 ∧ IsAdmissibleWeight 1 S ∧
      Measurable τ ∧ (∀ u : ℝ, 0 ≤ τ u ∧ τ u ≤ 1) ∧
      ∀ k : ℕ, 1 ≤ k → Δ_uncomp ^ k ≠ 0 ∧ (NormedSpace.exp ((3 : ℝ) • A) * Δ_uncomp) ^ k ≠ 0 := by
  intro A B₀ S τ Δ_uncomp
  have hA2 : A ^ 2 = 0 := integratorChainA_pow_self 2
  have hA_ne : A ≠ 0 := by
    simpa only [Nat.reduceSub, pow_one] using integratorChainA_pow_pred_ne_zero (n :=
      2) (by norm_num)
  have hctrl := isControllable_integratorChain 2; have hS := isAdmissibleWeight_ctWeight one_pos
  have hτ_meas : Measurable τ := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const
  have hτ_rng : ∀ u : ℝ, 0 ≤ τ u ∧ τ u ≤ 1 := fun u ↦ by dsimp only [τ]; split_ifs <;> norm_num
  have hexp_nil : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), M ^ 2 = 0 →
      ∀ r : ℝ, NormedSpace.exp (r • M) = 1 + r • M := fun M hM2 r ↦ by
    rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      have hk2 : 2 ≤ k := by rw [Finset.mem_range] at hk; omega
      rw [← Nat.add_sub_of_le hk2, pow_add, smul_pow, hM2, smul_zero, zero_mul, smul_zero],
      Finset.sum_range_succ, Finset.sum_range_one]; simp
  have hexp_smul := hexp_nil A hA2
  have hexpT_smul := hexp_nil Aᵀ (by rw [← Matrix.transpose_pow, hA2, Matrix.transpose_zero])
  let Q := fun s ↦ S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))
  have hQ_eq : ∀ s : ℝ, Q s = S s • Matrix.of ![![s ^ 2, -s], ![-s, 1]] := fun s ↦ by
    dsimp only [Q]; rw [hexp_smul, hexpT_smul]; congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B₀, integratorChainA_apply, integratorChainB_apply, Matrix.mul_apply,
        Fin.sum_univ_two]; ring
  have hS_cont : Continuous S := continuous_ctWeight 1
  have hQ_cont : Continuous Q := hS_cont.smul (continuousOn_univ.mp (continuousOn_matMul_fv
    (continuousOn_matMul_fv (continuousOn_matMul_fv ((continuous_exp_smul A).comp
      continuous_neg).continuousOn continuousOn_const) continuousOn_const)
    ((continuous_exp_smul Aᵀ).comp continuous_neg).continuousOn))
  have hS_pt : ∀ {q : ℝ}, 0 < q → q < Real.pi →
      0 < S ((q + ((2 : ℕ) : ℝ) * Real.pi) / Real.pi) := fun {q} hq0 hqp ↦ by
    dsimp only [S]; rw [ctWeight_def, div_one, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.sin_add_nat_mul_pi, neg_one_sq, one_mul]
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hq0 hqp)
  have hS_9_4 : 0 < S (9 / 4) := (show (Real.pi / 4 + ((2 : ℕ) : ℝ) * Real.pi) / Real.pi = 9 / 4
    by push_cast; field_simp; ring) ▸ hS_pt (q :=
      Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
  have hS_11_4 : 0 < S (11 / 4) := (show (3 * Real.pi / 4 + ((2 : ℕ) : ℝ) * Real.pi) / Real.pi =
      11 / 4 by push_cast; field_simp; ring) ▸ hS_pt (q := 3 * Real.pi / 4) (by positivity)
      (by linarith [Real.pi_pos])
  let a₁ := ∫ s in (2 : ℝ)..(5 / 2), S s; let b₁ := ∫ s in (2 : ℝ)..(5 / 2), s * S s
  let a₂ := ∫ s in (5 / 2)..3, S s; let b₂ := ∫ s in (5 / 2)..3, s * S s
  let μ₁ := ∫ s in (2 : ℝ)..(5 / 2), (5 / 2 - s) * S s
  let μ₂ := ∫ s in (5 / 2)..3, (s - 5 / 2) * S s
  have ha1_pos : 0 < a₁ := intervalIntegral.integral_pos (by norm_num) hS_cont.continuousOn
    (fun s _ ↦ ctWeight_nonneg 1 s) ⟨9 / 4, ⟨by norm_num, by norm_num⟩, hS_9_4⟩
  have ha2_nn : 0 ≤ a₂ :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ ctWeight_nonneg 1 s
  have hμ1_pos : 0 < μ₁ := intervalIntegral.integral_pos (by norm_num)
    ((continuous_const.sub continuous_id).mul hS_cont).continuousOn
    (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.2) (ctWeight_nonneg 1 s))
    ⟨9 / 4, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) hS_9_4⟩
  have hμ2_pos : 0 < μ₂ := intervalIntegral.integral_pos (by norm_num)
    ((continuous_id.sub continuous_const).mul hS_cont).continuousOn
    (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.1.le) (ctWeight_nonneg 1 s))
    ⟨11 / 4, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) hS_11_4⟩
  have hμ_lin : ∀ u v : ℝ, (∫ s in u..v, (5 / 2 - s) * S s) = (5 / 2) * (∫ s in u..v, S s) -
      ∫ s in u..v, s * S s := fun u v ↦ by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (5 / 2) * S s) volume u v :=
      (hS_cont.intervalIntegrable u v).const_mul (5 / 2)
    have h2 : IntervalIntegrable (fun s : ℝ ↦ s * S s) volume u v :=
      (continuous_id.mul hS_cont : Continuous fun s : ℝ ↦ s * S s).intervalIntegrable u v
    rw [show (fun s : ℝ ↦ (5 / 2 - s) * S s) = fun s ↦ (5 / 2) * S s - s * S s by funext s; ring,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hμ1_eq : μ₁ = (5 / 2) * a₁ - b₁ := hμ_lin 2 (5 / 2)
  have hμ2_eq : μ₂ = b₂ - (5 / 2) * a₂ := by
    dsimp only [μ₂, a₂, b₂]; have h := hμ_lin (5 / 2) 3
    rw [show (fun s : ℝ ↦ (s - 5 / 2) * S s) = fun s ↦ -((5 / 2 - s) * S s) by funext s; ring,
      intervalIntegral.integral_neg, h]; ring
  let Wc := ctGramian A B₀ S 1
  have hWc_def : Wc = ∫ s in (2 : ℝ)..3, Q s := by
    dsimp only [Wc, Q]; rw [ctGramian_def, Matrix.weightedControllabilityGramian_def]; simp
  have hWc_det : 0 < Wc.det := (posDef_ctGramian_of_isControllable hctrl hS).det_pos
  let G := fun s ↦ Q s * Wc⁻¹ * NormedSpace.exp ((-τ (s - 1)) • A)
  have hright : ∀ {a b : ℝ} (K : Matrix (Fin 2) (Fin 2) ℝ),
      (G =ᶠ[ae (volume.restrict (Set.uIoc a b))] fun s ↦ Q s * K) →
      IntervalIntegrable G volume a b ∧ ∫ s in a..b, G s = (∫ s in a..b, Q s) * K := by
    intro a b K hK; let R := (LinearMap.mulRight ℝ K).toContinuousLinearMap
    have hQi := hQ_cont.intervalIntegrable (μ := volume) a b
    have hKi : IntervalIntegrable (fun s ↦ Q s * K) volume a b :=
      ⟨R.integrable_comp hQi.1, R.integrable_comp hQi.2⟩
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hK)]
    exact ⟨hKi.congr_ae (hK.mono fun _ hs ↦ hs.symm), R.intervalIntegral_comp_comm hQi⟩
  obtain ⟨hG1_int, hG1_eq⟩ := hright (a := 2) (b := 5 / 2) (Wc⁻¹ * (1 + (-1 : ℝ) • A)) (by
    rw [Set.uIoc_of_le (by norm_num)]
    refine ((ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae (ae_iff.mpr (by simp :
      volume {s : ℝ | ¬s ≠ (5 / 2 : ℝ)} = 0)))).mono fun s hs ↦ ?_; dsimp only [G, τ]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (by linarith [lt_of_le_of_ne hs.1.2 hs.2]) hnot),
      hexp_smul, Matrix.mul_assoc])
  obtain ⟨hG2_int, hG2_eq⟩ := hright (a := 5 / 2) (b := 3) Wc⁻¹ (by
    rw [Set.uIoc_of_le (by norm_num)]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_; dsimp only [G, τ]
    rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr (by linarith [hs.1]))),
      neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one])
  let I₁ := ∫ s in (2 : ℝ)..(5 / 2), Q s; let I₂ := ∫ s in (5 / 2)..3, Q s
  have hI12 : I₁ + I₂ = Wc := hWc_def ▸ intervalIntegral.integral_add_adjacent_intervals
    (hQ_cont.intervalIntegrable 2 (5 / 2)) (hQ_cont.intervalIntegrable (5 / 2) 3)
  have hΔ_eq : Δ_uncomp = I₁ * Wc⁻¹ * A := by
    rw [show Δ_uncomp = 1 - ((∫ s in (2 : ℝ)..(5 / 2), G s) + ∫ s in (5 / 2)..3, G s) from by
        rw [intervalIntegral.integral_add_adjacent_intervals hG1_int hG2_int],
      hG1_eq, hG2_eq, ← Matrix.mul_assoc I₁, show I₁ * Wc⁻¹ * (1 + (-1 : ℝ) • A) + I₂ * Wc⁻¹ =
        (I₁ + I₂) * Wc⁻¹ - I₁ * Wc⁻¹ * A by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_one_smul, Matrix.add_mul]; abel,
      hI12, ctGramian_mul_inv hctrl hS]; abel
  have hI_ent : ∀ {u v : ℝ}, ((∫ s in u..v, Q s) 1 0 = -(∫ s in u..v, s * S s)) ∧
      ((∫ s in u..v, Q s) 1 1 = ∫ s in u..v, S s) := fun {u v} ↦
    ⟨by rw [integral_matrix_apply Q (hQ_cont.intervalIntegrable u v) 1 0,
      ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [hQ_eq]; simp; ring,
     by rw [integral_matrix_apply Q (hQ_cont.intervalIntegrable u v) 1 1]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [hQ_eq]; simp⟩
  have hI1_10 : I₁ 1 0 = -b₁ := (hI_ent (u := 2) (v := 5 / 2)).1
  have hI1_11 : I₁ 1 1 = a₁ := (hI_ent (u := 2) (v := 5 / 2)).2
  have hI2_10 : I₂ 1 0 = -b₂ := (hI_ent (u := 5 / 2) (v := 3)).1
  have hI2_11 : I₂ 1 1 = a₂ := (hI_ent (u := 5 / 2) (v := 3)).2
  have hIW_pos : 0 < (I₁ * Wc⁻¹) 1 0 := by
    have hWc10 : Wc 1 0 = -(b₁ + b₂) := by
      rw [← hI12, Matrix.add_apply, hI1_10, hI2_10]; ring
    have hWc11 : Wc 1 1 = a₁ + a₂ := by
      rw [← hI12, Matrix.add_apply, hI1_11, hI2_11]
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, hI1_10, hI1_11, hWc10, hWc11]
    rw [show (-b₁) * (a₁ + a₂) + a₁ * -(-(b₁ + b₂)) = a₁ * μ₂ + a₂ * μ₁ by
      rw [hμ1_eq, hμ2_eq]; ring]
    exact mul_pos (inv_pos.mpr hWc_det) (by positivity)
  have hΔ_10 : Δ_uncomp 1 0 = 0 := by
    rw [hΔ_eq, Matrix.mul_apply, Fin.sum_univ_two]; simp [A, integratorChainA_apply]
  have hΔ_11 : Δ_uncomp 1 1 = (I₁ * Wc⁻¹) 1 0 := by
    rw [hΔ_eq, Matrix.mul_apply, Fin.sum_univ_two]; simp [A, integratorChainA_apply]
  let F_uncomp := NormedSpace.exp ((3 : ℝ) • A) * Δ_uncomp
  have hF_10 : F_uncomp 1 0 = 0 := by
    dsimp only [F_uncomp]; rw [hexp_smul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [A, integratorChainA_apply, hΔ_10]
  have hF_11 : F_uncomp 1 1 = (I₁ * Wc⁻¹) 1 0 := by
    dsimp only [F_uncomp]; rw [hexp_smul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [A, integratorChainA_apply, hΔ_11]
  have hpow_diag : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ),
      M 1 0 = 0 → (M ^ k) 1 0 = 0 ∧ (M ^ k) 1 1 = (M 1 1) ^ k := fun M k h10 ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, ih.1, ih.2, h10]; exact ⟨by ring, by ring⟩
  refine ⟨hctrl, hA2, hA_ne, hS, hτ_meas, hτ_rng, fun k _ ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · have := (hpow_diag Δ_uncomp k hΔ_10).2 ▸ hΔ_11 ▸ pow_pos hIW_pos k
    have hz := congr_fun (congr_fun h0 1) 1; simp at hz; linarith
  · have := (hpow_diag F_uncomp k hF_10).2 ▸ hF_11 ▸ pow_pos hIW_pos k
    have hz := congr_fun (congr_fun h0 1) 1; simp at hz; linarith

end CompensatedFastVaryingDelay

end Papers.arxiv_2607_24595
