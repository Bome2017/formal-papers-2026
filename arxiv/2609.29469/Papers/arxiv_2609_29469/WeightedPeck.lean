module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2609_29469.RealBasis

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_29469.ApproxBounds
import Papers.arxiv_2609_29469.BalanceBox

/-!
# Weighted Peck's Theorem for Comparable Logarithmic Savings

Formalization of admissible weight tuples `IsAdmissible`, the weighted simultaneous Diophantine
approximation theorem `thm.Weighted` (`\eqref{eqn.WeightCond}`, `\eqref{eqn.Weighted}`), and its
equal-weights specialization recovering Peck's theorem for large `T` from Sections 1 and 5 of
Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.IsAdmissible`: admissibility predicate for weight functions
  `f : Fin (d - 1) → ℝ → ℝ` requiring `f i T ≥ 1` and `∏ i, f i T = Real.log T` for all
  `T ≥ 3`, with `isAdmissible_def` and `isAdmissible_iff`.
* `Papers.arxiv_2609_29469.isAdmissible_equal_rpow`: admissibility of the uniform logarithmic
  savings `T ↦ (Real.log T) ^ (1 / (d - 1))` for `d ≥ 2`.
* `Papers.arxiv_2609_29469.weighted_peck`: Theorem `thm.Weighted`, establishing Peck's weighted
  approximation inequalities whenever `max_i f_i(T) ≤ c min_i f_i(T)^2` and `T ≥ T₀`.
* `Papers.arxiv_2609_29469.weighted_peck_equal_rpow`: equal-weight specialization of
  `weighted_peck` recovering the conclusion of Peck's theorem for `T ≥ T₀`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (line 114): `IsAdmissible`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (`thm.Weighted`, `\eqref{eqn.WeightCond}`,
  `\eqref{eqn.Weighted}`, lines 130–142) and Section 5 (lines 460–505): `weighted_peck`,
  `isAdmissible_equal_rpow`, `weighted_peck_equal_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29469

section Admissible

/-- A tuple of weight functions `f : Fin (d - 1) → ℝ → ℝ` is *admissible* if for every `T ≥ 3`,
`f i T ≥ 1` for all `i` and `∏ i, f i T = Real.log T`. -/
@[expose] def IsAdmissible {d : ℕ} (f : Fin (d - 1) → ℝ → ℝ) : Prop :=
  ∀ T ≥ (3 : ℝ), (∀ i : Fin (d - 1), 1 ≤ f i T) ∧ ∏ i : Fin (d - 1), f i T = Real.log T

/-- Definitional characterization of `IsAdmissible`. -/
theorem isAdmissible_def {d : ℕ} (f : Fin (d - 1) → ℝ → ℝ) :
    IsAdmissible f ↔
      ∀ T ≥ (3 : ℝ), (∀ i : Fin (d - 1), 1 ≤ f i T) ∧ ∏ i : Fin (d - 1), f i T = Real.log T :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissible_iff {d : ℕ} (f : Fin (d - 1) → ℝ → ℝ) :
    IsAdmissible f ↔
      ∀ T ≥ (3 : ℝ), (∀ i : Fin (d - 1), 1 ≤ f i T) ∧ ∏ i : Fin (d - 1), f i T = Real.log T :=
  Iff.rfl

private lemma one_le_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexpT : Real.exp 1 < T := lt_of_lt_of_le hexp3 hT
  have hlog : 1 < Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexpT
  exact hlog.le

private lemma pow_one_div_sub_one_real {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 2 ≤ d) :
    (x ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) = x := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hcast, one_div_mul_cancel hd1_pos.ne', Real.rpow_one]

/-- For `d ≥ 2`, splitting `log T` equally among the `d - 1` coordinates via
`T ↦ (Real.log T) ^ (1 / (d - 1))` defines an admissible weight tuple. -/
theorem isAdmissible_equal_rpow {d : ℕ} (hd : 2 ≤ d) :
    IsAdmissible (fun (_ : Fin (d - 1)) (T : ℝ) ↦ (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  intro T hT
  have hlog1 : 1 ≤ Real.log T := one_le_log_of_three_le hT
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨fun _ ↦ Real.one_le_rpow hlog1 (by positivity), ?_⟩
  rw [Finset.prod_const, Finset.card_fin]
  exact pow_one_div_sub_one_real (by linarith) hd

end Admissible

section WeightedPeck

private lemma fmin_le_fmax_of_admissible {d : ℕ} (hd : 2 ≤ d)
    {f : Fin (d - 1) → ℝ → ℝ} (hf : IsAdmissible f) {T : ℝ} (hT : 3 ≤ T) :
    let hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let fmin := Finset.univ.inf' hne (fun i : Fin (d - 1) ↦ f i T)
    let fmax := Finset.univ.sup' hne (fun i : Fin (d - 1) ↦ f i T)
    1 ≤ fmin ∧
      (∀ i : Fin (d - 1), fmin ≤ f i T ∧ f i T ≤ fmax) ∧
      (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ fmax := by
  intro hne fmin fmax
  obtain ⟨hf1, hfprod⟩ := (isAdmissible_iff f).mp hf T hT
  have hfmin_ge : 1 ≤ fmin := (Finset.le_inf'_iff hne (fun i ↦ f i T)).mpr fun i _ ↦ hf1 i
  have hf_bounds : ∀ i : Fin (d - 1), fmin ≤ f i T ∧ f i T ≤ fmax := fun i ↦
    ⟨Finset.inf'_le (fun i ↦ f i T) (Finset.mem_univ i),
      Finset.le_sup' (fun i ↦ f i T) (Finset.mem_univ i)⟩
  have hfmax_pos : 0 < fmax :=
    lt_of_lt_of_le one_pos
      (hfmin_ge.trans ((hf_bounds ⟨0, by omega⟩).1.trans (hf_bounds ⟨0, by omega⟩).2))
  have hlog_le_pow : Real.log T ≤ fmax ^ (d - 1) := by
    calc Real.log T
        = ∏ i : Fin (d - 1), f i T := hfprod.symm
      _ ≤ ∏ _i : Fin (d - 1), fmax :=
          Finset.prod_le_prod₀ (fun i _ ↦ (by linarith [hf1 i] : 0 ≤ f i T))
            fun i _ ↦ (hf_bounds i).2
      _ = fmax ^ (d - 1) := by rw [Finset.prod_const, Finset.card_fin]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog_nonneg : 0 ≤ Real.log T := by linarith [one_le_log_of_three_le hT]
  have hrpow_le : (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ fmax := by
    calc (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1))
        ≤ (fmax ^ (d - 1)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
          Real.rpow_le_rpow hlog_nonneg hlog_le_pow (by positivity)
      _ = fmax := by
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hfmax_pos.le, hcast,
            mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
  exact ⟨hfmin_ge, hf_bounds, hrpow_le⟩

private lemma weighted_box_params {d : ℕ} (hd : 2 ≤ d)
    {C' L J c c' : ℝ} (hC' : 2 ≤ C') (hL : 0 < L) (hJ : 0 < J) (hc : 0 < c)
    {f : Fin (d - 1) → ℝ → ℝ} (hf : IsAdmissible f) {T : ℝ} (hT3 : 3 ≤ T) (hTC' : C' ^ 2 ≤ T)
    (hT_grow : c * (max (4 * L * (2 * J) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
        (c' * (2 * J) ^ ((1 : ℝ) / ((d : ℝ) - 1)) + 1)) ^ 2 ≤
      (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hcond :
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin (d - 1) ↦ f i T) ≤
        c * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i : Fin (d - 1) ↦ f i T)) ^ 2) :
    let μ_hi : ℝ := (2 * J) ^ ((1 : ℝ) / ((d : ℝ) - 1))
    let μ : ℝ := (J * Real.log T / Real.log (T / C')) ^ ((1 : ℝ) / ((d : ℝ) - 1))
    let η : Fin (d - 1) → ℝ := fun i ↦ μ / f i T
    let fmin := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin (d - 1) ↦ f i T)
    1 < T / C' ∧
      0 < μ ∧ μ ≤ μ_hi ∧
      max (4 * L * μ_hi) (c' * μ_hi + 1) ≤ fmin ∧
      (∀ i, 0 < η i) ∧
      (∏ i, η i = J / Real.log (T / C')) ∧
      ‖η‖ ≤ μ / fmin ∧
      L * ‖η‖ ≤ 1 / 4 := by
  intro μ_hi μ η fmin
  have hC'_pos : 0 < C' := by linarith
  have hT_pos : 0 < T := by linarith
  have hT_div_gt : 1 < T / C' := by
    rw [one_lt_div hC'_pos]
    nlinarith [hC', hTC']
  have hlogT_ge1 : 1 ≤ Real.log T := one_le_log_of_three_le hT3
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlog_half : (1 / 2 : ℝ) * Real.log T ≤ Real.log (T / C') := by
    have h2log : 2 * Real.log C' ≤ Real.log T := by
      have hpow : Real.log (C' ^ 2) = 2 * Real.log C' := by rw [Real.log_pow, Nat.cast_ofNat]
      rw [← hpow]
      exact Real.log_le_log (sq_pos_of_pos hC'_pos) hTC'
    rw [Real.log_div hT_pos.ne' hC'_pos.ne']
    linarith
  have hlog_div_pos : 0 < Real.log (T / C') := lt_of_lt_of_le (by positivity) hlog_half
  have hlog_div_le : Real.log (T / C') ≤ Real.log T := by
    have hlogC' : 0 < Real.log C' := Real.log_pos (by linarith)
    rw [Real.log_div hT_pos.ne' hC'_pos.ne']
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hratio_ge : J ≤ J * Real.log T / Real.log (T / C') := by
    rw [le_div_iff₀ hlog_div_pos]
    exact mul_le_mul_of_nonneg_left hlog_div_le hJ.le
  have hratio_le : J * Real.log T / Real.log (T / C') ≤ 2 * J := by
    rw [div_le_iff₀ hlog_div_pos]
    calc J * Real.log T = (2 * J) * ((1 / 2 : ℝ) * Real.log T) := by ring
      _ ≤ (2 * J) * Real.log (T / C') := mul_le_mul_of_nonneg_left hlog_half (by positivity)
  have hratio_pos : 0 < J * Real.log T / Real.log (T / C') := lt_of_lt_of_le hJ hratio_ge
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hratio_pos _
  have hμ_le : μ ≤ μ_hi := Real.rpow_le_rpow hratio_pos.le hratio_le (by positivity)
  obtain ⟨hfmin_ge, hf_bounds, hrpow_le_fmax⟩ := fmin_le_fmax_of_admissible hd hf hT3
  let B : ℝ := max (4 * L * μ_hi) (c' * μ_hi + 1)
  have hμ_hi_pos : 0 < μ_hi := Real.rpow_pos_of_pos (by positivity) _
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hB_le_fmin : B ≤ fmin := by
    have hsq : c * B ^ 2 ≤ c * fmin ^ 2 := hT_grow.trans (hrpow_le_fmax.trans hcond)
    have hsq' : B ^ 2 ≤ fmin ^ 2 := le_of_mul_le_mul_left hsq hc
    have hfmin_pos : 0 < fmin := lt_of_lt_of_le one_pos hfmin_ge
    nlinarith [hB_pos, hfmin_pos]
  have hfmin_pos : 0 < fmin := lt_of_lt_of_le one_pos hfmin_ge
  have hη_pos : ∀ i : Fin (d - 1), 0 < η i := fun i ↦
    div_pos hμ_pos (lt_of_lt_of_le one_pos (hfmin_ge.trans (hf_bounds i).1))
  have hη_prod : ∏ i : Fin (d - 1), η i = J / Real.log (T / C') := by
    obtain ⟨-, hfprod⟩ := (isAdmissible_iff f).mp hf T hT3
    have hμ_pow : μ ^ (d - 1) = J * Real.log T / Real.log (T / C') :=
      pow_one_div_sub_one_real hratio_pos.le hd
    calc ∏ i : Fin (d - 1), η i
        = (∏ _i : Fin (d - 1), μ) / ∏ i : Fin (d - 1), f i T := by
          dsimp [η]; exact Finset.prod_div_distrib (fun _ ↦ μ) (fun i ↦ f i T)
      _ = μ ^ (d - 1) / Real.log T := by rw [Finset.prod_const, Finset.card_fin, hfprod]
      _ = (J * Real.log T / Real.log (T / C')) / Real.log T := by rw [hμ_pow]
      _ = J / Real.log (T / C') := by field_simp [hlogT_pos.ne', hlog_div_pos.ne']
  have hη_norm : ‖η‖ ≤ μ / fmin := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hη_pos i)]
    exact div_le_div_of_nonneg_left hμ_pos.le hfmin_pos (hf_bounds i).1
  have hLη : L * ‖η‖ ≤ 1 / 4 := by
    have h4L_le_fmin : 4 * L * μ_hi ≤ fmin := (le_max_left _ _).trans hB_le_fmin
    calc L * ‖η‖
        ≤ L * (μ / fmin) := mul_le_mul_of_nonneg_left hη_norm hL.le
      _ ≤ L * (μ_hi / (4 * L * μ_hi)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ hμ_hi_pos.le hμ_le (by positivity) h4L_le_fmin) hL.le
      _ = 1 / 4 := by field_simp [hL.ne', hμ_hi_pos.ne']
  exact ⟨hT_div_gt, hμ_pos, hμ_le, hB_le_fmin, hη_pos, hη_prod, hη_norm, hLη⟩

private lemma weighted_error_bounds {d : ℕ} (hd : 2 ≤ d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1)
    {L MΨ μ μ_hi c fmin fmax : ℝ} (hL : 0 < L) (hMΨ : 0 < MΨ)
    (hMΨ_bound : ∀ (ξ : conjugateSpace hdim) (i : Fin d),
      |errorMap hdim b (by omega) ξ i| ≤ MΨ * ‖(ξ : Fin d → ℂ)‖)
    {f : Fin (d - 1) → ℝ} (hf_pos : ∀ i, 0 < f i) (hf_le : ∀ i, f i ≤ fmax)
    (hfmin_pos : 0 < fmin) (hcond : fmax ≤ c * fmin ^ 2)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ μ_hi)
    {η : Fin (d - 1) → ℝ} (hη_def : ∀ i, η i = μ / f i) (hη_norm : ‖η‖ ≤ μ / fmin)
    {u : (multiplierRing (basisLattice b))ˣ} (hu_tp : NumberField.IsTotallyPositive (u : K))
    (hY_le : ∀ i, |errorMapTailEquiv hdim b hb0 (by omega)
      (zetaVec (by omega) hdim u) i| ≤ 2 * η i)
    (hζ_norm : ‖((zetaVec (by omega) hdim u : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
      2 * L * ‖η‖)
    (h2Lη : 2 * L * ‖η‖ ≤ 1 / 2) :
    let hd0 : 0 < d := by omega
    let ε := unitDeviation hdim u
    let c' := 2 + 4 * c * MΨ * L ^ 2 * μ_hi
    ‖(ε : Fin d → ℂ)‖ ≤ 1 ∧
      |errorMap hdim b hd0 ε ⟨0, hd0⟩| ≤ MΨ ∧
      ∀ i : Fin (d - 1), |errorMap hdim b hd0 ε ⟨i.val + 1, by omega⟩| ≤ c' * η i := by
  intro hd0 ε c'
  let ζ := zetaVec hd0 hdim u
  let ζc : conjugateSpace hdim := (ζ : conjugateSpace hdim)
  have hζ_le_half : ‖(ζc : Fin d → ℂ)‖ ≤ 1 / 2 := hζ_norm.trans h2Lη
  have hζ_le_one : ‖(ζc : Fin d → ℂ)‖ ≤ 1 := hζ_le_half.trans (by norm_num)
  have hε_norm : ‖(ε : Fin d → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    rw [unitDeviation_eq_exp_zetaVec_sub_one hd0 hdim u hu_tp k]
    have hzk : ‖(ζc : Fin d → ℂ) k‖ ≤ 1 := (norm_le_pi_norm _ k).trans hζ_le_one
    calc ‖Complex.exp ((ζc : Fin d → ℂ) k) - 1‖
        ≤ 2 * ‖(ζc : Fin d → ℂ) k‖ := Complex.norm_exp_sub_one_le hzk
      _ ≤ 2 * (1 / 2) := by gcongr; exact (norm_le_pi_norm _ k).trans hζ_le_half
      _ = 1 := by norm_num
  have hε0 : |errorMap hdim b hd0 ε ⟨0, hd0⟩| ≤ MΨ := by
    calc |errorMap hdim b hd0 ε ⟨0, hd0⟩|
        ≤ MΨ * ‖(ε : Fin d → ℂ)‖ := hMΨ_bound ε ⟨0, hd0⟩
      _ ≤ MΨ * 1 := mul_le_mul_of_nonneg_left hε_norm hMΨ.le
      _ = MΨ := mul_one _
  have hdiff_norm : ‖((ε - ζc : conjugateSpace hdim) : Fin d → ℂ)‖ ≤ ‖(ζc : Fin d → ℂ)‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun k ↦ ?_
    have hzk : ‖(ζc : Fin d → ℂ) k‖ ≤ 1 := (norm_le_pi_norm _ k).trans hζ_le_one
    have hzk_norm : ‖(ζc : Fin d → ℂ) k‖ ≤ ‖(ζc : Fin d → ℂ)‖ := norm_le_pi_norm _ k
    have hsub : ((ε - ζc : conjugateSpace hdim) : Fin d → ℂ) k =
        Complex.exp ((ζc : Fin d → ℂ) k) - 1 - (ζc : Fin d → ℂ) k := by
      rw [Submodule.coe_sub, Pi.sub_apply, unitDeviation_eq_exp_zetaVec_sub_one hd0 hdim u hu_tp k]
    rw [hsub]
    calc ‖Complex.exp ((ζc : Fin d → ℂ) k) - 1 - (ζc : Fin d → ℂ) k‖
        ≤ ‖(ζc : Fin d → ℂ) k‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hzk
      _ ≤ ‖(ζc : Fin d → ℂ)‖ ^ 2 := by gcongr
  have htail : ∀ i : Fin (d - 1),
      |errorMap hdim b hd0 ε ⟨i.val + 1, by omega⟩| ≤ c' * η i := by
    intro i
    have hsplit : ε = ζc + (ε - ζc) := (add_sub_cancel ζc ε).symm
    have hlin : errorMap hdim b hd0 ε ⟨i.val + 1, by omega⟩ =
        errorMap hdim b hd0 ζc ⟨i.val + 1, by omega⟩ +
          errorMap hdim b hd0 (ε - ζc) ⟨i.val + 1, by omega⟩ := by
      conv_lhs => rw [hsplit]
      rw [map_add, Pi.add_apply]
    have hfirst : |errorMap hdim b hd0 ζc ⟨i.val + 1, by omega⟩| ≤ 2 * η i := by
      have heq : errorMap hdim b hd0 ζc ⟨i.val + 1, by omega⟩ =
          errorMapTailEquiv hdim b hb0 hd0 ζ i := by
        rw [errorMapTailEquiv_apply, errorMapTail_apply]
      rw [heq]
      exact hY_le i
    have hinv_sq : 1 / fmin ^ 2 ≤ c / f i := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hfmin_pos) (hf_pos i)]
      nlinarith [hf_le i, hcond]
    have hsecond : |errorMap hdim b hd0 (ε - ζc) ⟨i.val + 1, by omega⟩| ≤
        (4 * c * MΨ * L ^ 2 * μ_hi) * η i := by
      calc |errorMap hdim b hd0 (ε - ζc) ⟨i.val + 1, by omega⟩|
          ≤ MΨ * ‖((ε - ζc : conjugateSpace hdim) : Fin d → ℂ)‖ :=
            hMΨ_bound (ε - ζc) ⟨i.val + 1, by omega⟩
        _ ≤ MΨ * ‖(ζc : Fin d → ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_left hdiff_norm hMΨ.le
        _ ≤ MΨ * (2 * L * ‖η‖) ^ 2 := by gcongr
        _ = 4 * MΨ * L ^ 2 * ‖η‖ ^ 2 := by ring
        _ ≤ 4 * MΨ * L ^ 2 * (μ / fmin) ^ 2 := by
            gcongr
        _ = (4 * MΨ * L ^ 2 * μ ^ 2) * (1 / fmin ^ 2) := by ring
        _ ≤ (4 * MΨ * L ^ 2 * μ ^ 2) * (c / f i) := by
            gcongr
        _ = (4 * c * MΨ * L ^ 2 * μ) * (μ / f i) := by ring
        _ = (4 * c * MΨ * L ^ 2 * μ) * η i := by rw [← hη_def i]
        _ ≤ (4 * c * MΨ * L ^ 2 * μ_hi) * η i := by
            have hηi_nonneg : 0 ≤ η i := by rw [hη_def i]; exact div_nonneg hμ_pos.le (hf_pos i).le
            gcongr
            have hc0 : 0 ≤ c := by
              have hfmax_pos : 0 < fmax := lt_of_lt_of_le (hf_pos i) (hf_le i)
              nlinarith [sq_pos_of_pos hfmin_pos, hcond, hfmax_pos]
            positivity
    calc |errorMap hdim b hd0 ε ⟨i.val + 1, by omega⟩|
        ≤ |errorMap hdim b hd0 ζc ⟨i.val + 1, by omega⟩| +
            |errorMap hdim b hd0 (ε - ζc) ⟨i.val + 1, by omega⟩| := by
          rw [hlin]
          exact abs_add_le _ _
      _ ≤ 2 * η i + (4 * c * MΨ * L ^ 2 * μ_hi) * η i := add_le_add hfirst hsecond
      _ = c' * η i := by dsimp [c']; ring
  exact ⟨hε_norm, hε0, htail⟩

private lemma distInt_of_weighted_unit {d : ℕ} (hd : 2 ≤ d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1)
    {α : Fin d → ℝ} (hsucc : ∀ i : Fin d, (b i.succ : ℝ) = α i)
    {C' MΨ c' μ μ_hi fmin T : ℝ} (hC' : 0 < C') (hMΨ : 0 < MΨ) (hc' : 0 < c')
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ μ_hi) (hfmin_pos : 0 < fmin) (hc'μ_lt : c' * μ_hi < fmin)
    {f : Fin (d - 1) → ℝ} (hf_ge : ∀ i, fmin ≤ f i)
    {η : Fin (d - 1) → ℝ} (hη_def : ∀ i, η i = μ / f i)
    {u : (multiplierRing (basisLattice b))ˣ} (hu_gt1 : (1 : ℝ) < (u : K))
    (hu_le_TC' : ((u : K) : ℝ) ≤ T / C')
    (hq_abs : |(approxDen hdim b (by omega) u : ℝ)| ≤ C' * ((u : K) : ℝ))
    (hε0 : |errorMap hdim b (by omega) (unitDeviation hdim u) ⟨0, by omega⟩| ≤ MΨ)
    (hε_tail : ∀ i : Fin (d - 1), |errorMap hdim b (by omega)
      (unitDeviation hdim u) ⟨i.val + 1, by omega⟩| ≤ c' * η i) :
    let C : ℝ := C' ^ ((1 : ℝ) / d) * max (1 + MΨ) (c' * μ_hi)
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
      ∀ i : Fin (d - 1),
        Real.distInt ((n : ℝ) * α ⟨i.val + 1, by omega⟩) ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / d) / f i := by
  intro C
  have hd0 : 0 < d := by omega
  have hu_pos : (0 : ℝ) < (u : K) := zero_lt_one.trans hu_gt1
  have hurpow_pos : 0 < ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := Real.rpow_pos_of_pos hu_pos _
  have hurpow_le_one : ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu_gt1.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
  have hf_pos : ∀ i : Fin (d - 1), 0 < f i := fun i ↦ lt_of_lt_of_le hfmin_pos (hf_ge i)
  have hμ_hi_pos : 0 < μ_hi := lt_of_lt_of_le hμ_pos hμ_le
  have hq_ne : approxDen hdim b hd0 u ≠ 0 := by
    refine approx_den_ne_zero hdim hu_gt1 fun j hj ↦ ?_
    have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    let i : Fin (d - 1) := ⟨j.val - 1, by omega⟩
    have hij : (⟨i.val + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp [i]; omega)
    have herr := approx_error_eq_errorMap hdim hb0 (hd := hd0) u hu_gt1 j
    simp only [hj, ↓reduceIte, zero_add] at herr
    have htail_j : |errorMap hdim b hd0 (unitDeviation hdim u) j| ≤ c' * η i := by
      rw [← hij]
      exact hε_tail i
    calc |(approxNum hdim b hd0 u j : ℝ) - (approxDen hdim b hd0 u : ℝ) * (b j.succ : ℝ)|
        = ((u : K) : ℝ) ^ (-(1 : ℝ) / d) *
            |errorMap hdim b hd0 (unitDeviation hdim u) j| := by
          rw [herr, abs_mul, abs_of_pos hurpow_pos]
      _ ≤ 1 * (c' * η i) := mul_le_mul hurpow_le_one htail_j (abs_nonneg _) zero_le_one
      _ = c' * (μ / f i) := by rw [hη_def i]; ring
      _ ≤ c' * (μ_hi / fmin) := by
          gcongr
          exact hf_ge i
      _ = (c' * μ_hi) / fmin := by ring
      _ < 1 := (div_lt_one hfmin_pos).mpr hc'μ_lt
  obtain ⟨hn_pos, hn_abs, hdist⟩ := distInt_mul_natAbs_le hq_ne (approxNum hdim b hd0 u) α
  let n : ℕ := (approxDen hdim b hd0 u).natAbs
  have hn_real_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_le_T : (n : ℝ) ≤ T := by
    calc (n : ℝ)
        = |(approxDen hdim b hd0 u : ℝ)| := hn_abs
      _ ≤ C' * ((u : K) : ℝ) := hq_abs
      _ ≤ C' * (T / C') := mul_le_mul_of_nonneg_left hu_le_TC' hC'.le
      _ = T := mul_div_cancel₀ _ hC'.ne'
  have hurpow_le_n :
      ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
    have hn_div : (n : ℝ) / C' ≤ ((u : K) : ℝ) :=
      (div_le_iff₀' hC').mpr (hn_abs.symm ▸ hq_abs)
    have hexp_d : -(1 : ℝ) / d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)
    have hr := Real.rpow_le_rpow_of_nonpos (div_pos hn_real_pos hC') hn_div hexp_d
    have hsplit : ((n : ℝ) / C') ^ (-(1 : ℝ) / d) =
        C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
      rw [Real.div_rpow hn_real_pos.le hC'.le, div_eq_mul_inv, ← Real.rpow_neg hC'.le,
        neg_div, neg_neg, mul_comm]
    exact hr.trans_eq hsplit
  refine ⟨n, hn_pos, hn_le_T, ?_, fun i ↦ ?_⟩
  · have herr0 := approx_error_eq_errorMap hdim hb0 (hd := hd0) u hu_gt1 ⟨0, hd0⟩
    simp only [↓reduceIte] at herr0
    rw [hsucc ⟨0, hd0⟩] at herr0
    have h1M : |1 + errorMap hdim b hd0 (unitDeviation hdim u) ⟨0, hd0⟩| ≤ 1 + MΨ := by
      calc |1 + errorMap hdim b hd0 (unitDeviation hdim u) ⟨0, hd0⟩|
          ≤ |(1 : ℝ)| + |errorMap hdim b hd0 (unitDeviation hdim u) ⟨0, hd0⟩| :=
            abs_add_le _ _
        _ ≤ 1 + MΨ := by rw [abs_one]; linarith [hε0]
    have habs0 : |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
          (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩| ≤
        (1 + MΨ) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
      rw [herr0, abs_mul, abs_of_pos hurpow_pos]
      calc ((u : K) : ℝ) ^ (-(1 : ℝ) / d) *
            |1 + errorMap hdim b hd0 (unitDeviation hdim u) ⟨0, hd0⟩|
          ≤ ((u : K) : ℝ) ^ (-(1 : ℝ) / d) * (1 + MΨ) :=
            mul_le_mul_of_nonneg_left h1M hurpow_pos.le
        _ = (1 + MΨ) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by ring
    calc Real.distInt ((n : ℝ) * α ⟨0, hd0⟩)
        ≤ |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
            (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩| := hdist ⟨0, hd0⟩
      _ ≤ (1 + MΨ) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := habs0
      _ ≤ (1 + MΨ) * (C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) := by gcongr
      _ = (C' ^ ((1 : ℝ) / d) * (1 + MΨ)) * (n : ℝ) ^ (-(1 : ℝ) / d) := by ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) := by
          dsimp [C]
          gcongr
          exact le_max_left _ _
  · let j : Fin d := ⟨i.val + 1, by omega⟩
    have hj_ne : j ≠ ⟨0, hd0⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp [j] at this
    have herr_j := approx_error_eq_errorMap hdim hb0 (hd := hd0) u hu_gt1 j
    simp only [hj_ne, ↓reduceIte, zero_add] at herr_j
    rw [hsucc j] at herr_j
    have hη_pos_i : 0 ≤ η i := by rw [hη_def i]; exact div_nonneg hμ_pos.le (hf_pos i).le
    have hη_bound : c' * η i ≤ c' * μ_hi / f i := by
      rw [hη_def i, mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le hc'.le) (hf_pos i).le
    calc Real.distInt ((n : ℝ) * α j)
        ≤ |(approxNum hdim b hd0 u j : ℝ) - (approxDen hdim b hd0 u : ℝ) * α j| := hdist j
      _ = ((u : K) : ℝ) ^ (-(1 : ℝ) / d) *
            |errorMap hdim b hd0 (unitDeviation hdim u) j| := by
          rw [herr_j, abs_mul, abs_of_pos hurpow_pos]
      _ ≤ ((u : K) : ℝ) ^ (-(1 : ℝ) / d) * (c' * η i) :=
          mul_le_mul_of_nonneg_left (hε_tail i) hurpow_pos.le
      _ ≤ (C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) * (c' * μ_hi / f i) :=
          mul_le_mul hurpow_le_n hη_bound (mul_nonneg hc'.le hη_pos_i) (by positivity)
      _ = (C' ^ ((1 : ℝ) / d) * (c' * μ_hi)) * (n : ℝ) ^ (-(1 : ℝ) / d) / f i := by ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) / f i := by
          have hC_ge : C' ^ ((1 : ℝ) / d) * (c' * μ_hi) ≤ C :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (hf_pos i).le

/-- **Weighted Peck's theorem (`thm.Weighted`, `\eqref{eqn.WeightCond}`, `\eqref{eqn.Weighted}`)**:
for `d ≥ 2`, a real number field basis `1, α₀, ..., α_{d-1}`, and `c > 0`, there exist `C > 0`
and `T₀ ≥ 3` such that for any admissible `f : Fin (d - 1) → ℝ → ℝ` and any `T ≥ T₀` satisfying
`max_i f i T ≤ c * (min_i f i T) ^ 2`, there is a positive integer `n ≤ T` with
`‖n α₀‖ ≤ C n^{-1/d}` and `‖n α_{i+1}‖ ≤ C n^{-1/d} / f i T` for all `i : Fin (d - 1)`. -/
theorem weighted_peck {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ),
      ∀ (f : Fin (d - 1) → ℝ → ℝ), IsAdmissible f →
      ∀ T ≥ T₀,
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin (d - 1) ↦ f i T) ≤
          c * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i : Fin (d - 1) ↦ f i T)) ^ 2 →
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
          Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
          ∀ i : Fin (d - 1),
            Real.distInt ((n : ℝ) * α ⟨i.val + 1, by omega⟩) ≤
              C * (n : ℝ) ^ (-(1 : ℝ) / d) / f i T := by
  have hd0 : 0 < d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let K := IntermediateField.adjoin ℚ (Set.range α)
  have : NumberField K := hα.numberField
  let b : Module.Basis (Fin (d + 1)) ℚ K := hα.basis
  have hb0 : b 0 = 1 := hα.basis_zero
  have hdim : Module.finrank ℚ K = d + 1 := hα.finrank_eq
  let Λ : Submodule ℤ K := basisLattice b
  obtain ⟨L, hL_pos, J, hJ_pos, hbox⟩ :=
    exists_balanced_unit_box hd hdim Λ (errorMapTailEquiv hdim b hb0 hd0)
  obtain ⟨MΨ, hMΨ_pos, hMΨ⟩ := exists_bound_errorMap hdim b hd0
  obtain ⟨C', hC'2, M_err, -, hbounds⟩ := approx_den_and_error_bounds hdim b hb0 hd0
  have hC'_pos : 0 < C' := by linarith
  let μ_hi : ℝ := (2 * J) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  let c' : ℝ := 2 + 4 * c * MΨ * L ^ 2 * μ_hi
  have hc'_pos : 0 < c' := by positivity
  let B : ℝ := max (4 * L * μ_hi) (c' * μ_hi + 1)
  have htend :
      Filter.Tendsto (fun T : ℝ ↦ (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (div_pos one_pos hd1_pos)).comp Real.tendsto_log_atTop
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (c * B ^ 2))
  let T₀ : ℝ := max (max 3 (C' ^ 2)) T₁
  have hT₀_ge3 : (3 : ℝ) ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  let C : ℝ := C' ^ ((1 : ℝ) / d) * max (1 + MΨ) (c' * μ_hi)
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos hC'_pos _)
      (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  refine ⟨C, hC_pos, T₀, hT₀_ge3, fun f hf T hT hcond ↦ ?_⟩
  have hT3 : 3 ≤ T := hT₀_ge3.trans hT
  have hTC' : C' ^ 2 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT₁_le : T₁ ≤ T := (le_max_right _ _).trans hT
  let μ : ℝ := (J * Real.log T / Real.log (T / C')) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  let η : Fin (d - 1) → ℝ := fun i ↦ μ / f i T
  let fmin := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin (d - 1) ↦ f i T)
  obtain ⟨hT_div_gt, hμ_pos, hμ_le, hB_le_fmin, hη_pos, hη_prod, hη_norm, hLη⟩ :=
    weighted_box_params hd hC'2 hL_pos hJ_pos hc hf hT3 hTC' (hT₁ T hT₁_le) hcond
  obtain ⟨u, hu_tp, hu_gt1, hu_le_TC', hY_le, hζ_norm, h2Lη⟩ :=
    hbox η hT_div_gt hη_pos hη_prod hLη
  obtain ⟨hfmin_ge, hf_bounds, -⟩ := fmin_le_fmax_of_admissible hd hf hT3
  have hfmin_pos : 0 < fmin := lt_of_lt_of_le one_pos hfmin_ge
  have hf_pos : ∀ i : Fin (d - 1), 0 < f i T := fun i ↦
    lt_of_lt_of_le hfmin_pos (hf_bounds i).1
  obtain ⟨hε_norm, hε0, hε_tail⟩ :=
    weighted_error_bounds hd hdim hb0 hL_pos hMΨ_pos hMΨ hf_pos (fun i ↦ (hf_bounds i).2)
      hfmin_pos hcond hμ_pos hμ_le (fun _ ↦ rfl) hη_norm hu_tp hY_le hζ_norm h2Lη
  obtain ⟨-, hq_abs, -, -⟩ := hbounds u hu_gt1 hε_norm
  have hc'μ_lt_fmin : c' * μ_hi < fmin := by
    have h1 : c' * μ_hi + 1 ≤ fmin := (le_max_right _ _).trans hB_le_fmin
    linarith
  exact distInt_of_weighted_unit hd hdim hb0 hα.basis_succ hC'_pos hMΨ_pos hc'_pos hμ_pos hμ_le
    hfmin_pos hc'μ_lt_fmin (fun i ↦ (hf_bounds i).1) (fun _ ↦ rfl) hu_gt1 hu_le_TC'
    hq_abs hε0 hε_tail

/-- Taking all admissible weights equal to `(Real.log T) ^ (1 / (d - 1))` in `weighted_peck`
recovers the simultaneous Diophantine approximation bounds of Peck's theorem for `T ≥ T₀`. -/
theorem weighted_peck_equal_rpow {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ), ∀ T ≥ T₀,
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
        Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
        ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
          Real.distInt ((n : ℝ) * α i) ≤
            C * (n : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
  obtain ⟨C, hC, T₀, hT₀, hwp⟩ := weighted_peck hd hα one_pos
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  let f : Fin (d - 1) → ℝ → ℝ := fun _ T ↦ (Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hf_adm : IsAdmissible f := isAdmissible_equal_rpow hd
  have hT3 : 3 ≤ T := hT₀.trans hT
  have hlog_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hT3)
  obtain ⟨hf1, -⟩ := (isAdmissible_iff f).mp hf_adm T hT3
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup' hne (fun i : Fin (d - 1) ↦ f i T) = f ⟨0, by omega⟩ T :=
    le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun i : Fin (d - 1) ↦ f i T) (Finset.mem_univ ⟨0, by omega⟩))
  have hinf : Finset.univ.inf' hne (fun i : Fin (d - 1) ↦ f i T) = f ⟨0, by omega⟩ T :=
    le_antisymm (Finset.inf'_le (fun i : Fin (d - 1) ↦ f i T) (Finset.mem_univ ⟨0, by omega⟩))
      (Finset.le_inf' hne _ fun _ _ ↦ le_rfl)
  have hcond : Finset.univ.sup' hne (fun i : Fin (d - 1) ↦ f i T) ≤
      1 * (Finset.univ.inf' hne (fun i : Fin (d - 1) ↦ f i T)) ^ 2 := by
    rw [hsup, hinf]
    nlinarith [hf1 ⟨0, by omega⟩]
  obtain ⟨n, hn_pos, hn_le_T, hdist0, hdist_tail⟩ := hwp f hf_adm T hT hcond
  refine ⟨n, hn_pos, hn_le_T, hdist0, fun i hi ↦ ?_⟩
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
  let j : Fin (d - 1) := ⟨i.val - 1, by omega⟩
  have hij : (⟨j.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp [j]; omega)
  have hj_le := hij ▸ hdist_tail j
  have hinv_eq :
      C * (n : ℝ) ^ (-(1 : ℝ) / d) / f j T =
        C * (n : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
    dsimp [f]
    rw [div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le,
      show -(1 / ((d : ℝ) - 1)) = -(1 : ℝ) / ((d : ℝ) - 1) by ring]
  exact hj_le.trans_eq hinv_eq

end WeightedPeck

end Papers.arxiv_2609_29469
