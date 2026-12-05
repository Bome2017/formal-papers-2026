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
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2609_29469.RealBasis

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_29469.ApproxBounds
import Papers.arxiv_2609_29469.Balance

/-!
# Peck's Theorem on Simultaneous Diophantine Approximation

Formalization of Peck's simultaneous Diophantine approximation theorem (`thm.Main`,
`\eqref{eqn.Peck}`) and its corollaries on the logarithmic product liminf and Littlewood's
inequality for real algebraic number field bases from Sections 1 and 3 of Dhanda, Flynn, and
Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.peck_theorem`: Peck's theorem (`thm.Main`, `\eqref{eqn.Peck}`) for
  any real number field basis `1, α₀, ..., α_{d-1}` (`d ≥ 2`).
* `Papers.arxiv_2609_29469.peck_frequently_mul_log_le`: existence of a constant `C > 0` and
  arbitrarily large denominators `n > 1` satisfying `n log n ∏ i, ‖n α_i‖ ≤ C`.
* `Papers.arxiv_2609_29469.peck_liminf_lt_top`: finiteness of the extended-real liminf
  `liminf_{n → ∞} n log n ∏ i, ‖n α_i‖ < ∞`.
* `Papers.arxiv_2609_29469.peck_littlewood`,
  `Papers.arxiv_2609_29469.peck_littlewood_liminf`: the `d = 2` specialization verifying
  Littlewood's inequality and `liminf_{n → ∞} n ‖n α₀‖ ‖n α₁‖ = 0` (`\eqref{eqn.LC}`) for any
  real cubic number field basis `1, α₀, α₁`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (`thm.Main`, `\eqref{eqn.Peck}`, lines
  71–79) and Section 3 (lines 282–323): `peck_theorem`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (lines 58–59, 80–82):
  `peck_frequently_mul_log_le`, `peck_liminf_lt_top`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (`\eqref{eqn.LC}`, lines 66–70, 80–82):
  `peck_littlewood`, `peck_littlewood_liminf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29469

private theorem peck_theorem_large {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    ∃ T₂ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∀ T ≥ T₂, ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
      ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
        Real.distInt ((n : ℝ) * α i) ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let K := IntermediateField.adjoin ℚ (Set.range α)
  have : NumberField K := hα.numberField
  let b : Module.Basis (Fin (d + 1)) ℚ K := hα.basis
  have hb0 : b 0 = 1 := hα.basis_zero
  have hdim : Module.finrank ℚ K = d + 1 := hα.finrank_eq
  let Λ : Submodule ℤ K := basisLattice b
  obtain ⟨C', hC'2, M, hM, hbounds⟩ := approx_den_and_error_bounds hdim b hb0 hd0
  obtain ⟨T₁, hT₁, C₁, hC₁, hbal⟩ := exists_balanced_unit hd hdim Λ
  have hC'0 : 0 < C' := by linarith
  let δ : ℝ := min 1 (1 / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let L₀ : ℝ := max 1 (2 * (C₁ / δ) ^ (d - 1))
  let T₂ : ℝ := max (max (C' ^ 2) (C' * T₁)) (Real.exp L₀)
  have hT₂_ge2 : (2 : ℝ) ≤ T₂ := by
    have h4 : (4 : ℝ) ≤ C' ^ 2 := by nlinarith
    exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  let C : ℝ :=
    max ((M + 1) * C' ^ ((1 : ℝ) / d))
      (M * C₁ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * C' ^ ((1 : ℝ) / d))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨T₂, hT₂_ge2, C, hC_pos, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hT_sq : C' ^ 2 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_mul : C' * T₁ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT_exp : Real.exp L₀ ≤ T := (le_max_right _ _).trans hT
  have hT_div : T₁ ≤ T / C' := (le_div_iff₀ hC'0).mpr (by linarith)
  obtain ⟨u, hu1, huT, huk⟩ := hbal (T / C') hT_div
  let ε := unitDeviation hdim u
  have hlog_half : (1 / 2 : ℝ) * Real.log T ≤ Real.log (T / C') := by
    have h2log : 2 * Real.log C' ≤ Real.log T := by
      have hpow : Real.log (C' ^ 2) = 2 * Real.log C' := by rw [Real.log_pow, Nat.cast_ofNat]
      rw [← hpow]
      exact Real.log_le_log (sq_pos_of_pos hC'0) hT_sq
    rw [Real.log_div hT_pos.ne' hC'0.ne']
    linarith
  have hlogT_ge : L₀ ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_exp
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hlogT_ge)
  have hlog_half_pos : 0 < (1 / 2 : ℝ) * Real.log T := by positivity
  have hlog_div_pos : 0 < Real.log (T / C') := lt_of_lt_of_le hlog_half_pos hlog_half
  have hexp_neg : -(1 : ℝ) / ((d : ℝ) - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hd1_pos.le
  have hrpow_div_le :
      (Real.log (T / C')) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
        ((1 / 2 : ℝ) * Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_nonpos hlog_half_pos hlog_half hexp_neg
  have hrpow_half_le_δ :
      C₁ * ((1 / 2 : ℝ) * Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤ δ := by
    have hbase : (C₁ / δ) ^ (d - 1) ≤ (1 / 2 : ℝ) * Real.log T := by
      have hL := (le_max_right (1 : ℝ) _).trans hlogT_ge
      linarith
    have hpow_pos : 0 < (C₁ / δ) ^ (d - 1) := by positivity
    have hrpow_le := Real.rpow_le_rpow_of_nonpos hpow_pos hbase hexp_neg
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have heq : ((C₁ / δ) ^ (d - 1)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) = δ / C₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast, neg_div, mul_neg,
        mul_one_div_cancel hd1_pos.ne', Real.rpow_neg_one, inv_div]
    rw [heq] at hrpow_le
    calc C₁ * ((1 / 2 : ℝ) * Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))
        ≤ C₁ * (δ / C₁) := mul_le_mul_of_nonneg_left hrpow_le hC₁.le
      _ = δ := mul_div_cancel₀ _ hC₁.ne'
  have hε_norm_div :
      ‖(ε : Fin d → ℂ)‖ ≤ C₁ * (Real.log (T / C')) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    rw [coe_unitDeviation_apply]
    exact huk k
  have hε_norm_half :
      ‖(ε : Fin d → ℂ)‖ ≤ C₁ * ((1 / 2 : ℝ) * Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) :=
    hε_norm_div.trans (mul_le_mul_of_nonneg_left hrpow_div_le hC₁.le)
  have hε_norm_δ : ‖(ε : Fin d → ℂ)‖ ≤ δ := hε_norm_half.trans hrpow_half_le_δ
  have hε_le_one : ‖(ε : Fin d → ℂ)‖ ≤ 1 := hε_norm_δ.trans (min_le_left _ _)
  obtain ⟨_, hq_abs, hp0_err, hpi_err⟩ := hbounds u hu1 hε_le_one
  have hurpow_le_one : ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu1.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
  have hq_ne : approxDen hdim b hd0 u ≠ 0 := by
    refine approx_den_ne_zero hdim hu1 fun i hi ↦ ?_
    have h1 := hpi_err i hi
    have hδ_M : M * ‖(ε : Fin d → ℂ)‖ ≤ 1 / 2 := by
      calc M * ‖(ε : Fin d → ℂ)‖
          ≤ M * δ := mul_le_mul_of_nonneg_left hε_norm_δ hM.le
        _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
        _ = 1 / 2 := by field_simp [hM.ne']
    have h2 : M * ‖(ε : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ 1 / 2 := by
      calc M * ‖(ε : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d)
          ≤ (1 / 2) * 1 := mul_le_mul hδ_M hurpow_le_one (by positivity) (by norm_num)
        _ = 1 / 2 := mul_one _
    linarith
  obtain ⟨hn_pos, hn_abs, hdist⟩ := distInt_mul_natAbs_le hq_ne (approxNum hdim b hd0 u) α
  let n : ℕ := (approxDen hdim b hd0 u).natAbs
  have hn_real_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_le_T : (n : ℝ) ≤ T := by
    calc (n : ℝ)
        = |(approxDen hdim b hd0 u : ℝ)| := hn_abs
      _ ≤ C' * ((u : K) : ℝ) := hq_abs
      _ ≤ C' * (T / C') := mul_le_mul_of_nonneg_left huT hC'0.le
      _ = T := mul_div_cancel₀ _ hC'0.ne'
  have hurpow_le_n :
      ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
    have hn_div : (n : ℝ) / C' ≤ ((u : K) : ℝ) :=
      (div_le_iff₀' hC'0).mpr (hn_abs.symm ▸ hq_abs)
    have hexp_d : -(1 : ℝ) / d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)
    have hr := Real.rpow_le_rpow_of_nonpos (div_pos hn_real_pos hC'0) hn_div hexp_d
    have hsplit : ((n : ℝ) / C') ^ (-(1 : ℝ) / d) =
        C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
      rw [Real.div_rpow hn_real_pos.le hC'0.le, div_eq_mul_inv, ← Real.rpow_neg hC'0.le,
        neg_div, neg_neg, mul_comm]
    exact hr.trans_eq hsplit
  refine ⟨n, hn_pos, hn_le_T, ?_, ?_⟩
  · have hb_zero : (b (⟨0, hd0⟩ : Fin d).succ : ℝ) = α ⟨0, hd0⟩ := hα.basis_succ ⟨0, hd0⟩
    rw [hb_zero] at hp0_err
    have htri : |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
          (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩| ≤
        (M + 1) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
      have hsplit : (approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
            (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩ =
          ((approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
            (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩ - ((u : K) : ℝ) ^ (-(1 : ℝ) / d)) +
            ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by ring
      have hurpow_pos : 0 < ((u : K) : ℝ) ^ (-(1 : ℝ) / d) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans hu1) _
      calc |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
              (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩|
          = |((approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
                (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩ - ((u : K) : ℝ) ^ (-(1 : ℝ) / d)) +
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d)| := by rw [← hsplit]
        _ ≤ |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
                (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩ - ((u : K) : ℝ) ^ (-(1 : ℝ) / d)| +
              |((u : K) : ℝ) ^ (-(1 : ℝ) / d)| := abs_add_le _ _
        _ = |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
                (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩ - ((u : K) : ℝ) ^ (-(1 : ℝ) / d)| +
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by rw [abs_of_pos hurpow_pos]
        _ ≤ M * ‖(ε : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) +
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by gcongr
        _ ≤ M * 1 * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) + ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
            gcongr
        _ = (M + 1) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by ring
    calc Real.distInt ((n : ℝ) * α ⟨0, hd0⟩)
        ≤ |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
            (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩| := hdist ⟨0, hd0⟩
      _ ≤ (M + 1) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := htri
      _ ≤ (M + 1) * (C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) := by gcongr
      _ = ((M + 1) * C' ^ ((1 : ℝ) / d)) * (n : ℝ) ^ (-(1 : ℝ) / d) := by ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) := by gcongr; exact le_max_left _ _
  · intro i hi
    have hb_i : (b i.succ : ℝ) = α i := hα.basis_succ i
    have hi_err := hpi_err i hi
    rw [hb_i] at hi_err
    have hrpow_half_eq :
        ((1 / 2 : ℝ) * Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) =
          (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
      rw [Real.mul_rpow (by positivity) hlogT_pos.le, one_div, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_div, neg_neg]
    have hε_bound :
        ‖(ε : Fin d → ℂ)‖ ≤
          C₁ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
            (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
      calc ‖(ε : Fin d → ℂ)‖
          ≤ C₁ * ((1 / 2 : ℝ) * Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := hε_norm_half
        _ = C₁ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
              (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by rw [hrpow_half_eq]; ring
    calc Real.distInt ((n : ℝ) * α i)
        ≤ |(approxNum hdim b hd0 u i : ℝ) - (approxDen hdim b hd0 u : ℝ) * α i| := hdist i
      _ ≤ M * ‖(ε : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := hi_err
      _ ≤ M * (C₁ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
            (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) *
            (C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) := by gcongr
      _ = (M * C₁ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * C' ^ ((1 : ℝ) / d)) *
            (n : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
          gcongr; exact le_max_right _ _

/-- **Peck's theorem**: for `d ≥ 2` and a real number field basis `1, α₀, ..., α_{d-1}`, there
exists a constant `C > 0` such that for every `T ≥ 2` there is a positive integer `n ≤ T` with
`‖n α₀‖ ≤ C n^{-1/d}` and `‖n α_i‖ ≤ C n^{-1/d} (log T)^{-1/(d - 1)}` for `i ≠ 0`. -/
theorem peck_theorem {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    ∃ C > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
      ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
        Real.distInt ((n : ℝ) * α i) ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨T₂, hT₂, C₀, hC₀, hlarge⟩ := peck_theorem_large hd hα
  have hlogT₂_pos : 0 < Real.log T₂ := Real.log_pos (by linarith)
  let C : ℝ := max C₀ (max (1 / 2) ((1 / 2 : ℝ) * (Real.log T₂) ^ ((1 : ℝ) / ((d : ℝ) - 1))))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  by_cases hT_large : T₂ ≤ T
  · obtain ⟨n, hn_pos, hn_T, h0, htail⟩ := hlarge T hT_large
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    refine ⟨n, hn_pos, hn_T, ?_, fun i hi ↦ ?_⟩
    · exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · refine (htail i hi).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · have hT_lt : T < T₂ := lt_of_not_ge hT_large
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hlog_le : Real.log T ≤ Real.log T₂ := Real.log_le_log (by linarith) hT_lt.le
    have hrpow_mono :
        (Real.log T₂) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
          (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_nonpos hlogT_pos hlog_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd1_pos.le)
    refine ⟨1, one_pos, by norm_num; linarith, ?_, fun i _ ↦ ?_⟩
    · calc Real.distInt (((1 : ℕ) : ℝ) * α ⟨0, hd0⟩)
          ≤ 1 / 2 := Real.distInt_le_half _
        _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        _ = C * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ) / d) := by simp
    · have hhalf :
          (1 / 2 : ℝ) =
            ((1 / 2 : ℝ) * (Real.log T₂) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
              (Real.log T₂) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
        rw [mul_assoc, ← Real.rpow_add hlogT₂_pos, neg_div, add_neg_cancel, Real.rpow_zero,
          mul_one]
      have hC_tail : (1 / 2 : ℝ) * (Real.log T₂) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc Real.distInt (((1 : ℕ) : ℝ) * α i)
          ≤ 1 / 2 := Real.distInt_le_half _
        _ = ((1 / 2 : ℝ) * (Real.log T₂) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
              (Real.log T₂) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := hhalf
        _ ≤ C * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) :=
            mul_le_mul hC_tail hrpow_mono (by positivity) hC_pos.le
        _ = C * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ) / d) * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
            simp

/-- For any real number field basis `1, α₀, ..., α_{d-1}` (`d ≥ 2`), there exists `C > 0` such
that `n log n ∏ i, ‖n α_i‖ ≤ C` holds for arbitrarily large integers `n > 1`. -/
theorem peck_frequently_mul_log_le {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 < n ∧
      (n : ℝ) * Real.log (n : ℝ) * ∏ i : Fin d, Real.distInt ((n : ℝ) * α i) ≤ C := by
  have hd0 : 0 < d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C₀, hC₀, hpeck⟩ := peck_theorem hd hα
  refine ⟨C₀ ^ d, pow_pos hC₀ d, fun N ↦ ?_⟩
  let M : ℕ := max N 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hNM : N ≤ M := le_max_left _ _
  let i₀ : Fin d := ⟨0, hd0⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁_ne : i₁ ≠ i₀ := fun h ↦ by
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have hdist_pos : ∀ m : ℕ, 0 < m → 0 < Real.distInt ((m : ℝ) * α i₁) := fun m hm ↦ by
    refine lt_of_le_of_ne (Real.distInt_nonneg _) (fun h0 ↦ ?_)
    obtain ⟨k, hk⟩ := Real.distInt_eq_zero_iff.mp h0.symm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hα_rat : α i₁ = ((k / m : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hmR, mul_comm]
      exact hk
    exact (hα.irrational i₁).ne_rat (k / m) hα_rat
  let s : Finset ℕ := Finset.Icc 1 (M - 1)
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let δ : ℝ := s.inf' hs_ne fun m ↦ Real.distInt ((m : ℝ) * α i₁)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun m hm ↦
    hdist_pos m (Finset.mem_Icc.mp hm).1
  have htend :
      Filter.Tendsto (fun T : ℝ ↦ C₀ * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)))
        Filter.atTop (nhds 0) := by
    have h0 :=
      (tendsto_rpow_neg_atTop (div_pos one_pos hd1_pos)).comp Real.tendsto_log_atTop
    have hmul := h0.const_mul C₀
    rw [mul_zero] at hmul
    simpa [neg_div] using hmul
  obtain ⟨T, hT2, hTlt⟩ :=
    ((Filter.eventually_ge_atTop (2 : ℝ)).and (htend.eventually (gt_mem_nhds hδ))).exists
  obtain ⟨n, hn_pos, hn_le_T, hdist0, hdist_tail⟩ := hpeck T hT2
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hn_ge_M : M ≤ n := by
    by_contra hlt
    have hn_mem : n ∈ s := Finset.mem_Icc.mpr ⟨hn_pos, by omega⟩
    have hδ_le : δ ≤ Real.distInt ((n : ℝ) * α i₁) := Finset.inf'_le _ hn_mem
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hnrpow : (n : ℝ) ^ (-(1 : ℝ) / d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1n
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    have hlog_nonneg : 0 ≤ (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by positivity
    have hupp :
        Real.distInt ((n : ℝ) * α i₁) ≤
          C₀ * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
      calc Real.distInt ((n : ℝ) * α i₁)
          ≤ C₀ * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := hdist_tail i₁ hi₁_ne
        _ ≤ C₀ * 1 * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by gcongr
        _ = C₀ * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by ring
    linarith [hδ_le, hupp, hTlt]
  have hn1 : 1 < n := by omega
  have hNn : N ≤ n := hNM.trans hn_ge_M
  refine ⟨n, hNn, hn1, ?_⟩
  have hn_real_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log T := Real.log_le_log hn_real_pos hn_le_T
  have hprod_le :
      ∏ i : Fin d, Real.distInt ((n : ℝ) * α i) ≤
        C₀ ^ d * (n : ℝ)⁻¹ * (Real.log T)⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have htail_prod :
        ∏ i ∈ Finset.univ.erase i₀, Real.distInt ((n : ℝ) * α i) ≤
          (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d) *
            (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) := by
      calc ∏ i ∈ Finset.univ.erase i₀, Real.distInt ((n : ℝ) * α i)
          ≤ ∏ _i ∈ Finset.univ.erase i₀,
              (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d) *
                (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ Real.distInt_nonneg _) fun i hi ↦ ?_
            exact hdist_tail i (Finset.mem_erase.mp hi).1
        _ = (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_fin]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, Real.distInt ((n : ℝ) * α i) :=
      Finset.prod_nonneg fun _ _ ↦ Real.distInt_nonneg _
    have hcomb :
        (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d)) *
            (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) =
          C₀ ^ d * (n : ℝ)⁻¹ * (Real.log T)⁻¹ := by
      have hC₀_pow : C₀ * C₀ ^ (d - 1) = C₀ ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hn_pow :
          (n : ℝ) ^ (-(1 : ℝ) / d) * ((n : ℝ) ^ (-(1 : ℝ) / d)) ^ (d - 1) = (n : ℝ)⁻¹ := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), ← Real.rpow_natCast,
          ← Real.rpow_mul hn_real_pos.le]
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
        rw [div_mul_cancel₀ _ hdR, Real.rpow_neg_one]
      have hlog_pow :
          ((Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) = (Real.log T)⁻¹ := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogT_pos.le, hcast,
          div_mul_cancel₀ _ hd1_pos.ne', Real.rpow_neg_one]
      rw [mul_pow, mul_pow]
      calc (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d)) *
            (C₀ ^ (d - 1) * ((n : ℝ) ^ (-(1 : ℝ) / d)) ^ (d - 1) *
              ((Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1))
          = (C₀ * C₀ ^ (d - 1)) *
              ((n : ℝ) ^ (-(1 : ℝ) / d) * ((n : ℝ) ^ (-(1 : ℝ) / d)) ^ (d - 1)) *
              ((Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) := by ring
        _ = C₀ ^ d * (n : ℝ)⁻¹ * (Real.log T)⁻¹ := by rw [hC₀_pow, hn_pow, hlog_pow]
    calc Real.distInt ((n : ℝ) * α i₀) *
          ∏ i ∈ Finset.univ.erase i₀, Real.distInt ((n : ℝ) * α i)
        ≤ (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d)) *
            (C₀ * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) :=
          mul_le_mul hdist0 htail_prod hprod_nonneg (by positivity)
      _ = C₀ ^ d * (n : ℝ)⁻¹ * (Real.log T)⁻¹ := hcomb
  have hprod_all_nonneg : 0 ≤ ∏ i : Fin d, Real.distInt ((n : ℝ) * α i) :=
    Finset.prod_nonneg fun _ _ ↦ Real.distInt_nonneg _
  calc (n : ℝ) * Real.log (n : ℝ) * ∏ i : Fin d, Real.distInt ((n : ℝ) * α i)
      ≤ (n : ℝ) * Real.log T * (C₀ ^ d * (n : ℝ)⁻¹ * (Real.log T)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlogn_le hn_real_pos.le) hprod_le
          hprod_all_nonneg (mul_nonneg hn_real_pos.le hlogT_pos.le)
    _ = C₀ ^ d := by
        rw [mul_assoc (n : ℝ), mul_comm (Real.log T), ← mul_assoc]
        field_simp [hn_real_pos.ne', hlogT_pos.ne']

/-- For any real number field basis `1, α₀, ..., α_{d-1}` (`d ≥ 2`), the extended-real liminf
of `n log n ∏ i, ‖n α_i‖` is finite. -/
theorem peck_liminf_lt_top {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    Filter.liminf
      (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) * ∏ i : Fin d, Real.distInt ((n : ℝ) * α i)))
      Filter.atTop < ⊤ := by
  obtain ⟨C, -, hfreq⟩ := peck_frequently_mul_log_le hd hα
  have hfreq_enn :
      ∃ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal
            ((n : ℝ) * Real.log (n : ℝ) * ∏ i : Fin d, Real.distInt ((n : ℝ) * α i)) ≤
          ENNReal.ofReal C := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hNn, -, hn_le⟩ := hfreq N
    exact ⟨n, hNn, ENNReal.ofReal_le_ofReal hn_le⟩
  exact lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' hfreq_enn) ENNReal.ofReal_lt_top

private theorem peck_littlewood_frequently {α : Fin 2 → ℝ} (hα : IsRealNumberFieldBasis α) :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in Filter.atTop,
      0 < n ∧
        (n : ℝ) * Real.distInt ((n : ℝ) * α 0) * Real.distInt ((n : ℝ) * α 1) < ε := by
  obtain ⟨C, hC, hfreq⟩ := peck_frequently_mul_log_le (d := 2) le_rfl hα
  intro ε hε
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (max 2 (M : ℝ)) (Real.exp (C / ε)))
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN_gt
  have hMN : M ≤ N := by
    have hM_lt : (M : ℝ) < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN_gt
    exact Nat.le_of_lt (by exact_mod_cast hM_lt)
  have hNexp : Real.exp (C / ε) < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
  have hN_pos : (0 : ℝ) < N := by linarith
  have hCε_lt_logN : C / ε < Real.log (N : ℝ) := by
    rw [← Real.log_exp (C / ε)]
    exact Real.log_lt_log (Real.exp_pos _) hNexp
  obtain ⟨y, hNy, hy1, hy_le⟩ := hfreq N
  have hy_pos : 0 < y := lt_trans zero_lt_one hy1
  have hlogN_le_logy : Real.log (N : ℝ) ≤ Real.log (y : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNy)
  have hCε_lt_logy : C / ε < Real.log (y : ℝ) := hCε_lt_logN.trans_le hlogN_le_logy
  have hlogy_pos : 0 < Real.log (y : ℝ) := lt_trans (div_pos hC hε) hCε_lt_logy
  have hC_lt_ε_logy : C < ε * Real.log (y : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hCε_lt_logy
  have hprod_eq :
      ((y : ℝ) * Real.distInt ((y : ℝ) * α 0) * Real.distInt ((y : ℝ) * α 1)) * Real.log (y : ℝ) =
        (y : ℝ) * Real.log (y : ℝ) * ∏ i : Fin 2, Real.distInt ((y : ℝ) * α i) := by
    rw [Fin.prod_univ_two]
    ring
  refine ⟨y, hMN.trans hNy, hy_pos, ?_⟩
  refine lt_of_mul_lt_mul_right ?_ hlogy_pos.le
  exact hprod_eq ▸ hy_le.trans_lt hC_lt_ε_logy

/-- **Cubic Littlewood specialization**: for any basis `1, α₀, α₁` of a real cubic number field,
`inf_{n ≥ 1} n ‖n α₀‖ ‖n α₁‖ = 0`. -/
theorem peck_littlewood {α : Fin 2 → ℝ} (hα : IsRealNumberFieldBasis α) :
    ∀ ε > (0 : ℝ), ∃ y : ℕ, 0 < y ∧
      (y : ℝ) * |(y : ℝ) * α 0 - round ((y : ℝ) * α 0)| *
        |(y : ℝ) * α 1 - round ((y : ℝ) * α 1)| < ε := by
  intro ε hε
  obtain ⟨y, -, hy_pos, hy_lt⟩ :=
    (Filter.frequently_atTop.mp (peck_littlewood_frequently hα ε hε)) 0
  rw [Real.distInt_def, Real.distInt_def] at hy_lt
  exact ⟨y, hy_pos, hy_lt⟩

/-- **Cubic Littlewood limit infimum (`\eqref{eqn.LC}`)**: for any basis `1, α₀, α₁` of a real
cubic number field, `liminf_{n → ∞} n ‖n α₀‖ ‖n α₁‖ = 0`. -/
theorem peck_littlewood_liminf {α : Fin 2 → ℝ} (hα : IsRealNumberFieldBasis α) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * Real.distInt ((n : ℝ) * α 0) *
        Real.distInt ((n : ℝ) * α 1)))
      Filter.atTop = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hfreq :
      ∃ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal ((n : ℝ) * Real.distInt ((n : ℝ) * α 0) *
          Real.distInt ((n : ℝ) * α 1)) ≤ (δ : ENNReal) := by
    refine (peck_littlewood_frequently hα (δ : ℝ) hδ_pos).mono fun n hn ↦ ?_
    simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hn.2.le
  exact Filter.liminf_le_of_frequently_le' hfreq

end Papers.arxiv_2609_29469
