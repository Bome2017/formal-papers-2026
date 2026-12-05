module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2609_06727.Defs

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Riemann-Type Spectral Sum Approximations and Scaling Asymptotics

This module establishes the properties of the discrete frequency grid `gridPoint`, the
trigonometric difference symbol `symbolS`, and the sinc-power scaling factor `psiScale`; proves
bounded-variation Riemann-sum error bounds on `gridPoint n` together with uniform total variation
estimates for `hVar` and `hBias`; evaluates the improper beta integrals defining `constC1` and
`constC2`; and derives the asymptotic expansions of the scaled variance and bias spectral sums
across the consistent (`d > 1/2`), boundary (`d = 1/2`), and inconsistent (`0 < d < 1/2`)
fractional-differencing regimes, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.gridPoint_mem_Ioo`, `gridPoint_rev`, `symbolS_eq_four_sin_sq`,
  `strictMonoOn_symbolS`, `symbolS_rpow_eq_mul_psiScale`, `continuousOn_psiScale`,
  `psiScale_bounds_on_Icc`, `tendsto_psiScale_zero`: frequency grid, trigonometric symbol, and
  sinc-power kernel properties.
- `Papers.arxiv_2609_06727.riemannSum_gridPoint_sub_integral_le`,
  `riemannSum_gridPoint_div_sub_integral_Icc_le`, `eVariationOn_hVar_symbolS_le`,
  `eVariationOn_hBias_symbolS_le`: bounded-variation quadrature error on `gridPoint n` and uniform
  variation bounds for `hVar` and `hBias`.
- `Papers.arxiv_2609_06727.lemma_general_scaled_sum`,
  `lemma_general_scaled_sum_of_boundedVariationOn`, `lemma_general_scaled_sum_hVar`,
  `lemma_general_scaled_sum_hBias`: uniform `O(1)` integral approximations for scaled sums.
- `Papers.arxiv_2609_06727.integral_hVar_rpow_eq_constC1`, `constC1_pos`, `constC1_half`,
  `integral_hBias_rpow_eq_constC2`, `constC2_pos`: improper beta integral identities.
- `Papers.arxiv_2609_06727.tendsto_scaled_var_sum_gt_half`,
  `tendsto_scaled_var_sum_gt_half_mul`, `tendsto_scaled_bias_sum_gt_half`,
  `tendsto_boundary_var_sum`, `tendsto_boundary_var_sum_mul`, `tendsto_boundary_bias_sum`,
  `riemannApprox_var_sum_le`, `riemannApprox_bias_sum_le`, `exists_pos_le_var_integral_Icc`,
  `exists_pos_le_bias_integral_Icc`: scaled spectral sum asymptotics in all three regimes.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Section 3: `\label{eq_points}`, `\label{propo_mainprop}`.
- Appendix A: `\label{lemma_general_scaled_sum}`, `\label{lemma_boundary_scaled_sums}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Grid, Trigonometric Symbol, and Sinc-Power Factor Properties -/

/-- Every discrete frequency point `gridPoint n j` lies strictly inside `(0, π)`. -/
theorem gridPoint_mem_Ioo {n : ℕ} (j : Fin n) : gridPoint n j ∈ Set.Ioo 0 Real.pi := by
  rw [gridPoint_def, Set.mem_Ioo]
  have hj : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨div_pos (mul_pos Real.pi_pos (sub_pos.mpr hj)) hn1, (div_lt_iff₀ hn1).mpr ?_⟩
  nlinarith [Real.pi_pos, (Nat.cast_nonneg j.1 : (0 : ℝ) ≤ (j.1 : ℝ))]

/-- Reversing `j : Fin n` maps `gridPoint n` to the ascending mesh `π (j + 1) / (n + 1)`. -/
theorem gridPoint_rev {n : ℕ} (j : Fin n) :
    gridPoint n (Fin.rev j) = Real.pi * ((j.1 : ℝ) + 1) / ((n : ℝ) + 1) := by
  rw [gridPoint_def]
  have hrev : ((Fin.rev j : ℕ) : ℝ) = (n : ℝ) - ((j.1 : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub j.2, Nat.cast_succ]
  rw [hrev]; ring

/-- Half-angle sine identity `symbolS u = 4 * sin(u / 2)²`. -/
theorem symbolS_eq_four_sin_sq (u : ℝ) : symbolS u = 4 * Real.sin (u / 2) ^ 2 := by
  rw [symbolS_def, show u = 2 * (u / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring

/-- The trigonometric symbol `symbolS u` is nonnegative for all `u : ℝ`. -/
theorem symbolS_nonneg (u : ℝ) : 0 ≤ symbolS u := by
  rw [symbolS_eq_four_sin_sq]; positivity

/-- At `u = 0`, the trigonometric symbol vanishes. -/
@[simp]
theorem symbolS_zero : symbolS 0 = 0 := by
  rw [symbolS_def, Real.cos_zero, sub_self, mul_zero]

/-- On `(0, π)`, the trigonometric symbol `symbolS u` is strictly positive. -/
theorem symbolS_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) : 0 < symbolS u := by
  rw [Set.mem_Ioo] at hu; rw [symbolS_eq_four_sin_sq]
  have hsin : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
  positivity

/-- The trigonometric symbol `symbolS` is strictly increasing on `[0, π]`. -/
theorem strictMonoOn_symbolS : StrictMonoOn symbolS (Set.Icc 0 Real.pi) := fun _ hu _ hv huv ↦ by
  rw [symbolS_def, symbolS_def]; linarith [Real.strictAntiOn_cos hu hv huv]

/-- Factorization `symbolS u ^ d = u ^ (2 * d) * psiScale d u` for `d > 0` and `u ∈ [0, π]`. -/
theorem symbolS_rpow_eq_mul_psiScale {d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) (hupi : u ≤ Real.pi) :
    symbolS u ^ d = u ^ (2 * d) * psiScale d u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [psiScale_def, Real.zero_rpow hd.ne', Real.zero_rpow (by positivity : 2 * d ≠ 0)]
  · rw [symbolS_eq_four_sin_sq, psiScale_def]
    simp only [hu_pos.ne', ↓reduceIte]
    have hsin : 0 < Real.sin (u / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : (4 * Real.sin (u / 2) ^ 2 : ℝ) = (2 * Real.sin (u / 2)) ^ (2 : ℕ) := by ring
    rw [h1, ← Real.rpow_natCast (2 * Real.sin (u / 2)) 2, ← Real.rpow_mul (by positivity),
      Nat.cast_ofNat, ← Real.mul_rpow hu_pos.le (by positivity)]
    congr 1; field_simp [hu_pos.ne']

private lemma psiScale_eq_sinc_rpow (d u : ℝ) : psiScale d u = Real.sinc (u / 2) ^ (2 * d) := by
  rw [psiScale_def]
  by_cases hu : u = 0
  · subst hu; simp
  · simp only [hu, ↓reduceIte, Real.sinc_of_ne_zero (div_ne_zero hu two_ne_zero)]

/-- As `u → 0`, the sinc-power factor `psiScale d u` converges to `1`. -/
theorem tendsto_psiScale_zero (d : ℝ) : Filter.Tendsto (psiScale d) (nhds 0) (nhds 1) := by
  rw [show psiScale d = fun u ↦ Real.sinc (u / 2) ^ (2 * d) from funext (psiScale_eq_sinc_rpow d)]
  have hcont : Continuous (fun u : ℝ ↦ Real.sinc (u / 2)) := by fun_prop
  have hlim : Tendsto (fun u : ℝ ↦ Real.sinc (u / 2)) (𝓝 0) (𝓝 1) := by
    simpa using hcont.continuousAt (x := 0) |>.tendsto
  have hrpow := Real.continuousAt_rpow_const (1 : ℝ) (2 * d) (Or.inl one_ne_zero)
  simpa [Function.comp_def] using hrpow.tendsto.comp hlim

/-- On `[0, π]`, the sinc-power factor `psiScale d` is continuous for every `d > 0`. -/
theorem continuousOn_psiScale {d : ℝ} (hd : 0 < d) :
    ContinuousOn (psiScale d) (Set.Icc 0 Real.pi) := by
  rw [show psiScale d = fun x ↦ Real.sinc (x / 2) ^ (2 * d) from funext (psiScale_eq_sinc_rpow d)]
  exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * d)).comp
    (Real.continuous_sinc.comp (continuous_id.div_const 2))).continuousOn

/-- Two-sided Jordan bounds `(2 / π)^{2d} ≤ psiScale d u ≤ 1` for `d > 0` and `u ∈ [0, π]`. -/
theorem psiScale_bounds_on_Icc {d u : ℝ} (hd : 0 < d) (hu : u ∈ Set.Icc 0 Real.pi) :
    (2 / Real.pi) ^ (2 * d) ≤ psiScale d u ∧ psiScale d u ≤ 1 := by
  rw [psiScale_eq_sinc_rpow]
  have hsinc_lb : 2 / Real.pi ≤ Real.sinc (u / 2) := by
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · simpa using (div_le_one Real.pi_pos).mpr Real.two_le_pi
    · have hx : 0 < u / 2 := by positivity
      rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
      exact Real.mul_le_sin hx.le (by linarith [hu.2])
  have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
  exact ⟨Real.rpow_le_rpow h2pi_nn hsinc_lb (by positivity), by
    simpa using Real.rpow_le_rpow (h2pi_nn.trans hsinc_lb) (Real.sinc_le_one (u / 2))
      (by positivity)⟩

/-! ### 2. Bounded-Variation Quadrature Error and Uniform Kernel Variation Bounds -/

/-- Exact mesh Riemann-sum error bound on `gridPoint n` for functions of bounded variation on
`[0, π]`: the discrepancy from `((n + 1) / π) ∫_{π/(n+1)}^{π n/(n+1)} F(u) du` is bounded by
`M + TV_{[0, π]}(F)`. -/
theorem riemannSum_gridPoint_sub_integral_le {F : ℝ → ℝ} {M : ℝ}
    (hF : BoundedVariationOn F (Set.Icc 0 Real.pi))
    (hFM : ∀ u ∈ Set.Icc 0 Real.pi, |F u| ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    |∑ j : Fin n, F (gridPoint n j) -
        ((n : ℝ) + 1) / Real.pi *
          ∫ u in (Real.pi / ((n : ℝ) + 1))..(Real.pi * (n : ℝ) / ((n : ℝ) + 1)), F u| ≤
      M + (eVariationOn F (Set.Icc 0 Real.pi)).toReal := by
  let h : ℝ := Real.pi / ((n : ℝ) + 1)
  have hh_pos : 0 < h := div_pos Real.pi_pos (by positivity)
  let z : ℕ → ℝ := fun i ↦ Real.pi * ((i : ℝ) + 1) / ((n : ℝ) + 1)
  have hz_mono : Monotone z := fun _ _ hij ↦ by dsimp only [z]; gcongr
  have hz_step : ∀ i : ℕ, z (i + 1) - z i = h := fun i ↦ by dsimp only [z, h]; push_cast; ring
  have hz_mem : ∀ i : ℕ, i ≤ n - 1 → z i ∈ Set.Icc 0 Real.pi := fun i hi ↦ by
    dsimp only [z]
    have hi' : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n)
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [Real.pi_pos]
  have hsum_rev : ∑ j : Fin n, F (gridPoint n j) = ∑ i ∈ Finset.range n, F (z i) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_bijective)]
    simp only [Equiv.ofBijective_apply, gridPoint_rev]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ F (z i)) n
  have hsum_split : ∑ i ∈ Finset.range n, F (z i) =
      (∑ i ∈ Finset.range (n - 1), F (z i)) + F (z (n - 1)) := by
    conv_lhs => rw [(Nat.sub_add_cancel hn).symm]
    exact Finset.sum_range_succ _ (n - 1)
  have hz0 : z 0 = Real.pi / ((n : ℝ) + 1) := by dsimp only [z]; ring
  have hzn : z (n - 1) = Real.pi * (n : ℝ) / ((n : ℝ) + 1) := by
    dsimp only [z]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [hcast]
  have hint_sub : ∀ i ∈ Finset.range (n - 1), IntervalIntegrable F volume (z i) (z (i + 1)) := by
    intro i hi; rw [Finset.mem_range] at hi
    refine hF.intervalIntegrable ?_
    rw [uIcc_of_le (hz_mono (Nat.le_succ i))]
    exact Icc_subset_Icc (hz_mem i (by omega)).1 (hz_mem (i + 1) (by omega)).2
  have hint_adj : ∫ u in z 0..z (n - 1), F u =
      ∑ i ∈ Finset.range (n - 1), ∫ u in z i..z (i + 1), F u :=
    (intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦
      hint_sub i (Finset.mem_range.mpr hi)).symm
  rw [hsum_rev, hsum_split, ← hz0, ← hzn, hint_adj,
    show ((n : ℝ) + 1) / Real.pi = h⁻¹ by dsimp only [h]; rw [inv_div], Finset.mul_sum]
  have htri : |(∑ i ∈ Finset.range (n - 1), F (z i)) + F (z (n - 1)) -
        ∑ i ∈ Finset.range (n - 1), h⁻¹ * ∫ u in z i..z (i + 1), F u| ≤
      |F (z (n - 1))| +
        ∑ i ∈ Finset.range (n - 1), |F (z i) - h⁻¹ * ∫ u in z i..z (i + 1), F u| := by
    rw [show (∑ i ∈ Finset.range (n - 1), F (z i)) + F (z (n - 1)) -
          ∑ i ∈ Finset.range (n - 1), h⁻¹ * ∫ u in z i..z (i + 1), F u =
        F (z (n - 1)) +
          ∑ i ∈ Finset.range (n - 1), (F (z i) - h⁻¹ * ∫ u in z i..z (i + 1), F u) by
      rw [Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  refine htri.trans (add_le_add (hFM _ (hz_mem (n - 1) le_rfl)) ?_)
  have hcell : ∀ i ∈ Finset.range (n - 1),
      |F (z i) - h⁻¹ * ∫ u in z i..z (i + 1), F u| ≤
        (eVariationOn F (Set.Icc (z i) (z (i + 1)))).toReal := by
    intro i hi; rw [Finset.mem_range] at hi
    have hFi := hF.mono (Icc_subset_Icc (hz_mem i (by omega)).1 (hz_mem (i + 1) (by omega)).2)
    have hdiff : F (z i) - h⁻¹ * ∫ u in z i..z (i + 1), F u =
        h⁻¹ * ∫ u in z i..z (i + 1), (F (z i) - F u) := by
      have hconst : F (z i) = h⁻¹ * ∫ _u in z i..z (i + 1), F (z i) := by
        rw [intervalIntegral.integral_const, hz_step i, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hh_pos.ne', one_mul]
      conv_lhs => rw [hconst]
      rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hint_sub i (Finset.mem_range.mpr hi))]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    have hnorm_int : ‖∫ u in z i..z (i + 1), (F (z i) - F u)‖ ≤
        (eVariationOn F (Set.Icc (z i) (z (i + 1)))).toReal * |z (i + 1) - z i| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [uIoc_of_le (hz_mono (Nat.le_succ i))] at hu; rw [← dist_eq_norm]
      exact hFi.dist_le ⟨le_rfl, hz_mono (Nat.le_succ i)⟩ (Ioc_subset_Icc_self hu)
    rw [Real.norm_eq_abs, hz_step i, abs_of_pos hh_pos] at hnorm_int
    calc h⁻¹ * |∫ u in z i..z (i + 1), (F (z i) - F u)|
      _ ≤ h⁻¹ * ((eVariationOn F (Set.Icc (z i) (z (i + 1)))).toReal * h) := by gcongr
      _ = (eVariationOn F (Set.Icc (z i) (z (i + 1)))).toReal := by field_simp [hh_pos.ne']
  refine (Finset.sum_le_sum hcell).trans ?_
  have hfin : ∀ i ∈ Finset.range (n - 1), eVariationOn F (Set.Icc (z i) (z (i + 1))) ≠ ⊤ := by
    intro i hi; rw [Finset.mem_range] at hi
    exact hF.mono (Icc_subset_Icc (hz_mem i (by omega)).1 (hz_mem (i + 1) (by omega)).2)
  rw [← ENNReal.toReal_sum hfin, eVariationOn.sum' F hz_mono]
  exact ENNReal.toReal_mono hF
    (eVariationOn.mono F (Icc_subset_Icc (hz_mem 0 (by omega)).1 (hz_mem (n - 1) le_rfl).2))

/-- Full-interval `[0, π]` normalized Riemann-sum error bound on `gridPoint n` for functions of
bounded variation on `[0, π]`. -/
theorem riemannSum_gridPoint_div_sub_integral_Icc_le {F : ℝ → ℝ} {M : ℝ}
    (hF : BoundedVariationOn F (Set.Icc 0 Real.pi))
    (hFM : ∀ u ∈ Set.Icc 0 Real.pi, |F u| ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    |(1 / (n : ℝ)) * ∑ j : Fin n, F (gridPoint n j) -
        (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u| ≤
      (4 * M + (eVariationOn F (Set.Icc 0 Real.pi)).toReal) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℝ := Real.pi / ((n : ℝ) + 1)
  let b : ℝ := Real.pi * (n : ℝ) / ((n : ℝ) + 1)
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := (div_le_div_iff_of_pos_right hn1_pos).mpr (by
    nlinarith [Real.pi_pos, (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ))])
  have hbpi : b ≤ Real.pi := (div_le_iff₀ hn1_pos).mpr (by nlinarith [Real.pi_pos])
  have hint0a : IntervalIntegrable F volume 0 a :=
    hF.intervalIntegrable (by rw [uIcc_of_le ha0]; exact Icc_subset_Icc le_rfl (hab.trans hbpi))
  have hintab : IntervalIntegrable F volume a b :=
    hF.intervalIntegrable (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha0 hbpi)
  have hintbpi : IntervalIntegrable F volume b Real.pi :=
    hF.intervalIntegrable (by rw [uIcc_of_le hbpi]; exact Icc_subset_Icc (ha0.trans hab) le_rfl)
  have hsplit : ∫ u in (0 : ℝ)..Real.pi, F u =
      (∫ u in (0 : ℝ)..a, F u) + (∫ u in a..b, F u) + ∫ u in b..Real.pi, F u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0a (hintab.trans hintbpi),
      ← intervalIntegral.integral_add_adjacent_intervals hintab hintbpi, add_assoc]
  have hb_int : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi →
      |∫ u in x..y, F u| ≤ M * (y - x) := fun x y hx hxy hy ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (a := x) (b := y) (C := M)
        fun u hu ↦ by
          rw [uIoc_of_le hxy] at hu; rw [Real.norm_eq_abs]
          exact hFM u ⟨hx.trans hu.1.le, hu.2.trans hy⟩
  have hb_left : |∫ u in (0 : ℝ)..a, F u| ≤ M * a := by
    simpa using hb_int 0 a le_rfl ha0 (hab.trans hbpi)
  have hb_right : |∫ u in b..Real.pi, F u| ≤ M * a := by
    simpa [show Real.pi - b = a by dsimp only [a, b]; field_simp; ring] using
      hb_int b Real.pi (ha0.trans hab) hbpi le_rfl
  have hb_full : |∫ u in (0 : ℝ)..Real.pi, F u| ≤ M * Real.pi := by
    simpa using hb_int 0 Real.pi le_rfl Real.pi_pos.le le_rfl
  have hmain : |∑ j : Fin n, F (gridPoint n j) - ((n : ℝ) + 1) / Real.pi * ∫ u in a..b, F u| ≤
      M + (eVariationOn F (Set.Icc 0 Real.pi)).toReal :=
    riemannSum_gridPoint_sub_integral_le hF hFM hn
  rw [le_div_iff₀ hn_pos,
    show |(1 / (n : ℝ)) * ∑ j : Fin n, F (gridPoint n j) -
        (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u| * (n : ℝ) =
      |∑ j : Fin n, F (gridPoint n j) - ((n : ℝ) / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u| by
      conv_lhs => arg 2; rw [← abs_of_pos hn_pos]
      rw [← abs_mul]; congr 1; field_simp [hn_pos.ne'],
    show ∑ j : Fin n, F (gridPoint n j) - ((n : ℝ) / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u =
      (∑ j : Fin n, F (gridPoint n j) - ((n : ℝ) + 1) / Real.pi * ∫ u in a..b, F u) -
        ((n : ℝ) + 1) / Real.pi * ((∫ u in (0 : ℝ)..a, F u) + ∫ u in b..Real.pi, F u) +
        (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u by rw [hsplit]; ring]
  have hterm2 : |((n : ℝ) + 1) / Real.pi * ((∫ u in (0 : ℝ)..a, F u) + ∫ u in b..Real.pi, F u)| ≤
      2 * M := by
    rw [abs_mul, abs_of_pos (div_pos hn1_pos Real.pi_pos)]
    calc ((n : ℝ) + 1) / Real.pi * |(∫ u in (0 : ℝ)..a, F u) + ∫ u in b..Real.pi, F u|
      _ ≤ ((n : ℝ) + 1) / Real.pi * (M * a + M * a) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add hb_left hb_right)
      _ = 2 * M := by dsimp only [a]; field_simp [Real.pi_pos.ne']; ring
  have hterm3 : |(1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u| ≤ M := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    calc (1 / Real.pi) * |∫ u in (0 : ℝ)..Real.pi, F u|
      _ ≤ (1 / Real.pi) * (M * Real.pi) := by gcongr
      _ = M := by field_simp [Real.pi_pos.ne']
  have habs3 := (abs_add_le
    ((∑ j : Fin n, F (gridPoint n j) - ((n : ℝ) + 1) / Real.pi * ∫ u in a..b, F u) -
      ((n : ℝ) + 1) / Real.pi * ((∫ u in (0 : ℝ)..a, F u) + ∫ u in b..Real.pi, F u))
    ((1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F u)).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

private lemma hVar_bounds_on_Ici {z : ℝ} (hz : 0 ≤ z) : 0 ≤ hVar z ∧ hVar z ≤ 1 := by
  rw [hVar_def]; exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩

private lemma antitoneOn_hVar : AntitoneOn hVar (Set.Ici 0) := fun z₁ hz₁ z₂ hz₂ hz ↦ by
  rw [hVar_def, hVar_def]
  exact one_div_le_one_div_of_le (by nlinarith [Set.mem_Ici.mp hz₁])
    (by nlinarith [Set.mem_Ici.mp hz₁, Set.mem_Ici.mp hz₂])

private lemma hBias_bounds_on_Ici {z : ℝ} (hz : 0 ≤ z) : 0 ≤ hBias z ∧ hBias z ≤ 1 / 4 := by
  rw [hBias_def]
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
  nlinarith [sq_nonneg (1 - z)]

private lemma hBias_sub_hBias {z₁ z₂ : ℝ} (hz₁ : -1 < z₁) (hz₂ : -1 < z₂) :
    hBias z₂ - hBias z₁ = (z₂ - z₁) * (1 - z₁ * z₂) / ((1 + z₁) ^ 2 * (1 + z₂) ^ 2) := by
  rw [hBias_def, hBias_def, div_sub_div _ _ (pow_ne_zero 2 (by linarith))
    (pow_ne_zero 2 (by linarith))]
  congr 1 <;> ring

private lemma monotoneOn_hBias_Icc : MonotoneOn hBias (Set.Icc 0 1) := fun z₁ hz₁ z₂ hz₂ hz ↦ by
  rw [← sub_nonneg, hBias_sub_hBias (by linarith [hz₁.1]) (by linarith [hz₂.1])]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hz) (by nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]))
    (by positivity)

private lemma antitoneOn_hBias_Ici : AntitoneOn hBias (Set.Ici 1) := fun z₁ hz₁ z₂ hz₂ hz ↦ by
  rw [← sub_nonpos,
    hBias_sub_hBias (by linarith [Set.mem_Ici.mp hz₁]) (by linarith [Set.mem_Ici.mp hz₂])]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hprod : 1 ≤ z₁ * z₂ := by nlinarith [Set.mem_Ici.mp hz₁, Set.mem_Ici.mp hz₂]
  nlinarith

private lemma eVariationOn_hBias_Ici_le :
    eVariationOn hBias (Set.Ici 0) ≤ ENNReal.ofReal (1 / 2) := by
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 1 ∪ Set.Ici 1 := by
    ext z; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hz; rcases le_total z 1 with h1 | h1 <;> [exact Or.inl ⟨hz, h1⟩; exact Or.inr h1]
    · rintro (⟨hz, _⟩ | hz) <;> linarith
  have h1_great : IsGreatest (Set.Icc (0 : ℝ) 1) 1 := ⟨⟨zero_le_one, le_rfl⟩, fun _ hx ↦ hx.2⟩
  have h1_least : IsLeast (Set.Ici (1 : ℝ)) 1 := ⟨le_rfl, fun _ hx ↦ hx⟩
  rw [hunion, eVariationOn.union hBias h1_great h1_least]
  have hleft : eVariationOn hBias (Set.Icc 0 1) = ENNReal.ofReal (1 / 4) := by
    have heq := monotoneOn_hBias_Icc.eVariationOn_eq
      (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [Set.inter_self] at heq; rw [heq, hBias_def, hBias_def]; norm_num
  have hright : eVariationOn hBias (Set.Ici 1) ≤ ENNReal.ofReal (1 / 4) := by
    rw [← eVariationOn.neg, eVariationOn.eq_biSup_inter_Icc]
    simp only [mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
    intro a b ha hb _hab
    have hmono : MonotoneOn (-hBias) (Set.Ici 1) :=
      fun _ hx _ hy hxy ↦ neg_le_neg (antitoneOn_hBias_Ici hx hy hxy)
    rw [hmono.eVariationOn_eq ha hb]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.neg_apply]
    linarith [(hBias_bounds_on_Ici (by linarith [Set.mem_Ici.mp ha] : (0 : ℝ) ≤ a)).2,
      (hBias_bounds_on_Ici (by linarith [Set.mem_Ici.mp hb] : (0 : ℝ) ≤ b)).1]
  calc eVariationOn hBias (Set.Icc 0 1) + eVariationOn hBias (Set.Ici 1)
    _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by rw [hleft]; gcongr
    _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num

private lemma monotoneOn_scaled_symbolS {d ν : ℝ} (hd : 0 < d) (hν : 0 < ν) :
    MonotoneOn (fun u ↦ ν * symbolS u ^ d) (Set.Icc 0 Real.pi) := fun u hu _ hv huv ↦
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (symbolS_nonneg u) (strictMonoOn_symbolS.monotoneOn hu hv huv) hd.le) hν.le

/-- Uniform total variation bound `eVariationOn (u ↦ hVar (ν * symbolS u ^ d)) [0, π] ≤ 1` for all
`d > 0` and `ν > 0`. -/
theorem eVariationOn_hVar_symbolS_le {d ν : ℝ} (hd : 0 < d) (hν : 0 < ν) :
    eVariationOn (fun u ↦ hVar (ν * symbolS u ^ d)) (Set.Icc 0 Real.pi) ≤ 1 := by
  have hmono : MonotoneOn (-(fun u ↦ hVar (ν * symbolS u ^ d))) (Set.Icc 0 Real.pi) :=
    fun u hu v hv huv ↦ neg_le_neg (antitoneOn_hVar
      (mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg u) d))
      (mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg v) d))
      (monotoneOn_scaled_symbolS hd hν hu hv huv))
  rw [← eVariationOn.neg]
  have heq := hmono.eVariationOn_eq (a := 0) (b := Real.pi) ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.pi_pos.le, le_rfl⟩
  rw [Set.inter_self] at heq; rw [heq, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Pi.neg_apply, symbolS_zero, Real.zero_rpow hd.ne', mul_zero]
  have h0 : hVar 0 = 1 := by rw [hVar_def]; norm_num
  have hpi : 0 ≤ hVar (ν * symbolS Real.pi ^ d) :=
    (hVar_bounds_on_Ici (mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg Real.pi) d))).1
  linarith

/-- Uniform total variation bound `eVariationOn (u ↦ hBias (ν * symbolS u ^ d)) [0, π] ≤ 1 / 2`
for all `d > 0` and `ν > 0`. -/
theorem eVariationOn_hBias_symbolS_le {d ν : ℝ} (hd : 0 < d) (hν : 0 < ν) :
    eVariationOn (fun u ↦ hBias (ν * symbolS u ^ d)) (Set.Icc 0 Real.pi) ≤
      ENNReal.ofReal (1 / 2) :=
  (eVariationOn.comp_le_of_monotoneOn hBias _ (monotoneOn_scaled_symbolS hd hν)
    fun u _ ↦ mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg u) d)).trans
    eVariationOn_hBias_Ici_le

private lemma boundedVariationOn_kernel_mul {d ν : ℝ} (hd : 0 < d) (hν : 0 < ν) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc 0 Real.pi)) {h : ℝ → ℝ}
    (hh : h ∈ ({hVar, hBias} : Set (ℝ → ℝ))) :
    let Mg : ℝ := max 1 (|g 0| + (eVariationOn g (Set.Icc 0 Real.pi)).toReal)
    BoundedVariationOn (fun u ↦ h (ν * symbolS u ^ d) * g u) (Set.Icc 0 Real.pi) ∧
      (∀ u ∈ Set.Icc 0 Real.pi, |h (ν * symbolS u ^ d) * g u| ≤ Mg) ∧
      (eVariationOn (fun u ↦ h (ν * symbolS u ^ d) * g u) (Set.Icc 0 Real.pi)).toReal ≤
        (eVariationOn g (Set.Icc 0 Real.pi)).toReal + Mg := by
  intro Mg
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_bound : ∀ u ∈ Set.Icc 0 Real.pi, |g u| ≤ Mg := fun u hu ↦ by
    have hdist := hg.dist_le hu ⟨le_rfl, Real.pi_pos.le⟩
    rw [Real.dist_eq] at hdist
    exact (by linarith [abs_sub_abs_le_abs_sub (g u) (g 0)] :
      |g u| ≤ |g 0| + (eVariationOn g (Set.Icc 0 Real.pi)).toReal).trans (le_max_right _ _)
  have hh_bounds : (∀ u ∈ Set.Icc 0 Real.pi, |h (ν * symbolS u ^ d)| ≤ 1) ∧
      eVariationOn (fun u ↦ h (ν * symbolS u ^ d)) (Set.Icc 0 Real.pi) ≤ 1 := by
    rcases hh with rfl | rfl
    · refine ⟨fun u _ ↦ ?_, eVariationOn_hVar_symbolS_le hd hν⟩
      have hb := hVar_bounds_on_Ici (mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg u) d))
      rw [abs_of_nonneg hb.1]; exact hb.2
    · refine ⟨fun u _ ↦ ?_, (eVariationOn_hBias_symbolS_le hd hν).trans
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))⟩
      have hb := hBias_bounds_on_Ici (mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg u) d))
      rw [abs_of_nonneg hb.1]; linarith [hb.2]
  have hF_bound : ∀ u ∈ Set.Icc 0 Real.pi, |h (ν * symbolS u ^ d) * g u| ≤ Mg := fun u hu ↦ by
    rw [abs_mul]
    calc |h (ν * symbolS u ^ d)| * |g u|
      _ ≤ 1 * Mg := mul_le_mul (hh_bounds.1 u hu) (hg_bound u hu) (abs_nonneg _) zero_le_one
      _ = Mg := one_mul Mg
  have hF_var : eVariationOn (fun u ↦ h (ν * symbolS u ^ d) * g u) (Set.Icc 0 Real.pi) ≤
      eVariationOn g (Set.Icc 0 Real.pi) + ENNReal.ofReal Mg := by
    have hmul := eVariationOn_fun_mul_le (s := Set.Icc 0 Real.pi)
      (f := fun u ↦ h (ν * symbolS u ^ d)) (g := g) (C := 1) (D := ENNReal.ofReal Mg)
      (fun u hu ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; simpa using ENNReal.ofReal_le_ofReal (hh_bounds.1 u hu))
      (fun u hu ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hg_bound u hu))
    calc eVariationOn (fun u ↦ h (ν * symbolS u ^ d) * g u) (Set.Icc 0 Real.pi)
      _ ≤ 1 * eVariationOn g (Set.Icc 0 Real.pi) +
            ENNReal.ofReal Mg *
              eVariationOn (fun u ↦ h (ν * symbolS u ^ d)) (Set.Icc 0 Real.pi) :=
        hmul
      _ ≤ 1 * eVariationOn g (Set.Icc 0 Real.pi) + ENNReal.ofReal Mg * 1 := by
          gcongr; exact hh_bounds.2
      _ = eVariationOn g (Set.Icc 0 Real.pi) + ENNReal.ofReal Mg := by simp
  have htop : eVariationOn g (Set.Icc 0 Real.pi) + ENNReal.ofReal Mg ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hg, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top htop hF_var, hF_bound, ?_⟩
  have htr := ENNReal.toReal_mono htop hF_var
  rwa [ENNReal.toReal_add hg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hMg_pos.le] at htr

/-! ### 3. General Scaled-Sum Integral Approximation -/

private lemma scaled_integral_change_of_variables (h g : ℝ → ℝ) {d ν : ℝ} (hd : 0 < d)
    (hν : 0 < ν) (n : ℕ) :
    ((n : ℝ) + 1) / Real.pi *
        ∫ u in (Real.pi / ((n : ℝ) + 1))..(Real.pi * (n : ℝ) / ((n : ℝ) + 1)),
          h (ν * symbolS u ^ d) * g u =
      ((n : ℝ) + 1) * ν ^ (-(1 / (2 * d))) / Real.pi *
        ∫ w in scaleLower d n ν..scaleUpper d n ν,
          h (w ^ (2 * d) * psiScale d (ν ^ (-(1 / (2 * d))) * w)) *
            g (ν ^ (-(1 / (2 * d))) * w) := by
  let α : ℝ := ν ^ (-(1 / (2 * d)))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hν _
  have hαβ : α * ν ^ (1 / (2 * d)) = 1 := by
    dsimp only [α]; rw [← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero]
  have ha_eq : α * scaleLower d n ν = Real.pi / ((n : ℝ) + 1) := by
    rw [scaleLower_def, show α * (Real.pi * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1)) =
      Real.pi * (α * ν ^ (1 / (2 * d))) / ((n : ℝ) + 1) by ring, hαβ, mul_one]
  have hb_eq : α * scaleUpper d n ν = Real.pi * (n : ℝ) / ((n : ℝ) + 1) := by
    rw [scaleUpper_def, show α * (Real.pi * (n : ℝ) * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1)) =
      Real.pi * (n : ℝ) * (α * ν ^ (1 / (2 * d))) / ((n : ℝ) + 1) by ring, hαβ, mul_one]
  let φ : ℝ → ℝ := fun u ↦ h (ν * (u ^ (2 * d) * psiScale d u)) * g u
  have hcongr_w : ∫ w in scaleLower d n ν..scaleUpper d n ν,
        h (w ^ (2 * d) * psiScale d (α * w)) * g (α * w) =
      ∫ w in scaleLower d n ν..scaleUpper d n ν, φ (α * w) := by
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    have hw_nn : 0 ≤ w := (le_min (by rw [scaleLower_def]; positivity)
      (by rw [scaleUpper_def]; positivity)).trans hw.1
    have hw_pow : w ^ (2 * d) = ν * (α * w) ^ (2 * d) := by
      rw [Real.mul_rpow hα_pos.le hw_nn, ← mul_assoc]
      have h1 : ν * α ^ (2 * d) = 1 := by
        dsimp only [α]
        rw [← Real.rpow_mul hν.le, show -(1 / (2 * d)) * (2 * d) = -1 by field_simp [hd.ne'],
          Real.rpow_neg_one, mul_inv_cancel₀ hν.ne']
      rw [h1, one_mul]
    dsimp only [φ]; rw [hw_pow, mul_assoc]
  rw [show ν ^ (-(1 / (2 * d))) = α from rfl, hcongr_w,
    intervalIntegral.integral_comp_mul_left φ hα_pos.ne', ha_eq, hb_eq]
  have hcongr_u : ∫ u in (Real.pi / ((n : ℝ) + 1))..(Real.pi * (n : ℝ) / ((n : ℝ) + 1)),
        h (ν * symbolS u ^ d) * g u =
      ∫ u in (Real.pi / ((n : ℝ) + 1))..(Real.pi * (n : ℝ) / ((n : ℝ) + 1)), φ u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have ha_mem : Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
    have hb_mem : Real.pi * (n : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
    dsimp only [φ]
    rw [symbolS_rpow_eq_mul_psiScale hd
      ((le_min ha_mem.1 hb_mem.1).trans hu.1) (hu.2.trans (max_le ha_mem.2 hb_mem.2))]
  rw [hcongr_u, smul_eq_mul]
  field_simp [hα_pos.ne', Real.pi_pos.ne']

/-- Uniform `O(1)` scaled-sum approximation for any function `g` of bounded variation on `[0, π]`
and either scaling kernel `h ∈ {hVar, hBias}`. -/
theorem lemma_general_scaled_sum_of_boundedVariationOn {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc 0 Real.pi)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν → ∀ h ∈ ({hVar, hBias} : Set (ℝ → ℝ)),
      |∑ j : Fin n, h (ν * symbolS (gridPoint n j) ^ d) * g (gridPoint n j) -
          ((n : ℝ) + 1) * ν ^ (-(1 / (2 * d))) / Real.pi *
            ∫ w in scaleLower d n ν..scaleUpper d n ν,
              h (w ^ (2 * d) * psiScale d (ν ^ (-(1 / (2 * d))) * w)) *
                g (ν ^ (-(1 / (2 * d))) * w)| ≤ C := by
  let Mg : ℝ := max 1 (|g 0| + (eVariationOn g (Set.Icc 0 Real.pi)).toReal)
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2 * Mg + (eVariationOn g (Set.Icc 0 Real.pi)).toReal, by positivity, ?_⟩
  intro n hn ν hν h hh
  obtain ⟨hF_bv, hF_bound, hF_toReal⟩ := boundedVariationOn_kernel_mul hd hν hg hh
  rw [← scaled_integral_change_of_variables h g hd hν n]
  linarith [riemannSum_gridPoint_sub_integral_le hF_bv hF_bound hn]

private lemma boundedVariationOn_of_contDiffOn {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) :
    BoundedVariationOn g (Set.Icc 0 Real.pi) := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 Real.pi) isCompact_Icc
  have hloc := hK.locallyBoundedVariationOn 0 Real.pi ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.pi_pos.le, le_rfl⟩
  rwa [Set.inter_self] at hloc

/-- Uniform `O(1)` scaled-sum approximation for continuously differentiable `g` on `[0, π]` and
`h ∈ {hVar, hBias}`. -/
theorem lemma_general_scaled_sum {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν → ∀ h ∈ ({hVar, hBias} : Set (ℝ → ℝ)),
      |∑ j : Fin n, h (ν * symbolS (gridPoint n j) ^ d) * g (gridPoint n j) -
          ((n : ℝ) + 1) * ν ^ (-(1 / (2 * d))) / Real.pi *
            ∫ w in scaleLower d n ν..scaleUpper d n ν,
              h (w ^ (2 * d) * psiScale d (ν ^ (-(1 / (2 * d))) * w)) *
                g (ν ^ (-(1 / (2 * d))) * w)| ≤ C :=
  lemma_general_scaled_sum_of_boundedVariationOn hd (boundedVariationOn_of_contDiffOn hg)

/-- Specialization of the uniform `O(1)` scaled-sum approximation to `hVar`. -/
theorem lemma_general_scaled_sum_hVar {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν →
      |∑ j : Fin n, hVar (ν * symbolS (gridPoint n j) ^ d) * g (gridPoint n j) -
          ((n : ℝ) + 1) * ν ^ (-(1 / (2 * d))) / Real.pi *
            ∫ w in scaleLower d n ν..scaleUpper d n ν,
              hVar (w ^ (2 * d) * psiScale d (ν ^ (-(1 / (2 * d))) * w)) *
                g (ν ^ (-(1 / (2 * d))) * w)| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := lemma_general_scaled_sum hd hg
  exact ⟨C, hC, fun n hn ν hν ↦ hbound n hn ν hν hVar (by simp)⟩

/-- Specialization of the uniform `O(1)` scaled-sum approximation to `hBias`. -/
theorem lemma_general_scaled_sum_hBias {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν →
      |∑ j : Fin n, hBias (ν * symbolS (gridPoint n j) ^ d) * g (gridPoint n j) -
          ((n : ℝ) + 1) * ν ^ (-(1 / (2 * d))) / Real.pi *
            ∫ w in scaleLower d n ν..scaleUpper d n ν,
              hBias (w ^ (2 * d) * psiScale d (ν ^ (-(1 / (2 * d))) * w)) *
                g (ν ^ (-(1 / (2 * d))) * w)| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := lemma_general_scaled_sum hd hg
  exact ⟨C, hC, fun n hn ν hν ↦ hbound n hn ν hν hBias (by simp)⟩

/-! ### 4. Improper Beta Integral Evaluations and Positivity of Constants -/

private lemma integral_hVar_rpow {d : ℝ} (hd : 1 / 2 ≤ d) :
    ∫ w in Set.Ioi (0 : ℝ), hVar (w ^ (2 * d)) =
      (1 / (2 * d)) * ProbabilityTheory.beta (1 / (2 * d)) (2 - 1 / (2 * d)) := by
  have hd_pos : 0 < d := by linarith
  let p : ℝ := 1 / (2 * d)
  have hp_pos : 0 < p := by positivity
  have hb_pos : 0 < 2 - p := by
    dsimp only [p]; linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * d) (by positivity)]
  rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun w ↦ hVar (w ^ (2 * d))) hp_pos]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (p * x ^ (p - 1)) • hVar ((x ^ p) ^ (2 * d)) =
      ∫ x in Set.Ioi (0 : ℝ), p * (x ^ (p - 1) * (1 + x) ^ (-(p + (2 - p)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [hVar_def, smul_eq_mul, ← Real.rpow_mul hx.le,
      show p * (2 * d) = 1 by dsimp only [p]; field_simp [hd_pos.ne'], Real.rpow_one,
      show -(p + (2 - p)) = (-2 : ℝ) by ring, Real.rpow_neg (by linarith : 0 ≤ 1 + x),
      Real.rpow_two, one_div]
    ring
  rw [hcongr, integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow hp_pos hb_pos]

private lemma integrableOn_hVar_rpow {d : ℝ} (hd : 1 / 2 ≤ d) :
    IntegrableOn (fun w : ℝ ↦ hVar (w ^ (2 * d))) (Set.Ioi 0) := by
  by_contra hnot
  have hz : ∫ w in Set.Ioi (0 : ℝ), hVar (w ^ (2 * d)) = 0 := integral_undef hnot
  rw [integral_hVar_rpow hd] at hz
  have hd_pos : 0 < d := by linarith
  have ha : 0 < 1 / (2 * d) := by positivity
  have hb : 0 < 2 - 1 / (2 * d) := by
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * d) (by positivity)]
  linarith [mul_pos ha (ProbabilityTheory.beta_pos ha hb)]

/-- Improper integral `(f₀ / π) ∫_0^∞ (1 + w^{2d})⁻² dw = constC1 f₀ d` for `d ≥ 1 / 2`. -/
theorem integral_hVar_rpow_eq_constC1 {f₀ d : ℝ} (hd : 1 / 2 ≤ d) :
    (f₀ / Real.pi) * (∫ w in Set.Ioi (0 : ℝ), hVar (w ^ (2 * d))) = constC1 f₀ d := by
  rw [integral_hVar_rpow hd, constC1_def]; ring

/-- Strict positivity `0 < constC1 f₀ d` when `f₀ > 0` and `d ≥ 1 / 2`. -/
theorem constC1_pos {f₀ d : ℝ} (hf₀ : 0 < f₀) (hd : 1 / 2 ≤ d) : 0 < constC1 f₀ d := by
  rw [constC1_def]
  have hd_pos : 0 < d := by linarith
  have ha : 0 < 1 / (2 * d) := by positivity
  have hb : 0 < 2 - 1 / (2 * d) := by
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * d) (by positivity)]
  have hbeta := ProbabilityTheory.beta_pos ha hb
  positivity

/-- At the boundary order `d = 1 / 2`, the variance constant simplifies to `f₀ / π`. -/
theorem constC1_half (f₀ : ℝ) : constC1 f₀ (1 / 2) = f₀ / Real.pi := by
  rw [constC1_def, show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, ProbabilityTheory.beta_one_right zero_lt_one]
  ring

private lemma one_sub_inv_two_mul_pos {d : ℝ} (hd : 1 / 2 < d) : 0 < 1 - 1 / (2 * d) := by
  have hlt : 1 / (2 * d) < 1 := (div_lt_one (by linarith : (0 : ℝ) < 2 * d)).mpr (by linarith)
  linarith

private lemma integral_hBias_rpow {d : ℝ} (hd : 1 / 2 < d) :
    ∫ w in Set.Ioi (0 : ℝ), hBias (w ^ (2 * d)) =
      (1 / (2 * d)) * ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d)) := by
  have hd_pos : 0 < d := by linarith
  let p : ℝ := 1 / (2 * d)
  have hp_pos : 0 < p := by positivity
  have ha_pos : 0 < 1 + p := by positivity
  have hb_pos : 0 < 1 - p := one_sub_inv_two_mul_pos hd
  rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun w ↦ hBias (w ^ (2 * d))) hp_pos]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (p * x ^ (p - 1)) • hBias ((x ^ p) ^ (2 * d)) =
      ∫ x in Set.Ioi (0 : ℝ), p * (x ^ ((1 + p) - 1) * (1 + x) ^ (-((1 + p) + (1 - p)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [hBias_def, smul_eq_mul, ← Real.rpow_mul hx.le,
      show p * (2 * d) = 1 by dsimp only [p]; field_simp [hd_pos.ne'], Real.rpow_one,
      show -((1 + p) + (1 - p)) = (-2 : ℝ) by ring, Real.rpow_neg (by linarith : 0 ≤ 1 + x),
      Real.rpow_two, show (1 + p) - 1 = p by ring,
      show p * x ^ (p - 1) * (x / (1 + x) ^ 2) = p * (x ^ (p - 1) * x * ((1 + x) ^ 2)⁻¹) by ring,
      ← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [hcongr, integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow ha_pos hb_pos,
    ProbabilityTheory.beta_comm]

private lemma integrableOn_hBias_rpow {d : ℝ} (hd : 1 / 2 < d) :
    IntegrableOn (fun w : ℝ ↦ hBias (w ^ (2 * d))) (Set.Ioi 0) := by
  by_contra hnot
  have hz : ∫ w in Set.Ioi (0 : ℝ), hBias (w ^ (2 * d)) = 0 := integral_undef hnot
  rw [integral_hBias_rpow hd] at hz
  have hd_pos : 0 < d := by linarith
  have hp : 0 < 1 / (2 * d) := by positivity
  have ha : 0 < 1 - 1 / (2 * d) := one_sub_inv_two_mul_pos hd
  have hb : 0 < 1 + 1 / (2 * d) := by positivity
  linarith [mul_pos hp (ProbabilityTheory.beta_pos ha hb)]

/-- Improper integral `(τ² (2d - 1) / π) ∫_0^∞ w^{2d} (1 + w^{2d})⁻² dw = constC2 τ d`
for `d > 1 / 2`. -/
theorem integral_hBias_rpow_eq_constC2 {τ d : ℝ} (hd : 1 / 2 < d) :
    (τ ^ 2 * (2 * d - 1) / Real.pi) * (∫ w in Set.Ioi (0 : ℝ), hBias (w ^ (2 * d))) =
      constC2 τ d := by
  rw [integral_hBias_rpow hd, constC2_def]; ring

/-- Strict positivity `0 < constC2 τ d` when `τ > 0` and `d > 1 / 2`. -/
theorem constC2_pos {τ d : ℝ} (hτ : 0 < τ) (hd : 1 / 2 < d) : 0 < constC2 τ d := by
  rw [constC2_def]
  have hd_pos : 0 < d := by linarith
  have h2d : 0 < 2 * d - 1 := by linarith
  have ha : 0 < 1 - 1 / (2 * d) := one_sub_inv_two_mul_pos hd
  have hb : 0 < 1 + 1 / (2 * d) := by positivity
  have hbeta := ProbabilityTheory.beta_pos ha hb
  positivity

/-! ### 5. Asymptotic Evaluations of Scaled Spectral Sums Across All Three Regimes -/

private lemma scaleLower_pos {d ν : ℝ} (hν : 0 < ν) (n : ℕ) : 0 < scaleLower d n ν := by
  rw [scaleLower_def]
  have hpow : 0 < ν ^ (1 / (2 * d)) := Real.rpow_pos_of_pos hν _
  positivity

private lemma scaleLower_le_scaleUpper {d ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) :
    scaleLower d n ν ≤ scaleUpper d n ν := by
  rw [scaleLower_def, scaleUpper_def, div_le_div_iff_of_pos_right (by positivity)]
  have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpow : 0 ≤ ν ^ (1 / (2 * d)) := Real.rpow_nonneg hν.le _
  have hpi_pow : 0 ≤ Real.pi * ν ^ (1 / (2 * d)) := mul_nonneg Real.pi_pos.le hpow
  nlinarith

private lemma mapsTo_scale_mul_Ioc {d ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    MapsTo (fun w ↦ ν ^ (-(1 / (2 * d))) * w)
      (Set.Ioc (scaleLower d n ν) (scaleUpper d n ν)) (Set.Icc 0 Real.pi) := by
  intro w hw
  have hα_pos : 0 < ν ^ (-(1 / (2 * d))) := Real.rpow_pos_of_pos hν _
  have hαβ : ν ^ (-(1 / (2 * d))) * ν ^ (1 / (2 * d)) = 1 := by
    rw [← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero]
  have h1 : ν ^ (-(1 / (2 * d))) * scaleUpper d n ν ≤ Real.pi := by
    rw [scaleUpper_def, show ν ^ (-(1 / (2 * d))) *
        (Real.pi * (n : ℝ) * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1)) =
      Real.pi * (n : ℝ) * (ν ^ (-(1 / (2 * d))) * ν ^ (1 / (2 * d))) / ((n : ℝ) + 1) by ring,
      hαβ, mul_one, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact ⟨mul_nonneg hα_pos.le ((scaleLower_pos hν n).trans hw.1).le,
    (mul_le_mul_of_nonneg_left hw.2 hα_pos.le).trans h1⟩

private lemma tendsto_natCast_add_one_div :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hn_pos.ne']

private lemma tendsto_scaleLower_zero {d : ℝ} {ν : ℕ → ℝ}
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ scaleLower d n (ν n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv := tendsto_natCast_add_one_div.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hn_pos.ne']
  have hprod : Tendsto (fun n : ℕ ↦
      Real.pi * ((n : ℝ) / ((n : ℝ) + 1)) * ((ν n) ^ (1 / (2 * d)) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := Real.pi)).mul h1).mul hνn
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [scaleLower_def]; field_simp [hn_pos.ne']

private lemma tendsto_scaleUpper_atTop {d : ℝ} (hd : 0 < d) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop) :
    Tendsto (fun n : ℕ ↦ scaleUpper d n (ν n)) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * d))).comp hν
  refine tendsto_atTop_mono' atTop ?_ (hpow.const_mul_atTop (by positivity : 0 < Real.pi / 2))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn
  rw [scaleUpper_def, le_div_iff₀ (by positivity)]
  have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpi_pow : 0 < Real.pi * (ν n) ^ (1 / (2 * d)) :=
    mul_pos Real.pi_pos (Real.rpow_pos_of_pos hνn _)
  have hstep : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by linarith
  calc Real.pi / 2 * (ν n) ^ (1 / (2 * d)) * ((n : ℝ) + 1)
    _ = Real.pi * (ν n) ^ (1 / (2 * d)) * (((n : ℝ) + 1) / 2) := by ring
    _ ≤ Real.pi * (ν n) ^ (1 / (2 * d)) * (n : ℝ) := mul_le_mul_of_nonneg_left hstep hpi_pow.le
    _ = Real.pi * (n : ℝ) * (ν n) ^ (1 / (2 * d)) := by ring

private lemma tendsto_rpow_neg_mul_zero {d : ℝ} (hd : 0 < d) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop) (w : ℝ) :
    Tendsto (fun n : ℕ ↦ (ν n) ^ (-(1 / (2 * d))) * w) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * d))).comp hν
  have hinv : Tendsto (fun n : ℕ ↦ ((ν n) ^ (1 / (2 * d)))⁻¹ * w) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hpow).mul_const w
  refine hinv.congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0] with n hνn
  rw [Real.rpow_neg hνn.le]

private lemma integrableOn_comp_mul_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) {c : ℝ}
    (hc : 0 < c) : IntegrableOn (fun w ↦ f (c * w)) (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine ((hf.integrable_indicator measurableSet_Ioi).comp_mul_left' hc.ne').congr
    (ae_of_all _ fun w ↦ ?_)
  by_cases hw : 0 < w
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hw),
      Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos hc hw))]
  · have hcw : ¬ 0 < c * w := fun h ↦ hw (pos_of_mul_pos_right h hc.le)
    simp [Set.indicator_of_notMem (show w ∉ Set.Ioi 0 from hw),
      Set.indicator_of_notMem (show c * w ∉ Set.Ioi 0 from hcw)]

private lemma scaled_kernel_integral_tendsto {d : ℝ} (hd : 0 < d) {h g : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ici 0))
    (hg : ContinuousOn g (Set.Icc 0 Real.pi))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (hdom_pt : ∀ w > 0, ∀ u ∈ Set.Icc 0 Real.pi,
      |h (w ^ (2 * d) * psiScale d u) * g u| ≤ bound w)
    (hbound_nn : ∀ w > 0, 0 ≤ bound w)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        ∫ w in scaleLower d n (ν n)..scaleUpper d n (ν n),
          h (w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w)) *
            g ((ν n) ^ (-(1 / (2 * d))) * w))
      atTop (𝓝 (g 0 * ∫ w in Set.Ioi (0 : ℝ), h (w ^ (2 * d)))) := by
  let F : ℕ → ℝ → ℝ := fun n w ↦
    (Set.Ioc (scaleLower d n (ν n)) (scaleUpper d n (ν n))).indicator
      (fun w ↦ h (w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w)) *
        g ((ν n) ^ (-(1 / (2 * d))) * w)) w
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hν.eventually_gt_atTop 0] with n hνn
    dsimp only [F]
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun w (hw : w ∈ Set.Ioc _ _) ↦ (scaleLower_pos hνn n).trans hw.1]
    have hmaps := mapsTo_scale_mul_Ioc (d := d) hνn n
    have hcont_arg : ContinuousOn
        (fun w ↦ w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w))
        (Set.Ioc (scaleLower d n (ν n)) (scaleUpper d n (ν n))) :=
      (Real.continuous_rpow_const (by positivity)).continuousOn.mul
        ((continuousOn_psiScale hd).comp (continuous_const_mul _).continuousOn hmaps)
    have hmaps_arg : MapsTo (fun w ↦ w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w))
        (Set.Ioc (scaleLower d n (ν n)) (scaleUpper d n (ν n))) (Set.Ici 0) := fun w hw ↦
      mul_nonneg (Real.rpow_nonneg ((scaleLower_pos hνn n).trans hw.1).le _)
        ((by positivity : 0 ≤ (2 / Real.pi) ^ (2 * d)).trans
          (psiScale_bounds_on_Icc hd (hmaps hw)).1)
    have hcont_h := hh_cont.comp hcont_arg hmaps_arg
    have hcont_g := hg.comp (continuous_const_mul _).continuousOn hmaps
    exact (hcont_h.mul hcont_g).aestronglyMeasurable measurableSet_Ioc
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ w ∂volume.restrict (Set.Ioi 0), ‖F n w‖ ≤ bound w := by
    filter_upwards [hν.eventually_gt_atTop 0] with n hνn
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_
    rw [Set.mem_Ioi] at hw; dsimp only [F]
    by_cases hwI : w ∈ Set.Ioc (scaleLower d n (ν n)) (scaleUpper d n (ν n))
    · rw [Set.indicator_of_mem hwI, Real.norm_eq_abs]
      exact hdom_pt w hw _ (mapsTo_scale_mul_Ioc (d := d) hνn n hwI)
    · rw [Set.indicator_of_notMem hwI, norm_zero]; exact hbound_nn w hw
  have hlim : ∀ᵐ w ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun n ↦ F n w) atTop (𝓝 (h (w ^ (2 * d)) * g 0)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_
    rw [Set.mem_Ioi] at hw
    have hα_lim := tendsto_rpow_neg_mul_zero hd hν w
    have hg_lim : Tendsto (fun n : ℕ ↦ g ((ν n) ^ (-(1 / (2 * d))) * w)) atTop (𝓝 (g 0)) := by
      have hmem : ∀ᶠ n : ℕ in atTop, (ν n) ^ (-(1 / (2 * d))) * w ∈ Set.Icc 0 Real.pi := by
        filter_upwards [hν.eventually_gt_atTop 0,
          hα_lim.eventually (Iio_mem_nhds Real.pi_pos)] with n hνn hlt
        exact ⟨mul_nonneg (Real.rpow_nonneg hνn.le _) hw.le, hlt.le⟩
      exact (hg 0 ⟨le_rfl, Real.pi_pos.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim hmem)
    have hh_lim : Tendsto (fun n : ℕ ↦
        h (w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w)))
        atTop (𝓝 (h (w ^ (2 * d)))) := by
      have harg : Tendsto (fun n : ℕ ↦
          w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w)) atTop (𝓝 (w ^ (2 * d))) := by
        simpa using tendsto_const_nhds.mul ((tendsto_psiScale_zero d).comp hα_lim)
      have harg_mem : ∀ᶠ n : ℕ in atTop,
          w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w) ∈ Set.Ici 0 := by
        filter_upwards [hν.eventually_gt_atTop 0,
          hα_lim.eventually (Iio_mem_nhds Real.pi_pos)] with n hνn hlt
        have hu_mem : (ν n) ^ (-(1 / (2 * d))) * w ∈ Set.Icc 0 Real.pi :=
          ⟨mul_nonneg (Real.rpow_nonneg hνn.le _) hw.le, hlt.le⟩
        exact mul_nonneg (Real.rpow_nonneg hw.le _)
          ((by positivity : 0 ≤ (2 / Real.pi) ^ (2 * d)).trans
            (psiScale_bounds_on_Icc hd hu_mem).1)
      exact (hh_cont (w ^ (2 * d)) (Real.rpow_nonneg hw.le _)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg harg_mem)
    refine (hh_lim.mul hg_lim).congr' ?_
    filter_upwards [(tendsto_scaleLower_zero hνn).eventually (Iio_mem_nhds hw),
      (tendsto_scaleUpper_atTop hd hν).eventually (Ici_mem_atTop w)] with n hwa hwb
    have hmem : w ∈ Set.Ioc (scaleLower d n (ν n)) (scaleUpper d n (ν n)) := ⟨hwa, hwb⟩
    dsimp only [F]; rw [Set.indicator_of_mem hmem]
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hmeas hdom hbound_int hlim
  rw [integral_mul_const, mul_comm] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn
  dsimp only [F]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (fun w (hw : w ∈ Set.Ioc _ _) ↦ (scaleLower_pos hνn n).trans hw.1),
    intervalIntegral.integral_of_le (scaleLower_le_scaleUpper hνn hn)]

private lemma tendsto_scaled_sum_of_integral_limit {d : ℝ} (hd : 0 < d) {h g : ℝ → ℝ}
    (hh : h ∈ ({hVar, hBias} : Set (ℝ → ℝ))) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi))
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) {L : ℝ}
    (hint : Tendsto (fun n : ℕ ↦
        ∫ w in scaleLower d n (ν n)..scaleUpper d n (ν n),
          h (w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w)) *
            g ((ν n) ^ (-(1 / (2 * d))) * w)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
        ∑ j : Fin n, h (ν n * symbolS (gridPoint n j) ^ d) * g (gridPoint n j))
      atTop (𝓝 (L / Real.pi)) := by
  obtain ⟨C, _, hbound⟩ := lemma_general_scaled_sum hd hg
  let I : ℕ → ℝ := fun n ↦
    ∫ w in scaleLower d n (ν n)..scaleUpper d n (ν n),
      h (w ^ (2 * d) * psiScale d ((ν n) ^ (-(1 / (2 * d))) * w)) *
        g ((ν n) ^ (-(1 / (2 * d))) * w)
  have hmain : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * (1 / Real.pi) * I n)
      atTop (𝓝 (L / Real.pi)) := by
    have h1 := (tendsto_natCast_add_one_div.mul
      (tendsto_const_nhds (x := 1 / Real.pi))).mul hint
    rw [one_mul, show (1 / Real.pi) * L = L / Real.pi by ring] at h1
    exact h1
  have herr : Tendsto (fun n : ℕ ↦ ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
        (∑ j : Fin n, h (ν n * symbolS (gridPoint n j) ^ d) * g (gridPoint n j)) -
        (((n : ℝ) + 1) / (n : ℝ)) * (1 / Real.pi) * I n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ C * ((ν n) ^ (1 / (2 * d)) / (n : ℝ))) ?_
      (by simpa using hνn.const_mul C)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < (ν n) ^ (1 / (2 * d)) := Real.rpow_pos_of_pos hνn_pos _
    have hαβ : (ν n) ^ (1 / (2 * d)) * (ν n) ^ (-(1 / (2 * d))) = 1 := by
      rw [← Real.rpow_add hνn_pos, add_neg_cancel, Real.rpow_zero]
    have hdiff : ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
          (∑ j : Fin n, h (ν n * symbolS (gridPoint n j) ^ d) * g (gridPoint n j)) -
          (((n : ℝ) + 1) / (n : ℝ)) * (1 / Real.pi) * I n =
        ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
          (∑ j : Fin n, h (ν n * symbolS (gridPoint n j) ^ d) * g (gridPoint n j) -
            ((n : ℝ) + 1) * (ν n) ^ (-(1 / (2 * d))) / Real.pi * I n) := by
      rw [mul_sub]; congr 1
      calc (((n : ℝ) + 1) / (n : ℝ)) * (1 / Real.pi) * I n
        _ = (((n : ℝ) + 1) / (n : ℝ)) * (1 / Real.pi) *
              ((ν n) ^ (1 / (2 * d)) * (ν n) ^ (-(1 / (2 * d)))) * I n := by rw [hαβ, mul_one]
        _ = ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
              (((n : ℝ) + 1) * (ν n) ^ (-(1 / (2 * d))) / Real.pi * I n) := by ring
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (div_pos hpow_pos hn_pos), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound n hn (ν n) hνn_pos h hh) (div_pos hpow_pos hn_pos).le
  simpa using herr.add hmain

private lemma tendsto_scaled_var_sum_ge_half {d : ℝ} (hd : 1 / 2 ≤ d) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
        ∑ j : Fin n, g (gridPoint n j) / (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2)
      atTop (𝓝 (constC1 (g 0) d)) := by
  have hd_pos : 0 < d := by linarith
  let c₀ : ℝ := 2 / Real.pi
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨u₀, _, hu₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, Real.pi_pos.le⟩ hg.continuousOn.abs
  let M : ℝ := |g u₀|
  have hh_cont : ContinuousOn hVar (Set.Ici 0) := by
    rw [show hVar = fun z ↦ 1 / (1 + z) ^ 2 from funext hVar_def]
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun z hz ↦ by
      have : 0 ≤ z := hz; positivity
  have hint_lim := scaled_kernel_integral_tendsto hd_pos hh_cont hg.continuousOn
    (bound := fun w ↦ M * hVar ((c₀ * w) ^ (2 * d)))
    ((integrableOn_comp_mul_Ioi (integrableOn_hVar_rpow hd) hc₀_pos).const_mul M)
    (fun w hw u hu ↦ by
      have hpsi_lb : c₀ ^ (2 * d) ≤ psiScale d u := (psiScale_bounds_on_Icc hd_pos hu).1
      have hpow_le : (c₀ * w) ^ (2 * d) ≤ w ^ (2 * d) * psiScale d u := by
        rw [Real.mul_rpow hc₀_pos.le hw.le, mul_comm (c₀ ^ (2 * d))]
        exact mul_le_mul_of_nonneg_left hpsi_lb (Real.rpow_nonneg hw.le _)
      have harg_nn : 0 ≤ w ^ (2 * d) * psiScale d u :=
        mul_nonneg (Real.rpow_nonneg hw.le _) ((by positivity : 0 ≤ c₀ ^ (2 * d)).trans hpsi_lb)
      rw [abs_mul, abs_of_nonneg (hVar_bounds_on_Ici harg_nn).1, mul_comm M]
      exact mul_le_mul (antitoneOn_hVar (Real.rpow_nonneg (mul_nonneg hc₀_pos.le hw.le) _)
        harg_nn hpow_le) (hu₀ hu) (abs_nonneg _)
        (hVar_bounds_on_Ici (Real.rpow_nonneg (mul_nonneg hc₀_pos.le hw.le) _)).1)
    (fun w hw ↦ mul_nonneg (abs_nonneg _)
      (hVar_bounds_on_Ici (Real.rpow_nonneg (mul_nonneg hc₀_pos.le hw.le) _)).1) hν hνn
  have hsum := tendsto_scaled_sum_of_integral_limit hd_pos (by simp : hVar ∈ _) hg hν hνn hint_lim
  rw [mul_div_right_comm, integral_hVar_rpow_eq_constC1 hd] at hsum
  exact hsum.congr fun n ↦ by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hVar_def]; ring

/-- Consistent-regime (`d > 1 / 2`) additive limit of the normalized variance spectral sum:
`(ν_n^{1/(2d)} / n) ∑_j g(x_j) / (1 + ν_n s(x_j)^d)² → constC1 (g 0) d`. -/
theorem tendsto_scaled_var_sum_gt_half {d : ℝ} (hd : 1 / 2 < d) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
        ∑ j : Fin n, g (gridPoint n j) / (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2)
      atTop (𝓝 (constC1 (g 0) d)) :=
  tendsto_scaled_var_sum_ge_half hd.le hg hν hνn

/-- Consistent-regime (`d > 1 / 2`) multiplicative `(1 + o(1))` variance spectral sum limit when
`0 < g 0`. -/
theorem tendsto_scaled_var_sum_gt_half_mul {d : ℝ} (hd : 1 / 2 < d) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) (hg0 : 0 < g 0) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        ((1 / (n : ℝ)) *
            ∑ j : Fin n, g (gridPoint n j) / (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2) /
          (constC1 (g 0) d * (ν n) ^ (-(1 / (2 * d)))))
      atTop (𝓝 1) := by
  have hc1_pos : 0 < constC1 (g 0) d := constC1_pos hg0 hd.le
  have hlim := (tendsto_scaled_var_sum_gt_half hd hg hν hνn).div_const (constC1 (g 0) d)
  rw [div_self hc1_pos.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0] with n hνn_pos
  rw [Real.rpow_neg hνn_pos.le]
  field_simp [hc1_pos.ne', (Real.rpow_pos_of_pos hνn_pos (1 / (2 * d))).ne']

/-- Consistent-regime (`d > 1 / 2`) additive limit of the normalized bias spectral sum:
`(ν_n^{1/(2d)} / n) ∑_j (ν_n s(x_j)^d) / (1 + ν_n s(x_j)^d)² →
(1 / (2 d π)) B(1 - 1/(2d), 1 + 1/(2d))`. -/
theorem tendsto_scaled_bias_sum_gt_half {d : ℝ} (hd : 1 / 2 < d) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) *
        ∑ j : Fin n, (ν n * symbolS (gridPoint n j) ^ d) /
          (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2)
      atTop
      (𝓝 ((1 / (2 * d * Real.pi)) *
        ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d)))) := by
  have hd_pos : 0 < d := by linarith
  let c₀ : ℝ := 2 / Real.pi
  have hc₀_pos : 0 < c₀ := by positivity
  let c : ℝ := c₀ ^ (2 * d)
  have hc_pos : 0 < c := by positivity
  have hh_cont : ContinuousOn hBias (Set.Ici 0) := by
    rw [show hBias = fun z ↦ z / (1 + z) ^ 2 from funext hBias_def]
    exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2) fun z hz ↦ by
      have : 0 ≤ z := hz; positivity
  have hint_lim := scaled_kernel_integral_tendsto hd_pos hh_cont (g := fun _ ↦ 1) continuousOn_const
    (bound := fun w ↦ c⁻¹ * hBias ((c₀ * w) ^ (2 * d)))
    ((integrableOn_comp_mul_Ioi (integrableOn_hBias_rpow hd) hc₀_pos).const_mul c⁻¹)
    (fun w hw u hu ↦ by
      have hpsi := psiScale_bounds_on_Icc hd_pos hu
      have hwpow_nn : 0 ≤ w ^ (2 * d) := Real.rpow_nonneg hw.le _
      have harg_nn : 0 ≤ w ^ (2 * d) * psiScale d u := mul_nonneg hwpow_nn (hc_pos.le.trans hpsi.1)
      rw [mul_one, abs_of_nonneg (hBias_bounds_on_Ici harg_nn).1, hBias_def, hBias_def]
      have hnum : w ^ (2 * d) * psiScale d u ≤ c⁻¹ * (c₀ * w) ^ (2 * d) := by
        rw [Real.mul_rpow hc₀_pos.le hw.le, show c₀ ^ (2 * d) = c from rfl, ← mul_assoc,
          inv_mul_cancel₀ hc_pos.ne', one_mul]
        simpa using mul_le_mul_of_nonneg_left hpsi.2 hwpow_nn
      have hden : (1 + (c₀ * w) ^ (2 * d)) ^ 2 ≤ (1 + w ^ (2 * d) * psiScale d u) ^ 2 := by
        have hcw : (c₀ * w) ^ (2 * d) ≤ w ^ (2 * d) * psiScale d u := by
          rw [Real.mul_rpow hc₀_pos.le hw.le, mul_comm (c₀ ^ (2 * d))]
          exact mul_le_mul_of_nonneg_left hpsi.1 hwpow_nn
        have h1 : 0 ≤ 1 + (c₀ * w) ^ (2 * d) := by positivity
        nlinarith
      calc w ^ (2 * d) * psiScale d u / (1 + w ^ (2 * d) * psiScale d u) ^ 2
        _ ≤ (c⁻¹ * (c₀ * w) ^ (2 * d)) / (1 + (c₀ * w) ^ (2 * d)) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = c⁻¹ * ((c₀ * w) ^ (2 * d) / (1 + (c₀ * w) ^ (2 * d)) ^ 2) := by ring)
    (fun w hw ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le)
      (hBias_bounds_on_Ici (Real.rpow_nonneg (mul_nonneg hc₀_pos.le hw.le) _)).1) hν hνn
  have hsum := tendsto_scaled_sum_of_integral_limit hd_pos (by simp : hBias ∈ _)
    (g := fun _ ↦ 1) contDiffOn_const hν hνn hint_lim
  rw [one_mul, integral_hBias_rpow hd,
    show ((1 / (2 * d)) * ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d))) / Real.pi =
      (1 / (2 * d * Real.pi)) *
        ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d)) by ring] at hsum
  exact hsum.congr fun n ↦ by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hBias_def, mul_one]

/-- Boundary-regime (`d = 1 / 2`) additive normalized variance spectral sum limit:
`(ν_n / n) ∑_j g(x_j) / (1 + ν_n √s(x_j))² → g(0) / π`. -/
theorem tendsto_boundary_var_sum {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (ν n / (n : ℝ)) *
        ∑ j : Fin n, g (gridPoint n j) / (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2)
      atTop (𝓝 (g 0 / Real.pi)) := by
  have h12 : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hbase :=
    tendsto_scaled_var_sum_ge_half (d := 1 / 2) le_rfl hg hν (by simpa [h12] using hνn)
  rw [constC1_half] at hbase
  exact hbase.congr fun n ↦ by
    rw [h12, Real.rpow_one]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.sqrt_eq_rpow]

/-- Boundary-regime (`d = 1 / 2`) multiplicative `(1 + o(1))` variance spectral sum limit when
`0 < g 0`. -/
theorem tendsto_boundary_var_sum_mul {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi)) (hg0 : 0 < g 0) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        ((1 / (n : ℝ)) *
            ∑ j : Fin n, g (gridPoint n j) /
              (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
          (g 0 / (Real.pi * ν n)))
      atTop (𝓝 1) := by
  have hc_pos : 0 < g 0 / Real.pi := div_pos hg0 Real.pi_pos
  have hlim := (tendsto_boundary_var_sum hg hν hνn).div_const (g 0 / Real.pi)
  rw [div_self hc_pos.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0] with n hνn_pos
  field_simp [hg0.ne', Real.pi_pos.ne', hνn_pos.ne']

private lemma abs_hBias_sub_hBias_le {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    |hBias z₂ - hBias z₁| ≤ |z₂ - z₁| / (1 + min z₁ z₂) ^ 2 := by
  rw [hBias_sub_hBias (by linarith) (by linarith), abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < (1 + z₁) ^ 2 * (1 + z₂) ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |1 - z₁ * z₂| ≤ (1 + z₁) * (1 + z₂) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h2 : (1 + min z₁ z₂) ^ 2 ≤ (1 + z₁) * (1 + z₂) := by
    rcases le_total z₁ z₂ with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> nlinarith
  have h3 : (1 + min z₁ z₂) ^ 2 * ((1 + z₁) * (1 + z₂)) ≤ (1 + z₁) ^ 2 * (1 + z₂) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + z₁) (by linarith : 0 ≤ 1 + z₂)]
  calc |z₂ - z₁| * |1 - z₁ * z₂| * (1 + min z₁ z₂) ^ 2
    _ ≤ |z₂ - z₁| * ((1 + z₁) * (1 + z₂)) * (1 + min z₁ z₂) ^ 2 := by gcongr
    _ = |z₂ - z₁| * ((1 + min z₁ z₂) ^ 2 * ((1 + z₁) * (1 + z₂))) := by ring
    _ ≤ |z₂ - z₁| * ((1 + z₁) ^ 2 * (1 + z₂) ^ 2) := by gcongr

private lemma one_sub_psiScale_half_le {u : ℝ} (hu0 : 0 ≤ u) :
    0 ≤ 1 - psiScale (1 / 2) u ∧ 1 - psiScale (1 / 2) u ≤ u ^ 2 / 24 := by
  rw [psiScale_eq_sinc_rpow, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  refine ⟨by linarith [Real.sinc_le_one (u / 2)], ?_⟩
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · have hx : 0 < u / 2 := by positivity
    rw [Real.sinc_of_ne_zero hx.ne']
    have hdiv : 1 - (u / 2) ^ 2 / 6 ≤ Real.sin (u / 2) / (u / 2) := (le_div_iff₀ hx).mpr (by
      linarith [Real.sin_ge_sub_cube hx.le,
        show (1 - (u / 2) ^ 2 / 6) * (u / 2) = u / 2 - (u / 2) ^ 3 / 6 by ring])
    linarith [show (u / 2) ^ 2 / 6 = u ^ 2 / 24 by ring]

private lemma integral_hBias_exact {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ w in a..b, hBias w =
      Real.log (1 + b) + 1 / (1 + b) - (Real.log (1 + a) + 1 / (1 + a)) := by
  let F : ℝ → ℝ := fun w ↦ Real.log (1 + w) + (1 + w)⁻¹
  have hderiv : ∀ w ∈ Set.uIcc a b, HasDerivAt F (hBias w) w := fun w hw ↦ by
    have h1w_pos : 0 < 1 + w := by linarith [(le_min ha hb).trans hw.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 w := (hasDerivAt_id w).const_add 1
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + w)) w := by
      simpa using h1.log h1w_pos.ne'
    have hval : 1 / (1 + w) + -1 / (1 + w) ^ 2 = hBias w := by
      rw [hBias_def]; field_simp [h1w_pos.ne']; ring
    exact hval ▸ hlog.add (h1.inv h1w_pos.ne')
  have hcont : ContinuousOn hBias (Set.uIcc a b) := by
    rw [show hBias = fun w ↦ w / (1 + w) ^ 2 from funext hBias_def]
    exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2) fun w hw ↦ by
      have : 0 ≤ w := (le_min ha hb).trans hw.1; positivity
  simpa only [F, one_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := volume))

private lemma intervalIntegrable_of_continuousOn_sub_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  (hf.mono (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb)).intervalIntegrable (μ := volume)

private lemma boundary_bias_integral_diff_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 < ν) :
    |(∫ w in scaleLower (1 / 2) n ν..scaleUpper (1 / 2) n ν,
        hBias (w * psiScale (1 / 2) (ν⁻¹ * w))) -
      (∫ w in scaleLower (1 / 2) n ν..scaleUpper (1 / 2) n ν, hBias w)| ≤
      Real.pi ^ 3 / (24 * (2 / Real.pi) ^ 2) := by
  let a : ℝ := scaleLower (1 / 2) n ν
  let b : ℝ := scaleUpper (1 / 2) n ν
  have ha_pos : 0 < a := scaleLower_pos hν n
  have hab : a ≤ b := scaleLower_le_scaleUpper hν hn
  have h12 : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hb_le : b ≤ Real.pi * ν := by
    dsimp only [b]; rw [scaleUpper_def, h12, Real.rpow_one, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hmaps : MapsTo (fun w ↦ ν⁻¹ * w) (Set.Icc a b) (Set.Icc 0 Real.pi) := fun w hw ↦
    ⟨mul_nonneg (inv_nonneg.mpr hν.le) (ha_pos.le.trans hw.1), by
      calc ν⁻¹ * w ≤ ν⁻¹ * (Real.pi * ν) :=
            mul_le_mul_of_nonneg_left (hw.2.trans hb_le) (inv_nonneg.mpr hν.le)
        _ = Real.pi := by field_simp [hν.ne']⟩
  have hc_pos : 0 < 2 / Real.pi := by positivity
  have hcont1 : ContinuousOn (fun w ↦ hBias (w * psiScale (1 / 2) (ν⁻¹ * w))) (Set.Icc a b) := by
    have harg : ContinuousOn (fun w ↦ w * psiScale (1 / 2) (ν⁻¹ * w)) (Set.Icc a b) :=
      continuousOn_id.mul ((continuousOn_psiScale (by norm_num)).comp
        (continuous_const_mul ν⁻¹).continuousOn hmaps)
    rw [show (fun w ↦ hBias (w * psiScale (1 / 2) (ν⁻¹ * w))) =
        fun w ↦ (w * psiScale (1 / 2) (ν⁻¹ * w)) /
          (1 + w * psiScale (1 / 2) (ν⁻¹ * w)) ^ 2 from by ext w; rw [hBias_def]]
    refine harg.div ((continuousOn_const.add harg).pow 2) fun w hw ↦ ?_
    have hlb := (psiScale_bounds_on_Icc (d := 1 / 2) (by norm_num) (hmaps hw)).1
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hlb
    have := mul_nonneg (ha_pos.le.trans hw.1) (hc_pos.le.trans hlb); positivity
  have hcont2 : ContinuousOn hBias (Set.Icc a b) := by
    rw [show hBias = fun w ↦ w / (1 + w) ^ 2 from funext hBias_def]
    exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2) fun w hw ↦ by
      have : 0 ≤ w := ha_pos.le.trans hw.1; positivity
  change |(∫ w in a..b, hBias (w * psiScale (1 / 2) (ν⁻¹ * w))) - (∫ w in a..b, hBias w)| ≤ _
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_of_continuousOn_sub_Icc hcont1 le_rfl hab le_rfl)
    (intervalIntegrable_of_continuousOn_sub_Icc hcont2 le_rfl hab le_rfl)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun w ↦ hBias (w * psiScale (1 / 2) (ν⁻¹ * w)) - hBias w) (a := a) (b := b)
    (C := (Real.pi ^ 2 / (24 * (2 / Real.pi) ^ 2)) / ν) fun w hw ↦ by
      rw [uIoc_of_le hab] at hw; rw [Real.norm_eq_abs]
      have hwI := Ioc_subset_Icc_self hw
      have hw_pos : 0 < w := ha_pos.trans_le hwI.1
      have hpsi := psiScale_bounds_on_Icc (d := 1 / 2) (by norm_num) (hmaps hwI)
      rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hpsi
      have hmin_lb : (2 / Real.pi) * w ≤ min w (w * psiScale (1 / 2) (ν⁻¹ * w)) :=
        le_min (by nlinarith [(div_le_one Real.pi_pos).mpr Real.two_le_pi]) (by nlinarith [hpsi.1])
      have hdiff_arg : |w * psiScale (1 / 2) (ν⁻¹ * w) - w| ≤ w * ((ν⁻¹ * w) ^ 2 / 24) := by
        have hone := one_sub_psiScale_half_le (hmaps hwI).1
        rw [show w * psiScale (1 / 2) (ν⁻¹ * w) - w = -(w * (1 - psiScale (1 / 2) (ν⁻¹ * w)))
          by ring, abs_neg, abs_of_nonneg (mul_nonneg hw_pos.le hone.1)]
        exact mul_le_mul_of_nonneg_left hone.2 hw_pos.le
      have hstep1 := (abs_hBias_sub_hBias_le hw_pos.le
          (mul_nonneg hw_pos.le (hc_pos.le.trans hpsi.1))).trans
        (div_le_div₀ (by positivity) hdiff_arg (by positivity)
          (by nlinarith [mul_nonneg hc_pos.le hw_pos.le] :
            ((2 / Real.pi) * w) ^ 2 ≤ (1 + min w (w * psiScale (1 / 2) (ν⁻¹ * w))) ^ 2))
      rw [show (w * ((ν⁻¹ * w) ^ 2 / 24)) / ((2 / Real.pi) * w) ^ 2 =
        (w / ν) / (24 * (2 / Real.pi) ^ 2 * ν) by field_simp [hw_pos.ne', hν.ne', hc_pos.ne']]
        at hstep1
      have hwnu : w / ν ≤ Real.pi ^ 2 := ((div_le_iff₀ hν).mpr (hwI.2.trans hb_le)).trans
        (by nlinarith [Real.pi_pos, Real.two_le_pi])
      calc |hBias (w * psiScale (1 / 2) (ν⁻¹ * w)) - hBias w|
        _ ≤ (w / ν) / (24 * (2 / Real.pi) ^ 2 * ν) := hstep1
        _ ≤ Real.pi ^ 2 / (24 * (2 / Real.pi) ^ 2 * ν) := by gcongr
        _ = (Real.pi ^ 2 / (24 * (2 / Real.pi) ^ 2)) / ν := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  calc |∫ w in a..b, (hBias (w * psiScale (1 / 2) (ν⁻¹ * w)) - hBias w)|
    _ ≤ ((Real.pi ^ 2 / (24 * (2 / Real.pi) ^ 2)) / ν) * (Real.pi * ν) :=
        hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = Real.pi ^ 3 / (24 * (2 / Real.pi) ^ 2) := by field_simp [hν.ne']

/-- Boundary-regime (`d = 1 / 2`) bias spectral sum asymptotic:
`((ν_n² / n) ∑_j √s(x_j) / (1 + ν_n √s(x_j))²) / (log(ν_n) / π) → 1`. -/
theorem tendsto_boundary_bias_sum {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (((ν n) ^ 2 / (n : ℝ)) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
          (Real.log (ν n) / Real.pi))
      atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have h2d : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  obtain ⟨C, _, hbound⟩ := lemma_general_scaled_sum_hBias hd_pos (g := fun _ ↦ 1) contDiffOn_const
  have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (ν n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hν)
  let I : ℕ → ℝ := fun n ↦
    ∫ w in scaleLower (1 / 2) n (ν n)..scaleUpper (1 / 2) n (ν n),
      hBias (w * psiScale (1 / 2) ((ν n)⁻¹ * w))
  let I₀ : ℕ → ℝ := fun n ↦
    ∫ w in scaleLower (1 / 2) n (ν n)..scaleUpper (1 / 2) n (ν n), hBias w
  have hI₀_div_log : Tendsto (fun n : ℕ ↦ I₀ n / Real.log (ν n)) atTop (𝓝 1) := by
    have ha_lim : Tendsto (fun n : ℕ ↦ scaleLower (1 / 2) n (ν n)) atTop (𝓝 0) :=
      tendsto_scaleLower_zero (by simpa [h12] using hνn)
    have hratio_lim : Tendsto (fun n : ℕ ↦ (1 + scaleUpper (1 / 2) n (ν n)) / ν n)
        atTop (𝓝 Real.pi) := by
      have hnn : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv := tendsto_natCast_add_one_div.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < n) : (0 : ℝ) < (n : ℝ)).ne']
      have haux : Tendsto (fun n : ℕ ↦ (ν n)⁻¹ + Real.pi * ((n : ℝ) / ((n : ℝ) + 1)))
          atTop (𝓝 Real.pi) := by
        simpa using (tendsto_inv_atTop_zero.comp hν).add
          ((tendsto_const_nhds (x := Real.pi)).mul hnn)
      refine haux.congr' ?_
      filter_upwards [hν.eventually_gt_atTop 0] with n hνn_pos
      rw [scaleUpper_def, h12, Real.rpow_one]; field_simp [hνn_pos.ne']
    have hrem_lim : Tendsto (fun n : ℕ ↦
        Real.log ((1 + scaleUpper (1 / 2) n (ν n)) / ν n) +
          1 / (1 + scaleUpper (1 / 2) n (ν n)) -
          (Real.log (1 + scaleLower (1 / 2) n (ν n)) +
            1 / (1 + scaleLower (1 / 2) n (ν n))))
        atTop (𝓝 (Real.log Real.pi + 0 - (Real.log 1 + 1 / 1))) := by
      have hinv_b : Tendsto (fun n : ℕ ↦ 1 / (1 + scaleUpper (1 / 2) n (ν n))) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop 1 (tendsto_scaleUpper_atTop hd_pos hν))
      have h1a : Tendsto (fun n : ℕ ↦ 1 + scaleLower (1 / 2) n (ν n)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ha_lim
      exact (((Real.continuousAt_log Real.pi_pos.ne').tendsto.comp hratio_lim).add hinv_b).sub
        (((Real.continuousAt_log one_ne_zero).tendsto.comp h1a).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div h1a one_ne_zero))
    have hrem_zero := (tendsto_const_nhds (x := (1 : ℝ))).add (hrem_lim.mul hlog_inv)
    rw [mul_zero, add_zero] at hrem_zero
    refine hrem_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
    have hν_pos : 0 < ν n := zero_lt_one.trans hν1
    have hlog_pos : 0 < Real.log (ν n) := Real.log_pos hν1
    have ha_nn : 0 ≤ scaleLower (1 / 2) n (ν n) := (scaleLower_pos hν_pos n).le
    have hb_nn : 0 ≤ scaleUpper (1 / 2) n (ν n) := ha_nn.trans (scaleLower_le_scaleUpper hν_pos hn)
    dsimp only [I₀]
    rw [integral_hBias_exact ha_nn hb_nn, Real.log_div (by linarith) hν_pos.ne']
    field_simp [hlog_pos.ne']; ring
  have hI_div_log : Tendsto (fun n : ℕ ↦ I n / Real.log (ν n)) atTop (𝓝 1) := by
    let B : ℝ := Real.pi ^ 3 / (24 * (2 / Real.pi) ^ 2)
    have hdiff_zero : Tendsto (fun n : ℕ ↦ (I n - I₀ n) / Real.log (ν n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ B * (Real.log (ν n))⁻¹) ?_
        (by simpa using hlog_inv.const_mul B)
      filter_upwards [eventually_ge_atTop (1 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
      have hlog_pos : 0 < Real.log (ν n) := Real.log_pos hν1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (boundary_bias_integral_diff_le hn (zero_lt_one.trans hν1)) (inv_nonneg.mpr hlog_pos.le)
    have hsum : Tendsto (fun n : ℕ ↦ (I n - I₀ n) / Real.log (ν n) + I₀ n / Real.log (ν n))
        atTop (𝓝 1) := by simpa using hdiff_zero.add hI₀_div_log
    exact hsum.congr fun n ↦ by ring
  have hmain_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * (I n / Real.log (ν n)))
      atTop (𝓝 1) := by simpa using tendsto_natCast_add_one_div.mul hI_div_log
  have herr_lim : Tendsto (fun n : ℕ ↦
      (((ν n) ^ 2 / (n : ℝ)) *
          ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
            (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
        (Real.log (ν n) / Real.pi) -
      (((n : ℝ) + 1) / (n : ℝ)) * (I n / Real.log (ν n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (C * Real.pi) * ((ν n / (n : ℝ)) * (Real.log (ν n))⁻¹)) ?_
      (by simpa using (hνn.mul hlog_inv).const_mul (C * Real.pi))
    filter_upwards [eventually_ge_atTop (1 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
    have hν_pos : 0 < ν n := zero_lt_one.trans hν1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (ν n) := Real.log_pos hν1
    have hsum_eq : (ν n) * ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
          (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2 =
        ∑ j : Fin n, hBias (ν n * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) * 1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hBias_def, ← Real.sqrt_eq_rpow]; ring
    have hI_eq : ∫ w in scaleLower (1 / 2) n (ν n)..scaleUpper (1 / 2) n (ν n),
          hBias (w ^ (2 * (1 / 2 : ℝ)) *
            psiScale (1 / 2) ((ν n) ^ (-(1 / (2 * (1 / 2 : ℝ)))) * w)) * 1 = I n :=
      intervalIntegral.integral_congr fun w _ ↦ by
        rw [h12, h2d, Real.rpow_one, Real.rpow_neg_one, mul_one]
    have hdiff_eq : (((ν n) ^ 2 / (n : ℝ)) *
          ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
            (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
          (Real.log (ν n) / Real.pi) -
        (((n : ℝ) + 1) / (n : ℝ)) * (I n / Real.log (ν n)) =
        (Real.pi * (ν n / (n : ℝ)) * (Real.log (ν n))⁻¹) *
          (∑ j : Fin n, hBias (ν n * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) * 1 -
            ((n : ℝ) + 1) * (ν n) ^ (-(1 / (2 * (1 / 2 : ℝ)))) / Real.pi * I n) := by
      rw [h12, Real.rpow_neg_one, ← hsum_eq]
      field_simp [hν_pos.ne', hn_pos.ne', hlog_pos.ne', Real.pi_pos.ne']
    have hbnd := hbound n hn (ν n) hν_pos
    rw [hI_eq] at hbnd
    rw [Real.norm_eq_abs, hdiff_eq, abs_mul,
      abs_of_pos (mul_pos (mul_pos Real.pi_pos (div_pos hν_pos hn_pos)) (inv_pos.mpr hlog_pos))]
    calc Real.pi * (ν n / (n : ℝ)) * (Real.log (ν n))⁻¹ *
          |∑ j : Fin n, hBias (ν n * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) * 1 -
            ((n : ℝ) + 1) * (ν n) ^ (-(1 / (2 * (1 / 2 : ℝ)))) / Real.pi * I n|
      _ ≤ Real.pi * (ν n / (n : ℝ)) * (Real.log (ν n))⁻¹ * C := by gcongr
      _ = C * Real.pi * (ν n / (n : ℝ) * (Real.log (ν n))⁻¹) := by ring
  simpa using herr_lim.add hmain_lim

/-- Uniform `O(n⁻¹)` Riemann-sum approximation on `[0, π]` for the variance spectral sum for any
bounded-variation `g` on `[0, π]` and all `d > 0`, `ν > 0`, `n ≥ 1`. -/
theorem riemannApprox_var_sum_le {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc 0 Real.pi)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν →
      |(1 / (n : ℝ)) * ∑ j : Fin n, g (gridPoint n j) /
            (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2 -
          (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, g u / (1 + ν * symbolS u ^ d) ^ 2| ≤
        C / (n : ℝ) := by
  let Mg : ℝ := max 1 (|g 0| + (eVariationOn g (Set.Icc 0 Real.pi)).toReal)
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨5 * Mg + (eVariationOn g (Set.Icc 0 Real.pi)).toReal, by positivity, fun n hn ν hν ↦ ?_⟩
  obtain ⟨hF_bv, hF_bound, hF_toReal⟩ :=
    boundedVariationOn_kernel_mul hd hν hg (by simp : hVar ∈ ({hVar, hBias} : Set (ℝ → ℝ)))
  have hF_eq : ∀ u : ℝ, hVar (ν * symbolS u ^ d) * g u = g u / (1 + ν * symbolS u ^ d) ^ 2 :=
    fun u ↦ by rw [hVar_def]; ring
  simpa only [hF_eq] using (riemannSum_gridPoint_div_sub_integral_Icc_le hF_bv hF_bound hn).trans
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

/-- Uniform `O(n⁻¹)` Riemann-sum approximation on `[0, π]` for the bias spectral sum for all
`d > 0`, `ν > 0`, `n ≥ 1`. -/
theorem riemannApprox_bias_sum_le {d : ℝ} (hd : 0 < d) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν →
      |(1 / (n : ℝ)) * ∑ j : Fin n, (ν * symbolS (gridPoint n j) ^ d) /
            (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2 -
          (1 / Real.pi) *
            ∫ u in (0 : ℝ)..Real.pi, (ν * symbolS u ^ d) / (1 + ν * symbolS u ^ d) ^ 2| ≤
        C / (n : ℝ) := by
  refine ⟨3 / 2, by norm_num, fun n hn ν hν ↦ ?_⟩
  have hF_var := eVariationOn_hBias_symbolS_le hd hν
  have hF_bv : BoundedVariationOn (fun u ↦ hBias (ν * symbolS u ^ d)) (Set.Icc 0 Real.pi) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF_var
  have hF_bound : ∀ u ∈ Set.Icc 0 Real.pi, |hBias (ν * symbolS u ^ d)| ≤ 1 / 4 := fun u _ ↦ by
    have hb := hBias_bounds_on_Ici (mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg u) d))
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hF_toReal : (eVariationOn (fun u ↦ hBias (ν * symbolS u ^ d)) (Set.Icc 0 Real.pi)).toReal ≤
      1 / 2 := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF_var
    rwa [ENNReal.toReal_ofReal (by norm_num)] at htr
  simpa only [hBias_def] using
    (riemannSum_gridPoint_div_sub_integral_Icc_le hF_bv hF_bound hn).trans
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

private lemma one_add_scaled_symbolS_sq_le {d ν c₂ : ℝ} (hd : 0 < d) (hν : 0 < ν) (hνc₂ : ν ≤ c₂)
    (u : ℝ) : (1 + ν * symbolS u ^ d) ^ 2 ≤ (1 + c₂ * (4 : ℝ) ^ d) ^ 2 := by
  have hs_le4 : symbolS u ≤ 4 := by
    rw [symbolS_eq_four_sin_sq]; nlinarith [Real.sin_sq_le_one (u / 2)]
  have h1 : ν * symbolS u ^ d ≤ c₂ * (4 : ℝ) ^ d := mul_le_mul hνc₂
    (Real.rpow_le_rpow (symbolS_nonneg u) hs_le4 hd.le)
    (Real.rpow_nonneg (symbolS_nonneg u) d) (hν.le.trans hνc₂)
  have hnn : 0 ≤ 1 + ν * symbolS u ^ d := by
    have := mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg u) d); linarith
  nlinarith

private lemma continuousOn_scaled_symbolS {d ν : ℝ} (hd : 0 < d) :
    ContinuousOn (fun u ↦ ν * symbolS u ^ d) (Set.Icc 0 Real.pi) := by
  have h1 : Continuous (fun u ↦ symbolS u) := by
    rw [show symbolS = fun u ↦ 2 * (1 - Real.cos u) from funext symbolS_def]; fun_prop
  exact continuousOn_const.mul ((Real.continuous_rpow_const hd.le).comp h1).continuousOn

/-- Uniform positive lower bound on `(1 / π) ∫_0^π g(u) / (1 + ν s(u)^d)² du` over bounded
`ν ∈ [c₁, c₂]` when `g` is continuous and nonnegative on `[0, π]` with `g(0) > 0`. -/
theorem exists_pos_le_var_integral_Icc {d c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 Real.pi))
    (hg_nn : ∀ u ∈ Set.Icc 0 Real.pi, 0 ≤ g u) (hg0 : 0 < g 0) :
    ∃ m > 0, ∀ ν ∈ Set.Icc c₁ c₂,
      m ≤ (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, g u / (1 + ν * symbolS u ^ d) ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hg_cont 0 ⟨le_rfl, Real.pi_pos.le⟩).eventually (Ioi_mem_nhds (by linarith : g 0 / 2 < g 0)))
  let η : ℝ := min (δ / 2) Real.pi
  have hη_pos : 0 < η := lt_min (by positivity) Real.pi_pos
  have hη_le_pi : η ≤ Real.pi := min_le_right _ _
  have hg_lb : ∀ u ∈ Set.Icc 0 η, g 0 / 2 ≤ g u := fun u hu ↦
    (hδ ⟨(by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))),
      ⟨hu.1, hu.2.trans hη_le_pi⟩⟩).le
  let D : ℝ := (1 + c₂ * (4 : ℝ) ^ d) ^ 2
  have hD_pos : 0 < D := by positivity
  refine ⟨(1 / Real.pi) * (η * ((g 0 / 2) / D)), by positivity, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := hc₁.trans_le hν.1
  have hcont_F : ContinuousOn (fun u ↦ g u / (1 + ν * symbolS u ^ d) ^ 2) (Set.Icc 0 Real.pi) :=
    hg_cont.div ((continuousOn_const.add (continuousOn_scaled_symbolS hd)).pow 2) fun u _ ↦ by
      have := mul_nonneg hν_pos.le (Real.rpow_nonneg (symbolS_nonneg u) d); positivity
  have hint0η := intervalIntegrable_of_continuousOn_sub_Icc hcont_F le_rfl hη_pos.le hη_le_pi
  have hintηpi := intervalIntegrable_of_continuousOn_sub_Icc hcont_F hη_pos.le hη_le_pi le_rfl
  have hnonneg_tail : 0 ≤ ∫ u in η..Real.pi, g u / (1 + ν * symbolS u ^ d) ^ 2 :=
    intervalIntegral.integral_nonneg hη_le_pi fun u hu ↦
      div_nonneg (hg_nn u ⟨hη_pos.le.trans hu.1, hu.2⟩) (sq_nonneg _)
  have hhead : η * ((g 0 / 2) / D) ≤ ∫ u in (0 : ℝ)..η, g u / (1 + ν * symbolS u ^ d) ^ 2 := by
    rw [show η * ((g 0 / 2) / D) = ∫ _u in (0 : ℝ)..η, ((g 0 / 2) / D) by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
    refine intervalIntegral.integral_mono_on hη_pos.le intervalIntegrable_const hint0η fun u hu ↦ ?_
    have hden_pos : 0 < (1 + ν * symbolS u ^ d) ^ 2 := by
      have := mul_nonneg hν_pos.le (Real.rpow_nonneg (symbolS_nonneg u) d); positivity
    exact div_le_div₀ (hg_nn u ⟨hu.1, hu.2.trans hη_le_pi⟩) (hg_lb u hu) hden_pos
      (one_add_scaled_symbolS_sq_le hd hν_pos hν.2 u)
  rw [(intervalIntegral.integral_add_adjacent_intervals hint0η hintηpi).symm]
  gcongr; linarith

/-- Uniform positive lower bound on `(1 / π) ∫_0^π (ν s(u)^d) / (1 + ν s(u)^d)² du` over bounded
`ν ∈ [c₁, c₂]` for all `d > 0`. -/
theorem exists_pos_le_bias_integral_Icc {d c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ m > 0, ∀ ν ∈ Set.Icc c₁ c₂,
      m ≤ (1 / Real.pi) *
        ∫ u in (0 : ℝ)..Real.pi, (ν * symbolS u ^ d) / (1 + ν * symbolS u ^ d) ^ 2 := by
  let D : ℝ := (1 + c₂ * (4 : ℝ) ^ d) ^ 2
  have hD_pos : 0 < D := by positivity
  have hs_half_pos : 0 < symbolS (Real.pi / 2) :=
    symbolS_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpow_half_pos : 0 < symbolS (Real.pi / 2) ^ d := Real.rpow_pos_of_pos hs_half_pos d
  let c_lo : ℝ := c₁ * symbolS (Real.pi / 2) ^ d / D
  have hclo_pos : 0 < c_lo := by positivity
  refine ⟨(1 / Real.pi) * ((Real.pi / 2) * c_lo), by positivity, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := hc₁.trans_le hν.1
  have hcont_F : ContinuousOn (fun u ↦ (ν * symbolS u ^ d) / (1 + ν * symbolS u ^ d) ^ 2)
      (Set.Icc 0 Real.pi) :=
    (continuousOn_scaled_symbolS hd).div
      ((continuousOn_const.add (continuousOn_scaled_symbolS hd)).pow 2) fun u _ ↦ by
        have := mul_nonneg hν_pos.le (Real.rpow_nonneg (symbolS_nonneg u) d); positivity
  have hpi2_nn : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hint1 := intervalIntegrable_of_continuousOn_sub_Icc hcont_F le_rfl hpi2_nn hpi2_le
  have hint2 := intervalIntegrable_of_continuousOn_sub_Icc hcont_F hpi2_nn hpi2_le le_rfl
  have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 2),
      (ν * symbolS u ^ d) / (1 + ν * symbolS u ^ d) ^ 2 :=
    intervalIntegral.integral_nonneg hpi2_nn fun u _ ↦
      div_nonneg (mul_nonneg hν_pos.le (Real.rpow_nonneg (symbolS_nonneg u) d)) (sq_nonneg _)
  have htail : (Real.pi / 2) * c_lo ≤
      ∫ u in (Real.pi / 2)..Real.pi, (ν * symbolS u ^ d) / (1 + ν * symbolS u ^ d) ^ 2 := by
    rw [show (Real.pi / 2) * c_lo = ∫ _u in (Real.pi / 2)..Real.pi, c_lo by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on hpi2_le intervalIntegrable_const hint2 fun u hu ↦ ?_
    have hs_ge : symbolS (Real.pi / 2) ≤ symbolS u :=
      strictMonoOn_symbolS.monotoneOn ⟨hpi2_nn, hpi2_le⟩ ⟨hpi2_nn.trans hu.1, hu.2⟩ hu.1
    have hnum_nn : 0 ≤ ν * symbolS u ^ d :=
      mul_nonneg hν_pos.le (Real.rpow_nonneg (symbolS_nonneg u) d)
    exact div_le_div₀ hnum_nn
      (mul_le_mul hν.1 (Real.rpow_le_rpow hs_half_pos.le hs_ge hd.le) hpow_half_pos.le hν_pos.le)
      (by positivity) (one_add_scaled_symbolS_sq_le hd hν_pos hν.2 u)
  rw [(intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm]
  gcongr; linarith

end Papers.arxiv_2609_06727

end

end
