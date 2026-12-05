module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2607_16735.OnsagerSingleIntegral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Onsager's Double Integral, Elliptic Reduction, and Chebyshev Convergence

Two-variable integral identities, domain counterexample, elliptic reduction, and finite-size
Chebyshev convergence bounds for the two-dimensional Ising free energy in the small-angle
quaternion approximation (`arXiv:2607.16735v1`):

## Main declarations

* `Papers.arxiv_2607_16735.onsagerDoubleIntegral`,
  `Papers.arxiv_2607_16735.onsagerDoubleIntegral_def`: Onsager's double cosine-logarithm
  integral on `[0, π] × [0, π]`.
* `Papers.arxiv_2607_16735.onsager_change_of_variables_counterexample`: boundary witness `(0, π)`
  showing neither linear coordinate map preserves `[0, π] × [0, π]`.
* `Papers.arxiv_2607_16735.onsagerDoubleIntegral_eq_rotated`: rotated-coordinate reduction for
  `4 < C`.
* `Papers.arxiv_2607_16735.intervalIntegrable_arcosh_inv_mul_cos`,
  `Papers.arxiv_2607_16735.onsagerDoubleIntegral_four_div_eq_add_arcosh`,
  `Papers.arxiv_2607_16735.onsagerDoubleIntegral_four_div_eq`: intermediate `arcosh` splitting
  and elliptic-modulus reduction of `onsagerDoubleIntegral (4 / κ)` for `0 < κ < 1`.
* `Papers.arxiv_2607_16735.integral_arcosh_two_div_sub_cos_eq_onsagerDoubleIntegral`:
  single-integral `arcosh` representation of `onsagerDoubleIntegral (4 / κ)`.
* `Papers.arxiv_2607_16735.chebyshev_arcosh_sum_sub_onsagerDoubleIntegral_bounds`,
  `Papers.arxiv_2607_16735.tendsto_chebyshev_arcosh_sum_onsagerDoubleIntegral`: uniform
  `O(1 / n)` error bounds `[0, log 2 / n]` and thermodynamic limit of the Kaufman eigenvalue sum.
* `Papers.arxiv_2607_16735.sum_arcosh_even_lt_sum_arcosh_odd`: strict dominance of the odd-grid
  `arcosh` sum over the even-grid sum for `0 < κ < 1` and `1 ≤ n`.

## Source correspondence

* `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
  - Section III.B, `\label{eq:integral}` (line 295) and lines 302–305;
  - Appendix B (`\label{app:reduction}`, lines 472–525), including lines 476, 484, 503, 511,
    `\label{eq:I_temp}` (line 519), and `\label{eq:I_complete}` (line 523).

## Formalization Notes

* In Appendix B (line 478 of `manuscript_v6.0.tex`, `arXiv:2607.16735v1`), the prose states that
  `υ = θ₁ + θ₂ / 2` and `υ' = θ₁ - θ₂ / 2` identify `[0, π]²` in `(υ, υ')` with `[0, π]²` in
  `(θ₁, θ₂)`. At `(0, π) ∈ [0, π]²` one has `0 - π = -π ∉ [0, π]` and `0 - π / 2 = -π / 2 ∉ [0, π]`
  (`onsager_change_of_variables_counterexample`). Using `2π`-periodicity and evenness of `cos` on
  the torus, the rotated integral identity on line 484 holds for all `4 < C`
  (`onsagerDoubleIntegral_eq_rotated`).
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open Filter MeasureTheory Set Real
open scoped Interval Topology

/-! ### Part 1: Onsager's double integral, domain counterexample, and rotated reduction -/

/-- Onsager's double cosine-logarithm integral on `[0, π] × [0, π]`:
`onsagerDoubleIntegral C = (1 / (2 * π ^ 2)) * ∫ u in 0..π, ∫ v in 0..π,
  log (C - 2 * cos u - 2 * cos v)`. -/
@[pp_nodot]
noncomputable def onsagerDoubleIntegral (C : ℝ) : ℝ :=
  (1 / (2 * π ^ 2)) *
    ∫ u in (0 : ℝ)..π, ∫ v in (0 : ℝ)..π, log (C - 2 * cos u - 2 * cos v)

/-- Defining equation for `onsagerDoubleIntegral`. -/
theorem onsagerDoubleIntegral_def (C : ℝ) :
    onsagerDoubleIntegral C =
      (1 / (2 * π ^ 2)) *
        ∫ u in (0 : ℝ)..π, ∫ v in (0 : ℝ)..π, log (C - 2 * cos u - 2 * cos v) := by
  rw [onsagerDoubleIntegral]

/-- Concrete boundary witness `(0, π) ∈ [0, π] × [0, π]` showing that under the linear change of
variables `υ = θ₁ + θ₂ / 2`, `υ' = θ₁ - θ₂ / 2` (with inverse `θ₁ = (υ + υ') / 2`,
`θ₂ = υ - υ'`), neither direction maps `[0, π] × [0, π]` into `[0, π] × [0, π]`:
at `(υ, υ') = (0, π)` one has `θ₂ = 0 - π = -π ∉ [0, π]`, and at `(θ₁, θ₂) = (0, π)` one has
`υ' = 0 - π / 2 = -π / 2 ∉ [0, π]`. -/
theorem onsager_change_of_variables_counterexample :
    ((0 : ℝ), π) ∈ Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π ∧
      (0 : ℝ) - π ∉ Icc (0 : ℝ) π ∧
      (0 : ℝ) - π / 2 ∉ Icc (0 : ℝ) π ∧
      ¬ MapsTo (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, p.1 - p.2))
          (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) ∧
      ¬ MapsTo (fun q : ℝ × ℝ ↦ (q.1 + q.2 / 2, q.1 - q.2 / 2))
          (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) := by
  have hmem : ((0 : ℝ), π) ∈ Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π :=
    ⟨⟨le_rfl, pi_pos.le⟩, ⟨pi_pos.le, le_rfl⟩⟩
  have h1 : (0 : ℝ) - π ∉ Icc (0 : ℝ) π := fun h ↦ by linarith [h.1, pi_pos]
  have h2 : (0 : ℝ) - π / 2 ∉ Icc (0 : ℝ) π := fun h ↦ by linarith [h.1, pi_pos]
  refine ⟨hmem, h1, h2, fun hm ↦ h1 (hm hmem).2, fun hm ↦ h2 (hm hmem).2⟩

private lemma intervalIntegral_swap_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap <|
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma integral_neg_pi_to_pi_even {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ x : ℝ, g (-x) = g x) :
    ∫ x in (-π)..π, g x = 2 * ∫ x in (0 : ℝ)..π, g x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (-π) 0) (hg.intervalIntegrable 0 π)]
  have hneg := intervalIntegral.integral_comp_neg g (a := -π) (b := 0)
  simp only [neg_neg, neg_zero, heven] at hneg
  linarith

private lemma sub_four_mul_cos_mul_cos_pos {C : ℝ} (hC : 4 < C) (θ₁ θ₂ : ℝ) :
    0 < C - 4 * cos θ₁ * cos θ₂ := by
  have hmul : |cos θ₁ * cos θ₂| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_cos_le_one θ₁) (abs_cos_le_one θ₂) (abs_nonneg _) zero_le_one
  linarith [(abs_le.mp hmul).2]

private lemma continuous_log_sub_four_mul_cos {C : ℝ} (hC : 4 < C) :
    Continuous fun p : ℝ × ℝ ↦ log (C - 4 * cos p.1 * cos p.2) :=
  (continuous_const.sub ((continuous_const.mul (continuous_cos.comp continuous_fst)).mul
    (continuous_cos.comp continuous_snd))).log fun p ↦ (sub_four_mul_cos_mul_cos_pos hC p.1 p.2).ne'

/-- Rotated-coordinate reduction of Onsager's double integral: for `4 < C`,
`onsagerDoubleIntegral C = (1 / π ^ 2) * ∫ θ₁ in 0..π, ∫ θ₂ in 0..(π / 2),
  log (C - 4 * cos θ₁ * cos θ₂)`. -/
theorem onsagerDoubleIntegral_eq_rotated {C : ℝ} (hC : 4 < C) :
    onsagerDoubleIntegral C =
      (1 / π ^ 2) *
        ∫ θ₁ in (0 : ℝ)..π, ∫ θ₂ in (0 : ℝ)..(π / 2), log (C - 4 * cos θ₁ * cos θ₂) := by
  let f : ℝ → ℝ → ℝ := fun u v ↦ log (C - 2 * cos u - 2 * cos v)
  let g : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ log (C - 4 * cos θ₁ * cos θ₂)
  have hf_pos (u v : ℝ) : 0 < C - 2 * cos u - 2 * cos v := by
    linarith [cos_le_one u, cos_le_one v]
  have hf_cont : Continuous f.uncurry := by
    refine ((continuous_const.sub (continuous_const.mul (continuous_cos.comp continuous_fst))).sub
      (continuous_const.mul (continuous_cos.comp continuous_snd))).log fun p ↦ ?_
    exact (hf_pos p.1 p.2).ne'
  have hg_cont : Continuous g.uncurry := continuous_log_sub_four_mul_cos hC
  have h_inner_cont : Continuous fun u : ℝ ↦ ∫ v in (0 : ℝ)..π, f u v := by
    have h2 : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2) := hf_cont
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 π
  have hbox_lhs : ∫ u in (-π)..π, ∫ v in (-π)..π, f u v =
      4 * ∫ u in (0 : ℝ)..π, ∫ v in (0 : ℝ)..π, f u v := by
    have h_in (u : ℝ) : ∫ v in (-π)..π, f u v = 2 * ∫ v in (0 : ℝ)..π, f u v :=
      integral_neg_pi_to_pi_even (hf_cont.comp (continuous_const.prodMk continuous_id))
        fun v ↦ by simp [f, cos_neg]
    simp_rw [h_in, intervalIntegral.integral_const_mul]
    rw [integral_neg_pi_to_pi_even h_inner_cont (fun u ↦ by simp [f, cos_neg])]
    ring
  have hsub_v (u : ℝ) : ∫ v in (-π)..π, f u v = 2 * ∫ θ₂ in (0 : ℝ)..π, g (u - θ₂) θ₂ := by
    have hper : Function.Periodic (f u) (2 * π) := fun v ↦ by
      simp [f, cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-π) (u - 2 * π)
    rw [show -π + 2 * π = π by ring, show u - 2 * π + 2 * π = u by ring] at hshift
    have hcomp := intervalIntegral.integral_comp_mul_left (f := fun t ↦ f u (u - t))
      (a := 0) (b := π) two_ne_zero
    have hcomp2 := intervalIntegral.integral_comp_sub_left (fun v ↦ f u v) u
      (a := 0) (b := 2 * π)
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [sub_zero] at hcomp2
    have hpt (θ₂ : ℝ) : f u (u - 2 * θ₂) = g (u - θ₂) θ₂ := by
      dsimp only [f, g]
      congr 1
      have hc := cos_add_cos u (u - 2 * θ₂)
      rw [show (u + (u - 2 * θ₂)) / 2 = u - θ₂ by ring,
        show (u - (u - 2 * θ₂)) / 2 = θ₂ by ring] at hc
      linarith
    calc
      ∫ v in (-π)..π, f u v = ∫ v in (u - 2 * π)..u, f u v := hshift
      _ = ∫ t in (0 : ℝ)..(2 * π), f u (u - t) := hcomp2.symm
      _ = 2 * ∫ θ₂ in (0 : ℝ)..π, f u (u - 2 * θ₂) := by linarith [hcomp]
      _ = 2 * ∫ θ₂ in (0 : ℝ)..π, g (u - θ₂) θ₂ := by simp_rw [hpt]
  have hgu_cont : Continuous (fun p : ℝ × ℝ ↦ g (p.1 - p.2) p.2) :=
    hg_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
  have hbox_mid : ∫ u in (-π)..π, ∫ v in (-π)..π, f u v =
      4 * ∫ θ₂ in (0 : ℝ)..π, ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂ := by
    simp_rw [hsub_v, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_swap_of_continuous (F := fun u θ₂ ↦ g (u - θ₂) θ₂) hgu_cont]
    have hshift_u (θ₂ : ℝ) :
        ∫ u in (-π)..π, g (u - θ₂) θ₂ = 2 * ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂ := by
      have hcomp := intervalIntegral.integral_comp_sub_right (fun θ₁ ↦ g θ₁ θ₂) θ₂
        (a := -π) (b := π)
      have hper : Function.Periodic (fun θ₁ ↦ g θ₁ θ₂) (2 * π) := fun θ₁ ↦ by
        simp [g, cos_add_two_pi]
      have hp := hper.intervalIntegral_add_eq (-π - θ₂) (-π)
      rw [show -π - θ₂ + 2 * π = π - θ₂ by ring, show -π + 2 * π = π by ring] at hp
      rw [hcomp, hp]
      exact integral_neg_pi_to_pi_even
        (hg_cont.comp (continuous_id.prodMk continuous_const)) fun θ₁ ↦ by simp [g, cos_neg]
    simp_rw [hshift_u, intervalIntegral.integral_const_mul]
    ring
  have hg_inner_cont : Continuous fun θ₂ : ℝ ↦ ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂ := by
    have hg_swap : Continuous fun p : ℝ × ℝ ↦ g p.2 p.1 :=
      hg_cont.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ₂ θ₁ ↦ g θ₁ θ₂) hg_swap 0 π
  have hhalf : ∫ θ₂ in (0 : ℝ)..π, ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂ =
      2 * ∫ θ₂ in (0 : ℝ)..(π / 2), ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_inner_cont.intervalIntegrable 0 (π / 2))
      (hg_inner_cont.intervalIntegrable (π / 2) π)]
    have hsymm (θ₂ : ℝ) : ∫ θ₁ in (0 : ℝ)..π, g θ₁ (π - θ₂) =
        ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂ := by
      have hc := intervalIntegral.integral_comp_sub_left (fun θ₁ ↦ g θ₁ θ₂) π (a := 0) (b := π)
      rw [sub_self, sub_zero] at hc
      rw [← hc]
      congr 1; ext θ₁
      simp [g, cos_pi_sub]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ₂ ↦ ∫ θ₁ in (0 : ℝ)..π, g θ₁ θ₂) π (a := π / 2) (b := π)
    rw [sub_self, show π - π / 2 = π / 2 by ring] at hcomp
    simp_rw [hsymm] at hcomp
    linarith
  have hswap_final :=
    intervalIntegral_swap_of_continuous hg_cont 0 π 0 (π / 2)
  rw [onsagerDoubleIntegral_def]
  have hmain : ∫ u in (0 : ℝ)..π, ∫ v in (0 : ℝ)..π, f u v =
      2 * ∫ θ₁ in (0 : ℝ)..π, ∫ θ₂ in (0 : ℝ)..(π / 2), g θ₁ θ₂ := by
    linarith [hbox_lhs, hbox_mid, hhalf, hswap_final]
  change (1 / (2 * π ^ 2)) * ∫ u in (0 : ℝ)..π, ∫ v in (0 : ℝ)..π, f u v =
    (1 / π ^ 2) * ∫ θ₁ in (0 : ℝ)..π, ∫ θ₂ in (0 : ℝ)..(π / 2), g θ₁ θ₂
  rw [hmain]
  ring

/-! ### Part 2: Elliptic reduction and single-integral `arcosh` equivalence -/

private lemma log_two_mul_cos_add_arcosh_eq {κ θ₂ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ₂ : θ₂ ∈ Ico (0 : ℝ) (π / 2)) :
    log (2 * cos θ₂) + arcosh (1 / (κ * cos θ₂)) =
      log (2 / κ) + log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2)) := by
  have hcos_pos : 0 < cos θ₂ := cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, pi_pos], hθ₂.2⟩
  have hcos_le : cos θ₂ ≤ 1 := cos_le_one θ₂
  have hprod_pos : 0 < κ * cos θ₂ := mul_pos hκ0 hcos_pos
  have hprod_lt : κ * cos θ₂ < 1 := by nlinarith
  have hsub_nonneg : 0 ≤ 1 - κ ^ 2 * cos θ₂ ^ 2 := by
    have : (κ * cos θ₂) ^ 2 ≤ 1 := by nlinarith
    linarith [show κ ^ 2 * cos θ₂ ^ 2 = (κ * cos θ₂) ^ 2 by ring]
  have hsq : sqrt ((1 / (κ * cos θ₂)) ^ 2 - 1) =
      sqrt (1 - κ ^ 2 * cos θ₂ ^ 2) / (κ * cos θ₂) := by
    rw [show (1 / (κ * cos θ₂)) ^ 2 - 1 =
        (1 - κ ^ 2 * cos θ₂ ^ 2) / (κ * cos θ₂) ^ 2 by
      field_simp [hprod_pos.ne'],
      sqrt_div hsub_nonneg, sqrt_sq hprod_pos.le]
  rw [arcosh, hsq,
    show 1 / (κ * cos θ₂) + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2) / (κ * cos θ₂) =
      (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2)) / (κ * cos θ₂) by ring]
  have h1pos : 0 < 1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2) := by positivity
  rw [← log_mul (by positivity : 2 * cos θ₂ ≠ 0) (div_pos h1pos hprod_pos).ne',
    show (2 * cos θ₂) * ((1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2)) / (κ * cos θ₂)) =
      (2 / κ) * (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2)) by field_simp [hκ0.ne', hcos_pos.ne'],
    log_mul (by positivity : 2 / κ ≠ 0) h1pos.ne']

private lemma integral_theta1_log_sub_four_mul_cos {κ θ₂ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ₂ : θ₂ ∈ Icc (0 : ℝ) (π / 2)) :
    ∫ θ₁ in (0 : ℝ)..π, log (4 / κ - 4 * cos θ₁ * cos θ₂) =
      π * (log (2 / κ) + log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2))) := by
  rcases eq_or_lt_of_le hθ₂.2 with rfl | hlt
  · simp only [cos_pi_div_two, mul_zero, sub_zero, sq, sqrt_one,
      intervalIntegral.integral_const, smul_eq_mul]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ← log_mul (by positivity : 2 / κ ≠ 0) two_ne_zero]
    congr 2; ring
  · have hcos_pos : 0 < cos θ₂ := cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, pi_pos], hlt⟩
    have hprod_pos : 0 < κ * cos θ₂ := mul_pos hκ0 hcos_pos
    have h1le : 1 ≤ 1 / (κ * cos θ₂) :=
      (one_le_div hprod_pos).mpr (by nlinarith [cos_le_one θ₂])
    set z : ℝ := arcosh (1 / (κ * cos θ₂))
    have hz_nonneg : 0 ≤ z := arcosh_nonneg h1le
    have hcosh_z : cosh z = 1 / (κ * cos θ₂) := cosh_arcosh h1le
    have hz_pos : 0 < z := arcosh_pos ((one_lt_div hprod_pos).mpr (by nlinarith [cos_le_one θ₂]))
    have hpt (θ₁ : ℝ) : log (4 / κ - 4 * cos θ₁ * cos θ₂) =
        log (2 * cos θ₂) + log (2 * cosh z - 2 * cos θ₁) := by
      have hfac : 4 / κ - 4 * cos θ₁ * cos θ₂ =
          (2 * cos θ₂) * (2 * cosh z - 2 * cos θ₁) := by
        rw [hcosh_z]; field_simp [hκ0.ne', hcos_pos.ne']; ring
      rw [hfac, log_mul (by positivity) (two_mul_cosh_sub_two_mul_cos_pos hz_pos.ne' θ₁).ne']
    simp_rw [hpt]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_log_two_mul_cosh_sub_two_mul_cos z),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      integral_zero_pi_log_two_mul_cosh_sub_two_mul_cos, abs_of_nonneg hz_nonneg,
      ← mul_add, log_two_mul_cos_add_arcosh_eq hκ0 hκ1 ⟨hθ₂.1, hlt⟩]

private lemma ae_ne_pi_div_two : ∀ᵐ θ₂ : ℝ ∂volume, θ₂ ≠ π / 2 := by
  rw [ae_iff]
  simp

private lemma intervalIntegrable_log_two_mul_cos :
    IntervalIntegrable (fun θ₂ : ℝ ↦ log (2 * cos θ₂)) volume 0 (π / 2) := by
  have hsum : IntervalIntegrable (fun θ₂ : ℝ ↦ log 2 + log (cos θ₂)) volume 0 (π / 2) :=
    intervalIntegrable_const.add intervalIntegrable_log_cos
  refine hsum.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_ne_pi_div_two] with θ₂ hne hmem
  rw [uIoc_of_le (by positivity)] at hmem
  have hcos_pos : 0 < cos θ₂ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, pi_pos], lt_of_le_of_ne hmem.2 hne⟩
  exact (log_mul two_ne_zero hcos_pos.ne').symm

/-- For `0 < κ < 1`, `θ₂ ↦ arcosh (1 / (κ * cos θ₂))` is interval integrable on `[0, π / 2]`. -/
theorem intervalIntegrable_arcosh_inv_mul_cos {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    IntervalIntegrable (fun θ₂ : ℝ ↦ arcosh (1 / (κ * cos θ₂))) volume 0 (π / 2) := by
  have hcont_rhs : IntervalIntegrable
      (fun θ₂ : ℝ ↦ log (2 / κ) + log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2))) volume 0 (π / 2) := by
    refine (continuous_const.add ((continuous_const.add
      (continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).sqrt).log
      fun θ₂ ↦ (by positivity : (0 : ℝ) < 1 + _).ne')).intervalIntegrable 0 (π / 2)
  refine (hcont_rhs.sub intervalIntegrable_log_two_mul_cos).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_ne_pi_div_two] with θ₂ hne hmem
  rw [uIoc_of_le (by positivity)] at hmem
  linarith [log_two_mul_cos_add_arcosh_eq hκ0 hκ1 ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩]

private lemma onsagerDoubleIntegral_four_div_eq_aux {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    onsagerDoubleIntegral (4 / κ) =
      (1 / π) * ∫ θ₂ in (0 : ℝ)..(π / 2),
        (log (2 / κ) + log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2))) := by
  have hC : 4 < 4 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
  have hcongr : ∫ θ₂ in (0 : ℝ)..(π / 2),
      (∫ θ₁ in (0 : ℝ)..π, log (4 / κ - 4 * cos θ₁ * cos θ₂)) =
      ∫ θ₂ in (0 : ℝ)..(π / 2),
        π * (log (2 / κ) + log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2))) :=
    intervalIntegral.integral_congr fun θ₂ hθ₂ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ₂
      exact integral_theta1_log_sub_four_mul_cos hκ0 hκ1 hθ₂
  rw [onsagerDoubleIntegral_eq_rotated hC,
    intervalIntegral_swap_of_continuous
      (F := fun θ₁ θ₂ ↦ log (4 / κ - 4 * cos θ₁ * cos θ₂)) (continuous_log_sub_four_mul_cos hC),
    hcongr, intervalIntegral.integral_const_mul]
  field_simp [pi_ne_zero]

/-- Intermediate `arcosh` splitting of `onsagerDoubleIntegral (4 / κ)` for `0 < κ < 1`:
`onsagerDoubleIntegral (4 / κ) = (1 / π) * ∫ θ₂ in 0..(π / 2), log (2 * cos θ₂) +
  (1 / π) * ∫ θ₂ in 0..(π / 2), arcosh (1 / (κ * cos θ₂))`. -/
theorem onsagerDoubleIntegral_four_div_eq_add_arcosh {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    onsagerDoubleIntegral (4 / κ) =
      (1 / π) * (∫ θ₂ in (0 : ℝ)..(π / 2), log (2 * cos θ₂)) +
        (1 / π) * ∫ θ₂ in (0 : ℝ)..(π / 2), arcosh (1 / (κ * cos θ₂)) := by
  have hae : ∀ᵐ θ₂ : ℝ ∂volume, θ₂ ∈ Ι (0 : ℝ) (π / 2) →
      log (2 / κ) + log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2)) =
        log (2 * cos θ₂) + arcosh (1 / (κ * cos θ₂)) := by
    filter_upwards [ae_ne_pi_div_two] with θ₂ hne hmem
    rw [uIoc_of_le (by positivity)] at hmem
    exact (log_two_mul_cos_add_arcosh_eq hκ0 hκ1 ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩).symm
  rw [onsagerDoubleIntegral_four_div_eq_aux hκ0 hκ1, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add intervalIntegrable_log_two_mul_cos
      (intervalIntegrable_arcosh_inv_mul_cos hκ0 hκ1), mul_add]

/-- Complete elliptic reduction of Onsager's double integral for `0 < κ < 1`:
`onsagerDoubleIntegral (4 / κ) = (1 / 2) * log (2 / κ) +
  (1 / π) * ∫ θ in 0..(π / 2), log (1 + √(1 - κ ^ 2 * sin θ ^ 2))`. -/
theorem onsagerDoubleIntegral_four_div_eq {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    onsagerDoubleIntegral (4 / κ) =
      (1 / 2) * log (2 / κ) +
        (1 / π) * ∫ θ in (0 : ℝ)..(π / 2), log (1 + sqrt (1 - κ ^ 2 * sin θ ^ 2)) := by
  have hrhs_int : IntervalIntegrable
      (fun θ₂ : ℝ ↦ log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2))) volume 0 (π / 2) :=
    ((continuous_const.add
      (continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).sqrt).log
      fun θ₂ ↦ (by positivity : (0 : ℝ) < 1 + _).ne').intervalIntegrable 0 (π / 2)
  rw [onsagerDoubleIntegral_four_div_eq_aux hκ0 hκ1,
    intervalIntegral.integral_add intervalIntegrable_const hrhs_int,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ₂ : ℝ ↦ log (1 + sqrt (1 - κ ^ 2 * cos θ₂ ^ 2))) (π / 2) (a := 0) (b := π / 2)
  rw [sub_self, sub_zero] at hsub
  simp only [cos_pi_div_two_sub] at hsub
  rw [hsub]
  field_simp [pi_ne_zero]

/-- Single-integral `arcosh` equivalence for Onsager's double integral (`0 < κ < 1`):
`(1 / (2 * π)) * ∫ u in 0..π, arcosh (2 / κ - cos u) = onsagerDoubleIntegral (4 / κ)`. -/
theorem integral_arcosh_two_div_sub_cos_eq_onsagerDoubleIntegral {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (1 / (2 * π)) * (∫ u in (0 : ℝ)..π, arcosh (2 / κ - cos u)) =
      onsagerDoubleIntegral (4 / κ) := by
  rw [onsagerDoubleIntegral_def]
  have hinner (u : ℝ) : ∫ v in (0 : ℝ)..π, log (4 / κ - 2 * cos u - 2 * cos v) =
      π * arcosh (2 / κ - cos u) := by
    have hgt : 2 < 2 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
    have h1le : 1 ≤ 2 / κ - cos u := by linarith [cos_le_one u]
    set z : ℝ := arcosh (2 / κ - cos u)
    have hz0 : 0 ≤ z := arcosh_nonneg h1le
    have hch : 2 * cosh z = 4 / κ - 2 * cos u := by
      rw [cosh_arcosh h1le]; ring
    simp_rw [← hch]
    rw [integral_zero_pi_log_two_mul_cosh_sub_two_mul_cos, abs_of_nonneg hz0]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  field_simp [pi_ne_zero]

/-! ### Part 3: Uniform finite-`n` Chebyshev--Onsager convergence and parity ordering -/

private lemma log_four_mul_cosh_sq_eq {w : ℝ} :
    log (4 * cosh w ^ 2) = 2 * w + 2 * log (1 + exp (-2 * w)) := by
  have hfac : 4 * cosh w ^ 2 = (exp w * (1 + exp (-2 * w))) ^ 2 := by
    rw [cosh_eq]
    have h : exp w * exp (-2 * w) = exp (-w) := by
      rw [← exp_add]; congr 1; ring
    calc
      4 * ((exp w + exp (-w)) / 2) ^ 2 = (exp w + exp (-w)) ^ 2 := by ring
      _ = (exp w + exp w * exp (-2 * w)) ^ 2 := by rw [h]
      _ = (exp w * (1 + exp (-2 * w))) ^ 2 := by ring
  have h1pos : 0 < 1 + exp (-2 * w) := by positivity
  rw [hfac, log_pow, Nat.cast_ofNat, log_mul (exp_pos w).ne' h1pos.ne', log_exp]
  ring

private lemma sum_arcosh_eq_integral_log_prod {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n : ℕ} (θ : Fin n → ℝ) :
    ∑ r : Fin n, arcosh (2 / κ - cos (θ r)) =
      (1 / π) * ∫ τ in (0 : ℝ)..π,
        log (∏ r : Fin n, (2 * cosh (arcosh (2 / κ - cos τ)) - 2 * cos (θ r))) := by
  have h2κ : 2 < 2 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
  have h4κ : 4 < 4 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
  let γ : ℝ → ℝ := fun τ ↦ arcosh (2 / κ - cos τ)
  have h1lt (τ : ℝ) : 1 < 2 / κ - cos τ := by linarith [cos_le_one τ]
  have hch (τ : ℝ) : 2 * cosh (γ τ) = 4 / κ - 2 * cos τ := by
    dsimp [γ]; rw [cosh_arcosh (h1lt τ).le]; ring
  have hterm (r : Fin n) :
      γ (θ r) = (1 / π) * ∫ τ in (0 : ℝ)..π, log (2 * cosh (γ τ) - 2 * cos (θ r)) := by
    have h1 := (integral_log_two_mul_cosh_sub_two_mul_cos (γ (θ r))).symm
    rw [abs_of_nonneg (arcosh_nonneg (h1lt (θ r)).le)] at h1
    refine h1.trans ?_
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hch (θ r), hch τ]; ring_nf
  have hterm_int (r : Fin n) :
      IntervalIntegrable (fun τ : ℝ ↦ log (2 * cosh (γ τ) - 2 * cos (θ r))) volume 0 π := by
    have hc : Continuous fun τ : ℝ ↦ log (4 / κ - 2 * cos τ - 2 * cos (θ r)) :=
      (((continuous_const : Continuous fun _ : ℝ ↦ 4 / κ).sub
        (continuous_const.mul continuous_cos)).sub continuous_const).log fun τ ↦
        (by linarith [cos_le_one τ, cos_le_one (θ r)] :
          0 < 4 / κ - 2 * cos τ - 2 * cos (θ r)).ne'
    exact (hc.intervalIntegrable 0 π).congr fun τ _ ↦ by rw [hch τ]
  change ∑ r : Fin n, γ (θ r) =
    (1 / π) * ∫ τ in (0 : ℝ)..π, log (∏ r : Fin n, (2 * cosh (γ τ) - 2 * cos (θ r)))
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum fun r _ ↦ hterm_int r]
  congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hpos (r : Fin n) : 0 < 2 * cosh (γ τ) - 2 * cos (θ r) := by
    rw [hch τ]; linarith [cos_le_one τ, cos_le_one (θ r)]
  rw [← log_prod fun r _ ↦ (hpos r).ne']

/-- Uniform `O(1 / n)` error bounds for the finite-lattice Kaufman--Onsager `arcosh` sum
(`0 < κ < 1` and `1 ≤ n`):
`0 ≤ (1 / (2 * n)) * ∑ r : Fin n, arcosh (2 / κ - cos ((2 * r.val + 1) * π / n)) -
  onsagerDoubleIntegral (4 / κ) ≤ log 2 / n`. -/
theorem chebyshev_arcosh_sum_sub_onsagerDoubleIntegral_bounds {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 / (2 * (n : ℝ))) *
          (∑ r : Fin n, arcosh (2 / κ - cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ)))) -
          onsagerDoubleIntegral (4 / κ) ∧
      (1 / (2 * (n : ℝ))) *
          (∑ r : Fin n, arcosh (2 / κ - cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ)))) -
          onsagerDoubleIntegral (4 / κ) ≤ log 2 / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2κ : 2 < 2 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
  let γ : ℝ → ℝ := fun τ ↦ arcosh (2 / κ - cos τ)
  let θ : Fin n → ℝ := fun r ↦ (2 * (r.val : ℝ) + 1) * π / (n : ℝ)
  have h1lt (τ : ℝ) : 1 < 2 / κ - cos τ := by linarith [cos_le_one τ]
  have hγ_nonneg (τ : ℝ) : 0 ≤ γ τ := arcosh_nonneg (h1lt τ).le
  have hγ_cont : Continuous γ :=
    continuousOn_arcosh.comp_continuous (continuous_const.sub continuous_cos)
      fun τ ↦ (h1lt τ).le
  have hsum_eq : ∑ r : Fin n, γ (θ r) =
      (1 / π) * ∫ τ in (0 : ℝ)..π,
        ((n : ℝ) * γ τ + 2 * log (1 + exp (-(n : ℝ) * γ τ))) := by
    rw [sum_arcosh_eq_integral_log_prod hκ0 hκ1 θ]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [prod_two_mul_cosh_sub_two_mul_cos_odd hn (γ τ), log_four_mul_cosh_sq_eq,
      show 2 * ((n : ℝ) * γ τ / 2) = (n : ℝ) * γ τ by ring,
      show -2 * ((n : ℝ) * γ τ / 2) = -(n : ℝ) * γ τ by ring]
  have hrem_cont : Continuous fun τ : ℝ ↦ log (1 + exp (-(n : ℝ) * γ τ)) :=
    (continuous_const.add (continuous_exp.comp (continuous_const.mul hγ_cont))).log
      fun τ ↦ (by linarith [exp_pos (-(n : ℝ) * γ τ)] : 0 < 1 + exp (-(n : ℝ) * γ τ)).ne'
  have hdiff_eq :
      (1 / (2 * (n : ℝ))) * (∑ r : Fin n, γ (θ r)) - onsagerDoubleIntegral (4 / κ) =
        (1 / ((n : ℝ) * π)) * ∫ τ in (0 : ℝ)..π, log (1 + exp (-(n : ℝ) * γ τ)) := by
    rw [← integral_arcosh_two_div_sub_cos_eq_onsagerDoubleIntegral hκ0 hκ1]
    change (1 / (2 * (n : ℝ))) * (∑ r : Fin n, γ (θ r)) -
        (1 / (2 * π)) * (∫ τ in (0 : ℝ)..π, γ τ) = _
    rw [hsum_eq, intervalIntegral.integral_add
        ((hγ_cont.const_mul (n : ℝ)).intervalIntegrable 0 π)
        ((hrem_cont.const_mul 2).intervalIntegrable 0 π),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    field_simp [hn0.ne', pi_ne_zero]
    ring
  rw [hdiff_eq]
  have hpt_nonneg (τ : ℝ) : 0 ≤ log (1 + exp (-(n : ℝ) * γ τ)) :=
    log_nonneg (by linarith [exp_pos (-(n : ℝ) * γ τ)])
  have hpt_le (τ : ℝ) : log (1 + exp (-(n : ℝ) * γ τ)) ≤ log 2 := by
    have hexp : exp (-(n : ℝ) * γ τ) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [hγ_nonneg τ])
    exact log_le_log (by positivity) (by linarith)
  constructor
  · exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg pi_pos.le fun τ _ ↦ hpt_nonneg τ)
  · calc
      (1 / ((n : ℝ) * π)) * ∫ τ in (0 : ℝ)..π, log (1 + exp (-(n : ℝ) * γ τ))
        ≤ (1 / ((n : ℝ) * π)) * ∫ _τ in (0 : ℝ)..π, log 2 := by
            gcongr
            exact intervalIntegral.integral_mono_on pi_pos.le
              (hrem_cont.intervalIntegrable 0 π) intervalIntegrable_const fun τ _ ↦ hpt_le τ
      _ = log 2 / (n : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            field_simp [hn0.ne', pi_ne_zero]

/-- Thermodynamic limit of the finite-lattice Kaufman--Onsager `arcosh` sum (`0 < κ < 1`):
`(1 / (2 * n)) * ∑ r : Fin n, arcosh (2 / κ - cos ((2 * r.val + 1) * π / n)) →
  onsagerDoubleIntegral (4 / κ)` as `n → ∞`. -/
theorem tendsto_chebyshev_arcosh_sum_onsagerDoubleIntegral {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (2 * (n : ℝ))) *
          ∑ r : Fin n, arcosh (2 / κ - cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ))))
      atTop (𝓝 (onsagerDoubleIntegral (4 / κ))) := by
  let S : ℕ → ℝ := fun n ↦
    (1 / (2 * (n : ℝ))) *
      ∑ r : Fin n, arcosh (2 / κ - cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ)))
  have hupper : Tendsto (fun n : ℕ ↦ log 2 / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := log 2)).div_atTop tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n : ℕ ↦ S n - onsagerDoubleIntegral (4 / κ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (chebyshev_arcosh_sum_sub_onsagerDoubleIntegral_bounds hκ0 hκ1 hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (chebyshev_arcosh_sum_sub_onsagerDoubleIntegral_bounds hκ0 hκ1 hn).2
  simpa [S] using hdiff.add_const (onsagerDoubleIntegral (4 / κ))

/-- Strict dominance of odd-grid Kaufman `arcosh` sums over even-grid sums for `0 < κ < 1`
and `1 ≤ n`:
`∑ r : Fin n, arcosh (2 / κ - cos ((2 * r.val) * π / n)) <
  ∑ r : Fin n, arcosh (2 / κ - cos ((2 * r.val + 1) * π / n))`. -/
theorem sum_arcosh_even_lt_sum_arcosh_odd {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ r : Fin n, arcosh (2 / κ - cos ((2 * (r.val : ℝ)) * π / (n : ℝ))) <
      ∑ r : Fin n, arcosh (2 / κ - cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ))) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2κ : 2 < 2 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
  let γ : ℝ → ℝ := fun τ ↦ arcosh (2 / κ - cos τ)
  let θ₀ : Fin n → ℝ := fun r ↦ (2 * (r.val : ℝ)) * π / (n : ℝ)
  let θ₁ : Fin n → ℝ := fun r ↦ (2 * (r.val : ℝ) + 1) * π / (n : ℝ)
  have h1lt (τ : ℝ) : 1 < 2 / κ - cos τ := by linarith [cos_le_one τ]
  have hγ_pos (τ : ℝ) : 0 < γ τ := arcosh_pos (h1lt τ)
  have hγ_cont : Continuous γ :=
    continuousOn_arcosh.comp_continuous (continuous_const.sub continuous_cos)
      fun τ ↦ (h1lt τ).le
  have heven_eq : ∑ r : Fin n, γ (θ₀ r) =
      (1 / π) * ∫ τ in (0 : ℝ)..π, log (4 * sinh ((n : ℝ) * γ τ / 2) ^ 2) := by
    rw [sum_arcosh_eq_integral_log_prod hκ0 hκ1 θ₀]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [prod_two_mul_cosh_sub_two_mul_cos_even hn (γ τ)]
  have hodd_eq : ∑ r : Fin n, γ (θ₁ r) =
      (1 / π) * ∫ τ in (0 : ℝ)..π, log (4 * cosh ((n : ℝ) * γ τ / 2) ^ 2) := by
    rw [sum_arcosh_eq_integral_log_prod hκ0 hκ1 θ₁]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [prod_two_mul_cosh_sub_two_mul_cos_odd hn (γ τ)]
  have hsh_pos (τ : ℝ) : 0 < 4 * sinh ((n : ℝ) * γ τ / 2) ^ 2 := by
    have hs : 0 < sinh ((n : ℝ) * γ τ / 2) := sinh_pos_iff.mpr (by positivity [hγ_pos τ])
    positivity
  have hch_pos (τ : ℝ) : 0 < 4 * cosh ((n : ℝ) * γ τ / 2) ^ 2 := by positivity
  have hcont_even : Continuous fun τ : ℝ ↦ log (4 * sinh ((n : ℝ) * γ τ / 2) ^ 2) :=
    (continuous_const.mul ((continuous_sinh.comp
      ((continuous_const.mul hγ_cont).div_const 2)).pow 2)).log
      fun τ ↦ (hsh_pos τ).ne'
  have hcont_odd : Continuous fun τ : ℝ ↦ log (4 * cosh ((n : ℝ) * γ τ / 2) ^ 2) :=
    (continuous_const.mul ((continuous_cosh.comp
      ((continuous_const.mul hγ_cont).div_const 2)).pow 2)).log
      fun τ ↦ (hch_pos τ).ne'
  have hpt_lt (τ : ℝ) :
      log (4 * sinh ((n : ℝ) * γ τ / 2) ^ 2) < log (4 * cosh ((n : ℝ) * γ τ / 2) ^ 2) :=
    log_lt_log (hsh_pos τ) (by nlinarith [cosh_sq_sub_sinh_sq ((n : ℝ) * γ τ / 2)])
  have hint_lt :
      ∫ τ in (0 : ℝ)..π, log (4 * sinh ((n : ℝ) * γ τ / 2) ^ 2) <
        ∫ τ in (0 : ℝ)..π, log (4 * cosh ((n : ℝ) * γ τ / 2) ^ 2) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_pos
      hcont_even.continuousOn hcont_odd.continuousOn
      (fun τ _ ↦ (hpt_lt τ).le) ⟨0, ⟨le_rfl, pi_pos.le⟩, hpt_lt 0⟩
  change ∑ r : Fin n, γ (θ₀ r) < ∑ r : Fin n, γ (θ₁ r)
  rw [heven_eq, hodd_eq]
  exact mul_lt_mul_of_pos_left hint_lt (by positivity)

end Papers.arxiv_2607_16735
