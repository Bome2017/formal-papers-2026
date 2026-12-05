module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripSingularAtom
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strip Fourier Integrability, Asymptotics, `L¹` Densities, and `j = 1, 3*` Inversion

Proves uniform `O(1 / (1 + α²))` bounds and `L¹(ℝ)` integrability for `stripFourierU1` and
`stripFourierU3Cont` for all `α : ℝ` (including `α = 0`), the large-`|α|` asymptotic behavior of
`stripFourierU3` (`\label{asym3}`), exact Radon–Nikodym density recovery for
`planarStripLowerExitMeasure ... 1` and `planarStripLowerExitContMeasure` (`u₃*`) via
`Measure.eq_withDensity_charFunDensity`, `\label{doubleintegral}` for `j = 1, 3, 3*`, and the
`w`-integral representations (`\label{inegrep}`) for `u₁` (`L578`) and `u₃*` (`L586–590`).

## Main declarations

* `norm_stripFourierU1_le`, `integrable_stripFourierU1_alpha`,
  `integrable_cexp_mul_stripFourierU1`.
* `norm_stripFourierU3Cont_le`, `integrable_stripFourierU3Cont_alpha`,
  `integrable_cexp_mul_stripFourierU3Cont`, `norm_stripFourierU3_sub_singular_le`,
  `tendsto_stripFourierU3_sub_singular_cocompact`.
* `stripLowerDensity1`, `stripLowerDensity3Cont`, `stripLowerDensity1_eq_charFunDensity`,
  `stripLowerDensity3Cont_eq_charFunDensity`, `planarStripLowerExitMeasure_one_eq_withDensity`,
  `planarStripLowerExitContMeasure_eq_withDensity`, `planarStripLowerProb_one_eq_integral_density`,
  `planarStripLowerProb_three_eq_integral_density`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_one`.
* `stripWaveInv`, `hasDerivAt_stripWaveInv`, `stripWaveInv_image_Ioo`,
  `stripWaveInv_image_Ioo_prefix`, `tendsto_stripWaveInv_nhdsLT_one`,
  `stripLowerDensity1_eq_w_integral`, `stripLowerDensity3Cont_eq_w_integral`.

## Source correspondence

Formalizes Section 4 (`L552–590`, `L625`) of `arXiv:2605.05430`:
* `\label{asym3}`: `norm_stripFourierU3_sub_singular_le`,
  `tendsto_stripFourierU3_sub_singular_cocompact`.
* `\label{smville}` and `\label{ustarift}` (for `j = 1, 3*`):
  `planarStripLowerExitMeasure_one_eq_withDensity`,
  `planarStripLowerExitContMeasure_eq_withDensity`.
* `\label{inegrep}` (for `u₁`, `u₃*`): `stripLowerDensity1_eq_w_integral`,
  `stripLowerDensity3Cont_eq_w_integral`.
* `\label{doubleintegral}` (for `j = 1, 3`): `planarStripLowerProb_one_eq_integral_density`,
  `planarStripLowerProb_three_eq_integral_density`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. `O(1 / (1 + α²))` Bounds, `L¹(ℝ)` Integrability, and `\label{asym3}` -/

section StripFourierIntegrabilityBounds

private lemma sinh_le_mul_exp {u : ℝ} : Real.sinh u ≤ u * Real.exp u := by
  have h1 : -2 * u + 1 ≤ Real.exp (-2 * u) := Real.add_one_le_exp (-2 * u)
  have h2 : 2 * Real.sinh u = Real.exp u * (1 - Real.exp (-2 * u)) := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h3 : Real.exp u * (1 - Real.exp (-2 * u)) ≤ Real.exp u * (2 * u) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg u)
  linarith

private lemma stripFourierDenom_ge_four_kappa_mul_exp {L c lam α : ℝ} (hL : 0 < L)
    (hlam : 0 < lam) :
    4 * stripFourierFreq c lam α * |α| * c * Real.exp (stripFourierRate c lam α * L) ≤
      stripFourierDenom L c lam α := by
  let κ := stripFourierFreq c lam α
  let θ := stripFourierRate c lam α
  have hκ_pos : 0 < κ := stripFourierFreq_pos c α hlam
  have hdiff_A : stripFourierCoeffPlus c lam α - stripFourierCoeffMinus c lam α =
      4 * κ * |α| * c := by
    rw [stripFourierCoeffPlus_def, stripFourierCoeffMinus_def]; ring
  have hθL_nn : 0 ≤ θ * L :=
    mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg α) hlam.le) hκ_pos.le) hL.le
  have hexp_le : Real.exp (-θ * L) ≤ Real.exp (θ * L) := by
    rw [neg_mul]; exact Real.exp_le_exp.mpr (by linarith)
  calc 4 * κ * |α| * c * Real.exp (θ * L)
      = (stripFourierCoeffPlus c lam α - stripFourierCoeffMinus c lam α) * Real.exp (θ * L) := by
          rw [hdiff_A]
    _ = stripFourierCoeffPlus c lam α * Real.exp (θ * L) -
          stripFourierCoeffMinus c lam α * Real.exp (θ * L) := sub_mul _ _ _
    _ ≤ stripFourierCoeffPlus c lam α * Real.exp (θ * L) -
          stripFourierCoeffMinus c lam α * Real.exp (-θ * L) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)) _

private lemma stripFourierDenom_ge_four_sq_mul_exp {L c lam α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) :
    4 * c ^ 2 * α ^ 2 * Real.exp (stripFourierRate c lam α * L) ≤ stripFourierDenom L c lam α := by
  have hlt : |α| * c ≤ stripFourierFreq c lam α := by
    simpa [abs_of_pos hc] using (abs_mul_lt_stripFourierFreq (c := c) (α := α) hlam).le
  have h1 : 4 * c ^ 2 * α ^ 2 ≤ 4 * stripFourierFreq c lam α * |α| * c := by
    calc 4 * c ^ 2 * α ^ 2 = 4 * (|α| * c) * |α| * c := by rw [← sq_abs α]; ring
      _ ≤ 4 * stripFourierFreq c lam α * |α| * c := by gcongr
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans
    (stripFourierDenom_ge_four_kappa_mul_exp hL hlam)

private lemma inv_sq_le_two_inv_one_add_sq {α : ℝ} (hα_sq : 1 < α ^ 2) :
    (α ^ 2)⁻¹ ≤ 2 * (1 + α ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) ≤ (2 * α ^ 2) / (1 + α ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    _ = (2 / (1 + α ^ 2)) * α ^ 2 := by ring

/-- Uniform `O(1 / (1 + α²))` bound for `stripFourierU1 L c lam α y z` across all `α : ℝ`
(including `α = 0`) when `0 < L, c, lam` and `y ∈ [0, L]`. -/
theorem norm_stripFourierU1_le {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z α : ℝ) :
    ‖stripFourierU1 L c lam α y z‖ ≤
      max (lam * L / c) (lam ^ 2 / (2 * c ^ 2)) * (1 + α ^ 2)⁻¹ := by
  let M : ℝ := max (lam * L / c) (lam ^ 2 / (2 * c ^ 2))
  change ‖stripFourierU1 L c lam α y z‖ ≤ M * (1 + α ^ 2)⁻¹
  by_cases hα0 : α = 0
  · subst hα0
    rw [stripFourierU1_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hy.2)) (by positivity))]
    have hle : lam * (L - y) / (lam * L + 2 * c) ≤ lam * L / c := by
      calc lam * (L - y) / (lam * L + 2 * c)
          ≤ lam * L / (2 * c) := by
            gcongr
            · linarith [hy.1]
            · linarith [mul_pos hlam hL]
        _ ≤ lam * L / c := by gcongr; linarith
    have h0 : lam * L / c = (lam * L / c) * (1 + (0 : ℝ) ^ 2)⁻¹ := by simp
    rw [h0] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hnorm_exp : ‖Complex.exp (Complex.I * α * z)‖ = 1 := by
    have hre : (Complex.I * (α : ℂ) * (z : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let κ := stripFourierFreq c lam α
  let θ := stripFourierRate c lam α
  have hκ_pos : 0 < κ := stripFourierFreq_pos c α hlam
  have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg (abs_nonneg α) hlam.le) hκ_pos.le
  have hD_pos : 0 < stripFourierDenom L c lam α := stripFourierDenom_pos hL hc hlam hα0
  have hsinh_nn : 0 ≤ Real.sinh (θ * (L - y)) := by
    rw [Real.sinh_eq]
    linarith [Real.one_le_exp (show 0 ≤ θ * (L - y) by nlinarith [hy.2]),
      Real.exp_le_one_iff.mpr (show -(θ * (L - y)) ≤ 0 by nlinarith [hy.2])]
  have hnorm : ‖stripFourierU1 L c lam α y z‖ =
      2 * lam ^ 2 * Real.sinh (θ * (L - y)) / stripFourierDenom L c lam α := by
    rw [stripFourierU1_of_ne_zero hα0, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp,
      mul_one, abs_of_nonneg (div_nonneg (by positivity) hD_pos.le)]
  rw [hnorm]
  by_cases hα1 : |α| ≤ 1
  · have hα_sq : α ^ 2 ≤ 1 := by nlinarith [sq_abs α, abs_nonneg α]
    have hinv : (1 : ℝ) ≤ 2 * (1 + α ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have hκ_sq_ge : lam ^ 2 ≤ κ ^ 2 := by
      rw [stripFourierFreq_sq]; exact le_add_of_nonneg_right (by positivity)
    have hsinh_bound : 2 * lam ^ 2 * Real.sinh (θ * (L - y)) ≤
        2 * lam ^ 3 * |α| * L / κ * Real.exp (θ * L) := by
      have hexp_le : Real.exp (θ * (L - y)) ≤ Real.exp (θ * L) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1])
      have harg_le : θ * (L - y) ≤ |α| * lam * L / κ := by
        dsimp only [θ]; rw [stripFourierRate_def, div_mul_eq_mul_div]; gcongr; linarith [hy.1]
      calc 2 * lam ^ 2 * Real.sinh (θ * (L - y))
          ≤ 2 * lam ^ 2 * (|α| * lam * L / κ * Real.exp (θ * L)) :=
            mul_le_mul_of_nonneg_left (sinh_le_mul_exp.trans
              (mul_le_mul harg_le hexp_le (Real.exp_nonneg _) (by positivity))) (by positivity)
        _ = 2 * lam ^ 3 * |α| * L / κ * Real.exp (θ * L) := by ring
    have hD_ge := stripFourierDenom_ge_four_kappa_mul_exp (L := L) (c := c) (lam := lam) (α := α)
      hL hlam
    have hα_pos : 0 < |α| := abs_pos.mpr hα0
    have hexp_pos : 0 < Real.exp (θ * L) := Real.exp_pos _
    calc 2 * lam ^ 2 * Real.sinh (θ * (L - y)) / stripFourierDenom L c lam α
        ≤ (2 * lam ^ 3 * |α| * L / κ * Real.exp (θ * L)) /
            (4 * κ * |α| * c * Real.exp (θ * L)) := by gcongr
      _ = lam ^ 3 * L / (2 * c * κ ^ 2) := by
          field_simp [hκ_pos.ne', hα_pos.ne', hc.ne', hexp_pos.ne']; ring
      _ ≤ lam ^ 3 * L / (2 * c * lam ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ = (lam * L / c) / 2 := by field_simp [hlam.ne', hc.ne']
      _ ≤ (lam * L / c) * (1 + α ^ 2)⁻¹ := by nlinarith [show 0 ≤ lam * L / c by positivity]
      _ ≤ M * (1 + α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity))
  · push Not at hα1
    have hα_sq : 1 < α ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
    have hnum : 2 * lam ^ 2 * Real.sinh (θ * (L - y)) ≤ lam ^ 2 * Real.exp (θ * L) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (θ * (L - y)) ≤ Real.exp (θ * L) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1])
      nlinarith [sq_pos_of_pos hlam, Real.exp_nonneg (-(θ * (L - y)))]
    have hD_ge := stripFourierDenom_ge_four_sq_mul_exp (L := L) (c := c) (lam := lam) (α := α)
      hL hc hlam
    calc 2 * lam ^ 2 * Real.sinh (θ * (L - y)) / stripFourierDenom L c lam α
        ≤ lam ^ 2 * Real.exp (θ * L) / (4 * c ^ 2 * α ^ 2 * Real.exp (θ * L)) := by gcongr
      _ = (lam ^ 2 / (4 * c ^ 2)) * (α ^ 2)⁻¹ := by
          have hexp_ne : Real.exp (θ * L) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hc.ne', hα_sq.ne', hexp_ne]
      _ ≤ (lam ^ 2 / (4 * c ^ 2)) * (2 * (1 + α ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_sq_le_two_inv_one_add_sq hα_sq) (by positivity)
      _ = (lam ^ 2 / (2 * c ^ 2)) * (1 + α ^ 2)⁻¹ := by ring
      _ ≤ M * (1 + α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))

/-- `L¹(ℝ)` integrability of `α ↦ stripFourierU1 L c lam α y z` for `0 < L, c, lam` and
`y ∈ [0, L]`. -/
theorem integrable_stripFourierU1_alpha {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Integrable (fun α : ℝ ↦ stripFourierU1 L c lam α y z) volume := by
  let M : ℝ := max (lam * L / c) (lam ^ 2 / (2 * c ^ 2))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hm : AEStronglyMeasurable (fun α : ℝ ↦ stripFourierU1 L c lam α y z) volume :=
    (continuous_stripFourierU1_alpha hL hc hlam hy z).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul M).mono hm (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM_nn (inv_nonneg.mpr (by positivity)))]
  exact norm_stripFourierU1_le hL hc hlam hy z α

theorem integrable_cexp_mul_stripFourierU1 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Integrable (fun α : ℝ ↦ Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z)
      volume := by
  have hm : AEStronglyMeasurable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z) volume :=
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU1_alpha hL hc hlam hy z)).aestronglyMeasurable
  refine (integrable_stripFourierU1_alpha hL hc hlam hy z).mono hm
    (Eventually.of_forall fun α ↦ ?_)
  have hnorm_exp : ‖Complex.exp (-Complex.I * α * x)‖ = 1 := by
    have hre : (-Complex.I * (α : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, hnorm_exp, one_mul]

private lemma norm_stripFourierU3Cont_eq {L c lam α y z : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy0 : 0 < y) (hα0 : α ≠ 0) :
    ‖stripFourierU3Cont L c lam α y z‖ =
      |(stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
          stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) -
        Real.exp (-(lam * y / c)) * stripFourierDenom L c lam α| /
      stripFourierDenom L c lam α / (1 - Real.exp (-(lam * y / c))) := by
  have hqy_pos : 0 < 1 - Real.exp (-(lam * y / c)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hlam hy0) hc))]
  have hD_pos : 0 < stripFourierDenom L c lam α := stripFourierDenom_pos hL hc hlam hα0
  have hnorm_exp : ‖Complex.exp (Complex.I * α * z)‖ = 1 := by
    have hre : (Complex.I * (α : ℂ) * (z : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hnum_eq : stripFourierU3 L c lam α y z -
      ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) * Complex.exp (Complex.I * α * z) =
      Complex.exp (Complex.I * α * z) *
        ((((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) -
          Real.exp (-(lam * y / c)) * stripFourierDenom L c lam α) /
          stripFourierDenom L c lam α : ℝ) : ℂ) := by
    rw [stripFourierU3_of_ne_zero hα0, show -(lam * y) / c = -(lam * y / c) by ring]
    push_cast; field_simp [hD_pos.ne']
  have hq_eq : ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) =
      ((1 - Real.exp (-(lam * y / c)) : ℝ) : ℂ) := by
    rw [show -(lam * y) / c = -(lam * y / c) by ring]
  rw [stripFourierU3Cont_def, hnum_eq, hq_eq, norm_div, norm_mul, hnorm_exp, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hqy_pos,
    abs_div, abs_of_pos hD_pos]

private lemma norm_stripFourierU3Cont_le_small {L c lam α y z : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy0 : 0 < y) (hyL : y ≤ L) (hα0 : α ≠ 0) (hα1 : |α| ≤ 1) :
    ‖stripFourierU3Cont L c lam α y z‖ ≤
      ((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) / (1 - Real.exp (-(lam * y / c))) := by
  rw [norm_stripFourierU3Cont_eq hL hc hlam hy0 hα0]
  have hqy_pos : 0 < 1 - Real.exp (-(lam * y / c)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hlam hy0) hc))]
  refine div_le_div_of_nonneg_right ?_ hqy_pos.le
  let κ := stripFourierFreq c lam α
  let θ := stripFourierRate c lam α
  have hκ_pos : 0 < κ := stripFourierFreq_pos c α hlam
  have hκ_sq : κ ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := stripFourierFreq_sq
  have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg (abs_nonneg α) hlam.le) hκ_pos.le
  have hN₃_id :
      (stripFourierCoeffPlus c lam α * Real.exp (θ * (L - y)) -
          stripFourierCoeffMinus c lam α * Real.exp (-θ * (L - y))) -
        Real.exp (-(lam * y / c)) * stripFourierDenom L c lam α =
      (κ ^ 2 + α ^ 2 * c ^ 2) *
          (2 * Real.sinh (θ * (L - y)) - Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L))) +
        2 * κ * |α| * c *
          ((Real.exp (θ * (L - y)) + Real.exp (-θ * (L - y))) -
            Real.exp (-(lam * y / c)) * (Real.exp (θ * L) + Real.exp (-θ * L))) := by
    have habs : |α| ^ 2 = α ^ 2 := sq_abs α
    dsimp only [θ, κ]
    rw [stripFourierDenom_def, stripFourierCoeffPlus_def, stripFourierCoeffMinus_def,
      Real.sinh_eq, Real.sinh_eq,
      show Real.exp (-(stripFourierRate c lam α * (L - y))) =
        Real.exp (-stripFourierRate c lam α * (L - y)) by ring_nf,
      show Real.exp (-(stripFourierRate c lam α * L)) =
        Real.exp (-stripFourierRate c lam α * L) by ring_nf]
    linear_combination c ^ 2 * (Real.exp (stripFourierRate c lam α * (L - y)) -
      Real.exp (-stripFourierRate c lam α * (L - y)) -
      Real.exp (-(lam * y / c)) * (Real.exp (stripFourierRate c lam α * L) -
        Real.exp (-stripFourierRate c lam α * L))) * habs
  have hq_le1 : Real.exp (-(lam * y / c)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [div_pos (mul_pos hlam hy0) hc])
  have hs1 : |2 * Real.sinh (θ * (L - y)) - Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L))| ≤
      4 * (|α| * lam * L / κ) * Real.exp (θ * L) := by
    have hsh1_nn : 0 ≤ Real.sinh (θ * (L - y)) := by
      rw [Real.sinh_eq]
      linarith [Real.one_le_exp (show 0 ≤ θ * (L - y) by nlinarith),
        Real.exp_le_one_iff.mpr (show -(θ * (L - y)) ≤ 0 by nlinarith)]
    have hsh2_nn : 0 ≤ Real.sinh (θ * L) := by
      rw [Real.sinh_eq]
      linarith [Real.one_le_exp (show 0 ≤ θ * L by nlinarith),
        Real.exp_le_one_iff.mpr (show -(θ * L) ≤ 0 by nlinarith)]
    have hb1 : Real.sinh (θ * (L - y)) ≤ |α| * lam * L / κ * Real.exp (θ * L) := by
      have hexp_le : Real.exp (θ * (L - y)) ≤ Real.exp (θ * L) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have harg_le : θ * (L - y) ≤ |α| * lam * L / κ := by
        dsimp only [θ]; rw [stripFourierRate_def, div_mul_eq_mul_div]; gcongr; linarith
      exact sinh_le_mul_exp.trans (mul_le_mul harg_le hexp_le (Real.exp_nonneg _) (by positivity))
    have hb2 : Real.sinh (θ * L) ≤ |α| * lam * L / κ * Real.exp (θ * L) :=
      sinh_le_mul_exp.trans_eq (by dsimp only [θ]; rw [stripFourierRate_def]; ring)
    calc |2 * Real.sinh (θ * (L - y)) - Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L))|
        ≤ |2 * Real.sinh (θ * (L - y))| + |Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L))| :=
          abs_sub _ _
      _ = 2 * Real.sinh (θ * (L - y)) + Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L)) := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
      _ ≤ 2 * (|α| * lam * L / κ * Real.exp (θ * L)) +
            1 * (2 * (|α| * lam * L / κ * Real.exp (θ * L))) := by gcongr
      _ = 4 * (|α| * lam * L / κ) * Real.exp (θ * L) := by ring
  have hs2 : |(Real.exp (θ * (L - y)) + Real.exp (-θ * (L - y))) -
      Real.exp (-(lam * y / c)) * (Real.exp (θ * L) + Real.exp (-θ * L))| ≤
      4 * Real.exp (θ * L) := by
    have h1 : Real.exp (θ * (L - y)) ≤ Real.exp (θ * L) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-θ * (L - y)) ≤ Real.exp (θ * L) := by
      rw [neg_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (-θ * L) ≤ Real.exp (θ * L) := by
      rw [neg_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc |(Real.exp (θ * (L - y)) + Real.exp (-θ * (L - y))) -
            Real.exp (-(lam * y / c)) * (Real.exp (θ * L) + Real.exp (-θ * L))|
        ≤ |Real.exp (θ * (L - y)) + Real.exp (-θ * (L - y))| +
            |Real.exp (-(lam * y / c)) * (Real.exp (θ * L) + Real.exp (-θ * L))| := abs_sub _ _
      _ = (Real.exp (θ * (L - y)) + Real.exp (-θ * (L - y))) +
            Real.exp (-(lam * y / c)) * (Real.exp (θ * L) + Real.exp (-θ * L)) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ (Real.exp (θ * L) + Real.exp (θ * L)) +
            1 * (Real.exp (θ * L) + Real.exp (θ * L)) := by gcongr
      _ = 4 * Real.exp (θ * L) := by ring
  have hα_sq : α ^ 2 ≤ 1 := by nlinarith [sq_abs α, abs_nonneg α]
  have hκ_c_le : κ ^ 2 + α ^ 2 * c ^ 2 ≤ lam ^ 2 + 2 * c ^ 2 := by
    have hmul : α ^ 2 * c ^ 2 ≤ c ^ 2 := mul_le_of_le_one_left (sq_nonneg c) hα_sq
    linarith [hκ_sq]
  have hnum_le :
      |(stripFourierCoeffPlus c lam α * Real.exp (θ * (L - y)) -
          stripFourierCoeffMinus c lam α * Real.exp (-θ * (L - y))) -
        Real.exp (-(lam * y / c)) * stripFourierDenom L c lam α| ≤
      (4 * (lam ^ 2 + 2 * c ^ 2) * lam * L / κ + 8 * κ * c) * |α| * Real.exp (θ * L) := by
    rw [hN₃_id]
    have ht1 : |(κ ^ 2 + α ^ 2 * c ^ 2) *
        (2 * Real.sinh (θ * (L - y)) - Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L)))| ≤
        (4 * (lam ^ 2 + 2 * c ^ 2) * lam * L / κ) * |α| * Real.exp (θ * L) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < κ ^ 2 + α ^ 2 * c ^ 2)]
      calc (κ ^ 2 + α ^ 2 * c ^ 2) *
            |2 * Real.sinh (θ * (L - y)) - Real.exp (-(lam * y / c)) * (2 * Real.sinh (θ * L))|
          ≤ (lam ^ 2 + 2 * c ^ 2) * (4 * (|α| * lam * L / κ) * Real.exp (θ * L)) :=
            mul_le_mul hκ_c_le hs1 (abs_nonneg _) (by positivity)
        _ = (4 * (lam ^ 2 + 2 * c ^ 2) * lam * L / κ) * |α| * Real.exp (θ * L) := by ring
    have ht2 : |2 * κ * |α| * c *
        ((Real.exp (θ * (L - y)) + Real.exp (-θ * (L - y))) -
          Real.exp (-(lam * y / c)) * (Real.exp (θ * L) + Real.exp (-θ * L)))| ≤
        8 * κ * c * |α| * Real.exp (θ * L) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * κ * |α| * c)]
      exact (mul_le_mul_of_nonneg_left hs2 (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  have hD_ge := stripFourierDenom_ge_four_kappa_mul_exp (L := L) (c := c) (lam := lam) (α := α)
    hL hlam
  have hκ_sq_ge : lam ^ 2 ≤ κ ^ 2 := by
    rw [stripFourierFreq_sq]; exact le_add_of_nonneg_right (by positivity)
  have hα_pos : 0 < |α| := abs_pos.mpr hα0
  have hexp_pos : 0 < Real.exp (θ * L) := Real.exp_pos _
  calc |(stripFourierCoeffPlus c lam α * Real.exp (θ * (L - y)) -
          stripFourierCoeffMinus c lam α * Real.exp (-θ * (L - y))) -
        Real.exp (-(lam * y / c)) * stripFourierDenom L c lam α| / stripFourierDenom L c lam α
      ≤ ((4 * (lam ^ 2 + 2 * c ^ 2) * lam * L / κ + 8 * κ * c) * |α| * Real.exp (θ * L)) /
          (4 * κ * |α| * c * Real.exp (θ * L)) := by gcongr
    _ = (lam ^ 2 + 2 * c ^ 2) * lam * L / (c * κ ^ 2) + 2 := by
        field_simp [hκ_pos.ne', hα_pos.ne', hc.ne', hexp_pos.ne']; ring
    _ ≤ (lam ^ 2 + 2 * c ^ 2) * lam * L / (c * lam ^ 2) + 2 := by gcongr
    _ = (lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2 := by field_simp [hlam.ne', hc.ne']

private lemma norm_stripFourierU3Cont_le_large {L c lam α y z : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy0 : 0 < y) (hyL : y ≤ L) (hα1 : 1 < |α|) :
    ‖stripFourierU3Cont L c lam α y z‖ ≤
      (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) /
        (1 - Real.exp (-(lam * y / c)))) * (α ^ 2)⁻¹ := by
  have hα0 : α ≠ 0 := abs_pos.mp (by linarith)
  have hα_sq : 1 < α ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
  rw [norm_stripFourierU3Cont_eq hL hc hlam hy0 hα0]
  have hqy_pos : 0 < 1 - Real.exp (-(lam * y / c)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hlam hy0) hc))]
  rw [div_le_iff₀ hqy_pos]
  let κ := stripFourierFreq c lam α
  let θ := stripFourierRate c lam α
  let APlus := stripFourierCoeffPlus c lam α
  let AMinus := stripFourierCoeffMinus c lam α
  have hκ_pos : 0 < κ := stripFourierFreq_pos c α hlam
  have hκ_sq : κ ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := stripFourierFreq_sq
  have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg (abs_nonneg α) hlam.le) hκ_pos.le
  have hN₃_id :
      (APlus * Real.exp (θ * (L - y)) - AMinus * Real.exp (-θ * (L - y))) -
        Real.exp (-(lam * y / c)) * stripFourierDenom L c lam α =
      APlus * Real.exp (θ * L) * (Real.exp (-θ * y) - Real.exp (-(lam * y / c))) +
        AMinus * (Real.exp (-(lam * y / c) - θ * L) - Real.exp (-θ * (L - y))) := by
    have he1 : Real.exp (θ * (L - y)) = Real.exp (θ * L) * Real.exp (-θ * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(lam * y / c)) * Real.exp (-θ * L) =
        Real.exp (-(lam * y / c) - θ * L) := by rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-θ * (L - y)) = Real.exp (-θ * L - -θ * y) := by congr 1; ring
    rw [stripFourierDenom_def, he1, he3, mul_sub]
    have hmul1 : Real.exp (-(lam * y / c)) * (APlus * Real.exp (θ * L)) =
        APlus * Real.exp (θ * L) * Real.exp (-(lam * y / c)) := by ring
    have hmul2 : Real.exp (-(lam * y / c)) * (AMinus * Real.exp (-θ * L)) =
        AMinus * Real.exp (-(lam * y / c) - θ * L) := by rw [mul_left_comm, he2]
    rw [hmul1, hmul2]; ring
  have hκ_gt : |α| * c < κ := by
    simpa [abs_of_pos hc] using abs_mul_lt_stripFourierFreq (c := c) (α := α) hlam
  have hθ_le : θ ≤ lam / c := by
    dsimp only [θ]; rw [stripFourierRate_def, div_le_div_iff₀ hκ_pos hc]
    nlinarith [abs_pos.mpr hα0]
  have habs_sq : |α| ^ 2 = α ^ 2 := sq_abs α
  have hκ_sub : κ - |α| * c = lam ^ 2 / (κ + |α| * c) := by
    rw [eq_div_iff (by positivity)]
    have hκ_sq' : κ ^ 2 = lam ^ 2 + (|α| * c) ^ 2 := by
      dsimp only [κ]; rw [stripFourierFreq_sq, mul_pow, habs_sq]
    linear_combination hκ_sq'
  have hdiff_exp : 0 ≤ Real.exp (-θ * y) - Real.exp (-(lam * y / c)) ∧
      Real.exp (-θ * y) - Real.exp (-(lam * y / c)) ≤ lam ^ 3 * L / (2 * c ^ 3 * α ^ 2) := by
    have harg_le : θ * y ≤ lam * y / c := by
      rw [show lam * y / c = lam / c * y by ring]; exact mul_le_mul_of_nonneg_right hθ_le hy0.le
    refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)), ?_⟩
    have h1 : 1 - (lam * y / c - θ * y) ≤ Real.exp (-(lam * y / c - θ * y)) := by
      linarith [Real.add_one_le_exp (-(lam * y / c - θ * y))]
    have h2 : Real.exp (-θ * y) - Real.exp (-(lam * y / c)) =
        Real.exp (-θ * y) * (1 - Real.exp (-(lam * y / c - θ * y))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexp_le1 : Real.exp (-θ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : Real.exp (-θ * y) - Real.exp (-(lam * y / c)) ≤ lam * y / c - θ * y := by
      rw [h2]; nlinarith [Real.exp_pos (-θ * y)]
    have hdiff_rate : lam * y / c - θ * y = y * lam * (κ - |α| * c) / (c * κ) := by
      have hθ_def : θ = |α| * lam / κ := rfl
      rw [hθ_def]; field_simp [hc.ne', hκ_pos.ne']
    have hκ_sub_le : κ - |α| * c ≤ lam ^ 2 / (2 * |α| * c) := by rw [hκ_sub]; gcongr; linarith
    calc Real.exp (-θ * y) - Real.exp (-(lam * y / c))
        ≤ y * lam * (κ - |α| * c) / (c * κ) := h3.trans_eq hdiff_rate
      _ ≤ L * lam * (lam ^ 2 / (2 * |α| * c)) / (c * (|α| * c)) := by gcongr
      _ = lam ^ 3 * L / (2 * c ^ 3 * α ^ 2) := by
          rw [← habs_sq]; field_simp [hc.ne', (abs_pos.mpr hα0).ne']
  have hAPlus_le : APlus ≤ 4 * (lam ^ 2 + c ^ 2) * α ^ 2 := by
    have h1 : APlus ≤ 4 * κ ^ 2 := by
      dsimp only [APlus]; rw [stripFourierCoeffPlus_def]
      exact (pow_le_pow_left₀ (by positivity) (by linarith : κ + |α| * c ≤ 2 * κ) 2).trans_eq
        (by ring)
    rw [hκ_sq] at h1
    nlinarith [show 4 * lam ^ 2 ≤ 4 * lam ^ 2 * α ^ 2 from
      le_mul_of_one_le_right (by positivity) hα_sq.le]
  have hAMinus_le : AMinus ≤ lam ^ 4 / (4 * c ^ 2) := by
    have hsub_le : κ - |α| * c ≤ lam ^ 2 / (2 * c) := by rw [hκ_sub]; gcongr; nlinarith
    have hsub_nn : 0 ≤ κ - |α| * c := sub_nonneg.mpr hκ_gt.le
    dsimp only [AMinus]; rw [stripFourierCoeffMinus_def]
    calc (κ - |α| * c) ^ 2 ≤ (lam ^ 2 / (2 * c)) ^ 2 := by gcongr
      _ = lam ^ 4 / (4 * c ^ 2) := by ring
  have ht1 : |APlus * Real.exp (θ * L) * (Real.exp (-θ * y) - Real.exp (-(lam * y / c)))| ≤
      (2 * (lam ^ 2 + c ^ 2) * lam ^ 3 * L / c ^ 3) * Real.exp (θ * L) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg hdiff_exp.1]
    calc APlus * Real.exp (θ * L) * (Real.exp (-θ * y) - Real.exp (-(lam * y / c)))
        ≤ (4 * (lam ^ 2 + c ^ 2) * α ^ 2) * Real.exp (θ * L) *
            (lam ^ 3 * L / (2 * c ^ 3 * α ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hAPlus_le (Real.exp_nonneg _))
            hdiff_exp.2 hdiff_exp.1 (by positivity)
      _ = (2 * (lam ^ 2 + c ^ 2) * lam ^ 3 * L / c ^ 3) * Real.exp (θ * L) := by
          field_simp [hc.ne', hα_sq.ne']; ring
  have ht2 : |AMinus * (Real.exp (-(lam * y / c) - θ * L) - Real.exp (-θ * (L - y)))| ≤
      (lam ^ 4 / (4 * c ^ 2)) * Real.exp (θ * L) := by
    have hθL_nn : 0 ≤ θ * L := mul_nonneg hθ_nn hL.le
    have hθLy_nn : 0 ≤ θ * (L - y) := mul_nonneg hθ_nn (sub_nonneg.mpr hyL)
    have hq_nn : 0 ≤ lam * y / c := div_nonneg (mul_pos hlam hy0).le hc.le
    have hAB : Real.exp (-(lam * y / c) - θ * L) ≤ Real.exp (θ * L) :=
      Real.exp_le_exp.mpr (by linarith)
    have hCB : Real.exp (-θ * (L - y)) ≤ Real.exp (θ * L) := by
      rw [neg_mul]; exact Real.exp_le_exp.mpr (by linarith)
    have hdiff_b : |Real.exp (-(lam * y / c) - θ * L) - Real.exp (-θ * (L - y))| ≤
        Real.exp (θ * L) := abs_sub_le_iff.mpr
      ⟨by linarith [Real.exp_pos (-θ * (L - y))],
       by linarith [Real.exp_pos (-(lam * y / c) - θ * L)]⟩
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hAMinus_le hdiff_b (abs_nonneg _) (by positivity)
  have hD_ge := stripFourierDenom_ge_four_sq_mul_exp (L := L) (c := c) (lam := lam) (α := α)
    hL hc hlam
  have hexp_ne : Real.exp (θ * L) ≠ 0 := (Real.exp_pos _).ne'
  rw [hN₃_id]
  calc |APlus * Real.exp (θ * L) * (Real.exp (-θ * y) - Real.exp (-(lam * y / c))) +
          AMinus * (Real.exp (-(lam * y / c) - θ * L) - Real.exp (-θ * (L - y)))| /
        stripFourierDenom L c lam α
      ≤ ((2 * (lam ^ 2 + c ^ 2) * lam ^ 3 * L / c ^ 3 + lam ^ 4 / (4 * c ^ 2)) *
          Real.exp (θ * L)) / (4 * c ^ 2 * α ^ 2 * Real.exp (θ * L)) := by
        gcongr; exact (abs_add_le _ _).trans (by linarith)
    _ = ((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) *
          (α ^ 2)⁻¹ := by
        field_simp [hc.ne', hα_sq.ne', hexp_ne]; ring
    _ = (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) /
          (1 - Real.exp (-(lam * y / c)))) * (α ^ 2)⁻¹ * (1 - Real.exp (-(lam * y / c))) := by
        field_simp [hqy_pos.ne']

/-- Uniform `O(1 / (1 + α²))` bound for `stripFourierU3Cont L c lam α y z` across all `α : ℝ`
(including `α = 0`) when `0 < c, lam` and `0 < y ≤ L`. -/
theorem norm_stripFourierU3Cont_le {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z α : ℝ) :
    ‖stripFourierU3Cont L c lam α y z‖ ≤
      max (2 * (((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) /
          (1 - Real.exp (-(lam * y / c)))))
        (2 * (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) /
          (1 - Real.exp (-(lam * y / c))))) * (1 + α ^ 2)⁻¹ := by
  have hL : 0 < L := hy0.trans_le hyL
  let qy : ℝ := 1 - Real.exp (-(lam * y / c))
  have hqy_pos : 0 < qy := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hlam hy0) hc))]
  let C₁ : ℝ := 2 * (((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) / qy)
  let C₂ : ℝ := 2 * (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) / qy)
  let M : ℝ := max C₁ C₂
  change ‖stripFourierU3Cont L c lam α y z‖ ≤ M * (1 + α ^ 2)⁻¹
  by_cases hα0 : α = 0
  · subst hα0
    have h0 : stripFourierU3Cont L c lam 0 y z =
        ((((2 * c + lam * (L - y)) / (lam * L + 2 * c) - Real.exp (-(lam * y / c))) / qy :
          ℝ) : ℂ) := by
      rw [stripFourierU3Cont_def, stripFourierU3_zero]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [show -(lam * y) / c = -(lam * y / c) by ring]
      dsimp only [qy]; push_cast; rfl
    have hu_nn : 0 ≤ (2 * c + lam * (L - y)) / (lam * L + 2 * c) :=
      div_nonneg (by nlinarith [sub_nonneg.mpr hyL]) (by positivity)
    have hu_le1 : (2 * c + lam * (L - y)) / (lam * L + 2 * c) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have he_nn : 0 ≤ Real.exp (-(lam * y / c)) := Real.exp_nonneg _
    have he_le1 : Real.exp (-(lam * y / c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hlam.le hy0.le) hc.le))
    have hnum_le1 : |(2 * c + lam * (L - y)) / (lam * L + 2 * c) -
        Real.exp (-(lam * y / c))| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hle_C1 : 1 / qy ≤ C₁ := by
      have hpos : 0 < (lam ^ 2 + 2 * c ^ 2) * L / (c * lam) := by positivity
      dsimp only [C₁]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hqy_pos.le
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hqy_pos]
    simpa [M] using (div_le_div_of_nonneg_right hnum_le1 hqy_pos.le).trans
      (hle_C1.trans (le_max_left C₁ C₂))
  by_cases hα1 : |α| ≤ 1
  · have hα_sq : α ^ 2 ≤ 1 := by nlinarith [sq_abs α, abs_nonneg α]
    have hinv : (1 : ℝ) ≤ 2 * (1 + α ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    calc ‖stripFourierU3Cont L c lam α y z‖
        ≤ (((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) / qy) * 1 := by
          simpa [qy] using norm_stripFourierU3Cont_le_small hL hc hlam hy0 hyL hα0 hα1
      _ ≤ (((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) / qy) * (2 * (1 + α ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = C₁ * (1 + α ^ 2)⁻¹ := by dsimp only [C₁]; ring
      _ ≤ M * (1 + α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity))
  · push Not at hα1
    have hα_sq : 1 < α ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
    calc ‖stripFourierU3Cont L c lam α y z‖
        ≤ (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) / qy) *
            (α ^ 2)⁻¹ := by
          simpa [qy] using norm_stripFourierU3Cont_le_large hL hc hlam hy0 hyL hα1
      _ ≤ (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) / qy) *
            (2 * (1 + α ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_sq_le_two_inv_one_add_sq hα_sq) (by positivity)
      _ = C₂ * (1 + α ^ 2)⁻¹ := by dsimp only [C₂]; ring
      _ ≤ M * (1 + α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))

/-- `L¹(ℝ)` integrability of `α ↦ stripFourierU3Cont L c lam α y z` (`\label{ustarift}`) for
`0 < y ≤ L`. -/
theorem integrable_stripFourierU3Cont_alpha {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Integrable (fun α : ℝ ↦ stripFourierU3Cont L c lam α y z) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  let qy : ℝ := 1 - Real.exp (-(lam * y / c))
  have hqy_pos : 0 < qy := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hlam hy0) hc))]
  let C₁ : ℝ := 2 * (((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) / qy)
  let C₂ : ℝ := 2 * (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) / qy)
  let M : ℝ := max C₁ C₂
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hm : AEStronglyMeasurable (fun α : ℝ ↦ stripFourierU3Cont L c lam α y z) volume :=
    (continuous_stripFourierU3Cont_alpha hL hc hlam ⟨hy0.le, hyL⟩ z).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul M).mono hm (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM_nn (inv_nonneg.mpr (by positivity)))]
  exact norm_stripFourierU3Cont_le hc hlam hy0 hyL z α

theorem integrable_cexp_mul_stripFourierU3Cont {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Integrable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hm : AEStronglyMeasurable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z) volume :=
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU3Cont_alpha hL hc hlam ⟨hy0.le, hyL⟩ z)).aestronglyMeasurable
  refine (integrable_stripFourierU3Cont_alpha hc hlam hy0 hyL z).mono hm
    (Eventually.of_forall fun α ↦ ?_)
  have hnorm_exp : ‖Complex.exp (-Complex.I * α * x)‖ = 1 := by
    have hre : (-Complex.I * (α : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, hnorm_exp, one_mul]

/-- Explicit `O(1 / (1 + α²))` asymptotic error bound (`\label{asym3}`, L557):
`‖ũ₃(α, y; z) - exp(-λy/c + iαz)‖ = O(1 / (1 + α²))`. -/
theorem norm_stripFourierU3_sub_singular_le {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z α : ℝ) :
    ‖stripFourierU3 L c lam α y z -
        Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z)‖ ≤
      max (2 * ((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2))
        (2 * ((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4))) *
        (1 + α ^ 2)⁻¹ := by
  have hL : 0 < L := hy0.trans_le hyL
  let qy : ℝ := 1 - Real.exp (-(lam * y / c))
  have hqy_pos : 0 < qy := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hlam hy0) hc))]
  have hdecomp : stripFourierU3 L c lam α y z -
      Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z) =
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z := by
    rw [stripFourierU3_eq_singular_add_cont hc hlam L α hy0 z]; ring
  have hnorm_q : ‖((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ)‖ = qy := by
    rw [Complex.norm_real, Real.norm_eq_abs, show -(lam * y) / c = -(lam * y / c) by ring,
      abs_of_pos hqy_pos]
  let A : ℝ := 2 * ((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2)
  let B : ℝ := 2 * ((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4))
  have hbound := norm_stripFourierU3Cont_le hc hlam hy0 hyL z α
  have hmax : max (2 * (((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2) /
      (1 - Real.exp (-(lam * y / c)))))
      (2 * (((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)) /
        (1 - Real.exp (-(lam * y / c))))) = max A B / qy := by
    rw [← mul_div_assoc, ← mul_div_assoc, max_div_div_right hqy_pos.le]
  rw [hdecomp, norm_mul, hnorm_q]
  calc qy * ‖stripFourierU3Cont L c lam α y z‖
      ≤ qy * (max A B / qy * (1 + α ^ 2)⁻¹) := by
        rw [← hmax]; exact mul_le_mul_of_nonneg_left hbound hqy_pos.le
    _ = max A B * (1 + α ^ 2)⁻¹ := by
        field_simp [hqy_pos.ne']

/-- Asymptotic convergence `ũ₃(α, y; z) - exp(-λy/c + iαz) → 0` as `|α| → ∞` (`\label{asym3}`,
L557). -/
theorem tendsto_stripFourierU3_sub_singular_cocompact {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
      stripFourierU3 L c lam α y z -
        Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z))
      (cocompact ℝ) (𝓝 0) := by
  let M : ℝ := max (2 * ((lam ^ 2 + 2 * c ^ 2) * L / (c * lam) + 2))
    (2 * ((lam ^ 2 + c ^ 2) * lam ^ 3 * L / (2 * c ^ 5) + lam ^ 4 / (16 * c ^ 4)))
  have hinv_zero : Tendsto (fun α : ℝ ↦ M * (1 + α ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
    have hnorm : Tendsto (fun α : ℝ ↦ ‖α‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have hsq : Tendsto (fun α : ℝ ↦ 1 + α ^ 2) (cocompact ℝ) atTop := by
      have hsq' : Tendsto (fun α : ℝ ↦ 1 + ‖α‖ ^ 2) (cocompact ℝ) atTop :=
        tendsto_const_nhds.add_atTop ((tendsto_pow_atTop two_ne_zero).comp hnorm)
      simpa only [Real.norm_eq_abs, sq_abs] using hsq'
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun α ↦ norm_stripFourierU3_sub_singular_le hc hlam hy0 hyL z α) hinv_zero

end StripFourierIntegrabilityBounds

/-! ### 2. `L¹` Measure Recovery and `\label{doubleintegral}` for `j = 1, 3, 3*` -/

section StripDensitiesL1

/-- Inverse Fourier integral density `u₁(x, y; z) = (2π)⁻¹ ∫ e^{-iαx} ũ₁(α, y; z) dα`
(`\label{smville}`, L552). -/
@[expose] noncomputable def stripLowerDensity1 (L c lam x y z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z).re

theorem stripLowerDensity1_def (L c lam x y z : ℝ) :
    stripLowerDensity1 L c lam x y z =
      (2 * Real.pi)⁻¹ *
        (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z).re := rfl

/-- Inverse Fourier integral density `u₃*(x, y; z) = (2π)⁻¹ ∫ e^{-iαx} ũ₃*(α, y; z) dα`
(`\label{ustarift}`, L575). -/
@[expose] noncomputable def stripLowerDensity3Cont (L c lam x y z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z).re

theorem stripLowerDensity3Cont_def (L c lam x y z : ℝ) :
    stripLowerDensity3Cont L c lam x y z =
      (2 * Real.pi)⁻¹ *
        (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z).re := rfl

theorem charFun_planarStripLowerExitMeasure (L c lam x y : ℝ) (j₀ : Fin 4) (t : ℝ) :
    charFun (planarStripLowerExitMeasure L c lam x y j₀) t =
      Complex.exp (Complex.I * t * x) * planarStripLowerCharFun L c lam (-t) y j₀ := by
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply_real, planarStripLowerExitMeasure_shift,
    integral_map (by fun_prop : Measurable (· + x)).aemeasurable hcont.aestronglyMeasurable,
    planarStripLowerCharFun_eq_integral_exitMeasure, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem charFun_planarStripLowerExitContMeasure (L c lam x y : ℝ) (t : ℝ) :
    charFun (planarStripLowerExitContMeasure L c lam x y) t =
      Complex.exp (Complex.I * t * x) * planarStripLowerContCharFun L c lam (-t) y := by
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply_real, planarStripLowerExitContMeasure_shift,
    integral_map (by fun_prop : Measurable (· + x)).aemeasurable hcont.aestronglyMeasurable,
    planarStripLowerContCharFun_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem integrable_charFun_planarStripLowerExitMeasure_one {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Integrable (charFun (planarStripLowerExitMeasure L c lam x y 1)) volume := by
  have heq : charFun (planarStripLowerExitMeasure L c lam x y 1) = fun t : ℝ ↦
      Complex.exp (Complex.I * t * x) * planarStripLowerCharFun L c lam (-t) y 1 :=
    funext (charFun_planarStripLowerExitMeasure L c lam x y 1)
  rw [heq]
  have heq' : (fun t : ℝ ↦
      Complex.exp (Complex.I * t * x) * planarStripLowerCharFun L c lam (-t) y 1) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU1 L c lam (-t) y 0 := by
    ext t
    have h1 := planarStripLowerCharFun_one_eq hL hc hlam (-t) 0 hy
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h1
    rw [h1]; congr 1; push_cast; ring
  rw [heq']
  exact (integrable_cexp_mul_stripFourierU1 hL hc hlam x hy 0).comp_neg

theorem integrable_charFun_planarStripLowerExitContMeasure {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Integrable (charFun (planarStripLowerExitContMeasure L c lam x y)) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have heq : charFun (planarStripLowerExitContMeasure L c lam x y) = fun t : ℝ ↦
      Complex.exp (Complex.I * t * x) * planarStripLowerContCharFun L c lam (-t) y :=
    funext (charFun_planarStripLowerExitContMeasure L c lam x y)
  rw [heq]
  have heq' : (fun t : ℝ ↦
      Complex.exp (Complex.I * t * x) * planarStripLowerContCharFun L c lam (-t) y) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU3Cont L c lam (-t) y 0 := by
    ext t
    have h1 := planarStripLowerContCharFun_eq hL hc hlam (-t) 0 hy0 hyL
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h1
    rw [h1]; congr 1; push_cast; ring
  rw [heq']
  exact (integrable_cexp_mul_stripFourierU3Cont hc hlam x hy0 hyL 0).comp_neg

theorem stripLowerDensity1_eq_charFunDensity {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    stripLowerDensity1 L c lam x y z =
      (planarStripLowerExitMeasure L c lam x y 1).charFunDensity z := by
  rw [stripLowerDensity1_def, Measure.charFunDensity_def]
  congr 2
  have hfun : (fun t : ℝ ↦ Complex.exp (-(t * z * Complex.I)) *
      charFun (planarStripLowerExitMeasure L c lam x y 1) t) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU1 L c lam (-t) y z := by
    ext t
    rw [charFun_planarStripLowerExitMeasure, ← planarStripLowerCharFun_one_eq hL hc hlam (-t) z hy]
    have hexp : Complex.exp (-(t * z * Complex.I)) * Complex.exp (Complex.I * t * x) =
        Complex.exp (-Complex.I * (-t : ℝ) * x) * Complex.exp (Complex.I * (-t : ℝ) * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc, hexp, mul_assoc]
  rw [hfun]
  exact (integral_neg_eq_self (fun α : ℝ ↦
    Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z) volume).symm

theorem stripLowerDensity3Cont_eq_charFunDensity {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    stripLowerDensity3Cont L c lam x y z =
      (planarStripLowerExitContMeasure L c lam x y).charFunDensity z := by
  have hL : 0 < L := hy0.trans_le hyL
  rw [stripLowerDensity3Cont_def, Measure.charFunDensity_def]
  congr 2
  have hfun : (fun t : ℝ ↦ Complex.exp (-(t * z * Complex.I)) *
      charFun (planarStripLowerExitContMeasure L c lam x y) t) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU3Cont L c lam (-t) y z := by
    ext t
    rw [charFun_planarStripLowerExitContMeasure,
      ← planarStripLowerContCharFun_eq hL hc hlam (-t) z hy0 hyL]
    have hexp : Complex.exp (-(t * z * Complex.I)) * Complex.exp (Complex.I * t * x) =
        Complex.exp (-Complex.I * (-t : ℝ) * x) * Complex.exp (Complex.I * (-t : ℝ) * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc, hexp, mul_assoc]
  rw [hfun]
  exact (integral_neg_eq_self (fun α : ℝ ↦
    Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z) volume).symm

theorem nonneg_stripLowerDensity1 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    0 ≤ stripLowerDensity1 L c lam x y z := by
  rw [stripLowerDensity1_eq_charFunDensity hL hc hlam x hy z]
  exact Measure.charFunDensity_nonneg z

theorem continuous_stripLowerDensity1 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Continuous (stripLowerDensity1 L c lam x y) := by
  have hfun : stripLowerDensity1 L c lam x y =
      (planarStripLowerExitMeasure L c lam x y 1).charFunDensity :=
    funext (stripLowerDensity1_eq_charFunDensity hL hc hlam x hy)
  rw [hfun]; exact Measure.continuous_charFunDensity

theorem nonneg_stripLowerDensity3Cont {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    0 ≤ stripLowerDensity3Cont L c lam x y z := by
  rw [stripLowerDensity3Cont_eq_charFunDensity hc hlam x hy0 hyL z]
  exact Measure.charFunDensity_nonneg z

theorem continuous_stripLowerDensity3Cont {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Continuous (stripLowerDensity3Cont L c lam x y) := by
  have hfun : stripLowerDensity3Cont L c lam x y =
      (planarStripLowerExitContMeasure L c lam x y).charFunDensity :=
    funext (stripLowerDensity3Cont_eq_charFunDensity hc hlam x hy0 hyL)
  rw [hfun]; exact Measure.continuous_charFunDensity

/-- Measure recovery (`\label{smville}` for `j = 1`):
`u₁(x, y; dz) = stripLowerDensity1(x, y; z) dz`. -/
theorem planarStripLowerExitMeasure_one_eq_withDensity {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerExitMeasure L c lam x y 1 =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stripLowerDensity1 L c lam x y z)) := by
  rw [Measure.eq_withDensity_charFunDensity
    (integrable_charFun_planarStripLowerExitMeasure_one hL hc hlam x hy)]
  congr 1; ext z
  rw [stripLowerDensity1_eq_charFunDensity hL hc hlam x hy z]

/-- Measure recovery (`\label{ustarift}`): `u₃*(x, y; dz) = stripLowerDensity3Cont(x, y; z) dz`. -/
theorem planarStripLowerExitContMeasure_eq_withDensity {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerExitContMeasure L c lam x y =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stripLowerDensity3Cont L c lam x y z)) := by
  rw [Measure.eq_withDensity_charFunDensity
    (integrable_charFun_planarStripLowerExitContMeasure hc hlam x hy0 hyL)]
  congr 1; ext z
  rw [stripLowerDensity3Cont_eq_charFunDensity hc hlam x hy0 hyL z]

theorem integrable_stripLowerDensity1 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Integrable (stripLowerDensity1 L c lam x y) volume := by
  refine ⟨(continuous_stripLowerDensity1 hL hc hlam x hy).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun z ↦ (‖stripLowerDensity1 L c lam x y z‖ₑ : ℝ≥0∞)) =
      fun z ↦ ENNReal.ofReal (stripLowerDensity1 L c lam x y z) := by
    ext z; exact Real.eNorm_of_nonneg (nonneg_stripLowerDensity1 hL hc hlam x hy z)
  rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← planarStripLowerExitMeasure_one_eq_withDensity hL hc hlam x hy]
  exact measure_lt_top _ _

theorem integrable_stripLowerDensity3Cont {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Integrable (stripLowerDensity3Cont L c lam x y) volume := by
  refine ⟨(continuous_stripLowerDensity3Cont hc hlam x hy0 hyL).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun z ↦ (‖stripLowerDensity3Cont L c lam x y z‖ₑ : ℝ≥0∞)) =
      fun z ↦ ENNReal.ofReal (stripLowerDensity3Cont L c lam x y z) := by
    ext z; exact Real.eNorm_of_nonneg (nonneg_stripLowerDensity3Cont hc hlam x hy0 hyL z)
  rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← planarStripLowerExitContMeasure_eq_withDensity hc hlam x hy0 hyL]
  exact measure_lt_top _ _

theorem planarStripLowerExitMeasure_one_real_apply_eq_integral {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (planarStripLowerExitMeasure L c lam x y 1).real B =
      ∫ z in B, stripLowerDensity1 L c lam x y z := by
  rw [measureReal_def, planarStripLowerExitMeasure_one_eq_withDensity hL hc hlam x hy,
    withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_stripLowerDensity1 hL hc hlam x hy).integrableOn
      (Eventually.of_forall fun z ↦ nonneg_stripLowerDensity1 hL hc hlam x hy z),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ nonneg_stripLowerDensity1 hL hc hlam x hy z)]

theorem planarStripLowerExitContMeasure_real_apply_eq_integral {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (planarStripLowerExitContMeasure L c lam x y).real B =
      ∫ z in B, stripLowerDensity3Cont L c lam x y z := by
  rw [measureReal_def, planarStripLowerExitContMeasure_eq_withDensity hc hlam x hy0 hyL,
    withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_stripLowerDensity3Cont hc hlam x hy0 hyL).integrableOn
      (Eventually.of_forall fun z ↦ nonneg_stripLowerDensity3Cont hc hlam x hy0 hyL z),
    ENNReal.toReal_ofReal
      (integral_nonneg fun z ↦ nonneg_stripLowerDensity3Cont hc hlam x hy0 hyL z)]

/-- Double-integral exit probability identity (`\label{doubleintegral}`, L625) for `j = 1`:
`p₁(x, y) = ∫_{-∞}^{∞} u₁(x, y; z) dz`. -/
theorem planarStripLowerProb_one_eq_integral_density {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 1 x y = ∫ z : ℝ, stripLowerDensity1 L c lam x y z := by
  rw [← planarStripLowerExitMeasure_univ,
    planarStripLowerExitMeasure_one_real_apply_eq_integral hL hc hlam x hy MeasurableSet.univ,
    setIntegral_univ]

/-- Continuous-component mass identity (`\label{doubleintegral}` for `u₃*`):
`u₃*(x, y; ℝ) = ∫_{-∞}^{∞} u₃*(x, y; z) dz`. -/
theorem planarStripLowerExitContMeasure_univ_eq_integral_density {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    (planarStripLowerExitContMeasure L c lam x y).real Set.univ =
      ∫ z : ℝ, stripLowerDensity3Cont L c lam x y z := by
  rw [planarStripLowerExitContMeasure_real_apply_eq_integral hc hlam x hy0 hyL MeasurableSet.univ,
    setIntegral_univ]

/-- Double-integral exit probability identity (`\label{doubleintegral}`, L625) for `j = 3`:
`p₃(x, y) = exp(-λy/c) + (1 - exp(-λy/c)) ∫_{-∞}^{∞} u₃*(x, y; z) dz`. -/
theorem planarStripLowerProb_three_eq_integral_density {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerProb L c lam 3 x y =
      Real.exp (-(lam * y) / c) +
        (1 - Real.exp (-(lam * y) / c)) * ∫ z : ℝ, stripLowerDensity3Cont L c lam x y z := by
  have h1m : 1 - Real.exp (-(lam * y) / c) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, Real.exp_eq_one_iff]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc).ne
  rw [← planarStripLowerExitContMeasure_univ_eq_integral_density hc hlam x hy0 hyL,
    planarStripLowerExitContMeasure_univ hc hlam x hy0 hyL, mul_div_cancel₀ _ h1m, add_sub_cancel]

/-- Transferred lower-boundary exit-point density law for any `IsPlanarOrthogonalProcess`
starting at `(x, y)` in upward direction `d₁`. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 1 c lam) (hL : 0 < L)
    (hy : y ∈ Set.Icc 0 L) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω ∈ B ∧
      Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = 0} =
      ∫ z in B, stripLowerDensity1 L c lam x y z :=
  (h.probReal_strip_lower_exit_mem_eq L hB).trans
    (planarStripLowerExitMeasure_one_real_apply_eq_integral hL h.2.1 h.2.2.1 x hy hB)

end StripDensitiesL1

/-! ### 3. Symmetry on `ℝ` and `w`-Integral Formulas (`\label{inegrep}`) for `u₁` and `u₃*` -/

section WaveSubstitutionAndL1Inversion

theorem integral_re_eq_two_mul_Ioi_of_conj_even {f : ℝ → ℂ} (hf : Integrable f volume)
    (heven : ∀ α : ℝ, f (-α) = star (f α)) :
    (2 * Real.pi)⁻¹ * (∫ α : ℝ, f α).re = Real.pi⁻¹ * ∫ α in Set.Ioi (0 : ℝ), (f α).re := by
  have hgre : Integrable (fun α : ℝ ↦ (f α).re) volume := Complex.reCLM.integrable_comp hf
  have hre_even : ∀ α : ℝ, (f (-α)).re = (f α).re := fun α ↦ by
    rw [heven α, Complex.star_def, Complex.conj_re]
  have hIio_eq : ∫ α in Set.Iic (0 : ℝ), (f α).re = ∫ α in Set.Ioi (0 : ℝ), (f α).re := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self _ volume, ← integral_indicator measurableSet_Ioi]
    congr 1; ext α
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, Left.neg_neg_iff]
    split_ifs with h
    · exact hre_even α
    · rfl
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hgre.integrableOn
    hgre.integrableOn
  rw [hIio_eq, ← two_mul] at hsplit
  rw [show (∫ α : ℝ, f α).re = Complex.reCLM (∫ α : ℝ, f α) from rfl,
    ← Complex.reCLM.integral_comp_comm hf]
  change (2 * Real.pi)⁻¹ * ∫ α : ℝ, (f α).re = _
  rw [← hsplit]; field_simp [Real.pi_ne_zero]

/-- Wave-number parameterization `α(w) = λ w / (c √(1 - w²))` inverse to
`w = α c / √(λ² + α² c²)` (`\label{inegrep}`, L576). -/
@[expose] def stripWaveInv (c lam w : ℝ) : ℝ :=
  lam * w / (c * Real.sqrt (1 - w ^ 2))

theorem stripWaveInv_def (c lam w : ℝ) :
    stripWaveInv c lam w = lam * w / (c * Real.sqrt (1 - w ^ 2)) := rfl

theorem hasDerivAt_stripWaveInv {c lam w : ℝ} (hc : 0 < c) (hw1 : w < 1) (hwm : -1 < w) :
    HasDerivAt (stripWaveInv c lam)
      (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) w := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * w) w := by
    convert (hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_pow 2 w) using 1; ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
      ((-2 * w) / (2 * Real.sqrt (1 - w ^ 2))) w := HasDerivAt.sqrt hinner h1w.ne'
  rw [show stripWaveInv c lam = fun t : ℝ ↦ lam * id t / (c * Real.sqrt (1 - t ^ 2)) from rfl]
  convert ((hasDerivAt_id w).const_mul lam).fun_div (hsqrt.const_mul c)
    (mul_ne_zero hc.ne' hsq.ne') using 1
  have hsq_sq : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt h1w.le
  field_simp [hc.ne', hsq.ne', h1w.ne']; rw [hsq_sq]; simp only [id_eq]; ring

theorem stripWaveInv_image_Ioo {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    stripWaveInv c lam '' Set.Ioo 0 1 = Set.Ioi 0 := by
  ext α; simp only [mem_image, mem_Ioo, mem_Ioi]; constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    exact div_pos (mul_pos hlam hw0) (mul_pos hc (Real.sqrt_pos.mpr (by nlinarith)))
  · intro hα
    let κ := Real.sqrt (lam ^ 2 + α ^ 2 * c ^ 2)
    have hκ : 0 < κ := Real.sqrt_pos.mpr (by positivity)
    have hκ_sq : κ ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := Real.sq_sqrt (by positivity)
    let w := α * c / κ
    have h1w : 1 - w ^ 2 = lam ^ 2 / κ ^ 2 := by
      dsimp only [w]; field_simp [hκ.ne']; linear_combination hκ_sq
    have hsqrt : Real.sqrt (1 - w ^ 2) = lam / κ := by
      rw [h1w, Real.sqrt_div (sq_nonneg lam), Real.sqrt_sq hlam.le, Real.sqrt_sq hκ.le]
    refine ⟨w, ⟨div_pos (mul_pos hα hc) hκ, ?_⟩, ?_⟩
    · rw [div_lt_one hκ]; nlinarith [sq_pos_of_pos hlam]
    · dsimp only [stripWaveInv, w]; rw [hsqrt]; field_simp [hκ.ne', hc.ne', hlam.ne']

theorem stripWaveInv_image_Ioo_prefix {c lam b : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    stripWaveInv c lam '' Set.Ioo 0 b = Set.Ioo 0 (stripWaveInv c lam b) := by
  have h1b : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hsq_b : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr h1b
  have hmono : ∀ ⦃w₁ w₂ : ℝ⦄, 0 ≤ w₁ → w₂ < 1 → w₁ < w₂ →
      stripWaveInv c lam w₁ < stripWaveInv c lam w₂ := by
    intro w₁ w₂ hw₁ hw₂ hlt
    have h1w₁ : 0 < 1 - w₁ ^ 2 := by nlinarith [hw₁, hw₂, hlt]
    have h1w₂ : 0 < 1 - w₂ ^ 2 := by nlinarith [hw₁, hw₂, hlt]
    have hsq₁ : 0 < Real.sqrt (1 - w₁ ^ 2) := Real.sqrt_pos.mpr h1w₁
    have hsq₂ : 0 < Real.sqrt (1 - w₂ ^ 2) := Real.sqrt_pos.mpr h1w₂
    dsimp only [stripWaveInv]
    rw [div_lt_div_iff₀ (mul_pos hc hsq₁) (mul_pos hc hsq₂)]
    have hsq_lt : (w₁ * Real.sqrt (1 - w₂ ^ 2)) ^ 2 < (w₂ * Real.sqrt (1 - w₁ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1w₂.le, Real.sq_sqrt h1w₁.le]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hlt), mul_self_nonneg w₁, mul_self_nonneg w₂]
    have hlt_prod : w₁ * Real.sqrt (1 - w₂ ^ 2) < w₂ * Real.sqrt (1 - w₁ ^ 2) := by
      by_contra hle; push Not at hle
      have h1 := mul_self_le_mul_self (mul_nonneg (by linarith) hsq₁.le) hle
      nlinarith
    calc lam * w₁ * (c * Real.sqrt (1 - w₂ ^ 2))
        = (lam * c) * (w₁ * Real.sqrt (1 - w₂ ^ 2)) := by ring
      _ < (lam * c) * (w₂ * Real.sqrt (1 - w₁ ^ 2)) :=
          mul_lt_mul_of_pos_left hlt_prod (mul_pos hlam hc)
      _ = lam * w₂ * (c * Real.sqrt (1 - w₁ ^ 2)) := by ring
  ext α; simp only [mem_image, mem_Ioo]; constructor
  · rintro ⟨w, ⟨hw0, hwb⟩, rfl⟩
    exact ⟨div_pos (mul_pos hlam hw0) (mul_pos hc (Real.sqrt_pos.mpr (by nlinarith [hb.2]))),
      hmono hw0.le hb.2 hwb⟩
  · rintro ⟨hα0, hαb⟩
    have himg : α ∈ stripWaveInv c lam '' Set.Ioo 0 1 := by
      rw [stripWaveInv_image_Ioo hc hlam]; exact hα0
    rcases himg with ⟨w, hw, rfl⟩
    refine ⟨w, ⟨hw.1, ?_⟩, rfl⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact hαb.false
    · exact hαb.not_ge (hmono hb.1.le hw.2 hgt).le

theorem tendsto_stripWaveInv_nhdsLT_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Tendsto (stripWaveInv c lam) (𝓝[<] 1) atTop := by
  have hnum : Tendsto (fun w : ℝ ↦ lam * w) (𝓝[<] 1) (𝓝 lam) := by
    have hcont : Continuous (fun w : ℝ ↦ lam * w) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun w : ℝ ↦ c * Real.sqrt (1 - w ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : c * Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by simp
      rw [← h0]
      exact ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_pow 2)))).continuousWithinAt).tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
      exact mul_pos hc (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2]))
  have hinv : Tendsto (fun w : ℝ ↦ (c * Real.sqrt (1 - w ^ 2))⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  refine (hnum.pos_mul_atTop hlam hinv).congr fun w ↦ ?_
  rw [stripWaveInv_def, div_eq_mul_inv]

theorem stripWaveInv_injOn {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Set.InjOn (stripWaveInv c lam) (Set.Ioo 0 1) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 : 0 < 1 - w₁ ^ 2 := by nlinarith [hw₁.1, hw₁.2]
  have h2 : 0 < 1 - w₂ ^ 2 := by nlinarith [hw₂.1, hw₂.2]
  dsimp only [stripWaveInv] at heq
  rw [div_eq_div_iff (mul_ne_zero hc.ne' (Real.sqrt_pos.mpr h1).ne')
    (mul_ne_zero hc.ne' (Real.sqrt_pos.mpr h2).ne')] at heq
  have hsq := congrArg (· ^ 2) heq
  simp only [mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le] at hsq
  have hdiff : (lam * c) ^ 2 * (w₁ ^ 2 - w₂ ^ 2) = 0 := by linarith
  have hw_sq : w₁ ^ 2 = w₂ ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by positivity))
  nlinarith [hw₁.1, hw₂.1]

theorem stripWaveInv_params {L c lam x z w : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    let α := stripWaveInv c lam w
    stripFourierFreq c lam α = lam / Real.sqrt (1 - w ^ 2) ∧
      stripFourierRate c lam α = lam / c * w ∧
      stripFourierCoeffPlus c lam α = lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 ∧
      stripFourierCoeffMinus c lam α = lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 ∧
      stripFourierDenom L c lam α = lam ^ 2 / (1 - w ^ 2) *
        ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
          (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) ∧
      Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z) =
        (Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) : ℂ) +
          (Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) : ℂ) * Complex.I := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  have hsq_sq : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt h1w.le
  let α := stripWaveInv c lam w
  have hα_pos : 0 < α := div_pos (mul_pos hlam hw.1) (mul_pos hc hsq)
  have hκ_eq : stripFourierFreq c lam α = lam / Real.sqrt (1 - w ^ 2) := by
    dsimp only [α]; rw [stripFourierFreq_def, stripWaveInv_def]
    rw [show lam ^ 2 + (lam * w / (c * Real.sqrt (1 - w ^ 2))) ^ 2 * c ^ 2 =
        (lam / Real.sqrt (1 - w ^ 2)) ^ 2 by field_simp [hc.ne', hsq.ne']; rw [hsq_sq]; ring]
    exact Real.sqrt_sq (div_pos hlam hsq).le
  have hθ_eq : stripFourierRate c lam α = lam / c * w := by
    rw [stripFourierRate_def, abs_of_pos hα_pos, hκ_eq]
    dsimp only [α]; rw [stripWaveInv_def]; field_simp [hc.ne', hlam.ne', hsq.ne']
  have hαc_eq : |α| * c = lam * w / Real.sqrt (1 - w ^ 2) := by
    rw [abs_of_pos hα_pos]; dsimp only [α]; rw [stripWaveInv_def]; field_simp [hc.ne', hsq.ne']
  have hAPlus_eq : stripFourierCoeffPlus c lam α = lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 := by
    rw [stripFourierCoeffPlus_def, hκ_eq, hαc_eq,
      show lam / Real.sqrt (1 - w ^ 2) + lam * w / Real.sqrt (1 - w ^ 2) =
        lam * (1 + w) / Real.sqrt (1 - w ^ 2) by ring, div_pow, mul_pow, hsq_sq]
    ring
  have hAMinus_eq : stripFourierCoeffMinus c lam α = lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 := by
    rw [stripFourierCoeffMinus_def, hκ_eq, hαc_eq,
      show lam / Real.sqrt (1 - w ^ 2) - lam * w / Real.sqrt (1 - w ^ 2) =
        lam * (1 - w) / Real.sqrt (1 - w ^ 2) by ring, div_pow, mul_pow, hsq_sq]
    ring
  have hD_eq : stripFourierDenom L c lam α =
      lam ^ 2 / (1 - w ^ 2) * ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) := by
    rw [stripFourierDenom_def, hAPlus_eq, hAMinus_eq, hθ_eq,
      show lam / c * w * L = lam * L / c * w by ring,
      show -(lam / c * w) * L = -(lam * L / c * w) by ring]; ring
  have hexp_eq : Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z) =
      (Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) : ℂ) +
        (Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) : ℂ) * Complex.I := by
    rw [← Complex.exp_add]
    have harg : -Complex.I * (α : ℂ) * (x : ℂ) + Complex.I * (α : ℂ) * (z : ℂ) =
        (((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2)) : ℝ) : ℂ) * Complex.I := by
      dsimp only [α, stripWaveInv]; push_cast; field_simp [hc.ne', hsq.ne']; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  exact ⟨hκ_eq, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq, hexp_eq⟩

theorem integral_Ioi_stripWaveInv_subst {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (f : ℝ → ℝ) :
    ∫ α in Set.Ioi (0 : ℝ), f α =
      ∫ w in Set.Ioo (0 : ℝ) 1,
        (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) * f (stripWaveInv c lam w) := by
  rw [← stripWaveInv_image_Ioo hc hlam,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hasDerivAt_stripWaveInv hc hw.2 (by linarith [hw.1])).hasDerivWithinAt)
      ((stripWaveInv_injOn hc hlam).mono (Set.Subset.refl _))]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  rw [smul_eq_mul, abs_of_pos (div_pos hlam (mul_pos (mul_pos hc h1w) hsq))]

theorem integral_Ioo_stripWaveInv_subst {c lam b : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ α in Set.Ioo (0 : ℝ) (stripWaveInv c lam b), f α =
      ∫ w in Set.Ioo (0 : ℝ) b,
        (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) * f (stripWaveInv c lam w) := by
  rw [← stripWaveInv_image_Ioo_prefix hc hlam hb,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hasDerivAt_stripWaveInv hc (hw.2.trans hb.2)
        (by linarith [hw.1])).hasDerivWithinAt)
      ((stripWaveInv_injOn hc hlam).mono (Set.Ioo_subset_Ioo_right hb.2.le))]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2.trans hb.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  rw [smul_eq_mul, abs_of_pos (div_pos hlam (mul_pos (mul_pos hc h1w) hsq))]

/-- Integral representation (`\label{inegrep}`, L578) for the density `u₁(x, y; z)` on
`0 < y < L`, with exact `1 / π` normalization matching `(2π)⁻¹ ∫_{-∞}^∞`. -/
theorem stripLowerDensity1_eq_w_integral {L c lam x y z : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Ioo 0 L) :
    stripLowerDensity1 L c lam x y z =
      Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) 1,
        (2 * lam / c) *
          (Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
            Real.sinh (lam * (L - y) / c * w) /
            ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) /
          Real.sqrt (1 - w ^ 2) := by
  have hcexp_even : ∀ α : ℝ,
      Complex.exp (-Complex.I * (-α : ℝ) * x) * stripFourierU1 L c lam (-α) y z =
        star (Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z) := by
    intro α
    rw [star_mul, ← stripFourierU1_neg, mul_comm]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  rw [stripLowerDensity1_def, integral_re_eq_two_mul_Ioi_of_conj_even
    (integrable_cexp_mul_stripFourierU1 hL hc hlam x (Set.Ioo_subset_Icc_self hy) z) hcexp_even]
  congr 1
  rw [integral_Ioi_stripWaveInv_subst hc hlam]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  obtain ⟨_, hθ_eq, _, _, hD_eq, hexp_eq⟩ := stripWaveInv_params (L := L) (x := x) (z := z)
    hc hlam hw
  let α := stripWaveInv c lam w
  have hα_ne : α ≠ 0 :=
    (div_pos (mul_pos hlam hw.1) (mul_pos hc hsq)).ne'
  have hprod : Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z =
      ((2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
          stripFourierDenom L c lam α : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z)) := by
    rw [stripFourierU1_of_ne_zero hα_ne]; ring
  have hre : (Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z).re =
      (2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
        stripFourierDenom L c lam α) *
        Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) := by
    rw [hprod, hexp_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, hθ_eq, hD_eq, show lam / c * w * (L - y) = lam * (L - y) / c * w by ring]
  field_simp [hc.ne', hlam.ne', h1w.ne', hsq.ne']

/-- Integral representation (`\label{inegrep}`, L586–590) for the continuous component density
`u₃*(x, y; z)` on `0 < y < L`, with exact `1 / π` normalization matching `(2π)⁻¹ ∫_{-∞}^∞`. -/
theorem stripLowerDensity3Cont_eq_w_integral {L c lam x y z : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Ioo 0 L) :
    stripLowerDensity3Cont L c lam x y z =
      Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) 1,
        (lam / (c * (1 - Real.exp (-(lam * y / c))))) *
          Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
          (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
            ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
            Real.exp (-(lam * y / c))) /
          ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) := by
  have hcexp_even : ∀ α : ℝ,
      Complex.exp (-Complex.I * (-α : ℝ) * x) * stripFourierU3Cont L c lam (-α) y z =
        star (Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z) := by
    intro α
    rw [star_mul, ← stripFourierU3Cont_neg, mul_comm]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  rw [stripLowerDensity3Cont_def, integral_re_eq_two_mul_Ioi_of_conj_even
    (integrable_cexp_mul_stripFourierU3Cont hc hlam x hy.1 hy.2.le z) hcexp_even]
  congr 1
  rw [integral_Ioi_stripWaveInv_subst hc hlam]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  obtain ⟨_, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq, hexp_eq⟩ :=
    stripWaveInv_params (L := L) (x := x) (z := z) hc hlam hw
  let α := stripWaveInv c lam w
  have hα_ne : α ≠ 0 := (div_pos (mul_pos hlam hw.1) (mul_pos hc hsq)).ne'
  have hprod : Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z =
      (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z)) *
        ((((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
          stripFourierDenom L c lam α - Real.exp (-(lam * y / c))) /
          (1 - Real.exp (-(lam * y / c))) : ℝ) : ℂ) := by
    rw [stripFourierU3Cont_def, stripFourierU3_of_ne_zero hα_ne,
      show -(lam * y) / c = -(lam * y / c) by ring]
    push_cast; ring
  have hre : (Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z).re =
      Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
        (((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
          stripFourierDenom L c lam α - Real.exp (-(lam * y / c))) /
          (1 - Real.exp (-(lam * y / c)))) := by
    rw [hprod, hexp_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq,
    show lam / c * w * (L - y) = lam * (L - y) / c * w by ring,
    show -(lam / c * w) * (L - y) = -(lam * (L - y) / c * w) by ring]
  have hfac : lam ^ 2 / (1 - w ^ 2) ≠ 0 := by positivity
  have hfrac : (lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
      lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
      (lam ^ 2 / (1 - w ^ 2) * ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) =
      ((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
      ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) := by
    rw [show lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
        lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w)) =
        lam ^ 2 / (1 - w ^ 2) * ((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
          (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) by ring]
    exact mul_div_mul_left _ _ hfac
  rw [hfrac]; field_simp [hc.ne', h1w.ne', hsq.ne']

end WaveSubstitutionAndL1Inversion

end Papers.arxiv_2605_05430

end
