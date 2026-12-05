module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs
public import Papers.arxiv_2610_02474.WorkPrimitives
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Mechanical-Work Decompositions and Integration-by-Parts Reductions

This module establishes regularity helpers, conjugate incompressibility, integration-by-parts
reductions for pressure and symmetric stress divergences, nonpositivity of internal solvent
dissipation, and surface/internal and normal--shear work decompositions for linearized
electroconvection in an Oldroyd-B electrolyte.

## Main declarations

* `Papers.«arxiv-2610.02474».conj_intervalIntegrable`,
  `Papers.«arxiv-2610.02474».starRingEnd_mul_self_re`,
  `Papers.«arxiv-2610.02474».intervalIntegrable_re_of_complex`,
  `Papers.«arxiv-2610.02474».differentiableAt_solventStressXY`,
  `Papers.«arxiv-2610.02474».intervalIntegrable_solventStressXY`,
  `Papers.«arxiv-2610.02474».intervalIntegrable_deriv_solventStressXY`,
  `Papers.«arxiv-2610.02474».differentiableAt_solventStressYY`,
  `Papers.«arxiv-2610.02474».intervalIntegrable_deriv_solventStressYY`,
  `Papers.«arxiv-2610.02474».differentiableAt_polymerStressComp`,
  `Papers.«arxiv-2610.02474».intervalIntegrable_deriv_polymerStressComp`:
  Regularity and integrability lemmas for stress components and their derivatives.
* `Papers.«arxiv-2610.02474».conj_incompressibility`,
  `Papers.«arxiv-2610.02474».pressureWork_eq_boundary`,
  `Papers.«arxiv-2610.02474».stressDivWork_eq_surf_sub_int`:
  Conjugate continuity and stress-divergence integration by parts.
* `Papers.«arxiv-2610.02474».solventWork_eq_surf_add_int`,
  `Papers.«arxiv-2610.02474».solventIntWork_nonpos`,
  `Papers.«arxiv-2610.02474».solventDeformTotal_eq_normal_add_shear`,
  `Papers.«arxiv-2610.02474».solventIntWork_eq_normal_add_shear`,
  `Papers.«arxiv-2610.02474».polymerWork_eq_surf_add_int`,
  `Papers.«arxiv-2610.02474».polymerIntWork_eq_normal_add_shear`:
  Surface/internal and normal/shear work decompositions.

## Source correspondence

Formalizes Sections 3.4.1 (`sec:work_balance`), 3.5.3
(`eq:k10_solvent_deformation`, `eq:k10_solvent_work_decomposition`), and Appendix B.1--B.3
(`app:work_derivation`) of `FLMguide.tex` (`arXiv:2610.02474v1`).

## Implementation notes

In `FLMguide.tex` (`eq:app_normal_shear_decomposition`), the intermediate expression writes
`-(D\hat u - ik\hat v)^*` where `-(D\hat u + ik\hat v)^* = -(D\hat u)^* + ik\hat v^*` is meant;
`polymerIntWork_eq_normal_add_shear` proves the left- and right-hand equality directly.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set
open scoped Interval

/-! ### 1. Regularity and Integrability Helpers -/

/-- Complex conjugation preserves interval integrability on `[a, b]`. -/
theorem conj_intervalIntegrable {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun y ↦ starRingEnd ℂ (f y)) volume a b :=
  intervalIntegrable_iff.2 (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.def')

/-- Real part of `starRingEnd ℂ z * z` equals `‖z‖ ^ 2`. -/
theorem starRingEnd_mul_self_re (z : ℂ) :
    (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Taking the real part preserves interval integrability on `[a, b]`. -/
theorem intervalIntegrable_re_of_complex {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun y ↦ (f y).re) volume a b :=
  intervalIntegrable_iff.2 (Complex.reCLM.integrable_comp hf.def')

/-- Differentiability of `solventStressXY` at `y ∈ [y₁, y₂]` from differentiability of
`deriv uHat` and `vHat`. -/
theorem differentiableAt_solventStressXY {y₁ y₂ β k : ℝ} {uHat vHat : ℝ → ℂ}
    (hdu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv uHat) y)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    DifferentiableAt ℝ (solventStressXY β k uHat vHat) y := by
  have hfn : solventStressXY β k uHat vHat =
      fun s ↦ (β : ℂ) * (deriv uHat s + Complex.I * (k : ℂ) * vHat s) := by
    ext s
    simp only [solventStressXY_apply, shearRate_apply]
  rw [hfn]
  exact ((hdu y hy).add ((hv y hy).const_mul _)).const_mul _

/-- Interval integrability of `solventStressXY` on `[y₁, y₂]`. -/
theorem intervalIntegrable_solventStressXY {y₁ y₂ β k : ℝ} {uHat vHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv uHat) y)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y) :
    IntervalIntegrable (solventStressXY β k uHat vHat) volume y₁ y₂ := by
  have hcont : ContinuousOn (solventStressXY β k uHat vHat) (Icc y₁ y₂) :=
    fun y hym ↦ (differentiableAt_solventStressXY hdu hv hym).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc hy

/-- Interval integrability of `deriv (solventStressXY β k uHat vHat)` on `[y₁, y₂]`. -/
theorem intervalIntegrable_deriv_solventStressXY {y₁ y₂ β k : ℝ} {uHat vHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv uHat) y)
    (hddu : IntervalIntegrable (deriv (deriv uHat)) volume y₁ y₂)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hdv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv vHat) y) :
    IntervalIntegrable (deriv (solventStressXY β k uHat vHat)) volume y₁ y₂ := by
  have hcont_dv : ContinuousOn (deriv vHat) (Icc y₁ y₂) :=
    fun y hym ↦ (hdv y hym).continuousAt.continuousWithinAt
  have hdv_int : IntervalIntegrable (deriv vHat) volume y₁ y₂ :=
    hcont_dv.intervalIntegrable_of_Icc hy
  have hbase : IntervalIntegrable
      (fun y ↦ (β : ℂ) * (deriv (deriv uHat) y + Complex.I * (k : ℂ) * deriv vHat y))
      volume y₁ y₂ :=
    (hddu.add (hdv_int.const_mul _)).const_mul _
  refine hbase.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy_mem
  have hy_icc : y ∈ Icc y₁ y₂ := Ioc_subset_Icc_self (uIoc_of_le hy ▸ hy_mem)
  have hfn : solventStressXY β k uHat vHat =
      fun s ↦ (β : ℂ) * (deriv uHat s + Complex.I * (k : ℂ) * vHat s) := by
    ext s
    simp only [solventStressXY_apply, shearRate_apply]
  have hd : HasDerivAt (solventStressXY β k uHat vHat)
      ((β : ℂ) * (deriv (deriv uHat) y + Complex.I * (k : ℂ) * deriv vHat y)) y := by
    rw [hfn]
    exact (((hdu y hy_icc).hasDerivAt).add
      (((hv y hy_icc).hasDerivAt).const_mul _)).const_mul _
  exact hd.deriv.symm

/-- Differentiability of `solventStressYY` at `y ∈ [y₁, y₂]` from differentiability of
`deriv vHat`. -/
theorem differentiableAt_solventStressYY {y₁ y₂ β : ℝ} {vHat : ℝ → ℂ}
    (hdv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv vHat) y)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    DifferentiableAt ℝ (solventStressYY β vHat) y := by
  have hfn : solventStressYY β vHat = fun s ↦ 2 * (β : ℂ) * deriv vHat s := by
    ext s
    simp only [solventStressYY_apply]
  rw [hfn]
  exact (hdv y hy).const_mul _

/-- Interval integrability of `deriv (solventStressYY β vHat)` on `[y₁, y₂]`. -/
theorem intervalIntegrable_deriv_solventStressYY {y₁ y₂ β : ℝ} {vHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv vHat) y)
    (hddv : IntervalIntegrable (deriv (deriv vHat)) volume y₁ y₂) :
    IntervalIntegrable (deriv (solventStressYY β vHat)) volume y₁ y₂ := by
  have hbase : IntervalIntegrable (fun y ↦ 2 * (β : ℂ) * deriv (deriv vHat) y) volume y₁ y₂ :=
    hddv.const_mul _
  refine hbase.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy_mem
  have hy_icc : y ∈ Icc y₁ y₂ := Ioc_subset_Icc_self (uIoc_of_le hy ▸ hy_mem)
  have hfn : solventStressYY β vHat = fun s ↦ 2 * (β : ℂ) * deriv vHat s := by
    ext s
    simp only [solventStressYY_apply]
  have hd : HasDerivAt (solventStressYY β vHat) (2 * (β : ℂ) * deriv (deriv vHat) y) y := by
    rw [hfn]
    exact ((hdv y hy_icc).hasDerivAt).const_mul _
  exact hd.deriv.symm

/-- Differentiability of `fun s ↦ polymerStressComp β Wi (f s)` at `y ∈ [y₁, y₂]`. -/
theorem differentiableAt_polymerStressComp {y₁ y₂ β Wi : ℝ} {f : ℝ → ℂ}
    (hf : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ f y) {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    DifferentiableAt ℝ (fun s ↦ polymerStressComp β Wi (f s)) y := by
  have hfn : (fun s ↦ polymerStressComp β Wi (f s)) =
      fun s ↦ (((1 - β) / Wi : ℝ) : ℂ) * f s := by
    ext s
    simp only [polymerStressComp_apply]
  rw [hfn]
  exact (hf y hy).const_mul _

/-- Interval integrability of `deriv (fun s ↦ polymerStressComp β Wi (f s))` on `[y₁, y₂]`. -/
theorem intervalIntegrable_deriv_polymerStressComp {y₁ y₂ β Wi : ℝ} {f : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hf : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ f y)
    (hf' : IntervalIntegrable (deriv f) volume y₁ y₂) :
    IntervalIntegrable (deriv (fun s ↦ polymerStressComp β Wi (f s))) volume y₁ y₂ := by
  have hbase : IntervalIntegrable
      (fun y ↦ (((1 - β) / Wi : ℝ) : ℂ) * deriv f y) volume y₁ y₂ :=
    hf'.const_mul _
  refine hbase.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy_mem
  have hy_icc : y ∈ Icc y₁ y₂ := Ioc_subset_Icc_self (uIoc_of_le hy ▸ hy_mem)
  have hfn : (fun s ↦ polymerStressComp β Wi (f s)) =
      fun s ↦ (((1 - β) / Wi : ℝ) : ℂ) * f s := by
    ext s
    simp only [polymerStressComp_apply]
  have hd : HasDerivAt (fun s ↦ polymerStressComp β Wi (f s))
      ((((1 - β) / Wi : ℝ) : ℂ) * deriv f y) y := by
    rw [hfn]
    exact ((hf y hy_icc).hasDerivAt).const_mul _
  exact hd.deriv.symm

/-! ### 2. Conjugate Incompressibility and Integration-by-Parts Reductions -/

/-- Conjugate incompressibility identity $D\hat v^* = ik\hat u^*$ (`eq:app_incompressibility`,
`eq:app_incompressibility_identities`). -/
theorem conj_incompressibility {y₁ y₂ k : ℝ} {uHat vHat : ℝ → ℂ}
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    deriv (fun s ↦ starRingEnd ℂ (vHat s)) y =
      Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) := by
  have h0 : Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0 :=
    (isDivergenceFreeModeOn_iff y₁ y₂ k uHat vHat).mp hdiv y hy
  have hdv : deriv vHat y = -(Complex.I * (k : ℂ) * uHat y) := eq_neg_of_add_eq_zero_right h0
  change deriv (fun s ↦ star (vHat s)) y = _
  rw [deriv.star, hdv]
  change starRingEnd ℂ (-(Complex.I * (k : ℂ) * uHat y)) = _
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Pressure-work boundary reduction $W_{\mathrm{pr}} = -\mathrm{Re}[\hat v^* \hat p]_{y_1}^{y_2}$
(`eq:pressure_work`, `eq:app_pressure_work`). -/
theorem pressureWork_eq_boundary {y₁ y₂ k : ℝ} {uHat vHat pHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hv' : IntervalIntegrable (deriv vHat) volume y₁ y₂)
    (hp : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ pHat y)
    (hp' : IntervalIntegrable (deriv pHat) volume y₁ y₂) :
    pressureWork y₁ y₂ k uHat vHat pHat =
      -((starRingEnd ℂ (vHat y₂) * pHat y₂).re -
        (starRingEnd ℂ (vHat y₁) * pHat y₁).re) := by
  have hu_conj_deriv : ∀ y ∈ [[y₁, y₂]],
      HasDerivAt (fun s ↦ starRingEnd ℂ (vHat s)) (starRingEnd ℂ (deriv vHat y)) y := by
    intro y hym
    have hy_icc : y ∈ Icc y₁ y₂ := uIcc_of_le hy ▸ hym
    exact (hv y hy_icc).hasDerivAt.star
  have hp_deriv : ∀ y ∈ [[y₁, y₂]], HasDerivAt pHat (deriv pHat y) y := by
    intro y hym
    have hy_icc : y ∈ Icc y₁ y₂ := uIcc_of_le hy ▸ hym
    exact (hp y hy_icc).hasDerivAt
  have hv_conj_int : IntervalIntegrable (fun y ↦ starRingEnd ℂ (deriv vHat y)) volume y₁ y₂ :=
    conj_intervalIntegrable hv'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu_conj_deriv hp_deriv hv_conj_int hp'
  have hp_cont : ContinuousOn pHat [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact fun y hym ↦ (hp y hym).continuousAt.continuousWithinAt
  have hv_conj_cont : ContinuousOn (fun y ↦ starRingEnd ℂ (vHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact fun y hym ↦ ((hv y hym).hasDerivAt.star.continuousAt).continuousWithinAt
  have h1_int : IntervalIntegrable
      (fun y ↦ Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y) volume y₁ y₂ := by
    refine (hv_conj_int.mul_continuousOn hp_cont).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hym
    have hy_icc : y ∈ Icc y₁ y₂ := Ioc_subset_Icc_self (uIoc_of_le hy ▸ hym)
    have hconj := conj_incompressibility hdiv hy_icc
    have hderiv_v : deriv (fun s ↦ starRingEnd ℂ (vHat s)) y = starRingEnd ℂ (deriv vHat y) := by
      change deriv (fun s ↦ star (vHat s)) y = _
      rw [deriv.star]
      rfl
    rw [← hderiv_v, hconj]
  have h2_int : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (vHat y) * deriv pHat y) volume y₁ y₂ :=
    hp'.continuousOn_mul hv_conj_cont
  have hcongr_ibp :
      ∫ y in y₁..y₂, starRingEnd ℂ (deriv vHat y) * pHat y =
      ∫ y in y₁..y₂, Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y := by
    refine intervalIntegral.integral_congr fun y hym ↦ ?_
    have hy_icc : y ∈ Icc y₁ y₂ := uIcc_of_le hy ▸ hym
    have hconj := conj_incompressibility hdiv hy_icc
    have hderiv_v : deriv (fun s ↦ starRingEnd ℂ (vHat s)) y = starRingEnd ℂ (deriv vHat y) := by
      change deriv (fun s ↦ star (vHat s)) y = _
      rw [deriv.star]
      rfl
    rw [← hderiv_v, hconj]
  have hsum_c :
      ∫ y in y₁..y₂, (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
        starRingEnd ℂ (vHat y) * deriv pHat y) =
      starRingEnd ℂ (vHat y₂) * pHat y₂ - starRingEnd ℂ (vHat y₁) * pHat y₁ := by
    rw [intervalIntegral.integral_add h1_int h2_int, hibp, hcongr_ibp]
    ring
  have hre_comm :
      ∫ y in y₁..y₂, (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
        starRingEnd ℂ (vHat y) * deriv pHat y).re =
      (∫ y in y₁..y₂, (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
        starRingEnd ℂ (vHat y) * deriv pHat y)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (h1_int.add h2_int)
  rw [pressureWork_apply, hre_comm, hsum_c, Complex.sub_re]

/-- General integration-by-parts identity for any symmetric stress tensor
(`eq:app_stress_integration`). -/
theorem stressDivWork_eq_surf_sub_int {y₁ y₂ k : ℝ}
    {uHat vHat tauXX tauXY tauYY : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ uHat y)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hu' : IntervalIntegrable (deriv uHat) volume y₁ y₂)
    (hv' : IntervalIntegrable (deriv vHat) volume y₁ y₂)
    (htauXX : IntervalIntegrable tauXX volume y₁ y₂)
    (htauXY : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ tauXY y)
    (htauYY : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ tauYY y)
    (htauXY' : IntervalIntegrable (deriv tauXY) volume y₁ y₂)
    (htauYY' : IntervalIntegrable (deriv tauYY) volume y₁ y₂) :
    stressDivWork y₁ y₂ k uHat vHat tauXX tauXY tauYY =
      ((starRingEnd ℂ (uHat y₂) * tauXY y₂ +
          starRingEnd ℂ (vHat y₂) * tauYY y₂).re -
        (starRingEnd ℂ (uHat y₁) * tauXY y₁ +
          starRingEnd ℂ (vHat y₁) * tauYY y₁).re) -
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y +
          starRingEnd ℂ (deriv uHat y) * tauXY y +
          starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y +
          starRingEnd ℂ (deriv vHat y) * tauYY y).re := by
  have hu_conj_d : ∀ y ∈ [[y₁, y₂]],
      HasDerivAt (fun s ↦ starRingEnd ℂ (uHat s)) (starRingEnd ℂ (deriv uHat y)) y := by
    intro y hym
    exact (hu y (uIcc_of_le hy ▸ hym)).hasDerivAt.star
  have hv_conj_d : ∀ y ∈ [[y₁, y₂]],
      HasDerivAt (fun s ↦ starRingEnd ℂ (vHat s)) (starRingEnd ℂ (deriv vHat y)) y := by
    intro y hym
    exact (hv y (uIcc_of_le hy ▸ hym)).hasDerivAt.star
  have htauXY_d : ∀ y ∈ [[y₁, y₂]], HasDerivAt tauXY (deriv tauXY y) y := by
    intro y hym
    exact (htauXY y (uIcc_of_le hy ▸ hym)).hasDerivAt
  have htauYY_d : ∀ y ∈ [[y₁, y₂]], HasDerivAt tauYY (deriv tauYY y) y := by
    intro y hym
    exact (htauYY y (uIcc_of_le hy ▸ hym)).hasDerivAt
  have hu_conj' := conj_intervalIntegrable hu'
  have hv_conj' := conj_intervalIntegrable hv'
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu_conj_d htauXY_d hu_conj' htauXY'
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hv_conj_d htauYY_d hv_conj' htauYY'
  have hu_conj_cont : ContinuousOn (fun y ↦ starRingEnd ℂ (uHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact fun y hym ↦ ((hu y hym).hasDerivAt.star.continuousAt).continuousWithinAt
  have hv_conj_cont : ContinuousOn (fun y ↦ starRingEnd ℂ (vHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact fun y hym ↦ ((hv y hym).hasDerivAt.star.continuousAt).continuousWithinAt
  have htauXY_cont : ContinuousOn tauXY [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact fun y hym ↦ (htauXY y hym).continuousAt.continuousWithinAt
  have htauYY_cont : ContinuousOn tauYY [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact fun y hym ↦ (htauYY y hym).continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y)) volume y₁ y₂ :=
    (htauXX.const_mul (Complex.I * (k : ℂ))).continuousOn_mul hu_conj_cont
  have h2 : IntervalIntegrable (fun y ↦ starRingEnd ℂ (uHat y) * deriv tauXY y) volume y₁ y₂ :=
    htauXY'.continuousOn_mul hu_conj_cont
  have h3 : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y)) volume y₁ y₂ :=
    (htauXY_cont.const_mul (Complex.I * (k : ℂ))).intervalIntegrable.continuousOn_mul
      hv_conj_cont
  have h4 : IntervalIntegrable (fun y ↦ starRingEnd ℂ (vHat y) * deriv tauYY y) volume y₁ y₂ :=
    htauYY'.continuousOn_mul hv_conj_cont
  have h5 : IntervalIntegrable (fun y ↦ starRingEnd ℂ (deriv uHat y) * tauXY y) volume y₁ y₂ :=
    hu_conj'.mul_continuousOn htauXY_cont
  have h6 : IntervalIntegrable (fun y ↦ starRingEnd ℂ (deriv vHat y) * tauYY y) volume y₁ y₂ :=
    hv_conj'.mul_continuousOn htauYY_cont
  have h7 : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y) volume y₁ y₂ := by
    have hcongr :
        (fun y ↦ starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y) =
        (fun y ↦ -(starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y))) := by
      ext y
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hcongr]
    exact h1.neg
  have h8 : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y) volume y₁ y₂ := by
    have hcongr :
        (fun y ↦ starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y) =
        (fun y ↦ -(starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y))) := by
      ext y
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hcongr]
    exact h3.neg
  have hlhs_int : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
        starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y))
      volume y₁ y₂ := by
    have heq :
        (fun y ↦ starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
          starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)) =
        (fun y ↦ starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y) +
          starRingEnd ℂ (uHat y) * deriv tauXY y +
          (starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y) +
            starRingEnd ℂ (vHat y) * deriv tauYY y)) := by
      ext y
      ring
    rw [heq]
    exact (h1.add h2).add (h3.add h4)
  have hrhs_int : IntervalIntegrable
      (fun y ↦ starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y +
        starRingEnd ℂ (deriv uHat y) * tauXY y +
        starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y +
        starRingEnd ℂ (deriv vHat y) * tauYY y) volume y₁ y₂ :=
    ((h7.add h5).add h8).add h6
  have hcomb_c :
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
          starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)) =
      (starRingEnd ℂ (uHat y₂) * tauXY y₂ + starRingEnd ℂ (vHat y₂) * tauYY y₂) -
        (starRingEnd ℂ (uHat y₁) * tauXY y₁ + starRingEnd ℂ (vHat y₁) * tauYY y₁) -
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y +
          starRingEnd ℂ (deriv uHat y) * tauXY y +
          starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y +
          starRingEnd ℂ (deriv vHat y) * tauYY y) := by
    have hlhs_split :
        ∫ y in y₁..y₂,
          (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
            starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)) =
        (∫ y in y₁..y₂, starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y)) +
          (∫ y in y₁..y₂, starRingEnd ℂ (uHat y) * deriv tauXY y) +
          ((∫ y in y₁..y₂, starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y)) +
            (∫ y in y₁..y₂, starRingEnd ℂ (vHat y) * deriv tauYY y)) := by
      have heq :
          (fun y ↦ starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
            starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)) =
          (fun y ↦ (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y) +
              starRingEnd ℂ (uHat y) * deriv tauXY y) +
            (starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y) +
              starRingEnd ℂ (vHat y) * deriv tauYY y)) := by
        ext y
        ring
      rw [heq, intervalIntegral.integral_add (h1.add h2) (h3.add h4),
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_add h3 h4]
    have hrhs_split :
        ∫ y in y₁..y₂,
          (starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y +
            starRingEnd ℂ (deriv uHat y) * tauXY y +
            starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y +
            starRingEnd ℂ (deriv vHat y) * tauYY y) =
        (-(∫ y in y₁..y₂, starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y)) +
          ∫ y in y₁..y₂, starRingEnd ℂ (deriv uHat y) * tauXY y) +
          (-(∫ y in y₁..y₂, starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y))) +
          ∫ y in y₁..y₂, starRingEnd ℂ (deriv vHat y) * tauYY y := by
      rw [intervalIntegral.integral_add ((h7.add h5).add h8) h6,
        intervalIntegral.integral_add (h7.add h5) h8,
        intervalIntegral.integral_add h7 h5]
      have h7_eq :
          ∫ y in y₁..y₂, starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y =
          -(∫ y in y₁..y₂, starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y)) := by
        rw [← intervalIntegral.integral_neg]
        congr 1
        ext y
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      have h8_eq :
          ∫ y in y₁..y₂, starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y =
          -(∫ y in y₁..y₂, starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y)) := by
        rw [← intervalIntegral.integral_neg]
        congr 1
        ext y
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h7_eq, h8_eq]
    rw [hlhs_split, hrhs_split, hibp1, hibp2]
    ring
  have hre_lhs :
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
          starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)).re =
      (∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
          starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y))).re :=
    Complex.reCLM.intervalIntegral_comp_comm hlhs_int
  have hre_rhs :
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y +
          starRingEnd ℂ (deriv uHat y) * tauXY y +
          starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y +
          starRingEnd ℂ (deriv vHat y) * tauYY y).re =
      (∫ y in y₁..y₂,
        (starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * tauXX y +
          starRingEnd ℂ (deriv uHat y) * tauXY y +
          starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * tauXY y +
          starRingEnd ℂ (deriv vHat y) * tauYY y)).re :=
    Complex.reCLM.intervalIntegral_comp_comm hrhs_int
  rw [stressDivWork_apply, hre_lhs, hre_rhs, hcomb_c]
  simp only [Complex.sub_re]

/-! ### 3. Solvent and Polymeric Work Decompositions -/

/-- Decomposition of total solvent work into surface traction work and internal dissipation
(`eq:solvent_work`, `eq:app_solvent_internal_components`, `eq:app_solvent_surface`). -/
theorem solventWork_eq_surf_add_int {y₁ y₂ β k : ℝ} {uHat vHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ uHat y)
    (hdu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv uHat) y)
    (hddu : IntervalIntegrable (deriv (deriv uHat)) volume y₁ y₂)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hdv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv vHat) y)
    (hddv : IntervalIntegrable (deriv (deriv vHat)) volume y₁ y₂) :
    solventWork y₁ y₂ β k uHat vHat =
      solventSurfWork y₁ y₂ β k uHat vHat +
        solventIntWork y₁ y₂ β k uHat vHat := by
  have hdu_cont : ContinuousOn (deriv uHat) (Icc y₁ y₂) :=
    fun y hym ↦ (hdu y hym).continuousAt.continuousWithinAt
  have hdv_cont : ContinuousOn (deriv vHat) (Icc y₁ y₂) :=
    fun y hym ↦ (hdv y hym).continuousAt.continuousWithinAt
  have hu' : IntervalIntegrable (deriv uHat) volume y₁ y₂ := hdu_cont.intervalIntegrable_of_Icc hy
  have hv' : IntervalIntegrable (deriv vHat) volume y₁ y₂ := hdv_cont.intervalIntegrable_of_Icc hy
  have hu_cont : ContinuousOn uHat (Icc y₁ y₂) :=
    fun y hym ↦ (hu y hym).continuousAt.continuousWithinAt
  have htauXX : IntervalIntegrable (solventStressXX β k uHat) volume y₁ y₂ := by
    have hfn : solventStressXX β k uHat =
        fun y ↦ 2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat y) := by
      ext y
      simp only [solventStressXX_apply]
    rw [hfn]
    exact ((hu_cont.intervalIntegrable_of_Icc hy).const_mul _).const_mul _
  have htauXY : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (solventStressXY β k uHat vHat) y :=
    fun _ hym ↦ differentiableAt_solventStressXY hdu hv hym
  have htauYY : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (solventStressYY β vHat) y :=
    fun _ hym ↦ differentiableAt_solventStressYY hdv hym
  have htauXY' := intervalIntegrable_deriv_solventStressXY (β := β) (k := k) hy hdu hddu hv hdv
  have htauYY' := intervalIntegrable_deriv_solventStressYY (β := β) hy hdv hddv
  have hdiv := stressDivWork_eq_surf_sub_int (k := k)
    hy hu hv hu' hv' htauXX htauXY htauYY htauXY' htauYY'
  have hwork_eq : solventWork y₁ y₂ β k uHat vHat =
      stressDivWork y₁ y₂ k uHat vHat
        (solventStressXX β k uHat) (solventStressXY β k uHat vHat) (solventStressYY β vHat) := by
    rw [solventWork_apply, stressDivWork_apply]
  rw [hwork_eq, hdiv, ← solventSurfWork_apply, sub_eq_add_neg]
  congr 1
  rw [solventIntWork_apply, solventDeformTotal_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  congr 1
  ext y
  simp only [solventStressXX_apply, solventStressXY_apply, solventStressYY_apply]
  have halg :
      starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) *
          (2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat y)) +
        starRingEnd ℂ (deriv uHat y) * ((β : ℂ) * shearRate k uHat vHat y) +
        starRingEnd ℂ (Complex.I * (k : ℂ) * vHat y) * ((β : ℂ) * shearRate k uHat vHat y) +
        starRingEnd ℂ (deriv vHat y) * (2 * (β : ℂ) * deriv vHat y) =
      (β : ℂ) *
        (2 * (starRingEnd ℂ (Complex.I * (k : ℂ) * uHat y) * (Complex.I * (k : ℂ) * uHat y)) +
          2 * (starRingEnd ℂ (deriv vHat y) * deriv vHat y) +
          starRingEnd ℂ (shearRate k uHat vHat y) * shearRate k uHat vHat y) := by
    simp only [shearRate_apply, map_add]
    ring
  rw [halg, Complex.re_ofReal_mul]
  have hre2 : ∀ z : ℂ, (2 * (starRingEnd ℂ z * z)).re = 2 * ‖z‖ ^ 2 := fun z ↦ by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul, starRingEnd_mul_self_re]
  rw [Complex.add_re, Complex.add_re, hre2, hre2, starRingEnd_mul_self_re]
  ring

/-- Nonpositivity of internal solvent dissipation $W_{\mathrm{sol}}^{\mathrm{int}} \le 0$ for
`y₁ ≤ y₂` and `0 ≤ β`. -/
theorem solventIntWork_nonpos {y₁ y₂ β : ℝ} (hy : y₁ ≤ y₂) (hβ : 0 ≤ β)
    (k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventIntWork y₁ y₂ β k uHat vHat ≤ 0 := by
  rw [solventIntWork_apply]
  have hdef := solventDeformTotal_nonneg hy k uHat vHat
  nlinarith

/-- Decomposition of the total solvent deformation measure into normal and shear parts under
incompressibility (`eq:k10_solvent_deformation`). -/
theorem solventDeformTotal_eq_normal_add_shear {y₁ y₂ k : ℝ} {uHat vHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hu : ContinuousOn uHat (Icc y₁ y₂))
    (hdu : ContinuousOn (deriv uHat) (Icc y₁ y₂))
    (hv : ContinuousOn vHat (Icc y₁ y₂)) :
    solventDeformTotal y₁ y₂ k uHat vHat =
      solventDeformNormal y₁ y₂ k uHat + solventDeformShear y₁ y₂ k uHat vHat := by
  have hN_cont : ContinuousOn (fun y ↦ 2 * ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2) (Icc y₁ y₂) :=
    continuous_const.continuousOn.mul ((continuousOn_const.mul hu).norm.pow 2)
  have hS_cont :
      ContinuousOn (fun y ↦ (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2) (Icc y₁ y₂) := by
    have hsr : ContinuousOn (shearRate k uHat vHat) (Icc y₁ y₂) := by
      have hfn : shearRate k uHat vHat = fun y ↦ deriv uHat y + Complex.I * (k : ℂ) * vHat y := by
        ext y
        simp only [shearRate_apply]
      rw [hfn]
      exact hdu.add (continuousOn_const.mul hv)
    exact continuous_const.continuousOn.mul (hsr.norm.pow 2)
  have hN_int :
      IntervalIntegrable (fun y ↦ 2 * ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2) volume y₁ y₂ :=
    hN_cont.intervalIntegrable_of_Icc hy
  have hS_int :
      IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2) volume y₁ y₂ :=
    hS_cont.intervalIntegrable_of_Icc hy
  rw [solventDeformTotal_apply, solventDeformNormal_apply, solventDeformShear_apply,
    ← intervalIntegral.integral_add hN_int hS_int]
  refine intervalIntegral.integral_congr fun y hym ↦ ?_
  have hy_icc : y ∈ Icc y₁ y₂ := uIcc_of_le hy ▸ hym
  have h0 : Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0 :=
    (isDivergenceFreeModeOn_iff y₁ y₂ k uHat vHat).mp hdiv y hy_icc
  have hdv : deriv vHat y = -(Complex.I * (k : ℂ) * uHat y) := eq_neg_of_add_eq_zero_right h0
  rw [hdv, norm_neg]
  ring

/-- Normal--shear decomposition of internal solvent work under incompressibility
(`eq:k10_solvent_work_decomposition`). -/
theorem solventIntWork_eq_normal_add_shear {y₁ y₂ β k : ℝ} {uHat vHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hu : ContinuousOn uHat (Icc y₁ y₂))
    (hdu : ContinuousOn (deriv uHat) (Icc y₁ y₂))
    (hv : ContinuousOn vHat (Icc y₁ y₂)) :
    solventIntWork y₁ y₂ β k uHat vHat =
      solventIntWorkNormal y₁ y₂ β k uHat +
        solventIntWorkShear y₁ y₂ β k uHat vHat := by
  rw [solventIntWork_apply, solventDeformTotal_eq_normal_add_shear hy hdiv hu hdu hv,
    mul_add, ← solventIntWorkNormal_apply, ← solventIntWorkShear_apply]

/-- Decomposition of total polymer work into surface traction work and internal work
(`eq:polymer_work`, `eq:app_polymer_surface`, `eq:app_polymer_internal_components`). -/
theorem polymerWork_eq_surf_add_int {y₁ y₂ β Wi k : ℝ}
    {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ uHat y)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hu' : IntervalIntegrable (deriv uHat) volume y₁ y₂)
    (hv' : IntervalIntegrable (deriv vHat) volume y₁ y₂)
    (hAxx : IntervalIntegrable AxxHat volume y₁ y₂)
    (hAxy : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ AxyHat y)
    (hAyy : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ AyyHat y)
    (hAxy' : IntervalIntegrable (deriv AxyHat) volume y₁ y₂)
    (hAyy' : IntervalIntegrable (deriv AyyHat) volume y₁ y₂) :
    polymerWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat =
      polymerSurfWork y₁ y₂ β Wi uHat vHat AxyHat AyyHat +
        polymerIntWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat := by
  let tXX : ℝ → ℂ := fun y ↦ polymerStressComp β Wi (AxxHat y)
  let tXY : ℝ → ℂ := fun y ↦ polymerStressComp β Wi (AxyHat y)
  let tYY : ℝ → ℂ := fun y ↦ polymerStressComp β Wi (AyyHat y)
  have htXX : IntervalIntegrable tXX volume y₁ y₂ := by
    have hfn : tXX = fun y ↦ (((1 - β) / Wi : ℝ) : ℂ) * AxxHat y := by
      ext y
      simp only [tXX, polymerStressComp_apply]
    rw [hfn]
    exact hAxx.const_mul _
  have htXY : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ tXY y :=
    fun _ hym ↦ differentiableAt_polymerStressComp hAxy hym
  have htYY : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ tYY y :=
    fun _ hym ↦ differentiableAt_polymerStressComp hAyy hym
  have htXY' : IntervalIntegrable (deriv tXY) volume y₁ y₂ :=
    intervalIntegrable_deriv_polymerStressComp hy hAxy hAxy'
  have htYY' : IntervalIntegrable (deriv tYY) volume y₁ y₂ :=
    intervalIntegrable_deriv_polymerStressComp hy hAyy hAyy'
  have hdiv := stressDivWork_eq_surf_sub_int (k := k)
    hy hu hv hu' hv' htXX htXY htYY htXY' htYY'
  have hwork_eq :
      polymerWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat =
        stressDivWork y₁ y₂ k uHat vHat tXX tXY tYY := by
    rw [polymerWork_apply, stressDivWork_apply]
  rw [hwork_eq, hdiv, ← polymerSurfWork_apply, sub_eq_add_neg]
  congr 1
  rw [polymerIntWork_apply, ← intervalIntegral.integral_neg]
  congr 1
  ext y
  rw [← Complex.neg_re]
  congr 1
  simp only [tXX, tXY, tYY, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Normal--shear decomposition of internal polymer work under incompressibility
(`eq:polymer_normal_shear_work`, `eq:app_normal_shear_decomposition`). -/
theorem polymerIntWork_eq_normal_add_shear {y₁ y₂ β Wi k : ℝ}
    {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hu : ContinuousOn uHat (Icc y₁ y₂))
    (hdu : ContinuousOn (deriv uHat) (Icc y₁ y₂))
    (hv : ContinuousOn vHat (Icc y₁ y₂))
    (hAxx : IntervalIntegrable AxxHat volume y₁ y₂)
    (hAxy : IntervalIntegrable AxyHat volume y₁ y₂)
    (hAyy : IntervalIntegrable AyyHat volume y₁ y₂) :
    polymerIntWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat =
      normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat +
        shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat := by
  have hu_conj :
      ContinuousOn (fun y ↦ Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hu)
  have htau_diff : IntervalIntegrable
      (fun y ↦ polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))
      volume y₁ y₂ := by
    have hfn :
        (fun y ↦ polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)) =
        fun y ↦ (((1 - β) / Wi : ℝ) : ℂ) * (AxxHat y - AyyHat y) := by
      ext y
      simp only [polymerStressComp_apply]
      ring
    rw [hfn]
    exact (hAxx.sub hAyy).const_mul _
  have hN_int : IntervalIntegrable
      (fun y ↦ (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
        (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re)
      volume y₁ y₂ :=
    intervalIntegrable_re_of_complex (htau_diff.continuousOn_mul hu_conj)
  have hsr_conj : ContinuousOn (fun y ↦ starRingEnd ℂ (shearRate k uHat vHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    have hfn : shearRate k uHat vHat = fun y ↦ deriv uHat y + Complex.I * (k : ℂ) * vHat y := by
      ext y
      simp only [shearRate_apply]
    rw [hfn]
    exact Complex.continuous_conj.comp_continuousOn (hdu.add (continuousOn_const.mul hv))
  have htauXY_int : IntervalIntegrable
      (fun y ↦ polymerStressComp β Wi (AxyHat y)) volume y₁ y₂ := by
    have hfn : (fun y ↦ polymerStressComp β Wi (AxyHat y)) =
        fun y ↦ (((1 - β) / Wi : ℝ) : ℂ) * AxyHat y := by
      ext y
      simp only [polymerStressComp_apply]
    rw [hfn]
    exact hAxy.const_mul _
  have hS_int : IntervalIntegrable
      (fun y ↦ (starRingEnd ℂ (shearRate k uHat vHat y) *
        polymerStressComp β Wi (AxyHat y)).re) volume y₁ y₂ :=
    intervalIntegrable_re_of_complex (htauXY_int.continuousOn_mul hsr_conj)
  rw [normalPolymerWork_apply, shearPolymerWork_apply, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hN_int hS_int, polymerIntWork_apply]
  refine intervalIntegral.integral_congr fun y hym ↦ ?_
  have hy_icc : y ∈ Icc y₁ y₂ := uIcc_of_le hy ▸ hym
  have h0 : Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0 :=
    (isDivergenceFreeModeOn_iff y₁ y₂ k uHat vHat).mp hdiv y hy_icc
  have hdv : deriv vHat y = -(Complex.I * (k : ℂ) * uHat y) := eq_neg_of_add_eq_zero_right h0
  have hdv_conj :
      starRingEnd ℂ (deriv vHat y) = Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) := by
    rw [hdv]
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.sub_re]
  congr 1
  simp only [shearRate_apply, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, hdv_conj]
  ring

end Papers.arxiv_2610_02474
