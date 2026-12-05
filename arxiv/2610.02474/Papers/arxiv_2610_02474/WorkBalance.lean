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
public import Papers.arxiv_2610_02474.WorkDecompositions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mechanical-Work Balance, Domain Cancellation, and Normalization

This module proves the regional and full-domain mechanical-power balances, no-slip surface-work
vanishing, interface traction-work cancellation, electric-work normalization, and nontrivial
no-slip witnesses for linearized electroconvection of an Oldroyd-B electrolyte.

## Main declarations

* `Papers.«arxiv-2610.02474».mechanicalWorkBalance`:
  Total mechanical-power balance `0 = W_pr + W_sol + W_p + W_e` on `[y₁, y₂]`.
* `Papers.«arxiv-2610.02474».regionalWorkBalance`:
  Regional surface/internal balance `0 = W_tot^surf + W_sol^int + W_p^int + W_e`.
* `Papers.«arxiv-2610.02474».fullDomain_totalSurfWork_eq_zero`,
  `Papers.«arxiv-2610.02474».fullDomain_noSlip_workBalance`:
  Vanishing surface work and full-domain no-slip work balance on `[0, 2]`.
* `Papers.«arxiv-2610.02474».interface_surfWork_cancellation`:
  Interface traction-work cancellation `W_tot^surf(0, y_*) = -W_tot^surf(y_*, 2)`.
* `Papers.«arxiv-2610.02474».normalized_noSlip_workBalance`,
  `Papers.«arxiv-2610.02474».normalized_regionalWorkBalance`:
  Balances normalized by the full-domain electric-work scale `W_e = |W_e(0, 2)|`.
* `Papers.«arxiv-2610.02474».exists_nonzero_noSlip_workBalance`,
  `Papers.«arxiv-2610.02474».exists_nonzero_normalized_noSlip_workBalance`:
  Non-vacuity witnesses on `[0, 2]`.

## Source correspondence

Formalizes the mechanical-work balance, regional/full-domain cancellation, and normalization in
Section 3.4.1 (`sec:work_balance`, `eq:mechanical_work_balance`, `eq:regional_work_balance`,
`eq:interface_work_cancellation`, `eq:work_normalization`) of
`FLMguide.tex` (`arXiv:2610.02474v1`).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set
open scoped Interval

/-! ### 1. Mechanical-Work Balance, No-Slip Domain, and Interface Cancellation -/

/-- Mechanical-power balance $0 = W_{\mathrm{pr}} + W_{\mathrm{sol}} + W_p + W_e$
(`eq:mechanical_work_balance`). -/
theorem mechanicalWorkBalance {y₁ y₂ β Wi k Pe RaE : ℝ} {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hmom : SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat)
    (hu : ContinuousOn uHat (Icc y₁ y₂))
    (hv : ContinuousOn vHat (Icc y₁ y₂))
    (hp : ContinuousOn pHat (Icc y₁ y₂))
    (hp' : IntervalIntegrable (deriv pHat) volume y₁ y₂)
    (hsolXY : IntervalIntegrable (solventStressXY β k uHat vHat) volume y₁ y₂)
    (hsolXY' : IntervalIntegrable (deriv (solventStressXY β k uHat vHat)) volume y₁ y₂)
    (hsolYY' : IntervalIntegrable (deriv (solventStressYY β vHat)) volume y₁ y₂)
    (hAxx : IntervalIntegrable AxxHat volume y₁ y₂)
    (hAxy : IntervalIntegrable AxyHat volume y₁ y₂)
    (hpolyXY' : IntervalIntegrable
      (deriv (fun s ↦ polymerStressComp β Wi (AxyHat s))) volume y₁ y₂)
    (hpolyYY' : IntervalIntegrable
      (deriv (fun s ↦ polymerStressComp β Wi (AyyHat s))) volume y₁ y₂)
    (hfeX : IntervalIntegrable (linearizedElectricForceX RaE Pe k phiBar phiHat) volume y₁ y₂)
    (hfeY : IntervalIntegrable
      (linearizedElectricForceY RaE Pe k phiBar phiHat) volume y₁ y₂) :
    0 = pressureWork y₁ y₂ k uHat vHat pHat +
      solventWork y₁ y₂ β k uHat vHat +
      polymerWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat +
      electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat := by
  have hu_conj : ContinuousOn (fun y ↦ starRingEnd ℂ (uHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact Complex.continuous_conj.comp_continuousOn hu
  have hv_conj : ContinuousOn (fun y ↦ starRingEnd ℂ (vHat y)) [[y₁, y₂]] := by
    rw [uIcc_of_le hy]
    exact Complex.continuous_conj.comp_continuousOn hv
  have hp_c : IntervalIntegrable pHat volume y₁ y₂ := hp.intervalIntegrable_of_Icc hy
  have hu_c : IntervalIntegrable uHat volume y₁ y₂ := hu.intervalIntegrable_of_Icc hy
  have hp_int : IntervalIntegrable
      (fun y ↦ -(Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
        starRingEnd ℂ (vHat y) * deriv pHat y).re) volume y₁ y₂ := by
    have h1 : IntervalIntegrable
        (fun y ↦ Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y) volume y₁ y₂ :=
      ((hp_c.continuousOn_mul hu_conj).const_mul (Complex.I * (k : ℂ))).congr_ae
        (Filter.Eventually.of_forall fun _ ↦ by ring)
    exact (intervalIntegrable_re_of_complex (h1.add (hp'.continuousOn_mul hv_conj))).neg
  have hsol_int : IntervalIntegrable
      (fun y ↦ (starRingEnd ℂ (uHat y) *
          (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
            deriv (solventStressXY β k uHat vHat) y) +
        starRingEnd ℂ (vHat y) *
          (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
            deriv (solventStressYY β vHat) y)).re) volume y₁ y₂ := by
    have hsolXX : IntervalIntegrable (solventStressXX β k uHat) volume y₁ y₂ := by
      have hfn : solventStressXX β k uHat =
          fun y ↦ 2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat y) :=
        funext fun y ↦ solventStressXX_apply β k uHat y
      rw [hfn]
      exact ((hu_c.const_mul _).const_mul _)
    exact intervalIntegrable_re_of_complex
      ((((hsolXX.const_mul (Complex.I * (k : ℂ))).add hsolXY').continuousOn_mul hu_conj).add
        (((hsolXY.const_mul (Complex.I * (k : ℂ))).add hsolYY').continuousOn_mul hv_conj))
  have hpoly_int : IntervalIntegrable
      (fun y ↦ (starRingEnd ℂ (uHat y) *
          (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
            deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
        starRingEnd ℂ (vHat y) *
          (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
            deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y)).re) volume y₁ y₂ := by
    have hxx :
        IntervalIntegrable (fun y ↦ polymerStressComp β Wi (AxxHat y)) volume y₁ y₂ := by
      have hfn : (fun y ↦ polymerStressComp β Wi (AxxHat y)) =
          fun y ↦ (((1 - β) / Wi : ℝ) : ℂ) * AxxHat y :=
        funext fun y ↦ polymerStressComp_apply β Wi (AxxHat y)
      rw [hfn]
      exact hAxx.const_mul _
    have hxy :
        IntervalIntegrable (fun y ↦ polymerStressComp β Wi (AxyHat y)) volume y₁ y₂ := by
      have hfn : (fun y ↦ polymerStressComp β Wi (AxyHat y)) =
          fun y ↦ (((1 - β) / Wi : ℝ) : ℂ) * AxyHat y :=
        funext fun y ↦ polymerStressComp_apply β Wi (AxyHat y)
      rw [hfn]
      exact hAxy.const_mul _
    exact intervalIntegrable_re_of_complex
      ((((hxx.const_mul (Complex.I * (k : ℂ))).add hpolyXY').continuousOn_mul hu_conj).add
        (((hxy.const_mul (Complex.I * (k : ℂ))).add hpolyYY').continuousOn_mul hv_conj))
  have helec_int : IntervalIntegrable
      (fun y ↦ (starRingEnd ℂ (uHat y) * linearizedElectricForceX RaE Pe k phiBar phiHat y +
        starRingEnd ℂ (vHat y) * linearizedElectricForceY RaE Pe k phiBar phiHat y).re)
      volume y₁ y₂ :=
    intervalIntegrable_re_of_complex
      ((hfeX.continuousOn_mul hu_conj).add (hfeY.continuousOn_mul hv_conj))
  rw [pressureWork_apply, solventWork_apply, polymerWork_apply, electricWork_apply,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hp_int hsol_int,
    ← intervalIntegral.integral_add (hp_int.add hsol_int) hpoly_int,
    ← intervalIntegral.integral_add ((hp_int.add hsol_int).add hpoly_int) helec_int,
    ← intervalIntegral.integral_zero (a := y₁) (b := y₂)]
  refine intervalIntegral.integral_congr fun y hym ↦ ?_
  rcases (satisfiesLinearizedMomentumOn_iff y₁ y₂ β Wi k Pe RaE phiBar
    uHat vHat pHat phiHat AxxHat AxyHat AyyHat).mp hmom y (uIcc_of_le hy ▸ hym) with ⟨hx, hy_eq⟩
  symm
  rw [← Complex.neg_re, ← Complex.add_re, ← Complex.add_re, ← Complex.add_re, ← Complex.zero_re]
  congr 1
  linear_combination starRingEnd ℂ (uHat y) * hx.symm + starRingEnd ℂ (vHat y) * hy_eq.symm

/-- Regional mechanical-power balance
$0 = W_{\mathrm{tot}}^{\mathrm{surf}} + W_{\mathrm{sol}}^{\mathrm{int}} +
W_p^{\mathrm{int}} + W_e$ (`eq:regional_work_balance`). -/
theorem regionalWorkBalance {y₁ y₂ β Wi k Pe RaE : ℝ} {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hmom : SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat)
    (hu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ uHat y)
    (hdu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv uHat) y)
    (hddu : IntervalIntegrable (deriv (deriv uHat)) volume y₁ y₂)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hdv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv vHat) y)
    (hddv : IntervalIntegrable (deriv (deriv vHat)) volume y₁ y₂)
    (hp : ContinuousOn pHat (Icc y₁ y₂))
    (hp' : IntervalIntegrable (deriv pHat) volume y₁ y₂)
    (hAxx : IntervalIntegrable AxxHat volume y₁ y₂)
    (hAxy : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ AxyHat y)
    (hAyy : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ AyyHat y)
    (hAxy' : IntervalIntegrable (deriv AxyHat) volume y₁ y₂)
    (hAyy' : IntervalIntegrable (deriv AyyHat) volume y₁ y₂)
    (hfeX : IntervalIntegrable (linearizedElectricForceX RaE Pe k phiBar phiHat) volume y₁ y₂)
    (hfeY : IntervalIntegrable
      (linearizedElectricForceY RaE Pe k phiBar phiHat) volume y₁ y₂) :
    0 = totalSurfWork y₁ y₂ β Wi k uHat vHat pHat AxyHat AyyHat +
      solventIntWork y₁ y₂ β k uHat vHat +
      polymerIntWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat +
      electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat := by
  have hu_cont : ContinuousOn uHat (Icc y₁ y₂) :=
    fun y hym ↦ (hu y hym).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn vHat (Icc y₁ y₂) :=
    fun y hym ↦ (hv y hym).continuousAt.continuousWithinAt
  have hu' : IntervalIntegrable (deriv uHat) volume y₁ y₂ :=
    (show ContinuousOn (deriv uHat) (Icc y₁ y₂) from
      fun y hym ↦ (hdu y hym).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hy
  have hv' : IntervalIntegrable (deriv vHat) volume y₁ y₂ :=
    (show ContinuousOn (deriv vHat) (Icc y₁ y₂) from
      fun y hym ↦ (hdv y hym).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hy
  have hAxy_int : IntervalIntegrable AxyHat volume y₁ y₂ :=
    (show ContinuousOn AxyHat (Icc y₁ y₂) from
      fun y hym ↦ (hAxy y hym).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hy
  have hsolXY := intervalIntegrable_solventStressXY (β := β) (k := k) hy hdu hv
  have hsolXY' := intervalIntegrable_deriv_solventStressXY (β := β) (k := k) hy hdu hddu hv hdv
  have hsolYY' := intervalIntegrable_deriv_solventStressYY (β := β) hy hdv hddv
  have hpolyXY' := intervalIntegrable_deriv_polymerStressComp (β := β) (Wi := Wi) hy hAxy hAxy'
  have hpolyYY' := intervalIntegrable_deriv_polymerStressComp (β := β) (Wi := Wi) hy hAyy hAyy'
  have hbal := mechanicalWorkBalance hy hmom hu_cont hv_cont hp hp'
    hsolXY hsolXY' hsolYY' hAxx hAxy_int hpolyXY' hpolyYY' hfeX hfeY
  have hsol := solventWork_eq_surf_add_int (β := β) (k := k) hy hu hdu hddu hv hdv hddv
  have hpoly := polymerWork_eq_surf_add_int (β := β) (Wi := Wi) (k := k)
    hy hu hv hu' hv' hAxx hAxy hAyy hAxy' hAyy'
  rw [totalSurfWork_apply]
  linarith

/-- Vanishing of total surface work on `[0, 2]` under no-slip wall boundary conditions. -/
theorem fullDomain_totalSurfWork_eq_zero {β Wi k : ℝ} {uHat vHat pHat AxyHat AyyHat : ℝ → ℂ}
    (hdiv : IsDivergenceFreeModeOn 0 2 k uHat vHat)
    (hv : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ vHat y)
    (hv' : IntervalIntegrable (deriv vHat) volume 0 2)
    (hp : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ pHat y)
    (hp' : IntervalIntegrable (deriv pHat) volume 0 2)
    (hu0 : uHat 0 = 0) (hu2 : uHat 2 = 0) (hv0 : vHat 0 = 0) (hv2 : vHat 2 = 0) :
    totalSurfWork 0 2 β Wi k uHat vHat pHat AxyHat AyyHat = 0 := by
  have hpr := pressureWork_eq_boundary (by norm_num : (0 : ℝ) ≤ 2) hdiv hv hv' hp hp'
  rw [totalSurfWork_apply, hpr, solventSurfWork_apply, polymerSurfWork_apply,
    hu0, hu2, hv0, hv2]
  simp

/-- Full-domain work balance on `[0, 2]` under no-slip wall boundary conditions. -/
theorem fullDomain_noSlip_workBalance {β Wi k Pe RaE : ℝ} {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hmom : SatisfiesLinearizedMomentumOn 0 2 β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat)
    (hdiv : IsDivergenceFreeModeOn 0 2 k uHat vHat)
    (hu : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ uHat y)
    (hdu : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ (deriv uHat) y)
    (hddu : IntervalIntegrable (deriv (deriv uHat)) volume 0 2)
    (hv : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ vHat y)
    (hdv : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ (deriv vHat) y)
    (hddv : IntervalIntegrable (deriv (deriv vHat)) volume 0 2)
    (hp : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ pHat y)
    (hp' : IntervalIntegrable (deriv pHat) volume 0 2)
    (hAxx : IntervalIntegrable AxxHat volume 0 2)
    (hAxy : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ AxyHat y)
    (hAyy : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ AyyHat y)
    (hAxy' : IntervalIntegrable (deriv AxyHat) volume 0 2)
    (hAyy' : IntervalIntegrable (deriv AyyHat) volume 0 2)
    (hfeX : IntervalIntegrable (linearizedElectricForceX RaE Pe k phiBar phiHat) volume 0 2)
    (hfeY : IntervalIntegrable (linearizedElectricForceY RaE Pe k phiBar phiHat) volume 0 2)
    (hu0 : uHat 0 = 0) (hu2 : uHat 2 = 0) (hv0 : vHat 0 = 0) (hv2 : vHat 2 = 0) :
    totalSurfWork 0 2 β Wi k uHat vHat pHat AxyHat AyyHat = 0 ∧
      0 = solventIntWork 0 2 β k uHat vHat +
        polymerIntWork 0 2 β Wi k uHat vHat AxxHat AxyHat AyyHat +
        electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat := by
  have hv' : IntervalIntegrable (deriv vHat) volume 0 2 :=
    (show ContinuousOn (deriv vHat) (Icc (0 : ℝ) 2) from
      fun y hym ↦ (hdv y hym).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc
      (by norm_num)
  have hsurf := fullDomain_totalSurfWork_eq_zero (β := β) (Wi := Wi) (AxyHat := AxyHat)
    (AyyHat := AyyHat) hdiv hv hv' hp hp' hu0 hu2 hv0 hv2
  have hp_cont : ContinuousOn pHat (Icc (0 : ℝ) 2) :=
    fun y hym ↦ (hp y hym).continuousAt.continuousWithinAt
  have hreg := regionalWorkBalance (by norm_num : (0 : ℝ) ≤ 2) hmom hu hdu hddu hv hdv hddv
    hp_cont hp' hAxx hAxy hAyy hAxy' hAyy' hfeX hfeY
  exact ⟨hsurf, by linarith⟩

/-- Interface surface-work cancellation $W_{\mathrm{tot}}^{\mathrm{surf}}(0, y_*) =
-W_{\mathrm{tot}}^{\mathrm{surf}}(y_*, 2)$ for any interface $0 \le y_* \le 2$ under no-slip
wall boundary conditions (`eq:interface_work_cancellation`). -/
theorem interface_surfWork_cancellation {β Wi k yStar : ℝ}
    {uHat vHat pHat AxyHat AyyHat : ℝ → ℂ}
    (hy0 : 0 ≤ yStar) (hy2 : yStar ≤ 2)
    (hdiv : IsDivergenceFreeModeOn 0 2 k uHat vHat)
    (hv : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ vHat y)
    (hv' : IntervalIntegrable (deriv vHat) volume 0 2)
    (hp : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ pHat y)
    (hp' : IntervalIntegrable (deriv pHat) volume 0 2)
    (hu0 : uHat 0 = 0) (hu2 : uHat 2 = 0) (hv0 : vHat 0 = 0) (hv2 : vHat 2 = 0) :
    totalSurfWork 0 yStar β Wi k uHat vHat pHat AxyHat AyyHat =
      -totalSurfWork yStar 2 β Wi k uHat vHat pHat AxyHat AyyHat := by
  have hsub1 : Icc (0 : ℝ) yStar ⊆ Icc 0 2 := Icc_subset_Icc_right hy2
  have hsub2 : Icc yStar 2 ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc_left hy0
  have huIcc1 : [[(0 : ℝ), yStar]] ⊆ [[(0 : ℝ), 2]] := by
    rw [uIcc_of_le hy0, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact hsub1
  have huIcc2 : [[yStar, (2 : ℝ)]] ⊆ [[(0 : ℝ), 2]] := by
    rw [uIcc_of_le hy2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact hsub2
  have hdiv1 : IsDivergenceFreeModeOn 0 yStar k uHat vHat :=
    (isDivergenceFreeModeOn_iff 0 yStar k uHat vHat).mpr
      fun y hym ↦ (isDivergenceFreeModeOn_iff 0 2 k uHat vHat).mp hdiv y (hsub1 hym)
  have hdiv2 : IsDivergenceFreeModeOn yStar 2 k uHat vHat :=
    (isDivergenceFreeModeOn_iff yStar 2 k uHat vHat).mpr
      fun y hym ↦ (isDivergenceFreeModeOn_iff 0 2 k uHat vHat).mp hdiv y (hsub2 hym)
  have hpr1 := pressureWork_eq_boundary hy0 hdiv1
    (fun y hym ↦ hv y (hsub1 hym)) (hv'.mono_set huIcc1)
    (fun y hym ↦ hp y (hsub1 hym)) (hp'.mono_set huIcc1)
  have hpr2 := pressureWork_eq_boundary hy2 hdiv2
    (fun y hym ↦ hv y (hsub2 hym)) (hv'.mono_set huIcc2)
    (fun y hym ↦ hp y (hsub2 hym)) (hp'.mono_set huIcc2)
  rw [totalSurfWork_apply, totalSurfWork_apply, hpr1, hpr2,
    solventSurfWork_apply, solventSurfWork_apply, polymerSurfWork_apply, polymerSurfWork_apply,
    hu0, hu2, hv0, hv2]
  simp only [map_zero, zero_mul, zero_add, Complex.zero_re]
  ring

/-- Full-domain no-slip work balance normalized by the electric-work scale
$\mathcal{W}_e = |W_e(0, 2)|$ when $W_e(0, 2) \neq 0$ (`eq:work_normalization`). -/
theorem normalized_noSlip_workBalance {β Wi k Pe RaE : ℝ} {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hmom : SatisfiesLinearizedMomentumOn 0 2 β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat)
    (hdiv : IsDivergenceFreeModeOn 0 2 k uHat vHat)
    (hu : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ uHat y)
    (hdu : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ (deriv uHat) y)
    (hddu : IntervalIntegrable (deriv (deriv uHat)) volume 0 2)
    (hv : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ vHat y)
    (hdv : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ (deriv vHat) y)
    (hddv : IntervalIntegrable (deriv (deriv vHat)) volume 0 2)
    (hp : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ pHat y)
    (hp' : IntervalIntegrable (deriv pHat) volume 0 2)
    (hAxx : IntervalIntegrable AxxHat volume 0 2)
    (hAxy : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ AxyHat y)
    (hAyy : ∀ y ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ AyyHat y)
    (hAxy' : IntervalIntegrable (deriv AxyHat) volume 0 2)
    (hAyy' : IntervalIntegrable (deriv AyyHat) volume 0 2)
    (hfeX : IntervalIntegrable (linearizedElectricForceX RaE Pe k phiBar phiHat) volume 0 2)
    (hfeY : IntervalIntegrable (linearizedElectricForceY RaE Pe k phiBar phiHat) volume 0 2)
    (hu0 : uHat 0 = 0) (hu2 : uHat 2 = 0) (hv0 : vHat 0 = 0) (hv2 : vHat 2 = 0)
    (hWe : electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat ≠ 0) :
    let W_e := electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat
    0 = solventIntWork 0 2 β k uHat vHat / W_e +
        polymerIntWork 0 2 β Wi k uHat vHat AxxHat AxyHat AyyHat / W_e +
        electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat / W_e ∧
      |electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat / W_e| = 1 := by
  have hbal := (fullDomain_noSlip_workBalance hmom hdiv hu hdu hddu hv hdv hddv
    hp hp' hAxx hAxy hAyy hAxy' hAyy' hfeX hfeY hu0 hu2 hv0 hv2).2
  intro W_e
  have hWe_pos : 0 < W_e := by simpa [W_e, electricWorkNorm_apply] using abs_pos.mpr hWe
  refine ⟨?_, ?_⟩
  · simpa [zero_div, add_div] using congrArg (· / W_e) hbal
  · rw [abs_div, abs_of_pos hWe_pos,
      (electricWorkNorm_apply 0 2 RaE Pe k phiBar uHat vHat phiHat).symm, div_self hWe_pos.ne']

/-- Regional mechanical-power balance normalized by the full-domain electric-work scale
$\mathcal{W}_e = |W_e(0, 2)|$ when $W_e(0, 2) \neq 0$ (`eq:work_normalization`,
`eq:regional_work_balance`). -/
theorem normalized_regionalWorkBalance {y₁ y₂ β Wi k Pe RaE : ℝ} {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hmom : SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat)
    (hu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ uHat y)
    (hdu : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv uHat) y)
    (hddu : IntervalIntegrable (deriv (deriv uHat)) volume y₁ y₂)
    (hv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ vHat y)
    (hdv : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ (deriv vHat) y)
    (hddv : IntervalIntegrable (deriv (deriv vHat)) volume y₁ y₂)
    (hp : ContinuousOn pHat (Icc y₁ y₂))
    (hp' : IntervalIntegrable (deriv pHat) volume y₁ y₂)
    (hAxx : IntervalIntegrable AxxHat volume y₁ y₂)
    (hAxy : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ AxyHat y)
    (hAyy : ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℝ AyyHat y)
    (hAxy' : IntervalIntegrable (deriv AxyHat) volume y₁ y₂)
    (hAyy' : IntervalIntegrable (deriv AyyHat) volume y₁ y₂)
    (hfeX : IntervalIntegrable (linearizedElectricForceX RaE Pe k phiBar phiHat) volume y₁ y₂)
    (hfeY : IntervalIntegrable
      (linearizedElectricForceY RaE Pe k phiBar phiHat) volume y₁ y₂)
    (hWe : electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat ≠ 0) :
    let W_e := electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat
    0 < W_e ∧
      0 = totalSurfWork y₁ y₂ β Wi k uHat vHat pHat AxyHat AyyHat / W_e +
        solventIntWork y₁ y₂ β k uHat vHat / W_e +
        polymerIntWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat / W_e +
        electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat / W_e := by
  have hbal := regionalWorkBalance hy hmom hu hdu hddu hv hdv hddv
    hp hp' hAxx hAxy hAyy hAxy' hAyy' hfeX hfeY
  intro W_e
  have hWe_pos : 0 < W_e := by simpa [W_e, electricWorkNorm_apply] using abs_pos.mpr hWe
  refine ⟨hWe_pos, ?_⟩
  simpa [zero_div, add_div] using congrArg (· / W_e) hbal

/-! ### 2. Non-Vacuity Verification -/

private def sampleVHat (y : ℝ) : ℂ := ((y ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ)

private def sampleUHat (y : ℝ) : ℂ := Complex.I * ((4 * y * (y - 1) * (y - 2) : ℝ) : ℂ)

private def samplePhiBar (y : ℝ) : ℝ := y

private def samplePhiHat (y : ℝ) : ℂ := ((y * (2 - y) : ℝ) : ℂ)

private def sampleAxxHat (y : ℝ) : ℂ :=
  ((-24 * y + 24 + 4 * y * (y - 1) * (y - 2) : ℝ) : ℂ)

private def sampleAyyHat (y : ℝ) : ℂ :=
  (((1 / 5 : ℝ) * y ^ 5 - y ^ 4 - (10 / 3 : ℝ) * y ^ 3 + 14 * y ^ 2 - 4 * y : ℝ) : ℂ)

private lemma hasDerivAt_ofReal_id (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) y := by
  have h : HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) y :=
    Complex.ofRealCLM.hasDerivAt
  have h1 : Complex.ofRealCLM 1 = (1 : ℂ) := by simp
  rw [h1] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_cPoly5 (a b c d e f : ℂ) (y : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ a * (s : ℂ) ^ 5 + b * (s : ℂ) ^ 4 + c * (s : ℂ) ^ 3 +
        d * (s : ℂ) ^ 2 + e * (s : ℂ) + f)
      (5 * a * (y : ℂ) ^ 4 + 4 * b * (y : ℂ) ^ 3 + 3 * c * (y : ℂ) ^ 2 +
        2 * d * (y : ℂ) + e) y := by
  have hid := hasDerivAt_ofReal_id y
  convert ((((((hid.pow 5).const_mul a).add ((hid.pow 4).const_mul b)).add
    ((hid.pow 3).const_mul c)).add ((hid.pow 2).const_mul d)).add
    (hid.const_mul e)).add (hasDerivAt_const y f) using 1
  ring

private lemma hasDerivAt_sampleVHat (y : ℝ) :
    HasDerivAt sampleVHat ((4 * y * (y - 1) * (y - 2) : ℝ) : ℂ) y := by
  convert hasDerivAt_cPoly5 0 1 (-4) 4 0 0 y using 1
  · ext s; simp only [sampleVHat]; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_deriv_sampleVHat (y : ℝ) :
    HasDerivAt (deriv sampleVHat) ((12 * y ^ 2 - 24 * y + 8 : ℝ) : ℂ) y := by
  convert hasDerivAt_cPoly5 0 0 4 (-12) 8 0 y using 1
  · ext s; rw [(hasDerivAt_sampleVHat s).deriv]; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_sampleUHat (y : ℝ) :
    HasDerivAt sampleUHat (Complex.I * ((12 * y ^ 2 - 24 * y + 8 : ℝ) : ℂ)) y := by
  convert hasDerivAt_cPoly5 0 0 (4 * Complex.I) (-12 * Complex.I) (8 * Complex.I) 0 y using 1
  · ext s; simp only [sampleUHat]; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_deriv_sampleUHat (y : ℝ) :
    HasDerivAt (deriv sampleUHat) (Complex.I * ((24 * y - 24 : ℝ) : ℂ)) y := by
  convert hasDerivAt_cPoly5 0 0 0 (12 * Complex.I) (-24 * Complex.I) (8 * Complex.I) y using 1
  · ext s; rw [(hasDerivAt_sampleUHat s).deriv]; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_samplePhiBar (y : ℝ) : HasDerivAt samplePhiBar 1 y :=
  hasDerivAt_id y

private lemma hasDerivAt_deriv_samplePhiBar (y : ℝ) :
    HasDerivAt (deriv samplePhiBar) 0 y := by
  have hfn : deriv samplePhiBar = fun _ : ℝ ↦ (1 : ℝ) :=
    funext fun s ↦ (hasDerivAt_samplePhiBar s).deriv
  rw [hfn]
  exact hasDerivAt_const y (1 : ℝ)

private lemma hasDerivAt_samplePhiHat (y : ℝ) :
    HasDerivAt samplePhiHat ((2 - 2 * y : ℝ) : ℂ) y := by
  convert hasDerivAt_cPoly5 0 0 0 (-1) 2 0 y using 1
  · ext s; simp only [samplePhiHat]; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_deriv_samplePhiHat (y : ℝ) :
    HasDerivAt (deriv samplePhiHat) ((-2 : ℝ) : ℂ) y := by
  convert hasDerivAt_cPoly5 0 0 0 0 (-2) 2 y using 1
  · ext s; rw [(hasDerivAt_samplePhiHat s).deriv]; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_sampleAyyHat (y : ℝ) :
    HasDerivAt sampleAyyHat
      ((y ^ 2 * (2 - y) ^ 2 - (14 * y ^ 2 - 28 * y + 4) : ℝ) : ℂ) y := by
  convert hasDerivAt_cPoly5 ((1 / 5 : ℝ) : ℂ) (-1) ((-10 / 3 : ℝ) : ℂ) 14 (-4) 0 y using 1
  · ext s; simp only [sampleAyyHat]; push_cast; ring
  · push_cast; ring

private lemma sample_divFree : IsDivergenceFreeModeOn 0 2 1 sampleUHat sampleVHat := by
  rw [isDivergenceFreeModeOn_iff]
  intro y _
  rw [(hasDerivAt_sampleVHat y).deriv]
  simp only [sampleUHat, Complex.ofReal_one, mul_one]
  linear_combination ((4 * y * (y - 1) * (y - 2) : ℝ) : ℂ) * Complex.I_sq

private lemma sample_momentum :
    SatisfiesLinearizedMomentumOn 0 2 (1 / 2) 1 1 1 1 samplePhiBar
      sampleUHat sampleVHat (fun _ ↦ 0) samplePhiHat sampleAxxHat (fun _ ↦ 0) sampleAyyHat := by
  rw [satisfiesLinearizedMomentumOn_iff]
  intro y _
  have hdu := (hasDerivAt_sampleUHat y).deriv
  have hdphiBar := (hasDerivAt_samplePhiBar y).deriv
  have hddphiBar := (hasDerivAt_deriv_samplePhiBar y).deriv
  have hddphiHat := (hasDerivAt_deriv_samplePhiHat y).deriv
  have hsolXY_d : deriv (solventStressXY (1 / 2) 1 sampleUHat sampleVHat) y =
      ((1 / 2 : ℝ) : ℂ) * (Complex.I * ((24 * y - 24 : ℝ) : ℂ) +
        Complex.I * 1 * ((4 * y * (y - 1) * (y - 2) : ℝ) : ℂ)) := by
    have hfn : solventStressXY (1 / 2) 1 sampleUHat sampleVHat =
        fun s ↦ ((1 / 2 : ℝ) : ℂ) * (deriv sampleUHat s + Complex.I * (1 : ℂ) * sampleVHat s) :=
      funext fun s ↦ by simp only [solventStressXY_apply, shearRate_apply, Complex.ofReal_one]
    rw [hfn]
    exact (((hasDerivAt_deriv_sampleUHat y).add
      ((hasDerivAt_sampleVHat y).const_mul (Complex.I * (1 : ℂ)))).const_mul
      ((1 / 2 : ℝ) : ℂ)).deriv
  have hsolYY_d : deriv (solventStressYY (1 / 2) sampleVHat) y =
      2 * ((1 / 2 : ℝ) : ℂ) * ((12 * y ^ 2 - 24 * y + 8 : ℝ) : ℂ) := by
    rw [show solventStressYY (1 / 2) sampleVHat =
      fun s ↦ 2 * ((1 / 2 : ℝ) : ℂ) * deriv sampleVHat s from
        funext fun s ↦ solventStressYY_apply (1 / 2) sampleVHat s]
    exact ((hasDerivAt_deriv_sampleVHat y).const_mul (2 * ((1 / 2 : ℝ) : ℂ))).deriv
  have hpolyYY_d : deriv (fun s ↦ polymerStressComp (1 / 2) 1 (sampleAyyHat s)) y =
      (((1 - (1 / 2 : ℝ)) / 1 : ℝ) : ℂ) *
        ((y ^ 2 * (2 - y) ^ 2 - (14 * y ^ 2 - 28 * y + 4) : ℝ) : ℂ) := by
    rw [show (fun s ↦ polymerStressComp (1 / 2) 1 (sampleAyyHat s)) =
      fun s ↦ ((((1 - (1 / 2 : ℝ)) / 1 : ℝ) : ℂ) * sampleAyyHat s) from
        funext fun s ↦ polymerStressComp_apply (1 / 2) 1 (sampleAyyHat s)]
    exact ((hasDerivAt_sampleAyyHat y).const_mul _).deriv
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  constructor
  · simp only [solventStressXX_apply, polymerStressComp_apply, linearizedElectricForceX_apply,
      deriv_const', mul_zero, add_zero, neg_zero]
    rw [hsolXY_d, hddphiBar]
    simp only [sampleUHat, sampleAxxHat, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    push_cast; ring_nf; rw [hI3]; ring
  · rw [hsolYY_d, hpolyYY_d]
    simp only [solventStressXY_apply, shearRate_apply, polymerStressComp_apply,
      linearizedElectricForceY_apply, deriv_const', mul_zero, neg_zero]
    rw [hdu, hdphiBar, hddphiBar, hddphiHat]
    simp only [sampleVHat, samplePhiHat]
    push_cast; ring_nf; rw [hI2]; ring

private lemma sample_cont_u : ContinuousOn sampleUHat (Icc 0 2) :=
  fun y _ ↦ (hasDerivAt_sampleUHat y).continuousAt.continuousWithinAt

private lemma sample_cont_v : ContinuousOn sampleVHat (Icc 0 2) :=
  fun y _ ↦ (hasDerivAt_sampleVHat y).continuousAt.continuousWithinAt

private lemma sample_velocityAmplitudeMeasure_pos :
    0 < velocityAmplitudeMeasure 0 2 sampleUHat sampleVHat := by
  rw [velocityAmplitudeMeasure_apply]
  refine intervalIntegral.integral_pos (by norm_num)
    ((sample_cont_u.norm.pow 2).add (sample_cont_v.norm.pow 2))
    (fun y _ ↦ by positivity) ⟨1, by norm_num, ?_⟩
  have hv1 : sampleVHat 1 = 1 := by simp [sampleVHat]; norm_num
  rw [hv1, norm_one]; positivity

private lemma sample_solventDeformTotal_pos :
    0 < solventDeformTotal 0 2 1 sampleUHat sampleVHat := by
  rw [solventDeformTotal_apply]
  have hdu_c : ContinuousOn (deriv sampleUHat) (Icc 0 2) :=
    fun y _ ↦ (hasDerivAt_deriv_sampleUHat y).continuousAt.continuousWithinAt
  have hdv_c : ContinuousOn (deriv sampleVHat) (Icc 0 2) :=
    fun y _ ↦ (hasDerivAt_deriv_sampleVHat y).continuousAt.continuousWithinAt
  have hsr_c : ContinuousOn (shearRate 1 sampleUHat sampleVHat) (Icc 0 2) := by
    have hfn : shearRate 1 sampleUHat sampleVHat =
        fun s ↦ deriv sampleUHat s + Complex.I * (1 : ℂ) * sampleVHat s :=
      funext fun s ↦ by simp only [shearRate_apply, Complex.ofReal_one]
    rw [hfn]
    exact hdu_c.add (continuousOn_const.mul sample_cont_v)
  have hcont : ContinuousOn
      (fun y ↦ ‖Complex.I * (1 : ℂ) * sampleUHat y‖ ^ 2 + ‖deriv sampleVHat y‖ ^ 2 +
        (1 / 2 : ℝ) * ‖shearRate 1 sampleUHat sampleVHat y‖ ^ 2) (Icc 0 2) :=
    (((continuousOn_const.mul sample_cont_u).norm.pow 2).add (hdv_c.norm.pow 2)).add
      (continuousOn_const.mul (hsr_c.norm.pow 2))
  refine intervalIntegral.integral_pos (by norm_num) hcont (fun y _ ↦ by positivity)
    ⟨1 / 2, by norm_num, ?_⟩
  have hu_half : ‖Complex.I * ((1 : ℝ) : ℂ) * sampleUHat (1 / 2)‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
    have hval : Complex.I * ((1 : ℝ) : ℂ) * sampleUHat (1 / 2) = ((-3 / 2 : ℝ) : ℂ) := by
      simp only [sampleUHat]; push_cast; linear_combination (3 / 2 : ℂ) * Complex.I_sq
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
  have hge : 0 ≤ ‖deriv sampleVHat (1 / 2)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖shearRate 1 sampleUHat sampleVHat (1 / 2)‖ ^ 2 := by positivity
  linarith

private lemma sample_electricWork_lt_zero :
    electricWork 0 2 1 1 1 samplePhiBar sampleUHat sampleVHat samplePhiHat < 0 := by
  have hneg : 0 < -electricWork 0 2 1 1 1 samplePhiBar sampleUHat sampleVHat samplePhiHat := by
    have heq : -electricWork 0 2 1 1 1 samplePhiBar sampleUHat sampleVHat samplePhiHat =
        ∫ y in (0 : ℝ)..2, (y ^ 2 * (2 - y) ^ 2 * (2 + y * (2 - y))) := by
      rw [electricWork_apply, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hd1 := (hasDerivAt_samplePhiBar y).deriv
      have hd2 := (hasDerivAt_deriv_samplePhiBar y).deriv
      have hdp := (hasDerivAt_deriv_samplePhiHat y).deriv
      have hfx : linearizedElectricForceX 1 1 1 samplePhiBar samplePhiHat y = 0 := by simp [hd2]
      have hprod :
          starRingEnd ℂ (sampleVHat y) *
              linearizedElectricForceY 1 1 1 samplePhiBar samplePhiHat y =
            ((-(y ^ 2 * (2 - y) ^ 2 * (2 + y * (2 - y))) : ℝ) : ℂ) := by
        simp only [linearizedElectricForceY_apply, hd1, hd2, hdp, sampleVHat, samplePhiHat,
          Complex.conj_ofReal]
        push_cast; ring
      rw [hfx, mul_zero, zero_add, hprod, Complex.ofReal_re, neg_neg]
    rw [heq]
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2 * (2 + y * (2 - y))) (Icc 0 2) :=
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2 * (2 + y * (2 - y))).continuousOn
    refine intervalIntegral.integral_pos (by norm_num) hcont
      (fun y ⟨hy0, hy2⟩ ↦ by
        have : 0 ≤ y * (2 - y) := mul_nonneg hy0.le (sub_nonneg.mpr hy2)
        positivity)
      ⟨1, by norm_num, by norm_num⟩
  linarith

private lemma sample_c_poly_ii {f : ℝ → ℂ} (c : ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (hfg : ∀ s, f s = c * (g s : ℂ)) : IntervalIntegrable f volume 0 2 := by
  rw [funext hfg]
  exact ((Complex.continuous_ofReal.comp hg).continuousOn.intervalIntegrable_of_Icc
    (by norm_num)).const_mul c

private lemma sample_fullDomain_balance :
    totalSurfWork 0 2 (1 / 2) 1 1 sampleUHat sampleVHat (fun _ ↦ 0) (fun _ ↦ 0) sampleAyyHat = 0 ∧
      0 = solventIntWork 0 2 (1 / 2) 1 sampleUHat sampleVHat +
        polymerIntWork 0 2 (1 / 2) 1 1 sampleUHat sampleVHat sampleAxxHat (fun _ ↦ 0)
          sampleAyyHat +
        electricWork 0 2 1 1 1 samplePhiBar sampleUHat sampleVHat samplePhiHat :=
  fullDomain_noSlip_workBalance sample_momentum sample_divFree
    (fun y _ ↦ (hasDerivAt_sampleUHat y).differentiableAt)
    (fun y _ ↦ (hasDerivAt_deriv_sampleUHat y).differentiableAt)
    (sample_c_poly_ii Complex.I (fun s ↦ 24 * s - 24) (by fun_prop)
      fun s ↦ (hasDerivAt_deriv_sampleUHat s).deriv)
    (fun y _ ↦ (hasDerivAt_sampleVHat y).differentiableAt)
    (fun y _ ↦ (hasDerivAt_deriv_sampleVHat y).differentiableAt)
    (sample_c_poly_ii 1 (fun s ↦ 12 * s ^ 2 - 24 * s + 8) (by fun_prop)
      fun s ↦ by rw [(hasDerivAt_deriv_sampleVHat s).deriv, one_mul])
    (fun _ _ ↦ differentiableAt_const _) (by simp)
    (sample_c_poly_ii 1 (fun s ↦ -24 * s + 24 + 4 * s * (s - 1) * (s - 2)) (by fun_prop)
      fun s ↦ (one_mul _).symm)
    (fun _ _ ↦ differentiableAt_const _)
    (fun y _ ↦ (hasDerivAt_sampleAyyHat y).differentiableAt) (by simp)
    (sample_c_poly_ii 1 (fun s ↦ s ^ 2 * (2 - s) ^ 2 - (14 * s ^ 2 - 28 * s + 4)) (by fun_prop)
      fun s ↦ by rw [(hasDerivAt_sampleAyyHat s).deriv, one_mul])
    (sample_c_poly_ii 0 (fun _ ↦ 0) continuous_const fun y ↦ by
      simp [linearizedElectricForceX_apply, (hasDerivAt_deriv_samplePhiBar y).deriv])
    (sample_c_poly_ii 1 (fun y ↦ y ^ 2 - 2 * y - 2) (by fun_prop) fun y ↦ by
      simp only [linearizedElectricForceY_apply, (hasDerivAt_samplePhiBar y).deriv,
        (hasDerivAt_deriv_samplePhiBar y).deriv, (hasDerivAt_deriv_samplePhiHat y).deriv,
        samplePhiHat]
      push_cast; ring)
    (by simp [sampleUHat]) (by simp [sampleUHat])
    (by simp [sampleVHat]) (by simp [sampleVHat])

/-- Non-vacuity check: there exists a nontrivial no-slip divergence-free mode satisfying
linearized momentum balance on `[0, 2]` with positive velocity amplitude and solvent
deformation, negative solvent dissipation, and vanishing surface work. -/
theorem exists_nonzero_noSlip_workBalance :
    ∃ (β Wi k Pe RaE : ℝ) (phiBar : ℝ → ℝ)
      (uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ),
      0 < β ∧ β < 1 ∧ 0 < Wi ∧
      IsDivergenceFreeModeOn 0 2 k uHat vHat ∧
      SatisfiesLinearizedMomentumOn 0 2 β Wi k Pe RaE phiBar
        uHat vHat pHat phiHat AxxHat AxyHat AyyHat ∧
      uHat 0 = 0 ∧ uHat 2 = 0 ∧ vHat 0 = 0 ∧ vHat 2 = 0 ∧
      0 < velocityAmplitudeMeasure 0 2 uHat vHat ∧
      0 < solventDeformTotal 0 2 k uHat vHat ∧
      solventIntWork 0 2 β k uHat vHat < 0 ∧
      totalSurfWork 0 2 β Wi k uHat vHat pHat AxyHat AyyHat = 0 ∧
      0 = solventIntWork 0 2 β k uHat vHat +
        polymerIntWork 0 2 β Wi k uHat vHat AxxHat AxyHat AyyHat +
        electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat := by
  refine ⟨1 / 2, 1, 1, 1, 1, samplePhiBar, sampleUHat, sampleVHat, fun _ ↦ 0, samplePhiHat,
    sampleAxxHat, fun _ ↦ 0, sampleAyyHat, by norm_num, by norm_num, by norm_num,
    sample_divFree, sample_momentum, by simp [sampleUHat], by simp [sampleUHat],
    by simp [sampleVHat], by simp [sampleVHat], sample_velocityAmplitudeMeasure_pos,
    sample_solventDeformTotal_pos, ?_, sample_fullDomain_balance.1, sample_fullDomain_balance.2⟩
  simpa [solventIntWork_apply] using sample_solventDeformTotal_pos

/-- Non-vacuity check for electric-work normalization: there exists a nontrivial no-slip
divergence-free mode on `[0, 2]` with `W_e ≠ 0`, satisfying the normalized work balance. -/
theorem exists_nonzero_normalized_noSlip_workBalance :
    ∃ (β Wi k Pe RaE : ℝ) (phiBar : ℝ → ℝ)
      (uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ),
      IsDivergenceFreeModeOn 0 2 k uHat vHat ∧
      SatisfiesLinearizedMomentumOn 0 2 β Wi k Pe RaE phiBar
        uHat vHat pHat phiHat AxxHat AxyHat AyyHat ∧
      electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat ≠ 0 ∧
      0 < electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat ∧
      0 = solventIntWork 0 2 β k uHat vHat /
          electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat +
        polymerIntWork 0 2 β Wi k uHat vHat AxxHat AxyHat AyyHat /
          electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat +
        electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat /
          electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat ∧
      |electricWork 0 2 RaE Pe k phiBar uHat vHat phiHat /
        electricWorkNorm 0 2 RaE Pe k phiBar uHat vHat phiHat| = 1 := by
  refine ⟨1 / 2, 1, 1, 1, 1, samplePhiBar, sampleUHat, sampleVHat, fun _ ↦ 0, samplePhiHat,
    sampleAxxHat, fun _ ↦ 0, sampleAyyHat, sample_divFree, sample_momentum, ?_⟩
  have hWe_ne := sample_electricWork_lt_zero.ne
  set W_e := electricWorkNorm 0 2 1 1 1 samplePhiBar sampleUHat sampleVHat samplePhiHat
  have hWe_pos : 0 < W_e := by simpa [W_e, electricWorkNorm_apply] using abs_pos.mpr hWe_ne
  refine ⟨hWe_ne, hWe_pos, ?_, ?_⟩
  · simpa [zero_div, add_div] using congrArg (· / W_e) sample_fullDomain_balance.2
  · rw [abs_div, abs_of_pos hWe_pos,
      (electricWorkNorm_apply 0 2 1 1 1 samplePhiBar sampleUHat sampleVHat samplePhiHat).symm,
      div_self hWe_pos.ne']

end Papers.arxiv_2610_02474
