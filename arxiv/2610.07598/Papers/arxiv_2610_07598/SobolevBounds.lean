module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FunctionalInequalities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Gagliardo-Nirenberg / Sobolev `L^∞(D)` Bounds

Sharp 1D Gagliardo-Nirenberg `L^∞(D)` inequalities on `D ∈ {ℝ, [0, ∞), [-1, 1]}` for complex
and real functions vanishing on `∂D` or having mean zero on `[-1, 1]`, for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `ySupNorm_sq_le_of_bdry_zero`, `ySupNorm_sq_le_of_bdry_zero_real`:
  `‖g‖_{L^∞(D)}² ≤ ‖g‖_{L²(D)} ‖∂_y g‖_{L²(D)}` when `g|_{∂D} = 0`.
* `ySupNorm_sq_le_two_mul_of_integral_zero_on_channel`,
  `ySupNorm_sq_le_two_mul_of_integral_zero_on_channel_real`:
  `‖g‖_{L^∞[-1,1]}² ≤ 2 ‖g‖_{L²[-1,1]} ‖∂_y g‖_{L²[-1,1]}` for mean-zero functions.
* `ySupNorm_dyFun_sq_le`, `ySupNorm_u01_sq_le`: uniform bounds for `∂_y φ` and `u_0^1` across all
  three domains.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`), Sections 3 and 4, 1D Gagliardo-Nirenberg
`L^∞` Sobolev bounds on `ℝ`, `[0, ∞)`, and `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex
open scoped Topology Interval ENNReal

private theorem memLp_ofReal_t {D : VerticalDomain} {g : ℝ → ℝ} (hg : MemLp g 2 D.measure) :
    MemLp (fun y ↦ (g y : ℂ)) 2 D.measure :=
  Complex.ofRealCLM.comp_memLp' hg

/-! ### Sharp 1D Gagliardo-Nirenberg `L^∞(D)` Bounds -/

private theorem hasDerivAt_norm_sq_c {g : ℝ → ℂ} {y : ℝ} (hg : DifferentiableAt ℝ g y) :
    HasDerivAt (fun z ↦ ‖g z‖ ^ 2) (2 * (g y * starRingEnd ℂ (dyFun g y)).re) y := by
  have hfn : (fun z ↦ ‖g z‖ ^ 2) = ⇑Complex.reCLM ∘ fun z ↦ g z * starRingEnd ℂ (g z) := by
    ext z
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.mul_conj']
    norm_cast
  rw [hfn]
  have hconj : HasDerivAt (fun z ↦ starRingEnd ℂ (g z)) (starRingEnd ℂ (dyFun g y)) y := by
    rw [dyFun_apply]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hg.hasDerivAt
  have hmul : HasDerivAt (fun z ↦ g z * starRingEnd ℂ (g z))
      (dyFun g y * starRingEnd ℂ (g y) + g y * starRingEnd ℂ (dyFun g y)) y :=
    (hg.hasDerivAt.mul hconj).congr_deriv (by rw [dyFun_apply g y])
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hmul).congr_deriv ?_
  simp only [Complex.reCLM_apply]
  have hconj' : dyFun g y * starRingEnd ℂ (g y) =
      starRingEnd ℂ (g y * starRingEnd ℂ (dyFun g y)) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hconj', Complex.add_re, Complex.conj_re]
  ring

private theorem integrable_norm_mul_norm_dy {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D : VerticalDomain} {f : ℝ → E} {g : ℝ → F}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    Integrable (fun y ↦ ‖f y‖ * ‖g y‖) D.measure :=
  hf.norm.integrable_mul hg.norm

private theorem abs_deriv_norm_sq_le {g : ℝ → ℂ} (y : ℝ) :
    |2 * (g y * starRingEnd ℂ (dyFun g y)).re| ≤ 2 * (‖g y‖ * ‖dyFun g y‖) := by
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  gcongr
  calc
    |(g y * starRingEnd ℂ (dyFun g y)).re|
        ≤ ‖g y * starRingEnd ℂ (dyFun g y)‖ := Complex.abs_re_le_norm _
    _ = ‖g y‖ * ‖dyFun g y‖ := by simp

private theorem integrableOn_norm_sq_deriv_complex {D : VerticalDomain} {g : ℝ → ℂ}
    (hg : MemLp g 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure) :
    Integrable (fun y ↦ 2 * (g y * starRingEnd ℂ (dyFun g y)).re) D.measure := by
  have hint_prod : Integrable (fun y ↦ 2 * (g y * starRingEnd ℂ (dyFun g y))) D.measure :=
    (integrable_mul_conj_of_memLp hg hdy).const_mul 2
  have hre := Complex.reCLM.integrable_comp hint_prod
  simpa [Complex.reCLM_apply, Complex.mul_re] using hre

private theorem norm_sq_le_two_mul_integral_Ioi {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.halfLine.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.halfLine.measure)
    {y : ℝ} (hy : 0 ≤ y) :
    ‖g y‖ ^ 2 ≤ 2 * yNorm .halfLine g * yNorm .halfLine (dyFun g) := by
  have hderiv : ∀ z ∈ Set.Ici y,
      HasDerivAt (fun w ↦ ‖g w‖ ^ 2) (2 * (g z * starRingEnd ℂ (dyFun g z)).re) z :=
    fun z _ ↦ hasDerivAt_norm_sq_c (hg_diff z)
  have hint_sq_half : Integrable (fun w ↦ ‖g w‖ ^ 2) VerticalDomain.halfLine.measure :=
    integrable_norm_sq_of_memLp hg
  have hint_deriv_half :
      Integrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
        VerticalDomain.halfLine.measure :=
    integrableOn_norm_sq_deriv_complex hg hdy
  have hsub : Set.Ioi y ⊆ Set.Ici 0 := fun z hz ↦ hy.trans (le_of_lt hz)
  have hint_sq_Ici : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (Set.Ici 0) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_sq_half
  have hint_deriv_Ici :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ici 0) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_deriv_half
  have hint_sq_Ioi : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (Set.Ioi y) volume :=
    hint_sq_Ici.mono_set hsub
  have hint_deriv_Ioi :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ioi y) volume :=
    hint_deriv_Ici.mono_set hsub
  have hlim : Tendsto (fun w ↦ ‖g w‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun z hz ↦ hderiv z (le_of_lt hz)) hint_deriv_Ioi hint_sq_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_deriv_Ioi hlim
  have hIoi_eq : ‖g y‖ ^ 2 =
      -∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re := by
    linarith [hftc]
  have hint_prod_half : Integrable (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖))
      VerticalDomain.halfLine.measure :=
    (integrable_norm_mul_norm_dy hg hdy).const_mul 2
  have hint_prod_Ici :
      IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ici 0) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_prod_half
  have hint_prod_Ioi : IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ioi y) volume :=
    hint_prod_Ici.mono_set hsub
  calc
    ‖g y‖ ^ 2
        = |-∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| := by
            rw [← hIoi_eq, abs_of_nonneg (sq_nonneg _)]
    _ = |∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| := abs_neg _
    _ ≤ ∫ w in Set.Ioi y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖ :=
          norm_integral_le_integral_norm (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
    _ ≤ ∫ w in Set.Ioi y, 2 * (‖g w‖ * ‖dyFun g w‖) := by
          exact setIntegral_mono_on hint_deriv_Ioi.norm hint_prod_Ioi measurableSet_Ioi
            fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
    _ ≤ ∫ w in Set.Ici (0 : ℝ), 2 * (‖g w‖ * ‖dyFun g w‖) := by
          refine setIntegral_mono_set hint_prod_Ici ?_ hsub.eventuallySubset
          exact ae_of_all _ fun w ↦ by positivity
    _ = 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.halfLine.measure := by
          rw [← VerticalDomain.domainSet_halfLine, ← VerticalDomain.measure_def,
            integral_const_mul]
    _ ≤ 2 * (yNorm .halfLine g * yNorm .halfLine (dyFun g)) := by
          gcongr
          exact integral_norm_mul_le_yNorm_mul_yNorm hg hdy
    _ = 2 * yNorm .halfLine g * yNorm .halfLine (dyFun g) := by ring

private theorem norm_sq_le_wholeLine {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.wholeLine.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.wholeLine.measure)
    (y : ℝ) :
    ‖g y‖ ^ 2 ≤ yNorm .wholeLine g * yNorm .wholeLine (dyFun g) := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun w ↦ ‖g w‖ ^ 2) (2 * (g z * starRingEnd ℂ (dyFun g z)).re) z :=
    fun z ↦ hasDerivAt_norm_sq_c (hg_diff z)
  have hint_sq : Integrable (fun w ↦ ‖g w‖ ^ 2) volume := by
    have h := integrable_norm_sq_of_memLp hg
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_wholeLine, Measure.restrict_univ] at h
  have hint_deriv : Integrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) volume := by
    have h := integrableOn_norm_sq_deriv_complex hg hdy
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_wholeLine, Measure.restrict_univ] at h
  have hbot : Tendsto (fun w ↦ ‖g w‖ ^ 2) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := y) (fun z _ ↦ hderiv z)
      (hint_deriv.integrableOn (s := Set.Iic y)) (hint_sq.integrableOn (s := Set.Iic y))
  have htop : Tendsto (fun w ↦ ‖g w‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := y) (fun z _ ↦ hderiv z)
      (hint_deriv.integrableOn (s := Set.Ioi y)) (hint_sq.integrableOn (s := Set.Ioi y))
  have hleft := integral_Iic_of_hasDerivAt_of_tendsto' (a := y) (fun z _ ↦ hderiv z)
    (hint_deriv.integrableOn (s := Set.Iic y)) hbot
  have hright := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y) (fun z _ ↦ hderiv z)
    (hint_deriv.integrableOn (s := Set.Ioi y)) htop
  have h2sq : 2 * ‖g y‖ ^ 2 =
      (∫ w in Set.Iic y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) -
        (∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) := by
    linarith [hleft, hright]
  have hint_prod : Integrable (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) volume := by
    have h := (integrable_norm_mul_norm_dy hg hdy).const_mul 2
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_wholeLine, Measure.restrict_univ] at h
  have hint_Iic :
      IntegrableOn (fun w ↦ ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) (Set.Iic y) volume :=
    hint_deriv.norm.integrableOn
  have hint_Ioi :
      IntegrableOn (fun w ↦ ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) (Set.Ioi y) volume :=
    hint_deriv.norm.integrableOn
  have hbound : 2 * ‖g y‖ ^ 2 ≤ 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.wholeLine.measure := by
    calc
      2 * ‖g y‖ ^ 2
          = |(∫ w in Set.Iic y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) -
              (∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re)| := by
                rw [← h2sq, abs_of_nonneg (by positivity)]
      _ ≤ |∫ w in Set.Iic y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| +
            |∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| := abs_sub _ _
      _ ≤ (∫ w in Set.Iic y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) +
            (∫ w in Set.Ioi y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) := by
              gcongr
              · exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
              · exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
      _ ≤ (∫ w in Set.Iic y, 2 * (‖g w‖ * ‖dyFun g w‖)) +
            (∫ w in Set.Ioi y, 2 * (‖g w‖ * ‖dyFun g w‖)) := by
              refine add_le_add ?_ ?_
              · exact setIntegral_mono_on hint_Iic hint_prod.integrableOn measurableSet_Iic
                  fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
              · exact setIntegral_mono_on hint_Ioi hint_prod.integrableOn measurableSet_Ioi
                  fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
      _ = ∫ w in Set.Iic y ∪ Set.Ioi y, 2 * (‖g w‖ * ‖dyFun g w‖) := by
            rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              hint_prod.integrableOn hint_prod.integrableOn]
      _ = 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.wholeLine.measure := by
            rw [Set.Iic_union_Ioi, setIntegral_univ, VerticalDomain.measure_def,
              VerticalDomain.domainSet_wholeLine, Measure.restrict_univ, integral_const_mul]
  have hcs := integral_norm_mul_le_yNorm_mul_yNorm hg hdy
  linarith

private theorem norm_sq_le_halfLine_bdry {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.halfLine.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.halfLine.measure)
    (hbdry : g 0 = 0) {y : ℝ} (hy : 0 ≤ y) :
    ‖g y‖ ^ 2 ≤ yNorm .halfLine g * yNorm .halfLine (dyFun g) := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun w ↦ ‖g w‖ ^ 2) (2 * (g z * starRingEnd ℂ (dyFun g z)).re) z :=
    fun z ↦ hasDerivAt_norm_sq_c (hg_diff z)
  have hint_sq_half : Integrable (fun w ↦ ‖g w‖ ^ 2) VerticalDomain.halfLine.measure :=
    integrable_norm_sq_of_memLp hg
  have hint_deriv_half :
      Integrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
        VerticalDomain.halfLine.measure :=
    integrableOn_norm_sq_deriv_complex hg hdy
  have hint_sq_Ici : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (Set.Ici 0) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_sq_half
  have hint_deriv_Ici :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ici 0) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_deriv_half
  have hsub_Ioi : Set.Ioi y ⊆ Set.Ici 0 := fun z hz ↦ hy.trans (le_of_lt hz)
  have hsub_Ioc : Set.Ioc 0 y ⊆ Set.Ici 0 := fun z hz ↦ le_of_lt hz.1
  have hint_deriv_Ioi :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ioi y) volume :=
    hint_deriv_Ici.mono_set hsub_Ioi
  have hint_deriv_Ioc :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ioc 0 y) volume :=
    hint_deriv_Ici.mono_set hsub_Ioc
  have hint_sq_Ioi : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (Set.Ioi y) volume :=
    hint_sq_Ici.mono_set hsub_Ioi
  have hlim : Tendsto (fun w ↦ ‖g w‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun z _ ↦ hderiv z) hint_deriv_Ioi hint_sq_Ioi
  have hright := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun z _ ↦ hderiv z) hint_deriv_Ioi hlim
  have hint_deriv_0y :
      IntervalIntegrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) volume 0 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact hint_deriv_Ioc
  have hleft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hderiv z) hint_deriv_0y
  rw [hbdry, norm_zero, zero_pow two_ne_zero, sub_zero,
    intervalIntegral.integral_of_le hy] at hleft
  have h2sq : 2 * ‖g y‖ ^ 2 =
      (∫ w in Set.Ioc 0 y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) -
        (∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) := by
    linarith [hleft, hright]
  have hint_prod_half :
      Integrable (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) VerticalDomain.halfLine.measure :=
    (integrable_norm_mul_norm_dy hg hdy).const_mul 2
  have hint_prod_Ici :
      IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ici 0) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_prod_half
  have hint_prod_Ioc : IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ioc 0 y) volume :=
    hint_prod_Ici.mono_set hsub_Ioc
  have hint_prod_Ioi : IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ioi y) volume :=
    hint_prod_Ici.mono_set hsub_Ioi
  have hbound : 2 * ‖g y‖ ^ 2 ≤ 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.halfLine.measure := by
    calc
      2 * ‖g y‖ ^ 2
          = |(∫ w in Set.Ioc 0 y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) -
              (∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re)| := by
                rw [← h2sq, abs_of_nonneg (by positivity)]
      _ ≤ |∫ w in Set.Ioc 0 y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| +
            |∫ w in Set.Ioi y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| := abs_sub _ _
      _ ≤ (∫ w in Set.Ioc 0 y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) +
            (∫ w in Set.Ioi y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) := by
              gcongr
              · exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
              · exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
      _ ≤ (∫ w in Set.Ioc 0 y, 2 * (‖g w‖ * ‖dyFun g w‖)) +
            (∫ w in Set.Ioi y, 2 * (‖g w‖ * ‖dyFun g w‖)) := by
              refine add_le_add ?_ ?_
              · exact setIntegral_mono_on hint_deriv_Ioc.norm hint_prod_Ioc measurableSet_Ioc
                  fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
              · exact setIntegral_mono_on hint_deriv_Ioi.norm hint_prod_Ioi measurableSet_Ioi
                  fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
      _ = ∫ w in Set.Ioc 0 y ∪ Set.Ioi y, 2 * (‖g w‖ * ‖dyFun g w‖) := by
            refine (setIntegral_union ?_ measurableSet_Ioi hint_prod_Ioc hint_prod_Ioi).symm
            exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2
      _ = ∫ w in Set.Ioi (0 : ℝ), 2 * (‖g w‖ * ‖dyFun g w‖) := by
            rw [Set.Ioc_union_Ioi_eq_Ioi hy]
      _ = 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.halfLine.measure := by
            rw [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine,
              integral_Ici_eq_integral_Ioi, integral_const_mul]
  have hcs := integral_norm_mul_le_yNorm_mul_yNorm hg hdy
  linarith

private theorem norm_sq_le_channel_bdry {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.channel.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    (hm1 : g (-1) = 0) (hp1 : g 1 = 0) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖g y‖ ^ 2 ≤ yNorm .channel g * yNorm .channel (dyFun g) := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun w ↦ ‖g w‖ ^ 2) (2 * (g z * starRingEnd ℂ (dyFun g z)).re) z :=
    fun z ↦ hasDerivAt_norm_sq_c (hg_diff z)
  have hint_deriv_ch :
      Integrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
        VerticalDomain.channel.measure :=
    integrableOn_norm_sq_deriv_complex hg hdy
  have hint_deriv_Icc :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_deriv_ch
  have hsub1 : Set.Ioc (-1 : ℝ) y ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun z hz ↦ ⟨le_of_lt hz.1, hz.2.trans hy.2⟩
  have hsub2 : Set.Ioc y 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun z hz ↦ ⟨hy.1.trans (le_of_lt hz.1), hz.2⟩
  have hint_deriv1 :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ioc (-1) y) volume :=
    hint_deriv_Icc.mono_set hsub1
  have hint_deriv2 :
      IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) (Set.Ioc y 1) volume :=
    hint_deriv_Icc.mono_set hsub2
  have hint_m1y :
      IntervalIntegrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) volume (-1) y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1]
    exact hint_deriv1
  have hint_y1 :
      IntervalIntegrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) volume y 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2]
    exact hint_deriv2
  have hleft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z) hint_m1y
  have hright := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z) hint_y1
  rw [hm1, norm_zero, zero_pow two_ne_zero, sub_zero,
    intervalIntegral.integral_of_le hy.1] at hleft
  rw [hp1, norm_zero, zero_pow two_ne_zero, zero_sub,
    intervalIntegral.integral_of_le hy.2] at hright
  have h2sq : 2 * ‖g y‖ ^ 2 =
      (∫ w in Set.Ioc (-1) y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) -
        (∫ w in Set.Ioc y 1, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) := by
    linarith [hleft, hright]
  have hint_prod_ch :
      Integrable (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) VerticalDomain.channel.measure :=
    (integrable_norm_mul_norm_dy hg hdy).const_mul 2
  have hint_prod_Icc :
      IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_prod_ch
  have hint_prod1 : IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ioc (-1) y) volume :=
    hint_prod_Icc.mono_set hsub1
  have hint_prod2 : IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Ioc y 1) volume :=
    hint_prod_Icc.mono_set hsub2
  have hbound : 2 * ‖g y‖ ^ 2 ≤ 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.channel.measure := by
    calc
      2 * ‖g y‖ ^ 2
          = |(∫ w in Set.Ioc (-1) y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re) -
              (∫ w in Set.Ioc y 1, 2 * (g w * starRingEnd ℂ (dyFun g w)).re)| := by
                rw [← h2sq, abs_of_nonneg (by positivity)]
      _ ≤ |∫ w in Set.Ioc (-1) y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| +
            |∫ w in Set.Ioc y 1, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| := abs_sub _ _
      _ ≤ (∫ w in Set.Ioc (-1) y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) +
            (∫ w in Set.Ioc y 1, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖) := by
              gcongr
              · exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
              · exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
      _ ≤ (∫ w in Set.Ioc (-1) y, 2 * (‖g w‖ * ‖dyFun g w‖)) +
            (∫ w in Set.Ioc y 1, 2 * (‖g w‖ * ‖dyFun g w‖)) := by
              refine add_le_add ?_ ?_
              · exact setIntegral_mono_on hint_deriv1.norm hint_prod1 measurableSet_Ioc
                  fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
              · exact setIntegral_mono_on hint_deriv2.norm hint_prod2 measurableSet_Ioc
                  fun w _ ↦ (Real.norm_eq_abs _).symm ▸ abs_deriv_norm_sq_le w
      _ = ∫ w in Set.Ioc (-1) y ∪ Set.Ioc y 1, 2 * (‖g w‖ * ‖dyFun g w‖) := by
            refine (setIntegral_union ?_ measurableSet_Ioc hint_prod1 hint_prod2).symm
            exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2.1
      _ = ∫ w in Set.Ioc (-1 : ℝ) 1, 2 * (‖g w‖ * ‖dyFun g w‖) := by
            rw [Set.Ioc_union_Ioc_eq_Ioc hy.1 hy.2]
      _ = 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.channel.measure := by
            rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel,
              setIntegral_congr_set Ioc_ae_eq_Icc, integral_const_mul]
  have hcs := integral_norm_mul_le_yNorm_mul_yNorm hg hdy
  linarith

/-- Sharp 1D Gagliardo-Nirenberg inequality `‖g‖_{L^∞(D)}^2 ≤ ‖g‖_{L²(D)} ‖∂_y g‖_{L²(D)}` with
constant `1` for complex functions `g` vanishing on `∂D` across all three vertical domains `D`. -/
theorem ySupNorm_sq_le_of_bdry_zero {D : VerticalDomain} {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hdy : MemLp (dyFun g) 2 D.measure) (hbdry : ∀ y ∈ D.boundarySet, g y = 0) :
    ySupNorm D g ^ 2 ≤ yNorm D g * yNorm D (dyFun g) := by
  have hnonneg : 0 ≤ Real.sqrt (yNorm D g * yNorm D (dyFun g)) := Real.sqrt_nonneg _
  have hsup : ySupNorm D g ≤ Real.sqrt (yNorm D g * yNorm D (dyFun g)) := by
    refine ySupNorm_le_of_forall_mem hnonneg fun y hy ↦ ?_
    have hsq_le : ‖g y‖ ^ 2 ≤ yNorm D g * yNorm D (dyFun g) := by
      cases D with
      | wholeLine => exact norm_sq_le_wholeLine hg_diff hg hdy y
      | halfLine =>
          rw [VerticalDomain.domainSet_halfLine] at hy
          exact norm_sq_le_halfLine_bdry hg_diff hg hdy (hbdry 0 (by simp)) hy
      | channel =>
          rw [VerticalDomain.domainSet_channel] at hy
          exact norm_sq_le_channel_bdry hg_diff hg hdy
            (hbdry (-1) (by simp)) (hbdry 1 (by simp)) hy
    rw [← Real.sqrt_sq (norm_nonneg (g y))]
    exact Real.sqrt_le_sqrt hsq_le
  calc
    ySupNorm D g ^ 2
        ≤ (Real.sqrt (yNorm D g * yNorm D (dyFun g))) ^ 2 :=
          pow_le_pow_left₀ (ySupNorm_nonneg D g) hsup 2
    _ = yNorm D g * yNorm D (dyFun g) :=
          Real.sq_sqrt (mul_nonneg (yNorm_nonneg D g) (yNorm_nonneg D (dyFun g)))

private theorem dyFun_ofReal_s (g : ℝ → ℝ) :
    dyFun (fun y : ℝ ↦ (g y : ℂ)) = fun y ↦ ((dyFun g y : ℝ) : ℂ) := by
  ext y
  rw [dyFun_apply, dyFun_apply]
  by_cases hd : DifferentiableAt ℝ g y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ (g z : ℂ)) y := fun hc ↦
      hd (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
      Complex.ofReal_zero]

private theorem ySupNorm_ofReal_s (D : VerticalDomain) (g : ℝ → ℝ) :
    ySupNorm D (fun y : ℝ ↦ (g y : ℂ)) = ySupNorm D g := by
  rw [ySupNorm_def, ySupNorm_def]
  congr 1
  by_cases hg : AEStronglyMeasurable g D.measure
  · have hgC : AEStronglyMeasurable (fun y : ℝ ↦ (g y : ℂ)) D.measure :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg
    exact le_antisymm
      (eLpNorm_mono_ae hgC (ae_of_all _ fun y ↦ by simp))
      (eLpNorm_mono_ae hg (ae_of_all _ fun y ↦ by simp))
  · have hgC : ¬ AEStronglyMeasurable (fun y : ℝ ↦ (g y : ℂ)) D.measure := by
      intro hc
      exact hg (Complex.continuous_re.comp_aestronglyMeasurable hc)
    rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hgC]

/-- Sharp 1D Gagliardo-Nirenberg inequality `‖g‖_{L^∞(D)}^2 ≤ ‖g‖_{L²(D)} ‖∂_y g‖_{L²(D)}` with
constant `1` for real functions `g` vanishing on `∂D` across all three vertical domains `D`. -/
theorem ySupNorm_sq_le_of_bdry_zero_real {D : VerticalDomain} {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hdy : MemLp (dyFun g) 2 D.measure) (hbdry : ∀ y ∈ D.boundarySet, g y = 0) :
    ySupNorm D g ^ 2 ≤ yNorm D g * yNorm D (dyFun g) := by
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  have hgC_diff : Differentiable ℝ gC := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).differentiableAt
  have hdyC : MemLp (dyFun gC) 2 D.measure := by
    rw [dyFun_ofReal_s]
    exact memLp_ofReal_t hdy
  have hC := ySupNorm_sq_le_of_bdry_zero hgC_diff (memLp_ofReal_t hg) hdyC
    (fun y hy ↦ by simp [gC, hbdry y hy])
  have hdy_eq : dyFun gC = fun y ↦ ((dyFun g y : ℝ) : ℂ) := dyFun_ofReal_s g
  rw [hdy_eq, ySupNorm_ofReal_s, yNorm_ofReal, yNorm_ofReal] at hC
  exact hC

private theorem channel_norm_sq_le_of_zero_real {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.channel.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1) (hzero : g y₀ = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖g y‖ ^ 2 ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun w ↦ g w ^ 2) (2 * (g z * dyFun g z)) z := by
    intro z
    have hmul := (hg_diff z).hasDerivAt.mul (hg_diff z).hasDerivAt
    have hsq : (fun w ↦ g w ^ 2) = fun w ↦ g w * g w := funext fun w ↦ sq (g w)
    rw [hsq]
    refine hmul.congr_deriv ?_
    rw [dyFun_apply]
    ring
  have hint_deriv_ch :
      Integrable (fun w ↦ 2 * (g w * dyFun g w)) VerticalDomain.channel.measure :=
    (integrable_mul_of_memLp_real hg hdy).const_mul 2
  have hint_deriv_Icc :
      IntegrableOn (fun w ↦ 2 * (g w * dyFun g w)) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_deriv_ch
  have hset_uIoc : Set.uIoc y₀ y ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    rcases Set.mem_uIoc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hy₀.1.trans (le_of_lt h1), h2.trans hy.2⟩
    · exact ⟨hy.1.trans (le_of_lt h1), h2.trans hy₀.2⟩
  have hint_uIcc : IntervalIntegrable (fun w ↦ 2 * (g w * dyFun g w)) volume y₀ y := by
    rcases le_total y₀ y with hle | hle
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact hint_deriv_Icc.mono_set (fun z hz ↦ ⟨hy₀.1.trans (le_of_lt hz.1), hz.2.trans hy.2⟩)
    · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hle |>.mpr ?_).symm
      exact hint_deriv_Icc.mono_set (fun z hz ↦ ⟨hy.1.trans (le_of_lt hz.1), hz.2.trans hy₀.2⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z) hint_uIcc
  rw [hzero, zero_pow two_ne_zero, sub_zero] at hftc
  have hint_prod_ch :
      Integrable (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) VerticalDomain.channel.measure :=
    (integrable_norm_mul_norm_dy hg hdy).const_mul 2
  have hint_prod_Icc :
      IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_prod_ch
  have hint_deriv_uIoc :
      IntegrableOn (fun w ↦ ‖2 * (g w * dyFun g w)‖) (Set.uIoc y₀ y) volume :=
    (hint_deriv_Icc.mono_set hset_uIoc).norm
  have hint_prod_uIoc :
      IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.uIoc y₀ y) volume :=
    hint_prod_Icc.mono_set hset_uIoc
  calc
    ‖g y‖ ^ 2 = |g y ^ 2| := by rw [Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)]
    _ = |∫ w in y₀..y, 2 * (g w * dyFun g w)| := by rw [hftc]
    _ ≤ ∫ w in Set.uIoc y₀ y, ‖2 * (g w * dyFun g w)‖ := by
          rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
          rcases le_total y₀ y with hle | hle
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), one_smul]
            exact norm_integral_le_integral_norm (f := fun w ↦ 2 * (g w * dyFun g w))
          · by_cases heq : y₀ ≤ y
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim), one_smul]
              exact norm_integral_le_integral_norm (f := fun w ↦ 2 * (g w * dyFun g w))
            · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
              calc
                |(-1 : ℝ) • ∫ w in Set.uIoc y₀ y, 2 * (g w * dyFun g w)|
                    = |∫ w in Set.uIoc y₀ y, 2 * (g w * dyFun g w)| := by simp
                _ ≤ ∫ w in Set.uIoc y₀ y, ‖2 * (g w * dyFun g w)‖ :=
                      norm_integral_le_integral_norm (f := fun w ↦ 2 * (g w * dyFun g w))
    _ ≤ ∫ w in Set.uIoc y₀ y, 2 * (‖g w‖ * ‖dyFun g w‖) := by
          refine setIntegral_mono_on hint_deriv_uIoc hint_prod_uIoc measurableSet_uIoc fun w _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul, Real.norm_eq_abs,
            Real.norm_eq_abs]
    _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, 2 * (‖g w‖ * ‖dyFun g w‖) := by
          refine setIntegral_mono_set hint_prod_Icc ?_ hset_uIoc.eventuallySubset
          exact ae_of_all _ fun w ↦ by positivity
    _ = 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.channel.measure := by
          rw [← VerticalDomain.domainSet_channel, ← VerticalDomain.measure_def,
            integral_const_mul]
    _ ≤ 2 * (yNorm .channel g * yNorm .channel (dyFun g)) := by
          gcongr
          exact integral_norm_mul_le_yNorm_mul_yNorm hg hdy
    _ = 2 * yNorm .channel g * yNorm .channel (dyFun g) := by ring

private theorem exists_zero_on_channel_of_integral_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hint : ∫ y in Set.Icc (-1 : ℝ) 1, g y = 0) :
    ∃ y₀ ∈ Set.Icc (-1 : ℝ) 1, g y₀ = 0 := by
  by_contra hnone
  push Not at hnone
  have hpos_or_neg : (∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 < g y) ∨
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, g y < 0) := by
    by_cases h0 : 0 < g 0
    · left
      intro y hy
      rcases lt_or_gt_of_ne (hnone y hy) with hlt | hgt
      · exfalso
        have hivt := intermediate_value_uIcc (a := y) (b := 0) hg_cont.continuousOn
        obtain ⟨z, hz, hgz⟩ := hivt (Set.mem_uIcc.mpr (Or.inl ⟨hlt.le, h0.le⟩))
        have hz_icc : z ∈ Set.Icc (-1 : ℝ) 1 := by
          rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hy.1.trans h1, h2.trans (by norm_num)⟩
          · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h1, h2.trans hy.2⟩
        exact hnone z hz_icc hgz
      · exact hgt
    · have h0lt : g 0 < 0 := lt_of_le_of_ne (le_of_not_gt h0) (hnone 0 (by norm_num))
      right
      intro y hy
      rcases lt_or_gt_of_ne (hnone y hy) with hlt | hgt
      · exact hlt
      · exfalso
        have hivt := intermediate_value_uIcc (a := y) (b := 0) hg_cont.continuousOn
        obtain ⟨z, hz, hgz⟩ := hivt (Set.mem_uIcc.mpr (Or.inr ⟨h0lt.le, hgt.le⟩))
        have hz_icc : z ∈ Set.Icc (-1 : ℝ) 1 := by
          rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hy.1.trans h1, h2.trans (by norm_num)⟩
          · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h1, h2.trans hy.2⟩
        exact hnone z hz_icc hgz
  rcases hpos_or_neg with hpos | hneg
  · have hpos_int : 0 < ∫ y in Set.Icc (-1 : ℝ) 1, g y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Function.support g ∩ Set.Icc (-1 : ℝ) 1 := fun y hy ↦
          ⟨Function.mem_support.mpr (hpos y hy).ne', hy⟩
        calc
          0 < volume (Set.Icc (-1 : ℝ) 1) := by simp
          _ ≤ volume (Function.support g ∩ Set.Icc (-1 : ℝ) 1) := measure_mono hsub
      · exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ (hpos y hy).le
      · exact hg_cont.integrableOn_Icc
    linarith
  · have hneg_int : 0 < ∫ y in Set.Icc (-1 : ℝ) 1, (-g y) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Function.support (-g) ∩ Set.Icc (-1 : ℝ) 1 := fun y hy ↦
          ⟨Function.mem_support.mpr (neg_pos.mpr (hneg y hy)).ne', hy⟩
        calc
          0 < volume (Set.Icc (-1 : ℝ) 1) := by simp
          _ ≤ volume (Function.support (-g) ∩ Set.Icc (-1 : ℝ) 1) := measure_mono hsub
      · exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ (neg_pos.mpr (hneg y hy)).le
      · exact hg_cont.neg.integrableOn_Icc
    rw [integral_neg, hint, neg_zero] at hneg_int
    exact lt_irrefl 0 hneg_int

/-- Channel 1D Gagliardo-Nirenberg bound `‖g‖_{L^∞[-1,1]}^2 ≤ 2 ‖g‖_{L²[-1,1]} ‖∂_y g‖_{L²[-1,1]}`
for mean-zero real functions on `[-1, 1]`. -/
theorem ySupNorm_sq_le_two_mul_of_integral_zero_on_channel_real {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.channel.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    (hmean : ∫ y, g y ∂VerticalDomain.channel.measure = 0) :
    ySupNorm .channel g ^ 2 ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hmean
  obtain ⟨y₀, hy₀, hzero⟩ := exists_zero_on_channel_of_integral_zero hg_diff.continuous hmean
  have hnonneg : 0 ≤ Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g)) :=
    Real.sqrt_nonneg _
  have hsup : ySupNorm .channel g ≤
      Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g)) := by
    refine ySupNorm_le_of_forall_mem hnonneg fun y hy ↦ ?_
    rw [VerticalDomain.domainSet_channel] at hy
    rw [← Real.sqrt_sq (norm_nonneg (g y))]
    exact Real.sqrt_le_sqrt (channel_norm_sq_le_of_zero_real hg_diff hg hdy hy₀ hzero hy)
  calc
    ySupNorm .channel g ^ 2
        ≤ (Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g))) ^ 2 :=
          pow_le_pow_left₀ (ySupNorm_nonneg .channel g) hsup 2
    _ = 2 * yNorm .channel g * yNorm .channel (dyFun g) :=
          Real.sq_sqrt (by positivity [yNorm_nonneg .channel g, yNorm_nonneg .channel (dyFun g)])

private theorem memLp_re_channel {g : ℝ → ℂ} (hg : MemLp g 2 VerticalDomain.channel.measure) :
    MemLp (fun y ↦ (g y).re) 2 VerticalDomain.channel.measure :=
  Complex.reCLM.comp_memLp' hg

private theorem memLp_im_channel {g : ℝ → ℂ} (hg : MemLp g 2 VerticalDomain.channel.measure) :
    MemLp (fun y ↦ (g y).im) 2 VerticalDomain.channel.measure :=
  Complex.imCLM.comp_memLp' hg

private theorem dyFun_re_eq {g : ℝ → ℂ} (hg_diff : Differentiable ℝ g) :
    dyFun (fun y ↦ (g y).re) = fun y ↦ (dyFun g y).re := by
  ext y
  rw [dyFun_apply, dyFun_apply]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).deriv

private theorem dyFun_im_eq {g : ℝ → ℂ} (hg_diff : Differentiable ℝ g) :
    dyFun (fun y ↦ (g y).im) = fun y ↦ (dyFun g y).im := by
  ext y
  rw [dyFun_apply, dyFun_apply]
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).deriv

/-- Channel 1D Gagliardo-Nirenberg bound `‖g‖_{L^∞[-1,1]}^2 ≤ 2 ‖g‖_{L²[-1,1]} ‖∂_y g‖_{L²[-1,1]}`
for mean-zero complex functions on `[-1, 1]`. -/
theorem ySupNorm_sq_le_two_mul_of_integral_zero_on_channel {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.channel.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    (hmean : ∫ y, g y ∂VerticalDomain.channel.measure = 0) :
    ySupNorm .channel g ^ 2 ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by
  let gRe : ℝ → ℝ := fun y ↦ (g y).re
  let gIm : ℝ → ℝ := fun y ↦ (g y).im
  have hg_int : Integrable g VerticalDomain.channel.measure := by
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    exact hg_diff.continuous.integrableOn_Icc
  have hmean_re : ∫ y, gRe y ∂VerticalDomain.channel.measure = 0 := by
    change (∫ y, Complex.reCLM (g y) ∂VerticalDomain.channel.measure) = 0
    rw [Complex.reCLM.integral_comp_comm hg_int, hmean, map_zero]
  have hmean_im : ∫ y, gIm y ∂VerticalDomain.channel.measure = 0 := by
    change (∫ y, Complex.imCLM (g y) ∂VerticalDomain.channel.measure) = 0
    rw [Complex.imCLM.integral_comp_comm hg_int, hmean, map_zero]
  have hre_diff : Differentiable ℝ gRe := fun y ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).differentiableAt
  have him_diff : Differentiable ℝ gIm := fun y ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).differentiableAt
  have hre_mem : MemLp gRe 2 VerticalDomain.channel.measure := memLp_re_channel hg
  have him_mem : MemLp gIm 2 VerticalDomain.channel.measure := memLp_im_channel hg
  have hdyre_mem : MemLp (dyFun gRe) 2 VerticalDomain.channel.measure := by
    rw [dyFun_re_eq hg_diff]; exact memLp_re_channel hdy
  have hdyim_mem : MemLp (dyFun gIm) 2 VerticalDomain.channel.measure := by
    rw [dyFun_im_eq hg_diff]; exact memLp_im_channel hdy
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hmean_re hmean_im
  obtain ⟨yR, hyR, hzR⟩ := exists_zero_on_channel_of_integral_zero hre_diff.continuous hmean_re
  obtain ⟨yI, hyI, hzI⟩ := exists_zero_on_channel_of_integral_zero him_diff.continuous hmean_im
  have hnonneg : 0 ≤ Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g)) :=
    Real.sqrt_nonneg _
  have hsup : ySupNorm .channel g ≤
      Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g)) := by
    refine ySupNorm_le_of_forall_mem hnonneg fun y hy ↦ ?_
    rw [VerticalDomain.domainSet_channel] at hy
    have hbR := channel_norm_sq_le_of_zero_real hre_diff hre_mem hdyre_mem hyR hzR hy
    have hbI := channel_norm_sq_le_of_zero_real him_diff him_mem hdyim_mem hyI hzI hy
    have hnorm_sq : ‖g y‖ ^ 2 = ‖gRe y‖ ^ 2 + ‖gIm y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hsum_g : yNorm .channel gRe ^ 2 + yNorm .channel gIm ^ 2 = yNorm .channel g ^ 2 := by
      rw [sq_yNorm, sq_yNorm, sq_yNorm, yNormSq_def, yNormSq_def, yNormSq_def,
        ← integral_add (integrable_norm_sq_of_memLp hre_mem) (integrable_norm_sq_of_memLp him_mem)]
      congr 1; ext z
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hsum_dy : yNorm .channel (dyFun gRe) ^ 2 + yNorm .channel (dyFun gIm) ^ 2 =
        yNorm .channel (dyFun g) ^ 2 := by
      rw [sq_yNorm, sq_yNorm, sq_yNorm, yNormSq_def, yNormSq_def, yNormSq_def,
        ← integral_add (integrable_norm_sq_of_memLp hdyre_mem)
          (integrable_norm_sq_of_memLp hdyim_mem)]
      congr 1; ext z
      rw [dyFun_re_eq hg_diff, dyFun_im_eq hg_diff, Complex.sq_norm, Complex.normSq_apply,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hcs2 : yNorm .channel gRe * yNorm .channel (dyFun gRe) +
        yNorm .channel gIm * yNorm .channel (dyFun gIm) ≤
        yNorm .channel g * yNorm .channel (dyFun g) := by
      have hpos_prod : 0 ≤ yNorm .channel g * yNorm .channel (dyFun g) :=
        mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)
      have hpos_lhs : 0 ≤ yNorm .channel gRe * yNorm .channel (dyFun gRe) +
          yNorm .channel gIm * yNorm .channel (dyFun gIm) := by
        positivity [yNorm_nonneg .channel gRe, yNorm_nonneg .channel (dyFun gRe),
          yNorm_nonneg .channel gIm, yNorm_nonneg .channel (dyFun gIm)]
      rw [← Real.sqrt_sq hpos_lhs, ← Real.sqrt_sq hpos_prod]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, ← hsum_g, ← hsum_dy]
      nlinarith [sq_nonneg (yNorm .channel gRe * yNorm .channel (dyFun gIm) -
        yNorm .channel gIm * yNorm .channel (dyFun gRe))]
    have hsq_le : ‖g y‖ ^ 2 ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by linarith
    rw [← Real.sqrt_sq (norm_nonneg (g y))]
    exact Real.sqrt_le_sqrt hsq_le
  calc
    ySupNorm .channel g ^ 2
        ≤ (Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g))) ^ 2 :=
          pow_le_pow_left₀ (ySupNorm_nonneg .channel g) hsup 2
    _ = 2 * yNorm .channel g * yNorm .channel (dyFun g) :=
          Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (yNorm_nonneg _ _)) (yNorm_nonneg _ _))

/-- Uniform 1D Gagliardo-Nirenberg bound
`‖∂_y φ‖_{L^∞(D)}^2 ≤ 2 ‖∂_y φ‖_{L²(D)} ‖∂_{yy} φ‖_{L²(D)}`
across all three domains `D` when `φ|_{∂D} = 0`. -/
theorem ySupNorm_dyFun_sq_le {D : VerticalDomain} {φ : ℝ → ℂ}
    (hφ_diff : Differentiable ℝ φ) (hdy_diff : Differentiable ℝ (dyFun φ))
    (hdy : MemLp (dyFun φ) 2 D.measure) (hdyy : MemLp (dyyFun φ) 2 D.measure)
    (hbdry : ∀ y ∈ D.boundarySet, φ y = 0) :
    ySupNorm D (dyFun φ) ^ 2 ≤ 2 * yNorm D (dyFun φ) * yNorm D (dyyFun φ) := by
  have hdy2 : dyFun (dyFun φ) = dyyFun φ := dyFun_dyFun φ
  cases D with
  | wholeLine =>
      have hnonneg : 0 ≤ Real.sqrt (yNorm .wholeLine (dyFun φ) * yNorm .wholeLine (dyyFun φ)) :=
        Real.sqrt_nonneg _
      have h1 : ySupNorm .wholeLine (dyFun φ) ^ 2 ≤
          yNorm .wholeLine (dyFun φ) * yNorm .wholeLine (dyyFun φ) := by
        have hsup : ySupNorm .wholeLine (dyFun φ) ≤
            Real.sqrt (yNorm .wholeLine (dyFun φ) * yNorm .wholeLine (dyyFun φ)) := by
          refine ySupNorm_le_of_forall_mem hnonneg fun y _ ↦ ?_
          rw [← Real.sqrt_sq (norm_nonneg (dyFun φ y))]
          exact Real.sqrt_le_sqrt
            (by simpa [hdy2] using norm_sq_le_wholeLine hdy_diff hdy (hdy2 ▸ hdyy) y)
        calc
          ySupNorm .wholeLine (dyFun φ) ^ 2
              ≤ (Real.sqrt (yNorm .wholeLine (dyFun φ) * yNorm .wholeLine (dyyFun φ))) ^ 2 :=
                pow_le_pow_left₀ (ySupNorm_nonneg _ _) hsup 2
          _ = yNorm .wholeLine (dyFun φ) * yNorm .wholeLine (dyyFun φ) :=
                Real.sq_sqrt (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _))
      linarith [mul_nonneg (yNorm_nonneg .wholeLine (dyFun φ)) (yNorm_nonneg .wholeLine (dyyFun φ))]
  | halfLine =>
      have hnonneg : 0 ≤ Real.sqrt (2 * yNorm .halfLine (dyFun φ) * yNorm .halfLine (dyyFun φ)) :=
        Real.sqrt_nonneg _
      have hsup : ySupNorm .halfLine (dyFun φ) ≤
          Real.sqrt (2 * yNorm .halfLine (dyFun φ) * yNorm .halfLine (dyyFun φ)) := by
        refine ySupNorm_le_of_forall_mem hnonneg fun y hy ↦ ?_
        rw [VerticalDomain.domainSet_halfLine] at hy
        rw [← Real.sqrt_sq (norm_nonneg (dyFun φ y))]
        exact Real.sqrt_le_sqrt
          (by simpa [hdy2] using norm_sq_le_two_mul_integral_Ioi hdy_diff hdy (hdy2 ▸ hdyy) hy)
      calc
        ySupNorm .halfLine (dyFun φ) ^ 2
            ≤ (Real.sqrt (2 * yNorm .halfLine (dyFun φ) * yNorm .halfLine (dyyFun φ))) ^ 2 :=
              pow_le_pow_left₀ (ySupNorm_nonneg _ _) hsup 2
        _ = 2 * yNorm .halfLine (dyFun φ) * yNorm .halfLine (dyyFun φ) :=
              Real.sq_sqrt
                (mul_nonneg (mul_nonneg zero_le_two (yNorm_nonneg _ _)) (yNorm_nonneg _ _))
  | channel =>
      have hint_dy : Integrable (dyFun φ) VerticalDomain.channel.measure := by
        rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
        exact hdy_diff.continuous.integrableOn_Icc
      have hφ_int : Integrable φ VerticalDomain.channel.measure := by
        rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
        exact hφ_diff.continuous.integrableOn_Icc
      have h_eq : dyFun φ = deriv φ := funext fun y ↦ dyFun_apply φ y
      have hmean : ∫ y, dyFun φ y ∂VerticalDomain.channel.measure = 0 := by
        rw [h_eq]
        exact integral_deriv_eq_zero_of_bdry hφ_diff hφ_int (h_eq ▸ hint_dy) hbdry
      simpa [hdy2] using ySupNorm_sq_le_two_mul_of_integral_zero_on_channel hdy_diff hdy
        (hdy2 ▸ hdyy) hmean

/-- Uniform 1D Gagliardo-Nirenberg bound
`‖u_0^1‖_{L^∞(D)}^2 ≤ 2 ‖u_0^1‖_{L²(D)} ‖∂_y u_0^1‖_{L²(D)}`
across all three domains `D` when `u_0^1 = -∂_y φ_0` on `D` and `φ_0|_{∂D} = 0`. -/
theorem ySupNorm_u01_sq_le {D : VerticalDomain} {u₀₁ φ₀ : ℝ → ℝ}
    (hu_diff : Differentiable ℝ u₀₁) (hφ_diff : Differentiable ℝ φ₀)
    (hu : MemLp u₀₁ 2 D.measure) (hdyu : MemLp (dyFun u₀₁) 2 D.measure)
    (heq : ∀ y ∈ D.domainSet, u₀₁ y = -dyFun φ₀ y)
    (hbdry : ∀ y ∈ D.boundarySet, φ₀ y = 0) :
    ySupNorm D u₀₁ ^ 2 ≤ 2 * yNorm D u₀₁ * yNorm D (dyFun u₀₁) := by
  let uC : ℝ → ℂ := fun y ↦ (u₀₁ y : ℂ)
  have huC_diff : Differentiable ℝ uC := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hu_diff y).hasDerivAt).differentiableAt
  have hdyuC : MemLp (dyFun uC) 2 D.measure := by
    rw [dyFun_ofReal_s]
    exact memLp_ofReal_t hdyu
  cases D with
  | wholeLine =>
      have hnonneg : 0 ≤ Real.sqrt (yNorm .wholeLine uC * yNorm .wholeLine (dyFun uC)) :=
        Real.sqrt_nonneg _
      have h1 : ySupNorm .wholeLine uC ^ 2 ≤ yNorm .wholeLine uC * yNorm .wholeLine (dyFun uC) := by
        have hsup : ySupNorm .wholeLine uC ≤
            Real.sqrt (yNorm .wholeLine uC * yNorm .wholeLine (dyFun uC)) := by
          refine ySupNorm_le_of_forall_mem hnonneg fun y _ ↦ ?_
          rw [← Real.sqrt_sq (norm_nonneg (uC y))]
          exact Real.sqrt_le_sqrt (norm_sq_le_wholeLine huC_diff (memLp_ofReal_t hu) hdyuC y)
        calc
          ySupNorm .wholeLine uC ^ 2
              ≤ (Real.sqrt (yNorm .wholeLine uC * yNorm .wholeLine (dyFun uC))) ^ 2 :=
                pow_le_pow_left₀ (ySupNorm_nonneg _ _) hsup 2
          _ = yNorm .wholeLine uC * yNorm .wholeLine (dyFun uC) :=
                Real.sq_sqrt (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _))
      rw [ySupNorm_ofReal_s, yNorm_ofReal, dyFun_ofReal_s, yNorm_ofReal] at h1
      linarith [mul_nonneg (yNorm_nonneg .wholeLine u₀₁) (yNorm_nonneg .wholeLine (dyFun u₀₁))]
  | halfLine =>
      have hnonneg : 0 ≤ Real.sqrt (2 * yNorm .halfLine uC * yNorm .halfLine (dyFun uC)) :=
        Real.sqrt_nonneg _
      have hsup : ySupNorm .halfLine uC ≤
          Real.sqrt (2 * yNorm .halfLine uC * yNorm .halfLine (dyFun uC)) := by
        refine ySupNorm_le_of_forall_mem hnonneg fun y hy ↦ ?_
        rw [VerticalDomain.domainSet_halfLine] at hy
        rw [← Real.sqrt_sq (norm_nonneg (uC y))]
        exact Real.sqrt_le_sqrt
          (norm_sq_le_two_mul_integral_Ioi huC_diff (memLp_ofReal_t hu) hdyuC hy)
      have h1 : ySupNorm .halfLine uC ^ 2 ≤
          2 * yNorm .halfLine uC * yNorm .halfLine (dyFun uC) := by
        have hpos : 0 ≤ 2 * yNorm .halfLine uC * yNorm .halfLine (dyFun uC) :=
          mul_nonneg (mul_nonneg zero_le_two (yNorm_nonneg _ _)) (yNorm_nonneg _ _)
        calc
          ySupNorm .halfLine uC ^ 2
              ≤ (Real.sqrt (2 * yNorm .halfLine uC * yNorm .halfLine (dyFun uC))) ^ 2 :=
                pow_le_pow_left₀ (ySupNorm_nonneg _ _) hsup 2
          _ = 2 * yNorm .halfLine uC * yNorm .halfLine (dyFun uC) := Real.sq_sqrt hpos
      rw [dyFun_ofReal_s] at h1
      rw [ySupNorm_ofReal_s, yNorm_ofReal, yNorm_ofReal] at h1
      exact h1
  | channel =>
      have hint_u : Integrable u₀₁ VerticalDomain.channel.measure := by
        rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
        exact hu_diff.continuous.integrableOn_Icc
      have hint_dyφ : Integrable (dyFun φ₀) VerticalDomain.channel.measure := by
        refine hint_u.neg.congr ?_
        rw [VerticalDomain.measure_def]
        filter_upwards [ae_restrict_mem VerticalDomain.channel.measurableSet_domainSet] with y hy
        change -u₀₁ y = dyFun φ₀ y
        rw [heq y hy, neg_neg]
      have hφ_int : Integrable φ₀ VerticalDomain.channel.measure := by
        rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
        exact hφ_diff.continuous.integrableOn_Icc
      have h_eq : dyFun φ₀ = deriv φ₀ := funext fun y ↦ dyFun_apply φ₀ y
      have hmean_φ : ∫ y, dyFun φ₀ y ∂VerticalDomain.channel.measure = 0 := by
        rw [h_eq]
        exact integral_deriv_eq_zero_of_bdry hφ_diff hφ_int (h_eq ▸ hint_dyφ) hbdry
      have hmean_u : ∫ y, u₀₁ y ∂VerticalDomain.channel.measure = 0 := by
        have hcongr : ∫ y, u₀₁ y ∂VerticalDomain.channel.measure =
            ∫ y, (-dyFun φ₀ y) ∂VerticalDomain.channel.measure := by
          rw [VerticalDomain.measure_def]
          refine setIntegral_congr_fun VerticalDomain.channel.measurableSet_domainSet fun y hy ↦ ?_
          exact heq y hy
        rw [hcongr, integral_neg, hmean_φ, neg_zero]
      exact ySupNorm_sq_le_two_mul_of_integral_zero_on_channel_real hu_diff hu hdyu hmean_u

end Papers.arxiv_2610_07598
