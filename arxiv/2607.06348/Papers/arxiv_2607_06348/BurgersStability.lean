module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Jimenez, Svitlana Mayboroda, Pavlos
   Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez, "Physics-Informed
   Neural Embeddings of PDE Solution Families", arXiv:2607.06348 (v1),
   https://arxiv.org/abs/2607.06348v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_06348.BurgersCounterexample
public import Papers.arxiv_2607_06348.HardyBound

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.Compact

/-!
# Parabolic `H¹_x` Stability, Positive-Time Window Bounds, and Full-Cylinder Space-Time Hardy

This module proves from first principles the unweighted parabolic `H¹_x` stability estimate for the
viscous Burgers equation on `(xMin, xMax) × (0, T)`, the unconditional space-time quotient bound on
positive-time windows `D_τ = (xMin, xMax) × (τ, T)` (`0 < τ < T`), and the full-cylinder `[0, T]`
space-time Hardy bound via mixed derivatives `∂_t ∂_x z` for `arXiv:2607.06348v1`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06348.burgers_parabolic_h1_stability`: first-principles unweighted parabolic
  `H¹_x` stability bound `‖∂_x(ψ - ψ̂)‖_{L²((xMin, xMax) × (0, T))} ≤ K_{H¹} (√ε + √ε̂)`.
* `Papers.arxiv_2607_06348.quotientFactor_l2_le_burgers_window`: unconditional `L²(D_τ)` quotient
  measurability, square-integrability, and norm bound on `(xMin, xMax) × (τ, T)` (`0 < τ < T`).
* `Papers.arxiv_2607_06348.time_weighted_dx_l2_le_mixed_deriv`: temporal Hardy bound
  `‖∂_x z / (1 - exp(-t))‖_{L²(D)} ≤ (2 T / (1 - exp(-T))) ‖∂_t ∂_x z‖_{L²(D)}` on `(0, T)`.
* `Papers.arxiv_2607_06348.quotientFactor_l2_le_full_cylinder_time_hardy`: full-cylinder `[0, T]`
  space-time Hardy bound on `Q_F z` controlled by `‖∂_t ∂_x z‖_{L²(D)}`.

## Source correspondence

* `paper_NCA.tex` (`\label{Appendix2}`, `arXiv:2607.06348v1`):
  * Lines 1255–1278: `burgers_parabolic_h1_stability`, `quotientFactor_l2_le_burgers_window`,
    `time_weighted_dx_l2_le_mixed_deriv`, `quotientFactor_l2_le_full_cylinder_time_hardy`.

## Formalization Notes

* Appendix D (`paper_NCA.tex`, lines 1257–1270): replaces the refuted singular-time `H¹_x` claim
  down to `t = 0` (`not_singular_time_h1_stability_bound` in `BurgersCounterexample`) with the
  proven unweighted parabolic `H¹_x` stability theorem, the unconditional positive-time window
  quotient estimate on `(xMin, xMax) × (τ, T)` (`0 < τ < T`), and the full-cylinder `[0, T]`
  space-time Hardy bound via `∂_t ∂_x z`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_06348

open MeasureTheory Set Filter
open scoped Topology ContDiff

private theorem integrable_finset_sum_bs {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_bs {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_bs s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### 1. First-principles unweighted parabolic `H¹_x` stability & positive-time window bound -/

/-- **Unweighted Parabolic `H¹_x` Stability for the Viscous Burgers Equation**:
For two `C²` `n`-head fields `ψ, ψ_hat : ℝ × ℝ → Fin n → ℝ` on `[xMin, xMax] × [0, T]`
(`xMin < xMax`, `T > 0`, viscosity `ν > 0`) sharing the same boundary values at `xMin, xMax` and
initial values at `t = 0`, with uniform bounds `|ψ| ≤ M_ψ` and `|∂_x ψ_hat| ≤ M_ψhat_x` on
`(xMin, xMax) × (0, T)`, spatial integration by parts and an exponential integrating factor yield
`‖∂_x(ψ - ψ̂)‖_{L²((xMin, xMax) × (0, T))} ≤ K_{H¹} (√ε + √ε̂)` with
`K_{H¹} = parabolicH1Const ν T M_ψ M_ψhat_x`. -/
theorem burgers_parabolic_h1_stability {n : ℕ} {ν xMin xMax T M_ψ M_ψhat_x : ℝ}
    (hν : 0 < ν) (hx : xMin < xMax) (hT : 0 < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i))
    (hψ_hat : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ_hat ξ i))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hM_ψ : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, t) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv ψ_hat (x, t) i| ≤ M_ψhat_x) :
    continuumL2Norm (cylinderMeasure xMin xMax 0 T)
        (spatialDeriv (fun ξ i ↦ ψ ξ i - ψ_hat ξ i)) ≤
      parabolicH1Const ν T M_ψ M_ψhat_x *
        (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
          Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by
  let z : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ ψ ξ i - ψ_hat ξ i
  have hz_cd : ∀ i, ContDiff ℝ 2 (fun ξ ↦ z ξ i) := fun i ↦ (hψ i).sub (hψ_hat i)
  let f : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ burgersResidual ν ψ ξ i - burgersResidual ν ψ_hat ξ i
  let γ : ℝ := M_ψ ^ 2 / ν + 2 * M_ψhat_x + 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  let μx : Measure ℝ := volume.restrict (Ioo xMin xMax)
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let volD : Measure (ℝ × ℝ) := cylinderMeasure xMin xMax 0 T
  have hcoord : ∀ i : Fin n,
      ν * Real.exp (-γ * T) * (∫ ξ, (spatialDeriv z ξ i) ^ 2 ∂volD) ≤
        ∫ ξ, (f ξ i) ^ 2 ∂volD := by
    intro i
    let g : ℝ × ℝ → ℝ := fun ξ ↦
      Real.exp (-γ * ξ.2) * (-γ * (z ξ i) ^ 2 + 2 * z ξ i * timeDeriv z ξ i)
    have hz_cont : Continuous (fun ξ ↦ z ξ i) := (hz_cd i).continuous
    have hzt_cont : Continuous (fun ξ ↦ timeDeriv z ξ i) :=
      (contDiff_one_timeDeriv hz_cd i).continuous
    have hzx_cont : Continuous (fun ξ ↦ spatialDeriv z ξ i) :=
      (contDiff_one_spatialDeriv hz_cd i).continuous
    have hzxx_cont : Continuous (fun ξ ↦ spatialSecondDeriv z ξ i) :=
      continuous_spatialSecondDeriv hz_cd i
    have hf_cont : Continuous (fun ξ ↦ f ξ i) :=
      (continuous_burgersResidual ν hψ i).sub (continuous_burgersResidual ν hψ_hat i)
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        ((continuous_const.mul (hz_cont.pow 2)).add
          ((continuous_const.mul hz_cont).mul hzt_cont))
    have hg_int : Integrable g volD := integrable_cylinder_of_continuousOn hg_cont.continuousOn
    have hzx2_int : Integrable (fun ξ ↦ (spatialDeriv z ξ i) ^ 2) volD :=
      integrable_cylinder_of_continuousOn (hzx_cont.pow 2).continuousOn
    have hf2_int : Integrable (fun ξ ↦ (f ξ i) ^ 2) volD :=
      integrable_cylinder_of_continuousOn (hf_cont.pow 2).continuousOn
    have htime_nonneg : ∀ x ∈ Ioo xMin xMax, 0 ≤ ∫ t, g (x, t) ∂μt := by
      intro x hx_in
      let G : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * (z (x, t) i) ^ 2
      have hG_cont : ContinuousOn G (Icc 0 T) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((hz_cont.comp (continuous_const.prodMk continuous_id)).pow 2)).continuousOn
      have hG_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt G (g (x, t)) t := by
        intro t _
        have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s))
            (Real.exp (-γ * t) * (-γ)) t := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (Real.hasDerivAt_exp (-γ * t)).comp t ((hasDerivAt_id t).const_mul (-γ))
        have hd_z : HasDerivAt (fun s ↦ z (x, s) i) (timeDeriv z (x, t) i) t :=
          hasDerivAt_time_of_contDiff hz_cd x t i
        have hd_z2 : HasDerivAt (fun s ↦ (z (x, s) i) ^ 2)
            (2 * z (x, t) i * timeDeriv z (x, t) i) t := by
          have heq : (fun s ↦ (z (x, s) i) ^ 2) = fun s ↦ z (x, s) i * z (x, s) i := by
            ext s; ring
          rw [heq]
          exact (hd_z.mul hd_z).congr_deriv (by ring)
        refine (hd_exp.mul hd_z2).congr_deriv ?_
        dsimp only [g]
        ring
      have hg_ii : IntervalIntegrable (fun t ↦ g (x, t)) volume 0 T :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hG_cont
        hG_deriv hg_ii
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
      dsimp only [μt]
      rw [hftc]
      have hz0 : z (x, 0) i = 0 := sub_eq_zero.mpr (hic x (Ioo_subset_Icc_self hx_in) i)
      dsimp only [G]
      rw [hz0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hint_g_nonneg : 0 ≤ ∫ ξ, g ξ ∂volD := by
      dsimp only [volD]
      rw [cylinderMeasure_def, integral_prod g hg_int]
      exact setIntegral_nonneg measurableSet_Ioo htime_nonneg
    have hspatial_le : ∀ t ∈ Ioo 0 T,
        ∫ x, g (x, t) ∂μx ≤
          -ν * Real.exp (-γ * T) * (∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx) +
            ∫ x, (f (x, t) i) ^ 2 ∂μx := by
      intro t ht_in
      let Hx : ℝ → ℝ := fun x ↦ z (x, t) i * spatialDeriv z (x, t) i
      let hx_d : ℝ → ℝ := fun x ↦
        z (x, t) i * spatialSecondDeriv z (x, t) i + (spatialDeriv z (x, t) i) ^ 2
      have hHx_cont : ContinuousOn Hx (Icc xMin xMax) :=
        ((hz_cont.comp (continuous_id.prodMk continuous_const)).mul
          (hzx_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
      have hHx_deriv : ∀ x ∈ Ioo xMin xMax, HasDerivAt Hx (hx_d x) x := by
        intro x _
        have hd1 := hasDerivAt_space_of_contDiff hz_cd x t i
        have hd2 := hasDerivAt_space_second_of_contDiff hz_cd x t i
        refine (hd1.mul hd2).congr_deriv ?_
        dsimp only [hx_d]
        ring
      have hhxd_cont : Continuous hx_d :=
        ((hz_cont.comp (continuous_id.prodMk continuous_const)).mul
          (hzxx_cont.comp (continuous_id.prodMk continuous_const))).add
          ((hzx_cont.comp (continuous_id.prodMk continuous_const)).pow 2)
      have hhxd_ii : IntervalIntegrable hx_d volume xMin xMax :=
        hhxd_cont.intervalIntegrable xMin xMax
      have hftc_x := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hHx_cont
        hHx_deriv hhxd_ii
      rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo] at hftc_x
      have hz_min : z (xMin, t) i = 0 :=
        sub_eq_zero.mpr (hbc_min t (Ioo_subset_Icc_self ht_in) i)
      have hz_max : z (xMax, t) i = 0 :=
        sub_eq_zero.mpr (hbc_max t (Ioo_subset_Icc_self ht_in) i)
      have hHx_zero : ∫ x, hx_d x ∂μx = 0 := by
        dsimp only [μx]
        rw [hftc_x]
        simp [Hx, hz_min, hz_max]
      have hpde_pt : ∀ x ∈ Ioo xMin xMax,
          g (x, t) ≤ Real.exp (-γ * t) * (2 * ν * hx_d x) +
            Real.exp (-γ * t) * (-ν * (spatialDeriv z (x, t) i) ^ 2 + (f (x, t) i) ^ 2) := by
        intro x hx_in
        have hzt_eq : timeDeriv z (x, t) i =
            timeDeriv ψ (x, t) i - timeDeriv ψ_hat (x, t) i := by
          have hd := (hasDerivAt_time_of_contDiff hψ x t i).sub
            (hasDerivAt_time_of_contDiff hψ_hat x t i)
          exact (hasDerivAt_time_of_contDiff hz_cd x t i).unique hd
        have hzx_eq : spatialDeriv z (x, t) i =
            spatialDeriv ψ (x, t) i - spatialDeriv ψ_hat (x, t) i := by
          have hd := (hasDerivAt_space_of_contDiff hψ x t i).sub
            (hasDerivAt_space_of_contDiff hψ_hat x t i)
          exact (hasDerivAt_space_of_contDiff hz_cd x t i).unique hd
        have hzxx_eq : spatialSecondDeriv z (x, t) i =
            spatialSecondDeriv ψ (x, t) i - spatialSecondDeriv ψ_hat (x, t) i := by
          have hfun : (fun y ↦ deriv (fun w ↦ z (w, t) i) y) =
              fun y ↦ spatialDeriv ψ (y, t) i - spatialDeriv ψ_hat (y, t) i := by
            ext y
            have hd := (hasDerivAt_space_of_contDiff hψ y t i).sub
              (hasDerivAt_space_of_contDiff hψ_hat y t i)
            exact (hasDerivAt_space_of_contDiff hz_cd y t i).unique hd
          rw [spatialSecondDeriv_apply, hfun]
          exact ((hasDerivAt_space_second_of_contDiff hψ x t i).sub
            (hasDerivAt_space_second_of_contDiff hψ_hat x t i)).deriv
        have hpde : timeDeriv z (x, t) i =
            ν * spatialSecondDeriv z (x, t) i - ψ (x, t) i * spatialDeriv z (x, t) i -
              z (x, t) i * spatialDeriv ψ_hat (x, t) i + f (x, t) i := by
          dsimp only [f, z]
          rw [burgersResidual_apply, burgersResidual_apply, hzt_eq, hzx_eq, hzxx_eq]
          ring
        have hψ_sq : (ψ (x, t) i) ^ 2 ≤ M_ψ ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg hM_ψ_nn]
            exact hM_ψ x hx_in t ht_in i)
        have hψhat_ge : -M_ψhat_x ≤ spatialDeriv ψ_hat (x, t) i :=
          neg_le_of_abs_le (hM_ψhat_x x hx_in t ht_in i)
        have hsq1 : 0 ≤ (Real.sqrt ν * spatialDeriv z (x, t) i +
            (ψ (x, t) i / Real.sqrt ν) * z (x, t) i) ^ 2 := sq_nonneg _
        have hexp_sq1 : (Real.sqrt ν * spatialDeriv z (x, t) i +
            (ψ (x, t) i / Real.sqrt ν) * z (x, t) i) ^ 2 =
            ν * (spatialDeriv z (x, t) i) ^ 2 +
              2 * ψ (x, t) i * z (x, t) i * spatialDeriv z (x, t) i +
              ((ψ (x, t) i) ^ 2 / ν) * (z (x, t) i) ^ 2 := by
          have hν_ne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
          have hν_sq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
          calc (Real.sqrt ν * spatialDeriv z (x, t) i +
                  (ψ (x, t) i / Real.sqrt ν) * z (x, t) i) ^ 2
              = Real.sqrt ν ^ 2 * (spatialDeriv z (x, t) i) ^ 2 +
                  2 * (Real.sqrt ν * (ψ (x, t) i / Real.sqrt ν)) * z (x, t) i *
                    spatialDeriv z (x, t) i +
                  ((ψ (x, t) i) ^ 2 / Real.sqrt ν ^ 2) * (z (x, t) i) ^ 2 := by ring
            _ = ν * (spatialDeriv z (x, t) i) ^ 2 +
                  2 * ψ (x, t) i * z (x, t) i * spatialDeriv z (x, t) i +
                  ((ψ (x, t) i) ^ 2 / ν) * (z (x, t) i) ^ 2 := by
                  rw [hν_sq, mul_div_cancel₀ _ hν_ne]
        have hψ_div : ((ψ (x, t) i) ^ 2 / ν) * (z (x, t) i) ^ 2 ≤
            (M_ψ ^ 2 / ν) * (z (x, t) i) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hψ_sq hν.le) (sq_nonneg _)
        have hψhat_mul : -2 * spatialDeriv ψ_hat (x, t) i * (z (x, t) i) ^ 2 ≤
            2 * M_ψhat_x * (z (x, t) i) ^ 2 := by
          nlinarith [sq_nonneg (z (x, t) i)]
        have hzf_sq : 2 * z (x, t) i * f (x, t) i ≤ (z (x, t) i) ^ 2 + (f (x, t) i) ^ 2 := by
          nlinarith [sq_nonneg (z (x, t) i - f (x, t) i)]
        have hinner_le : -γ * (z (x, t) i) ^ 2 + 2 * z (x, t) i * timeDeriv z (x, t) i ≤
            2 * ν * hx_d x + (-ν * (spatialDeriv z (x, t) i) ^ 2 + (f (x, t) i) ^ 2) := by
          dsimp only [hx_d, γ]
          rw [hpde]
          linarith
        have hmul_exp := mul_le_mul_of_nonneg_left hinner_le (Real.exp_pos (-γ * t)).le
        simpa only [g, mul_add] using hmul_exp
      have hg_t_int : Integrable (fun x ↦ g (x, t)) μx :=
        ((hg_cont.comp
          (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hrhs1_int : Integrable (fun x ↦ Real.exp (-γ * t) * (2 * ν * hx_d x)) μx :=
        (((hhxd_cont.const_mul (2 * ν)).const_mul
          (Real.exp (-γ * t))).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hzx2_t_int : Integrable (fun x ↦ (spatialDeriv z (x, t) i) ^ 2) μx :=
        (((hzx_cont.comp (continuous_id.prodMk continuous_const)).pow
          2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hf2_t_int : Integrable (fun x ↦ (f (x, t) i) ^ 2) μx :=
        (((hf_cont.comp (continuous_id.prodMk continuous_const)).pow
          2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hrhs2_int : Integrable
          (fun x ↦ Real.exp (-γ * t) *
            (-ν * (spatialDeriv z (x, t) i) ^ 2 + (f (x, t) i) ^ 2)) μx :=
        ((hzx2_t_int.const_mul (-ν)).add hf2_t_int).const_mul (Real.exp (-γ * t))
      have hint_x : ∫ x, g (x, t) ∂μx ≤
          ∫ x, (Real.exp (-γ * t) * (2 * ν * hx_d x) +
            Real.exp (-γ * t) * (-ν * (spatialDeriv z (x, t) i) ^ 2 + (f (x, t) i) ^ 2)) ∂μx :=
        setIntegral_mono_on hg_t_int (hrhs1_int.add hrhs2_int) measurableSet_Ioo hpde_pt
      rw [integral_add hrhs1_int hrhs2_int, integral_const_mul, integral_const_mul, hHx_zero,
        mul_zero, mul_zero, zero_add, integral_const_mul,
        integral_add (hzx2_t_int.const_mul (-ν)) hf2_t_int, integral_const_mul] at hint_x
      have hexp_ge : Real.exp (-γ * T) ≤ Real.exp (-γ * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht_in.2])
      have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht_in.1])
      have hzx_nn : 0 ≤ ∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hf_nn : 0 ≤ ∫ x, (f (x, t) i) ^ 2 ∂μx :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hm1 : ν * Real.exp (-γ * T) * (∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx) ≤
          ν * Real.exp (-γ * t) * (∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hν.le) hzx_nn
      have hm2 : Real.exp (-γ * t) * (∫ x, (f (x, t) i) ^ 2 ∂μx) ≤
          1 * ∫ x, (f (x, t) i) ^ 2 ∂μx :=
        mul_le_mul_of_nonneg_right hexp_le1 hf_nn
      have hrew : Real.exp (-γ * t) *
          (-ν * (∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx) + ∫ x, (f (x, t) i) ^ 2 ∂μx) =
          -(ν * Real.exp (-γ * t) * ∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx) +
            Real.exp (-γ * t) * ∫ x, (f (x, t) i) ^ 2 ∂μx := by ring
      rw [hrew] at hint_x
      linarith
    have hg_symm := integral_prod_symm g hg_int
    have hzx_symm := integral_prod_symm (fun ξ ↦ (spatialDeriv z ξ i) ^ 2) hzx2_int
    have hf_symm := integral_prod_symm (fun ξ ↦ (f ξ i) ^ 2) hf2_int
    have hmono_t : ∫ t, (∫ x, g (x, t) ∂μx) ∂μt ≤
        ∫ t, (-ν * Real.exp (-γ * T) * (∫ x, (spatialDeriv z (x, t) i) ^ 2 ∂μx) +
          ∫ x, (f (x, t) i) ^ 2 ∂μx) ∂μt := by
      refine setIntegral_mono_on hg_int.integral_prod_right
        ((hzx2_int.integral_prod_right.const_mul (-ν * Real.exp (-γ * T))).add
          hf2_int.integral_prod_right) measurableSet_Ioo hspatial_le
    rw [integral_add (hzx2_int.integral_prod_right.const_mul _) hf2_int.integral_prod_right,
      integral_const_mul] at hmono_t
    dsimp only [volD, μx, μt] at hint_g_nonneg hg_symm hzx_symm hf_symm hmono_t ⊢
    rw [cylinderMeasure_def] at hint_g_nonneg ⊢
    rw [hg_symm] at hint_g_nonneg
    rw [hzx_symm, hf_symm]
    linarith
  have hzx_all_int : ∀ i : Fin n, Integrable (fun ξ ↦ (spatialDeriv z ξ i) ^ 2) volD :=
    fun i ↦ integrable_cylinder_of_continuousOn
      ((contDiff_one_spatialDeriv hz_cd i).continuous.pow 2).continuousOn
  have hf_all_int : ∀ i : Fin n, Integrable (fun ξ ↦ (f ξ i) ^ 2) volD :=
    fun i ↦ integrable_cylinder_of_continuousOn
      (((continuous_burgersResidual ν hψ i).sub
        (continuous_burgersResidual ν hψ_hat i)).pow 2).continuousOn
  have hsum_coord :
      ν * Real.exp (-γ * T) * (∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD) ≤
        ∫ ξ, (∑ i : Fin n, (f ξ i) ^ 2) ∂volD := by
    rw [integral_finset_sum_bs Finset.univ fun i _ ↦ hzx_all_int i,
      integral_finset_sum_bs Finset.univ fun i _ ↦ hf_all_int i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hsq_bound : ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD ≤
      (parabolicH1Const ν T M_ψ M_ψhat_x) ^ 2 * ∫ ξ, (∑ i : Fin n, (f ξ i) ^ 2) ∂volD := by
    have hK_sq : (parabolicH1Const ν T M_ψ M_ψhat_x) ^ 2 = Real.exp (γ * T) / ν := by
      rw [parabolicH1Const_def, div_pow, Real.sq_sqrt hν.le, sq, ← Real.exp_add]
      congr 2
      dsimp only [γ]
      ring
    rw [hK_sq]
    have hexp_inv : Real.exp (γ * T) * Real.exp (-γ * T) = 1 := by
      rw [← Real.exp_add, show γ * T + -γ * T = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hsum_coord (div_nonneg (Real.exp_pos (γ * T)).le hν.le)
    have hlhs : (Real.exp (γ * T) / ν) *
        (ν * Real.exp (-γ * T) * ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD) =
        ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by
      calc (Real.exp (γ * T) / ν) *
              (ν * Real.exp (-γ * T) * ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD)
          = (Real.exp (γ * T) / ν * ν) * (Real.exp (-γ * T)) *
              ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by ring
        _ = (Real.exp (γ * T) * Real.exp (-γ * T)) *
              ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by
              rw [div_mul_cancel₀ _ hν.ne']
        _ = ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by rw [hexp_inv, one_mul]
    linarith
  have hnorm_le_f : continuumL2Norm volD (spatialDeriv z) ≤
      parabolicH1Const ν T M_ψ M_ψhat_x * continuumL2Norm volD f := by
    rw [continuumL2Norm_def, continuumL2Norm_def]
    calc Real.sqrt (∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2 ∂volD)
        ≤ Real.sqrt ((parabolicH1Const ν T M_ψ M_ψhat_x) ^ 2 *
            ∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂volD) := Real.sqrt_le_sqrt hsq_bound
      _ = parabolicH1Const ν T M_ψ M_ψhat_x *
            Real.sqrt (∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂volD) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (parabolicH1Const_pos hν).le]
  have hR_meas : AEStronglyMeasurable (burgersResidual ν ψ) volD :=
    (measurable_pi_iff.mpr fun i ↦
      (continuous_burgersResidual ν hψ i).measurable).aestronglyMeasurable
  have hRhat_meas : AEStronglyMeasurable (burgersResidual ν ψ_hat) volD :=
    (measurable_pi_iff.mpr fun i ↦
      (continuous_burgersResidual ν hψ_hat i).measurable).aestronglyMeasurable
  have hR_int : Integrable (fun ξ ↦ ∑ i : Fin n, (burgersResidual ν ψ ξ i) ^ 2) volD :=
    integrable_finset_sum_bs Finset.univ fun i _ ↦
      integrable_cylinder_of_continuousOn
        ((continuous_burgersResidual ν hψ i).pow 2).continuousOn
  have hRhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (burgersResidual ν ψ_hat ξ i) ^ 2) volD :=
    integrable_finset_sum_bs Finset.univ fun i _ ↦
      integrable_cylinder_of_continuousOn
        ((continuous_burgersResidual ν hψ_hat i).pow 2).continuousOn
  have htri := continuumL2Norm_sub_le volD (burgersResidual ν ψ) (burgersResidual ν ψ_hat)
    hR_meas hRhat_meas hR_int hRhat_int
  rw [sqrt_burgersResidualEnergy, sqrt_burgersResidualEnergy]
  exact hnorm_le_f.trans (mul_le_mul_of_nonneg_left htri (parabolicH1Const_pos hν).le)

/-- **Unconditional Space-Time Quotient Bound on Positive-Time Windows
`D_τ = (xMin, xMax) × (τ, T)`**:
For any `0 < τ < T`, combining `integrable_sq_quotientFactor` and `quotientFactor_l2_le_hardy` on
`D_τ` with `burgers_parabolic_h1_stability` on `D = (xMin, xMax) × (0, T)` establishes strong
measurability, square-integrability, and an unconditional `L²(D_τ)` bound on `Q_F(ψ - ψ̂)` directly
in terms of the viscous Burgers residual energies `ε` and `ε̂`. -/
theorem quotientFactor_l2_le_burgers_window {n : ℕ} {ν xMin xMax τ T M_ψ M_ψhat_x : ℝ}
    (hν : 0 < ν) (hx : xMin < xMax) (hτ : 0 < τ) (hτT : τ < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i))
    (hψ_hat : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ_hat ξ i))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hM_ψ : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, t) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv ψ_hat (x, t) i| ≤ M_ψhat_x) :
    let volDτ := cylinderMeasure xMin xMax τ T
    let z : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ ψ ξ i - ψ_hat ξ i
    AEStronglyMeasurable (quotientFactor xMin xMax id z) volDτ ∧
      Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volDτ ∧
      continuumL2Norm volDτ (quotientFactor xMin xMax id z) ≤
        (4 * (xMax - xMin) * parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by
  intro volDτ z
  have hT : 0 < T := hτ.trans hτT
  have hz_cd : ∀ i, ContDiff ℝ 2 (fun ξ ↦ z ξ i) := fun i ↦ (hψ i).sub (hψ_hat i)
  let μτ : Measure ℝ := volume.restrict (Ioo τ T)
  have hfin : IsFiniteMeasure μτ := ⟨by simp [μτ, Real.volume_Ioo]⟩
  have hzx_cont_all : ∀ i, Continuous (fun ξ ↦ spatialDeriv z ξ i) :=
    fun i ↦ (contDiff_one_spatialDeriv hz_cd i).continuous
  let ts : ℝ → ℝ := fun s ↦ min (max s τ) T
  let zs : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ z (ξ.1, ts ξ.2) i
  let zsx : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ spatialDeriv z (ξ.1, ts ξ.2) i
  have hts_meas : Measurable ts := (measurable_id.max measurable_const).min measurable_const
  have hts_pos : ∀ s, 0 < ts s := fun s ↦ lt_min (lt_of_lt_of_le hτ (le_max_right s τ)) hT
  have hts_mem : ∀ s, ts s ∈ Icc 0 T := fun s ↦ ⟨(hts_pos s).le, min_le_right _ _⟩
  have hts_cont : Continuous ts := (continuous_id.max continuous_const).min continuous_const
  have hzs_meas : Measurable zs :=
    measurable_pi_iff.mpr fun i ↦
      ((hz_cd i).continuous.comp (continuous_fst.prodMk (hts_cont.comp continuous_snd))).measurable
  have hzs_cont : ∀ s i, ContinuousOn (fun x ↦ zs (x, s) i) (Icc xMin xMax) := fun s i ↦ by
    simpa only [zs, Function.comp_def, id_eq] using
      ((hz_cd i).continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ ts s))).continuousOn
  have hzs_deriv :
      ∀ s i, ∀ x ∈ Ioo xMin xMax, HasDerivAt (fun y ↦ zs (y, s) i) (zsx (x, s) i) x :=
    fun s i x _ ↦ hasDerivAt_space_of_contDiff hz_cd x (ts s) i
  have hzsx_cont : ∀ s i, ContinuousOn (fun x ↦ zsx (x, s) i) (Icc xMin xMax) := fun s i ↦ by
    simpa only [zsx, Function.comp_def, id_eq] using
      ((hzx_cont_all i).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ ts s))).continuousOn
  have hzs_min : ∀ s i, zs (xMin, s) i = 0 := fun s i ↦
    sub_eq_zero.mpr (hbc_min (ts s) (hts_mem s) i)
  have hzs_max : ∀ s i, zs (xMax, s) i = 0 := fun s i ↦
    sub_eq_zero.mpr (hbc_max (ts s) (hts_mem s) i)
  have hzsx_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2)
      volDτ := by
    refine integrable_finset_sum_bs Finset.univ fun i _ ↦ ?_
    refine integrable_cylinder_of_continuousOn ?_
    have hnum : Continuous (fun ξ : ℝ × ℝ ↦ zsx ξ i) :=
      (hzx_cont_all i).comp (continuous_fst.prodMk (hts_cont.comp continuous_snd))
    have hden : Continuous (fun ξ : ℝ × ℝ ↦ timeWeight (ts ξ.2)) :=
      continuous_const.sub (Real.continuous_exp.comp (hts_cont.comp continuous_snd).neg)
    exact ((hnum.div hden fun ξ ↦ (timeWeight_pos (hts_pos ξ.2)).ne').pow 2).continuousOn
  obtain ⟨hQz_meas_s, hQz_int_s, _⟩ := integrable_sq_quotientFactor μτ hx ts hts_meas hts_pos
    zs zsx hzs_meas hzs_cont hzs_deriv hzsx_cont hzs_min hzs_max hzsx_int
  have hhardy := quotientFactor_l2_le_hardy μτ hx ts hts_meas hts_pos zs zsx hzs_meas
    hzs_cont hzs_deriv hzsx_cont hzs_min hzs_max hzsx_int
  have hae_vec : quotientFactor xMin xMax ts zs =ᵐ[volDτ] quotientFactor xMin xMax id z := by
    have hrect : volDτ = volume.restrict (Ioo xMin xMax ×ˢ Ioo τ T) := by
      dsimp only [volDτ]
      rw [cylinderMeasure_eq_restrict]
    rw [hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    ext i
    have hts_eq : ts ξ.2 = ξ.2 := by simp [ts, max_eq_left hξ.2.1.le, min_eq_left hξ.2.2.le]
    simp [quotientFactor_apply, zs, hts_eq]
  have hae_sq : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (quotientFactor xMin xMax ts zs ξ i) ^ 2) =ᵐ[volDτ]
      fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2 := by
    filter_upwards [hae_vec] with ξ hξ
    rw [hξ]
  have hQz_meas : AEStronglyMeasurable (quotientFactor xMin xMax id z) volDτ :=
    hQz_meas_s.congr hae_vec
  have hQz_int : Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volDτ :=
    hQz_int_s.congr hae_sq
  have heq_q : continuumL2Norm volDτ (quotientFactor xMin xMax id z) =
      continuumL2Norm volDτ (quotientFactor xMin xMax ts zs) := by
    rw [continuumL2Norm_def, continuumL2Norm_def, integral_congr_ae hae_sq.symm]
  have htwτ_pos : 0 < timeWeight τ := timeWeight_pos hτ
  have hwindow_le : continuumL2Norm volDτ (fun ξ i ↦ zsx ξ i / timeWeight (ts ξ.2)) ≤
      (1 / timeWeight τ) * continuumL2Norm (cylinderMeasure xMin xMax 0 T) (spatialDeriv z) := by
    have hzx_D_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2)
        (cylinderMeasure xMin xMax 0 T) :=
      integrable_finset_sum_bs Finset.univ fun i _ ↦
        integrable_cylinder_of_continuousOn ((hzx_cont_all i).pow 2).continuousOn
    have hzx_Dτ_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) volDτ :=
      integrable_finset_sum_bs Finset.univ fun i _ ↦
        integrable_cylinder_of_continuousOn ((hzx_cont_all i).pow 2).continuousOn
    have hae_le : ∀ᵐ ξ ∂volDτ,
        (∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2) ≤
          (1 / timeWeight τ) ^ 2 * ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2 := by
      have hrect : volDτ = volume.restrict (Ioo xMin xMax ×ˢ Ioo τ T) := by
        dsimp only [volDτ]
        rw [cylinderMeasure_eq_restrict]
      rw [hrect]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
      have hts_eq : ts ξ.2 = ξ.2 := by simp [ts, max_eq_left hξ.2.1.le, min_eq_left hξ.2.2.le]
      have htw_mono : timeWeight τ ≤ timeWeight ξ.2 := by
        rw [timeWeight_apply, timeWeight_apply]
        linarith [Real.exp_le_exp.mpr (show -ξ.2 ≤ -τ by linarith [hξ.2.1])]
      have hinv_le : (timeWeight ξ.2)⁻¹ ≤ (timeWeight τ)⁻¹ := inv_anti₀ htwτ_pos htw_mono
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [zsx]
      rw [hts_eq]
      have hdiv_eq : (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 =
          ((timeWeight ξ.2)⁻¹) ^ 2 * (spatialDeriv z ξ i) ^ 2 := by ring
      have hrhs_eq : (1 / timeWeight τ) ^ 2 * (spatialDeriv z ξ i) ^ 2 =
          ((timeWeight τ)⁻¹) ^ 2 * (spatialDeriv z ξ i) ^ 2 := by ring
      rw [hdiv_eq, hrhs_eq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact sq_le_sq.mpr (by
        rw [abs_of_pos (inv_pos.mpr (timeWeight_pos (hτ.trans hξ.2.1))),
          abs_of_pos (inv_pos.mpr htwτ_pos)]
        exact hinv_le)
    have hint1 : ∫ ξ, (∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2) ∂volDτ ≤
        (1 / timeWeight τ) ^ 2 * ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volDτ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hzsx_int (hzx_Dτ_int.const_mul _) hae_le
    have hint2 : ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volDτ ≤
        ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂(cylinderMeasure xMin xMax 0 T) := by
      have hr1 : volDτ = volume.restrict (Ioo xMin xMax ×ˢ Ioo τ T) := by
        dsimp only [volDτ]
        rw [cylinderMeasure_eq_restrict]
      have hr2 : cylinderMeasure xMin xMax 0 T = volume.restrict (Ioo xMin xMax ×ˢ Ioo 0 T) := by
        rw [cylinderMeasure_eq_restrict]
      rw [hr1, hr2]
      refine setIntegral_mono_set (by rw [hr2] at hzx_D_int; exact hzx_D_int)
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Eventually.of_forall fun ξ hξ ↦ ⟨hξ.1, hτ.trans hξ.2.1, hξ.2.2⟩)
    have hcomb_sq : ∫ ξ, (∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2) ∂volDτ ≤
        (1 / timeWeight τ) ^ 2 *
          ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂(cylinderMeasure xMin xMax 0 T) :=
      hint1.trans (mul_le_mul_of_nonneg_left hint2 (sq_nonneg _))
    rw [continuumL2Norm_def, continuumL2Norm_def]
    calc Real.sqrt (∫ ξ, (∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2) ∂volDτ)
        ≤ Real.sqrt ((1 / timeWeight τ) ^ 2 *
            ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂(cylinderMeasure xMin xMax 0 T)) :=
          Real.sqrt_le_sqrt hcomb_sq
      _ = (1 / timeWeight τ) *
            Real.sqrt (∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2)
              ∂(cylinderMeasure xMin xMax 0 T)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hstab := burgers_parabolic_h1_stability hν hx hT hM_ψ_nn hM_ψhat_nn ψ ψ_hat
    hψ hψ_hat hbc_min hbc_max hic hM_ψ hM_ψhat_x
  refine ⟨hQz_meas, hQz_int, ?_⟩
  rw [heq_q]
  have h4L : 0 ≤ 4 * (xMax - xMin) := by linarith
  calc continuumL2Norm volDτ (quotientFactor xMin xMax ts zs)
      ≤ 4 * (xMax - xMin) *
          continuumL2Norm volDτ (fun ξ i ↦ zsx ξ i / timeWeight (ts ξ.2)) := hhardy
    _ ≤ 4 * (xMax - xMin) *
          ((1 / timeWeight τ) *
            continuumL2Norm (cylinderMeasure xMin xMax 0 T) (spatialDeriv z)) :=
        mul_le_mul_of_nonneg_left hwindow_le h4L
    _ ≤ 4 * (xMax - xMin) *
          ((1 / timeWeight τ) * (parabolicH1Const ν T M_ψ M_ψhat_x *
            (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
              Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstab (by positivity)) h4L
    _ = (4 * (xMax - xMin) * parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by ring

/-! ### 2. Full-cylinder `[0, T]` space-time Hardy bounds via `hardy_half_left` -/

/-- **Temporal Hardy bound on the full cylinder `(xMin, xMax) × (0, T)`**:
For any `C²` field `z : ℝ × ℝ → Fin n → ℝ` vanishing on the initial slice `(xMin, xMax) × {0}`,
applying the one-sided Hardy inequality `hardy_half_left` in `t ∈ (0, T)` together with the
concavity secant bound `(1 - exp(-T)) t / T ≤ 1 - exp(-t)` yields
`‖∂_x z / (1 - exp(-t))‖_{L²((xMin, xMax) × (0, T))} ≤ (2 T / (1 - exp(-T))) ‖∂_t ∂_x z‖_{L²(D)}`
and establishes square-integrability of `∂_x z / (1 - exp(-t))` on `(xMin, xMax) × (0, T)`. -/
theorem time_weighted_dx_l2_le_mixed_deriv {n : ℕ} {xMin xMax T : ℝ}
    (_hx : xMin < xMax) (hT : 0 < T) (z : ℝ × ℝ → Fin n → ℝ)
    (hz : ∀ i, ContDiff ℝ 2 (fun ξ ↦ z ξ i))
    (hic : ∀ x ∈ Ioo xMin xMax, ∀ i, z (x, 0) i = 0) :
    Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2)
        (cylinderMeasure xMin xMax 0 T) ∧
      continuumL2Norm (cylinderMeasure xMin xMax 0 T)
          (fun ξ i ↦ spatialDeriv z ξ i / timeWeight ξ.2) ≤
        (2 * T / timeWeight T) *
          continuumL2Norm (cylinderMeasure xMin xMax 0 T) (mixedTimeSpatialDeriv z) := by
  let μx : Measure ℝ := volume.restrict (Ioo xMin xMax)
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let volD : Measure (ℝ × ℝ) := cylinderMeasure xMin xMax 0 T
  let fq : ℝ × ℝ → ℝ := fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2
  let fm : ℝ × ℝ → ℝ := fun ξ ↦ ∑ i : Fin n, (mixedTimeSpatialDeriv z ξ i) ^ 2
  have htwT : 0 < timeWeight T := timeWeight_pos hT
  have hzx_zero : ∀ x ∈ Ioo xMin xMax, ∀ i, spatialDeriv z (x, 0) i = 0 := by
    intro x hx_in i
    have hev : (fun y ↦ z (y, 0) i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      exact hic y hy i
    have hd : HasDerivAt (fun y ↦ z (y, 0) i) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hasDerivAt_space_of_contDiff hz x 0 i).unique hd
  have hfq_meas : AEStronglyMeasurable fq volD := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hnum : Measurable (fun ξ : ℝ × ℝ ↦ spatialDeriv z ξ i) :=
      (contDiff_one_spatialDeriv hz i).continuous.measurable
    have hden : Measurable (fun ξ : ℝ × ℝ ↦ timeWeight ξ.2) :=
      measurable_const.sub (Real.measurable_exp.comp measurable_snd.neg)
    exact ((hnum.div hden).pow_const 2).aestronglyMeasurable
  have hfm_int : Integrable fm volD :=
    integrable_finset_sum_bs Finset.univ fun i _ ↦
      integrable_cylinder_of_continuousOn
        ((continuous_mixedTimeSpatialDeriv hz i).pow 2).continuousOn
  have hfiber : ∀ x ∈ Ioo xMin xMax, Integrable (fun t ↦ fq (x, t)) μt ∧
      ∫ t, fq (x, t) ∂μt ≤ (2 * T / timeWeight T) ^ 2 * ∫ t, fm (x, t) ∂μt := by
    intro x hx_in
    have hcoord : ∀ i : Fin n,
        Integrable (fun t ↦ (spatialDeriv z (x, t) i / timeWeight t) ^ 2) μt ∧
          ∫ t, (spatialDeriv z (x, t) i / timeWeight t) ^ 2 ∂μt ≤
            (2 * T / timeWeight T) ^ 2 * ∫ t, (mixedTimeSpatialDeriv z (x, t) i) ^ 2 ∂μt := by
      intro i
      let u : ℝ → ℝ := fun t ↦ spatialDeriv z (x, t) i
      let u' : ℝ → ℝ := fun t ↦ mixedTimeSpatialDeriv z (x, t) i
      have hu_cont : ContinuousOn u (Icc 0 T) :=
        ((contDiff_one_spatialDeriv hz i).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
      have hu'_cont : ContinuousOn u' (Icc 0 T) :=
        ((continuous_mixedTimeSpatialDeriv hz i).comp
          (continuous_const.prodMk continuous_id)).continuousOn
      have hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t :=
        fun t _ ↦ hasDerivAt_mixed_of_contDiff hz x t i
      have hu0 : u 0 = 0 := hzx_zero x hx_in i
      obtain ⟨hu_int_raw, hu_hardy_raw⟩ := hardy_half_left hT hu_cont hu_deriv hu'_cont hu0
      have hu_int : Integrable (fun t ↦ (u t / t) ^ 2) μt := by
        simp only [sub_zero] at hu_int_raw
        exact hu_int_raw
      have hu_hardy : ∫ t, (u t / t) ^ 2 ∂μt ≤ 4 * ∫ t, (u' t) ^ 2 ∂μt := by
        simpa only [sub_zero] using hu_hardy_raw
      have hpoint : ∀ t ∈ Ioo 0 T,
          (u t / timeWeight t) ^ 2 ≤ (T / timeWeight T) ^ 2 * (u t / t) ^ 2 := by
        intro t ht_in
        have hsec := timeWeight_ge_mul_div hT ht_in.1 ht_in.2
        have hpos_lhs : 0 < timeWeight T * t / T := div_pos (mul_pos htwT ht_in.1) hT
        have hinv := inv_anti₀ hpos_lhs hsec
        rw [inv_div] at hinv
        have htw_t : 0 < timeWeight t := timeWeight_pos ht_in.1
        have heq_rhs : (T / timeWeight T) ^ 2 * (u t / t) ^ 2 =
            (|u t| * (T / (timeWeight T * t))) ^ 2 := by
          rw [mul_pow, sq_abs]
          field_simp [htwT.ne', ht_in.1.ne']
        rw [heq_rhs, show u t / timeWeight t = u t * (timeWeight t)⁻¹ from div_eq_mul_inv _ _,
          ← sq_abs, abs_mul, abs_of_pos (inv_pos.mpr htw_t)]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (inv_pos.mpr htw_t).le)
          (mul_le_mul_of_nonneg_left hinv (abs_nonneg _)) 2
      have hq_cont_Ioo : ContinuousOn (fun t ↦ (u t / timeWeight t) ^ 2) (Ioo 0 T) := by
        refine ((hu_cont.mono Ioo_subset_Icc_self).div ?_ ?_).pow 2
        · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
        · intro t ht_in; exact (timeWeight_pos ht_in.1).ne'
      have hq_int_i : Integrable (fun t ↦ (u t / timeWeight t) ^ 2) μt := by
        refine (hu_int.const_mul ((T / timeWeight T) ^ 2)).mono
          (hq_cont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_in
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
        exact hpoint t ht_in
      have hq_le_i : ∫ t, (u t / timeWeight t) ^ 2 ∂μt ≤
          (2 * T / timeWeight T) ^ 2 * ∫ t, (u' t) ^ 2 ∂μt := by
        have h1 := setIntegral_mono_on hq_int_i (hu_int.const_mul ((T / timeWeight T) ^ 2))
          measurableSet_Ioo hpoint
        rw [integral_const_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left hu_hardy (sq_nonneg (T / timeWeight T))
        have hrew : (T / timeWeight T) ^ 2 * (4 * ∫ t, (u' t) ^ 2 ∂μt) =
            (2 * T / timeWeight T) ^ 2 * ∫ t, (u' t) ^ 2 ∂μt := by ring
        linarith
      exact ⟨hq_int_i, hq_le_i⟩
    have hfq_t_int : Integrable (fun t ↦ fq (x, t)) μt :=
      integrable_finset_sum_bs Finset.univ fun i _ ↦ (hcoord i).1
    have hfm_t_int :
        ∀ i : Fin n, Integrable (fun t ↦ (mixedTimeSpatialDeriv z (x, t) i) ^ 2) μt :=
      fun i ↦ (((continuous_mixedTimeSpatialDeriv hz i).comp
        (continuous_const.prodMk continuous_id)).pow 2).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
    have hsum_le : ∫ t, fq (x, t) ∂μt ≤ (2 * T / timeWeight T) ^ 2 * ∫ t, fm (x, t) ∂μt := by
      dsimp only [fq, fm]
      rw [integral_finset_sum_bs Finset.univ fun i _ ↦ (hcoord i).1,
        integral_finset_sum_bs Finset.univ fun i _ ↦ hfm_t_int i, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2
    exact ⟨hfq_t_int, hsum_le⟩
  have hfm_outer_int : Integrable (fun x ↦ ∫ t, fm (x, t) ∂μt) μx := by
    have h := hfm_int
    dsimp only [volD] at h
    rw [cylinderMeasure_def] at h
    exact h.integral_prod_left
  have hfq_prod_int : Integrable fq volD := by
    have hfq_meas' : AEStronglyMeasurable fq (μx.prod μt) := by
      dsimp only [volD] at hfq_meas
      rwa [cylinderMeasure_def] at hfq_meas
    dsimp only [volD]
    rw [cylinderMeasure_def, integrable_prod_iff hfq_meas']
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx_in
      exact (hfiber x hx_in).1
    · refine (hfm_outer_int.const_mul ((2 * T / timeWeight T) ^ 2)).mono ?_ ?_
      · have hsm : AEStronglyMeasurable (fun x ↦ ∫ t, fq (x, t) ∂μt) μx :=
          hfq_meas'.integral_prod_right'
        have heq : (fun x ↦ ∫ t, ‖fq (x, t)‖ ∂μt) = fun x ↦ ∫ t, fq (x, t) ∂μt := by
          ext x
          exact integral_congr_ae (Eventually.of_forall fun _ ↦
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rwa [heq]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx_in
        have hnorm_eq : (∫ t, ‖fq (x, t)‖ ∂μt) = ∫ t, fq (x, t) ∂μt :=
          integral_congr_ae (Eventually.of_forall fun _ ↦
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact (hfiber x hx_in).2
  have hint_le : ∫ ξ, fq ξ ∂volD ≤ (2 * T / timeWeight T) ^ 2 * ∫ ξ, fm ξ ∂volD := by
    have hfq_p := hfq_prod_int
    have hfm_p := hfm_int
    dsimp only [volD] at hfq_p hfm_p ⊢
    rw [cylinderMeasure_def] at hfq_p hfm_p ⊢
    rw [integral_prod fq hfq_p, integral_prod fm hfm_p, ← integral_const_mul]
    exact setIntegral_mono_on hfq_p.integral_prod_left
      (hfm_outer_int.const_mul _) measurableSet_Ioo fun x hx_in ↦ (hfiber x hx_in).2
  refine ⟨hfq_prod_int, ?_⟩
  rw [continuumL2Norm_def, continuumL2Norm_def]
  calc Real.sqrt (∫ ξ, fq ξ ∂volD)
      ≤ Real.sqrt ((2 * T / timeWeight T) ^ 2 * ∫ ξ, fm ξ ∂volD) := Real.sqrt_le_sqrt hint_le
    _ = (2 * T / timeWeight T) * Real.sqrt (∫ ξ, fm ξ ∂volD) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Full-Cylinder `[0, T]` Space-Time Hardy Bound on `Q_F z`**:
Combining spatial Hardy (`integrable_sq_quotientFactor`, `quotientFactor_l2_le_hardy`) and temporal
Hardy (`time_weighted_dx_l2_le_mixed_deriv`) establishes strong measurability, square-integrability,
and the `L²((xMin, xMax) × (0, T))` bound
`‖Q_F z‖_{L²(D)} ≤ (8 (xMax - xMin) T / (1 - exp(-T))) ‖∂_t ∂_x z‖_{L²(D)}` down to `t = 0`. -/
theorem quotientFactor_l2_le_full_cylinder_time_hardy {n : ℕ} {xMin xMax T : ℝ}
    (hx : xMin < xMax) (hT : 0 < T) (z : ℝ × ℝ → Fin n → ℝ)
    (hz : ∀ i, ContDiff ℝ 2 (fun ξ ↦ z ξ i))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, z (xMin, t) i = 0)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, z (xMax, t) i = 0)
    (hic : ∀ x ∈ Ioo xMin xMax, ∀ i, z (x, 0) i = 0) :
    let volD := cylinderMeasure xMin xMax 0 T
    AEStronglyMeasurable (quotientFactor xMin xMax id z) volD ∧
      Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volD ∧
      continuumL2Norm volD (quotientFactor xMin xMax id z) ≤
        (8 * (xMax - xMin) * T / timeWeight T) *
          continuumL2Norm volD (mixedTimeSpatialDeriv z) := by
  intro volD
  obtain ⟨hzx_int, htime⟩ := time_weighted_dx_l2_le_mixed_deriv hx hT z hz hic
  let tc : ℝ → ℝ := fun s ↦ if s ∈ Ioo 0 T then s else T / 2
  let zc : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ z (ξ.1, tc ξ.2) i
  let zcx : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ spatialDeriv z (ξ.1, tc ξ.2) i
  have htc_meas : Measurable tc := measurable_id.piecewise measurableSet_Ioo measurable_const
  have htc_pos : ∀ s, 0 < tc s := by
    intro s
    dsimp only [tc]
    split_ifs with hs
    · exact hs.1
    · linarith
  have htc_mem : ∀ s, tc s ∈ Icc 0 T := by
    intro s
    dsimp only [tc]
    split_ifs with hs
    · exact Ioo_subset_Icc_self hs
    · exact ⟨by linarith, by linarith⟩
  have hzc_meas : Measurable zc :=
    measurable_pi_iff.mpr fun i ↦
      ((hz i).continuous.measurable.comp (measurable_fst.prodMk (htc_meas.comp measurable_snd)))
  have hzc_cont : ∀ s i, ContinuousOn (fun x ↦ zc (x, s) i) (Icc xMin xMax) := fun s i ↦ by
    simpa only [zc, Function.comp_def, id_eq] using
      ((hz i).continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ tc s))).continuousOn
  have hzc_deriv :
      ∀ s i, ∀ x ∈ Ioo xMin xMax, HasDerivAt (fun y ↦ zc (y, s) i) (zcx (x, s) i) x :=
    fun s i x _ ↦ hasDerivAt_space_of_contDiff hz x (tc s) i
  have hzcx_cont : ∀ s i, ContinuousOn (fun x ↦ zcx (x, s) i) (Icc xMin xMax) := fun s i ↦ by
    simpa only [zcx, Function.comp_def, id_eq] using
      ((contDiff_one_spatialDeriv hz i).continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ tc s))).continuousOn
  have hzc_min : ∀ s i, zc (xMin, s) i = 0 := fun s i ↦ hbc_min (tc s) (htc_mem s) i
  have hzc_max : ∀ s i, zc (xMax, s) i = 0 := fun s i ↦ hbc_max (tc s) (htc_mem s) i
  have hae_zx : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zcx ξ i / timeWeight (tc ξ.2)) ^ 2) =ᵐ[volD]
      fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 := by
    have hrect : volD = volume.restrict (Ioo xMin xMax ×ˢ Ioo 0 T) := by
      dsimp only [volD]
      rw [cylinderMeasure_eq_restrict]
    rw [hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    have htc_eq : tc ξ.2 = ξ.2 := by
      dsimp only [tc]
      split_ifs with h
      · rfl
      · exact (h hξ.2).elim
    simp [zcx, htc_eq]
  have hzcx_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zcx ξ i / timeWeight (tc ξ.2)) ^ 2)
      volD :=
    hzx_int.congr hae_zx.symm
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hfin : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioo]⟩
  obtain ⟨hQz_meas_c, hQz_int_c, _⟩ := integrable_sq_quotientFactor μt hx tc htc_meas htc_pos
    zc zcx hzc_meas hzc_cont hzc_deriv hzcx_cont hzc_min hzc_max hzcx_int
  have hhardy := quotientFactor_l2_le_hardy μt hx tc htc_meas htc_pos zc zcx hzc_meas
    hzc_cont hzc_deriv hzcx_cont hzc_min hzc_max hzcx_int
  have hae_vec : quotientFactor xMin xMax tc zc =ᵐ[volD] quotientFactor xMin xMax id z := by
    have hrect : volD = volume.restrict (Ioo xMin xMax ×ˢ Ioo 0 T) := by
      dsimp only [volD]
      rw [cylinderMeasure_eq_restrict]
    rw [hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    ext i
    have htc_eq : tc ξ.2 = ξ.2 := by
      dsimp only [tc]
      split_ifs with h
      · rfl
      · exact (h hξ.2).elim
    simp [quotientFactor_apply, zc, htc_eq]
  have hae_q : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (quotientFactor xMin xMax tc zc ξ i) ^ 2) =ᵐ[volD]
      fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2 := by
    filter_upwards [hae_vec] with ξ hξ
    rw [hξ]
  have hQz_meas : AEStronglyMeasurable (quotientFactor xMin xMax id z) volD :=
    hQz_meas_c.congr hae_vec
  have hQz_int : Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volD :=
    hQz_int_c.congr hae_q
  have heq_q : continuumL2Norm volD (quotientFactor xMin xMax id z) =
      continuumL2Norm volD (quotientFactor xMin xMax tc zc) := by
    rw [continuumL2Norm_def, continuumL2Norm_def, integral_congr_ae hae_q.symm]
  have heq_zx : continuumL2Norm volD (fun ξ i ↦ zcx ξ i / timeWeight (tc ξ.2)) =
      continuumL2Norm volD (fun ξ i ↦ spatialDeriv z ξ i / timeWeight ξ.2) := by
    rw [continuumL2Norm_def, continuumL2Norm_def, integral_congr_ae hae_zx]
  refine ⟨hQz_meas, hQz_int, ?_⟩
  rw [heq_q]
  have h4L : 0 ≤ 4 * (xMax - xMin) := by linarith
  calc continuumL2Norm volD (quotientFactor xMin xMax tc zc)
      ≤ 4 * (xMax - xMin) *
          continuumL2Norm volD (fun ξ i ↦ zcx ξ i / timeWeight (tc ξ.2)) := hhardy
    _ = 4 * (xMax - xMin) *
          continuumL2Norm volD (fun ξ i ↦ spatialDeriv z ξ i / timeWeight ξ.2) := by rw [heq_zx]
    _ ≤ 4 * (xMax - xMin) *
          ((2 * T / timeWeight T) * continuumL2Norm volD (mixedTimeSpatialDeriv z)) :=
        mul_le_mul_of_nonneg_left htime h4L
    _ = (8 * (xMax - xMin) * T / timeWeight T) *
          continuumL2Norm volD (mixedTimeSpatialDeriv z) := by ring

end Papers.arxiv_2607_06348
