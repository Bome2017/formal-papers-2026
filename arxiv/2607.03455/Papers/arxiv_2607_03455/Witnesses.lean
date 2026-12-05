module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.ViscousScaling
public import Papers.arxiv_2607_03455.AsymptoticFlux

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Non-Vacuity Witnesses and Asymptotic Decay for `arXiv:2607.03455v1`

Provides explicit non-vacuous phase-space JPDF witnesses for the steady and unsteady master PDEs,
the second-order structure function balance, and the small-scale asymptotic flux closure:
1. `gaussBalanceJpdf`: an anisotropic Gaussian steady solution of `IsSteadyMasterPDE` satisfying
   `IsMasterPDERegularAt`, instantiating `zeroth_moment_conservation`,
   `second_order_balance_dimensional`, `second_order_balance_viscous`, and
   `particleAniso_eq_anisoCorr_add_anisoFlux` with `⟨ω'_∥²⟩ = 3 ≠ 1 = ⟨ω'_z²⟩`,
   `η^{(p)} = 1/2`, `η_C = 3/4 ≠ 0`, and `η_F = -1/4 ≠ 0`.
2. `normFullJpdf`, `vdotFull`, `ωdotFull` (with `_def` API lemmas `normFullJpdf_def`,
   `vdotFull_def`, `ωdotFull_def`): an explicit normalized full phase-space JPDF
   (`IsNormalizedJPDF`) solving `IsUnsteadyFullMasterPDE` everywhere with `r ≠ 0`.
3. `tendsto_viscousFluxPlateauPar_atTop`, `tendsto_viscousFluxPlateauVert_atTop`, and
   `asymptotic_flux_joint_witness`: wall-distance decay of the equilibrium plateaus (`z⁺ → ∞`)
   and joint instantiation of the `O((r/z)^{2/3})` asymptotic balance on nontrivial positive
   parameters with `β(s) = 1 + s`.

## Source correspondence
- `main.tex` (`arXiv:2607.03455v1`), §2.1 & §3.2
  (lines 163–166, 192–216, 415–479).
- `appendix1.tex` (lines 11–142).
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open MeasureTheory Filter Asymptotics
open scoped InnerProductSpace Topology

/-! ### 1. Gaussian Integrals and Shifted-Product Monomials -/

private def gbPow (k : ℕ) (b x : ℝ) : ℝ := x ^ k * Real.exp (-b * x ^ 2)

private theorem integrable_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_pos hx, Real.rpow_natCast]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) (Set.Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, Set.neg_preimage, Set.neg_Iio, neg_zero]
    exact hIoi.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

private theorem gbPow_int {b : ℝ} (hb : 0 < b) (k : ℕ) : Integrable (gbPow k b) := by
  refine (integrable_abs_pow_mul_exp_neg_mul_sq hb k).mono
    (Continuous.aestronglyMeasurable (by
      change Continuous (fun x ↦ x ^ k * Real.exp (-b * x ^ 2)); fun_prop))
    (Eventually.of_forall fun x ↦ ?_)
  simp [gbPow, abs_of_pos (Real.exp_pos _)]

private theorem integral_gbPow_zero (b : ℝ) :
    ∫ x : ℝ, gbPow 0 b x = Real.sqrt (Real.pi / b) := by
  simpa [gbPow] using integral_gaussian b

private theorem integral_gbPow_one (b : ℝ) : ∫ x : ℝ, gbPow 1 b x = 0 := by
  have hneg := integral_neg_eq_self (gbPow 1 b) volume
  have hflip : (fun x : ℝ ↦ gbPow 1 b (-x)) = fun x ↦ -gbPow 1 b x := by
    ext x; simp [gbPow]
  rw [hflip, integral_neg] at hneg; linarith

private theorem integral_gbPow_two {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, gbPow 2 b x = (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -(2 * b)⁻¹ * t * Real.exp (-b * t ^ 2))
      ((x ^ 2 - (2 * b)⁻¹) * Real.exp (-b * x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * b)⁻¹ * t) (-(2 * b)⁻¹) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 * b)⁻¹)
    have h2 : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (-b)).congr_deriv (by ring)
    exact (h1.mul h2.exp).congr_deriv (by field_simp [hb.ne']; ring)
  have htop_pos : Tendsto (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    refine ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).tendsto_zero_of_tendsto hexp).congr'
      ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; rw [Real.rpow_one]
  have htop : Tendsto (fun t : ℝ ↦ -(2 * b)⁻¹ * t * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
    simpa [mul_assoc] using htop_pos.const_mul (-(2 * b)⁻¹)
  have hbot : Tendsto (fun t : ℝ ↦ -(2 * b)⁻¹ * t * Real.exp (-b * t ^ 2)) atBot (𝓝 0) := by
    rw [show (fun t : ℝ ↦ -(2 * b)⁻¹ * t * Real.exp (-b * t ^ 2)) =
      fun t ↦ (2 * b)⁻¹ * ((-t) * Real.exp (-b * (-t) ^ 2)) from by ext t; rw [neg_sq]; ring]
    simpa using (htop_pos.comp tendsto_neg_atBot_atTop).const_mul (2 * b)⁻¹
  have hsplit : (fun x : ℝ ↦ (x ^ 2 - (2 * b)⁻¹) * Real.exp (-b * x ^ 2)) =
      fun x ↦ gbPow 2 b x - (2 * b)⁻¹ * gbPow 0 b x := by ext x; simp [gbPow]; ring
  have hint : Integrable (fun x : ℝ ↦ (x ^ 2 - (2 * b)⁻¹) * Real.exp (-b * x ^ 2)) := by
    rw [hsplit]; exact (gbPow_int hb 2).sub ((gbPow_int hb 0).const_mul _)
  have hzero : ∫ x : ℝ, (x ^ 2 - (2 * b)⁻¹) * Real.exp (-b * x ^ 2) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [hsplit, integral_sub (gbPow_int hb 2) ((gbPow_int hb 0).const_mul _),
    integral_const_mul, integral_gbPow_zero] at hzero
  linarith

private def shiftedG (z : ℝ) (k m n : ℕ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  gbPow k (1 / 2) ξ.1 * gbPow m (1 / 4) (ξ.2.1 - (z + ξ.1)) * gbPow n (1 / 2) ξ.2.2

private theorem integrable_shiftedG (c z : ℝ) (k m n : ℕ) :
    Integrable (fun ξ ↦ c * shiftedG z k m n ξ) := by
  have ha := gbPow_int (by norm_num : (0 : ℝ) < 1 / 2) k
  have hb := gbPow_int (by norm_num : (0 : ℝ) < 1 / 4) m
  have hc := gbPow_int (by norm_num : (0 : ℝ) < 1 / 2) n
  have hcont : Continuous (fun ξ ↦ shiftedG z k m n ξ) := by dsimp only [shiftedG, gbPow]; fun_prop
  suffices h : Integrable (shiftedG z k m n) from h.const_mul c
  rw [Measure.volume_eq_prod, integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
  · simpa [Measure.volume_eq_prod, shiftedG, mul_assoc] using
      ((hb.comp_sub_right (z + w)).smul_prod hc).const_mul (gbPow k (1 / 2) w)
  · have hnorm : (fun w : ℝ ↦ ∫ p : ℝ × ℝ, ‖shiftedG z k m n (w, p)‖) =
        fun w : ℝ ↦ ‖gbPow k (1 / 2) w‖ *
          ((∫ u : ℝ, ‖gbPow m (1 / 4) u‖) * (∫ v : ℝ, ‖gbPow n (1 / 2) v‖)) := by
      ext w; simp only [shiftedG, norm_mul, mul_assoc]
      rw [integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun u : ℝ ↦ ‖gbPow m (1 / 4) (u - (z + w))‖)
          (fun v : ℝ ↦ ‖gbPow n (1 / 2) v‖),
        integral_sub_right_eq_self (fun u ↦ ‖gbPow m (1 / 4) u‖)]
    rw [hnorm]; exact ha.norm.mul_const _

private theorem integral_shiftedG (c z : ℝ) (k m n : ℕ) :
    ∫ ξ : ℝ × ℝ × ℝ, c * shiftedG z k m n ξ =
      c * (∫ w : ℝ, gbPow k (1 / 2) w) * (∫ u : ℝ, gbPow m (1 / 4) u) *
        (∫ v : ℝ, gbPow n (1 / 2) v) := by
  have hint : Integrable (shiftedG z k m n) := by
    simpa using integrable_shiftedG 1 z k m n
  have hinner (w : ℝ) : (∫ p : ℝ × ℝ, gbPow m (1 / 4) (p.1 - (z + w)) * gbPow n (1 / 2) p.2) =
      (∫ u : ℝ, gbPow m (1 / 4) u) * ∫ v : ℝ, gbPow n (1 / 2) v := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun u : ℝ ↦ gbPow m (1 / 4) (u - (z + w))) (gbPow n (1 / 2)),
      integral_sub_right_eq_self]
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod _ hint]
  simp_rw [shiftedG, mul_assoc, integral_const_mul, hinner]
  rw [integral_mul_const]

private theorem integral_add_pt {f g h : ℝ × ℝ × ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    ∫ ξ : ℝ × ℝ × ℝ, (f ξ + g ξ) + h ξ =
      (∫ ξ : ℝ × ℝ × ℝ, f ξ) + (∫ ξ : ℝ × ℝ × ℝ, g ξ) + (∫ ξ : ℝ × ℝ × ℝ, h ξ) := by
  have hfg : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ f ξ + g ξ) :=
    (hf.add hg).congr (Eventually.of_forall fun ξ ↦ Pi.add_apply f g ξ)
  rw [integral_add hfg hh, integral_add hf hg]

/-! ### 2. Joint Gaussian PDE Balance Witness (`IsMasterPDERegularAt`, `IsSteadyMasterPDE`) -/

/-- Smooth positive anisotropic Gaussian JPDF witness `P(r, z, w, ω_∥, ω_z)` on `(0, ∞) × ℝ × ℝ³`
with `⟨w⟩ = 0`, `⟨ω_∥⟩ = z`, `⟨ω_z⟩ = 0`, `⟨w' ω'_∥⟩ = 1`, `⟨ω'_∥²⟩ = 3`, and `⟨ω'_z²⟩ = 1`. -/
def gaussBalanceJpdf (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) *
    Real.exp (-ξ.2.2 ^ 2 / 2)

/-- Definitional equality for `gaussBalanceJpdf`. -/
theorem gaussBalanceJpdf_def :
    gaussBalanceJpdf = fun r z (ξ : ℝ × ℝ × ℝ) ↦
      r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) *
        Real.exp (-ξ.2.2 ^ 2 / 2) := by
  rfl

/-- Pointwise evaluation formula for `gaussBalanceJpdf`. -/
@[simp]
theorem gaussBalanceJpdf_apply (r z : ℝ) (ξ : ℝ × ℝ × ℝ) :
    gaussBalanceJpdf r z ξ =
      r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) *
        Real.exp (-ξ.2.2 ^ 2 / 2) := by
  rfl

private theorem gaussBalanceJpdf_nonneg {r z : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ × ℝ) :
    0 ≤ gaussBalanceJpdf r z ξ := by
  rw [gaussBalanceJpdf_apply]; positivity

private theorem hasDerivAt_gaussBalanceJpdf_r {r z : ℝ} (hr : r ≠ 0) (ξ : ℝ × ℝ × ℝ) :
    HasDerivAt (fun r' ↦ gaussBalanceJpdf r' z ξ)
      (-(r ^ 2)⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) *
        Real.exp (-ξ.2.2 ^ 2 / 2)) r := by
  have hm : HasDerivAt (fun r' ↦ gaussBalanceJpdf r' z ξ)
      (-(r ^ 2)⁻¹ * (Real.exp (-ξ.1 ^ 2 / 2) *
        Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) * Real.exp (-ξ.2.2 ^ 2 / 2))) r :=
    ((hasDerivAt_inv hr).mul_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun r' ↦ by simp only [gaussBalanceJpdf_apply, mul_assoc])
  exact hm.congr_deriv (by ring)

private theorem hasDerivAt_gaussBalanceJpdf_z (r z : ℝ) (ξ : ℝ × ℝ × ℝ) :
    HasDerivAt (fun z' ↦ gaussBalanceJpdf r z' ξ)
      ((ξ.2.1 - (z + ξ.1)) / 2 * gaussBalanceJpdf r z ξ) z := by
  have hlin : HasDerivAt (fun z' ↦ ξ.2.1 - (z' + ξ.1)) (-1) z := by
    simpa using ((hasDerivAt_id z).add_const ξ.1).const_sub ξ.2.1
  have harg : HasDerivAt (fun z' ↦ -(ξ.2.1 - (z' + ξ.1)) ^ 2 / 4)
      ((ξ.2.1 - (z + ξ.1)) / 2) z := by
    convert ((hlin.pow 2).neg).div_const 4 using 1; simp only [Nat.cast_ofNat]; ring
  have hmul := (harg.exp.const_mul (r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2))).mul_const
    (Real.exp (-ξ.2.2 ^ 2 / 2))
  exact (hmul : HasDerivAt (fun z' ↦ gaussBalanceJpdf r z' ξ) _ z).congr_deriv
    (by simp only [gaussBalanceJpdf_apply]; ring)

private theorem hasDerivAt_gaussBalanceJpdf_par (r z : ℝ) (ξ : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t ↦ gaussBalanceJpdf r z (ξ.1, t, ξ.2.2))
      (-(ξ.2.1 - (z + ξ.1)) / 2 * gaussBalanceJpdf r z ξ) ξ.2.1 := by
  have hlin := (hasDerivAt_id ξ.2.1).sub_const (z + ξ.1)
  have harg : HasDerivAt (fun t ↦ -(t - (z + ξ.1)) ^ 2 / 4)
      (-(ξ.2.1 - (z + ξ.1)) / 2) ξ.2.1 :=
    (((hlin.pow 2).neg).div_const 4).congr_deriv (by simp; ring)
  have hmul := (harg.exp.const_mul (r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2))).mul_const
    (Real.exp (-ξ.2.2 ^ 2 / 2))
  exact (hmul : HasDerivAt (fun t ↦ gaussBalanceJpdf r z (ξ.1, t, ξ.2.2)) _ ξ.2.1).congr_deriv
    (by simp only [gaussBalanceJpdf_apply]; ring)

/-- The joint Gaussian density `gaussBalanceJpdf` satisfies the steady master PDE
`IsSteadyMasterPDE` with `wdot = 0`, `parDot = w`, and `vertDot = 0` at every `r > 0`,
`z : ℝ`. -/
theorem isSteadyMasterPDE_gaussBalanceJpdf {r z : ℝ} (hr : 0 < r) :
    IsSteadyMasterPDE gaussBalanceJpdf (fun _ _ _ ↦ 0) (fun _ _ ξ ↦ ξ.1) (fun _ _ _ ↦ 0) r z := by
  rw [isSteadyMasterPDE_iff]; intro ξ
  have hz : partialZ (fun r' z' ↦ velW ξ * gaussBalanceJpdf r' z' ξ) r z =
      ξ.1 * ((ξ.2.1 - (z + ξ.1)) / 2 * gaussBalanceJpdf r z ξ) := by
    rw [partialZ_apply]
    simpa [velW_apply] using ((hasDerivAt_gaussBalanceJpdf_z r z ξ).const_mul (velW ξ)).deriv
  have hr_div : radialDiv (fun r' z' ↦ velPar ξ * gaussBalanceJpdf r' z' ξ) r z = 0 := by
    have hev : (fun s : ℝ ↦ s * (velPar ξ * gaussBalanceJpdf s z ξ)) =ᶠ[𝓝 r]
        fun _ ↦ velPar ξ * Real.exp (-ξ.1 ^ 2 / 2) *
          Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) * Real.exp (-ξ.2.2 ^ 2 / 2) := by
      filter_upwards [eventually_ne_nhds hr.ne'] with s hs
      simp only [gaussBalanceJpdf_apply, velPar_apply]; field_simp [hs]
    rw [radialDiv_apply, hev.deriv_eq, deriv_const, mul_zero]
  have hw : partialW (fun η ↦ (0 : ℝ) * gaussBalanceJpdf r z η) ξ = 0 := by
    simp [partialW_apply, deriv_const]
  have hv : partialVel .vert (fun η ↦ (0 : ℝ) * gaussBalanceJpdf r z η) ξ = 0 := by
    simp [partialVel_vert, deriv_const]
  have hp : partialVel .par (fun η ↦ η.1 * gaussBalanceJpdf r z η) ξ =
      ξ.1 * (-(ξ.2.1 - (z + ξ.1)) / 2 * gaussBalanceJpdf r z ξ) := by
    rw [partialVel_par]; exact ((hasDerivAt_gaussBalanceJpdf_par r z ξ).const_mul ξ.1).deriv
  rw [hz, hr_div, hw, hp, hv]; ring

private def regBound (ξ : ℝ × ℝ × ℝ) : ℝ :=
  4 * Real.exp (9 / 32) * Real.exp (-(1 / 32 : ℝ) * ξ.1 ^ 2) *
    Real.exp (-(1 / 32 : ℝ) * ξ.2.1 ^ 2) * Real.exp (-(1 / 32 : ℝ) * ξ.2.2 ^ 2)

private theorem abs_half_mul_exp_neg_sq_div_four (u : ℝ) :
    |u / 2| * Real.exp (-u ^ 2 / 4) ≤ Real.exp (-u ^ 2 / 8) := by
  have hpoly : |u| ≤ 2 * (1 + u ^ 2 / 8) := by nlinarith [sq_nonneg (|u| - 2), sq_abs u]
  have hexp_le : 1 + u ^ 2 / 8 ≤ Real.exp (u ^ 2 / 8) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 8)]
  have h8 : |u| * Real.exp (-u ^ 2 / 8) ≤ 2 := by
    have hexp_pos : 0 < Real.exp (-u ^ 2 / 8) := Real.exp_pos _
    calc |u| * Real.exp (-u ^ 2 / 8)
        ≤ 2 * Real.exp (u ^ 2 / 8) * Real.exp (-u ^ 2 / 8) := by nlinarith
      _ = 2 := by
        rw [mul_assoc, ← Real.exp_add, show u ^ 2 / 8 + -u ^ 2 / 8 = 0 by ring,
          Real.exp_zero, mul_one]
  rw [abs_div, abs_two, show -u ^ 2 / 4 = -u ^ 2 / 8 + -u ^ 2 / 8 by ring, Real.exp_add]
  nlinarith [Real.exp_pos (-u ^ 2 / 8)]

private theorem le_regBound {c z : ℝ} (hc4 : c ≤ 4) (hz : |z| ≤ 3 / 2) (w p v : ℝ) :
    c * Real.exp (-w ^ 2 / 2) * Real.exp (-(p - (z + w)) ^ 2 / 8) * Real.exp (-v ^ 2 / 2) ≤
      regBound (w, p, v) := by
  have hz2 : z ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.mp hz]
  have h1 : p ^ 2 ≤ 2 * (p - w) ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (p - 2 * w)]
  have h2 : (p - w) ^ 2 ≤ 2 * (p - (z + w)) ^ 2 + 2 * z ^ 2 := by
    nlinarith [sq_nonneg (p - w - 2 * z)]
  have hexp : Real.exp (-w ^ 2 / 2) * Real.exp (-(p - (z + w)) ^ 2 / 8) * Real.exp (-v ^ 2 / 2) ≤
      Real.exp (9 / 32) * Real.exp (-(1 / 32 : ℝ) * w ^ 2) *
        Real.exp (-(1 / 32 : ℝ) * p ^ 2) * Real.exp (-(1 / 32 : ℝ) * v ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg w, sq_nonneg v])
  calc c * Real.exp (-w ^ 2 / 2) * Real.exp (-(p - (z + w)) ^ 2 / 8) * Real.exp (-v ^ 2 / 2)
      = c * (Real.exp (-w ^ 2 / 2) * Real.exp (-(p - (z + w)) ^ 2 / 8) *
          Real.exp (-v ^ 2 / 2)) := by ring
    _ ≤ 4 * (Real.exp (9 / 32) * Real.exp (-(1 / 32 : ℝ) * w ^ 2) *
          Real.exp (-(1 / 32 : ℝ) * p ^ 2) * Real.exp (-(1 / 32 : ℝ) * v ^ 2)) :=
        mul_le_mul hc4 hexp (by positivity) (by positivity)
    _ = regBound (w, p, v) := by dsimp only [regBound]; ring

private theorem integrable_poly3_regBound :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * regBound ξ) := by
  let f : ℝ → ℝ := fun x ↦ (1 + |x|) ^ 3 * Real.exp (-(1 / 32 : ℝ) * x ^ 2)
  have hf_int : Integrable f := by
    have h0 := integrable_abs_pow_mul_exp_neg_mul_sq (b := (1 / 32 : ℝ)) (by norm_num) 0
    have h3 := integrable_abs_pow_mul_exp_neg_mul_sq (b := (1 / 32 : ℝ)) (by norm_num) 3
    refine ((h0.add h3).const_mul 4).mono (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop))
      (Eventually.of_forall fun x ↦ ?_)
    have hpow : (1 + |x|) ^ 3 ≤ 4 * (1 + |x| ^ 3) := by
      nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
    calc ‖f x‖ = f x := Real.norm_of_nonneg (by dsimp [f]; positivity)
      _ ≤ 4 * (1 + |x| ^ 3) * Real.exp (-(1 / 32 : ℝ) * x ^ 2) := by dsimp [f]; gcongr
      _ = 4 * (|x| ^ 0 * Real.exp (-(1 / 32 : ℝ) * x ^ 2) +
          |x| ^ 3 * Real.exp (-(1 / 32 : ℝ) * x ^ 2)) := by simp only [pow_zero]; ring
      _ = ‖(4 * ((fun t : ℝ ↦ |t| ^ 0 * Real.exp (-(1 / 32 : ℝ) * t ^ 2)) +
          fun t : ℝ ↦ |t| ^ 3 * Real.exp (-(1 / 32 : ℝ) * t ^ 2))) x‖ := by
          symm; exact Real.norm_of_nonneg (by dsimp; positivity)
  have hprod : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ f ξ.1 * (f ξ.2.1 * f ξ.2.2)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hf_int.smul_prod (hf_int.smul_prod hf_int)
  refine (hprod.const_mul (4 * Real.exp (9 / 32))).mono
    (Continuous.aestronglyMeasurable (by dsimp only [regBound]; fun_prop))
    (Eventually.of_forall fun ξ ↦ ?_)
  have hlin : 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| ≤ (1 + |ξ.1|) * (1 + |ξ.2.1|) * (1 + |ξ.2.2|) := by
    nlinarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2,
      mul_nonneg (abs_nonneg ξ.1) (abs_nonneg ξ.2.1)]
  rw [Real.norm_of_nonneg (by dsimp only [regBound]; positivity),
    Real.norm_of_nonneg (by dsimp [f]; positivity)]
  calc (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * regBound ξ
      ≤ ((1 + |ξ.1|) * (1 + |ξ.2.1|) * (1 + |ξ.2.2|)) ^ 3 * regBound ξ := by
        gcongr; dsimp only [regBound]; positivity
    _ = (4 * Real.exp (9 / 32)) * (f ξ.1 * (f ξ.2.1 * f ξ.2.2)) := by
        dsimp only [regBound, f]; ring

private theorem integrable_poly2_le_regBound {f : ℝ × ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hle : ∀ ξ : ℝ × ℝ × ℝ, |f ξ| ≤ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) * regBound ξ) :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|) := by
  have hm : AEStronglyMeasurable
      (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.norm
  refine integrable_poly3_regBound.mono hm (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by dsimp only [regBound]; positivity)]
  calc (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|
      ≤ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) * regBound ξ) :=
        mul_le_mul_of_nonneg_left (hle ξ) (by positivity)
    _ = (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * regBound ξ := by ring

private theorem integrable_line_gaussShift (c : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ k * Real.exp (-(t - c) ^ 2 / 4)) := by
  have h0 := integrable_abs_pow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) 0
  have hk := integrable_abs_pow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) k
  have hbase : Integrable (fun t : ℝ ↦ (1 + |t|) ^ k * Real.exp (-t ^ 2 / 4)) := by
    refine ((h0.add hk).const_mul (2 ^ k)).mono (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t ↦ ?_)
    have hpow : (1 + |t|) ^ k ≤ 2 ^ k * (|t| ^ 0 + |t| ^ k) := by
      rcases le_total 1 |t| with h | h
      · calc (1 + |t|) ^ k ≤ (2 * |t|) ^ k := by gcongr; linarith
          _ = 2 ^ k * |t| ^ k := by ring
          _ ≤ 2 ^ k * (|t| ^ 0 + |t| ^ k) := by gcongr; exact le_add_of_nonneg_left (by positivity)
      · calc (1 + |t|) ^ k ≤ (2 : ℝ) ^ k := by gcongr; linarith
          _ = 2 ^ k * |t| ^ 0 := by simp
          _ ≤ 2 ^ k * (|t| ^ 0 + |t| ^ k) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    calc ‖(1 + |t|) ^ k * Real.exp (-t ^ 2 / 4)‖ = (1 + |t|) ^ k * Real.exp (-t ^ 2 / 4) :=
          Real.norm_of_nonneg (by positivity)
      _ ≤ 2 ^ k * (|t| ^ 0 + |t| ^ k) * Real.exp (-t ^ 2 / 4) := by gcongr
      _ = 2 ^ k * (|t| ^ 0 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) +
          |t| ^ k * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by ring_nf
      _ = ‖(2 ^ k * ((fun x : ℝ ↦ |x| ^ 0 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) +
          fun x : ℝ ↦ |x| ^ k * Real.exp (-(1 / 4 : ℝ) * x ^ 2))) t‖ := by
          symm; exact Real.norm_of_nonneg (by dsimp; positivity)
  have hcomp : Integrable (fun t : ℝ ↦ (1 + |t + c|) ^ k * Real.exp (-t ^ 2 / 4)) := by
    refine (hbase.const_mul ((1 + |c|) ^ k)).mono (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t ↦ ?_)
    have htri : 1 + |t + c| ≤ (1 + |c|) * (1 + |t|) := by
      nlinarith [abs_add_le t c, abs_nonneg t, abs_nonneg c]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (1 + |t + c|) ^ k * Real.exp (-t ^ 2 / 4)
        ≤ ((1 + |c|) * (1 + |t|)) ^ k * Real.exp (-t ^ 2 / 4) := by gcongr
      _ = (1 + |c|) ^ k * ((1 + |t|) ^ k * Real.exp (-t ^ 2 / 4)) := by rw [mul_pow, mul_assoc]
  simpa [sub_add_cancel] using hcomp.comp_sub_right c

private theorem tendsto_quad_mul_exp_neg_sq_div_four :
    Tendsto (fun u : ℝ ↦ (1 + |u|) ^ 2 * Real.exp (-u ^ 2 / 4)) atTop (𝓝 0) := by
  have hpow0 : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / 4)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const (by norm_num))
  have h2 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2 / 4)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    refine ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 4 : ℝ)) (by norm_num)
      2).tendsto_zero_of_tendsto hexp).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _; rw [Real.rpow_two]; ring_nf
  have hbound : Tendsto (fun u : ℝ ↦
      2 * (Real.exp (-u ^ 2 / 4) + u ^ 2 * Real.exp (-u ^ 2 / 4))) atTop (𝓝 0) := by
    simpa using ((hpow0.add h2).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ by positivity) fun u ↦ ?_
  have hsq : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  calc (1 + |u|) ^ 2 * Real.exp (-u ^ 2 / 4) ≤ 2 * (1 + u ^ 2) * Real.exp (-u ^ 2 / 4) := by
        gcongr
    _ = 2 * (Real.exp (-u ^ 2 / 4) + u ^ 2 * Real.exp (-u ^ 2 / 4)) := by ring

/-- The joint Gaussian density `gaussBalanceJpdf` satisfies the regularity predicate
`IsMasterPDERegularAt` at `(r₀, z₀) = (1, 1)` with radius `δ = 1 / 2`. -/
theorem isMasterPDERegularAt_gaussBalanceJpdf :
    IsMasterPDERegularAt gaussBalanceJpdf (fun _ _ _ ↦ 0) (fun _ _ ξ ↦ ξ.1)
      (fun _ _ _ ↦ 0) 1 1 := by
  rw [isMasterPDERegularAt_iff]
  refine ⟨1 / 2, by norm_num, regBound, integrable_poly3_regBound, ?_, ?_, ?_⟩
  · intro r hr z hz
    have hr_bounds : 1 / 2 < r ∧ r < 3 / 2 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hr; constructor <;> linarith
    have hr_pos : 0 < r := by linarith
    have hz_abs : |z| ≤ 3 / 2 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hz
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hr0 : r ≠ 0 := hr_pos.ne'
    have hrinv_le : r⁻¹ ≤ 4 := by
      have : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr_pos (by norm_num)]; linarith
      linarith
    have hr2inv_le : (r ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    have hpr : ∀ ξ : ℝ × ℝ × ℝ,
        partialR (fun r' _ ↦ gaussBalanceJpdf r' z ξ) r z =
          -(r ^ 2)⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 4) *
            Real.exp (-ξ.2.2 ^ 2 / 2) := fun ξ ↦ by
      rw [partialR_apply]; exact (hasDerivAt_gaussBalanceJpdf_r hr0 ξ).deriv
    have hpz : ∀ ξ : ℝ × ℝ × ℝ,
        partialZ (fun _ z' ↦ gaussBalanceJpdf r z' ξ) r z =
          (ξ.2.1 - (z + ξ.1)) / 2 * gaussBalanceJpdf r z ξ := fun ξ ↦ by
      rw [partialZ_apply]; exact (hasDerivAt_gaussBalanceJpdf_z r z ξ).deriv
    have hpt : ∀ ξ : ℝ × ℝ × ℝ,
        ‖gaussBalanceJpdf r z ξ‖ ≤ regBound ξ ∧
        ‖partialR (fun r' _ ↦ gaussBalanceJpdf r' z ξ) r z‖ ≤ regBound ξ ∧
        ‖partialZ (fun _ z' ↦ gaussBalanceJpdf r z' ξ) r z‖ ≤ regBound ξ ∧
        HasDerivAt (fun r' ↦ gaussBalanceJpdf r' z ξ)
          (partialR (fun r'' _ ↦ gaussBalanceJpdf r'' z ξ) r z) r ∧
        HasDerivAt (fun z' ↦ gaussBalanceJpdf r z' ξ)
          (partialZ (fun _ z'' ↦ gaussBalanceJpdf r z'' ξ) r z) z := fun ξ ↦ by
      set u := ξ.2.1 - (z + ξ.1)
      have hexp_u : Real.exp (-u ^ 2 / 4) ≤ Real.exp (-u ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
      have hP_le : ‖gaussBalanceJpdf r z ξ‖ ≤ regBound ξ := by
        rw [Real.norm_of_nonneg (gaussBalanceJpdf_nonneg hr_pos ξ), gaussBalanceJpdf_apply]
        calc r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 4) * Real.exp (-ξ.2.2 ^ 2 / 2)
            ≤ r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 8) *
                Real.exp (-ξ.2.2 ^ 2 / 2) := by gcongr
          _ ≤ regBound ξ := le_regBound hrinv_le hz_abs ξ.1 ξ.2.1 ξ.2.2
      have hR_le : ‖partialR (fun r' _ ↦ gaussBalanceJpdf r' z ξ) r z‖ ≤ regBound ξ := by
        rw [hpr ξ, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (inv_pos.mpr (pow_pos hr_pos 2)), abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        calc (r ^ 2)⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 4) *
              Real.exp (-ξ.2.2 ^ 2 / 2)
            ≤ (r ^ 2)⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 8) *
                Real.exp (-ξ.2.2 ^ 2 / 2) := by gcongr
          _ ≤ regBound ξ := le_regBound hr2inv_le hz_abs ξ.1 ξ.2.1 ξ.2.2
      have hZ_le : ‖partialZ (fun _ z' ↦ gaussBalanceJpdf r z' ξ) r z‖ ≤ regBound ξ := by
        rw [hpz ξ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussBalanceJpdf_nonneg hr_pos ξ),
          gaussBalanceJpdf_apply]
        have hu := abs_half_mul_exp_neg_sq_div_four u
        calc |u / 2| * (r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 4) *
              Real.exp (-ξ.2.2 ^ 2 / 2))
            = r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * (|u / 2| * Real.exp (-u ^ 2 / 4)) *
                Real.exp (-ξ.2.2 ^ 2 / 2) := by ring
          _ ≤ r⁻¹ * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 8) *
                Real.exp (-ξ.2.2 ^ 2 / 2) := by gcongr
          _ ≤ regBound ξ := le_regBound hrinv_le hz_abs ξ.1 ξ.2.1 ξ.2.2
      exact ⟨hP_le, hR_le, hZ_le, by rw [hpr ξ]; exact hasDerivAt_gaussBalanceJpdf_r hr0 ξ,
        by rw [hpz ξ]; exact hasDerivAt_gaussBalanceJpdf_z r z ξ⟩
    have hcontP : Continuous (fun ξ : ℝ × ℝ × ℝ ↦ gaussBalanceJpdf r z ξ) := by
      simp_rw [gaussBalanceJpdf_def]; fun_prop
    have hint_par : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
        (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |ξ.1 * gaussBalanceJpdf r z ξ|) := by
      refine integrable_poly2_le_regBound (continuous_fst.mul hcontP).aestronglyMeasurable
        fun ξ ↦ ?_
      have hB : gaussBalanceJpdf r z ξ ≤ regBound ξ := by
        rw [← Real.norm_of_nonneg (gaussBalanceJpdf_nonneg hr_pos ξ)]
        exact (hpt ξ).1
      rw [abs_mul, abs_of_nonneg (gaussBalanceJpdf_nonneg hr_pos ξ)]
      have h1 : |ξ.1| ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
        linarith [abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]
      exact mul_le_mul h1 hB (gaussBalanceJpdf_nonneg hr_pos ξ) (by positivity)
    refine ⟨hcontP.aestronglyMeasurable,
      (Continuous.aestronglyMeasurable (by fun_prop)).congr
        (Eventually.of_forall fun ξ ↦ (hpr ξ).symm),
      (Continuous.aestronglyMeasurable (by simp_rw [hpz]; fun_prop)).congr
        (Eventually.of_forall fun ξ ↦ rfl),
      by simpa using aestronglyMeasurable_const, (continuous_fst.mul hcontP).aestronglyMeasurable,
      by simpa using aestronglyMeasurable_const, by simp, hint_par, by simp, hpt⟩
  · intro ξ
    have hpar_deriv : ∀ t : ℝ, HasDerivAt
        (fun s ↦ ξ.1 * gaussBalanceJpdf 1 1 (ξ.1, s, ξ.2.2))
        (partialVel .par (fun η ↦ η.1 * gaussBalanceJpdf 1 1 η) (ξ.1, t, ξ.2.2)) t := fun t ↦ by
      rw [partialVel_par]
      have hd := (hasDerivAt_gaussBalanceJpdf_par 1 1 (ξ.1, t, ξ.2.2)).const_mul ξ.1
      exact hd.congr_deriv hd.deriv.symm
    have hpar_eq : ∀ t : ℝ,
        partialVel .par (fun η ↦ η.1 * gaussBalanceJpdf 1 1 η) (ξ.1, t, ξ.2.2) =
          -(t - (1 + ξ.1)) / 2 * ξ.1 * gaussBalanceJpdf 1 1 (ξ.1, t, ξ.2.2) := fun t ↦ by
      rw [partialVel_par,
        ((hasDerivAt_gaussBalanceJpdf_par 1 1 (ξ.1, t, ξ.2.2)).const_mul ξ.1).deriv]
      ring
    have hint_velPar : Integrable (fun t : ℝ ↦ (1 + |ξ.1| + |t| + |ξ.2.2|) ^ 2 *
        |partialVel .par (fun η ↦ η.1 * gaussBalanceJpdf 1 1 η) (ξ.1, t, ξ.2.2)|) := by
      simp_rw [hpar_eq]
      let C : ℝ := (1 + |ξ.1| + |ξ.2.2|) ^ 2 * (1 + |1 + ξ.1|) * |ξ.1| *
        Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-ξ.2.2 ^ 2 / 2)
      refine ((integrable_line_gaussShift (1 + ξ.1) 3).const_mul C).mono
        (Continuous.aestronglyMeasurable (by simp_rw [gaussBalanceJpdf_def]; fun_prop))
        (Eventually.of_forall fun t ↦ ?_)
      have h1 : 1 + |ξ.1| + |t| + |ξ.2.2| ≤ (1 + |ξ.1| + |ξ.2.2|) * (1 + |t|) := by
        nlinarith [abs_nonneg ξ.1, abs_nonneg ξ.2.2, abs_nonneg t]
      have h2 : |-(t - (1 + ξ.1)) / 2| ≤ (1 + |1 + ξ.1|) * (1 + |t|) := by
        rw [abs_div, abs_two, abs_neg]
        nlinarith [abs_sub t (1 + ξ.1), abs_nonneg t, abs_nonneg (1 + ξ.1)]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), abs_mul,
        abs_mul, abs_of_nonneg (gaussBalanceJpdf_nonneg one_pos _), gaussBalanceJpdf_apply,
        inv_one, one_mul]
      calc (1 + |ξ.1| + |t| + |ξ.2.2|) ^ 2 * (|-(t - (1 + ξ.1)) / 2| * |ξ.1| *
            (Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(t - (1 + ξ.1)) ^ 2 / 4) *
              Real.exp (-ξ.2.2 ^ 2 / 2)))
          ≤ ((1 + |ξ.1| + |ξ.2.2|) * (1 + |t|)) ^ 2 * ((1 + |1 + ξ.1|) * (1 + |t|) * |ξ.1| *
            (Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(t - (1 + ξ.1)) ^ 2 / 4) *
              Real.exp (-ξ.2.2 ^ 2 / 2))) := by gcongr
        _ = C * ((1 + |t|) ^ 3 * Real.exp (-(t - (1 + ξ.1)) ^ 2 / 4)) := by dsimp [C]; ring
    have hint_linePar : Integrable (fun t : ℝ ↦
        (1 + |t|) * |ξ.1 * gaussBalanceJpdf 1 1 (ξ.1, t, ξ.2.2)|) := by
      let C : ℝ := |ξ.1| * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-ξ.2.2 ^ 2 / 2)
      refine ((integrable_line_gaussShift (1 + ξ.1) 1).const_mul C).mono
        (Continuous.aestronglyMeasurable (by simp_rw [gaussBalanceJpdf_def]; fun_prop))
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), abs_mul,
        abs_of_nonneg (gaussBalanceJpdf_nonneg one_pos _), gaussBalanceJpdf_apply,
        inv_one, one_mul, pow_one]
      dsimp only [C]; ring_nf; rfl
    have hlim_norm (l : Filter ℝ) (hl : Tendsto (fun t : ℝ ↦ |t - (1 + ξ.1)|) l atTop) :
        Tendsto (fun t : ℝ ↦
          (1 + |t|) ^ 2 * (ξ.1 * gaussBalanceJpdf 1 1 (ξ.1, t, ξ.2.2))) l (𝓝 0) := by
      let C : ℝ := |ξ.1| * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-ξ.2.2 ^ 2 / 2) *
        (1 + |1 + ξ.1|) ^ 2
      have hcomp := (tendsto_quad_mul_exp_neg_sq_div_four.comp hl).const_mul C
      rw [mul_zero] at hcomp; rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
        (fun _ ↦ norm_nonneg _) fun t ↦ ?_
      have htri : 1 + |t| ≤ (1 + |1 + ξ.1|) * (1 + |t - (1 + ξ.1)|) := by
        have hsub : |t| ≤ |t - (1 + ξ.1)| + |1 + ξ.1| := by
          simpa [sub_add_cancel] using abs_add_le (t - (1 + ξ.1)) (1 + ξ.1)
        nlinarith [abs_nonneg (1 + ξ.1), abs_nonneg (t - (1 + ξ.1))]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul,
        abs_of_nonneg (gaussBalanceJpdf_nonneg one_pos _), gaussBalanceJpdf_apply,
        inv_one, one_mul]
      calc (1 + |t|) ^ 2 * (|ξ.1| * (Real.exp (-ξ.1 ^ 2 / 2) *
            Real.exp (-(t - (1 + ξ.1)) ^ 2 / 4) * Real.exp (-ξ.2.2 ^ 2 / 2)))
          ≤ ((1 + |1 + ξ.1|) * (1 + |t - (1 + ξ.1)|)) ^ 2 *
            (|ξ.1| * (Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(t - (1 + ξ.1)) ^ 2 / 4) *
              Real.exp (-ξ.2.2 ^ 2 / 2))) := by gcongr
        _ = C * ((1 + |t - (1 + ξ.1)|) ^ 2 * Real.exp (-(t - (1 + ξ.1)) ^ 2 / 4)) := by
          dsimp only [C]; ring
        _ = C * ((fun u ↦ (1 + |u|) ^ 2 * Real.exp (-u ^ 2 / 4)) ∘
              fun t ↦ |t - (1 + ξ.1)|) t := by
          simp only [Function.comp_apply, abs_abs, sq_abs]
    have hlim_top := hlim_norm atTop <| tendsto_abs_atTop_atTop.comp
      (tendsto_atTop_add_const_right atTop (-(1 + ξ.1)) tendsto_id)
    have hlim_bot := hlim_norm atBot <| tendsto_abs_atBot_atTop.comp
      (tendsto_atBot_add_const_right atBot (-(1 + ξ.1)) tendsto_id)
    refine ⟨by simp [partialW_apply, deriv_const], hint_velPar,
      by simp [partialVel_vert, deriv_const], by simp, hint_linePar, by simp,
      by simpa [partialW_apply, deriv_const] using hasDerivAt_const ξ.1 (0 : ℝ),
      hpar_deriv ξ.2.1,
      by simpa [partialVel_vert, deriv_const] using hasDerivAt_const ξ.2.2 (0 : ℝ),
      by simp, by simp, hlim_bot, hlim_top, by simp, by simp⟩
  · have hpar_eq : ∀ ξ : ℝ × ℝ × ℝ,
        partialVel .par (fun η ↦ η.1 * gaussBalanceJpdf 1 1 η) ξ =
          -(ξ.2.1 - (1 + ξ.1)) / 2 * ξ.1 * gaussBalanceJpdf 1 1 ξ := fun ξ ↦ by
      rw [partialVel_par, ((hasDerivAt_gaussBalanceJpdf_par 1 1 ξ).const_mul ξ.1).deriv]; ring
    have hcont1 : Continuous (fun ξ : ℝ × ℝ × ℝ ↦ gaussBalanceJpdf 1 1 ξ) := by
      simp_rw [gaussBalanceJpdf_def]; fun_prop
    have hint_par3 : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
        (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
          |partialVel .par (fun η ↦ η.1 * gaussBalanceJpdf 1 1 η) ξ|) := by
      simp_rw [hpar_eq]
      refine integrable_poly2_le_regBound
        (Continuous.aestronglyMeasurable (by fun_prop)) fun ξ ↦ ?_
      set u := ξ.2.1 - (1 + ξ.1)
      have hu := abs_half_mul_exp_neg_sq_div_four u
      have h1 : |ξ.1| ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
        linarith [abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]
      rw [abs_mul, abs_mul, abs_of_nonneg (gaussBalanceJpdf_nonneg one_pos ξ),
        gaussBalanceJpdf_apply, inv_one, one_mul, neg_div, abs_neg]
      calc |u / 2| * |ξ.1| *
            (Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 4) * Real.exp (-ξ.2.2 ^ 2 / 2))
          = |ξ.1| * (Real.exp (-ξ.1 ^ 2 / 2) * (|u / 2| * Real.exp (-u ^ 2 / 4)) *
              Real.exp (-ξ.2.2 ^ 2 / 2)) := by ring
        _ ≤ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) *
              (1 * Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-u ^ 2 / 8) *
                Real.exp (-ξ.2.2 ^ 2 / 2)) := by
            rw [one_mul]; gcongr
        _ ≤ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) * regBound ξ := by
            gcongr; exact le_regBound (by norm_num) (by norm_num) ξ.1 ξ.2.1 ξ.2.2
    refine ⟨by simpa [partialW_apply, deriv_const] using aestronglyMeasurable_const,
      (Continuous.aestronglyMeasurable (by simp_rw [hpar_eq]; fun_prop)).congr
        (Eventually.of_forall fun ξ ↦ rfl),
      by simpa [partialVel_vert, deriv_const] using aestronglyMeasurable_const,
      by simp [partialW_apply, deriv_const], hint_par3, by simp [partialVel_vert, deriv_const]⟩

private theorem gaussBalance_rho_ne {r : ℝ} (hr : r ≠ 0) :
    r⁻¹ * Real.sqrt (Real.pi / (1 / 2)) ^ 2 * Real.sqrt (Real.pi / (1 / 4)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (inv_ne_zero hr) (by positivity)) (by positivity)

private theorem marginalDensity_gaussBalanceJpdf (r z : ℝ) :
    marginalDensity gaussBalanceJpdf r z =
      r⁻¹ * Real.sqrt (Real.pi / (1 / 2)) ^ 2 * Real.sqrt (Real.pi / (1 / 4)) := by
  have hfun : gaussBalanceJpdf r z = fun ξ ↦ r⁻¹ * shiftedG z 0 0 0 ξ := by
    ext ξ; simp only [gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [marginalDensity_apply, hfun, integral_shiftedG, integral_gbPow_zero, integral_gbPow_zero]
  ring

private theorem meanW_gaussBalanceJpdf (r z : ℝ) : meanW gaussBalanceJpdf r z = 0 := by
  have hfun : (fun ξ : ℝ × ℝ × ℝ ↦ velW ξ * gaussBalanceJpdf r z ξ) =
      fun ξ ↦ r⁻¹ * shiftedG z 1 0 0 ξ := by
    ext ξ; simp only [velW_apply, gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [meanW_apply, condMean_apply, hfun, integral_shiftedG, integral_gbPow_one]; simp

private theorem meanComp_gaussBalanceJpdf_par {r z : ℝ} (hr : r ≠ 0) :
    meanComp gaussBalanceJpdf .par r z = z := by
  have hfun : (fun ξ : ℝ × ℝ × ℝ ↦ velComp .par ξ * gaussBalanceJpdf r z ξ) =
      fun ξ ↦ (r⁻¹ * shiftedG z 0 1 0 ξ + r⁻¹ * shiftedG z 1 0 0 ξ) +
        (r⁻¹ * z) * shiftedG z 0 0 0 ξ := by
    ext ξ; simp only [velComp_par, gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [meanComp_apply, condMean_apply, marginalDensity_gaussBalanceJpdf, hfun,
    integral_add_pt (integrable_shiftedG r⁻¹ z 0 1 0) (integrable_shiftedG r⁻¹ z 1 0 0)
      (integrable_shiftedG (r⁻¹ * z) z 0 0 0),
    integral_shiftedG, integral_shiftedG, integral_shiftedG,
    integral_gbPow_one, integral_gbPow_one, integral_gbPow_zero, integral_gbPow_zero]
  have hne := gaussBalance_rho_ne hr; field_simp [hne]; ring

private theorem meanComp_gaussBalanceJpdf_vert (r z : ℝ) :
    meanComp gaussBalanceJpdf .vert r z = 0 := by
  have hfun : (fun ξ : ℝ × ℝ × ℝ ↦ velComp .vert ξ * gaussBalanceJpdf r z ξ) =
      fun ξ ↦ r⁻¹ * shiftedG z 0 0 1 ξ := by
    ext ξ; simp only [velComp_vert, gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [meanComp_apply, condMean_apply, hfun, integral_shiftedG, integral_gbPow_one]; simp

private theorem particleSoSF_gaussBalanceJpdf_par {r z : ℝ} (hr : r ≠ 0) :
    particleSoSF gaussBalanceJpdf .par r z = 3 := by
  have hfun : (fun ξ : ℝ × ℝ × ℝ ↦
      flucComp gaussBalanceJpdf .par r z ξ ^ 2 * gaussBalanceJpdf r z ξ) =
      fun ξ ↦ (r⁻¹ * shiftedG z 2 0 0 ξ + (2 * r⁻¹) * shiftedG z 1 1 0 ξ) +
        r⁻¹ * shiftedG z 0 2 0 ξ := by
    ext ξ; simp only [flucComp_apply, meanComp_gaussBalanceJpdf_par hr, velComp_par,
      gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [particleSoSF_apply, condMean_apply, marginalDensity_gaussBalanceJpdf, hfun,
    integral_add_pt (integrable_shiftedG r⁻¹ z 2 0 0) (integrable_shiftedG (2 * r⁻¹) z 1 1 0)
      (integrable_shiftedG r⁻¹ z 0 2 0),
    integral_shiftedG, integral_shiftedG, integral_shiftedG,
    integral_gbPow_zero, integral_gbPow_zero, integral_gbPow_one,
    integral_gbPow_two (by norm_num), integral_gbPow_two (by norm_num)]
  have hne := gaussBalance_rho_ne hr; field_simp [hne]; norm_num; ring

private theorem particleSoSF_gaussBalanceJpdf_vert {r z : ℝ} (hr : r ≠ 0) :
    particleSoSF gaussBalanceJpdf .vert r z = 1 := by
  have hfun : (fun ξ : ℝ × ℝ × ℝ ↦
      flucComp gaussBalanceJpdf .vert r z ξ ^ 2 * gaussBalanceJpdf r z ξ) =
      fun ξ ↦ r⁻¹ * shiftedG z 0 0 2 ξ := by
    ext ξ; simp only [flucComp_apply, meanComp_gaussBalanceJpdf_vert, sub_zero, velComp_vert,
      gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [particleSoSF_apply, condMean_apply, marginalDensity_gaussBalanceJpdf, hfun,
    integral_shiftedG, integral_gbPow_zero, integral_gbPow_zero, integral_gbPow_two (by norm_num)]
  have hne := gaussBalance_rho_ne hr; field_simp [hne]

private theorem covWComp_gaussBalanceJpdf_par {r z : ℝ} (hr : r ≠ 0) :
    covWComp gaussBalanceJpdf .par r z = 1 := by
  have hfun : (fun ξ : ℝ × ℝ × ℝ ↦
      flucW gaussBalanceJpdf r z ξ * flucComp gaussBalanceJpdf .par r z ξ *
        gaussBalanceJpdf r z ξ) =
      fun ξ ↦ r⁻¹ * shiftedG z 2 0 0 ξ + r⁻¹ * shiftedG z 1 1 0 ξ := by
    ext ξ; simp only [flucW_apply, meanW_gaussBalanceJpdf, sub_zero, flucComp_apply,
      meanComp_gaussBalanceJpdf_par hr, velW_apply, velComp_par, gaussBalanceJpdf_apply, shiftedG,
      gbPow]; ring_nf
  rw [covWComp_apply, condMean_apply, marginalDensity_gaussBalanceJpdf, hfun,
    integral_add (integrable_shiftedG r⁻¹ z 2 0 0) (integrable_shiftedG r⁻¹ z 1 1 0),
    integral_shiftedG, integral_shiftedG, integral_gbPow_zero, integral_gbPow_zero,
    integral_gbPow_one, integral_gbPow_one, integral_gbPow_two (by norm_num)]
  have hne := gaussBalance_rho_ne hr; field_simp [hne]; norm_num

private theorem meanCouplingOp_gaussBalanceJpdf_par {r z : ℝ} (hr : r ≠ 0) :
    meanCouplingOp gaussBalanceJpdf .par r z = 2 * marginalDensity gaussBalanceJpdf r z := by
  have hz : partialZ (meanComp gaussBalanceJpdf .par) r z = 1 := by
    rw [partialZ_apply, show (fun s : ℝ ↦ meanComp gaussBalanceJpdf .par r s) = fun s ↦ s from
      funext fun s ↦ meanComp_gaussBalanceJpdf_par hr, deriv_id'']
  have hr_deriv : partialR (meanComp gaussBalanceJpdf .par) r z = 0 := by
    have hev : (fun s : ℝ ↦ meanComp gaussBalanceJpdf .par s z) =ᶠ[𝓝 r] fun _ ↦ z :=
      (eventually_ne_nhds hr).mono fun s hs ↦ meanComp_gaussBalanceJpdf_par hs
    rw [partialR_apply, hev.deriv_eq, deriv_const]
  rw [meanCouplingOp_apply, covWComp_gaussBalanceJpdf_par hr, hz, hr_deriv]; ring

private def gaussBalanceU (c : SFComp) (_ _ : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  match c with | .par => ξ.2.1 + ξ.1 | .vert => ξ.2.2

private theorem fluidParticleCov_gaussBalanceJpdf_par {r z : ℝ} (hr : r ≠ 0) :
    fluidParticleCov gaussBalanceJpdf gaussBalanceU .par r z = 4 := by
  have hne := gaussBalance_rho_ne hr
  have hmeanU : condMean gaussBalanceJpdf (gaussBalanceU .par) r z = z := by
    have hfunU : (fun ξ : ℝ × ℝ × ℝ ↦ gaussBalanceU .par r z ξ * gaussBalanceJpdf r z ξ) =
        fun ξ ↦ (r⁻¹ * shiftedG z 0 1 0 ξ + (2 * r⁻¹) * shiftedG z 1 0 0 ξ) +
          (r⁻¹ * z) * shiftedG z 0 0 0 ξ := by
      ext ξ; simp only [gaussBalanceU, gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
    rw [condMean_apply, marginalDensity_gaussBalanceJpdf, hfunU,
      integral_add_pt (integrable_shiftedG r⁻¹ z 0 1 0) (integrable_shiftedG (2 * r⁻¹) z 1 0 0)
        (integrable_shiftedG (r⁻¹ * z) z 0 0 0),
      integral_shiftedG, integral_shiftedG, integral_shiftedG,
      integral_gbPow_one, integral_gbPow_one, integral_gbPow_zero, integral_gbPow_zero]
    field_simp [hne]; ring
  have hfunC : (fun ξ : ℝ × ℝ × ℝ ↦ condFluc gaussBalanceJpdf (gaussBalanceU .par) r z ξ *
      flucComp gaussBalanceJpdf .par r z ξ * gaussBalanceJpdf r z ξ) =
      fun ξ ↦ ((2 * r⁻¹) * shiftedG z 2 0 0 ξ + (3 * r⁻¹) * shiftedG z 1 1 0 ξ) +
        r⁻¹ * shiftedG z 0 2 0 ξ := by
    ext ξ; simp only [condFluc_apply, hmeanU, flucComp_apply, meanComp_gaussBalanceJpdf_par hr,
      gaussBalanceU, velComp_par, gaussBalanceJpdf_apply, shiftedG, gbPow]; ring_nf
  rw [fluidParticleCov_apply, condMean_apply, marginalDensity_gaussBalanceJpdf, hfunC,
    integral_add_pt (integrable_shiftedG (2 * r⁻¹) z 2 0 0)
      (integrable_shiftedG (3 * r⁻¹) z 1 1 0) (integrable_shiftedG r⁻¹ z 0 2 0),
    integral_shiftedG, integral_shiftedG, integral_shiftedG,
    integral_gbPow_zero, integral_gbPow_zero, integral_gbPow_one,
    integral_gbPow_two (by norm_num), integral_gbPow_two (by norm_num)]
  field_simp [hne]; norm_num; ring

private theorem fluidParticleCov_gaussBalanceJpdf_vert {r z : ℝ} (hr : r ≠ 0) :
    fluidParticleCov gaussBalanceJpdf gaussBalanceU .vert r z = 1 := by
  have hsq : fluidParticleCov gaussBalanceJpdf gaussBalanceU .vert r z =
      particleSoSF gaussBalanceJpdf .vert r z := by
    simp only [fluidParticleCov_apply, particleSoSF_apply, condMean_apply, condFluc_apply,
      flucComp_apply, meanComp_apply, gaussBalanceU, velComp_vert, sq]
  rw [hsq, particleSoSF_gaussBalanceJpdf_vert hr]

/-- Joint non-vacuity witness instantiating `zeroth_moment_conservation`,
`second_order_balance_dimensional`, `second_order_balance_viscous` (`uτ = 1`, `ν = 1`, `τp = 1`),
and `particleAniso_eq_anisoCorr_add_anisoFlux` at `(1, 1)` on `gaussBalanceJpdf`, showing
`marginalDensity ≠ 0`, `particleSoSF .par = 3 ≠ 1 = particleSoSF .vert`, `particleAniso = 1 / 2`,
`meanCouplingOp .par ≠ 0`, `anisoCorr ≠ 0`, and `anisoFlux ≠ 0`. -/
theorem exists_nonvacuous_second_order_balance :
    ∃ (P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
      (U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (τp uτ ν rPlus zPlus : ℝ),
      let PPlus := jpdfPlus uτ ν P
      let UPlus := velDiffPlus uτ ν U
      let opPar := transportOp PPlus .par rPlus zPlus +
        meanCouplingOp PPlus .par rPlus zPlus + fluxOp PPlus .par rPlus zPlus
      let opVert := transportOp PPlus .vert rPlus zPlus +
        meanCouplingOp PPlus .vert rPlus zPlus + fluxOp PPlus .vert rPlus zPlus
      0 < uτ ∧ 0 < ν ∧ rPlus ≠ 0 ∧ τp ≠ 0 ∧ marginalDensity PPlus rPlus zPlus ≠ 0 ∧
      IsSteadyMasterPDE P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ∧
      IsMasterPDERegularAt P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ∧
      (partialZ (fun r z ↦ marginalDensity P r z * meanW P r z)
          ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
        radialDiv (fun r z ↦ marginalDensity P r z * meanComp P .par r z)
          ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) = 0) ∧
      (∀ c : SFComp,
        marginalDensity P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) *
            particleSoSF P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) =
          marginalDensity P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) *
              fluidParticleCov P U c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) -
            (τp / 2) * (transportOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
              meanCouplingOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
              fluxOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))) ∧
      (∀ c : SFComp,
        marginalDensity PPlus rPlus zPlus * particleSoSF PPlus c rPlus zPlus =
          marginalDensity PPlus rPlus zPlus * fluidParticleCov PPlus UPlus c rPlus zPlus -
            (1 / 2 : ℝ) * stokesPlus τp uτ ν *
              (transportOp PPlus c rPlus zPlus + meanCouplingOp PPlus c rPlus zPlus +
                fluxOp PPlus c rPlus zPlus)) ∧
      particleAniso (particleSoSF PPlus .par rPlus zPlus)
          (particleSoSF PPlus .vert rPlus zPlus) =
        anisoCorr (fluidParticleCov PPlus UPlus .par rPlus zPlus)
            (fluidParticleCov PPlus UPlus .vert rPlus zPlus)
            (particleSoSF PPlus .par rPlus zPlus)
            (particleSoSF PPlus .vert rPlus zPlus) +
          anisoFlux (stokesPlus τp uτ ν) (marginalDensity PPlus rPlus zPlus)
            opPar opVert (particleSoSF PPlus .par rPlus zPlus)
            (particleSoSF PPlus .vert rPlus zPlus) ∧
      particleSoSF PPlus .par rPlus zPlus = 3 ∧
      particleSoSF PPlus .vert rPlus zPlus = 1 ∧
      particleSoSF PPlus .par rPlus zPlus ≠ particleSoSF PPlus .vert rPlus zPlus ∧
      particleAniso (particleSoSF PPlus .par rPlus zPlus)
        (particleSoSF PPlus .vert rPlus zPlus) = 1 / 2 ∧
      meanCouplingOp PPlus .par rPlus zPlus ≠ 0 ∧
      anisoCorr (fluidParticleCov PPlus UPlus .par rPlus zPlus)
        (fluidParticleCov PPlus UPlus .vert rPlus zPlus)
        (particleSoSF PPlus .par rPlus zPlus)
        (particleSoSF PPlus .vert rPlus zPlus) ≠ 0 ∧
      anisoFlux (stokesPlus τp uτ ν) (marginalDensity PPlus rPlus zPlus)
        opPar opVert (particleSoSF PPlus .par rPlus zPlus)
        (particleSoSF PPlus .vert rPlus zPlus) ≠ 0 := by
  refine ⟨gaussBalanceJpdf, fun _ _ _ ↦ 0, fun _ _ ξ ↦ ξ.1, fun _ _ _ ↦ 0, gaussBalanceU,
    1, 1, 1, 1, 1, ?_⟩
  have hjpdf : jpdfPlus 1 1 gaussBalanceJpdf = gaussBalanceJpdf := by
    ext r z ξ; simp [jpdfPlus_apply]
  have hUplus : velDiffPlus 1 1 gaussBalanceU = gaussBalanceU := by
    ext c r z ξ; simp [velDiffPlus_apply]
  have hρ : marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 ≠ 0 := by
    rw [hjpdf, marginalDensity_gaussBalanceJpdf]; exact gaussBalance_rho_ne one_ne_zero
  have hρ1 : marginalDensity gaussBalanceJpdf ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) ≠ 0 := by
    simpa [hjpdf] using hρ
  have hpde : IsSteadyMasterPDE gaussBalanceJpdf (fun _ _ _ ↦ 0) (fun _ _ ξ ↦ ξ.1)
      (fun _ _ _ ↦ 0) ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) := by
    rw [div_one, mul_one]; exact isSteadyMasterPDE_gaussBalanceJpdf one_pos
  have hreg : IsMasterPDERegularAt gaussBalanceJpdf (fun _ _ _ ↦ 0) (fun _ _ ξ ↦ ξ.1)
      (fun _ _ _ ↦ 0) ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) := by
    rw [div_one, mul_one]; exact isMasterPDERegularAt_gaussBalanceJpdf
  have hpar : ∀ ξ : ℝ × ℝ × ℝ, ξ.1 = (1 : ℝ)⁻¹ *
      (gaussBalanceU .par ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) ξ - velComp .par ξ) :=
    fun ξ ↦ by simp [gaussBalanceU, velComp_par]
  have hvert : ∀ ξ : ℝ × ℝ × ℝ, (0 : ℝ) = (1 : ℝ)⁻¹ *
      (gaussBalanceU .vert ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) ξ - velComp .vert ξ) :=
    fun ξ ↦ by simp [gaussBalanceU, velComp_vert]
  have hzeroth := zeroth_moment_conservation (by norm_num : ((1 / 1 : ℝ) * 1) ≠ 0) hρ1 hpde hreg
  have hdim : ∀ c : SFComp,
      marginalDensity gaussBalanceJpdf ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) *
          particleSoSF gaussBalanceJpdf c ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) =
        marginalDensity gaussBalanceJpdf ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) *
            fluidParticleCov gaussBalanceJpdf gaussBalanceU c ((1 / 1 : ℝ) * 1)
              ((1 / 1 : ℝ) * 1) -
          ((1 : ℝ) / 2) * (transportOp gaussBalanceJpdf c ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) +
            meanCouplingOp gaussBalanceJpdf c ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1) +
            fluxOp gaussBalanceJpdf c ((1 / 1 : ℝ) * 1) ((1 / 1 : ℝ) * 1)) := fun c ↦ by
    cases c
    · exact second_order_balance_dimensional .par (by norm_num) hρ1 one_ne_zero hpde hreg hpar
    · exact second_order_balance_dimensional .vert (by norm_num) hρ1 one_ne_zero hpde hreg hvert
  have hvisc : ∀ c : SFComp,
      marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 *
          particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) c 1 1 =
        marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 *
            fluidParticleCov (jpdfPlus 1 1 gaussBalanceJpdf)
              (velDiffPlus 1 1 gaussBalanceU) c 1 1 -
          (1 / 2 : ℝ) * stokesPlus 1 1 1 *
            (transportOp (jpdfPlus 1 1 gaussBalanceJpdf) c 1 1 +
              meanCouplingOp (jpdfPlus 1 1 gaussBalanceJpdf) c 1 1 +
              fluxOp (jpdfPlus 1 1 gaussBalanceJpdf) c 1 1) := fun c ↦ by
    cases c
    · exact second_order_balance_viscous .par one_pos one_pos one_ne_zero one_ne_zero
        hρ hpde hreg hpar
    · exact second_order_balance_viscous .vert one_pos one_pos one_ne_zero one_ne_zero
        hρ hpde hreg hvert
  have haniso := (particleAniso_eq_anisoCorr_add_anisoFlux one_pos one_pos one_ne_zero
    one_ne_zero hρ hpde hreg hpar hvert).1
  have hsP : particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 = 3 := by
    rw [hjpdf, particleSoSF_gaussBalanceJpdf_par one_ne_zero]
  have hsV : particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1 = 1 := by
    rw [hjpdf, particleSoSF_gaussBalanceJpdf_vert one_ne_zero]
  have hcP : fluidParticleCov (jpdfPlus 1 1 gaussBalanceJpdf)
      (velDiffPlus 1 1 gaussBalanceU) .par 1 1 = 4 := by
    rw [hjpdf, hUplus]; exact fluidParticleCov_gaussBalanceJpdf_par one_ne_zero
  have hcV : fluidParticleCov (jpdfPlus 1 1 gaussBalanceJpdf)
      (velDiffPlus 1 1 gaussBalanceU) .vert 1 1 = 1 := by
    rw [hjpdf, hUplus]; exact fluidParticleCov_gaussBalanceJpdf_vert one_ne_zero
  have hmc_ne : meanCouplingOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 ≠ 0 := by
    rw [hjpdf, meanCouplingOp_gaussBalanceJpdf_par one_ne_zero]
    rw [hjpdf] at hρ; exact mul_ne_zero two_ne_zero hρ
  have hac_ne : anisoCorr (fluidParticleCov (jpdfPlus 1 1 gaussBalanceJpdf)
        (velDiffPlus 1 1 gaussBalanceU) .par 1 1)
      (fluidParticleCov (jpdfPlus 1 1 gaussBalanceJpdf)
        (velDiffPlus 1 1 gaussBalanceU) .vert 1 1)
      (particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1)
      (particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1) ≠ 0 := by
    rw [hcP, hcV, hsP, hsV, anisoCorr_apply]; norm_num
  have haf_ne : anisoFlux (stokesPlus 1 1 1) (marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1)
      (transportOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 +
        meanCouplingOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 +
        fluxOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1)
      (transportOp (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1 +
        meanCouplingOp (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1 +
        fluxOp (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1)
      (particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1)
      (particleSoSF (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1) ≠ 0 := by
    have hbP := hvisc .par; have hbV := hvisc .vert
    rw [hsP, hcP, stokesPlus_apply] at hbP; rw [hsV, hcV, stokesPlus_apply] at hbV
    have hopP : transportOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 +
        meanCouplingOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 +
        fluxOp (jpdfPlus 1 1 gaussBalanceJpdf) .par 1 1 =
        2 * marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 := by linarith
    have hopV : transportOp (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1 +
        meanCouplingOp (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1 +
        fluxOp (jpdfPlus 1 1 gaussBalanceJpdf) .vert 1 1 = 0 := by linarith
    rw [hopP, hopV, hsP, hsV, anisoFlux_apply, stokesPlus_apply]
    have hval : -(1 / 2 : ℝ) * (1 * 1 ^ 2 / 1) *
        ((2 * marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 - 0) /
          (marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 * 3 +
            marginalDensity (jpdfPlus 1 1 gaussBalanceJpdf) 1 1 * 1)) = -(1 / 4 : ℝ) := by
      field_simp [hρ]; norm_num
    rw [hval]; norm_num
  refine ⟨one_pos, one_pos, one_ne_zero, one_ne_zero, hρ, hpde, hreg, hzeroth, hdim, hvisc,
    haniso, hsP, hsV, by rw [hsP, hsV]; norm_num,
    by rw [hsP, hsV, particleAniso_apply]; norm_num, hmc_ne, hac_ne, haf_ne⟩

/-! ### 3. Normalized Full Phase-Space JPDF and Unsteady Master PDE Witness -/

/-- Explicit normalized full phase-space JPDF `P(r, θ, x, v, ω)` (`main.tex:163`). -/
def normFullJpdf (r _ : ℝ) (x v ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ *
    (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / 2)) *
    (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2)) *
    (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖ω‖ ^ 2 / 2))

/-- Definitional equality for `normFullJpdf`. -/
theorem normFullJpdf_def :
    normFullJpdf = fun (r _ : ℝ) (x v ω : EuclideanSpace ℝ (Fin 3)) ↦
      (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / 2)) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2)) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖ω‖ ^ 2 / 2)) := by
  rfl

/-- Pointwise evaluation formula for `normFullJpdf`. -/
@[simp]
theorem normFullJpdf_apply (r θ : ℝ) (x v ω : EuclideanSpace ℝ (Fin 3)) :
    normFullJpdf r θ x v ω =
      (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / 2)) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2)) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖ω‖ ^ 2 / 2)) := by
  rfl

private theorem integral_stdNorm3D :
    ∫ y : EuclideanSpace ℝ (Fin 3),
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖y‖ ^ 2 / 2) = 1 := by
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin 3)) (b := (1 / 2 : ℝ)) (by norm_num)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 = (3 : ℝ) / 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, hfin] at hg
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ ^ 2 / 2)) =
      fun y ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by ext y; ring_nf
  rw [integral_const_mul, hfun, hg, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
  norm_num

/-- `normFullJpdf` is nonnegative and integrates to `1` over `(0, ∞) × [-π, π] × (ℝ³)³`. -/
theorem isNormalizedJPDF_normFullJpdf : IsNormalizedJPDF normFullJpdf := by
  rw [isNormalizedJPDF_def]
  refine ⟨fun r θ x v ω ↦ by simp only [normFullJpdf_apply]; positivity, ?_⟩
  let g3 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖y‖ ^ 2 / 2)
  have hω (r θ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
      (∫ ω : EuclideanSpace ℝ (Fin 3), r * normFullJpdf r θ x v ω) =
        r * (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ * g3 x * g3 v := by
    rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ r * normFullJpdf r θ x v ω) =
        fun ω ↦ (r * (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ * g3 x * g3 v) * g3 ω from by
      ext ω; simp only [normFullJpdf_apply, g3]; ring, integral_const_mul, integral_stdNorm3D,
      mul_one]
  have hv (r θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
      (∫ v : EuclideanSpace ℝ (Fin 3), ∫ ω : EuclideanSpace ℝ (Fin 3), r * normFullJpdf r θ x v ω) =
        r * (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ * g3 x := by
    simp_rw [hω]; rw [integral_const_mul, integral_stdNorm3D, mul_one]
  have hx (r θ : ℝ) :
      (∫ x : EuclideanSpace ℝ (Fin 3), ∫ v : EuclideanSpace ℝ (Fin 3),
        ∫ ω : EuclideanSpace ℝ (Fin 3), r * normFullJpdf r θ x v ω) =
        r * (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹ := by
    simp_rw [hv]; rw [integral_const_mul, integral_stdNorm3D, mul_one]
  have hθ (r : ℝ) :
      (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ v : EuclideanSpace ℝ (Fin 3), ∫ ω : EuclideanSpace ℝ (Fin 3),
          r * normFullJpdf r θ x v ω) = 2 * r * Real.exp (-r ^ 2) := by
    simp_rw [hx]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
    have h2pi : (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    calc (Real.pi - -Real.pi) * (r * (2 * Real.exp (-r ^ 2)) * (2 * Real.pi)⁻¹)
        = ((2 * Real.pi) * (2 * Real.pi)⁻¹) * (2 * r * Real.exp (-r ^ 2)) := by ring
      _ = 2 * r * Real.exp (-r ^ 2) := by rw [h2pi, one_mul]
  simp_rw [hθ]
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-s ^ 2)) (2 * r * Real.exp (-r ^ 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul (-1 : ℝ)).congr_deriv (by ring)
    exact ((h1.exp.const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
  have htop : Tendsto (fun s : ℝ ↦ -Real.exp (-s ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).const_mul (-1 : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun r hr ↦ by have : 0 < r := hr; positivity)
    htop]
  simp

/-- Reference-particle acceleration field `vdot = -x` for the harmonic full phase-space
witness. -/
def vdotFull (_ _ _ : ℝ) (x _ _ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -x

/-- Definitional equality for `vdotFull`. -/
theorem vdotFull_def :
    vdotFull = fun (_ _ _ : ℝ) (x _ _ : EuclideanSpace ℝ (Fin 3)) ↦ -x := by
  rfl

/-- Pointwise evaluation formula for `vdotFull`. -/
@[simp]
theorem vdotFull_apply (t r θ : ℝ) (x v ω : EuclideanSpace ℝ (Fin 3)) :
    vdotFull t r θ x v ω = -x := by
  rfl

/-- Relative-velocity acceleration field `ωdot = (r⁻¹ - 2 r) (cos θ e₀ + sin θ e₁)` balancing
the radial advection term in `IsUnsteadyFullMasterPDE`. -/
def ωdotFull (_ r θ : ℝ) (_ _ _ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (r⁻¹ - 2 * r) • (Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1)

/-- Definitional equality for `ωdotFull`. -/
theorem ωdotFull_def :
    ωdotFull = fun (_ r θ : ℝ) (_ _ _ : EuclideanSpace ℝ (Fin 3)) ↦
      (r⁻¹ - 2 * r) •
        (Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1) := by
  rfl

/-- Pointwise evaluation formula for `ωdotFull`. -/
@[simp]
theorem ωdotFull_apply (t r θ : ℝ) (x v ω : EuclideanSpace ℝ (Fin 3)) :
    ωdotFull t r θ x v ω =
      (r⁻¹ - 2 * r) •
        (Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1) := by
  rfl

private theorem fderiv_const_mul_exp_neg_norm_sq_half (C : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (α : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ C * Real.exp (-‖y‖ ^ 2 / 2)) x
        (EuclideanSpace.single α 1) =
      C * (-x α * Real.exp (-‖x‖ ^ 2 / 2)) := by
  have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -‖y‖ ^ 2 / 2)
      ((-(1 : ℝ)) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
        ((-(1 / 2 : ℝ)) • ((2 : ℕ) • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))
    convert h1 using 1
    · ext y; ring
    · ext v; simp [nsmul_eq_mul]
  have hexp := (hn.exp.const_mul C)
  rw [hexp.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real]
  ring

/-- The normalized full phase-space JPDF `normFullJpdf` with `vdotFull` and `ωdotFull` satisfies
`IsUnsteadyFullMasterPDE` (`\eqref{conservation equation}`) for all `t, r, θ, x, v, ω` with
`r ≠ 0`. -/
theorem isUnsteadyFullMasterPDE_normFullJpdf :
    ∀ t r θ x v ω, r ≠ 0 →
      IsUnsteadyFullMasterPDE (fun _ ↦ normFullJpdf) vdotFull ωdotFull t r θ x v ω := by
  intro t r θ x v ω hr
  rw [isUnsteadyFullMasterPDE_def]; dsimp only
  let cR : ℝ := 2 * Real.exp (-r ^ 2); let cθ : ℝ := (2 * Real.pi)⁻¹
  let cN : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  let gx : ℝ := cN * Real.exp (-‖x‖ ^ 2 / 2); let gv : ℝ := cN * Real.exp (-‖v‖ ^ 2 / 2)
  let gω : ℝ := cN * Real.exp (-‖ω‖ ^ 2 / 2); let P0 : ℝ := normFullJpdf r θ x v ω
  have hdt : deriv (fun _ : ℝ ↦ normFullJpdf r θ x v ω) t = 0 := deriv_const t _
  have hdx : (∑ α : Fin 3,
      fderiv ℝ (fun y ↦ v α * normFullJpdf r θ y v ω) x (EuclideanSpace.single α 1)) =
      -(∑ α : Fin 3, v α * x α) * P0 := by
    have hterm (α : Fin 3) :
        fderiv ℝ (fun y ↦ v α * normFullJpdf r θ y v ω) x (EuclideanSpace.single α 1) =
          -(v α * x α) * P0 := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ v α * normFullJpdf r θ y v ω) =
          fun y ↦ (v α * cR * cθ * cN * gv * gω) * Real.exp (-‖y‖ ^ 2 / 2) from by
        ext y; simp only [normFullJpdf_apply, cR, cθ, cN, gv, gω]; ring,
        fderiv_const_mul_exp_neg_norm_sq_half]
      simp only [P0, normFullJpdf_apply, cR, cθ, cN, gv, gω]; ring
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have hdv : (∑ α : Fin 3,
      fderiv ℝ (fun u ↦ vdotFull t r θ x u ω α * normFullJpdf r θ x u ω) v
        (EuclideanSpace.single α 1)) = (∑ α : Fin 3, v α * x α) * P0 := by
    have hterm (α : Fin 3) :
        fderiv ℝ (fun u ↦ vdotFull t r θ x u ω α * normFullJpdf r θ x u ω) v
          (EuclideanSpace.single α 1) = (v α * x α) * P0 := by
      rw [show (fun u : EuclideanSpace ℝ (Fin 3) ↦
            vdotFull t r θ x u ω α * normFullJpdf r θ x u ω) =
          fun u ↦ (-x α * cR * cθ * gx * cN * gω) * Real.exp (-‖u‖ ^ 2 / 2) from by
        ext u; simp only [vdotFull_apply, PiLp.neg_apply, normFullJpdf_apply, cR, cθ, cN, gx, gω]
        ring, fderiv_const_mul_exp_neg_norm_sq_half]
      simp only [P0, normFullJpdf_apply, cR, cθ, cN, gx, gω]; ring
    simp_rw [hterm, ← Finset.sum_mul]
  have hdr :
      r⁻¹ * deriv (fun s ↦ s * (Real.cos θ * ω 0 + Real.sin θ * ω 1) *
        normFullJpdf s θ x v ω) r =
      (r⁻¹ - 2 * r) * (Real.cos θ * ω 0 + Real.sin θ * ω 1) * P0 := by
    let K : ℝ := (Real.cos θ * ω 0 + Real.sin θ * ω 1) * 2 * cθ * gx * gv * gω
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-(2 * r)) r := by
        simpa using ((hasDerivAt_pow 2 r).const_mul (-1 : ℝ)).congr_deriv (by ring)
      simpa [mul_comm] using h1.exp
    have hd_s : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s ^ 2))
        ((1 - 2 * r ^ 2) * Real.exp (-r ^ 2)) r :=
      ((hasDerivAt_id r).mul hexp).congr_deriv (by simp; ring)
    rw [show (fun s : ℝ ↦ s * (Real.cos θ * ω 0 + Real.sin θ * ω 1) * normFullJpdf s θ x v ω) =
        fun s ↦ K * (s * Real.exp (-s ^ 2)) from by
      ext s; simp only [normFullJpdf_apply, K, cθ, gx, gv, gω]; ring, (hd_s.const_mul K).deriv]
    simp only [P0, normFullJpdf_apply, K, cθ, gx, gv, gω, cN]; field_simp [hr]
  have hdω : (∑ α : Fin 3,
      fderiv ℝ (fun w ↦ ωdotFull t r θ x v w α * normFullJpdf r θ x v w) ω
        (EuclideanSpace.single α 1)) =
      -(r⁻¹ - 2 * r) * (Real.cos θ * ω 0 + Real.sin θ * ω 1) * P0 := by
    have hterm (α : Fin 3) :
        fderiv ℝ (fun w ↦ ωdotFull t r θ x v w α * normFullJpdf r θ x v w) ω
          (EuclideanSpace.single α 1) = -((ωdotFull t r θ x v ω α * ω α) * P0) := by
      rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦
            ωdotFull t r θ x v w α * normFullJpdf r θ x v w) =
          fun w ↦ (ωdotFull t r θ x v ω α * cR * cθ * gx * gv * cN) * Real.exp (-‖w‖ ^ 2 / 2)
        from by ext w; simp only [ωdotFull_apply, normFullJpdf_apply, cR, cθ, cN, gx, gv]; ring,
        fderiv_const_mul_exp_neg_norm_sq_half]
      simp only [P0, normFullJpdf_apply, cR, cθ, cN, gx, gv]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, Fin.sum_univ_three]
    have h0 : ωdotFull t r θ x v ω 0 = (r⁻¹ - 2 * r) * Real.cos θ := by simp [ωdotFull_apply]
    have h1 : ωdotFull t r θ x v ω 1 = (r⁻¹ - 2 * r) * Real.sin θ := by simp [ωdotFull_apply]
    have h2 : ωdotFull t r θ x v ω 2 = 0 := by simp [ωdotFull_apply]
    rw [h0, h1, h2]; ring
  rw [hdt, hdx, hdv, hdr, hdω]; ring

/-! ### 4. Asymptotic Plateau Decay (`main.tex:454, 479`) and Joint Closure Witness -/

/-- Wall-distance decay (`main.tex:415, 419, 454, 479`): the longitudinal small-scale equilibrium
plateau vanishes as `z⁺ → ∞`. -/
theorem tendsto_viscousFluxPlateauPar_atTop (α Lpar Cpar stPlus : ℝ) :
    Tendsto (fun zPlus : ℝ ↦ viscousFluxPlateauPar α Lpar Cpar stPlus zPlus) atTop (𝓝 0) := by
  let K : ℝ := stPlus * Lpar * (1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3))
  rw [show (fun zPlus : ℝ ↦ viscousFluxPlateauPar α Lpar Cpar stPlus zPlus) =
      fun zPlus ↦ K * zPlus⁻¹ from by
    ext zPlus; simp only [viscousFluxPlateauPar_apply, K]; ring]
  simpa using tendsto_inv_atTop_zero.const_mul K

/-- Wall-distance decay (`main.tex:429, 434, 454, 479`): the vertical small-scale equilibrium
plateau vanishes as `z⁺ → ∞`. -/
theorem tendsto_viscousFluxPlateauVert_atTop (α φ ψ Lpar Lz Cpar Cz stPlus : ℝ) :
    Tendsto (fun zPlus : ℝ ↦ viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus zPlus)
      atTop (𝓝 0) := by
  let K : ℝ := stPlus * Lpar * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
    ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
      (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3))
  rw [show (fun zPlus : ℝ ↦ viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus zPlus) =
      fun zPlus ↦ K * zPlus⁻¹ from by
    ext zPlus; simp only [viscousFluxPlateauVert_apply, K]; ring]
  simpa using tendsto_inv_atTop_zero.const_mul K

/-- Joint closure witness instantiating `viscousFluxContribPar_sub_plateau_isBigO`,
`tendsto_viscousFluxContribPar_nhdsGT_zero`, `tendsto_viscousFluxContribVert_nhdsGT_zero`, and
`smallScale_plateau_ne_of_aniso` on nontrivial strictly positive parameters (`α = 1/2`, `φ = 1/2`,
`ψ = 1`, `L_∥ = 8`, `L_z = 1`, `C_∥ = 1`, `C_z = 1`, `z⁺ = 30`) with `β(s) = 1 + s`. -/
theorem asymptotic_flux_joint_witness :
    let R : ℝ := 1; let α : ℝ := 1 / 2; let uτ : ℝ := 1; let A₀ : ℝ := 2
    let lamPar : ℝ := 1; let lamZ : ℝ := 1; let φ : ℝ := 1 / 2; let ψ : ℝ := 1
    let Lpar : ℝ := 8; let Lz : ℝ := 1; let Cpar : ℝ := 1; let Cz : ℝ := 1
    let SvPlus : ℝ := 1; let stPlus : ℝ := 1; let ν : ℝ := 1; let z : ℝ := 30
    let β : ℝ → ℝ := fun s ↦ 1 + s
    ((fun s : ℝ ↦
        viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z β -
          viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν)) =O[𝓝[>] (0 : ℝ)]
        (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3))) ∧
      Tendsto (fun s : ℝ ↦
          viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z β)
        (𝓝[>] (0 : ℝ)) (𝓝 (viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν))) ∧
      Tendsto (fun s : ℝ ↦
          viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν (s * z) z β)
        (𝓝[>] (0 : ℝ)) (𝓝 (viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus (z * uτ / ν))) ∧
      viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν) ≠
        viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus (z * uτ / ν) := by
  intro R α uτ A₀ lamPar lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν z β
  have hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|) := by
    refine ⟨2, ?_⟩
    simp only [eventually_map]
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    dsimp only [β]
    rw [abs_of_pos (by linarith [hs.1])]
    linarith [hs.2]
  have h13 : ((1 : ℝ) / 8) ^ ((1 : ℝ) / 3) = 1 / 2 := by
    rw [show (1 : ℝ) / 8 = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h23 : ((1 : ℝ) / 8) ^ ((2 : ℝ) / 3) = 1 / 4 := by
    rw [show (1 : ℝ) / 8 = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hne : 1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3) ≠
      (Lz / Lpar) ^ ((2 : ℝ) / 3) *
        ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
          (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3)) := by
    dsimp only [α, φ, ψ, Lpar, Lz, Cpar, Cz]
    rw [h13, h23, div_self one_ne_zero, Real.one_rpow]; norm_num
  refine ⟨
    viscousFluxContribPar_sub_plateau_isBigO one_ne_zero (by norm_num) one_pos one_ne_zero
      (by norm_num) one_pos hβ,
    tendsto_viscousFluxContribPar_nhdsGT_zero one_ne_zero (by norm_num) one_pos one_ne_zero
      (by norm_num) one_pos hβ,
    tendsto_viscousFluxContribVert_nhdsGT_zero one_ne_zero (by norm_num) one_pos one_ne_zero
      (by norm_num) one_pos one_pos zero_le_one hβ,
    smallScale_plateau_ne_of_aniso one_ne_zero (by norm_num) (by norm_num) hne⟩

end Papers.arxiv_2607_03455

end
end
